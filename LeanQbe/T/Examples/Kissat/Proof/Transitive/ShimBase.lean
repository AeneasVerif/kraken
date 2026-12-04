/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Transitive.Spec
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
public import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Base Helpers for `Kissat.Proof.Transitive` (`Proof.Transitive.ShimBase`)

Pure arena/watch/header/witness equivalence lemmas, `FullLitCtx`, and `FullRedCtx` supporting
`Proof.Transitive.Shim`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Transitive

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proofs.Transitive

/-! ## 1. Pure Arena, Watch, Header & Witness Bridges -/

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

theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem hdr_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    let h := toFullHdr c s
    h.max_vars.toNat = c.max_vars ∧
    h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧
    h.delayed_cap.toNat = c.delayed_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧
    h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧
    h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧
    h.propagated.toNat = s.core.propagated := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hd := c.hdel; have hs := c.hscr
  unfold dimacsBound at hm ha hw hd hs
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le
  have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le
  dsimp only [toFullHdr]
  refine ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)⟩

theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le
  have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

theorem cur_level_eq_zero_of_hdr {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end)
    (hz : (toFullHdr c s).cur_level = 0#64) : s.core.cur_level = 0 := by
  have := hdr_cur_level_toNat hlen hcl
  rw [hz] at this; exact this.symm

theorem denseHdrBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    DenseHdrBounds (toFullHdr c s) := by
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

theorem denseM6CapBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    DenseM6CapBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, hdc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact ⟨hdc ▸ c.hdel, hsc ▸ c.hscr⟩

theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (as : List ArrayFieldTag) : ArrLensOk (toFullHdr c s) as (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmd : (toFullHdr c s).min_depth.toNat = c.minDepth := by
    have hle : c.minDepth ≤ 1000 := fullMinDepthOf_le c.max_vars
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hrc : (toFullHdr c s).red_cap.toNat = c.red_cap := by
    have := c.hred; unfold dimacsBound at this
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hec : (toFullHdr c s).extend_cap.toNat = c.extend_cap := by
    have := c.hext; unfold dimacsBound at this
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  intro a _
  cases a <;> dsimp only [toArrVals, ArrVals.get, expectedArrLen]
  · rw [hmv]; exact hlen.core_ok.vals_len
  · rw [hmv]; exact hlen.core_ok.lit_mark_len
  · rw [hmv]; exact hlen.core_ok.mrk_len
  · rw [hmv]; exact hlen.core_ok.flags_len
  · rw [hmv]; exact hlen.core_ok.lvl_len
  · rw [hmv]; exact hlen.core_ok.rsns_len
  · rw [hmv]; exact hlen.core_ok.trl_len
  · rw [hmv]; exact hlen.core_ok.trail_pos_len
  · rw [hmv]; exact hlen.core_ok.tmp_len_arr
  · rw [hmv]; exact hlen.core_ok.min_clr_len_arr
  · rw [hmv]; exact hlen.core_ok.frame_trail_len
  · rw [hmv]; exact hlen.core_ok.frame_dec_len
  · rw [hmv]; exact hlen.core_ok.wvec_len
  · rw [hmv]; exact hlen.core_ok.repr_len
  · rw [hmd]; exact hlen.core_ok.min_stk_len
  · rw [hac]; exact hlen.core_ok.arena_len_arr
  · rw [hwc]; exact hlen.core_ok.wstk_len_arr
  · rw [hmv]; exact hlen.scratch_ok.walk_vals_len
  · rw [hmv]; exact hlen.scratch_ok.phases_len
  · rw [hmv]; exact hlen.scratch_ok.phases_target_len
  · rw [hmv]; exact hlen.scratch_ok.phases_best_len
  · rw [hmv]; exact hlen.scratch_ok.walk_best_len
  · rw [hmv]; exact hlen.scratch_ok.heap_len_arr
  · rw [hmv]; exact hlen.scratch_ok.pos_len
  · rw [hmv]; exact hlen.scratch_ok.shrink_stk_len
  · rw [hmv]; exact hlen.scratch_ok.q_prev_len
  · rw [hmv]; exact hlen.scratch_ok.q_next_len
  · rw [hmv]; exact hlen.scratch_ok.q_stamp_len
  · rw [hmv]; exact hlen.scratch_ok.wsort_len
  · rw [hmv]; exact hlen.scratch_ok.work_stk1_len
  · rw [hmv]; exact hlen.scratch_ok.work_stk2_len
  · rw [hmv]; exact hlen.scratch_ok.tarjan_mark_len
  · rw [hmv]; exact hlen.scratch_ok.tarjan_reach_len
  · rw [hmv]; exact hlen.scratch_ok.score_len
  · rw [hmv]; exact hlen.scratch_ok.sim_sig_len
  · exact hlen.scratch_ok.glue_used_len
  · exact hlen.scratch_ok.last_learned_len
  · rw [hdc]; exact hlen.scratch_ok.delayed_len_arr
  · rw [hrc]; exact hlen.scratch_ok.red_refs_len
  · rw [hec]; exact hlen.scratch_ok.extend_stk_len
  · rw [hsc]; exact hlen.scratch_ok.scratch_buf_len

theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : FullArenaClausesInv c F_cur k) :
    ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [arenaClauseRefs_eq_legacy] at hr
    have hwf := h.refs_wf r hr
    simp only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.shrk_term r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.lits_lt r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.entails r hr

theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena) :
    FullArenaClausesInv c F_cur k := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← arenaClauseRefs_eq_legacy] at hr
    have hwf := h.refs_wf r hr
    simp only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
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
  rw [← arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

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

theorem watchStackLayout_of_legacy {k : FullCoreState}
    (h : Proof.Spec.WatchStackLayout k) :
    Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

theorem watchStackLayout_to_legacy {k : FullCoreState}
    (h : Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Spec.WatchStackLayout k :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

theorem watchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.WatchesInv F_cur k) :
    Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩

theorem watchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.WatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩

theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact watchesInv_of_legacy h
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout,
      fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact watchesInv_to_legacy h
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_to_legacy h.layout,
      fun l hl => denseWatchSliceOk_to_legacy (h.slices l hl)⟩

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
      reason_lit_mem := fun idx hidx => by
        rw [hte] at hidx
        exact hw.reason_lit_mem idx hidx
      srch_ok := by
        dsimp only [toArrVals]
        rw [hal, arenaClauseRefs_eq_legacy]
        exact hw.bcp_ok.srch_ok }

theorem watchLargePairs_eq_arena {wstk : List (BitVec 32)} :
    ∀ rem p : Nat,
      Proof.Spec.watchLargePairs wstk p rem = Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _ => rfl
  | r + 1, p => by
    unfold Proof.Spec.watchLargePairs Spec.Arena.arenaWatchLargePairs
    by_cases hfl : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl | succ r' => exact congrArg _ (watchLargePairs_eq_arena r' (p + 2))
    · simp only [hfl, ↓reduceIte]; exact watchLargePairs_eq_arena r (p + 1)

theorem denseWatchLargeOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hb : FullBcpInv s.core) :
    DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  have hdm_eq : (toFullHdr c s).dense_mode = s.core.dense_mode := rfl
  intro hdm l hl
  have hwp := hb.watch_ok (hdm_eq ▸ hdm) l (hcv ▸ hl)
  unfold WatchLargePairsOk at hwp
  unfold Spec.Arena.arenaWatchLargePairsOk
  unfold fullArenaClauseGarbCore fullArenaHdrCore at hwp
  dsimp only [toArrVals]
  rw [hal, hcv, hoom, hrefs, ← watchLargePairs_eq_arena]
  simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOffCore, fullWatchSizeCore]
    using hwp

theorem fullBcpInv_of_dense {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c)
    (hsrch : Spec.Arena.arenaLargeSrchOk (Spec.Dense.arenaClauseRefs (toArrVals s).arena
      (toFullHdr c s).arena_len.toNat) (toArrVals s).arena)
    (hwat : DenseWatchLargeOk (toFullHdr c s) (toArrVals s)) :
    FullBcpInv s.core := by
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  have hdm_eq : (toFullHdr c s).dense_mode = s.core.dense_mode := rfl
  refine ⟨?_, fun hdm l hl => ?_⟩
  · change Spec.Arena.arenaLargeSrchOk (Spec.Dense.arenaClauseRefs s.core.arena
      (toFullHdr c s).arena_len.toNat) s.core.arena at hsrch
    rwa [hal, hrefs] at hsrch
  · have hwp := hwat (hdm_eq.symm ▸ hdm) l (hcv.symm ▸ hl)
    unfold Spec.Arena.arenaWatchLargePairsOk at hwp
    dsimp only [toArrVals] at hwp
    rw [hal, hcv, hoom, hrefs, ← watchLargePairs_eq_arena] at hwp
    unfold WatchLargePairsOk fullArenaClauseGarbCore fullArenaHdrCore
    simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOffCore, fullWatchSizeCore]
      using hwp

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

theorem fullWitnessInv_of_core {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl_le : s'.core.cur_level ≤ s'.core.trail_end)
    (hfd : ∀ L, 1 ≤ L → L ≤ s'.core.cur_level →
      (s'.core.frame_dec[L]?.getD 0#32).toNat < 2 * s'.core.cur_vars)
    (hw : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s'))
    (hwat : DenseWatchLargeOk (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s' hlen'
  have hcl := hdr_cur_level_toNat hlen' hcl_le
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by
        have ha := hw.arena; rw [hcv, hal] at ha; exact arenaClausesInv_to_legacy ha
      watches := by
        have hw' := hw.watches; rw [hcv, hal, hwl] at hw'; exact modeWatchesInv_to_legacy hw'
      cur_level_le := hcl_le
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rwa [hte, hcl] at h
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := by have h := hw.levels_inhabited; rwa [hte, hcl] at h
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rwa [hcl, hte] at h
      frame_trail_mono := by have h := hw.frame_trail_mono; rwa [hcl] at h
      frame_trail_before_lt := by have h := hw.frame_trail_before_lt; rwa [hcl] at h
      frame_dec_lt := hfd
      reason_inv := fun idx hidx => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx)
        dsimp only [toArrVals] at hrs
        rw [hcv, hal, arenaClauseRefs_eq_legacy] at hrs
        exact hrs
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte.symm ▸ hidx)
      bcp_ok := fullBcpInv_of_dense hlen' hw.srch_ok hwat }

theorem denseWatchLargeOk_of_red_agree {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hagr : ∀ a ∈ transReductionArrs, vs₂ a = vs₁ a) (hwat : DenseWatchLargeOk h vs₁) :
    DenseWatchLargeOk h vs₂ :=
  Proofs.Dense.denseWatchLargeOk_congr hwat rfl rfl rfl rfl
    (hagr .arena (by decide)) (hagr .watch_vec (by decide))
    (hagr .watch_stk (by decide))

theorem denseWatchLargeOk_of_lit_agree {c : FullCfg} {s : FullState} {vs : ArrVals}
    (hagr : ∀ a ∈ transLitArrs, (toArrVals s) a = vs a)
    (har : (toArrVals s).arena = vs.arena)
    (hwat : DenseWatchLargeOk (toFullHdr c s) vs) :
    DenseWatchLargeOk (toFullHdr c s) (toArrVals s) :=
  Proofs.Dense.denseWatchLargeOk_congr hwat rfl rfl rfl rfl har
    (hagr .watch_vec (by decide)) (hagr .watch_stk (by decide))

theorem coreWitnessInv_of_red_agree {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hagr : ∀ a ∈ transReductionArrs, vs₂ a = vs₁ a) (hw : CoreWitnessInv F0 F_cur h vs₁) :
    CoreWitnessInv F0 F_cur h vs₂ :=
  coreWitnessInv_congr_vals
    (hagr .values (by decide)) (hagr .level (by decide)) (hagr .reason (by decide))
    (hagr .trail (by decide)) (hagr .trail_pos (by decide)) (hagr .frame_trail (by decide))
    (hagr .watch_vec (by decide)) (hagr .arena (by decide)) (hagr .watch_stk (by decide)) hw

theorem coreWitnessInv_of_lit_agree {F0 : CNF Nat} {F_cur : List (List Nat)}
    {c : FullCfg} {s : FullState} {vs : ArrVals}
    (hagr : ∀ a ∈ transLitArrs, (toArrVals s) a = vs a)
    (har : (toArrVals s).arena = vs.arena)
    (hw : CoreWitnessInv F0 F_cur (toFullHdr c s) vs) :
    CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) :=
  coreWitnessInv_congr_vals
    (hagr .values (by decide)) (hagr .level (by decide)) (hagr .reason (by decide))
    (hagr .trail (by decide)) (hagr .trail_pos (by decide)) (hagr .frame_trail (by decide))
    (hagr .watch_vec (by decide)) har (hagr .watch_stk (by decide)) hw

theorem open_fullMem_arrSet {c : FullCfg} {s : FullState} {as : List ArrayFieldTag}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hnd : as.Nodup)
    (hin : ∀ a ∈ as, (toArrVals s) a = vs a)
    (hm : (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) as vs ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m) :
    (FullMem c s ⋆ R) m := by
  rw [fullMem_carve_arrSet c s as hnd]
  rw [ArrSet.congr_vals hin]
  simpa only [sep_assoc] using hm

theorem open_fullM6HdrMem_arrSet {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {as : List ArrayFieldTag} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hnd : as.Nodup)
    (hin : ∀ a ∈ as, (toArrVals s) a = vs a)
    (hm : (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      ArrSet (toFullHdr c s) as vs ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m) :
    (FullM6HdrMem c ext s ⋆ R) m := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s as hnd]
  rw [ArrSet.congr_vals hin]
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub]
  simpa only [sep_assoc] using hm

theorem reclose_arrSet_ctx {c : FullCfg} {s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr : h' = toFullHdr c s')
    (hm' : (FullMem c s' ⋆ R) m') :
    (Eq (h'.At c.hdr) ⋆ ArrSet h' as (toArrVals s') ⋆
      (ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') ⋆ c.pad) ⋆ R) m' := by
  rw [hhdr]
  rw [fullMem_carve_arrSet c s' as hnd] at hm'
  simpa only [sep_assoc] using hm'

theorem reclose_m6_arrSet_ctx {c : FullCfg} {ext' : List (BitVec 64)} {s' : FullState}
    {h' : FullHdr} {as : List ArrayFieldTag} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr : h' = toFullHdr c s')
    (hm' : (FullM6HdrMem c ext' s' ⋆ R) m') :
    (Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as (toArrVals s') ⋆
      (ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') ⋆ c.pad) ⋆ R) m' := by
  rw [hhdr]
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s' as hnd] at hm'
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm'
  simpa only [sep_assoc] using hm'

theorem legacy_m6ExtW2bPres_of_dense {ext ext' : List (BitVec 64)}
    (hlen1 : ext.length = 288) (hlen2 : ext'.length = 288)
    (h0 : ext'[0]? = ext[0]?) (hw2b : Spec.Dense.M6ExtW2bPres ext ext') :
    Proof.Spec.M6ExtW2bPres ext ext' := by
  suffices ∀ n, n ≤ 280 →
      ∃ acc : List (BitVec 64),
        acc.length = 288 ∧
        Proof.Spec.M6ExtW2bPres ext acc ∧
        (∀ j < 8 + n, acc[j]? = ext'[j]?) by
    obtain ⟨acc, hlen_acc, hpres, hagree⟩ := this 280 (Nat.le_refl _)
    have heq : acc = ext' := List.ext_getElem? fun j => by
      by_cases hj : j < 288
      · exact hagree j hj
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact heq ▸ hpres
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨ext, hlen1, Proof.Spec.M6ExtW2bPres.refl ext, fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0; exact h0.symm
    · exact (hw2b j (by omega) (by omega)).symm
  | succ k ih =>
    intro hle
    obtain ⟨acc, hlen_acc, hpres, hagree⟩ := ih (by omega)
    let v := ext'[8 + k]?.getD 0#64
    refine ⟨acc.set (8 + k) v, by simp [hlen_acc],
      hpres.trans (Proof.Spec.M6ExtW2bPres.set_ge8 v (by omega)), fun j hj => ?_⟩
    by_cases hjk : j = 8 + k
    · subst hjk
      rw [List.getElem?_set_self (by omega)]
      have hlt : 8 + k < ext'.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      simp [v, List.getElem?_eq_getElem hlt]
    · rw [List.getElem?_set_ne (Ne.symm hjk)]
      exact hagree j (by omega)

/-! ## 2. Full-State Context Invariants (`FullLitCtx` & `FullRedCtx`) -/

/-- Full-state context invariant for `kissat_transitive_reduce_literal_wp_ctx`. -/
@[expose] def FullLitCtx (c : FullCfg) (ar_ref ws1_ref : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R_ctx : Mem 64 → Prop) : Prop :=
  ∃ (s : FullState),
    hp = c.hdr ∧
    h = toFullHdr c s ∧
    (∀ a ∈ transLitArrs, (toArrVals s) a = vs a) ∧
    s.core.arena = ar_ref ∧
    vs.arena = ar_ref ∧
    s.scratch.work_stk1 = ws1_ref ∧
    s.LengthsOk c ∧
    s.core.cur_level = 0 ∧
    FullLitMarksClear c s ∧
    FullArenaVarsNodup s ∧
    FullExtScratchOk c s ∧
    R_ctx = (ArrSet h (ArrayFieldTag.all.filter (· ∉ transLitArrs)) (toArrVals s) ⋆ c.pad)

/-- Full-state context invariant for `kissat_transitive_reduction_wp_mode`. -/
@[expose] def FullRedCtx (c : FullCfg)
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R_ctx : Mem 64 → Prop) : Prop :=
  ∃ (s : FullState),
    hp = c.hdr ∧
    h = toFullHdr c s ∧
    (∀ a ∈ transReductionArrs, (toArrVals s) a = vs a) ∧
    s.LengthsOk c ∧
    s.core.dense_mode = 0#64 ∧
    s.core.cur_level ≤ s.core.trail_end ∧
    FullLitMarksClear c s ∧
    FullArenaVarsNodup s ∧
    FullExtScratchOk c s ∧
    (∀ L, 1 ≤ L → L ≤ s.core.cur_level →
      (s.core.frame_dec[L]?.getD 0#32).toNat < 2 * s.core.cur_vars) ∧
    R_ctx =
      (ArrSet h (ArrayFieldTag.all.filter (· ∉ transReductionArrs)) (toArrVals s) ⋆ c.pad)

private theorem transRedHdrStep_pres_state {c : FullCfg} {s : FullState} {h' : FullHdr}
    (hlen : s.LengthsOk c) (hstep : TransRedHdrStep (toFullHdr c s) h') :
    let s' := s.withHdr h'
    h' = toFullHdr c s' ∧
    s'.LengthsOk c ∧
    s'.core.cur_vars = s.core.cur_vars ∧
    s'.core.arena_len = s.core.arena_len ∧
    s'.core.trail_end = s.core.trail_end ∧
    s'.core.cur_level = s.core.cur_level ∧
    s'.scratch.extend_len = s.scratch.extend_len := by
  have hc : (toFullHdr c s).CfgEq h' := transRedHdrStep_cfgEq hstep
  have hs_eq : h' = toFullHdr c (s.withHdr h') := (toFullHdr_withHdr hc).symm
  have hcv : h'.cur_vars = (toFullHdr c s).cur_vars := by rw [hstep]; rfl
  have hal : h'.arena_len = (toFullHdr c s).arena_len := by rw [hstep]; rfl
  have hwl : h'.wlen = (toFullHdr c s).wlen := by rw [hstep]; rfl
  have hte : h'.trail_end = (toFullHdr c s).trail_end := by rw [hstep]; rfl
  have hpr : h'.propagated = (toFullHdr c s).propagated := by rw [hstep]; rfl
  have hcl : h'.cur_level = (toFullHdr c s).cur_level := by rw [hstep]; rfl
  have htl : h'.tmp_len = (toFullHdr c s).tmp_len := by rw [hstep]; rfl
  have hmc : h'.min_clr_len = (toFullHdr c s).min_clr_len := by rw [hstep]; rfl
  have hex : h'.extend_len = (toFullHdr c s).extend_len := by rw [hstep]; rfl
  dsimp only
  have hcv' : (s.withHdr h').core.cur_vars = s.core.cur_vars := by
    simp only [withHdr_core_cur_vars, hcv]; dsimp only [toFullHdr]; simp
  have hal' : (s.withHdr h').core.arena_len = s.core.arena_len := by
    simp only [withHdr_core_arena_len, hal]; dsimp only [toFullHdr]; simp
  have hwl' : (s.withHdr h').core.wlen = s.core.wlen := by
    simp only [withHdr_core_wlen, hwl]; dsimp only [toFullHdr]; simp
  have hte' : (s.withHdr h').core.trail_end = s.core.trail_end := by
    simp only [withHdr_core_trail_end, hte]; dsimp only [toFullHdr]; simp
  have hpr' : (s.withHdr h').core.propagated = s.core.propagated := by
    simp only [withHdr_core_propagated, hpr]; dsimp only [toFullHdr]; simp
  have hcl' : (s.withHdr h').core.cur_level = s.core.cur_level := by
    simp only [withHdr_core_cur_level, hcl]; dsimp only [toFullHdr]; simp
  have htl' : (s.withHdr h').core.tmp_len = s.core.tmp_len := by
    simp only [withHdr_core_tmp_len, htl]; dsimp only [toFullHdr]; simp
  have hmc' : (s.withHdr h').core.min_clr_len = s.core.min_clr_len := by
    simp only [withHdr_core_min_clr_len, hmc]; dsimp only [toFullHdr]; simp
  have hex' : (s.withHdr h').scratch.extend_len = s.scratch.extend_len := by
    simp only [withHdr_scratch_extend_len, hex]; dsimp only [toFullHdr]; simp
  have harr : ∀ a : ArrayField, (a.get (s.withHdr h')).length = (a.get s).length := by
    intro a; cases a <;> rfl
  have hok : (s.withHdr h').LengthsOk c :=
    lengthsOk_of_arrays hlen harr
      (by rw [hcv']; exact Nat.le_refl _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal']; exact hlen.core_ok.arena_len_le)
      (by rw [hwl']; exact hlen.core_ok.wlen_le)
      (by rw [hte', hcv']; exact hlen.core_ok.trail_end_le)
      (by rw [hpr', hte']; exact hlen.core_ok.propagated_le)
      (by rw [htl']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  exact ⟨hs_eq, hok, hcv', hal', hte', hcl', hex'⟩

private theorem fullLitCtx_set {c : FullCfg} {ar_ref ws1_ref : List (BitVec 32)}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R_ctx : Mem 64 → Prop}
    (a : ArrayField) (ha_in : a.toTag ∈ transLitArrs)
    (hne_mk : a ≠ .mrk) (hne_lm : a ≠ .lit_mark) (hne_ar : a ≠ .arena)
    (hne_ll : a ≠ .last_learned) (hne_ws : a ≠ .work_stk1)
    {xs : List (Val a.toTag.elemTy)} (hxs : xs.length = (vs a.toTag).length)
    (hcx : FullLitCtx c ar_ref ws1_ref hp h vs R_ctx) :
    FullLitCtx c ar_ref ws1_ref hp h (vs.set a.toTag xs) R_ctx := by
  rcases hcx with ⟨s, rfl, rfl, hagr, har_s0, hvs_ar0, hws1_s, hlen, hcl0, hlm, hnd, hext, rfl⟩
  let xs' : List (Val a.elemTy) := (elemTy_toTag a) ▸ xs
  let s' := a.set s xs'
  have hlen_xs' : xs'.length = xs.length := by cases a <;> rfl
  have hlen_s : xs'.length = (a.get s).length := by
    have hgt : (a.get s).length = ((toArrVals s) a.toTag).length := by cases a <;> rfl
    rw [hlen_xs', hgt, hagr a.toTag ha_in, hxs]
  have hok' : s'.LengthsOk c := by
    refine lengthsOk_of_arrays hlen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro b
      by_cases hba : b = a
      · subst hba
        have hg : (b.get (b.set s xs')).length = xs'.length := by cases b <;> rfl
        rw [hg, hlen_s]
      · have hg : (b.get (a.set s xs')).length = (b.get s).length := by
          cases a <;> cases b <;> first | exact absurd rfl hba | rfl
        exact hg
    · cases a <;> exact Nat.le_refl _
    · cases a <;> exact hlen.core_ok.cur_vars_le
    · cases a <;> exact hlen.core_ok.arena_len_le
    · cases a <;> exact hlen.core_ok.wlen_le
    · cases a <;> exact hlen.core_ok.trail_end_le
    · cases a <;> exact hlen.core_ok.propagated_le
    · cases a <;> exact hlen.core_ok.tmp_len_le
    · cases a <;> exact hlen.core_ok.min_clr_len_le
  have hhdr : toFullHdr c s = toFullHdr c s' := by cases a <;> rfl
  have hagr' : ∀ t ∈ transLitArrs, (toArrVals s') t = (vs.set a.toTag xs) t := by
    intro t ht
    by_cases hta : t = a.toTag
    · subst hta; rw [ArrVals.get_set_self]
      cases a <;> first | rfl | exact absurd ht (by decide)
    · rw [toArrVals_set_tag_ne hta, ArrVals.get_set_ne vs hta]; exact hagr t ht
  have hout' : ∀ t ∉ transLitArrs, (toArrVals s') t = (toArrVals s) t := fun t ht =>
    toArrVals_set_tag_ne (fun e => by rw [e] at ht; exact ht ha_in) s xs'
  have har_s' : s'.core.arena = ar_ref := by
    have heq : s'.core.arena = s.core.arena := by
      cases a <;> first | exact absurd rfl hne_ar | rfl
    exact heq.trans har_s0
  have hvs_ar' : (vs.set a.toTag xs).arena = ar_ref := by
    have hne_tag : ArrayFieldTag.arena ≠ a.toTag := fun e => hne_ar (by cases a <;> cases e <;> rfl)
    change (vs.set a.toTag xs).get .arena = ar_ref
    rw [ArrVals.get_set_ne vs hne_tag]; exact hvs_ar0
  have hws1' : s'.scratch.work_stk1 = ws1_ref := by
    have heq : s'.scratch.work_stk1 = s.scratch.work_stk1 := by
      cases a <;> first | exact absurd rfl hne_ws | rfl
    rw [heq, hws1_s]
  refine ⟨s', rfl, hhdr, hagr', har_s', hvs_ar', hws1', hok', by cases a <;> exact hcl0,
    ⟨by cases a <;> first | exact absurd rfl hne_mk | exact hlm.1,
     by cases a <;> first | exact absurd rfl hne_lm | exact hlm.2⟩,
    fun r hr hng => by
      have har_s : s'.core.arena = s.core.arena := by
        cases a <;> first | exact absurd rfl hne_ar | rfl
      have hal_s : s'.core.arena_len = s.core.arena_len := by cases a <;> rfl
      have hrefs : fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core := by
        unfold fullArenaClauseRefsCore; rw [har_s, hal_s]
      change r ∈ fullArenaClauseRefsCore s'.core at hr
      rw [hrefs] at hr
      dsimp only [fullArenaClauseGarb] at hng ⊢
      have : fullArenaClauseGarbCore s'.core r = fullArenaClauseGarbCore s.core r := by
        unfold fullArenaClauseGarbCore fullArenaHdrCore; rw [har_s]
      rw [this] at hng
      dsimp only [fullArenaClauseLits]
      have hlits : fullArenaClauseLitsCore s'.core r = fullArenaClauseLitsCore s.core r := by
        unfold fullArenaClauseLitsCore fullArenaClauseSizeCore; rw [har_s]
      rw [hlits]; exact hnd r hr hng,
    ⟨fun i hi => by
      have hll_s : s'.scratch.last_learned = s.scratch.last_learned := by
        cases a <;> first | exact absurd rfl hne_ll | rfl
      have har_s : s'.core.arena = s.core.arena := by
        cases a <;> first | exact absurd rfl hne_ar | rfl
      have hal_s : s'.core.arena_len = s.core.arena_len := by cases a <;> rfl
      have hrefs : fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core := by
        unfold fullArenaClauseRefsCore; rw [har_s, hal_s]
      change s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefsCore s'.core
      rw [hll_s, hrefs]; exact hext.1 i hi, by cases a <;> exact hext.2⟩, ?_⟩
  have h1 : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transLitArrs)) (toArrVals s) =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transLitArrs)) (toArrVals s') :=
    (ArrSet.congr_vals fun t ht => hout' t (by
      simp only [List.mem_filter, decide_eq_true_eq] at ht; exact ht.2)).symm
  rw [h1]

private theorem fullRedCtx_set {c : FullCfg} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R_ctx : Mem 64 → Prop} (a : ArrayField) (ha_in : a.toTag ∈ transReductionArrs)
    (hne_mk : a ≠ .mrk) (hne_lm : a ≠ .lit_mark) (hne_ar : a ≠ .arena)
    (hne_ll : a ≠ .last_learned) (hne_fd : a ≠ .frame_dec)
    {xs : List (Val a.toTag.elemTy)} (hxs : xs.length = (vs a.toTag).length)
    (hcx : FullRedCtx c hp h vs R_ctx) : FullRedCtx c hp h (vs.set a.toTag xs) R_ctx := by
  rcases hcx with ⟨s, rfl, rfl, hagr, hlen, hdm_s, hcl_le, hlm, hnd, hext, hfd, rfl⟩
  let xs' : List (Val a.elemTy) := (elemTy_toTag a) ▸ xs
  let s' := a.set s xs'
  have hlen_xs' : xs'.length = xs.length := by cases a <;> rfl
  have hlen_s : xs'.length = (a.get s).length := by
    have hgt : (a.get s).length = ((toArrVals s) a.toTag).length := by cases a <;> rfl
    rw [hlen_xs', hgt, hagr a.toTag ha_in, hxs]
  have hok' : s'.LengthsOk c := by
    refine lengthsOk_of_arrays hlen ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro b
      by_cases hba : b = a
      · subst hba
        have hg : (b.get (b.set s xs')).length = xs'.length := by cases b <;> rfl
        rw [hg, hlen_s]
      · have hg : (b.get (a.set s xs')).length = (b.get s).length := by
          cases a <;> cases b <;> first | exact absurd rfl hba | rfl
        exact hg
    · cases a <;> exact Nat.le_refl _
    · cases a <;> exact hlen.core_ok.cur_vars_le
    · cases a <;> exact hlen.core_ok.arena_len_le
    · cases a <;> exact hlen.core_ok.wlen_le
    · cases a <;> exact hlen.core_ok.trail_end_le
    · cases a <;> exact hlen.core_ok.propagated_le
    · cases a <;> exact hlen.core_ok.tmp_len_le
    · cases a <;> exact hlen.core_ok.min_clr_len_le
  have hhdr : toFullHdr c s = toFullHdr c s' := by cases a <;> rfl
  have hagr' : ∀ t ∈ transReductionArrs, (toArrVals s') t = (vs.set a.toTag xs) t := by
    intro t ht
    by_cases hta : t = a.toTag
    · subst hta; rw [ArrVals.get_set_self]
      cases a <;> first | rfl | exact absurd ht (by decide)
    · rw [toArrVals_set_tag_ne hta, ArrVals.get_set_ne vs hta]; exact hagr t ht
  have hout' : ∀ t ∉ transReductionArrs, (toArrVals s') t = (toArrVals s) t := fun t ht =>
    toArrVals_set_tag_ne (fun e => by rw [e] at ht; exact ht ha_in) s xs'
  refine ⟨s', rfl, hhdr, hagr', hok', by cases a <;> exact hdm_s, by cases a <;> exact hcl_le,
    ⟨by cases a <;> first | exact absurd rfl hne_mk | exact hlm.1,
     by cases a <;> first | exact absurd rfl hne_lm | exact hlm.2⟩,
    fun r hr hng => by
      have har_s : s'.core.arena = s.core.arena := by
        cases a <;> first | exact absurd rfl hne_ar | rfl
      have hal_s : s'.core.arena_len = s.core.arena_len := by cases a <;> rfl
      have hrefs : fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core := by
        unfold fullArenaClauseRefsCore; rw [har_s, hal_s]
      change r ∈ fullArenaClauseRefsCore s'.core at hr
      rw [hrefs] at hr
      dsimp only [fullArenaClauseGarb] at hng ⊢
      have : fullArenaClauseGarbCore s'.core r = fullArenaClauseGarbCore s.core r := by
        unfold fullArenaClauseGarbCore fullArenaHdrCore; rw [har_s]
      rw [this] at hng
      dsimp only [fullArenaClauseLits]
      have hlits : fullArenaClauseLitsCore s'.core r = fullArenaClauseLitsCore s.core r := by
        unfold fullArenaClauseLitsCore fullArenaClauseSizeCore; rw [har_s]
      rw [hlits]; exact hnd r hr hng,
    ⟨fun i hi => by
      have hll_s : s'.scratch.last_learned = s.scratch.last_learned := by
        cases a <;> first | exact absurd rfl hne_ll | rfl
      have har_s : s'.core.arena = s.core.arena := by
        cases a <;> first | exact absurd rfl hne_ar | rfl
      have hal_s : s'.core.arena_len = s.core.arena_len := by cases a <;> rfl
      have hrefs : fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core := by
        unfold fullArenaClauseRefsCore; rw [har_s, hal_s]
      change s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefsCore s'.core
      rw [hll_s, hrefs]; exact hext.1 i hi, by cases a <;> exact hext.2⟩,
    fun L h1 hL => by
      have h1_eq : s'.core.cur_level = s.core.cur_level := by cases a <;> rfl
      have h2_eq : s'.core.cur_vars = s.core.cur_vars := by cases a <;> rfl
      have hfd_eq : s'.core.frame_dec = s.core.frame_dec := by
        cases a <;> first | exact absurd rfl hne_fd | rfl
      rw [h1_eq] at hL; rw [h2_eq, hfd_eq]; exact hfd L h1 hL, ?_⟩
  have h1 :
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transReductionArrs)) (toArrVals s) =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transReductionArrs)) (toArrVals s') :=
    (ArrSet.congr_vals fun t ht => hout' t (by
      simp only [List.mem_filter, decide_eq_true_eq] at ht; exact ht.2)).symm
  rw [h1]

theorem transLitCtxOk_full (c : FullCfg) (ar_ref ws1_ref : List (BitVec 32)) :
    TransLitCtxOk (FullLitCtx c ar_ref ws1_ref) := by
  refine
    { hdr_step := ?_
      set_flags := fun hxs hcx =>
        fullLitCtx_set .flags (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx
      set_trail := fun hxs hcx =>
        fullLitCtx_set .trl (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx
      set_watch_vec := fun hxs hcx =>
        fullLitCtx_set .wvec (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx
      set_watch_stk := fun hxs hcx =>
        fullLitCtx_set .wstk (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx }
  rintro hp h h' vs R_ctx hstep
    ⟨s, rfl, rfl, hagr, har_s0, hvs_ar0, hws1_s, hlen, hcl0, hlm, hnd, hext, rfl⟩
  have hrstep := transRedHdrStep_of_transLit hstep
  obtain ⟨hs_eq, hok', _, hal', _, hcl', hex'⟩ := transRedHdrStep_pres_state hlen hrstep
  have hc := transRedHdrStep_cfgEq hrstep
  have hnd' : FullArenaVarsNodup (s.withHdr h') := fun r hr hng => by
    change r ∈ fullArenaClauseRefsCore (s.withHdr h').core at hr
    unfold fullArenaClauseRefsCore at hr; rw [hal'] at hr
    exact hnd r hr hng
  have hll' : FullLastLearnedWf (s.withHdr h') := fun i hi => by
    change (s.withHdr h').scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((s.withHdr h').scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈
        fullArenaClauseRefsCore (s.withHdr h').core
    unfold fullArenaClauseRefsCore; rw [hal']
    exact hext.1 i hi
  refine ⟨s.withHdr h', rfl, hs_eq, fun a ha => by rw [toArrVals_withHdr]; exact hagr a ha,
    har_s0, hvs_ar0, hws1_s, hok', hcl'.trans hcl0, hlm, hnd', ⟨hll', hex'.symm ▸ hext.2⟩, ?_⟩
  rw [ArrSet.congr_hdr hc, toArrVals_withHdr]

theorem transRedCtxOk_full (c : FullCfg) : TransRedCtxOk (FullRedCtx c) := by
  refine
    { hdr_step := ?_
      set_flags := fun hxs hcx =>
        fullRedCtx_set .flags (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx
      set_trail := fun hxs hcx =>
        fullRedCtx_set .trl (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx
      set_watch_vec := fun hxs hcx =>
        fullRedCtx_set .wvec (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx
      set_watch_stk := fun hxs hcx =>
        fullRedCtx_set .wstk (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx
      set_work_stk1 := fun hxs hcx =>
        fullRedCtx_set .work_stk1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) hxs hcx }
  rintro hp h h' vs R_ctx hstep ⟨s, rfl, rfl, hagr, hlen, hdm_s, hcl_le, hlm, hnd, hext, hfd, rfl⟩
  obtain ⟨hs_eq, hok', hcv', hal', hte', hcl', hex'⟩ := transRedHdrStep_pres_state hlen hstep
  have hc := transRedHdrStep_cfgEq hstep
  have hdm' : (s.withHdr h').core.dense_mode = s.core.dense_mode := by
    have : h'.dense_mode = (toFullHdr c s).dense_mode := by rw [hstep]; rfl
    simp only [withHdr_core_dense_mode, this]; rfl
  have hnd' : FullArenaVarsNodup (s.withHdr h') := fun r hr hng => by
    change r ∈ fullArenaClauseRefsCore (s.withHdr h').core at hr
    unfold fullArenaClauseRefsCore at hr; rw [hal'] at hr
    exact hnd r hr hng
  have hll' : FullLastLearnedWf (s.withHdr h') := fun i hi => by
    change (s.withHdr h').scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((s.withHdr h').scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈
        fullArenaClauseRefsCore (s.withHdr h').core
    unfold fullArenaClauseRefsCore; rw [hal']
    exact hext.1 i hi
  refine ⟨s.withHdr h', rfl, hs_eq, fun a ha => by rw [toArrVals_withHdr]; exact hagr a ha,
    hok', hdm'.trans hdm_s, hcl'.symm ▸ hte'.symm ▸ hcl_le, hlm, hnd',
    ⟨hll', hex'.symm ▸ hext.2⟩, fun L h1 hL => ?_, ?_⟩
  · rw [hcl'] at hL; rw [hcv']; exact hfd L h1 hL
  · rw [ArrSet.congr_hdr hc, toArrVals_withHdr]

end LeanQbe.T.Examples.Kissat.Proof.Transitive
