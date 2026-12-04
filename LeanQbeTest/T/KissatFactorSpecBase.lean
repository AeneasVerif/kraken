/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Examples.Kissat.Proof.Factor.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Helpers for `KissatFactorSpecTest` (`KissatFactorSpecBase`)

Pure arena/watch/header/witness/BVA bridge lemmas and universal array-patch helpers shared by
`LeanQbeTest.T.KissatFactorSpecTest`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.KissatFactorSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 2. Pure Projection Equalities & Shared Legacy-Bridge Infrastructure -/

theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_legacy ar alen (p + 1) fuel
      · rfl
    · rfl

theorem arenaNextOff_eq_legacy (ar : List (BitVec 32)) (alen cref : Nat) :
    arenaNextOff ar alen cref = fullArenaNextOff ar alen cref := by
  unfold arenaNextOff fullArenaNextOff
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

theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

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

theorem factorHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : FactorHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, hac, hwc, _, hsc, hcv, hal, hwl, hte, hpr⟩ := hdr_toNat_eqs c s hlen
  refine
    { max_vars_lt := hmv ▸ c.hmaxv, arena_cap_lt := hac ▸ c.harena
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le
      scratch_cap_lt := by
        rw [hsc]; have := c.hscr; unfold dimacsBound at *; omega }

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
      | exact hlen.core_ok.vals_len | exact hlen.core_ok.lit_mark_len | exact hlen.core_ok.mrk_len
      | exact hlen.core_ok.flags_len | exact hlen.core_ok.lvl_len | exact hlen.core_ok.rsns_len
      | exact hlen.core_ok.trl_len | exact hlen.core_ok.trail_pos_len
      | exact hlen.core_ok.tmp_len_arr | exact hlen.core_ok.min_clr_len_arr
      | exact hlen.core_ok.frame_trail_len | exact hlen.core_ok.frame_dec_len
      | exact hlen.core_ok.wvec_len | exact hlen.core_ok.repr_len | exact hlen.core_ok.min_stk_len
      | exact hlen.core_ok.arena_len_arr | exact hlen.core_ok.wstk_len_arr
      | exact hlen.scratch_ok.walk_vals_len | exact hlen.scratch_ok.phases_len
      | exact hlen.scratch_ok.phases_target_len | exact hlen.scratch_ok.phases_best_len
      | exact hlen.scratch_ok.walk_best_len | exact hlen.scratch_ok.heap_len_arr
      | exact hlen.scratch_ok.pos_len | exact hlen.scratch_ok.shrink_stk_len
      | exact hlen.scratch_ok.q_prev_len | exact hlen.scratch_ok.q_next_len
      | exact hlen.scratch_ok.q_stamp_len | exact hlen.scratch_ok.wsort_len
      | exact hlen.scratch_ok.work_stk1_len | exact hlen.scratch_ok.work_stk2_len
      | exact hlen.scratch_ok.tarjan_mark_len | exact hlen.scratch_ok.tarjan_reach_len
      | exact hlen.scratch_ok.score_len | exact hlen.scratch_ok.sim_sig_len
      | exact hlen.scratch_ok.glue_used_len | exact hlen.scratch_ok.last_learned_len
      | exact hlen.scratch_ok.delayed_len_arr | exact hlen.scratch_ok.red_refs_len
      | exact hlen.scratch_ok.extend_stk_len | exact hlen.scratch_ok.scratch_buf_len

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

theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨⟨h.layout.bounds, h.layout.pos_off, h.layout.disjoint, h.layout.no_sentinel⟩,
      fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨⟨h.layout.bounds, h.layout.pos_off, h.layout.disjoint, h.layout.no_sentinel⟩,
      fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨⟨h.layout.bounds, h.layout.pos_off, h.layout.disjoint, h.layout.no_sentinel⟩,
      fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨⟨h.layout.bounds, h.layout.pos_off, h.layout.disjoint, h.layout.no_sentinel⟩,
      fun l hl => denseWatchSliceOk_to_legacy (h.slices l hl)⟩

theorem factorWatchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.FactorWatchSliceOk F_cur k lit p rem) :
    Spec.Watch.FactorWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 _ ih =>
    exact .occ h1 h2 h3 ((arenaClauseRefs_eq_legacy k).symm ▸ h4) ih

theorem factorWatchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Watch.FactorWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.FactorWatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 _ ih =>
    exact .occ h1 h2 h3 ((arenaClauseRefs_eq_legacy k) ▸ h4) ih

theorem factorWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.FactorWatchesInv F_cur k) :
    Spec.Watch.FactorWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨⟨h.layout.bounds, h.layout.pos_off, h.layout.disjoint, h.layout.no_sentinel⟩,
    fun l hl => factorWatchSliceOk_of_legacy (h.slices l hl)⟩

theorem factorWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Watch.FactorWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.FactorWatchesInv F_cur k :=
  ⟨⟨h.layout.bounds, h.layout.pos_off, h.layout.disjoint, h.layout.no_sentinel⟩,
    fun l hl => factorWatchSliceOk_to_legacy (h.slices l hl)⟩

theorem stripWatches_watchesInv (F_cur : List (List Nat)) (k : FullCoreState) :
    Proof.Spec.ModeWatchesInv F_cur k.stripWatches := by
  have hdm : k.stripWatches.dense_mode = 0#64 := rfl
  simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l _; simp [fullWatchOffCore, fullWatchSizeCore, FullCoreState.stripWatches]
  · intro l _ hpos; simp [fullWatchSizeCore, FullCoreState.stripWatches] at hpos
  · intro l1 _ _ _ _ hp1; simp [fullWatchSizeCore, FullCoreState.stripWatches] at hp1
  · intro l _ idx hidx; simp [fullWatchSizeCore, FullCoreState.stripWatches] at hidx
  · intro l _; simp [fullWatchSizeCore, FullCoreState.stripWatches]; exact .empty

theorem factorWitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hcl : s.core.cur_level = 0)
    (hw : FullFactorWitnessInv c F0 F_cur s.core) :
    FactorWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl]
  have hlvl0 : ∀ i < s.core.trail_end,
      (s.core.lvl[(s.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have hle := hw.base.lvl_le i hi
    dsimp only [FullCoreState.stripWatches] at hle
    change _ ≤ s.core.cur_level at hle; omega
  exact
    { cur_level_zero := hcl_bv
      ext_sound := hcv ▸ hw.base.ext_sound
      inconsistent_sound := hw.base.inconsistent_sound
      arena := by
        rw [hcv, hal]; exact arenaClausesInv_of_legacy (k := s.core.stripWatches) hw.base.arena
      watches := by
        rw [hcv, hal, hwl]; exact factorWatchesInv_of_legacy hw.watches
      trail_lits_lt := by rw [hte, hcv]; exact hw.base.trail_lits_lt
      trail_vars_nodup := by rw [hte]; exact hw.base.trail_vars_nodup
      vals_domain := by rw [hcv]; exact hw.base.vals_domain
      vals_true_iff := by rw [hcv, hte]; exact hw.base.vals_true_iff
      vals_false_iff := by rw [hcv, hte]; exact hw.base.vals_false_iff
      lvl_zero := fun i hi => hlvl0 i (hte ▸ hi)
      level0_sound := fun i hi =>
        hw.base.level0_sound i (hte ▸ hi) (hlvl0 i (hte ▸ hi))
      trail_pos_inv := by rw [hte]; exact hw.base.trail_pos_inv
      level0_rsn_none := fun i hi =>
        hw.base.level0_rsn_none i (hte ▸ hi) (hlvl0 i (hte ▸ hi))
      srch_ok := by
        dsimp only [toArrVals]
        rw [hal]
        change arenaLargeSrchOk
          (arenaClauseRefs s.core.stripWatches.arena s.core.stripWatches.arena_len)
          s.core.stripWatches.arena
        rw [arenaClauseRefs_eq_legacy (k := s.core.stripWatches)]
        exact hw.base.bcp_ok.srch_ok }

theorem factorWitnessInv_to_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s' : FullState} (hlen' : s'.LengthsOk c) (hcl0 : s'.core.cur_level = 0)
    (hft0 : ∀ L ≤ 0, (s'.core.frame_trail[L]?.getD 0#32).toNat ≤ s'.core.trail_end)
    (hw : FactorWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullFactorWitnessInv c F0 F_cur s'.core := by
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s' hlen'
  have hlvl0 : ∀ i < s'.core.trail_end,
      (s'.core.lvl[(s'.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi =>
    hw.lvl_zero i (hte.symm ▸ hi)
  have hbase : FullWitnessInv c F0 F_cur s'.core.stripWatches :=
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by
        have ha := hw.arena; rw [hcv, hal] at ha
        exact arenaClausesInv_to_legacy (k := s'.core.stripWatches) ha
      watches := stripWatches_watchesInv F_cur s'.core
      bcp_ok :=
        { srch_ok := fun r hr hng => by
            have hsr := hw.srch_ok r
              (by dsimp only [toArrVals]; rw [hal]
                  change r ∈ arenaClauseRefs s'.core.stripWatches.arena
                    s'.core.stripWatches.arena_len
                  rw [arenaClauseRefs_eq_legacy (k := s'.core.stripWatches)]
                  exact hr)
              (by simpa only [toArrVals, FullCoreState.stripWatches, fullArenaClauseGarbCore,
                  fullArenaHdrCore] using hng)
            exact ⟨by simpa only [toArrVals, FullCoreState.stripWatches] using hsr.1,
              by simpa only [toArrVals, FullCoreState.stripWatches,
                fullArenaClauseSizeCore] using hsr.2⟩
          watch_ok := fun _ _ _ =>
            ⟨by simp [fullWatchSizeCore, FullCoreState.stripWatches, watchLargePairs],
             fun pr hmem => by
               simp [fullWatchSizeCore, FullCoreState.stripWatches, watchLargePairs] at hmem⟩ }
      cur_level_le := by
        dsimp only [FullCoreState.stripWatches]
        change s'.core.cur_level ≤ s'.core.trail_end; omega
      trail_lits_lt := by
        dsimp only [FullCoreState.stripWatches]
        have := hw.trail_lits_lt; rwa [hte, hcv] at this
      trail_vars_nodup := by
        dsimp only [FullCoreState.stripWatches]
        have := hw.trail_vars_nodup; rwa [hte] at this
      vals_domain := by
        dsimp only [FullCoreState.stripWatches]
        have := hw.vals_domain; rwa [hcv] at this
      vals_true_iff := by
        dsimp only [FullCoreState.stripWatches]
        have := hw.vals_true_iff; rwa [hcv, hte] at this
      vals_false_iff := by
        dsimp only [FullCoreState.stripWatches]
        have := hw.vals_false_iff; rwa [hcv, hte] at this
      lvl_le := fun i hi => by
        dsimp only [FullCoreState.stripWatches] at hi ⊢
        change _ ≤ s'.core.cur_level; rw [hlvl0 i hi]; exact Nat.zero_le _
      dec_earliest := fun _ j _ hj _ hdec => by
        dsimp only [FullCoreState.stripWatches] at hj hdec
        have := hlvl0 j hj; omega
      levels_inhabited := fun L h1 h2 => by
        dsimp only [FullCoreState.stripWatches] at h2; omega
      level0_sound := fun i hi _ => by
        dsimp only [FullCoreState.stripWatches] at hi ⊢
        exact hw.level0_sound i (hte.symm ▸ hi)
      trail_pos_inv := by
        dsimp only [FullCoreState.stripWatches]
        have := hw.trail_pos_inv; rwa [hte] at this
      level0_rsn_none := fun i hi _ => by
        dsimp only [FullCoreState.stripWatches] at hi ⊢
        exact hw.level0_rsn_none i (hte.symm ▸ hi)
      frame_trail_lt := fun L hL => by
        dsimp only [FullCoreState.stripWatches] at hL ⊢
        exact hft0 L (by omega)
      frame_trail_mono := fun L1 L2 h12 h2 => by
        dsimp only [FullCoreState.stripWatches] at h2 ⊢
        have : L1 = L2 := by omega
        rw [this]; exact Nat.le_refl _
      frame_trail_before_lt := fun L h1 h2 => by
        dsimp only [FullCoreState.stripWatches] at h2; omega
      frame_dec_lt := fun L h1 h2 => by
        dsimp only [FullCoreState.stripWatches] at h2; omega
      reason_inv := fun idx hidx hne => by
        dsimp only [FullCoreState.stripWatches] at hidx hne
        exact absurd (hw.level0_rsn_none idx (hte.symm ▸ hidx)) hne
      reason_lit_mem := fun idx hidx hne _ => by
        dsimp only [FullCoreState.stripWatches] at hidx hne
        exact absurd (hw.level0_rsn_none idx (hte.symm ▸ hidx)) hne }
  exact ⟨hbase, by
    have hwat := hw.watches; rw [hcv, hal, hwl] at hwat; exact factorWatchesInv_to_legacy hwat⟩

theorem level0WitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hcl : s.core.cur_level = 0)
    (hw : FullWitnessInv c F0 F_cur s.core) :
    Level0WitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl]
  have hlvl0 : ∀ i < s.core.trail_end,
      (s.core.lvl[(s.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi => by
    have hle := hw.lvl_le i hi; omega
  exact
    { cur_level_zero := hcl_bv
      ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw.arena
      watches := by rw [hcv, hal, hwl]; exact modeWatchesInv_of_legacy hw.watches
      trail_lits_lt := by rw [hte, hcv]; exact hw.trail_lits_lt
      trail_vars_nodup := by rw [hte]; exact hw.trail_vars_nodup
      vals_domain := by rw [hcv]; exact hw.vals_domain
      vals_true_iff := by rw [hcv, hte]; exact hw.vals_true_iff
      vals_false_iff := by rw [hcv, hte]; exact hw.vals_false_iff
      lvl_zero := fun i hi => hlvl0 i (hte ▸ hi)
      level0_sound := fun i hi => hw.level0_sound i (hte ▸ hi) (hlvl0 i (hte ▸ hi))
      trail_pos_inv := by rw [hte]; exact hw.trail_pos_inv
      level0_rsn_none := fun i hi => hw.level0_rsn_none i (hte ▸ hi) (hlvl0 i (hte ▸ hi))
      srch_ok := by
        dsimp only [toArrVals]
        change arenaLargeSrchOk (arenaClauseRefs s.core.arena (toFullHdr c s).arena_len.toNat)
          s.core.arena
        rw [hal, arenaClauseRefs_eq_legacy (k := s.core)]
        exact hw.bcp_ok.srch_ok }

theorem level0WitnessInv_to_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s' : FullState} (hlen' : s'.LengthsOk c) (hcl0 : s'.core.cur_level = 0)
    (hft0 : ∀ L ≤ 0, (s'.core.frame_trail[L]?.getD 0#32).toNat ≤ s'.core.trail_end)
    (hwat : DenseWatchLargeOk (toFullHdr c s') (toArrVals s'))
    (hw : Level0WitnessInv F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s' hlen'
  have hlvl0 : ∀ i < s'.core.trail_end,
      (s'.core.lvl[(s'.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := fun i hi =>
    hw.lvl_zero i (hte.symm ▸ hi)
  exact
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by have ha := hw.arena; rw [hcv, hal] at ha; exact arenaClausesInv_to_legacy ha
      watches := by
        have hw' := hw.watches; rw [hcv, hal, hwl] at hw'; exact modeWatchesInv_to_legacy hw'
      bcp_ok := Proof.Dense.Shim.fullBcpInv_of_dense hlen' hw.srch_ok hwat
      cur_level_le := by omega
      trail_lits_lt := by have := hw.trail_lits_lt; rwa [hte, hcv] at this
      trail_vars_nodup := by have := hw.trail_vars_nodup; rwa [hte] at this
      vals_domain := by have := hw.vals_domain; rwa [hcv] at this
      vals_true_iff := by have := hw.vals_true_iff; rwa [hcv, hte] at this
      vals_false_iff := by have := hw.vals_false_iff; rwa [hcv, hte] at this
      lvl_le := fun i hi => by rw [hlvl0 i hi]; exact Nat.zero_le _
      dec_earliest := fun _ j _ hj _ _ => by have := hlvl0 j hj; omega
      levels_inhabited := fun L _ _ => by omega
      level0_sound := fun i hi _ => hw.level0_sound i (hte.symm ▸ hi)
      trail_pos_inv := by have := hw.trail_pos_inv; rwa [hte] at this
      level0_rsn_none := fun i hi _ => hw.level0_rsn_none i (hte.symm ▸ hi)
      frame_trail_lt := fun L hL => hft0 L (by omega)
      frame_trail_mono := fun L1 L2 _ _ => by rw [show L1 = L2 by omega]; exact Nat.le_refl _
      frame_trail_before_lt := fun _ _ _ => by omega
      frame_dec_lt := fun _ _ _ => by omega
      reason_inv := fun idx hidx hne => absurd (hw.level0_rsn_none idx (hte.symm ▸ hidx)) hne
      reason_lit_mem := fun idx hidx hne _ =>
        absurd (hw.level0_rsn_none idx (hte.symm ▸ hidx)) hne }

@[expose] def patchAllArrVals (s : FullState) (vs : ArrVals) : FullState :=
  { core := { s.core with
      vals := vs.values, lit_mark := vs.lit_mark, mrk := vs.mark, flags := vs.flags
      lvl := vs.level, rsns := vs.reason, trl := vs.trail, trail_pos := vs.trail_pos
      tmp := vs.tmp_lits, min_clr := vs.min_clr, frame_trail := vs.frame_trail
      frame_dec := vs.frame_dec, wvec := vs.watch_vec, repr := vs.repr
      min_stk := vs.min_stk, arena := vs.arena, wstk := vs.watch_stk }
    scratch := { s.scratch with
      walk_vals := vs.walk_vals, phases := vs.phases, phases_target := vs.phases_target
      phases_best := vs.phases_best, walk_best := vs.walk_best, heap := vs.heap, pos := vs.pos
      shrink_stk := vs.shrink_stk, q_prev := vs.q_prev, q_next := vs.q_next
      q_stamp := vs.q_stamp, wsort := vs.wsort, work_stk1 := vs.work_stk1
      work_stk2 := vs.work_stk2, tarjan_mark := vs.tarjan_mark, tarjan_reach := vs.tarjan_reach
      score := vs.score, sim_sig := vs.sim_sig, glue_used := vs.glue_used
      last_learned := vs.last_learned, delayed := vs.delayed, red_refs := vs.red_refs
      extend_stk := vs.extend_stk, scratch_buf := vs.scratch_buf } }

theorem toArrVals_patchAllArrVals (s : FullState) (vs : ArrVals) :
    toArrVals (patchAllArrVals s vs) = vs := by cases vs; rfl

@[expose] def mergeArrVals (as : List ArrayFieldTag) (vs0 vs1 : ArrVals) : ArrVals where
  values := if .values ∈ as then vs1.values else vs0.values
  lit_mark := if .lit_mark ∈ as then vs1.lit_mark else vs0.lit_mark
  mark := if .mark ∈ as then vs1.mark else vs0.mark
  flags := if .flags ∈ as then vs1.flags else vs0.flags
  level := if .level ∈ as then vs1.level else vs0.level
  reason := if .reason ∈ as then vs1.reason else vs0.reason
  trail := if .trail ∈ as then vs1.trail else vs0.trail
  trail_pos := if .trail_pos ∈ as then vs1.trail_pos else vs0.trail_pos
  tmp_lits := if .tmp_lits ∈ as then vs1.tmp_lits else vs0.tmp_lits
  min_clr := if .min_clr ∈ as then vs1.min_clr else vs0.min_clr
  frame_trail := if .frame_trail ∈ as then vs1.frame_trail else vs0.frame_trail
  frame_dec := if .frame_dec ∈ as then vs1.frame_dec else vs0.frame_dec
  watch_vec := if .watch_vec ∈ as then vs1.watch_vec else vs0.watch_vec
  repr := if .repr ∈ as then vs1.repr else vs0.repr
  min_stk := if .min_stk ∈ as then vs1.min_stk else vs0.min_stk
  arena := if .arena ∈ as then vs1.arena else vs0.arena
  watch_stk := if .watch_stk ∈ as then vs1.watch_stk else vs0.watch_stk
  walk_vals := if .walk_vals ∈ as then vs1.walk_vals else vs0.walk_vals
  phases := if .phases ∈ as then vs1.phases else vs0.phases
  phases_target := if .phases_target ∈ as then vs1.phases_target else vs0.phases_target
  phases_best := if .phases_best ∈ as then vs1.phases_best else vs0.phases_best
  walk_best := if .walk_best ∈ as then vs1.walk_best else vs0.walk_best
  heap := if .heap ∈ as then vs1.heap else vs0.heap
  pos := if .pos ∈ as then vs1.pos else vs0.pos
  shrink_stk := if .shrink_stk ∈ as then vs1.shrink_stk else vs0.shrink_stk
  q_prev := if .q_prev ∈ as then vs1.q_prev else vs0.q_prev
  q_next := if .q_next ∈ as then vs1.q_next else vs0.q_next
  q_stamp := if .q_stamp ∈ as then vs1.q_stamp else vs0.q_stamp
  wsort := if .wsort ∈ as then vs1.wsort else vs0.wsort
  work_stk1 := if .work_stk1 ∈ as then vs1.work_stk1 else vs0.work_stk1
  work_stk2 := if .work_stk2 ∈ as then vs1.work_stk2 else vs0.work_stk2
  tarjan_mark := if .tarjan_mark ∈ as then vs1.tarjan_mark else vs0.tarjan_mark
  tarjan_reach := if .tarjan_reach ∈ as then vs1.tarjan_reach else vs0.tarjan_reach
  score := if .score ∈ as then vs1.score else vs0.score
  sim_sig := if .sim_sig ∈ as then vs1.sim_sig else vs0.sim_sig
  glue_used := if .glue_used ∈ as then vs1.glue_used else vs0.glue_used
  last_learned := if .last_learned ∈ as then vs1.last_learned else vs0.last_learned
  delayed := if .delayed ∈ as then vs1.delayed else vs0.delayed
  red_refs := if .red_refs ∈ as then vs1.red_refs else vs0.red_refs
  extend_stk := if .extend_stk ∈ as then vs1.extend_stk else vs0.extend_stk
  scratch_buf := if .scratch_buf ∈ as then vs1.scratch_buf else vs0.scratch_buf

theorem mergeArrVals_in {as : List ArrayFieldTag} {vs0 vs1 : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) : (mergeArrVals as vs0 vs1) a = vs1 a := by
  cases a <;> (dsimp only [mergeArrVals, ArrVals.get]; split <;> first | rfl | contradiction)

theorem mergeArrVals_out {as : List ArrayFieldTag} {vs0 vs1 : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ as) : (mergeArrVals as vs0 vs1) a = vs0 a := by
  cases a <;> (dsimp only [mergeArrVals, ArrVals.get]; split <;> first | rfl | contradiction)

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

theorem lengthsOk_of_factorArrSet {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hcfg : (toFullHdr c s).CfgEq h')
    (hcv_ge : h'.cur_vars.toNat ≥ s.core.cur_vars)
    (hcv_le : h'.cur_vars.toNat ≤ h'.max_vars.toNat)
    (hal_le : h'.arena_len.toNat ≤ h'.arena_cap.toNat)
    (hwl_le : h'.wlen.toNat ≤ h'.wcap.toNat)
    (hte_le : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hpr_le : h'.propagated.toNat ≤ h'.trail_end.toNat)
    (htl_eq : h'.tmp_len = (toFullHdr c s).tmp_len)
    (hmc_eq : h'.min_clr_len = (toFullHdr c s).min_clr_len)
    (hlens' : ArrLensOk h' as vs')
    (hcv0 : s0.core.cur_vars = s.core.cur_vars)
    (hal0 : s0.core.arena_len = s.core.arena_len)
    (hwl0 : s0.core.wlen = s.core.wlen)
    (hte0 : s0.core.trail_end = s.core.trail_end)
    (hpr0 : s0.core.propagated = s.core.propagated)
    (htl0 : s0.core.tmp_len = s.core.tmp_len)
    (hmc0 : s0.core.min_clr_len = s.core.min_clr_len)
    (hin : ∀ a ∈ as, (toArrVals (s0.withHdr h')) a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals (s0.withHdr h')) a = (toArrVals s) a) :
    (s0.withHdr h').LengthsOk c ∧
    (s0.withHdr h').core.cur_vars = h'.cur_vars.toNat ∧
    (s0.withHdr h').core.arena_len = h'.arena_len.toNat ∧
    (s0.withHdr h').core.wlen = h'.wlen.toNat ∧
    (s0.withHdr h').core.trail_end = h'.trail_end.toNat ∧
    (s0.withHdr h').core.propagated = h'.propagated.toNat := by
  let s' := s0.withHdr h'
  obtain ⟨hmv, hac, hwc, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmx := c.hmaxv; have har := c.harena; have hwc_lt := c.hwcap
  unfold dimacsBound at hmx har hwc_lt
  have hcv_s : s.core.cur_vars < 2 ^ 64 := by have := hlen.core_ok.cur_vars_le; omega
  have hal_s : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
  have hwl_s : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
  have hte_s : s.core.trail_end < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  have hpr_s : s.core.propagated < 2 ^ 64 := by have := hlen.core_ok.propagated_le; omega
  have hcv' : s'.core.cur_vars = h'.cur_vars.toNat := by
    simp only [s', withHdr_core_cur_vars, hcv0]; exact keep_nat_eq hcv_s h'.cur_vars
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', withHdr_core_arena_len, hal0]; exact keep_nat_eq hal_s h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', withHdr_core_wlen, hwl0]; exact keep_nat_eq hwl_s h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', withHdr_core_trail_end, hte0]; exact keep_nat_eq hte_s h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', withHdr_core_propagated, hpr0]; exact keep_nat_eq hpr_s h'.propagated
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', withHdr_core_tmp_len, htl0, htl_eq]; dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', withHdr_core_min_clr_len, hmc0, hmc_eq]; dsimp only [toFullHdr]; simp
  have hmv_nat : h'.max_vars.toNat = c.max_vars :=
    (congrArg (fun x : FullHdrCfg => x.max_vars.toNat) hcfg).trans hmv
  have hac_nat : h'.arena_cap.toNat = c.arena_cap :=
    (congrArg (fun x : FullHdrCfg => x.arena_cap.toNat) hcfg).trans hac
  have hwc_nat : h'.wcap.toNat = c.wcap :=
    (congrArg (fun x : FullHdrCfg => x.wcap.toNat) hcfg).trans hwc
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
    lengthsOk_of_arrays hlen harr (by omega)
      (by rw [hcv', ← hmv_nat]; exact hcv_le)
      (by rw [hal', ← hac_nat]; exact hal_le)
      (by rw [hwl', ← hwc_nat]; exact hwl_le)
      (by rw [hte', hcv']; exact hte_le)
      (by rw [hpr', hte']; exact hpr_le)
      (by rw [htl']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  exact ⟨hok, hcv', hal', hwl', hte', hpr'⟩

theorem lengthsOk_of_arrPatch {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hcfg : (toFullHdr c s).CfgEq h') (hlens' : ArrLensOk h' as vs')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hcv0 : s'.core.cur_vars = s.core.cur_vars)
    (hal0 : s'.core.arena_len = s.core.arena_len)
    (hwl0 : s'.core.wlen = s.core.wlen)
    (hte0 : s'.core.trail_end = s.core.trail_end)
    (hpr0 : s'.core.propagated = s.core.propagated)
    (htl0 : s'.core.tmp_len = s.core.tmp_len)
    (hmc0 : s'.core.min_clr_len = s.core.min_clr_len) : s'.LengthsOk c := by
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
  exact lengthsOk_of_arrays hlen harr
    (by rw [hcv0]; exact Nat.le_refl _) (by rw [hcv0]; exact hlen.core_ok.cur_vars_le)
    (by rw [hal0]; exact hlen.core_ok.arena_len_le) (by rw [hwl0]; exact hlen.core_ok.wlen_le)
    (by rw [hte0, hcv0]; exact hlen.core_ok.trail_end_le)
    (by rw [hpr0, hte0]; exact hlen.core_ok.propagated_le)
    (by rw [htl0]; exact hlen.core_ok.tmp_len_le)
    (by rw [hmc0]; exact hlen.core_ok.min_clr_len_le)

theorem level0WitnessInv_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs1 vs2 : ArrVals}
    (har : vs2.arena = vs1.arena) (hwv : vs2.watch_vec = vs1.watch_vec)
    (hws : vs2.watch_stk = vs1.watch_stk) (htr : vs2.trail = vs1.trail)
    (hvl : vs2.values = vs1.values) (hlv : vs2.level = vs1.level)
    (htp : vs2.trail_pos = vs1.trail_pos) (hrs : vs2.reason = vs1.reason)
    (hw : Level0WitnessInv F0 F_cur h vs1) : Level0WitnessInv F0 F_cur h vs2 :=
  { cur_level_zero := hw.cur_level_zero
    ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := har ▸ hw.arena
    watches := har ▸ hwv ▸ hws ▸ hw.watches
    trail_lits_lt := htr ▸ hw.trail_lits_lt
    trail_vars_nodup := htr ▸ hw.trail_vars_nodup
    vals_domain := hvl ▸ hw.vals_domain
    vals_true_iff := hvl ▸ htr ▸ hw.vals_true_iff
    vals_false_iff := hvl ▸ htr ▸ hw.vals_false_iff
    lvl_zero := hlv ▸ htr ▸ hw.lvl_zero
    level0_sound := htr ▸ hw.level0_sound
    trail_pos_inv := htp ▸ htr ▸ hw.trail_pos_inv
    level0_rsn_none := hrs ▸ htr ▸ hw.level0_rsn_none
    srch_ok := har ▸ hw.srch_ok }

theorem factorWitnessInv_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs1 vs2 : ArrVals}
    (har : vs2.arena = vs1.arena) (hwv : vs2.watch_vec = vs1.watch_vec)
    (hws : vs2.watch_stk = vs1.watch_stk) (htr : vs2.trail = vs1.trail)
    (hvl : vs2.values = vs1.values) (hlv : vs2.level = vs1.level)
    (htp : vs2.trail_pos = vs1.trail_pos) (hrs : vs2.reason = vs1.reason)
    (hw : FactorWitnessInv F0 F_cur h vs1) : FactorWitnessInv F0 F_cur h vs2 :=
  { cur_level_zero := hw.cur_level_zero
    ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := har ▸ hw.arena
    watches := har ▸ hwv ▸ hws ▸ hw.watches
    trail_lits_lt := htr ▸ hw.trail_lits_lt
    trail_vars_nodup := htr ▸ hw.trail_vars_nodup
    vals_domain := hvl ▸ hw.vals_domain
    vals_true_iff := hvl ▸ htr ▸ hw.vals_true_iff
    vals_false_iff := hvl ▸ htr ▸ hw.vals_false_iff
    lvl_zero := hlv ▸ htr ▸ hw.lvl_zero
    level0_sound := htr ▸ hw.level0_sound
    trail_pos_inv := htp ▸ htr ▸ hw.trail_pos_inv
    level0_rsn_none := hrs ▸ htr ▸ hw.level0_rsn_none
    srch_ok := har ▸ hw.srch_ok }

theorem fullExtScratchOk_of_refs {c : FullCfg} {s s0 : FullState} {h' : FullHdr}
    (hll : (s0.withHdr h').scratch.last_learned = s.scratch.last_learned)
    (hrefs : ∀ r ∈ fullArenaClauseRefs s, r ∈ fullArenaClauseRefs (s0.withHdr h'))
    (he0 : s0.scratch.extend_len = s.scratch.extend_len)
    (he_eq : h'.extend_len = (toFullHdr c s).extend_len)
    (hwf : FullExtScratchOk c s) : FullExtScratchOk c (s0.withHdr h') := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have h0 := hwf.1 i hi
    dsimp only at h0 ⊢
    rcases h0 with hl | hr
    · left; rwa [hll]
    · right; rw [hll]; exact hrefs _ hr
  · simp only [withHdr_scratch_extend_len, he0, he_eq]
    dsimp only [toFullHdr]; simp only [↓reduceIte]; exact hwf.2

theorem factorRowEntryOk_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    {fr : Nat} {w : BitVec 32} {res : List Nat}
    (hcv : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars)
    (hal : (toFullHdr c s).arena_len.toNat = s.core.arena_len)
    (h : Proof.Factor.Spec.FidBvaRowEntryOk F_cur s fr w res) :
    FactorRowEntryOk F_cur (toFullHdr c s).cur_vars.toNat (toFullHdr c s).arena_len.toNat
      (toArrVals s).arena fr w res := by
  unfold FactorRowEntryOk
  unfold Proof.Factor.Spec.FidBvaRowEntryOk at h
  split at h <;> split
  · exact ⟨hcv.symm ▸ h.1, h.2⟩
  · contradiction
  · contradiction
  · dsimp only [toArrVals]
    rw [hal, arenaClauseRefs_eq_legacy]
    exact h

theorem factorBvaMatrixInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {step bump : Nat} (hlen : s.LengthsOk c)
    (h : Proof.Factor.Spec.FidBvaMatrixInv c F_cur s step bump) :
    FactorBvaMatrixInv F_cur (toFullHdr c s) (toArrVals s) step bump := by
  obtain ⟨_, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  unfold Proof.Factor.Spec.FidBvaMatrixInv at h
  unfold FactorBvaMatrixInv
  dsimp only [toArrVals] at h ⊢
  rw [hsc, hcv]
  have hsc_eq : factorStepsCap c.scratch_cap = Proof.Factor.Spec.fidStepsCap c.scratch_cap := rfl
  rw [hsc_eq]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun r hr => ?_⟩
  obtain ⟨hfr, hro, hqn, hroqn, hpo, hm⟩ := h.2.2.2.2.2 r hr
  refine ⟨hfr, hro, hqn, hroqn, hpo, fun m hm_lt => ?_⟩
  obtain ⟨res, hres_lt, hres_nd, hcur_e, hent, hprev⟩ := hm m hm_lt
  refine ⟨res, hres_lt, hres_nd, hcv ▸ factorRowEntryOk_of_legacy hcv hal hcur_e, hent, ?_⟩
  intro hr0
  obtain ⟨hpv, hpre_e⟩ := hprev hr0
  exact ⟨hpv, hcv ▸ factorRowEntryOk_of_legacy hcv hal hpre_e⟩

theorem factorBvaLayout_of_legacy {c : FullCfg} {s : FullState} {step : Nat}
    (hlen : s.LengthsOk c) (h : Proof.Factor.Spec.Step7BvaLayout c s step) :
    FactorBvaLayout (toFullHdr c s) (toArrVals s) step := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  unfold Proof.Factor.Spec.Step7BvaLayout at h; unfold FactorBvaLayout
  dsimp only [toArrVals]; rw [hsc]; exact h

theorem step7BvaCommittedOk_of_spec {c : FullCfg} {F_cur' : List (List Nat)}
    {s' : FullState} {bk : Nat} (hlen' : s'.LengthsOk c)
    (ha' : ArenaClausesInv F_cur' (toFullHdr c s').cur_vars.toNat (toFullHdr c s').arena_len.toNat
      (toArrVals s').arena)
    (h : FactorBvaCommittedOk (toFullHdr c s') (toArrVals s') bk) :
    Proof.Factor.Spec.Step7BvaCommittedOk c s' bk := by
  obtain ⟨_, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s' hlen'
  unfold FactorBvaCommittedOk at h; unfold Proof.Factor.Spec.Step7BvaCommittedOk
  dsimp only [toArrVals] at h ⊢
  rw [hsc] at h
  have hsc_eq : Proof.Factor.Spec.fidStepsCap c.scratch_cap = factorStepsCap c.scratch_cap := rfl
  have hrsz : s'.scratch.res_sz = BitVec.ofNat 64 bk := h.2.1
  refine ⟨hsc_eq ▸ h.1, hrsz, fun q hq => ?_⟩
  have hrow := h.2.2 q hq
  rw [hcv, ← hsc_eq] at hrow
  refine ⟨hrow.1, hrow.2.1, fun qi hqi => ?_⟩
  have href := hrow.2.2 qi hqi
  unfold FactorRowRefOk at href; unfold Proof.Factor.Spec.Step7RowRefOk
  split at href <;> split
  · exact href
  · contradiction
  · contradiction
  · rw [hal, arenaClauseRefs_eq_legacy] at href
    have hwf := ha'.refs_wf _
      (by dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact href.1)
    dsimp only [toArrVals] at hwf
    rw [hal] at hwf
    refine ⟨href.1, ?_, href.2.2⟩
    have := hwf.2.2.1; have := hwf.2.2.2.1
    change _ + 3 + arenaClauseSize s'.core.arena _ ≤ s'.core.arena_len
    omega

theorem mrkZero_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (h : FullLitMarksClear c s) : MrkZero (toFullHdr c s) (toArrVals s) := by
  have hmv := (hdr_toNat_eqs c s hlen).1
  intro v hv; exact h.1 v (hmv ▸ hv)

theorem lmZero_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (h : FullLitMarksClear c s) : LmZero (toFullHdr c s) (toArrVals s) := by
  have hmv := (hdr_toNat_eqs c s hlen).1
  intro l hl; exact h.2 l (hmv ▸ hl)

theorem factorRowEntryOk_to_legacy {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    {fr : Nat} {w : BitVec 32} {res : List Nat}
    (hcv : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars)
    (hal : (toFullHdr c s).arena_len.toNat = s.core.arena_len)
    (h : FactorRowEntryOk F_cur (toFullHdr c s).cur_vars.toNat (toFullHdr c s).arena_len.toNat
      (toArrVals s).arena fr w res) :
    Proof.Factor.Spec.FidBvaRowEntryOk F_cur s fr w res := by
  unfold Proof.Factor.Spec.FidBvaRowEntryOk
  unfold FactorRowEntryOk at h
  split at h <;> split
  · exact ⟨hcv ▸ h.1, h.2⟩
  · contradiction
  · contradiction
  · dsimp only [toArrVals] at h
    rw [hal, arenaClauseRefs_eq_legacy] at h
    exact h


end LeanQbeTest.T.KissatFactorSpecTest
