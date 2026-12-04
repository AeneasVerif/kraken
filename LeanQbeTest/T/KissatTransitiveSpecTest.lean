/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Transitive
import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Transitive.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Parity & Legacy Entailment Verification for `Spec.Transitive` (`KissatTransitiveSpecTest`)

Verifies:
1. `Spec.Transitive.specs.length = Src.Transitive.fns.length` (`3`) and signature parity
   (`transitive_specs_sigs`).
2. `LegacyBridge` / `LegacyBridgeArrSet` / `LegacyBridgeM6` entailment (`oldSpec.Le newSpec`)
   across all `3` functions in `Src.Transitive.fns`, plus row-wise `transitive_specRowsLe`
   between `Proof.Transitive.Spec.specs` and `Spec.Transitive.specs`.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatTransitiveSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity (`3` Functions) -/

theorem transitive_specs_length :
    Spec.Transitive.specs.length = Src.Transitive.fns.length := rfl

theorem transitive_specs_sigs :
    Spec.Transitive.specs.map SpecEntry.sig = Src.Transitive.fns.map Fn.sig := rfl

/-! ## 2. Pure Arena/Watch Projection Equalities & `toFullHdr`/`withHdr` Bridges -/

private theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, Spec.Arena.arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold Spec.Arena.arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_legacy ar alen (p + 1) fuel
      · rfl
    · rfl

private theorem arenaNextOff_eq_legacy (ar : List (BitVec 32)) (alen cref : Nat) :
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

private theorem arenaScanRefs_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, arenaScanRefs_eq_legacy]
    · rfl

private theorem arenaClauseRefs_eq_legacy (k : FullCoreState) :
    arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

private theorem hdr_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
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

private theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le
  have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

private theorem denseHdrBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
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

private theorem denseM6CapBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    DenseM6CapBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, hdc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact ⟨hdc ▸ c.hdel, hsc ▸ c.hscr⟩

private theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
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

private theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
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

private theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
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

private theorem arenaVarsNodup_of_legacy {s : FullState} (h : FullArenaVarsNodup s) :
    ArenaVarsNodup s.core.arena_len s.core.arena := by
  intro r hr hng; rw [arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

private theorem arenaVarsNodup_to_legacy {s : FullState}
    (h : ArenaVarsNodup s.core.arena_len s.core.arena) : FullArenaVarsNodup s := by
  intro r hr hng
  change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

private theorem watchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.WatchSliceOk F_cur k lit p rem) :
    Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k).symm ▸ h5) ih

private theorem watchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k) ▸ h5) ih

private theorem denseWatchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.DenseWatchSliceOk F_cur k lit p rem) :
    Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih =>
    exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k).symm ▸ h6) ih

private theorem denseWatchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.DenseWatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih =>
    exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k) ▸ h6) ih

private theorem watchStackLayout_of_legacy {k : FullCoreState}
    (h : Proof.Spec.WatchStackLayout k) :
    Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

private theorem watchStackLayout_to_legacy {k : FullCoreState}
    (h : Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Spec.WatchStackLayout k :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

private theorem watchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.WatchesInv F_cur k) :
    Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩

private theorem watchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.WatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩

private theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact watchesInv_of_legacy h
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout,
      fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

private theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact watchesInv_to_legacy h
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_to_legacy h.layout,
      fun l hl => denseWatchSliceOk_to_legacy (h.slices l hl)⟩

private theorem coreWitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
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
        rw [hal, arenaClauseRefs_eq_legacy]; exact hw.bcp_ok.srch_ok }

private theorem coreWitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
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

private theorem fullWitnessInv_of_core_level0 {c : FullCfg} {F0 : CNF Nat}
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
      levels_inhabited := fun L h1 hle => by omega
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rw [hcl, hte] at h; rwa [hl0]
      frame_trail_mono := by have h := hw.frame_trail_mono; rw [hcl] at h; rwa [hl0]
      frame_trail_before_lt := fun L h1 hle => by omega
      frame_dec_lt := fun L h1 hle => by omega
      reason_inv := fun idx hidx => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx)
        dsimp only [toArrVals] at hrs
        rw [hcv, hal, arenaClauseRefs_eq_legacy] at hrs
        exact hrs
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte.symm ▸ hidx) }

/-! ## 3. Array-Patch Reconstructors, `ArrSet` Close & M6 Bridge Helpers -/

private def patchTransLit (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, flags := vs'.flags, lvl := vs'.level, rsns := vs'.reason
        trl := vs'.trail, trail_pos := vs'.trail_pos, frame_trail := vs'.frame_trail
        wvec := vs'.watch_vec, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_stamp := vs'.q_stamp, score := vs'.score } }

private def patchTransReduction (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, flags := vs'.flags, lvl := vs'.level, rsns := vs'.reason
        trl := vs'.trail, trail_pos := vs'.trail_pos, frame_trail := vs'.frame_trail
        wvec := vs'.watch_vec, arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_stamp := vs'.q_stamp, wsort := vs'.wsort, work_stk1 := vs'.work_stk1
        score := vs'.score, delayed := vs'.delayed, scratch_buf := vs'.scratch_buf } }

private theorem close_fullMem_arrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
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

private theorem close_fullM6HdrMem_arrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    {ext' : List (BitVec 64)} {as : List ArrayFieldTag} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr : toFullHdr c s' = h') (hcfg : (toFullHdr c s).CfgEq h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : (Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullM6HdrMem c ext' s' ⋆ R) m' := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s' as hnd, hhdr]
  have h1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin
  have h2 : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) := by
    rw [← ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub, h1, h2]
  simpa only [sep_assoc] using hm'

private theorem lengthsOk_of_arrSet {c : FullCfg} {s : FullState} (s0 : FullState) {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hfr : DenseHdrFrame (toFullHdr c s) h') (hb' : DenseHdrBounds h')
    (hlens' : ArrLensOk h' as vs')
    (hcur : s0.core.cur_vars = s.core.cur_vars)
    (hal0 : s0.core.arena_len = s.core.arena_len)
    (hwl0 : s0.core.wlen = s.core.wlen)
    (hte0 : s0.core.trail_end = s.core.trail_end)
    (hpr0 : s0.core.propagated = s.core.propagated)
    (htl0 : s0.core.tmp_len = s.core.tmp_len)
    (hmc0 : s0.core.min_clr_len = s.core.min_clr_len)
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
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', withHdr_core_cur_vars, hcur, hfr.cur_vars]; dsimp only [toFullHdr]; simp
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', withHdr_core_tmp_len, htl0, hfr.tmp_len]; dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', withHdr_core_min_clr_len, hmc0, hfr.min_clr_len]; dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', withHdr_core_arena_len, hal0]; exact keep_nat_eq hal_s h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', withHdr_core_wlen, hwl0]; exact keep_nat_eq hwl_s h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', withHdr_core_trail_end, hte0]; exact keep_nat_eq hte_s h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', withHdr_core_propagated, hpr0]; exact keep_nat_eq hpr_s h'.propagated
  have hcv_nat : h'.cur_vars.toNat = s.core.cur_vars := by rw [hfr.cur_vars, hcv_eq]
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap := congrArg FullHdrCfg.arena_cap hfr.cfg
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hfr.cfg
  have hac_nat : h'.arena_cap.toNat = c.arena_cap := by rw [hac_eq, hac]
  have hwc_nat : h'.wcap.toNat = c.wcap := by rw [hwc_eq, hwc]
  have hlens_orig := arrLensOk_of_legacy hlen as
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := by
    intro a
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length := by
      intro st; cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ as
    · rw [hin a.toTag hm, hlens' a.toTag hm, expectedArrLen_congr_hdr hfr.cfg a.toTag,
        ← hlens_orig a.toTag hm]
    · rw [hout a.toTag hm]
  have hok : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr
      (by rw [hcv']; exact Nat.le_refl _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal', ← hac_nat]; exact hb'.arena_len_le)
      (by rw [hwl', ← hwc_nat]; exact hb'.wlen_le)
      (by rw [hte', hcv', ← hcv_nat]; exact hb'.trail_end_le)
      (by rw [hpr', hte']; exact hb'.propagated_le)
      (by rw [htl']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  exact ⟨hok, hcv', hal', hwl', hte', hpr', htl', hmc'⟩

private theorem withHdr_cur_level_zero {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} (hlen : s.LengthsOk c) (hcl0_s : s0.core.cur_level = s.core.cur_level)
    (hcl_le : s.core.cur_level ≤ s.core.trail_end) (hz : h'.cur_level = 0#64) :
    (s0.withHdr h').core.cur_level = 0 := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  simp only [withHdr_core_cur_level, hcl0_s]
  rw [keep_nat_eq hcl_lt h'.cur_level, hz]; rfl

private theorem withHdr_extend_len_eq {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} (hfr : DenseHdrFrame (toFullHdr c s) h')
    (he0 : s0.scratch.extend_len = s.scratch.extend_len) :
    (s0.withHdr h').scratch.extend_len = s.scratch.extend_len := by
  simp only [withHdr_scratch_extend_len, he0, hfr.extend_len]; dsimp only [toFullHdr]; simp

private theorem legacy_m6ExtW2bPres_of_dense {ext ext' : List (BitVec 64)}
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

/-! ## 4. All `3` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_transitive_reduce_literal` (`16`-array `ArrSet` entailment). -/
theorem transitiveReduceLiteral_legacy_le :
    Proof.Transitive.Spec.fullTransLitM6Spec.Le
      Spec.Transitive.transitiveReduceLiteralSpec := by
  rintro ⟨hp, src, stop_early, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hsp, hcl0_s, hsrc_lt, hm, hQ⟩
  obtain ⟨⟨hlen, ⟨F_cur, hw0⟩⟩, hlm, hnd, hext_ok, hdm_zero⟩ := hsp
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0_s]
  rw [fullMem_carve_arrSet c s transLitArrs transLitArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transLitArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen transLitArrs,
    coreWitnessInv_of_legacy hlen hw0,
    Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen hw0.bcp_ok, hcl_bv, hdm_zero,
    hcv.symm ▸ hsrc_lt,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok h' vs' m' hfr' har_eq' hb' hlens' hw' hwat' hokF hm'
  let s0 := patchTransLit s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ transLitArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ transLitArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr'.hdr.cfg
  obtain ⟨hlen', hcv', hal', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet s0 hlen hfr'.hdr hb' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero s0 hlen rfl hw0.cur_level_le hfr'.cur_level_zero
  have har_s' : (toArrVals s').arena = vs'.arena :=
    (hout .arena (by decide)).trans har_eq'.symm
  have hwat_s : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl har_s'
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hw_leg : FullWitnessInv c F0 F_cur s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl' hwat_s ?_
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) har_s'
      (hin .watch_stk (by decide)) hw'
  have hal_s' : s'.core.arena_len = s.core.arena_len := by rw [hal', hfr'.arena_len, hal]
  have hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    unfold fullArenaClauseRefsCore
    rw [show s'.core.arena = s.core.arena from rfl, hal_s']
  have hnd_leg : FullArenaVarsNodup s' := fun r hr hng => by
    rw [hrefs] at hr
    exact hnd r hr hng
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have h0 := hext_ok.1 i hi
    dsimp only at h0 ⊢
    change s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
    rwa [hrefs]
  have hsp' : FullSparseInv c F0 s' :=
    ⟨⟨hlen', F_cur, hw_leg⟩, hlm, hnd_leg,
     ⟨hll', (withHdr_extend_len_eq s0 hfr'.hdr rfl).symm ▸ hext_ok.2⟩, hfr'.dense_mode⟩
  refine hQ ok s' m' hsp' hcl' hcv' hfr'.fuel rfl hokF
    (close_fullMem_arrSet transLitArrs_nodup hhdr hfr'.hdr.cfg hin hout hm')

/-- `1`: `kissat_transitive_sort_candidates` (`3`-array explicit-atom entailment). -/
theorem transitiveSortCandidates_legacy_le :
    Proof.Transitive.Spec.fullTransSortM6Spec.Le
      Spec.Transitive.transitiveSortCandidatesSpec := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hsp, hn_le, hok0, hm, hQ⟩
  obtain ⟨⟨hlen, ⟨F_cur, hw0⟩⟩, hlm, hnd, hext_ok, hdm_zero⟩ := hsp
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hws1_len := hlen.scratch_ok.work_stk1_len
  have hsc_len := hlen.scratch_ok.score_len
  have hqs_len := hlen.scratch_ok.q_stamp_len
  have hok : TransSortOk s.scratch.work_stk1 s.scratch.score s.scratch.q_stamp n :=
    { n_le := by omega
      ws1_lt := by omega
      sc_lt := by omega
      qs_lt := by omega
      cands_lt_sc := fun i hi => by have := hok0 i hi; omega
      cands_lt_qs := fun i hi => by have := hok0 i hi; omega }
  legacy_open [.work_stk1, .score, .q_stamp] at hm
  refine ⟨toFullHdr c s, s.scratch.work_stk1, s.scratch.score, s.scratch.q_stamp,
    hole c s [.work_stk1, .score, .q_stamp] ⋆ R, hok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro ws1' m' hlen_ws1' hsub' hm'
  let s' : FullState := { s with scratch := { s.scratch with work_stk1 := ws1' } }
  have hws1_eq : ws1'.length = 2 * c.max_vars := hlen_ws1'.trans hws1_len
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with work_stk1_len := hws1_eq }⟩
  have hsp' : FullSparseInv c F0 s' :=
    ⟨⟨hlen', F_cur, hw0⟩, hlm, hnd, hext_ok, hdm_zero⟩
  refine hQ ws1' m' hws1_eq hsp' (hsub'.lt_bound hok0) ?_
  legacy_close [.work_stk1, .score, .q_stamp] (s := s') at hm'

/-- `2`: `kissat_transitive_reduction` (`21`-array `ArrSet` + M6 entailment). -/
theorem transitiveReduction_legacy_le :
    Proof.Transitive.Spec.fullTransitiveM6Spec.Le
      Spec.Transitive.transitiveReductionSpec := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨c, F0, ext, s, R, rfl, hcfg, hext, hsp, hm, hQ⟩
  obtain ⟨⟨hlen, ⟨F_cur, hw0⟩⟩, hlm, hnd, hext_ok, hdm_zero⟩ := hsp
  obtain ⟨_, _, _, _, _, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullM6HdrMem_eq_hdr,
    fullArrs_carve_arrSet c s transReductionArrs transReductionArrs_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  refine ⟨toFullHdr c s, F0, F_cur, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transReductionArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    m6Geom_of_legacy hcfg hext, denseHdrBounds_of_legacy hlen, denseM6CapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen transReductionArrs, coreWitnessInv_of_legacy hlen hw0,
    Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen hw0.bcp_ok,
    hal ▸ arenaVarsNodup_of_legacy hnd, hdm_zero,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hm6' hw2a' hfr' hb' hlens' hw' hwat' hperm' hr hu hm'
  let s0 := patchTransReduction s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ transReductionArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ transReductionArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr'.hdr.cfg
  obtain ⟨hlen', _, hal', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet s0 hlen hfr'.hdr hb' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero s0 hlen rfl hw0.cur_level_le hfr'.cur_level_zero
  have hwat_s : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hw_leg : FullWitnessInv c F0 F_cur s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl' hwat_s ?_
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw'
  have hal_s' : s'.core.arena_len = s.core.arena_len := by rw [hal', hfr'.arena_len, hal]
  have hperm_s : ArenaPermEq s.core.arena_len s.core.arena s'.core.arena := by
    have h1 := hal ▸ hperm'
    simpa only [toArrVals, s', s0, patchTransReduction, withHdr_core_arena] using h1
  have hnd_leg : FullArenaVarsNodup s' :=
    arenaVarsNodup_to_legacy (hal_s'.symm ▸ arenaPermEq_arenaVarsNodup hperm_s
      (arenaVarsNodup_of_legacy hnd))
  have hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, hal_s']
    exact hperm_s.1
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have h0 := hext_ok.1 i hi
    dsimp only at h0 ⊢
    change s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
    rwa [hrefs]
  have hsp' : FullSparseInv c F0 s' :=
    ⟨⟨hlen', F_cur, hw_leg⟩, hlm, hnd_leg,
     ⟨hll', (withHdr_extend_len_eq s0 hfr'.hdr rfl).symm ▸ hext_ok.2⟩, hfr'.dense_mode⟩
  have hext_post : M6HdrExtOk ext' ∧
      (M6HdrExtInitOk ext → M6HdrExtInitOk ext' ∧ Proof.Spec.M6ExtW2bPres ext ext') :=
    ⟨hm6'.len, fun hi => by
      obtain ⟨hi', hw2b'⟩ := hw2a' hi
      exact ⟨hi', legacy_m6ExtW2bPres_of_dense hi.1 hi'.1 (hi'.2.trans hi.2.symm) hw2b'⟩⟩
  refine hQ r ext' s' m' hext_post hsp' (fun _ => hcl') hfr'.probing ⟨hcl', hfr'.probing⟩
    hfr'.fuel_le hr hu
    (close_fullM6HdrMem_arrSet transReductionArrs_nodup hhdr hfr'.hdr.cfg hin hout hm')

/-- Row-wise refinement across all `3` rows of `Proof.Transitive.Spec.specs` vs
`Spec.Transitive.specs`. -/
theorem transitive_specRowsLe :
    SpecRowsLe Proof.Transitive.Spec.specs Spec.Transitive.specs :=
  .cons (SpecEntryLe.of_same transitiveReduceLiteral_legacy_le) <|
  .cons (SpecEntryLe.of_same transitiveSortCandidates_legacy_le) <|
  .cons (SpecEntryLe.of_same transitiveReduction_legacy_le) .nil

/-! ## 5. Single-Line `#print axioms` (`<= std3`) -/

#print axioms transitive_specs_length
#print axioms transitive_specs_sigs
#print axioms transitiveReduceLiteral_legacy_le
#print axioms transitiveSortCandidates_legacy_le
#print axioms transitiveReduction_legacy_le
#print axioms transitive_specRowsLe

end LeanQbeTest.T.KissatTransitiveSpecTest
