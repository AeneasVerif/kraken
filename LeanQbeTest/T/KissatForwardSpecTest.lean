/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Forward
import LeanQbe.T.Examples.Kissat.Src.Forward
import LeanQbe.T.Examples.Kissat.Proofs.Forward
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_remove_duplicated_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_flush_large
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_dense_roundtrip
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_reconnect_irredundant
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_scan_literal
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_check_clause
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_connect_subsumer
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_collect_and_sort
import LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_subsume_during_elimination
import LeanQbe.T.Examples.Kissat.Proof.Forward.Spec
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity & Legacy Entailment Verification for `Spec.Forward` (`KissatForwardSpecTest`)

Verifies:
1. `Spec.Forward.specs.length = Src.Forward.fns.length` (`9`) and signature parity (`specs_sigs`).
2. `LegacyBridge` / `LegacyBridgeArrSet` entailment (`oldSpec.Le newSpec`) across all `9`
   functions in `Src.Forward.fns`, plus row-wise `forward_specRowsLe : SpecRowsLe` between
   `Proof.Forward.Spec.specs` and `Spec.Forward.specs`.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatForwardSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity (`9` Functions) -/

theorem forward_specs_length :
    Spec.Forward.specs.length = Src.Forward.fns.length := rfl

theorem forward_specs_sigs :
    Spec.Forward.specs.map SpecEntry.sig = Src.Forward.fns.map Fn.sig := rfl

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
    h.red_cap.toNat = c.red_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧
    h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧
    h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧
    h.propagated.toNat = s.core.propagated := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hr := c.hred; have hs := c.hscr
  unfold dimacsBound at hm ha hw hr hs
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

private theorem forwardCapBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    ForwardCapBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, hrc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact ⟨hrc ▸ c.hred, hsc ▸ c.hscr⟩

private theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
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

private theorem denseWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.DenseWatchesInv F_cur k) :
    Spec.Dense.DenseWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

private theorem denseWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.DenseWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.DenseWatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => denseWatchSliceOk_to_legacy (h.slices l hl)⟩

private theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact denseWatchesInv_of_legacy h

private theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact denseWatchesInv_to_legacy h

private theorem modeWatchesInv_layout_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) : Proof.Spec.WatchStackLayout k := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, hc, ↓reduceIte] at h; exact h.layout
  · simp only [Proof.Spec.ModeWatchesInv, hc, ↓reduceIte] at h; exact h.layout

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

private theorem level0_reason_vacuous {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} (hw : FullWitnessInv c F0 F_cur k) (hl0 : k.cur_level = 0)
    {idx : Nat} (hidx : idx < k.trail_end) :
    k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
  hw.level0_rsn_none idx hidx (Nat.le_zero.mp (hl0 ▸ hw.lvl_le idx hidx))

/-! ## 3. Array-Patch Reconstructors & Generic `ArrSet` Close Helpers -/

private def patchDedupBins (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, lit_mark := vs'.lit_mark, flags := vs'.flags
        lvl := vs'.level, rsns := vs'.reason, trl := vs'.trail
        trail_pos := vs'.trail_pos, frame_trail := vs'.frame_trail
        wvec := vs'.watch_vec, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_stamp := vs'.q_stamp, score := vs'.score } }

private def patchCheckClause (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, lit_mark := vs'.lit_mark, flags := vs'.flags
        lvl := vs'.level, rsns := vs'.reason, trl := vs'.trail
        trail_pos := vs'.trail_pos, tmp := vs'.tmp_lits
        frame_trail := vs'.frame_trail, wvec := vs'.watch_vec
        arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_stamp := vs'.q_stamp, wsort := vs'.wsort, score := vs'.score } }

private def patchForwardSub (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, lit_mark := vs'.lit_mark, flags := vs'.flags
        lvl := vs'.level, rsns := vs'.reason, trl := vs'.trail
        trail_pos := vs'.trail_pos, tmp := vs'.tmp_lits
        frame_trail := vs'.frame_trail, wvec := vs'.watch_vec
        arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_stamp := vs'.q_stamp, wsort := vs'.wsort, score := vs'.score
        red_refs := vs'.red_refs, scratch_buf := vs'.scratch_buf } }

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

private theorem litMarksClear_to_legacy {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    (hlen : s.LengthsOk c) (hcfg : (toFullHdr c s).CfgEq h')
    (hlm0 : FullLitMarksClear c s) (hmrk : s'.core.mrk = s.core.mrk)
    (hlm' : LitMarksClear h'.max_vars.toNat s'.core.lit_mark) :
    FullLitMarksClear c s' := by
  obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hmv' : h'.max_vars.toNat = c.max_vars := by rw [hmv_eq, hmv]
  exact ⟨fun v hv => by rw [hmrk]; exact hlm0.1 v hv, hmv' ▸ hlm'⟩

/-! ## 4. All `9` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_remove_duplicated_binaries` (`17`-array `ArrSet` entailment). -/
theorem removeDuplicatedBinaries_legacy_le :
    Proof.Forward.Spec.fullFwdDedupBinsSpec.Le Spec.Forward.removeDuplicatedBinariesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hcl0_s, hdm_nz⟩ := hinv
  obtain ⟨hmv, _, _, _, _, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0_s]
  rw [fullMem_carve_arrSet c s dedupBinsArrs dedupBinsArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ dedupBinsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen dedupBinsArrs,
    coreWitnessInv_of_legacy hlen hw0, hmv.symm ▸ hlm.2, hcl_bv, hdm_nz,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok h' vs' m' hfr' _ har_eq' hb' hlens' hw' hlm' hokF hm'
  let s0 := patchDedupBins s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ dedupBinsArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ dedupBinsArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr'.hdr.cfg
  obtain ⟨hlen', hcv', hal', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet s0 hlen hfr'.hdr hb' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero s0 hlen rfl hw0.cur_level_le hfr'.cur_level_zero
  have har_s' : (toArrVals s').arena = vs'.arena :=
    (hout .arena (by decide)).trans har_eq'.symm
  have hdm' : s'.core.dense_mode ≠ 0#64 := by
    change h'.dense_mode ≠ 0#64; rw [hfr'.dense_mode]; exact hdm_nz
  have hw_leg : FullWitnessInv c F0 F_cur s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl'
      (Proofs.Dense.denseWatchLargeOk_of_dense_nz hdm') ?_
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
  have hlm_leg : FullLitMarksClear c s' :=
    litMarksClear_to_legacy hlen hfr'.hdr.cfg hlm rfl hlm'
  have hinv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm_leg, hnd_leg,
     ⟨hll', (withHdr_extend_len_eq s0 hfr'.hdr rfl).symm ▸ hext_ok.2⟩, hcl', hdm'⟩
  refine hQ ok s' m' hinv' hcv' hfr'.fuel rfl hokF
    (close_fullMem_arrSet dedupBinsArrs_nodup hhdr hfr'.hdr.cfg hin hout hm')

/-- `1`: `kissat_forward_flush_large` (`3`-array explicit-atom entailment). -/
theorem forwardFlushLarge_legacy_le :
    Proof.Forward.Spec.fullFwdFlushLargeM7Spec.Le Spec.Forward.forwardFlushLargeSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hext_ok, hm, hQ⟩
  obtain ⟨hmv, _, hwc, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hok : FlushLargeOk (toFullHdr c s) s.core.wvec s.core.wstk s.scratch.wsort :=
    { max_vars_lt := hmv ▸ c.hmaxv
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len }
  have hlay : Spec.Dense.WatchStackLayout (toFullHdr c s).cur_vars.toNat
      (toFullHdr c s).wlen.toNat s.core.wvec s.core.wstk :=
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy (modeWatchesInv_layout_legacy hw0.watches)
  legacy_open [.wvec, .wstk, .wsort] at hm
  refine ⟨toFullHdr c s, s.core.wvec, s.core.wstk, s.scratch.wsort,
    hole c s [.wvec, .wstk, .wsort] ⋆ R, hok, hlay, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro wlen' wusable' wvec' wstk' wsort' m' h' hok' _ hnil' hmode' hm'
  let s' : FullState :=
    { core :=
        { s.core with
          wvec := wvec', wstk := wstk', wlen := wlen'.toNat, wusable := wusable' }
      scratch := { s.scratch with wsort := wsort' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .wlen rfl c s wlen'
    have h2 := toFullHdr_setWord .wusable rfl c (HdrWordField.wlen.set s wlen') wusable'
    simpa only [FullHdr.setWord, HdrWordField.set, s', h'] using (h1 ▸ h2).symm
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen
      (fun a => by
        cases a <;> first
          | exact hok'.wvec_len.trans hok.wvec_len.symm
          | exact hok'.wstk_len.trans hok.wstk_len.symm
          | exact hok'.wsort_len.trans hok.wsort_len.symm
          | rfl)
      (hwl_le := by
        have hwl' := hok'.wlen_le
        dsimp only [h', FullHdr.set_wlen, FullHdr.set_wusable] at hwl'
        rwa [hwc] at hwl')
  have hwat_pre : Spec.Dense.ModeWatchesInv F_cur (toFullHdr c s).cur_vars.toNat
      s.core.arena_len (toFullHdr c s).wlen.toNat (toFullHdr c s).dense_mode
      s.core.arena s.core.wvec s.core.wstk :=
    hcv.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy hw0.watches
  have hwat_leg : Proof.Spec.ModeWatchesInv F_cur s'.core :=
    modeWatchesInv_to_legacy (hcv ▸ hmode' F_cur s.core.arena_len s.core.arena hwat_pre)
  have hnil_leg : ∀ l < 2 * s'.core.cur_vars,
      watchLargePairs s'.core.wstk (fullWatchOff s' l) (fullWatchSize s' l) = [] := fun l hl => by
    rw [Proof.Dense.Shim.watchLargePairs_eq_arena]
    exact hnil' l (hcv ▸ hl)
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw0 with
      arena := ⟨hw0.arena.len_ok, hw0.arena.refs_wf, hw0.arena.shrk_term,
        hw0.arena.lits_lt, hw0.arena.entails⟩
      watches := hwat_leg
      bcp_ok :=
        { srch_ok := hw0.bcp_ok.srch_ok
          watch_ok := fun _ l hl => by
            rw [hnil_leg l hl]; exact ⟨List.nodup_nil, fun _ hp => by cases hp⟩ } }
  refine hQ s' m' hlen' hw' hlm hnd hext_ok hnil_leg rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.wvec, .wstk, .wsort] (s := s') at hm'

/-- `2`: `kissat_forward_dense_roundtrip` (`7`-array explicit-atom entailment). -/
theorem forwardDenseRoundtrip_legacy_le :
    Proof.Forward.Spec.fullDenseBinRoundtripFidSpec.Le Spec.Forward.forwardDenseRoundtripSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hext_ok, hm, hQ⟩
  obtain ⟨hmv, _, hwc, _, hsc, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hok : DenseRoundtripOk (toFullHdr c s) s.core.vals s.core.lvl s.core.lit_mark
      s.core.wvec s.core.wstk s.scratch.wsort s.scratch.scratch_buf :=
    { max_vars_lt := hmv ▸ c.hmaxv
      wcap_lt := hwc ▸ c.hwcap
      scratch_cap_lt := hsc ▸ c.hscr
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      lvl_len := hmv.symm ▸ hlen.core_ok.lvl_len
      lm_len := hmv.symm ▸ hlen.core_ok.lit_mark_len
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      scr_len := hsc.symm ▸ hlen.scratch_ok.scratch_buf_len }
  legacy_open [.vals, .lvl, .lit_mark, .wvec, .wstk, .wsort, .scratch_buf] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.arena_len, s.core.arena, s.core.vals, s.core.lvl,
    s.core.lit_mark, s.core.wvec, s.core.wstk, s.scratch.wsort, s.scratch.scratch_buf,
    hole c s [.vals, .lvl, .lit_mark, .wvec, .wstk, .wsort, .scratch_buf] ⋆ R,
    hok, hmv.symm ▸ hlm.2, hcv.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy hw0.watches, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro oom' wlen' wusable' nb' lm' wvec' wstk' wsort' scr' m' h' hok' hlm' hmode' hnil' hm'
  let s' : FullState :=
    { core :=
        { s.core with
          lit_mark := lm', wvec := wvec', wstk := wstk', oom := oom',
          wlen := wlen'.toNat, wusable := wusable', num_binary := nb' }
      scratch := { s.scratch with wsort := wsort', scratch_buf := scr' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .oom rfl c s oom'
    have h2 := toFullHdr_setWord .wlen rfl c (HdrWordField.oom.set s oom') wlen'
    have h3 := toFullHdr_setWord .wusable rfl c
      (HdrWordField.wlen.set (HdrWordField.oom.set s oom') wlen') wusable'
    have h4 := toFullHdr_setWord .num_binary rfl c
      (HdrWordField.wusable.set (HdrWordField.wlen.set (HdrWordField.oom.set s oom') wlen')
        wusable') nb'
    simpa only [FullHdr.setWord, HdrWordField.set, s', h'] using (h1 ▸ h2 ▸ h3 ▸ h4).symm
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen
      (fun a => by
        cases a <;> first
          | exact hok'.lm_len.trans hok.lm_len.symm
          | exact hok'.wvec_len.trans hok.wvec_len.symm
          | exact hok'.wstk_len.trans hok.wstk_len.symm
          | exact hok'.wsort_len.trans hok.wsort_len.symm
          | exact hok'.scr_len.trans hok.scr_len.symm
          | rfl)
      (hwl_le := by
        have hwl' := hok'.wlen_le
        dsimp only [h', FullHdr.set_oom, FullHdr.set_wlen, FullHdr.set_wusable,
          FullHdr.set_num_binary] at hwl'
        rwa [hwc] at hwl')
  have hnil_leg : ∀ l < 2 * s'.core.cur_vars,
      watchLargePairs s'.core.wstk (fullWatchOff s' l) (fullWatchSize s' l) = [] := fun l hl => by
    rw [Proof.Dense.Shim.watchLargePairs_eq_arena]
    exact hnil' l (hcv ▸ hl)
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw0 with
      arena := ⟨hw0.arena.len_ok, hw0.arena.refs_wf, hw0.arena.shrk_term,
        hw0.arena.lits_lt, hw0.arena.entails⟩
      watches := modeWatchesInv_to_legacy (hcv ▸ hmode')
      bcp_ok :=
        { srch_ok := hw0.bcp_ok.srch_ok
          watch_ok := fun _ l hl => by
            rw [hnil_leg l hl]; exact ⟨List.nodup_nil, fun _ hp => by cases hp⟩ } }
  have hperm : FullArenaPermEq s.core s'.core :=
    ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩
  refine hQ s' m' hlen' hw' ⟨hlm.1, hmv ▸ hlm'⟩ hnd hext_ok hnil_leg rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hperm rfl rfl rfl rfl ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.vals, .lvl, .lit_mark, .wvec, .wstk, .wsort, .scratch_buf] (s := s') at hm'

/-- `3`: `kissat_forward_reconnect_irredundant` (`5`-array explicit-atom entailment). -/
theorem forwardReconnectIrredundant_legacy_le :
    Proof.Forward.Spec.fullFwdReconnectIrredM7Spec.Le
      Spec.Forward.forwardReconnectIrredundantSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hcl0_s, hdm_nz⟩ := hinv
  obtain ⟨hmv, hac, hwc, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hok : ReconnectIrredOk (toFullHdr c s) s.core.vals s.core.arena
      s.core.wvec s.core.wstk s.scratch.wsort :=
    { max_vars_lt := hmv ▸ c.hmaxv
      arena_cap_lt := hac ▸ c.harena
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      dense_nz := hdm_nz }
  have hdwat0 : Spec.Dense.DenseWatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
      s.core.arena s.core.wvec s.core.wstk := by
    have hw := hw0.watches
    simp only [Proof.Spec.ModeWatchesInv, hdm_nz, ↓reduceIte] at hw
    exact denseWatchesInv_of_legacy hw
  legacy_open [.vals, .arena, .wvec, .wstk, .wsort] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.vals, s.core.arena, s.core.wvec, s.core.wstk,
    s.scratch.wsort, hole c s [.vals, .arena, .wvec, .wstk, .wsort] ⋆ R,
    hok, hcv.symm ▸ hal.symm ▸ arenaClausesInv_of_legacy hw0.arena,
    hcv.symm ▸ hal.symm ▸ hwl.symm ▸ hdwat0, hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    by rw [hal, arenaClauseRefs_eq_legacy]; exact hw0.bcp_ok.srch_ok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro oom' wlen' wusable' ag' ar' wvec' wstk' wsort' m' h' hok' har' hdwat' hnd' hrefs' hsrch' hm'
  let s' : FullState :=
    { core :=
        { s.core with
          arena := ar', wvec := wvec', wstk := wstk', oom := oom',
          wlen := wlen'.toNat, wusable := wusable', arena_garbage := ag' }
      scratch := { s.scratch with wsort := wsort' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .oom rfl c s oom'
    have h2 := toFullHdr_setWord .wlen rfl c (HdrWordField.oom.set s oom') wlen'
    have h3 := toFullHdr_setWord .wusable rfl c
      (HdrWordField.wlen.set (HdrWordField.oom.set s oom') wlen') wusable'
    have h4 := toFullHdr_setWord .arena_garbage rfl c
      (HdrWordField.wusable.set (HdrWordField.wlen.set (HdrWordField.oom.set s oom') wlen')
        wusable') ag'
    simpa only [FullHdr.setWord, HdrWordField.set, s', h'] using (h1 ▸ h2 ▸ h3 ▸ h4).symm
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen
      (fun a => by
        cases a <;> first
          | exact hok'.ar_len.trans hok.ar_len.symm
          | exact hok'.wvec_len.trans hok.wvec_len.symm
          | exact hok'.wstk_len.trans hok.wstk_len.symm
          | exact hok'.wsort_len.trans hok.wsort_len.symm
          | rfl)
      (hwl_le := by
        have hwl' := hok'.wlen_le
        dsimp only [h', FullHdr.set_oom, FullHdr.set_wlen, FullHdr.set_wusable,
          FullHdr.set_arena_garbage] at hwl'
        rwa [hwc] at hwl')
  have hwat_leg : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    simp only [Proof.Spec.ModeWatchesInv, s', hdm_nz, ↓reduceIte]
    exact denseWatchesInv_to_legacy (hcv ▸ hal ▸ hdwat')
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw0 with
      arena := arenaClausesInv_to_legacy (hcv ▸ hal ▸ har')
      watches := hwat_leg
      bcp_ok :=
        { srch_ok := by
            rw [hal] at hsrch'
            change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs s'.core.arena s'.core.arena_len)
              s'.core.arena at hsrch'
            rwa [arenaClauseRefs_eq_legacy] at hsrch'
          watch_ok := fun hz => absurd hz hdm_nz }
      reason_inv := fun idx hidx hne => absurd (level0_reason_vacuous hw0 hcl0_s hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (level0_reason_vacuous hw0 hcl0_s hidx) hne }
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy]
    exact hal ▸ hrefs'
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have h0 := hext_ok.1 i hi
    simpa only [s', hrefs_leg] using h0
  have hinv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw', hlm, arenaVarsNodup_to_legacy (hal ▸ hnd'), ⟨hll', hext_ok.2⟩, hcl0_s, hdm_nz⟩
  refine hQ s' m' hinv' rfl rfl rfl rfl rfl ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.vals, .arena, .wvec, .wstk, .wsort] (s := s') at hm'

/-- `4`: `kissat_forward_scan_literal` (`6`-array explicit-atom entailment). -/
theorem forwardScanLiteral_legacy_le :
    Proof.Forward.Spec.fullFwdScanLitM7Spec.Le Spec.Forward.forwardScanLiteralSpec := by
  rintro ⟨hp, cref, sz, scan_lit, check_bins, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hl0, hdn, hnd, href, hng, hsz, hsl, hmem, hlm, hm, hQ⟩
  obtain ⟨hmv, hac, hwc, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hok : ScanLitOk (toFullHdr c s) s.core.vals s.core.lit_mark s.core.flags
      s.core.arena s.core.wvec s.core.wstk :=
    { max_vars_lt := hmv ▸ c.hmaxv
      arena_cap_lt := hac ▸ c.harena
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      lm_len := hmv.symm ▸ hlen.core_ok.lit_mark_len
      fl_len := hmv.symm ▸ hlen.core_ok.flags_len
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      dense_nz := hdn }
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hl0]
  have hvsnd : Level0ValsSound F_cur (toFullHdr c s).cur_vars.toNat s.core.vals :=
    level0ValsSound_of_core (coreWitnessInv_of_legacy hlen hw0) hcl_bv
  have hdwat0 : Spec.Dense.DenseWatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
      s.core.arena s.core.wvec s.core.wstk := by
    have hw := hw0.watches
    simp only [Proof.Spec.ModeWatchesInv, hdn, ↓reduceIte] at hw
    exact denseWatchesInv_of_legacy hw
  have href' : cref.toNat ∈ arenaClauseRefs s.core.arena (toFullHdr c s).arena_len.toNat := by
    rw [hal, arenaClauseRefs_eq_legacy]; exact href
  legacy_open [.vals, .lit_mark, .flags, .arena, .wvec, .wstk] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.vals, s.core.lit_mark, s.core.flags, s.core.arena,
    s.core.wvec, s.core.wstk,
    hole c s [.vals, .lit_mark, .flags, .arena, .wvec, .wstk] ⋆ R,
    hok, hvsnd, hcv.symm ▸ hal.symm ▸ arenaClausesInv_of_legacy hw0.arena,
    hcv.symm ▸ hal.symm ▸ hwl.symm ▸ hdwat0, hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    by rw [hal, arenaClauseRefs_eq_legacy]; exact hw0.bcp_ok.srch_ok,
    href', hng, hsz, hcv.symm ▸ hsl, hmem, hcv.symm ▸ hlm, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro r ag' wusable' ant_sz' fl' ar' wvec' wstk' m' h' hok' har' hdwat' hnd'
    hrefs' hsrch' hhdr_c hng_c hsz_c hlits_c hr hm'
  let s' : FullState :=
    { core :=
        { s.core with
          flags := fl', arena := ar', wvec := wvec', wstk := wstk',
          arena_garbage := ag', wusable := wusable' }
      scratch := { s.scratch with ant_sz := ant_sz' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .arena_garbage rfl c s ag'
    have h2 := toFullHdr_setWord .wusable rfl c
      (HdrWordField.arena_garbage.set s ag') wusable'
    have h3 := toFullHdr_setWord .ant_sz rfl c
      (HdrWordField.wusable.set (HdrWordField.arena_garbage.set s ag') wusable') ant_sz'
    simpa only [FullHdr.setWord, HdrWordField.set, s', h'] using (h1 ▸ h2 ▸ h3).symm
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen fun a => by
      cases a <;> first
        | exact hok'.fl_len.trans hok.fl_len.symm
        | exact hok'.ar_len.trans hok.ar_len.symm
        | exact hok'.wvec_len.trans hok.wvec_len.symm
        | exact hok'.wstk_len.trans hok.wstk_len.symm
        | rfl
  have hwat_leg : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    simp only [Proof.Spec.ModeWatchesInv, s', hdn, ↓reduceIte]
    exact denseWatchesInv_to_legacy (hcv ▸ hal ▸ hwl ▸ hdwat')
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw0 with
      arena := arenaClausesInv_to_legacy (hcv ▸ hal ▸ har')
      watches := hwat_leg
      bcp_ok :=
        { srch_ok := by
            rw [hal] at hsrch'
            change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs s'.core.arena s'.core.arena_len)
              s'.core.arena at hsrch'
            rwa [arenaClauseRefs_eq_legacy] at hsrch'
          watch_ok := fun hz => absurd hz hdn }
      reason_inv := fun idx hidx hne => absurd (level0_reason_vacuous hw0 hl0 hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (level0_reason_vacuous hw0 hl0 hidx) hne }
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy]
    exact hal ▸ hrefs'
  refine hQ r s' m' hlen' hw' rfl hl0 hdn (arenaVarsNodup_to_legacy (hal ▸ hnd'))
    rfl rfl rfl rfl rfl rfl rfl rfl hrefs_leg hhdr_c hng_c hsz_c hlits_c hr ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.vals, .lit_mark, .flags, .arena, .wvec, .wstk] (s := s') at hm'

/-- `5`: `kissat_forward_check_clause` (`20`-array `ArrSet` entailment). -/
theorem forwardCheckClause_legacy_le :
    Proof.Forward.Spec.fullFwdCheckClM7Spec.Le Spec.Forward.forwardCheckClauseSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, href, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hcl0_s, hdm_nz⟩ := hinv
  obtain ⟨hmv, _, _, _, _, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0_s]
  have href' :
      cref.toNat ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
    dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact href
  rw [fullMem_carve_arrSet c s checkClauseArrs checkClauseArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ checkClauseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen checkClauseArrs,
    coreWitnessInv_of_legacy hlen hw0, hmv.symm ▸ hlm.2,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcl_bv, hdm_nz, href',
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok h' vs' m' hfr' hb' hlens' hw' hlm' hnd' hrefs' hokF hm'
  let s0 := patchCheckClause s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ checkClauseArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ checkClauseArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr'.hdr.cfg
  obtain ⟨hlen', hcv', hal', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet s0 hlen hfr'.hdr hb' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero s0 hlen rfl hw0.cur_level_le hfr'.cur_level_zero
  have hdm' : s'.core.dense_mode ≠ 0#64 := by
    change h'.dense_mode ≠ 0#64; rw [hfr'.dense_mode]; exact hdm_nz
  have hw_leg : FullWitnessInv c F0 F_cur s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl'
      (Proofs.Dense.denseWatchLargeOk_of_dense_nz hdm') ?_
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw'
  have hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, hal', ← hal]
    exact hrefs'
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have h0 := hext_ok.1 i hi
    dsimp only at h0 ⊢
    change s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
    rwa [hrefs]
  have hlm_leg : FullLitMarksClear c s' :=
    litMarksClear_to_legacy hlen hfr'.hdr.cfg hlm rfl hlm'
  have hinv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm_leg, arenaVarsNodup_to_legacy (hal'.symm ▸ hnd'),
     ⟨hll', (withHdr_extend_len_eq s0 hfr'.hdr rfl).symm ▸ hext_ok.2⟩, hcl', hdm'⟩
  have hal_s' : s'.core.arena_len = s.core.arena_len := by rw [hal', hfr'.arena_len, hal]
  refine hQ ok s' m' hinv' hcv' hal_s' hfr'.fuel hrefs rfl rfl hokF
    (close_fullMem_arrSet checkClauseArrs_nodup hhdr hfr'.hdr.cfg hin hout hm')

/-- `6`: `kissat_forward_connect_subsumer` (`5`-array explicit-atom entailment). -/
theorem forwardConnectSubsumer_legacy_le :
    Proof.Forward.Spec.fullFwdConnectSubsumerM7Spec.Le
      Spec.Forward.forwardConnectSubsumerSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, href, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hcl0_s, hdm_nz⟩ := hinv
  obtain ⟨hmv, hac, hwc, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hok : ConnectSubsumerOk (toFullHdr c s) s.core.flags s.core.arena
      s.core.wvec s.core.wstk s.scratch.wsort :=
    { max_vars_lt := hmv ▸ c.hmaxv
      arena_cap_lt := hac ▸ c.harena
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      fl_len := hmv.symm ▸ hlen.core_ok.flags_len
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      dense_nz := hdm_nz }
  have hdwat0 : Spec.Dense.DenseWatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
      s.core.arena s.core.wvec s.core.wstk := by
    have hw := hw0.watches
    simp only [Proof.Spec.ModeWatchesInv, hdm_nz, ↓reduceIte] at hw
    exact denseWatchesInv_of_legacy hw
  have href' : cref.toNat ∈ arenaClauseRefs s.core.arena (toFullHdr c s).arena_len.toNat := by
    rw [hal, arenaClauseRefs_eq_legacy]; exact href
  legacy_open [.flags, .arena, .wvec, .wstk, .wsort] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.flags, s.core.arena, s.core.wvec, s.core.wstk,
    s.scratch.wsort, hole c s [.flags, .arena, .wvec, .wstk, .wsort] ⋆ R,
    hok, hcv.symm ▸ hal.symm ▸ arenaClausesInv_of_legacy hw0.arena,
    hcv.symm ▸ hal.symm ▸ hwl.symm ▸ hdwat0, href', ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro oom' wlen' wusable' wvec' wstk' wsort' m' h' hok' hdwat' hm'
  let s' : FullState :=
    { core :=
        { s.core with
          wvec := wvec', wstk := wstk', oom := oom',
          wlen := wlen'.toNat, wusable := wusable' }
      scratch := { s.scratch with wsort := wsort' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .oom rfl c s oom'
    have h2 := toFullHdr_setWord .wlen rfl c (HdrWordField.oom.set s oom') wlen'
    have h3 := toFullHdr_setWord .wusable rfl c
      (HdrWordField.wlen.set (HdrWordField.oom.set s oom') wlen') wusable'
    simpa only [FullHdr.setWord, HdrWordField.set, s', h'] using (h1 ▸ h2 ▸ h3).symm
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen
      (fun a => by
        cases a <;> first
          | exact hok'.wvec_len.trans hok.wvec_len.symm
          | exact hok'.wstk_len.trans hok.wstk_len.symm
          | exact hok'.wsort_len.trans hok.wsort_len.symm
          | rfl)
      (hwl_le := by
        have hwl' := hok'.wlen_le
        dsimp only [h', FullHdr.set_oom, FullHdr.set_wlen, FullHdr.set_wusable] at hwl'
        rwa [hwc] at hwl')
  have hwat_leg : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    simp only [Proof.Spec.ModeWatchesInv, s', hdm_nz, ↓reduceIte]
    exact denseWatchesInv_to_legacy (hcv ▸ hal ▸ hdwat')
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw0 with
      arena := ⟨hw0.arena.len_ok, hw0.arena.refs_wf, hw0.arena.shrk_term,
        hw0.arena.lits_lt, hw0.arena.entails⟩
      watches := hwat_leg
      bcp_ok := hw0.bcp_ok.with_wstk rfl rfl rfl rfl
        (fun hz => absurd hz hdm_nz) (fun hz => absurd hz hdm_nz) }
  have hinv' : FullDenseInvW c F0 F_cur s' := ⟨hlen', hw', hlm, hnd, hext_ok, hcl0_s, hdm_nz⟩
  refine hQ s' m' hinv' rfl rfl rfl rfl rfl rfl rfl ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.flags, .arena, .wvec, .wstk, .wsort] (s := s') at hm'

/-- `7`: `kissat_forward_collect_and_sort` (`5`-array explicit-atom entailment). -/
theorem forwardCollectAndSort_legacy_le :
    Proof.Forward.Spec.fullFwdCollectSortM7Spec.Le Spec.Forward.forwardCollectAndSortSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hcl0_s, hdm_nz⟩ := hinv
  obtain ⟨hmv, hac, _, hrc, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hok : CollectSortOk (toFullHdr c s) s.core.vals s.core.flags s.core.arena
      s.scratch.red_refs s.scratch.scratch_buf :=
    { max_vars_lt := hmv ▸ c.hmaxv
      arena_cap_lt := hac ▸ c.harena
      red_cap_lt := hrc ▸ c.hred
      scratch_cap_lt := hsc ▸ c.hscr
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      fl_len := hmv.symm ▸ hlen.core_ok.flags_len
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      rr_len := hrc.symm ▸ hlen.scratch_ok.red_refs_len
      scr_len := hsc.symm ▸ hlen.scratch_ok.scratch_buf_len }
  legacy_open [.vals, .flags, .arena, .red_refs, .scratch_buf] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.vals, s.core.flags, s.core.arena, s.scratch.red_refs,
    s.scratch.scratch_buf, hole c s [.vals, .flags, .arena, .red_refs, .scratch_buf] ⋆ R,
    hok, hcv.symm ▸ hal.symm ▸ arenaClausesInv_of_legacy hw0.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    by rw [hal, arenaClauseRefs_eq_legacy]; exact hw0.bcp_ok.srch_ok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro ncand ag' ar' rr' scr' m' h' hok' har' hnd' hrefs' hsrch' hnc_le hrr_ok hm'
  let s' : FullState :=
    { core := { s.core with arena := ar', arena_garbage := ag' }
      scratch := { s.scratch with red_refs := rr', scratch_buf := scr' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .arena_garbage rfl c s ag'
    change toFullHdr c (HdrWordField.arena_garbage.set s ag') = h'
    rw [← h1]; rfl
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen fun a => by
      cases a <;> first
        | exact hok'.ar_len.trans hok.ar_len.symm
        | exact hok'.rr_len.trans hok.rr_len.symm
        | exact hok'.scr_len.trans hok.scr_len.symm
        | rfl
  have hrefs_nat : arenaClauseRefs ar' s.core.arena_len =
      arenaClauseRefs s.core.arena s.core.arena_len := hal ▸ hrefs'
  have hwat_leg : Proof.Spec.ModeWatchesInv F_cur s'.core :=
    modeWatchesInv_to_legacy (modeWatchesInv_congr_refs hrefs_nat
      (modeWatchesInv_of_legacy hw0.watches))
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw0 with
      arena := arenaClausesInv_to_legacy (hcv ▸ hal ▸ har')
      watches := hwat_leg
      bcp_ok :=
        { srch_ok := by
            rw [hal] at hsrch'
            change Spec.Arena.arenaLargeSrchOk (arenaClauseRefs s'.core.arena s'.core.arena_len)
              s'.core.arena at hsrch'
            rwa [arenaClauseRefs_eq_legacy] at hsrch'
          watch_ok := fun hz => absurd hz hdm_nz }
      reason_inv := fun idx hidx hne => absurd (level0_reason_vacuous hw0 hcl0_s hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (level0_reason_vacuous hw0 hcl0_s hidx) hne }
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy]
    exact hrefs_nat
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have h0 := hext_ok.1 i hi
    simpa only [s', hrefs_leg] using h0
  have hinv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw', hlm, arenaVarsNodup_to_legacy (hal ▸ hnd'), ⟨hll', hext_ok.2⟩, hcl0_s, hdm_nz⟩
  have hrr_leg : ∀ i < ncand.toNat,
      (s'.scratch.red_refs[i]?.getD 0#32).toNat ∈ fullArenaClauseRefs s' := fun i hi => by
    change (rr'[i]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s'.core
    rw [← arenaClauseRefs_eq_legacy]
    exact hal ▸ hrr_ok i hi
  refine hQ ncand s' m' hinv' rfl rfl rfl rfl rfl rfl (hrc ▸ hnc_le) hrr_leg ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.vals, .flags, .arena, .red_refs, .scratch_buf] (s := s') at hm'

/-- `8`: `kissat_forward_subsume_during_elimination` (`22`-array `ArrSet` entailment). -/
theorem forwardSubsumeDuringElimination_legacy_le :
    Proof.Forward.Spec.fullForwardSubM7Spec.Le
      Spec.Forward.forwardSubsumeDuringEliminationSpec := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hd, hm, hQ⟩
  obtain ⟨F_cur, hlen, hw0, hlm, hnd, hext_ok, hcl0_s, hdm_nz⟩ := hd.exists_witness
  obtain ⟨hmv, _, _, _, _, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0_s]
  rw [fullMem_carve_arrSet c s forwardSubArrs forwardSubArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ forwardSubArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, forwardCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen forwardSubArrs, coreWitnessInv_of_legacy hlen hw0,
    hmv.symm ▸ hlm.2, hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcl_bv, hdm_nz,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hfr' hb' hlens' hw' hlm' hnd' hrefs' hrdom huns hm'
  let s0 := patchForwardSub s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ forwardSubArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ forwardSubArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr'.hdr.cfg
  obtain ⟨hlen', hcv', hal', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet s0 hlen hfr'.hdr hb' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero s0 hlen rfl hw0.cur_level_le hfr'.cur_level_zero
  have hdm' : s'.core.dense_mode ≠ 0#64 := by
    change h'.dense_mode ≠ 0#64; rw [hfr'.dense_mode]; exact hdm_nz
  have hw_leg : FullWitnessInv c F0 F_cur s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl'
      (Proofs.Dense.denseWatchLargeOk_of_dense_nz hdm') ?_
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw'
  have hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, hal', ← hal]
    exact hrefs'
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have h0 := hext_ok.1 i hi
    dsimp only at h0 ⊢
    change s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
    rwa [hrefs]
  have hlm_leg : FullLitMarksClear c s' :=
    litMarksClear_to_legacy hlen hfr'.hdr.cfg hlm rfl hlm'
  have hd' : FullDenseInv c F0 s' :=
    ⟨⟨hlen', ⟨F_cur, hw_leg⟩⟩, hlm_leg, arenaVarsNodup_to_legacy (hal'.symm ▸ hnd'),
     ⟨hll', (withHdr_extend_len_eq s0 hfr'.hdr rfl).symm ▸ hext_ok.2⟩, hcl', hdm'⟩
  refine hQ r s' m' hd' hcv' hfr'.fuel rfl hrdom huns
    (close_fullMem_arrSet forwardSubArrs_nodup hhdr hfr'.hdr.cfg hin hout hm')

/-- Row-wise refinement across all `9` rows of `Proof.Forward.Spec.specs` vs
`Spec.Forward.specs`. -/
theorem forward_specRowsLe :
    SpecRowsLe Proof.Forward.Spec.specs Spec.Forward.specs :=
  .cons (SpecEntryLe.of_same removeDuplicatedBinaries_legacy_le) <|
  .cons (SpecEntryLe.of_same forwardFlushLarge_legacy_le) <|
  .cons (SpecEntryLe.of_same forwardDenseRoundtrip_legacy_le) <|
  .cons (SpecEntryLe.of_same forwardReconnectIrredundant_legacy_le) <|
  .cons (SpecEntryLe.of_same forwardScanLiteral_legacy_le) <|
  .cons (SpecEntryLe.of_same forwardCheckClause_legacy_le) <|
  .cons (SpecEntryLe.of_same forwardConnectSubsumer_legacy_le) <|
  .cons (SpecEntryLe.of_same forwardCollectAndSort_legacy_le) <|
  .cons (SpecEntryLe.of_same forwardSubsumeDuringElimination_legacy_le) .nil

/-! ## 5. Single-Line `#print axioms` (`<= std3`) -/

#print axioms forward_specs_length
#print axioms forward_specs_sigs
#print axioms removeDuplicatedBinaries_legacy_le
#print axioms forwardFlushLarge_legacy_le
#print axioms forwardDenseRoundtrip_legacy_le
#print axioms forwardReconnectIrredundant_legacy_le
#print axioms forwardScanLiteral_legacy_le
#print axioms forwardCheckClause_legacy_le
#print axioms forwardConnectSubsumer_legacy_le
#print axioms forwardCollectAndSort_legacy_le
#print axioms forwardSubsumeDuringElimination_legacy_le
#print axioms forward_specRowsLe

/-! ## 6. `#assert_std3` on All `9` `Proofs.Forward` Leaves & Hub `cert` -/

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_remove_duplicated_binaries_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_flush_large_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_dense_roundtrip_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_reconnect_irredundant_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_scan_literal_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_check_clause_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_connect_subsumer_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_collect_and_sort_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.kissat_forward_subsume_during_elimination_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Forward.cert

end LeanQbeTest.T.KissatForwardSpecTest
