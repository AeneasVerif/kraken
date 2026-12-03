/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Compact
import LeanQbe.T.Examples.Kissat.Src.Compact
import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Parity & Legacy Entailment Verification for `Spec.Compact` (`KissatCompactSpecTest`)

Verifies:
1. `Spec.Compact.specs.length = Src.Compact.fns.length` (`13`) and signature parity (`specs_sigs`).
2. `LegacyBridge` / `LegacyBridgeArrSet` / `LegacyBridgeM6` entailment (`oldSpec.Le newSpec`)
   across all `13` functions in `Src.Compact.fns`, plus row-wise `SpecRowsLe`
   between `Proof.Compact.Spec.specs` and `Spec.Compact.specs`.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatCompactSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity (`13` Functions) -/

theorem compact_specs_length :
    Spec.Compact.specs.length = Src.Compact.fns.length := rfl

theorem compact_specs_sigs :
    Spec.Compact.specs.map SpecEntry.sig = Src.Compact.fns.map Fn.sig := rfl

/-! ## 2. Pure Arena/Watch/Compaction Bridges & `toFullHdr`/`CompactCfgCompat` Helpers -/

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
    h.d.mv.toNat = c.mv ∧
    h.max_vars.toNat = c.max_vars ∧
    h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧
    h.delayed_cap.toNat = c.delayed_cap ∧
    h.extend_cap.toNat = c.extend_cap ∧
    h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧
    h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧
    h.propagated.toNat = s.core.propagated := by
  have hmv := c.hmv; have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hd := c.hdel; have he := c.hext
  unfold dimacsBound at hmv hm ha hw hd he
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le
  have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le
  dsimp only [toFullHdr, toKissatDimacs]
  refine ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

private theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le
  have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

private theorem hdr_extend_len_toNat {c : FullCfg} {s : FullState}
    (he : s.scratch.extend_len ≤ c.extend_cap) :
    (toFullHdr c s).extend_len.toNat = s.scratch.extend_len := by
  have hec := c.hext; unfold dimacsBound at hec
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

private theorem denseHdrBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    DenseHdrBounds (toFullHdr c s) := by
  obtain ⟨_, hmv, hac, hwc, _, _, hcv, hal, hwl, hte, hpr⟩ := hdr_toNat_eqs c s hlen
  exact
    { max_vars_lt := hmv ▸ c.hmaxv
      arena_cap_lt := hac ▸ c.harena
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le }

private theorem compactHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (he : s.scratch.extend_len ≤ c.extend_cap) :
    CompactHdrBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, _, hdc, hec, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hel := hdr_extend_len_toNat he
  exact
    { dense := denseHdrBounds_of_legacy hlen
      extend_cap_lt := hec ▸ c.hext
      extend_len_le := by rw [hel, hec]; exact he
      delayed_cap_lt := hdc ▸ c.hdel }

private theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (as : List ArrayFieldTag) : ArrLensOk (toFullHdr c s) as (toArrVals s) := by
  obtain ⟨_, hmv, hac, hwc, hdc, hec, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmd : (toFullHdr c s).min_depth.toNat = c.minDepth := by
    have hle : c.minDepth ≤ 1000 := fullMinDepthOf_le c.max_vars
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hrc : (toFullHdr c s).red_cap.toNat = c.red_cap := by
    have := c.hred; unfold dimacsBound at this
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hsc : (toFullHdr c s).scratch_cap.toNat = c.scratch_cap := by
    have := c.hscr; unfold dimacsBound at this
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

private theorem lastLearnedWf_of_legacy {s : FullState} (h : FullLastLearnedWf s) :
    LastLearnedWf s.core.arena_len s.core.arena s.scratch.last_learned := by
  intro i hi
  have h0 := h i hi
  dsimp only at h0 ⊢
  rwa [arenaClauseRefs_eq_legacy]

private theorem lastLearnedWf_to_legacy {s : FullState}
    (h : LastLearnedWf s.core.arena_len s.core.arena s.scratch.last_learned) :
    FullLastLearnedWf s := by
  intro i hi
  have h0 := h i hi
  dsimp only [fullArenaClauseRefs] at h0 ⊢
  rwa [← arenaClauseRefs_eq_legacy]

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

private theorem compactBijOk_of_legacy {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)}
    (h : Proof.Compact.Spec.CompactBijOk old_cv ncv vals map inv) :
    Spec.Compact.CompactBijOk old_cv ncv vals map inv :=
  ⟨h.ncv_le, h.old_cv_lt, h.map_ok, h.inv_ok⟩

private theorem compactBijOk_to_legacy {old_cv ncv : Nat} {vals : List (BitVec 8)}
    {map inv : List (BitVec 32)}
    (h : Spec.Compact.CompactBijOk old_cv ncv vals map inv) :
    Proof.Compact.Spec.CompactBijOk old_cv ncv vals map inv :=
  ⟨h.ncv_le, h.old_cv_lt, h.map_ok, h.inv_ok⟩

private theorem compactUnmapBinSliceOk_of_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState} {nlit p rem : Nat}
    (h : Proof.Compact.Spec.CompactUnmapBinSliceOk ncv inv F_cur k nlit p rem) :
    Spec.Compact.CompactUnmapBinSliceOk ncv inv F_cur k.wstk nlit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih

private theorem compactUnmapBinSliceOk_to_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState} {nlit p rem : Nat}
    (h : Spec.Compact.CompactUnmapBinSliceOk ncv inv F_cur k.wstk nlit p rem) :
    Proof.Compact.Spec.CompactUnmapBinSliceOk ncv inv F_cur k nlit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih

private theorem compactUnmapBinsOk_of_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Compact.Spec.CompactUnmapBinsOk ncv inv F_cur k) :
    Spec.Compact.CompactUnmapBinsOk ncv inv F_cur k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, h.empty_hi,
   fun l hl => compactUnmapBinSliceOk_of_legacy (h.slices l hl)⟩

private theorem compactUnmapBinsOk_to_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Compact.CompactUnmapBinsOk ncv inv F_cur k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Compact.Spec.CompactUnmapBinsOk ncv inv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, h.empty_hi,
   fun l hl => compactUnmapBinSliceOk_to_legacy (h.slices l hl)⟩

private theorem compactArenaOk_to_legacy {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Compact.CompactArenaOk ncv inv F_cur k.arena_len k.arena) :
    Proof.Compact.Spec.CompactArenaOk ncv inv F_cur k := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_,
    fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← arenaClauseRefs_eq_legacy] at hr
    have hwf := h.refs_wf r hr
    simp only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.no_shrk r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.no_garb r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.srch_2 r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.lits_lt r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.nodup r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.entails r hr

private theorem coreWitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core) :
    CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s hlen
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

private theorem fullWitnessInv_of_core {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd : ∀ L, 1 ≤ L → L ≤ s'.core.cur_level →
      (s'.core.frame_dec[L]?.getD 0#32).toNat < 2 * s'.core.cur_vars)
    (hwat : DenseWatchLargeOk (toFullHdr c s') (toArrVals s'))
    (hw : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨_, _, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s' hlen'
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by
        have ha := hw.arena; rw [hcv, hal] at ha; exact arenaClausesInv_to_legacy ha
      watches := by
        have hw' := hw.watches; rw [hcv, hal, hwl] at hw'; exact modeWatchesInv_to_legacy hw'
      bcp_ok := Proof.Dense.Shim.fullBcpInv_of_dense hlen' hw.srch_ok hwat
      cur_level_le := by have h := hw.cur_level_le; rwa [hcl, hte] at h
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rwa [hte, hcl] at h
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := by have h := hw.levels_inhabited; rwa [hcl, hte] at h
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
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte.symm ▸ hidx) }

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

/-! ## 3. `ArrSet` Patch Reconstructors, `CompactCfgCompat` Config Lift & Close Helpers -/

private def patchCompactFlush (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, flags := vs'.flags, lvl := vs'.level, rsns := vs'.reason
        trl := vs'.trail, trail_pos := vs'.trail_pos, frame_trail := vs'.frame_trail
        wvec := vs'.watch_vec, arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_stamp := vs'.q_stamp, score := vs'.score, wsort := vs'.wsort
        delayed := vs'.delayed } }

private def patchCompact (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, flags := vs'.flags, lvl := vs'.level, rsns := vs'.reason
        trl := vs'.trail, trail_pos := vs'.trail_pos, frame_trail := vs'.frame_trail
        frame_dec := vs'.frame_dec, wvec := vs'.watch_vec, arena := vs'.arena
        wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, walk_best := vs'.walk_best, heap := vs'.heap
        pos := vs'.pos, q_prev := vs'.q_prev, q_next := vs'.q_next, q_stamp := vs'.q_stamp
        wsort := vs'.wsort, work_stk1 := vs'.work_stk1, work_stk2 := vs'.work_stk2
        score := vs'.score, last_learned := vs'.last_learned, delayed := vs'.delayed
        extend_stk := vs'.extend_stk } }

private theorem cfg_of_compactCompat {c : FullCfg} {s : FullState} {h' : FullHdr}
    (hlen : s.LengthsOk c) (hcmp : CompactCfgCompat (toFullHdr c s) h') :
    ∃ c' : FullCfg,
      FullCfgCompat c c' ∧
      c'.hdr = c.hdr ∧ c'.pad = c.pad ∧ c'.mv = h'.d.mv.toNat ∧
      (toFullHdr c' s).CfgEq h' := by
  obtain ⟨hmv0, hmax0, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmv_le : h'.d.mv.toNat ≤ c.mv := by rw [← hmv0]; exact hcmp.mv_le
  rcases hcmp.bva_upd with ⟨hmv_eq, hbva_eq⟩ | hsum
  · refine ⟨c, FullCfgCompat.refl c, rfl, rfl, ?_, ?_⟩
    · rw [hmv_eq, hmv0]
    · have h1 : { h'.cfg with mv := (toFullHdr c s).d.mv, bva_cap := (toFullHdr c s).bva_cap } =
          h'.cfg := by
        rw [← hmv_eq, ← hbva_eq]
      exact h1.symm.trans hcmp.cfg_eq
  · let c' := fullCfgShrinkMv c h'.d.mv.toNat hmv_le
    refine ⟨c', FullCfgCompat.shrinkMv c h'.d.mv.toNat hmv_le, rfl, rfl, rfl, ?_⟩
    have hbva_c' : BitVec.ofNat 64 (c.max_vars - h'.d.mv.toNat) = h'.bva_cap := by
      have hsub : c.max_vars - h'.d.mv.toNat = h'.bva_cap.toNat := by omega
      rw [hsub]; simp [BitVec.ofNat_toNat]
    have hmv_c' : BitVec.ofNat 64 h'.d.mv.toNat = h'.d.mv := by simp [BitVec.ofNat_toNat]
    have hbase : (toFullHdr c' s).cfg =
        { (toFullHdr c s).cfg with mv := h'.d.mv, bva_cap := h'.bva_cap } := by
      change { (toFullHdr c s).cfg with
        mv := BitVec.ofNat 64 h'.d.mv.toNat,
        bva_cap := BitVec.ofNat 64 (c.max_vars - h'.d.mv.toNat) } = _
      rw [hmv_c', hbva_c']
    have hproj := congrArg (fun g : FullHdrCfg => { g with mv := h'.d.mv, bva_cap := h'.bva_cap })
      hcmp.cfg_eq
    have hleft : { h'.cfg with mv := h'.d.mv, bva_cap := h'.bva_cap } = h'.cfg := rfl
    unfold FullHdr.CfgEq
    rw [hbase]
    exact hleft.symm.trans (by simpa only using hproj)

private theorem lengthsOk_of_compat_arrays {c c' : FullCfg} {s s' : FullState}
    (hc : FullCfgCompat c c') (hlen : s.LengthsOk c)
    (harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length)
    (hcv_ge : 0 ≤ s'.core.cur_vars)
    (hcv_le : s'.core.cur_vars ≤ c'.max_vars)
    (hal_le : s'.core.arena_len ≤ c'.arena_cap)
    (hwl_le : s'.core.wlen ≤ c'.wcap)
    (hte_le : s'.core.trail_end ≤ s'.core.cur_vars)
    (hpr_le : s'.core.propagated ≤ s'.core.trail_end)
    (htl_le : s'.core.tmp_len ≤ c'.max_vars)
    (hmc_le : s'.core.min_clr_len ≤ c'.max_vars) :
    s'.LengthsOk c' := by
  obtain ⟨_, _, _, hmax, _, har, hwc, hdel, hred, hext, hscr⟩ := hc
  exact
    { core_ok :=
        { vals_len := (harr .vals).trans (hmax ▸ hlen.core_ok.vals_len)
          lit_mark_len := (harr .lit_mark).trans (hmax ▸ hlen.core_ok.lit_mark_len)
          mrk_len := (harr .mrk).trans (hmax ▸ hlen.core_ok.mrk_len)
          flags_len := (harr .flags).trans (hmax ▸ hlen.core_ok.flags_len)
          lvl_len := (harr .lvl).trans (hmax ▸ hlen.core_ok.lvl_len)
          rsns_len := (harr .rsns).trans (hmax ▸ hlen.core_ok.rsns_len)
          trl_len := (harr .trl).trans (hmax ▸ hlen.core_ok.trl_len)
          trail_pos_len := (harr .trail_pos).trans (hmax ▸ hlen.core_ok.trail_pos_len)
          tmp_len_arr := (harr .tmp).trans (hmax ▸ hlen.core_ok.tmp_len_arr)
          min_clr_len_arr := (harr .min_clr).trans (hmax ▸ hlen.core_ok.min_clr_len_arr)
          frame_trail_len := (harr .frame_trail).trans (hmax ▸ hlen.core_ok.frame_trail_len)
          frame_dec_len := (harr .frame_dec).trans (hmax ▸ hlen.core_ok.frame_dec_len)
          wvec_len := (harr .wvec).trans (hmax ▸ hlen.core_ok.wvec_len)
          repr_len := (harr .repr).trans (hmax ▸ hlen.core_ok.repr_len)
          min_stk_len := (harr .min_stk).trans
            (by simp only [FullCfg.minDepth, hmax]; exact hlen.core_ok.min_stk_len)
          arena_len_arr := (harr .arena).trans (har ▸ hlen.core_ok.arena_len_arr)
          wstk_len_arr := (harr .wstk).trans (hwc ▸ hlen.core_ok.wstk_len_arr)
          cur_vars_ge := hcv_ge
          cur_vars_le := hcv_le
          arena_len_le := hal_le
          wlen_le := hwl_le
          trail_end_le := hte_le
          propagated_le := hpr_le
          tmp_len_le := htl_le
          min_clr_len_le := hmc_le }
      scratch_ok :=
        { walk_vals_len := (harr .walk_vals).trans (hmax ▸ hlen.scratch_ok.walk_vals_len)
          phases_len := (harr .phases).trans (hmax ▸ hlen.scratch_ok.phases_len)
          phases_target_len := (harr .phases_target).trans
            (hmax ▸ hlen.scratch_ok.phases_target_len)
          phases_best_len := (harr .phases_best).trans (hmax ▸ hlen.scratch_ok.phases_best_len)
          walk_best_len := (harr .walk_best).trans (hmax ▸ hlen.scratch_ok.walk_best_len)
          heap_len_arr := (harr .heap).trans (hmax ▸ hlen.scratch_ok.heap_len_arr)
          pos_len := (harr .pos).trans (hmax ▸ hlen.scratch_ok.pos_len)
          shrink_stk_len := (harr .shrink_stk).trans (hmax ▸ hlen.scratch_ok.shrink_stk_len)
          q_prev_len := (harr .q_prev).trans (hmax ▸ hlen.scratch_ok.q_prev_len)
          q_next_len := (harr .q_next).trans (hmax ▸ hlen.scratch_ok.q_next_len)
          q_stamp_len := (harr .q_stamp).trans (hmax ▸ hlen.scratch_ok.q_stamp_len)
          wsort_len := (harr .wsort).trans (hmax ▸ hlen.scratch_ok.wsort_len)
          work_stk1_len := (harr .work_stk1).trans (hmax ▸ hlen.scratch_ok.work_stk1_len)
          work_stk2_len := (harr .work_stk2).trans (hmax ▸ hlen.scratch_ok.work_stk2_len)
          tarjan_mark_len := (harr .tarjan_mark).trans (hmax ▸ hlen.scratch_ok.tarjan_mark_len)
          tarjan_reach_len := (harr .tarjan_reach).trans (hmax ▸ hlen.scratch_ok.tarjan_reach_len)
          score_len := (harr .score).trans (hmax ▸ hlen.scratch_ok.score_len)
          sim_sig_len := (harr .sim_sig).trans (hmax ▸ hlen.scratch_ok.sim_sig_len)
          glue_used_len := (harr .glue_used).trans hlen.scratch_ok.glue_used_len
          last_learned_len := (harr .last_learned).trans hlen.scratch_ok.last_learned_len
          delayed_len_arr := (harr .delayed).trans (hdel ▸ hlen.scratch_ok.delayed_len_arr)
          red_refs_len := (harr .red_refs).trans (hred ▸ hlen.scratch_ok.red_refs_len)
          extend_stk_len := (harr .extend_stk).trans (hext ▸ hlen.scratch_ok.extend_stk_len)
          scratch_buf_len := (harr .scratch_buf).trans (hscr ▸ hlen.scratch_ok.scratch_buf_len) } }

private theorem close_fullMem_arrSet_compat {c c' : FullCfg} {s s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr_c : c'.hdr = c.hdr) (hpad_c : c'.pad = c.pad)
    (hhdr : toFullHdr c' s' = h') (hcmp : CompactCfgCompat (toFullHdr c s) h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : (Eq (h'.At c.hdr) ⋆ ArrSet h' as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullMem c' s' ⋆ R) m' := by
  rw [fullMem_carve_arrSet c' s' as hnd, hhdr, hhdr_c, hpad_c]
  have h1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin
  have h2 : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) := by
    rw [← hcmp.arrSet_congr]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  rw [h1, h2]
  simpa only [sep_assoc] using hm'

private theorem close_fullM6HdrMem_arrSet_compat {c c' : FullCfg} {s s' : FullState}
    {h' : FullHdr} {ext' : List (BitVec 64)} {as : List ArrayFieldTag} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr_c : c'.hdr = c.hdr) (hpad_c : c'.pad = c.pad)
    (hhdr : toFullHdr c' s' = h') (hcmp : CompactCfgCompat (toFullHdr c s) h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : (Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullM6HdrMem c' ext' s' ⋆ R) m' := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c' s' as hnd, hhdr, hhdr_c, hpad_c]
  have h1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin
  have h2 : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) := by
    rw [← hcmp.arrSet_congr]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub, h1, h2]
  simpa only [sep_assoc] using hm'

/-! ## 4. All `13` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_compacting` (`0`-array header-only read-only entailment). -/
theorem compactNeeded_legacy_le :
    Proof.Compact.Spec.compactNeededSpec.Le Spec.Compact.compactNeededSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, hcl_lt, hm, hQ⟩
  obtain ⟨_, hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hlen.core_ok.cur_vars_le
  rw [fullMem_eq_hdr, sep_assoc] at hm
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, by omega, hm, fun res hres => ?_⟩
  refine hQ (res, ()) s m hlen ⟨rfl, fun hT => ?_⟩ ?_
  · obtain ⟨hcl0, hdm0, hpos, hun, h10⟩ := hres hT
    have hcl_nat : s.core.cur_level = 0 := by
      have h0 : (toFullHdr c s).cur_level.toNat = 0 := by rw [hcl0]; rfl
      dsimp only [toFullHdr] at h0
      rwa [ofNat64_toNat_of_lt hcl_lt] at h0
    rw [hcv] at hpos hun h10
    exact ⟨hcl_nat, hdm0, hpos, hun, h10⟩
  · rw [fullMem_eq_hdr, sep_assoc]; exact hm

/-- `1`: `kissat_compact_flush_trail` (`19`-array `ArrSet` + M6 entailment). -/
theorem compactFlush_legacy_le :
    Proof.Compact.Spec.compactFlushSpec.Le Spec.Compact.compactFlushSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, hinv, hm, hQ⟩
  obtain ⟨_, _, hcore, hlm, hnd, hext_ok, hdm0⟩ := hinv
  obtain ⟨F_cur, hw0⟩ := hcore.witness
  obtain ⟨_, _, hac, hwc, hdc, _, hcv_s, hal_s, hwl_s, hte_s, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s compactFlushArrs compactFlushArrs_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  refine ⟨toFullHdr c s, F0, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ compactFlushArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    m6Geom_of_legacy hcfg hext, denseHdrBounds_of_legacy hlen, hdc ▸ c.hdel,
    arrLensOk_of_legacy hlen compactFlushArrs, ⟨F_cur, coreWitnessInv_of_legacy hlen hw0⟩,
    Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen hw0.bcp_ok,
    hal_s.symm ▸ arenaVarsNodup_of_legacy hnd, hdm0,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hm6' hw2a' hfr' hb' hlens' ⟨F_cur', hw'⟩ hwat' hnd' hdm' hrefs'
    hcl_le hr_cases hfuel' huns20 hok1 hm'
  let s0 := patchCompactFlush s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ compactFlushArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ compactFlushArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr'.cfg
  have hmx := c.hmaxv; have har := c.harena; have hwc_lt := c.hwcap
  unfold dimacsBound at hmx har hwc_lt
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', s0, patchCompactFlush, withHdr_core_cur_vars, hfr'.cur_vars]
    dsimp only [toFullHdr]; simp
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', s0, patchCompactFlush, withHdr_core_tmp_len, hfr'.tmp_len]
    dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', s0, patchCompactFlush, withHdr_core_min_clr_len, hfr'.min_clr_len]
    dsimp only [toFullHdr]; simp
  have hel' : s'.scratch.extend_len = s.scratch.extend_len := by
    simp only [s', s0, patchCompactFlush, withHdr_scratch_extend_len, hfr'.extend_len]
    dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    have : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
    simp only [s', s0, patchCompactFlush, withHdr_core_arena_len]; exact keep_nat_eq this _
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    have : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
    simp only [s', s0, patchCompactFlush, withHdr_core_wlen]; exact keep_nat_eq this _
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    have : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchCompactFlush, withHdr_core_trail_end]; exact keep_nat_eq this _
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    have : s.core.propagated < 2 ^ 64 := by
      have := hlen.core_ok.propagated_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchCompactFlush, withHdr_core_propagated]; exact keep_nat_eq this _
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    have : s.core.cur_level < 2 ^ 64 := by
      have := hw0.cur_level_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchCompactFlush, withHdr_core_cur_level]; exact keep_nat_eq this _
  have hlens_orig := arrLensOk_of_legacy hlen compactFlushArrs
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length :=
      fun st => by cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ compactFlushArrs
    · rw [hin a.toTag hm, hlens' a.toTag hm, expectedArrLen_congr_hdr hfr'.cfg a.toTag,
        ← hlens_orig a.toTag hm]
    · rw [hout a.toTag hm]
  have hac_eq : h'.arena_cap.toNat = c.arena_cap := by
    have h0 : h'.arena_cap = (toFullHdr c s).arena_cap := congrArg FullHdrCfg.arena_cap hfr'.cfg
    rw [h0, hac]
  have hwc_eq : h'.wcap.toNat = c.wcap := by
    have h0 : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hfr'.cfg
    rw [h0, hwc]
  have hcv_nat : h'.cur_vars.toNat = s.core.cur_vars := by rw [hfr'.cur_vars, hcv_s]
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (by rw [hcv']; exact Nat.le_refl _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal', ← hac_eq]; exact hb'.arena_len_le)
      (by rw [hwl', ← hwc_eq]; exact hb'.wlen_le)
      (by rw [hte', hcv', ← hcv_nat]; exact hb'.trail_end_le)
      (by rw [hpr', hte']; exact hb'.propagated_le)
      (by rw [htl']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  have hfd' : ∀ L, 1 ≤ L → L ≤ s'.core.cur_level →
      (s'.core.frame_dec[L]?.getD 0#32).toNat < 2 * s'.core.cur_vars := fun L h1 hL => by
    rw [hcv']
    change (s.core.frame_dec[L]?.getD 0#32).toNat < 2 * s.core.cur_vars
    exact hw0.frame_dec_lt L h1 (by rw [hcl'] at hL; rw [← hcl_s]; exact Nat.le_trans hL hcl_le)
  have hwat_s' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') :=
    Proofs.Dense.denseWatchLargeOk_congr hwat' (congrArg FullHdr.dense_mode hhdr)
      (congrArg FullHdr.cur_vars hhdr) (congrArg FullHdr.arena_len hhdr)
      (congrArg FullHdr.oom hhdr) (hin .arena (by decide))
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hw_leg : FullWitnessInv c F0 F_cur' s'.core := by
    refine fullWitnessInv_of_core hlen' (by rw [hhdr, hcl']) hfd' hwat_s' ?_
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw'
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, hal', ← hal_s]
    exact hrefs'
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have h0 := hext_ok.1 i hi
    change s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
    rw [hrefs_leg]; exact h0
  have hinv' : FullM6HdrInv c F0 ext' s' :=
    ⟨fullM6HdrCfgOk_of_m6Geom hm6', m6HdrExtOk_of_m6Geom hm6',
     ⟨hlen', ⟨F_cur', hw_leg⟩⟩, hlm, arenaVarsNodup_to_legacy (hal'.symm ▸ hnd'),
     ⟨hll', hel'.symm ▸ hext_ok.2⟩, hdm'⟩
  have hok1' : r = 1#64 → s'.core.cur_level = 0 ∧ s'.core.inconsistent = 0#64 := fun hr1 => by
    obtain ⟨hc0, hi0⟩ := hok1 hr1
    exact ⟨by rw [hcl', hc0]; rfl, hi0⟩
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hm6')
    (fun hi =>
      let ⟨h1, h2⟩ := hw2a' hi
      ⟨h1, legacy_m6ExtW2bPres_of_dense hi.1 h1.1 (h1.2.trans hi.2.symm) h2⟩)
    hlen' ⟨hinv', hr_cases, hcv', hfuel', huns20, hok1'⟩
    (close_fullM6HdrMem_arrSet_compat compactFlushArrs_nodup rfl rfl hhdr
      (CompactCfgCompat.of_cfgEq hfr'.cfg) hin hout hm')

/-- `2`: `kissat_compact_mark_live` (`6`-array explicit-atom entailment). -/
theorem compactMarkLive_legacy_le :
    Proof.Compact.Spec.compactMarkLiveSpec.Le Spec.Compact.compactMarkLiveSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨F0, F_cur⟩, R, rfl, hlen, hsp, hm, hQ⟩
  obtain ⟨_, hw0, hlm, hnd, hext_ok, hdm0⟩ := hsp
  obtain ⟨_, hmv, hac, hwc, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hok : CompactMarkLiveOk (toFullHdr c s) s.core.vals s.core.flags s.core.wvec
      s.core.wstk s.core.arena s.scratch.work_stk1 :=
    { max_vars_lt := hmv ▸ c.hmaxv
      arena_cap_lt := hac ▸ c.harena
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      fl_len := hmv.symm ▸ hlen.core_ok.flags_len
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      ws1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      watch_bounds := fun l hl => by
        rw [hwl]; exact hw0.watches.bounds l (hcv ▸ hl) }
  legacy_open [.vals, .flags, .wvec, .wstk, .arena, .work_stk1] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.core.flags, s.core.wvec, s.core.wstk, s.core.arena,
    s.scratch.work_stk1, hole c s [.vals, .flags, .wvec, .wstk, .arena, .work_stk1] ⋆ R,
    hok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro ws1' m' hws1_len hm'
  let s' : FullState := { s with scratch := { s.scratch with work_stk1 := ws1' } }
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen fun a => by cases a <;> first | exact hws1_len | rfl
  have hmod : ScratchModifies [.work_stk1] s s' := fun f hf => by
    cases f <;> first | rfl | exact absurd (by decide) hf
  refine hQ () s' m' hlen' ⟨rfl, hmod, ⟨hlen', hw0, hlm, hnd, hext_ok, hdm0⟩⟩ ?_
  legacy_close [.vals, .flags, .wvec, .wstk, .arena, .work_stk1] (s := s') at hm'

/-- `3`: `kissat_compact_assign_map` (`3`-array explicit-atom entailment). -/
theorem compactAssignMap_legacy_le :
    Proof.Compact.Spec.compactAssignMapSpec.Le Spec.Compact.compactAssignMapSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, _, hm, hQ⟩
  obtain ⟨_, _, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hlen.core_ok.cur_vars_le
  have hok : CompactAssignMapOk (toFullHdr c s) s.core.vals
      s.scratch.work_stk1 s.scratch.work_stk2 :=
    { cur_vars_lt := by rw [hcv]; omega
      vals_len := by rw [hcv, hlen.core_ok.vals_len]; omega
      vals_lt := by rw [hlen.core_ok.vals_len]; omega
      ws1_len := by rw [hcv, hlen.scratch_ok.work_stk1_len]; omega
      ws1_lt := by rw [hlen.scratch_ok.work_stk1_len]; omega
      ws2_len := by rw [hcv, hlen.scratch_ok.work_stk2_len]; omega
      ws2_lt := by rw [hlen.scratch_ok.work_stk2_len]; omega }
  legacy_open [.vals, .work_stk1, .work_stk2] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.scratch.work_stk1, s.scratch.work_stk2,
    hole c s [.vals, .work_stk1, .work_stk2] ⋆ R, hok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro ncv ws1' ws2' m' h1 h2 hbij hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with work_stk1 := ws1', work_stk2 := ws2' } }
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen fun a => by cases a <;> first | exact h1 | exact h2 | rfl
  have hmod : ScratchModifies [.work_stk1, .work_stk2] s s' := fun f hf => by
    cases f <;> first | rfl | exact absurd (by decide) hf
  refine hQ (ncv, ()) s' m' hlen' ⟨rfl, hmod, compactBijOk_to_legacy (hcv ▸ hbij)⟩ ?_
  legacy_close [.vals, .work_stk1, .work_stk2] (s := s') at hm'

/-- `4`: `kissat_compact_record_extend` (`3`-array explicit-atom entailment). -/
theorem compactRecordExt_legacy_le :
    Proof.Compact.Spec.compactRecordExtSpec.Le Spec.Compact.compactRecordExtSpec := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨c, s, ⟨⟩, R, rfl, hlen, ⟨hold, hncv_le, hel_le⟩, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hec, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hel := hdr_extend_len_toNat hel_le
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hlen.core_ok.cur_vars_le
  have hcv_eq : (toFullHdr c s).cur_vars = old_cv :=
    BitVec.eq_of_toNat_eq (hcv.trans hold)
  have hok : CompactRecordExtOk (toFullHdr c s) old_cv ncv s.core.vals
      s.scratch.work_stk2 s.scratch.extend_stk :=
    { old_cv_lt := by rw [← hold]; exact Nat.lt_of_le_of_lt hcv_le c.hmaxv
      extend_cap_lt := hec ▸ c.hext
      cur_vars_eq := hcv_eq
      ncv_le := hncv_le
      extend_len_le := by rw [hel, hec]; exact hel_le
      vals_len := by rw [hlen.core_ok.vals_len]; omega
      vals_lt := by rw [hlen.core_ok.vals_len]; omega
      ws2_len := by rw [hlen.scratch_ok.work_stk2_len]; omega
      ws2_lt := by rw [hlen.scratch_ok.work_stk2_len]; omega
      extStk_len := hec.symm ▸ hlen.scratch_ok.extend_stk_len }
  legacy_open [.vals, .work_stk2, .extend_stk] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.scratch.work_stk2, s.scratch.extend_stk,
    hole c s [.vals, .work_stk2, .extend_stk] ⋆ R, hok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro ok elen' extStk' m' hext_len helen_le hfalse hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with extend_stk := extStk', extend_len := elen'.toNat } }
  have hhdr_eq : toFullHdr c s' = (toFullHdr c s).set_extend_len elen' := by
    simp only [toFullHdr, FullHdr.set_extend_len, s', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen fun a => by cases a <;> first | exact hext_len | rfl
  have hmod : ScratchModifies [.extend_stk, .extend_len] s s' := fun f hf => by
    cases f <;> first | rfl | exact absurd (by decide) hf
  have hfalse' : ok = false → s' = s := fun hf => by
    obtain ⟨heq_el, heq_stk⟩ := hfalse hf
    have hel_eq : elen'.toNat = s.scratch.extend_len := by rw [heq_el, hel]
    rcases s with ⟨co, sc⟩
    dsimp only [s'] at heq_stk hel_eq ⊢
    congr 1; cases sc; dsimp only at heq_stk hel_eq ⊢; subst heq_stk; subst hel_eq; rfl
  refine hQ (ok, ()) s' m' hlen' ⟨rfl, hmod, hec ▸ helen_le, hfalse'⟩ ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.vals, .work_stk2, .extend_stk] (s := s') at hm'

/-- `5`: `kissat_compact_binaries` (`4`-array explicit-atom entailment). -/
theorem compactBins_legacy_le :
    Proof.Compact.Spec.compactBinsSpec.Le Spec.Compact.compactBinsSpec := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨c, s, ⟨F0, F_cur⟩, R, rfl, hlen, ⟨hsp, hold, hncv_le, hbij⟩, hm, hQ⟩
  obtain ⟨_, hw0, _, _, _, hdm0⟩ := hsp
  obtain ⟨_, hmv, _, hwc, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcv_eq : (toFullHdr c s).cur_vars = old_cv := BitVec.eq_of_toNat_eq (hcv.trans hold)
  have hok : CompactBinsOk (toFullHdr c s) old_cv ncv s.core.vals
      s.scratch.work_stk1 s.core.wvec s.core.wstk :=
    { max_vars_lt := hmv ▸ c.hmaxv
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_eq := hcv_eq
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      ncv_le := hncv_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      ws1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr }
  have hwat0 : Spec.Dense.WatchesInv F_cur old_cv.toNat s.core.arena_len
      (toFullHdr c s).wlen.toNat s.core.arena s.core.wvec s.core.wstk := by
    have h := hw0.watches
    simp only [Proof.Spec.ModeWatchesInv, hdm0, ↓reduceIte] at h
    rw [hwl, ← hold]
    exact watchesInv_of_legacy h
  legacy_open [.vals, .work_stk1, .wvec, .wstk] at hm
  refine ⟨toFullHdr c s, F_cur, s.scratch.work_stk2, s.core.vals, s.scratch.work_stk1,
    s.core.wvec, s.core.wstk, hole c s [.vals, .work_stk1, .wvec, .wstk] ⋆ R,
    hok, compactBijOk_of_legacy hbij, ⟨s.core.arena_len, s.core.arena, hwat0⟩, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro wu' nb' wvec' wstk' m' h' hwv_len hws_len hbins' hm'
  let s' : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk',
                                   wusable := wu', num_binary := nb' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .wusable rfl c s wu'
    have h2 := toFullHdr_setWord .num_binary rfl c (HdrWordField.wusable.set s wu') nb'
    simpa only [FullHdr.setWord, HdrWordField.set, s', h'] using (h1 ▸ h2).symm
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen fun a => by cases a <;> first | exact hwv_len | exact hws_len | rfl
  have hbins_leg : Proof.Compact.Spec.CompactUnmapBinsOk ncv.toNat s.scratch.work_stk2 F_cur
      s'.core :=
    compactUnmapBinsOk_to_legacy (k := s'.core) (by
      change Spec.Compact.CompactUnmapBinsOk ncv.toNat s.scratch.work_stk2 F_cur
        s.core.cur_vars s.core.wlen wvec' wstk'
      rw [hold, ← hwl]; exact hbins')
  refine hQ () s' m' hlen' ⟨rfl, hbins_leg⟩ ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.vals, .work_stk1, .wvec, .wstk] (s := s') at hm'

/-- `6`: `kissat_compact_arena` (`7`-array explicit-atom entailment). -/
theorem compactArena_legacy_le :
    Proof.Compact.Spec.compactArenaSpec.Le Spec.Compact.compactArenaSpec := by
  rintro ⟨hp, old_cv, ⟨⟩⟩ m Q X ⟨c, s, ⟨F0, F_cur, ncv⟩, R, rfl, hlen, hpre, hm, hQ⟩
  obtain ⟨_, hmv, hac, hwc, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcv_eq : (toFullHdr c s).cur_vars = old_cv :=
    BitVec.eq_of_toNat_eq (hcv.trans hpre.cur_vars_eq)
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hpre.root_level]
  have hpre_new : Spec.Compact.CompactArenaPre F0 F_cur ncv s.scratch.work_stk2 (toFullHdr c s)
      old_cv s.core.arena s.core.vals s.scratch.work_stk1 s.core.wvec s.core.wstk
      s.scratch.last_learned s.scratch.wsort :=
    { max_vars_lt := hmv ▸ c.hmaxv
      arena_cap_lt := hac ▸ c.harena
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_eq := hcv_eq
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      ws1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      ll_len := hlen.scratch_ok.last_learned_len
      ws_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      ext_sound := hpre.ext_sound
      arena_inv := by
        rw [hal, ← hpre.cur_vars_eq]; exact arenaClausesInv_of_legacy hpre.arena_inv
      nodup := hal.symm ▸ arenaVarsNodup_of_legacy hpre.nodup
      dense_zero := hpre.dense_zero
      root_level := hcl_bv
      ncv_le := hpre.ncv_le
      bij := compactBijOk_of_legacy hpre.bij
      vals_tri := hpre.vals_tri
      false_entails := hpre.false_entails
      bins_ok := by
        rw [hwl, ← hpre.cur_vars_eq]; exact compactUnmapBinsOk_of_legacy hpre.bins_ok }
  legacy_open [.arena, .vals, .work_stk1, .wvec, .wstk, .last_learned, .wsort] at hm
  refine ⟨toFullHdr c s, F0, F_cur, ncv, s.scratch.work_stk2, s.core.arena, s.core.vals,
    s.scratch.work_stk1, s.core.wvec, s.core.wstk, s.scratch.last_learned, s.scratch.wsort,
    hole c s [.arena, .vals, .work_stk1, .wvec, .wstk, .last_learned, .wsort] ⋆ R,
    hpre_new, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro ast al' fred' ni' nr' wl' wu' nb' oom' ar' wvec' wstk' ll' ws' m' h' hpost hm'
  let s' : FullState :=
    { core := { s.core with
        arena := ar', arena_len := al'.toNat, arena_garbage := 0#64, first_reducible := fred',
        num_irred := ni', num_redundant := nr', wvec := wvec', wstk := wstk',
        wlen := wl'.toNat, wusable := wu', num_binary := nb', oom := oom' }
      scratch := { s.scratch with last_learned := ll', wsort := ws' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    simp only [toFullHdr, h', compactArenaUpdHdr, s', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen
      (fun a => by
        cases a <;> first
          | exact hpost.ar_len | exact hpost.wvec_len | exact hpost.wstk_len
          | exact hpost.ll_len.trans hlen.scratch_ok.last_learned_len.symm
          | exact hpost.ws_len | rfl)
      (hal_le := by rw [← hac]; exact hpost.al_le)
      (hwl_le := by rw [← hwc]; exact hpost.wl_le)
  have hbins_leg : Proof.Compact.Spec.CompactUnmapBinsOk ncv s.scratch.work_stk2 F_cur s'.core :=
    compactUnmapBinsOk_to_legacy (k := s'.core) (by
      change Spec.Compact.CompactUnmapBinsOk ncv s.scratch.work_stk2 F_cur
        s.core.cur_vars wl'.toNat wvec' wstk'
      rw [hpre.cur_vars_eq]; exact hpost.bins_ok)
  refine hQ (ast, ()) s' m' hlen'
    ⟨rfl, rfl, hpost.ret_cases, hpost.unsat_of_2, hpost.oom_of_3, hbins_leg,
     compactArenaOk_to_legacy (k := s'.core) hpost.arena_ok,
     lastLearnedWf_to_legacy (s := s') hpost.last_learned_wf⟩ ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.arena, .vals, .work_stk1, .wvec, .wstk, .last_learned, .wsort] (s := s') at hm'

/-- `7`: `kissat_compact_variables` (`16`-array `ArrSet` + `FullCfgCompat` entailment). -/
theorem compactVars_legacy_le :
    Proof.Compact.Spec.compactVarsSpec.Le Spec.Compact.compactVarsSpec := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨c, s, ⟨⟩, R, rfl, hlen, ⟨hold, hncv_le, hinv_ok⟩, hm, hQ⟩
  obtain ⟨_, hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcv_eq : (toFullHdr c s).cur_vars = old_cv := BitVec.eq_of_toNat_eq (hcv.trans hold)
  have hold_le : old_cv.toNat ≤ (toFullHdr c s).max_vars.toNat := by
    rw [hmv, ← hold]; exact hlen.core_ok.cur_vars_le
  rw [fullMem_carve_arrSet c s compactVarsArrs compactVarsArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ compactVarsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hcv_eq, hold_le, hncv_le, arrLensOk_of_legacy hlen compactVarsArrs, hinv_ok,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro tgt_asg bst_asg vs' m' h' hlens' hft' hfd' hvals' hws2' hm'
  have hcmp_hdr : CompactCfgCompat (toFullHdr c s) h' :=
    compactVarsUpdHdr_compat (Nat.le_trans hncv_le hold_le)
  obtain ⟨c', hcompat, hhdr_c', hpad_c', _, hcfg_c'⟩ := cfg_of_compactCompat hlen hcmp_hdr
  let s0 : FullState :=
    { core := { s.core with
        vals := vs'.values, flags := vs'.flags, lvl := vs'.level, rsns := vs'.reason
        frame_trail := vs'.frame_trail, frame_dec := vs'.frame_dec
        trail_end := 0, propagated := 0, cur_level := 0, cur_vars := ncv.toNat }
      scratch := { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, walk_best := vs'.walk_best
        score := vs'.score, q_stamp := vs'.q_stamp, q_prev := vs'.q_prev
        q_next := vs'.q_next, pos := vs'.pos } }
  let s' : FullState := s0.withHdr h'
  have hin : ∀ a ∈ compactVarsArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact hws2'.symm | exact absurd ha (by decide)
  have hout : ∀ a ∉ compactVarsArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr_eq : toFullHdr c' s' = h' := toFullHdr_withHdr hcfg_c'
  let h1 : FullHdr :=
    { toFullHdr c s with
      trail_end := 0#64, propagated := 0#64, cur_level := 0#64, unflushed := 0#64,
      confl_ref := 0xFFFFFFFF#64, confl_type := 0#64, cur_vars := ncv, unassigned := ncv,
      target_assigned := tgt_asg, best_assigned := bst_asg }
  have hs'_eq : s' = s0.withHdr h1 := by
    dsimp only [s', h', compactVarsUpdHdr]
    split <;> rfl
  have htr_eq : s'.core.trail_end = 0 ∧ s'.core.propagated = 0 ∧
      s'.core.cur_level = 0 ∧ s'.core.unflushed = 0#64 := by
    rw [hs'_eq]; simp [FullState.withHdr, s0, h1]
  have hcv_eq' : s'.core.cur_vars = ncv.toNat ∧ s'.core.unassigned = ncv := by
    rw [hs'_eq]; simp [FullState.withHdr, s0, h1, BitVec.ofNat_toNat]
  have hcfl_eq : s'.core.confl_ref = 0xFFFFFFFF#64 ∧ s'.core.confl_type = 0#64 := by
    rw [hs'_eq]; simp [FullState.withHdr, s0, h1]
  have hcore_frame : AgreesExcept Proof.Compact.Spec.compactVarsCoreMask s.core s'.core := by
    rw [hs'_eq]
    unfold AgreesExcept Proof.Compact.Spec.compactVarsCoreMask
    simp only [FullState.withHdr, s0, h1, toFullHdr, ↓reduceIte]
    rfl
  have hlens_orig := arrLensOk_of_legacy hlen compactVarsArrs
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length :=
      fun st => by cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ compactVarsArrs
    · rw [hin a.toTag hm, hlens' a.toTag hm, hcmp_hdr.expectedArrLen_eq a.toTag,
        ← hlens_orig a.toTag hm]
    · rw [hout a.toTag hm]
  have hal_eq : s'.core.arena_len = s.core.arena_len := by
    rw [hs'_eq]; simp only [FullState.withHdr, s0, h1, toFullHdr, ↓reduceIte]
  have hwl_eq : s'.core.wlen = s.core.wlen := by
    rw [hs'_eq]; simp only [FullState.withHdr, s0, h1, toFullHdr, ↓reduceIte]
  have htl_eq : s'.core.tmp_len = s.core.tmp_len := by
    rw [hs'_eq]; simp only [FullState.withHdr, s0, h1, toFullHdr, ↓reduceIte]
  have hmc_eq : s'.core.min_clr_len = s.core.min_clr_len := by
    rw [hs'_eq]; simp only [FullState.withHdr, s0, h1, toFullHdr, ↓reduceIte]
  have hel_eq : s'.scratch.extend_len = s.scratch.extend_len := by
    rw [hs'_eq]; simp only [FullState.withHdr, s0, h1, toFullHdr, ↓reduceIte]
  have hlen' : s'.LengthsOk c' :=
    lengthsOk_of_compat_arrays hcompat hlen harr
      (Nat.zero_le _)
      (by
        rw [hcv_eq'.1, hcompat.max_vars]
        exact Nat.le_trans hncv_le (hold ▸ hlen.core_ok.cur_vars_le))
      (by rw [hal_eq, hcompat.arena_cap]; exact hlen.core_ok.arena_len_le)
      (by rw [hwl_eq, hcompat.wcap]; exact hlen.core_ok.wlen_le)
      (by rw [htr_eq.1]; exact Nat.zero_le _) (by rw [htr_eq.2.1]; exact Nat.zero_le _)
      (by rw [htl_eq, hcompat.max_vars]; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc_eq, hcompat.max_vars]; exact hlen.core_ok.min_clr_len_le)
  have hvals_leg : ∀ l < 2 * c'.max_vars, l < 2 * old_cv.toNat → s'.core.vals[l]?.getD 0#8 = 0#8 :=
    fun l hl1 hl2 => hvals' l (by rw [hmv, ← hcompat.max_vars]; exact hl1) hl2
  refine hQ () c' s' m' hcompat hlen'
    ⟨hcore_frame, hft', ⟨0xFFFFFFFF#32, hfd'⟩, htr_eq, hcfl_eq, hcv_eq',
     hvals_leg, ⟨rfl, hel_eq⟩, rfl, rfl⟩
    (close_fullMem_arrSet_compat compactVarsArrs_nodup hhdr_c' hpad_c' hhdr_eq hcmp_hdr
      hin hout hm')

/-- `8`: `kissat_compact_queue_sift` (`2`-array pure pointer entailment). -/
theorem compactSiftQ_legacy_le :
    Proof.Compact.Spec.compactSiftQSpec.Le Spec.Compact.compactSiftQSpec := by
  rintro ⟨qsp, wsp, start, n, ⟨⟩⟩ m Q X ⟨⟨qs, ws⟩, R, hpre, hm, hQ⟩
  refine ⟨qs, ws, R, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2,
    by simpa only [sep_assoc] using hm,
    fun ws' m' h1 h2 h3 hm' => hQ () ws' m' ⟨h1, h2, h3⟩ (by simpa only [sep_assoc] using hm')⟩

/-- `9`: `kissat_compact_queue` (`4`-array explicit-atom entailment). -/
theorem compactQueue_legacy_le :
    Proof.Compact.Spec.compactHeurSpec.Le Spec.Compact.compactQueueSpec := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, hncv_le, hm, hQ⟩
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hlen.core_ok.cur_vars_le
  have hok : CompactQueueOk ncv s.scratch.q_stamp s.scratch.q_prev s.scratch.q_next
      s.scratch.wsort :=
    { ncv_lt := by omega
      qs_len := by rw [hlen.scratch_ok.q_stamp_len]; omega
      qp_len := by rw [hlen.scratch_ok.q_prev_len]; omega
      qn_len := by rw [hlen.scratch_ok.q_next_len]; omega
      ws_len := by rw [hlen.scratch_ok.wsort_len]; omega }
  legacy_open [.q_stamp, .q_prev, .q_next, .wsort] at hm
  refine ⟨toFullHdr c s, s.scratch.q_stamp, s.scratch.q_prev, s.scratch.q_next, s.scratch.wsort,
    hole c s [.q_stamp, .q_prev, .q_next, .wsort] ⋆ R, hok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro qf' ql' qsi' qss' qcs' qs' qp' qn' ws' m' h' hqs hqp hqn hws hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with
        q_first := qf', q_last := ql', q_search_idx := qsi', q_search_stamp := qss',
        q_cur_stamp := qcs', q_stamp := qs', q_prev := qp', q_next := qn', wsort := ws' } }
  have hhdr_eq : toFullHdr c s' = h' := rfl
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen fun a => by
      cases a <;> first | exact hqs | exact hqp | exact hqn | exact hws | rfl
  refine hQ () s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.q_stamp, .q_prev, .q_next, .wsort] (s := s') at hm'

/-- `10`: `kissat_compact_heap_sift` (`3`-array pure pointer entailment). -/
theorem compactSiftH_legacy_le :
    Proof.Compact.Spec.compactSiftHSpec.Le Spec.Compact.compactSiftHSpec := by
  rintro ⟨scp, hpp, psp, start, n, ⟨⟩⟩ m Q X ⟨⟨sc, hp, ps⟩, R, hpre, hm, hQ⟩
  refine ⟨sc, hp, ps, R, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2,
    by simpa only [sep_assoc] using hm,
    fun hp' ps' m' h1 h2 h3 h4 hm' =>
      hQ () (hp', ps') m' ⟨h1, h2, h3, h4⟩ (by simpa only [sep_assoc] using hm')⟩

/-- `11`: `kissat_compact_heap` (`3`-array explicit-atom entailment). -/
theorem compactHeap_legacy_le :
    Proof.Compact.Spec.compactHeurSpec.Le Spec.Compact.compactHeapSpec := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨c, s, ⟨⟩, R, rfl, hlen, hncv_le, hm, hQ⟩
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hlen.core_ok.cur_vars_le
  have hok : CompactHeapOk ncv s.scratch.score s.scratch.heap s.scratch.pos :=
    { ncv_lt := by omega
      sc_len := by rw [hlen.scratch_ok.score_len]; omega
      hp_len := by rw [hlen.scratch_ok.heap_len_arr]; omega
      ps_len := by rw [hlen.scratch_ok.pos_len]; omega }
  legacy_open [.score, .heap, .pos] at hm
  refine ⟨toFullHdr c s, s.scratch.score, s.scratch.heap, s.scratch.pos,
    hole c s [.score, .heap, .pos] ⋆ R, hok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢
    exact hm
  intro hparr' ps' m' hhp hps hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with heap := hparr', pos := ps', heap_len := ncv.toNat } }
  have hhdr_eq : toFullHdr c s' = (toFullHdr c s).set_heap_len ncv := by
    simp only [toFullHdr, FullHdr.set_heap_len, s', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen fun a => by cases a <;> first | exact hhp | exact hps | rfl
  refine hQ () s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.score, .heap, .pos] (s := s') at hm'

/-- `12`: `kissat_compact` (`27`-array `ArrSet` + M6 + `FullCfgCompat` entailment). -/
theorem compact_legacy_le :
    Proof.Compact.Spec.compactSpec.Le Spec.Compact.compactSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, hinv, hm, hQ⟩
  obtain ⟨_, _, hcore, hlm, hnd, hext_ok, hdm0⟩ := hinv
  obtain ⟨F_cur, hw0⟩ := hcore.witness
  obtain ⟨_, hmv_s, hac_s, hwc_s, _, hec_s, hcv_s, hal_s, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hel_s := hdr_extend_len_toNat hext_ok.2
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s compactArrs compactArrs_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  refine ⟨toFullHdr c s, F0, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ compactArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    m6Geom_of_legacy hcfg hext, compactHdrBounds_of_legacy hlen hext_ok.2,
    arrLensOk_of_legacy hlen compactArrs, ⟨F_cur, coreWitnessInv_of_legacy hlen hw0⟩,
    Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen hw0.bcp_ok,
    hal_s.symm ▸ arenaVarsNodup_of_legacy hnd, hal_s.symm ▸ lastLearnedWf_of_legacy hext_ok.1, hdm0,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hm6' _ hfr' hb' hlens' ⟨F_cur', hw'⟩ hwat' hnd' hll' hdm'
    hfd_cases hr_cases hcv_le_h hfuel' huns20 hok1 hm'
  obtain ⟨c', hcompat, hhdr_c', hpad_c', _, hcfg_c'⟩ := cfg_of_compactCompat hlen hfr'.compat
  let s0 := patchCompact s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ compactArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ compactArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c' s' = h' := by
    have hcfg_s0 : (toFullHdr c' s0).CfgEq h' := hcfg_c'
    exact toFullHdr_withHdr hcfg_s0
  have hmx := c.hmaxv; have har := c.harena; have hwc_lt := c.hwcap; have hec_lt := c.hext
  unfold dimacsBound at hmx har hwc_lt hec_lt
  have hcv' : s'.core.cur_vars = h'.cur_vars.toNat := by
    have : s.core.cur_vars < 2 ^ 64 := by have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchCompact, withHdr_core_cur_vars]; exact keep_nat_eq this _
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', s0, patchCompact, withHdr_core_tmp_len, hfr'.tmp_len]
    dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', s0, patchCompact, withHdr_core_min_clr_len, hfr'.min_clr_len]
    dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    have : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
    simp only [s', s0, patchCompact, withHdr_core_arena_len]; exact keep_nat_eq this _
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    have : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
    simp only [s', s0, patchCompact, withHdr_core_wlen]; exact keep_nat_eq this _
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    have : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchCompact, withHdr_core_trail_end]; exact keep_nat_eq this _
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    have : s.core.propagated < 2 ^ 64 := by
      have := hlen.core_ok.propagated_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchCompact, withHdr_core_propagated]; exact keep_nat_eq this _
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    have : s.core.cur_level < 2 ^ 64 := by
      have := hw0.cur_level_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchCompact, withHdr_core_cur_level]; exact keep_nat_eq this _
  have hel' : s'.scratch.extend_len = h'.extend_len.toNat := by
    have : s.scratch.extend_len < 2 ^ 64 := by have := hext_ok.2; omega
    simp only [s', s0, patchCompact, withHdr_scratch_extend_len]; exact keep_nat_eq this _
  have hlens_orig := arrLensOk_of_legacy hlen compactArrs
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length :=
      fun st => by cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ compactArrs
    · rw [hin a.toTag hm, hlens' a.toTag hm, hfr'.compat.expectedArrLen_eq a.toTag,
        ← hlens_orig a.toTag hm]
    · rw [hout a.toTag hm]
  have hmax_eq : h'.max_vars.toNat = c'.max_vars := by
    rw [hfr'.compat.max_vars_eq, hmv_s, hcompat.max_vars]
  have hac_eq : h'.arena_cap.toNat = c'.arena_cap := by
    rw [hfr'.compat.arena_cap_eq, hac_s, hcompat.arena_cap]
  have hwc_eq : h'.wcap.toNat = c'.wcap := by
    rw [hfr'.compat.wcap_eq, hwc_s, hcompat.wcap]
  have hec_eq : h'.extend_cap.toNat = c'.extend_cap := by
    rw [hfr'.compat.extend_cap_eq, hec_s, hcompat.extend_cap]
  have hlen' : s'.LengthsOk c' :=
    lengthsOk_of_compat_arrays hcompat hlen harr
      (Nat.zero_le _)
      (by rw [hcv', ← hmax_eq]; exact hb'.dense.cur_vars_le)
      (by rw [hal', ← hac_eq]; exact hb'.dense.arena_len_le)
      (by rw [hwl', ← hwc_eq]; exact hb'.dense.wlen_le)
      (by rw [hte', hcv']; exact hb'.dense.trail_end_le)
      (by rw [hpr', hte']; exact hb'.dense.propagated_le)
      (by rw [htl', hcompat.max_vars]; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc', hcompat.max_vars]; exact hlen.core_ok.min_clr_len_le)
  have hfd' : ∀ L, 1 ≤ L → L ≤ s'.core.cur_level →
      (s'.core.frame_dec[L]?.getD 0#32).toNat < 2 * s'.core.cur_vars := fun L h1 hL => by
    rcases hfd_cases with hz | ⟨hcl_le, hcv_eq, hfd_eq⟩
    · have h0 : (0#64).toNat = 0 := rfl
      rw [hcl', hz, h0] at hL; omega
    · have hfd_s' : s'.core.frame_dec = s.core.frame_dec := hfd_eq
      have hcv_s' : s'.core.cur_vars = s.core.cur_vars := by rw [hcv', hcv_eq, hcv_s]
      rw [hfd_s', hcv_s']
      exact hw0.frame_dec_lt L h1 (by rw [hcl'] at hL; rw [← hcl_s]; exact Nat.le_trans hL hcl_le)
  have hwat_s' : DenseWatchLargeOk (toFullHdr c' s') (toArrVals s') :=
    Proofs.Dense.denseWatchLargeOk_congr hwat' (congrArg FullHdr.dense_mode hhdr)
      (congrArg FullHdr.cur_vars hhdr) (congrArg FullHdr.arena_len hhdr)
      (congrArg FullHdr.oom hhdr) (hin .arena (by decide))
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hw_leg : FullWitnessInv c' F0 F_cur' s'.core := by
    refine fullWitnessInv_of_core hlen' (by rw [hhdr, hcl']) hfd' hwat_s' ?_
    rw [hhdr]
    exact coreWitnessInv_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw'
  have hlm' : FullLitMarksClear c' s' :=
    FullLitMarksClear.of_compat hcompat hlm
  have hcfg_c' : FullM6HdrCfgOk c' := by
    unfold FullM6HdrCfgOk; rw [hhdr_c']; exact fullM6HdrCfgOk_of_m6Geom hm6'
  have hinv' : FullM6HdrInv c' F0 ext' s' :=
    ⟨hcfg_c', m6HdrExtOk_of_m6Geom hm6',
     ⟨hlen', ⟨F_cur', hw_leg⟩⟩, hlm', arenaVarsNodup_to_legacy (hal'.symm ▸ hnd'),
     ⟨lastLearnedWf_to_legacy (hal'.symm ▸ hll'), by rw [hel', ← hec_eq]; exact hb'.extend_len_le⟩,
     hdm'⟩
  refine hQ (r, ()) c' ext' s' m' hcompat hcfg_c'
    (m6HdrExtOk_of_m6Geom hm6') trivial hlen'
    ⟨hinv', hr_cases, by rw [hcv', ← hcv_s]; exact hcv_le_h, hfuel', huns20,
     fun hr1 => by rw [hcl', hok1 hr1]; rfl⟩
    (close_fullM6HdrMem_arrSet_compat compactArrs_nodup hhdr_c' hpad_c' hhdr hfr'.compat
      hin hout hm')

/-- Row-wise refinement across all `13` rows of `Proof.Compact.Spec.specs` vs
`Spec.Compact.specs`. -/
theorem compact_specRowsLe :
    SpecRowsLe Proof.Compact.Spec.specs Spec.Compact.specs :=
  .cons (SpecEntryLe.of_same compactNeeded_legacy_le) <|
  .cons (SpecEntryLe.of_same compactFlush_legacy_le) <|
  .cons (SpecEntryLe.of_same compactMarkLive_legacy_le) <|
  .cons (SpecEntryLe.of_same compactAssignMap_legacy_le) <|
  .cons (SpecEntryLe.of_same compactRecordExt_legacy_le) <|
  .cons (SpecEntryLe.of_same compactBins_legacy_le) <|
  .cons (SpecEntryLe.of_same compactArena_legacy_le) <|
  .cons (SpecEntryLe.of_same compactVars_legacy_le) <|
  .cons (SpecEntryLe.of_same compactSiftQ_legacy_le) <|
  .cons (SpecEntryLe.of_same compactQueue_legacy_le) <|
  .cons (SpecEntryLe.of_same compactSiftH_legacy_le) <|
  .cons (SpecEntryLe.of_same compactHeap_legacy_le) <|
  .cons (SpecEntryLe.of_same compact_legacy_le) .nil

/-! ## 5. Single-Line `#print axioms` (`<= std3`) -/

#print axioms compact_specs_length
#print axioms compact_specs_sigs
#print axioms compactNeeded_legacy_le
#print axioms compactFlush_legacy_le
#print axioms compactMarkLive_legacy_le
#print axioms compactAssignMap_legacy_le
#print axioms compactRecordExt_legacy_le
#print axioms compactBins_legacy_le
#print axioms compactArena_legacy_le
#print axioms compactVars_legacy_le
#print axioms compactSiftQ_legacy_le
#print axioms compactQueue_legacy_le
#print axioms compactSiftH_legacy_le
#print axioms compactHeap_legacy_le
#print axioms compact_legacy_le
#print axioms compact_specRowsLe

end LeanQbeTest.T.KissatCompactSpecTest
