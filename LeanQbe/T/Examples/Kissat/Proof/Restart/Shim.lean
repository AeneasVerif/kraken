/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Decide.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Restart.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Spec.Float64
import LeanQbe.T.Examples.Kissat.Spec.Limits
import LeanQbe.T.Examples.Kissat.Proofs.Restart.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Restart.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restarting
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restart
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_switch_search_mode
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy-to-FrameCalc Refinement Adapters for `Restart` (`Proof.Restart.Shim`)

Bridges legacy `FullMem` / `FullM6HdrMem` contracts (`Proof.{Backtrack,Decide,Float64,Limits,
Tiers}.Spec` and `Spec.Heap`) to `Proofs.Restart` (`*_wp`, `*_wp_framed`, `*_wp_framedGen`) to
implement `Proof.Restart.Spec.specs` without manually constructing legacy witnesses (`FullCoreInv`
after backtracking uses `fullBacktrackSpec`'s preservation hypothesis directly).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Restart.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Restart
open LeanQbe.T.Examples.Kissat.Proofs.Restart
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
open LeanQbe.T.Examples.Kissat.Proof.Decide.Spec
open LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
open LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Common `FullMem` <-> `ArrSet` & Core-Witness Helpers -/

private abbrev LegacyWit := Proof.Spec.FullWitnessInv

private theorem carve_mem {c : FullCfg} {s : FullState} {sub : List ArrayFieldTag}
    (hnd : sub.Nodup) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) sub (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad) ⋆
      R) m := by
  rw [fullMem_carve_arrSet c s sub hnd] at hm
  simpa only [sep_assoc] using hm

private theorem uncarve_mem {c : FullCfg} {s : FullState} {sub : List ArrayFieldTag}
    (hnd : sub.Nodup) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) sub (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad) ⋆
      R) m) :
    (FullMem c s ⋆ R) m := by
  rw [fullMem_carve_arrSet c s sub hnd]
  simpa only [sep_assoc] using hm

private theorem carve_mem_agr {c : FullCfg} {s : FullState} {sub : List ArrayFieldTag}
    (hnd : sub.Nodup) {vs : ArrVals} (hagr : ∀ a ∈ sub, vs a = toArrVals s a)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) sub vs ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad) ⋆
      R) m) :
    (FullMem c s ⋆ R) m := by
  rw [ArrSet.congr_vals hagr] at hm
  exact uncarve_mem hnd hm

private theorem uncarve_mem_agr {c : FullCfg} {s : FullState} {sub : List ArrayFieldTag}
    (hnd : sub.Nodup) {vs : ArrVals} (hagr : ∀ a ∈ sub, toArrVals s a = vs a)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) sub vs ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sub)) (toArrVals s) ⋆ c.pad) ⋆
      R) m := by
  have hm' := carve_mem hnd hm
  rwa [ArrSet.congr_vals hagr] at hm'

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem hdr_cap_toNat_eqs (c : FullCfg) (s : FullState) :
    let h := toFullHdr c s
    h.max_vars.toNat = c.max_vars ∧ h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧ h.delayed_cap.toNat = c.delayed_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧ h.red_cap.toNat = c.red_cap ∧
    h.extend_cap.toNat = c.extend_cap := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hd := c.hdel; have hs := c.hscr; have hr := c.hred; have he := c.hext
  unfold dimacsBound at hm ha hw hd hs hr he
  dsimp only [toFullHdr]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

private theorem hdr_cur_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    let h := toFullHdr c s
    h.cur_vars.toNat = s.core.cur_vars ∧ h.arena_len.toNat = s.core.arena_len ∧
    h.wlen.toNat = s.core.wlen ∧ h.trail_end.toNat = s.core.trail_end ∧
    h.propagated.toNat = s.core.propagated ∧ h.tmp_len.toNat = s.core.tmp_len ∧
    h.min_clr_len.toNat = s.core.min_clr_len := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  unfold dimacsBound at hm ha hw
  have hcv := hlen.core_ok.cur_vars_le; have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le; have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le; have htl := hlen.core_ok.tmp_len_le
  have hmc := hlen.core_ok.min_clr_len_le
  dsimp only [toFullHdr]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

private theorem denseHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : DenseHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, hac, hwc, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, hte, hpr, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact
    { max_vars_lt := hmv.symm ▸ c.hmaxv
      arena_cap_lt := hac.symm ▸ c.harena
      wcap_lt := hwc.symm ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le }

private theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) {as : List ArrayFieldTag} (hmin : .min_stk ∉ as) :
    ArrLensOk (toFullHdr c s) as (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec⟩ := hdr_cap_toNat_eqs c s
  intro a ha
  cases a with
  | min_stk => exact absurd ha hmin
  | values => exact hlen.core_ok.vals_len.trans (by simp [expectedArrLen, hmv])
  | lit_mark => exact hlen.core_ok.lit_mark_len.trans (by simp [expectedArrLen, hmv])
  | mark => exact hlen.core_ok.mrk_len.trans (by simp [expectedArrLen, hmv])
  | flags => exact hlen.core_ok.flags_len.trans (by simp [expectedArrLen, hmv])
  | level => exact hlen.core_ok.lvl_len.trans (by simp [expectedArrLen, hmv])
  | reason => exact hlen.core_ok.rsns_len.trans (by simp [expectedArrLen, hmv])
  | trail => exact hlen.core_ok.trl_len.trans (by simp [expectedArrLen, hmv])
  | trail_pos => exact hlen.core_ok.trail_pos_len.trans (by simp [expectedArrLen, hmv])
  | tmp_lits => exact hlen.core_ok.tmp_len_arr.trans (by simp [expectedArrLen, hmv])
  | min_clr => exact hlen.core_ok.min_clr_len_arr.trans (by simp [expectedArrLen, hmv])
  | frame_trail => exact hlen.core_ok.frame_trail_len.trans (by simp [expectedArrLen, hmv])
  | frame_dec => exact hlen.core_ok.frame_dec_len.trans (by simp [expectedArrLen, hmv])
  | watch_vec => exact hlen.core_ok.wvec_len.trans (by simp [expectedArrLen, hmv])
  | repr => exact hlen.core_ok.repr_len.trans (by simp [expectedArrLen, hmv])
  | arena => exact hlen.core_ok.arena_len_arr.trans (by simp [expectedArrLen, hac])
  | watch_stk => exact hlen.core_ok.wstk_len_arr.trans (by simp [expectedArrLen, hwc])
  | walk_vals => exact hlen.scratch_ok.walk_vals_len.trans (by simp [expectedArrLen, hmv])
  | phases => exact hlen.scratch_ok.phases_len.trans (by simp [expectedArrLen, hmv])
  | phases_target => exact hlen.scratch_ok.phases_target_len.trans (by simp [expectedArrLen, hmv])
  | phases_best => exact hlen.scratch_ok.phases_best_len.trans (by simp [expectedArrLen, hmv])
  | walk_best => exact hlen.scratch_ok.walk_best_len.trans (by simp [expectedArrLen, hmv])
  | heap => exact hlen.scratch_ok.heap_len_arr.trans (by simp [expectedArrLen, hmv])
  | pos => exact hlen.scratch_ok.pos_len.trans (by simp [expectedArrLen, hmv])
  | shrink_stk => exact hlen.scratch_ok.shrink_stk_len.trans (by simp [expectedArrLen, hmv])
  | q_prev => exact hlen.scratch_ok.q_prev_len.trans (by simp [expectedArrLen, hmv])
  | q_next => exact hlen.scratch_ok.q_next_len.trans (by simp [expectedArrLen, hmv])
  | q_stamp => exact hlen.scratch_ok.q_stamp_len.trans (by simp [expectedArrLen, hmv])
  | wsort => exact hlen.scratch_ok.wsort_len.trans (by simp [expectedArrLen, hmv])
  | work_stk1 => exact hlen.scratch_ok.work_stk1_len.trans (by simp [expectedArrLen, hmv])
  | work_stk2 => exact hlen.scratch_ok.work_stk2_len.trans (by simp [expectedArrLen, hmv])
  | tarjan_mark => exact hlen.scratch_ok.tarjan_mark_len.trans (by simp [expectedArrLen, hmv])
  | tarjan_reach => exact hlen.scratch_ok.tarjan_reach_len.trans (by simp [expectedArrLen, hmv])
  | score => exact hlen.scratch_ok.score_len.trans (by simp [expectedArrLen, hmv])
  | sim_sig => exact hlen.scratch_ok.sim_sig_len.trans (by simp [expectedArrLen, hmv])
  | glue_used => exact hlen.scratch_ok.glue_used_len
  | last_learned => exact hlen.scratch_ok.last_learned_len
  | delayed => exact hlen.scratch_ok.delayed_len_arr.trans (by simp [expectedArrLen, hdc])
  | red_refs => exact hlen.scratch_ok.red_refs_len.trans (by simp [expectedArrLen, hrc])
  | extend_stk => exact hlen.scratch_ok.extend_stk_len.trans (by simp [expectedArrLen, hec])
  | scratch_buf => exact hlen.scratch_ok.scratch_buf_len.trans (by simp [expectedArrLen, hsc])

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
    ∀ pos fuel, Spec.Dense.arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold Spec.Dense.arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, arenaScanRefs_eq_legacy]
    · rfl

private theorem arenaClauseRefs_eq_legacy (k : FullCoreState) :
    Spec.Dense.arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

private theorem watchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.WatchSliceOk F_cur k lit p rem) :
    Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs.symm ▸ h5) ih

private theorem denseWatchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.DenseWatchSliceOk F_cur k lit p rem) :
    Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih => exact .occ h1 h2 h3 h4 h5 (hrefs.symm ▸ h6) ih

private theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  unfold Proof.Spec.ModeWatchesInv at h
  unfold Spec.Dense.ModeWatchesInv
  split
  · have hw : Proof.Spec.WatchesInv F_cur k := by simpa [*] using h
    exact ⟨⟨hw.layout.bounds, hw.layout.pos_off, hw.layout.disjoint, hw.layout.no_sentinel⟩,
      fun l hl => watchSliceOk_of_legacy (hw.slices l hl)⟩
  · have hw : Proof.Spec.DenseWatchesInv F_cur k := by simpa [*] using h
    exact ⟨⟨hw.layout.bounds, hw.layout.pos_off, hw.layout.disjoint, hw.layout.no_sentinel⟩,
      fun l hl => denseWatchSliceOk_of_legacy (hw.slices l hl)⟩

private theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le; have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

private theorem coreWitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : LegacyWit c F0 F_cur s.core) :
    CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, hwl, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have ha : Spec.Dense.ArenaClausesInv F_cur s.core.cur_vars s.core.arena_len s.core.arena :=
    ⟨hw.arena.len_ok,
      fun r hr => by
        rw [hrefs] at hr; have hwf := hw.arena.refs_wf r hr
        simp only [arenaNextOff_eq_legacy] at hwf ⊢; exact hwf,
      fun r hr => by rw [hrefs] at hr; exact hw.arena.shrk_term r hr,
      fun r hr => by rw [hrefs] at hr; exact hw.arena.lits_lt r hr,
      fun r hr => by rw [hrefs] at hr; exact hw.arena.entails r hr⟩
  refine
    { ext_sound := hcv.symm ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by rw [hcv, hal]; exact ha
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
      reason_inv := fun idx hidx hne => by
        rw [hte] at hidx
        have hrs := hw.reason_inv idx hidx hne
        dsimp only [toArrVals] at hrs ⊢
        rw [hcv, hal, hrefs]; exact hrs
      reason_lit_mem := fun idx hidx hne hlg => by
        rw [hte] at hidx
        exact hw.reason_lit_mem idx hidx hne hlg }

private theorem watchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur k lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs ▸ h5) ih

private theorem denseWatchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.DenseWatchSliceOk F_cur k lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih => exact .occ h1 h2 h3 h4 h5 (hrefs ▸ h6) ih

private theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  unfold Spec.Dense.ModeWatchesInv at h
  unfold Proof.Spec.ModeWatchesInv
  split
  · have hw : Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen
        k.arena k.wvec k.wstk := by simpa [*] using h
    exact ⟨⟨hw.layout.bounds, hw.layout.pos_off, hw.layout.disjoint, hw.layout.no_sentinel⟩,
      fun l hl => watchSliceOk_to_legacy (hw.slices l hl)⟩
  · have hw : Spec.Dense.DenseWatchesInv F_cur k.cur_vars k.arena_len k.wlen
        k.arena k.wvec k.wstk := by simpa [*] using h
    exact ⟨⟨hw.layout.bounds, hw.layout.pos_off, hw.layout.disjoint, hw.layout.no_sentinel⟩,
      fun l hl => denseWatchSliceOk_to_legacy (hw.slices l hl)⟩

private theorem legacyWitnessInv_of_core {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {vs : ArrVals} (hlen : s.LengthsOk c) (hagr : ∀ a, vs a = toArrVals s a)
    (hcw : CoreWitnessInv F0 F_cur (toFullHdr c s) vs)
    (hcl_le : s.core.cur_level ≤ s.core.trail_end)
    (hfd : ∀ L, 1 ≤ L → L ≤ s.core.cur_level →
      (s.core.frame_dec[L]?.getD 0#32).toNat < 2 * s.core.cur_vars) :
    LegacyWit c F0 F_cur s.core := by
  obtain ⟨hcv, hal, hwl, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hcl_le
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have hva : vs.values = s.core.vals := hagr .values
  have hlv : vs.level = s.core.lvl := hagr .level
  have hrs : vs.reason = s.core.rsns := hagr .reason
  have htr : vs.trail = s.core.trl := hagr .trail
  have htp : vs.trail_pos = s.core.trail_pos := hagr .trail_pos
  have hft : vs.frame_trail = s.core.frame_trail := hagr .frame_trail
  have har_eq : vs.arena = s.core.arena := hagr .arena
  have hwv_eq : vs.watch_vec = s.core.wvec := hagr .watch_vec
  have hws_eq : vs.watch_stk = s.core.wstk := hagr .watch_stk
  have har : Spec.Dense.ArenaClausesInv F_cur s.core.cur_vars s.core.arena_len s.core.arena := by
    have ha := hcw.arena
    rw [hcv, hal, har_eq] at ha; exact ha
  have ha : FullArenaClausesInv c F_cur s.core :=
    ⟨har.len_ok,
      fun r hr => by
        rw [← hrefs] at hr; have hwf := har.refs_wf r hr
        simp only [← arenaNextOff_eq_legacy] at hwf ⊢; exact hwf,
      fun r hr => by rw [← hrefs] at hr; exact har.shrk_term r hr,
      fun r hr => by rw [← hrefs] at hr; exact har.lits_lt r hr,
      fun r hr => by rw [← hrefs] at hr; exact har.entails r hr⟩
  have hw_m : Spec.Dense.ModeWatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
      s.core.dense_mode s.core.arena s.core.wvec s.core.wstk := by
    have hm := hcw.watches
    rw [hcv, hal, hwl, har_eq, hwv_eq, hws_eq] at hm; exact hm
  refine
    { ext_sound := hcv ▸ hcw.ext_sound
      inconsistent_sound := hcw.inconsistent_sound
      arena := ha
      watches := modeWatchesInv_to_legacy hw_m
      cur_level_le := hcl_le
      trail_lits_lt := by rw [← hte, ← hcv, ← htr]; exact hcw.trail_lits_lt
      trail_vars_nodup := by rw [← hte, ← htr]; exact hcw.trail_vars_nodup
      vals_domain := by rw [← hcv, ← hva]; exact hcw.vals_domain
      vals_true_iff := by rw [← hcv, ← hva, ← hte, ← htr]; exact hcw.vals_true_iff
      vals_false_iff := by rw [← hcv, ← hva, ← hte, ← htr]; exact hcw.vals_false_iff
      lvl_le := by rw [← hte, ← hlv, ← htr, ← hcl]; exact hcw.lvl_le
      dec_earliest := by rw [← hte, ← hlv, ← htr, ← hrs]; exact hcw.dec_earliest
      levels_inhabited := by rw [← hcl, ← hte, ← hlv, ← htr]; exact hcw.levels_inhabited
      level0_sound := by rw [← hte, ← hlv, ← htr]; exact hcw.level0_sound
      trail_pos_inv := by rw [← hte, ← htp, ← htr]; exact hcw.trail_pos_inv
      level0_rsn_none := by rw [← hte, ← hlv, ← htr, ← hrs]; exact hcw.level0_rsn_none
      frame_trail_lt := by rw [← hcl, ← hft, ← hte]; exact hcw.frame_trail_lt
      frame_trail_mono := by rw [← hcl, ← hft]; exact hcw.frame_trail_mono
      frame_trail_before_lt := by rw [← hcl, ← hft, ← hlv, ← htr]; exact hcw.frame_trail_before_lt
      frame_dec_lt := hfd
      reason_inv := fun idx hidx hne => by
        have hrs' := hcw.reason_inv idx (hte.symm ▸ hidx) (by rw [htr, hrs]; exact hne)
        rw [htr, hrs, hlv, hcv, hal, har_eq, hrefs] at hrs'; exact hrs'
      reason_lit_mem := fun idx hidx hne hlg => by
        have hlm := hcw.reason_lit_mem idx (hte.symm ▸ hidx)
          (by rw [htr, hrs]; exact hne) (by rw [htr, hrs]; exact hlg)
        rw [htr, hrs, har_eq] at hlm; exact hlm }

private theorem coreHdrEq_of_coreEq {c : FullCfg} {s s' : FullState}
    (hc : s'.core = s.core) : CoreHdrEq (toFullHdr c s) (toFullHdr c s') := by
  rcases s with ⟨kc, sc⟩; rcases s' with ⟨kc', sc'⟩
  dsimp only at hc; rw [hc]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem coreArrsEq_of_eq {s s' : FullState} {vs : ArrVals}
    (hc : s'.core = s.core) (hagr : ∀ a, vs a = toArrVals s a) :
    CoreArrsEq vs (toArrVals s') :=
  ⟨(congrArg FullCoreState.vals hc).trans (hagr .values).symm,
   (congrArg FullCoreState.flags hc).trans (hagr .flags).symm,
   (congrArg FullCoreState.lvl hc).trans (hagr .level).symm,
   (congrArg FullCoreState.rsns hc).trans (hagr .reason).symm,
   (congrArg FullCoreState.trl hc).trans (hagr .trail).symm,
   (congrArg FullCoreState.trail_pos hc).trans (hagr .trail_pos).symm,
   (congrArg FullCoreState.frame_trail hc).trans (hagr .frame_trail).symm,
   (congrArg FullCoreState.frame_dec hc).trans (hagr .frame_dec).symm,
   (congrArg FullCoreState.arena hc).trans (hagr .arena).symm,
   (congrArg FullCoreState.wvec hc).trans (hagr .watch_vec).symm,
   (congrArg FullCoreState.wstk hc).trans (hagr .watch_stk).symm⟩

private theorem f64u1_to_toU64 {Γ : Env} (h : Γ.Has "f64u_to_u64" f64uPure1Spec) :
    Γ.Has "f64u_to_u64" f64uToU64Spec := fun a m Q X hsp => h a m Q X hsp

private theorem f64u1_to_log10 {Γ : Env} (h : Γ.Has "f64u_log10_u64" f64uPure1Spec) :
    Γ.Has "f64u_log10_u64" f64uLog10U64Spec := fun a m Q X hsp => h a m Q X hsp

private theorem f64u2_to_mul {Γ : Env} (h : Γ.Has "f64u_mul" f64uPure2Spec) :
    Γ.Has "f64u_mul" f64uMulSpec := fun a m Q X hsp => h a m Q X hsp

private theorem f64u2_to_sub {Γ : Env} (h : Γ.Has "f64u_sub" f64uPure2Spec) :
    Γ.Has "f64u_sub" f64uSubSpec := fun a m Q X hsp => h a m Q X hsp

private theorem f64u2_to_nlog {Γ : Env} (h : Γ.Has "kissat_nlogpown" f64uPure2Spec) :
    Γ.Has "kissat_nlogpown" kissatNlogpownSpec := fun a m Q X hsp => h a m Q X hsp

/-! ## 2. `kissat_restarting` Implementation -/

private theorem fullArrs_with_restarting (c : FullCfg) (s : FullState) (rt' rl' : BitVec 64) :
    FullArrs c { core := s.core, scratch := { s.scratch with
      rel_trigger := rt', restart_limit := rl' } } = FullArrs c s := by
  rcases s with ⟨kc, ⟨⟩⟩; rfl

private theorem scratchLengths_with_restarting (c : FullCfg) (sc : FullScratch)
    (rt' rl' : BitVec 64) (h : FullScratch.LengthsOk c sc) :
    FullScratch.LengthsOk c { sc with rel_trigger := rt', restart_limit := rl' } := by
  cases sc; cases h; constructor <;> assumption

private theorem toFullHdr_with_restarting (c : FullCfg) (s : FullState) (rt' rl' : BitVec 64) :
    toFullHdr c { core := s.core, scratch := { s.scratch with
      rel_trigger := rt', restart_limit := rl' } } =
      restartingHdr (toFullHdr c s) rt' rl' := by
  rcases s with ⟨kc, ⟨⟩⟩
  unfold toFullHdr restartingHdr FullHdr.set_restart_limit FullHdr.set_rel_trigger
  rfl

/-- Legacy-to-FrameCalc adapter for `kissat_restarting`. -/
public theorem restarting_impl (Γ : Env)
    (hSub : Γ.Has "f64u_sub" f64uPure2Spec) (hMul : Γ.Has "f64u_mul" f64uPure2Spec)
    (hLog : Γ.Has "f64u_log10_u64" f64uPure1Spec) (hTo : Γ.Has "f64u_to_u64" f64uPure1Spec) :
    SpecEntry.Impl Γ Src.Restart.kissat_restarting
      ⟨"kissat_restarting", [i64], [i64], Proof.Restart.Spec.restartDueSpec, true⟩ := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  obtain ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩ := FullContract.elim hpre
  rw [fullMem_eq_hdr, sep_assoc] at hm
  refine kissat_restarting_wp Γ (f64u2_to_sub hSub) (f64u2_to_mul hMul)
    (f64u1_to_log10 hLog) (f64u1_to_toU64 hTo) (c.hdr, ()) m Q X
    ⟨toFullHdr c s, FullArrs c s ⋆ R, hm, fun rt' rl' r m' hror _ hm' => ?_⟩
  let s' : FullState := { core := s.core, scratch := { s.scratch with
    rel_trigger := rt', restart_limit := rl' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, scratchLengths_with_restarting c s.scratch _ _ hlen.scratch_ok⟩
  have hmem' : (FullMem c s' ⋆ R) m' := by
    rw [fullMem_eq_hdr, toFullHdr_with_restarting, fullArrs_with_restarting, sep_assoc]
    exact hm'
  exact hQ (r, ()) s' m' hlen' ⟨rfl, hror, ⟨rfl, rfl⟩⟩ hmem'

/-! ## 3. `kissat_restart` Implementation -/

private def RsCoreMod (s0 s : FullState) : Prop :=
  s.core = { s0.core with
    vals := s.core.vals, lvl := s.core.lvl, rsns := s.core.rsns,
    trl := s.core.trl, trail_pos := s.core.trail_pos,
    trail_end := s.core.trail_end, propagated := s.core.propagated,
    cur_level := s.core.cur_level, unassigned := s.core.unassigned }

private theorem rsCoreMod_refl (s : FullState) : RsCoreMod s s := by
  rcases s with ⟨kc, sc⟩; cases kc; rfl

private theorem rsCoreMod_trans {a b c : FullState}
    (hab : RsCoreMod a b) (hc : b.core = c.core) : RsCoreMod a c := by
  unfold RsCoreMod at hab ⊢
  rw [← hc]; exact hab

private theorem rsCoreMod_backtrack {s0 s3 s4 : FullState} (h03 : RsCoreMod s0 s3)
    {vals' lvl' rsns' trl' tp' te' prop' cl' unass'}
    (hc4 : s4.core = { s3.core with
      vals := vals', lvl := lvl', rsns := rsns', trl := trl',
      trail_pos := tp', trail_end := te', propagated := prop',
      cur_level := cl', unassigned := unass' }) :
    RsCoreMod s0 s4 := by
  unfold RsCoreMod at h03 ⊢
  rw [hc4, h03]

private def RsHInv (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat))
    (s0 : FullState) (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (F : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧ ∃ s : FullState,
    s.LengthsOk c ∧ RsCoreMod s0 s ∧ FullCoreInv c F0 s ∧ LegacyWit c F0 F_cur s.core ∧
    ScratchModifies.extPres s0 s ∧ h = toFullHdr c s ∧ (∀ a, vs a = toArrVals s a) ∧
    F = (ArrSet h (ArrayFieldTag.all.filter (· ∉ restartArrs)) (toArrVals s) ⋆ c.pad)

private theorem rsSetRestarts_inv {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} :
    ∀ hp h vs F v, RsHInv c F0 F_cur s0 hp h vs F →
      RsHInv c F0 F_cur s0 hp (h.set_restarts v) vs F := by
  rintro hp h vs F v ⟨rfl, s, hlen, hmod, hinv, hw, hext, rfl, hagr, rfl⟩
  let s' : FullState := { core := s.core, scratch := { s.scratch with restarts := v } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, by cases s.scratch; cases hlen.scratch_ok; constructor <;> assumption⟩
  have hinv' : FullCoreInv c F0 s' := ⟨hlen', F_cur, hw⟩
  have hhdr' : toFullHdr c s' = (toFullHdr c s).set_restarts v := by
    rcases s with ⟨kc, ⟨⟩⟩; unfold toFullHdr FullHdr.set_restarts; rfl
  have hrest : ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ restartArrs))
        (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ restartArrs)) (toArrVals s) := by
    rw [ArrSet.congr_hdr (show (toFullHdr c s').CfgEq (toFullHdr c s) from rfl)]
    apply ArrSet.congr_vals; intro a ha; cases a <;> first | exact absurd ha (by decide) | rfl
  have hagr' : ∀ a, vs a = toArrVals s' a := fun a => by
    have h1 := hagr a
    rcases s with ⟨kc, ⟨⟩⟩; cases a <;> exact h1
  exact ⟨rfl, s', hlen', hmod, hinv', hw, hext, hhdr'.symm, hagr', by rw [← hhdr', hrest]⟩

private theorem adapt_rsRandLvl {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} {Γ : Env}
    (hRandLvl : Γ.Has "kissat_next_random_decision_level" Proof.Decide.Spec.randecVarLvlSpec) :
    Γ.Has "kissat_next_random_decision_level"
      (rsRandLvlSpecWith (fun _ _ => True) (fun _ _ => True) (RsHInv c F0 F_cur s0)) := by
  rintro ⟨hp, max_lvl, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _, _,
    ⟨rfl, s, hlen, hmod, hinv, hw, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  refine hRandLvl (c.hdr, max_lvl, ()) m Q X
    ⟨c, s, (), R, rfl, hlen, trivial,
      carve_mem_agr restartArrs_nodup (fun a _ => hagr a) hm, ?_⟩
  rintro ⟨r, ⟨⟩⟩ s' m' hlen' ⟨hcore', hext', hgu', hrv'⟩ hm'
  have hcore_eq : s'.core = s.core := hcore'
  have hInv' : RsHInv c F0 F_cur s0 c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ restartArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨rfl, s', hlen', rsCoreMod_trans hmod hcore_eq.symm,
      ⟨hlen', F_cur, hcore_eq ▸ hw⟩, hcore_eq ▸ hw,
      ⟨hext'.1.trans hext.1, hext'.2.trans hext.2⟩, rfl, fun _ => rfl, rfl⟩
  have hca : CoreArrsEq vs (toArrVals s') := coreArrsEq_of_eq hcore_eq hagr
  have hcv_eq := (hdr_cur_toNat_eqs c s hlen).1
  have hrv'' : RandecVarOk (toFullHdr c s) vs.flags vs.values r := by
    rw [show vs.flags = s.core.flags from hagr .flags,
      show vs.values = s.core.vals from hagr .values]
    rcases hrv' with rfl | ⟨hlt, hfl, hvl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hcv_eq.symm ▸ hlt, hfl, hvl⟩
  refine hQ (toFullHdr c s') (toArrVals s') r _ m' (coreHdrEq_of_coreEq hcore_eq) trivial
    (arrLensOk_of_legacy hlen' (by decide)) hca trivial ?_ hrv'' hInv'
    (carve_mem restartArrs_nodup hm')
  intro j hj
  rw [show vs.glue_used = s.scratch.glue_used from hagr .glue_used]
  exact hgu' j hj

private theorem adapt_rsNextDec {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} {Γ : Env}
    (hNextDec : Γ.Has "kissat_next_decision_variable" Proof.Decide.Spec.nextDecVarSpec) :
    Γ.Has "kissat_next_decision_variable"
      (rsNextDecSpecWith (fun _ _ => True) (fun _ _ => True) (RsHInv c F0 F_cur s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _, _,
    ⟨rfl, s, hlen, hmod, hinv, hw, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  refine hNextDec (c.hdr, ()) m Q X
    ⟨c, s, (), R, rfl, hlen, trivial,
      carve_mem_agr restartArrs_nodup (fun a _ => hagr a) hm, ?_⟩
  rintro ⟨r, ⟨⟩⟩ s' m' hlen' ⟨hcore', hext', hnd'⟩ hm'
  have hcore_eq : s'.core = s.core := hcore'
  have hInv' : RsHInv c F0 F_cur s0 c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ restartArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨rfl, s', hlen', rsCoreMod_trans hmod hcore_eq.symm,
      ⟨hlen', F_cur, hcore_eq ▸ hw⟩, hcore_eq ▸ hw,
      ⟨hext'.1.trans hext.1, hext'.2.trans hext.2⟩, rfl, fun _ => rfl, rfl⟩
  have hca : CoreArrsEq vs (toArrVals s') := coreArrsEq_of_eq hcore_eq hagr
  have hcv_eq := (hdr_cur_toNat_eqs c s hlen).1
  have hnd'' : r = 0xFFFFFFFFFFFFFFFF#64 ∨
      (r.toNat < (toFullHdr c s).cur_vars.toNat ∧
        vs.values[2 * r.toNat]?.getD 0#8 = 0#8) := by
    rw [show vs.values = s.core.vals from hagr .values]
    rcases hnd' with rfl | ⟨hlt, hv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hcv_eq.symm ▸ hlt, hv⟩
  exact hQ (toFullHdr c s') (toArrVals s') r _ m' (coreHdrEq_of_coreEq hcore_eq) trivial
    (arrLensOk_of_legacy hlen' (by decide)) hca trivial hnd'' hInv'
    (carve_mem restartArrs_nodup hm')

private theorem toFullHdr_with_backtrack (c : FullCfg) (s s' : FullState)
    {vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc'}
    {ta' ba' pt' pb' hp' ps' hl' qsi' qss'}
    (hc : s'.core =
      { s.core with
        vals := vals', lvl := lvl', rsns := rsns', trl := trl',
        trail_pos := tp', trail_end := te', propagated := prop', cur_level := cl',
        unassigned := unass' })
    (hsc : s'.scratch = sc')
    (hfields : sc' =
      { s.scratch with
        target_assigned := ta', best_assigned := ba',
        phases_target := pt', phases_best := pb', heap := hp', pos := ps',
        heap_len := hl', q_search_idx := qsi', q_search_stamp := qss' }) :
    toFullHdr c s' = backtrackHdr (toFullHdr c s) (BitVec.ofNat 64 hl') qsi' qss'
      (BitVec.ofNat 64 te') (BitVec.ofNat 64 prop') (BitVec.ofNat 64 cl')
      unass' ta' ba' := by
  rcases s with ⟨kc, sc⟩; rcases s' with ⟨kc', sc''⟩
  dsimp only at hc hsc; subst hsc; rw [hc, hfields]
  cases kc; cases sc
  unfold toFullHdr backtrackHdr
  rfl

private theorem adapt_rsBack {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} {Γ : Env}
    (hBack : Γ.Has "kissat_backtrack" fullBacktrackSpec) :
    Γ.Has "kissat_backtrack" (rsBackSpecWith (RsHInv c F0 F_cur s0)) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0', F_cur', h, vs, F, R, hok,
    ⟨rfl, s, hlen, hmod, _hinv, hw, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by
    have hcv := hlen.core_ok.cur_vars_le; have hte := hlen.core_ok.trail_end_le
    have hcl := hw.cur_level_le; have hm_lt := c.hmaxv; unfold dimacsBound at hm_lt; omega
  have htl_lt : tl.toNat < s.core.cur_level → tl.toNat < c.max_vars := fun _ => by
    have hcv := hlen.core_ok.cur_vars_le; have hte := hlen.core_ok.trail_end_le
    have hcl := hw.cur_level_le; omega
  have htrl_lt : ∀ i < s.core.trail_end,
      (s.core.trl[i]?.getD 0#32).toNat < 2 * s.core.cur_vars :=
    hw.trail_lits_lt
  refine hBack (c.hdr, tl, ()) m Q X
    ⟨c, s, R, rfl, hlen, hcl_lt, htl_lt, htrl_lt,
      carve_mem_agr restartArrs_nodup (fun a _ => hagr a) hm, ?_⟩
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' _s_bt hlen' hte' hprop' hcl'
    hprobe' hsc_ex _ _ hw_bt _ hm'
  let s' : FullState :=
    { s with
      core :=
        { s.core with
          vals := vals', lvl := lvl', rsns := rsns', trl := trl',
          trail_pos := tp', trail_end := te', propagated := prop', cur_level := cl',
          unassigned := unass' }
      scratch := sc' }
  obtain ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', hsc_eq⟩ := hsc_ex
  have hc_eq : s'.core =
      { s.core with
        vals := vals', lvl := lvl', rsns := rsns', trl := trl',
        trail_pos := tp', trail_end := te', propagated := prop', cur_level := cl',
        unassigned := unass' } := rfl
  have hhdr' := toFullHdr_with_backtrack c s s' hc_eq rfl hsc_eq
  have hcl_le : tl.toNat ≤ s.core.cur_level := by
    rw [← hdr_cur_level_toNat hlen hw.cur_level_le]; exact hok.lvl_le
  have hw' := hw_bt F0 F_cur hw hcl_le
  have hw'_bt := hw_bt F0' F_cur'
    (legacyWitnessInv_of_core hlen hagr hok.witness hw.cur_level_le hw.frame_dec_lt) hcl_le
  have hinv' : FullCoreInv c F0 s' := ⟨hlen', F_cur, hw'⟩
  have hrest : ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ restartArrs))
        (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ restartArrs)) (toArrVals s) := by
    rw [ArrSet.congr_hdr (show (toFullHdr c s').CfgEq (toFullHdr c s) from rfl)]
    apply ArrSet.congr_vals; intro a ha
    have hnot : a ∉ restartArrs := by simpa using (List.mem_filter.mp ha).2
    rcases s with ⟨kc, sc⟩; dsimp only [s', toArrVals]; rw [hsc_eq]
    cases a <;> first | exact absurd hnot (by decide) | rfl
  have hnot_ro : ∀ a, a ∉ backtrackArrays → toArrVals s' a = toArrVals s a := fun a hnot => by
    dsimp only [s', toArrVals]; rw [hsc_eq]
    cases a <;> first | exact absurd hnot (by decide) | rfl
  have hbp : BacktrackPost F0' F_cur' (toFullHdr c s) (toFullHdr c s')
      vs (toArrVals s') tl := by
    have hro_eq : (toArrVals s').flags = vs.flags ∧
        (toArrVals s').frame_trail = vs.frame_trail ∧
        (toArrVals s').score = vs.score ∧ (toArrVals s').q_stamp = vs.q_stamp := by
      dsimp only [toArrVals, s']; rw [hsc_eq]
      exact ⟨(hagr .flags).symm, (hagr .frame_trail).symm,
        (hagr .score).symm, (hagr .q_stamp).symm⟩
    have hcw := coreWitnessInv_of_legacy hlen' hw'_bt
    have hcw' : CoreWitnessInv F0' F_cur' (toFullHdr c s') (toArrVals s') :=
      ⟨hcw.ext_sound, hcw.inconsistent_sound, hcw.arena, hcw.watches,
       hcw.cur_level_le, hcw.trail_lits_lt, hcw.trail_vars_nodup,
       hcw.vals_domain, hcw.vals_true_iff, hcw.vals_false_iff,
       hcw.lvl_le, hcw.dec_earliest, hcw.levels_inhabited, hcw.level0_sound,
       hcw.trail_pos_inv, hcw.level0_rsn_none, hcw.frame_trail_lt,
       hcw.frame_trail_mono, hcw.frame_trail_before_lt,
       hcw.reason_inv, hcw.reason_lit_mem⟩
    have hbt_hl : (toFullHdr c s').heap_len = BitVec.ofNat 64 hl' := by
      dsimp only [toFullHdr, s']; rw [hsc_eq]
    have hbt_qsi : (toFullHdr c s').q_search_idx = qsi' := by
      dsimp only [toFullHdr, s']; rw [hsc_eq]
    have hbt_qss : (toFullHdr c s').q_search_stamp = qss' := by
      dsimp only [toFullHdr, s']; rw [hsc_eq]
    have hbt_te : (toFullHdr c s').trail_end = BitVec.ofNat 64 te' := rfl
    have hbt_pr : (toFullHdr c s').propagated = BitVec.ofNat 64 prop' := rfl
    have hbt_cl : (toFullHdr c s').cur_level = BitVec.ofNat 64 cl' := rfl
    have hbt_ua : (toFullHdr c s').unassigned = unass' := rfl
    have hbt_ta : (toFullHdr c s').target_assigned = ta' := by
      dsimp only [toFullHdr, s']; rw [hsc_eq]
    have hbt_ba : (toFullHdr c s').best_assigned = ba' := by
      dsimp only [toFullHdr, s']; rw [hsc_eq]
    exact
      { hdr_eq := by
          rw [hbt_hl, hbt_qsi, hbt_qss, hbt_te, hbt_pr, hbt_cl, hbt_ua, hbt_ta, hbt_ba]
          exact hhdr'
        bounds := denseHdrBounds_of_legacy hlen'
        lens_ok := fun a ha =>
          arrLensOk_of_legacy hlen' (by decide) a (backtrackArrays_sub_restart ha)
        unowned_eq := fun a hnot => (hnot_ro a hnot).trans (hagr a).symm
        ro_eq := hro_eq
        witness := hcw'
        cur_level_eq := by
          rw [hdr_cur_level_toNat hlen' hw'.cur_level_le,
            hdr_cur_level_toNat hlen hw.cur_level_le]
          exact hcl' }
  have hInv' : RsHInv c F0 F_cur s0 c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ restartArrs))
        (toArrVals s) ⋆ c.pad) :=
    ⟨rfl, s', hlen', rsCoreMod_backtrack hmod hc_eq, hinv', hw',
      ⟨hprobe'.1.1.trans hext.1, hprobe'.1.2.trans hext.2⟩, rfl, fun _ => rfl,
      by rw [← hrest]⟩
  exact hQ (toFullHdr c s') (toArrVals s') m' hbp hInv' (by
    rw [← hrest]; exact carve_mem restartArrs_nodup hm')

/-- Legacy-to-FrameCalc adapter for `kissat_restart`. -/
public theorem restart_impl (Γ : Env)
    (hRandLvl : Γ.Has "kissat_next_random_decision_level" Proof.Decide.Spec.randecVarLvlSpec)
    (hNextDec : Γ.Has "kissat_next_decision_variable" Proof.Decide.Spec.nextDecVarSpec)
    (hBack : Γ.Has "kissat_backtrack" fullBacktrackSpec) :
    SpecEntry.Impl Γ Src.Restart.kissat_restart
      ⟨"kissat_restart", [i64], [], Proof.Restart.Spec.restartSpec, true⟩ := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  obtain ⟨c, s0, F0, R, rfl, hlen0, hinv0, hm, hQ⟩ := FullContract.elim hpre
  obtain ⟨_, F_cur, hw0⟩ := hinv0
  have hinv0' : FullCoreInv c F0 s0 := ⟨hlen0, F_cur, hw0⟩
  refine kissat_restart_wp_framed
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    (fun _ _ _ _ => True) (RsHInv c F0 F_cur s0)
    rsSetRestarts_inv (fun _ => trivial) (fun _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    Γ (adapt_rsRandLvl hRandLvl) (adapt_rsNextDec hNextDec) (adapt_rsBack hBack)
    (c.hdr, ()) m Q X
    ⟨F0, F_cur, toFullHdr c s0, toArrVals s0, _, R,
      denseHdrBounds_of_legacy hlen0,
      arrLensOk_of_legacy hlen0 (by decide),
      coreWitnessInv_of_legacy hlen0 hw0,
      ⟨rfl, s0, hlen0, rsCoreMod_refl s0, hinv0', hw0, ⟨rfl, rfl⟩, rfl, fun _ => rfl, rfl⟩,
      carve_mem restartArrs_nodup hm, ?_⟩
  intro h' vs' F' m' hpost _ ⟨_, s', hlen', hmod', hinv', _, hext', hh_eq, hagr', hFeq⟩ hm'
  subst hh_eq; rw [hFeq] at hm'
  have hcl_le : s'.core.cur_level ≤ s0.core.cur_level := by
    have := hpost.cur_level_le
    rw [hdr_cur_level_toNat hlen' hinv'.witness.choose_spec.cur_level_le,
      hdr_cur_level_toNat hlen0 hw0.cur_level_le] at this
    exact this
  exact hQ () s' m' hlen' ⟨hmod', hinv', hcl_le, hext'⟩
    (carve_mem_agr restartArrs_nodup (fun a _ => hagr' a) hm')

/-! ## 4. `kissat_switch_search_mode` Implementation -/

private noncomputable def swWithHdr (s : FullState) (h : FullHdr) : FullState :=
  { core := s.core
    scratch := { s.scratch with
      stable := h.stable, mode_tick_lim := h.mode_tick_lim,
      mode_confl_lim := h.mode_confl_lim, mode_saved_ticks := h.mode_saved_ticks,
      rel_wait := h.rel_wait, rel_u := h.rel_u, rel_v := h.rel_v,
      rel_trigger := h.rel_trigger, heap_len := h.heap_len.toNat,
      q_search_idx := h.q_search_idx, q_search_stamp := h.q_search_stamp,
      switched := h.switched, mode_count := h.mode_count,
      restart_limit := h.restart_limit, ema_fast_biased := h.ema_fast_biased,
      ema_fast_exp := h.ema_fast_exp, ema_slow_biased := h.ema_slow_biased,
      ema_slow_exp := h.ema_slow_exp } }

private theorem toFullHdr_swWithHdr (c : FullCfg) {s : FullState} {h : FullHdr}
    (hm : SwitchModeHdrMod (toFullHdr c s) h) :
    toFullHdr c (swWithHdr s h) = h := by
  rcases hm with ⟨st, mtl, mcl, mst, rw_, ru, rv, rt, hl, qsi, qss, sw, mc, rl, fb, fe, sb, se,
    rfl⟩
  rcases s with ⟨kc, ⟨⟩⟩
  unfold toFullHdr swWithHdr switchModeHdr
  dsimp only
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases kc; rfl

private noncomputable def swWithHdrArrs (s : FullState) (h : FullHdr) (vs : ArrVals) : FullState :=
  let s1 := swWithHdr s h
  { core := s1.core
    scratch := { s1.scratch with
      heap := vs.heap, pos := vs.pos, score := vs.score, q_stamp := vs.q_stamp,
      glue_used := vs.glue_used } }

private def SwHInv (c : FullCfg) (s0 : FullState) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (F : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧ ∃ s : FullState,
    s.LengthsOk c ∧ s.core = s0.core ∧ ScratchModifies.extPres s0 s ∧
    h = toFullHdr c s ∧ (∀ a ∈ switchModeArrs, vs a = toArrVals s a) ∧
    F = (ArrSet h (ArrayFieldTag.all.filter (· ∉ switchModeArrs)) (toArrVals s) ⋆ c.pad)

private theorem swHInv_trans {c : FullCfg} {s0 : FullState} :
    ∀ {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals} {F : Mem 64 → Prop},
      SwitchModeHdrMod h h' → vs'.flags = vs.flags →
      vs'.heap.length = vs.heap.length → vs'.pos.length = vs.pos.length →
      vs'.score.length = vs.score.length → vs'.q_stamp.length = vs.q_stamp.length →
      vs'.glue_used.length = 64 → (∀ a, a ∉ switchModeArrs → vs' a = vs a) →
      SwHInv c s0 hp h vs F → SwHInv c s0 hp h' vs' F := by
  rintro hp h h' vs vs' F hm hfl hhp hps hsc hqs hgl _
    ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩
  let s' := swWithHdrArrs s h' vs'
  have hsc_ok := hlen.scratch_ok
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok,
      { hsc_ok with
        heap_len_arr := hhp.trans
          (by rw [show vs.heap = s.scratch.heap from hagr .heap (by decide)]
              exact hsc_ok.heap_len_arr)
        pos_len := hps.trans
          (by rw [show vs.pos = s.scratch.pos from hagr .pos (by decide)]
              exact hsc_ok.pos_len)
        q_stamp_len := hqs.trans
          (by rw [show vs.q_stamp = s.scratch.q_stamp from hagr .q_stamp (by decide)]
              exact hsc_ok.q_stamp_len)
        score_len := hsc.trans
          (by rw [show vs.score = s.scratch.score from hagr .score (by decide)]
              exact hsc_ok.score_len)
        glue_used_len := hgl }⟩
  have hhdr' : toFullHdr c s' = h' := by
    change toFullHdr c (swWithHdr s h') = h'
    exact toFullHdr_swWithHdr c hm
  have hagr' : ∀ a ∈ switchModeArrs, vs' a = toArrVals s' a := by
    intro a ha
    rcases (by simpa [switchModeArrs] using ha :
        a = .flags ∨ a = .heap ∨ a = .pos ∨ a = .score ∨ a = .q_stamp ∨ a = .glue_used) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hfl.trans (hagr .flags (by decide))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hrest : ArrSet h' (ArrayFieldTag.all.filter (· ∉ switchModeArrs)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ switchModeArrs)) (toArrVals s) := by
    rw [← hhdr', ArrSet.congr_hdr (show (toFullHdr c s').CfgEq (toFullHdr c s) from rfl)]
    apply ArrSet.congr_vals; intro a ha
    have hnot : a ∉ switchModeArrs := by simpa using (List.mem_filter.mp ha).2
    cases a <;> first | exact absurd hnot (by decide) | rfl
  exact ⟨rfl, s', hlen', hcore, hext, hhdr'.symm, hagr', by rw [hrest]⟩

private theorem sw_hdr_sub_eq (h : BitVec 64) : h - 2304#64 = h - 2304 := rfl

private theorem adapt_swWm4Get {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hcfg : FullM6HdrCfgOk c) (hWm4Get : Γ.Has "kissat_get_watermark4" m6Wm4GetSpec) :
    Γ.Has "kissat_get_watermark4"
      (swWm4GetSpecGen (fun _ _ => True) (SwHInv c s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, ⟨rfl, s, hlen, _, _, rfl, hagr, rfl⟩, hm, hQ⟩
  have hm' : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [ArrSet.congr_vals hagr] at hm
    rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s switchModeArrs switchModeArrs_nodup]
    rw [sw_hdr_sub_eq c.hdr] at hm
    simpa only [← sep_assoc] using hm
  refine hWm4Get (c.hdr, ()) m Q X ⟨c, ext, s, R, rfl, hcfg, hm6.len, hlen, hm', fun r _ => ?_⟩
  exact hQ r trivial hm

private theorem adapt_swWm4Set {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hcfg : FullM6HdrCfgOk c) (hWm4Set : Γ.Has "kissat_set_watermark4" (m6HdrW2aSpec [i64] [])) :
    Γ.Has "kissat_set_watermark4"
      (swWm4SetSpecWith (fun _ _ => True) (fun _ _ => True) (SwHInv c s0)) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, _,
    ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  have hm' : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [ArrSet.congr_vals hagr] at hm
    rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s switchModeArrs switchModeArrs_nodup]
    rw [sw_hdr_sub_eq c.hdr] at hm
    simpa only [← sep_assoc] using hm
  refine hWm4Set (c.hdr, v, ()) m Q X
    (m6HdrW2aSpec_of rfl hcfg hm6.len hlen hm' fun _ ext' s' m' hc' hlen' hpr' hext' _ hm_o => ?_)
  rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s' switchModeArrs switchModeArrs_nodup]
    at hm_o
  have hm_o' : (Eq ((toFullHdr c s').At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆
      ArrSet (toFullHdr c s') switchModeArrs (toArrVals s') ⋆
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ switchModeArrs))
        (toArrVals s') ⋆ c.pad) ⋆ R) m' := by
    rw [sw_hdr_sub_eq c.hdr]; simpa only [← sep_assoc] using hm_o
  have hfl_eq : (toArrVals s').flags = vs.flags :=
    (congrArg FullCoreState.flags hc').trans (hagr .flags (by decide)).symm
  have hhp_eq : (toArrVals s').heap.length = vs.heap.length :=
    hlen'.scratch_ok.heap_len_arr.trans (hlen.scratch_ok.heap_len_arr.symm.trans
      (congrArg List.length (hagr .heap (by decide)).symm))
  have hps_eq : (toArrVals s').pos.length = vs.pos.length :=
    hlen'.scratch_ok.pos_len.trans (hlen.scratch_ok.pos_len.symm.trans
      (congrArg List.length (hagr .pos (by decide)).symm))
  have hsc_eq : (toArrVals s').score.length = vs.score.length :=
    hlen'.scratch_ok.score_len.trans (hlen.scratch_ok.score_len.symm.trans
      (congrArg List.length (hagr .score (by decide)).symm))
  have hqs_eq : (toArrVals s').q_stamp.length = vs.q_stamp.length :=
    hlen'.scratch_ok.q_stamp_len.trans (hlen.scratch_ok.q_stamp_len.symm.trans
      (congrArg List.length (hagr .q_stamp (by decide)).symm))
  have hInv' : SwHInv c s0 c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ switchModeArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨rfl, s', hlen', hc'.trans hcore, ⟨hpr'.1.1.1.trans hext.1, hpr'.1.1.2.trans hext.2⟩,
      rfl, fun _ _ => rfl, rfl⟩
  exact hQ (toFullHdr c s') ext' (toArrVals s') _ m' (coreHdrEq_of_coreEq hc') trivial
    ⟨hm6.cfg, hext'⟩ (fun _ => trivial) hlen'.scratch_ok.glue_used_len
    hhp_eq hps_eq hsc_eq hqs_eq hfl_eq trivial hInv' hm_o'

private theorem adapt_swHeapStep {c : FullCfg} {s0 : FullState} {Γ : Env} {nm : String}
    (hStep : Γ.Has nm bubbleUpSpec) :
    Γ.Has nm (swHeapStepSpecWith (SwHInv c s0)) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hInv, hm, hQ⟩
  have hm_rfl := hm
  rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup] at hm_rfl
  have hha : ArrSet h heapArrs vs =
      array (t := i32) h.heap vs.heap ⋆
        (array (t := i32) h.pos vs.pos ⋆ (array64 h.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  refine hStep (hp, v, ()) m Q X ⟨h, vs.heap, vs.pos, vs.score,
    ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs ⋆ F ⋆ R, hok,
    by unfold HeapMem; rw [array64_eq_array] at *; rw [hha] at hm_rfl; framecalc,
    fun hp' ps' m' hhp hps hm' => ?_⟩
  let vs' := { vs with heap := hp', pos := ps' }
  have hrest : ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs' =
      ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs := by
    apply ArrSet.congr_vals; intro a ha; cases a <;> first | exact absurd ha (by decide) | rfl
  have hha' : ArrSet h heapArrs vs' =
      array (t := i32) h.heap hp' ⋆
        (array (t := i32) h.pos ps' ⋆ (array64 h.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  have hgl : vs.glue_used.length = 64 := by
    obtain ⟨_, s, hlen, _, _, _, hagr, _⟩ := hInv
    have hgu : vs.glue_used = s.scratch.glue_used := hagr .glue_used (by decide)
    rw [hgu]; exact hlen.scratch_ok.glue_used_len
  have hInv' := swHInv_trans (vs := vs) (vs' := vs') (switchModeHdrMod_refl h) rfl hhp hps
    rfl rfl hgl (fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl) hInv
  unfold HeapMem at hm'; rw [array64_eq_array] at hm'
  exact hQ hp' ps' m' hhp hps hInv' (by
    rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup, hha', hrest]
    rw [array64_eq_array]
    framecalc)

private theorem adapt_swPushHeap {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    Γ.Has "kissat_push_heap" (swPushHeapSpecWith (SwHInv c s0)) := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hInv, hm, hQ⟩
  have hm_rfl := hm
  rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup] at hm_rfl
  have hha : ArrSet h heapArrs vs =
      array (t := i32) h.heap vs.heap ⋆
        (array (t := i32) h.pos vs.pos ⋆ (array64 h.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  refine hPush (hp, v, ()) m Q X ⟨h, vs.heap, vs.pos, vs.score,
    ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs ⋆ F ⋆ R, hok,
    by unfold HeapMem; rw [array64_eq_array] at *; rw [hha] at hm_rfl; framecalc,
    fun hl' hp' ps' m' hhp hps hm' => ?_⟩
  let h' := h.set_heap_len hl'
  let vs' := { vs with heap := hp', pos := ps' }
  have hrest : ArrSet h' (switchModeArrs.filter (· ∉ heapArrs)) vs' =
      ArrSet h (switchModeArrs.filter (· ∉ heapArrs)) vs := by
    rw [ArrSet.congr_hdr (rfl : h.CfgEq h')]; apply ArrSet.congr_vals; intro a ha
    cases a <;> first | exact absurd ha (by decide) | rfl
  have hha' : ArrSet h' heapArrs vs' =
      array (t := i32) h'.heap hp' ⋆
        (array (t := i32) h'.pos ps' ⋆ (array64 h'.score vs.score ⋆ emp)) := by
    unfold ArrSet heapArrs arrAtom; dsimp only [List.map]
    rw [ArrSet.sepL, ArrSet.sepL, ArrSet.sepL, ArrSet.sepL]
  have hgl : vs.glue_used.length = 64 := by
    obtain ⟨_, s, hlen, _, _, _, hagr, _⟩ := hInv
    have hgu : vs.glue_used = s.scratch.glue_used := hagr .glue_used (by decide)
    rw [hgu]; exact hlen.scratch_ok.glue_used_len
  have hInv' := swHInv_trans (vs := vs) (vs' := vs')
    (switchModeHdrMod_set_heap_len (switchModeHdrMod_refl h) hl')
    rfl hhp hps rfl rfl hgl
    (fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl) hInv
  unfold HeapMem at hm'; rw [array64_eq_array] at hm'
  exact hQ hl' hp' ps' m' hhp hps hInv' (by
    rw [ArrSet.carve heapArrs heapArrs_sub_switch switchModeArrs_nodup heapArrs_nodup, hha', hrest]
    have hh : h'.heap = h.heap := rfl
    have hp_eq : h'.pos = h.pos := rfl
    have hs : h'.score = h.score := rfl
    rw [hh, hp_eq, hs, array64_eq_array]
    framecalc)

private theorem adapt_swEmaSwap {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hEmaSwap : Γ.Has "kissat_swap_averages" Proof.Limits.Spec.step13EmaSwapSpec) :
    Γ.Has "kissat_swap_averages"
      (swEmaSwapSpecGen (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
        (SwHInv c s0)) := by
  rintro ⟨hp, old_m, new_m, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _,
    ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  refine hEmaSwap (c.hdr, old_m, new_m, ()) m Q X
    ⟨c, s, R, rfl, hlen, carve_mem_agr switchModeArrs_nodup hagr hm, ?_⟩
  rintro ⟨⟩ s' m' hcore' hlen' ⟨hext', hgu_pre', hm7'⟩ hm'
  have hcore_eq : s'.core = s.core := hcore'
  have hinit' : ModeStateInitOk s'.scratch.glue_used :=
    ⟨hm7'.1, hm7'.2⟩
  have hfl' : (toArrVals s').flags = vs.flags :=
    (congrArg FullCoreState.flags hcore_eq).trans (hagr .flags (by decide)).symm
  have hInv' : SwHInv c s0 c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ switchModeArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨rfl, s', hlen', hcore_eq.trans hcore, ⟨hext'.1.trans hext.1, hext'.2.trans hext.2⟩,
      rfl, fun _ _ => rfl, rfl⟩
  have hgu_pre'' : GuPrefixPres vs.glue_used s'.scratch.glue_used := by
    have hgu : vs.glue_used = s.scratch.glue_used := hagr .glue_used (by decide)
    rw [hgu]; exact hgu_pre'
  exact hQ (toFullHdr c s') (toArrVals s') _ m' (coreHdrEq_of_coreEq hcore_eq) trivial hfl' trivial
    hgu_pre'' hinit' trivial hInv' (carve_mem switchModeArrs_nodup hm')

private theorem adapt_swDrInit {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hcfg : FullM6HdrCfgOk c) (hDrInit : Γ.Has "kissat_decision_rate_init" m6HdrDrMutSpec) :
    Γ.Has "kissat_decision_rate_init"
      (swDrInitSpecGen (fun _ _ => True) (SwHInv c s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, F, R, hm6, ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩,
    hm, hQ⟩
  have hm' : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [ArrSet.congr_vals hagr] at hm
    rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s switchModeArrs switchModeArrs_nodup]
    rw [sw_hdr_sub_eq c.hdr] at hm
    simpa only [← sep_assoc] using hm
  refine hDrInit (c.hdr, ()) m Q X
    (m6HdrDrMutSpec_of hcfg hm6.len hlen hm' fun ext' m' hi' _ hm_o => ?_)
  rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s switchModeArrs switchModeArrs_nodup]
    at hm_o
  have hm_o' : (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆
      ArrSet (toFullHdr c s) switchModeArrs vs ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ switchModeArrs))
        (toArrVals s) ⋆ c.pad) ⋆ R) m' := by
    rw [ArrSet.congr_vals hagr, sw_hdr_sub_eq c.hdr]
    simpa only [← sep_assoc] using hm_o
  exact hQ ext' m' ⟨hm6.cfg, hi'.1⟩ ⟨hi'.1, hi'.2⟩ (fun _ => trivial)
    ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩ hm_o'

private theorem adapt_swIlog {Γ : Env} (hIlog : Γ.Has "kissat_ilog10" fullIlog10Spec) :
    Γ.Has "kissat_ilog10" ilog10Spec := fun ⟨x, ⟨⟩⟩ m Q X hQ =>
  hIlog (x, ()) m Q X fun r h1 h19 => hQ r h1 h19

private theorem adapt_swGet64 {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hGet64 : Γ.Has "kissat_ext_get64" Proof.Limits.Spec.m7Get64Spec) :
    Γ.Has "kissat_ext_get64" (swGet64SpecWith (SwHInv c s0)) := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _,
    ⟨rfl, s, hlen, _, _, rfl, hagr, rfl⟩, hm, hQ⟩
  refine hGet64 (c.hdr, idx, ()) m Q X
    ⟨c, s, R, rfl, hlen, carve_mem_agr switchModeArrs_nodup hagr hm, ?_⟩
  have hgu : vs.glue_used = s.scratch.glue_used := hagr .glue_used (by decide)
  rw [← hgu]; exact hQ

private theorem adapt_swSet64 {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hSet64 : Γ.Has "kissat_ext_set64" Proof.Limits.Spec.m7Set64Spec) :
    Γ.Has "kissat_ext_set64" (swSet64SpecWith (SwHInv c s0)) := by
  rintro ⟨hp, idx, val, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _,
    ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  refine hSet64 (c.hdr, idx, val, ()) m Q X
    ⟨c, s, R, rfl, hlen, carve_mem_agr switchModeArrs_nodup hagr hm, fun m' hm' => ?_⟩
  have hgu_s : vs.glue_used = s.scratch.glue_used := hagr .glue_used (by decide)
  let gu' := if idx.toNat < 63 then extSet64List vs.glue_used idx.toNat val else vs.glue_used
  have hgu_len : gu'.length = 64 := by
    dsimp only [gu']; split
    · simp [extSet64List, hgu_s, hlen.scratch_ok.glue_used_len]
    · rw [hgu_s]; exact hlen.scratch_ok.glue_used_len
  let s' : FullState := { core := s.core, scratch := { s.scratch with glue_used := gu' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with glue_used_len := hgu_len }⟩
  have hhdr : toFullHdr c s' = toFullHdr c s := by rcases s with ⟨kc, ⟨⟩⟩; rfl
  have hrest : ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ switchModeArrs))
        (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ switchModeArrs)) (toArrVals s) := by
    rw [hhdr]; apply ArrSet.congr_vals; intro a ha
    cases a <;> first | exact absurd ha (by decide) | rfl
  have hagr' : ∀ a ∈ switchModeArrs,
      ({ vs with glue_used := gu' } : ArrVals) a = toArrVals s' a := by
    intro a ha
    rcases (by simpa [switchModeArrs] using ha :
        a = .flags ∨ a = .heap ∨ a = .pos ∨ a = .score ∨ a = .q_stamp ∨ a = .glue_used) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hagr .flags (by decide)
    · exact hagr .heap (by decide)
    · exact hagr .pos (by decide)
    · exact hagr .score (by decide)
    · exact hagr .q_stamp (by decide)
    · rfl
  have hInv' : SwHInv c s0 c.hdr (toFullHdr c s) { vs with glue_used := gu' }
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ switchModeArrs))
        (toArrVals s) ⋆ c.pad) :=
    ⟨rfl, s', hlen', hcore, hext, hhdr.symm, hagr',
      congrArg (· ⋆ c.pad) (by rw [← hrest, hhdr])⟩
  refine hQ m' hInv' ?_
  rw [← hrest, ← hhdr]
  refine uncarve_mem_agr switchModeArrs_nodup (fun a ha => (hagr' a ha).symm) ?_
  simpa only [s', gu', hgu_s, extSet64List, Proof.Limits.Spec.m7Set64List] using hm'

/-- Legacy-to-FrameCalc adapter for `kissat_switch_search_mode`. -/
public theorem switchMode_impl (Γ : Env)
    (hWm4Get : Γ.Has "kissat_get_watermark4" m6Wm4GetSpec)
    (hWm4Set : Γ.Has "kissat_set_watermark4" (m6HdrW2aSpec [i64] []))
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hHeapDown : Γ.Has "kissat_bubble_down" bubbleDownSpec)
    (hHeapPush : Γ.Has "kissat_push_heap" pushHeapSpec)
    (hNlog : Γ.Has "kissat_nlogpown" f64uPure2Spec)
    (hTo : Γ.Has "f64u_to_u64" f64uPure1Spec)
    (hEmaSwap : Γ.Has "kissat_swap_averages" Proof.Limits.Spec.step13EmaSwapSpec)
    (hDrInit : Γ.Has "kissat_decision_rate_init" m6HdrDrMutSpec)
    (hIlog : Γ.Has "kissat_ilog10" fullIlog10Spec)
    (hGet64 : Γ.Has "kissat_ext_get64" Proof.Limits.Spec.m7Get64Spec)
    (hSet64 : Γ.Has "kissat_ext_set64" Proof.Limits.Spec.m7Set64Spec)
    (hLog : Γ.Has "f64u_log10_u64" f64uPure1Spec)
    (hMul : Γ.Has "f64u_mul" f64uPure2Spec) :
    SpecEntry.Impl Γ Src.Restart.kissat_switch_search_mode
      ⟨"kissat_switch_search_mode", [i64], [], Proof.Restart.Spec.switchModeSpec, true⟩ := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  obtain ⟨c, ext, s0, _, R, rfl, hcfg, hext, hlen0, _, hm, hQ⟩ := M6HdrContract.elim hpre
  rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s0 switchModeArrs switchModeArrs_nodup] at hm
  have hm0 : (Eq ((toFullHdr c s0).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      ArrSet (toFullHdr c s0) switchModeArrs (toArrVals s0) ⋆
      (ArrSet (toFullHdr c s0) (ArrayFieldTag.all.filter (· ∉ switchModeArrs))
        (toArrVals s0) ⋆ c.pad) ⋆ R) m := by
    rw [sw_hdr_sub_eq c.hdr]
    simpa only [← sep_assoc] using hm
  have hmv := (hdr_cap_toNat_eqs c s0).1
  have hcv := (hdr_cur_toNat_eqs c s0 hlen0).1
  have hm_max := c.hmaxv; unfold dimacsBound at hm_max
  have hcv_le := hlen0.core_ok.cur_vars_le
  have hok0 : SwitchModeOk (toFullHdr c s0) (toArrVals s0) :=
    { cur_vars_lt := by rw [hcv]; omega
      flags_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen0.core_ok.flags_len]; omega
      heap_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen0.scratch_ok.heap_len_arr]; omega
      pos_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen0.scratch_ok.pos_len]; omega
      score_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen0.scratch_ok.score_len]; omega
      q_stamp_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen0.scratch_ok.q_stamp_len]; omega
      glue_used_len := hlen0.scratch_ok.glue_used_len }
  refine kissat_switch_search_mode_wp_framedGen (fun _ _ => True) (fun _ _ => True)
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ _ _ => True)
    (SwHInv c s0) swHInv_trans
    (fun _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ => trivial)
    Γ (adapt_swWm4Get hcfg hWm4Get) (adapt_swWm4Set hcfg hWm4Set)
    (adapt_swHeapStep hHeapUp) (adapt_swHeapStep hHeapDown) (adapt_swPushHeap hHeapPush)
    (f64u2_to_nlog hNlog) (f64u1_to_toU64 hTo) (adapt_swEmaSwap hEmaSwap)
    (adapt_swDrInit hcfg hDrInit) (adapt_swIlog hIlog) (adapt_swGet64 hGet64)
    (adapt_swSet64 hSet64) (f64u1_to_log10 hLog) (f64u2_to_mul hMul)
    (c.hdr, ()) m Q X
    ⟨toFullHdr c s0, ext, toArrVals s0, _, R, m6Geom_of_legacy hcfg hext, hok0,
      ⟨rfl, s0, hlen0, rfl, ⟨rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩, hm0, ?_⟩
  intro h' ext' vs' F' m' hflex _ ⟨_, s', hlen', hcore', hext', hh_eq, hagr', hFeq⟩ hm'
  subst hh_eq; rw [hFeq] at hm'
  have hm_out : (FullM6HdrMem c ext' s' ⋆ R) m' := by
    rw [ArrSet.congr_vals hagr'] at hm'
    rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s' switchModeArrs switchModeArrs_nodup]
    rw [sw_hdr_sub_eq c.hdr] at hm'
    simpa only [← sep_assoc] using hm'
  exact hQ () ext' s' m' hflex.m6.len trivial hlen' ⟨hcore', hext'⟩ hm_out

end LeanQbe.T.Examples.Kissat.Proof.Restart.Shim
