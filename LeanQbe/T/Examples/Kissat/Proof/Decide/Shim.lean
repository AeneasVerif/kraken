/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Decide.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Spec.Float64
import LeanQbe.T.Examples.Kissat.Spec.Limits
import LeanQbe.T.Examples.Kissat.Proofs.Decide.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Decide.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_decision_variable
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision_level
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide_core
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy-to-FrameCalc Refinement Adapters for `Decide` (`Proof.Decide.Shim`)

Bridges legacy `FullMem` / `FullM6HdrMem` contracts (`Proof.{Backtrack,Float64,Limits,Tiers}.Spec`
and `Spec.Heap`) to `Proofs.Decide` (`*_wp`, `*_wp_framed`, `*_wp_gen`) to implement
`Proof.Decide.Spec.specs` without rebuilding `FullWitnessInv` by hand (`FullCoreInv` is produced
only via `FullCoreInv.with_scratch` and `chronoAssign_preserves_fullCore`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Decide.Shim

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
open LeanQbe.T.Examples.Kissat.Proofs.Decide
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
open LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
open LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Common `FullMem` <-> `ArrSet` Carving & Projection Helpers -/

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

private abbrev LegacyWit := Proof.Spec.FullWitnessInv

private theorem frameDecOk_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : LegacyWit c F0 F_cur s.core) :
    DecideFrameDecOk (toFullHdr c s) s.core.frame_dec := fun L h1 hle => by
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  rw [hcv]; exact hw.frame_dec_lt L h1 (hcl ▸ hle)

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
      srch_ok := by
        rw [hal]; dsimp only [toArrVals]
        change Spec.Arena.arenaLargeSrchOk
          (Spec.Dense.arenaClauseRefs s.core.arena s.core.arena_len) s.core.arena
        rw [hrefs]; exact hw.bcp_ok.srch_ok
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

private theorem coreHdrEq_of_coreEq {c : FullCfg} {s s' : FullState}
    (hc : s'.core = s.core) : CoreHdrEq (toFullHdr c s) (toFullHdr c s') := by
  rcases s with ⟨kc, sc⟩; rcases s' with ⟨kc', sc'⟩
  dsimp only at hc; subst hc
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. `kissat_next_decision_variable` Implementation -/

private theorem toFullHdr_with_nextDecVar (c : FullCfg) (s : FullState)
    (hl' qsi' qss' : BitVec 64) :
    let s' : FullState := { core := s.core, scratch := { s.scratch with
      heap_len := hl'.toNat, q_search_idx := qsi', q_search_stamp := qss' } }
    toFullHdr c s' = nextDecVarHdr (toFullHdr c s) hl' qsi' qss' := by
  rcases s with ⟨kc, ⟨⟩⟩
  unfold toFullHdr nextDecVarHdr FullHdr.set_q_search_stamp FullHdr.set_q_search_idx
    FullHdr.set_heap_len
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Legacy-to-FrameCalc adapter for `kissat_next_decision_variable`. -/
public theorem nextDecVar_impl (Γ : Env)
    (hPop : Γ.Has "kissat_pop_heap" popHeapSpec) :
    SpecEntry.Impl Γ Src.Decide.kissat_next_decision_variable
      ⟨"kissat_next_decision_variable", [i64], [i64],
        Proof.Decide.Spec.nextDecVarSpec, true⟩ := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  obtain ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩ := FullContract.elim hpre
  obtain ⟨hmv, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hm_max : c.max_vars < 2 * dimacsBound := c.hmaxv
  unfold dimacsBound at hm_max
  have hcv_le : s.core.cur_vars ≤ c.max_vars := hlen.core_ok.cur_vars_le
  have hok : NextDecVarOk (toFullHdr c s) (toArrVals s) :=
    { cur_vars_lt := by rw [hcv]; omega
      values_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen.core_ok.vals_len]; omega
      flags_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen.core_ok.flags_len]; exact hcv_le
      heap_le := by
        rw [hcv]; dsimp only [toArrVals]; rw [hlen.scratch_ok.heap_len_arr]; exact hcv_le
      pos_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen.scratch_ok.pos_len]; exact hcv_le
      score_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen.scratch_ok.score_len]; exact hcv_le
      q_prev_le := by
        rw [hcv]; dsimp only [toArrVals]; rw [hlen.scratch_ok.q_prev_len]; exact hcv_le
      q_stamp_le := by
        rw [hcv]; dsimp only [toArrVals]; rw [hlen.scratch_ok.q_stamp_len]; exact hcv_le }
  refine kissat_next_decision_variable_wp Γ hPop (c.hdr, ()) m Q X
    ⟨toFullHdr c s, toArrVals s, _, hok,
      (by have h := carve_mem nextDecVarArrs_nodup hm; rwa [sep_assoc] at h), ?_⟩
  intro hl' qsi' qss' hp' ps' r m' hhp hps hr _ _ hm'
  let s' : FullState := { core := s.core, scratch := { s.scratch with
    heap_len := hl'.toNat, q_search_idx := qsi', q_search_stamp := qss',
    heap := hp', pos := ps' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      heap_len_arr := hhp.trans hlen.scratch_ok.heap_len_arr
      pos_len := hps.trans hlen.scratch_ok.pos_len }⟩
  have hhdr : nextDecVarHdr (toFullHdr c s) hl' qsi' qss' = toFullHdr c s' :=
    (toFullHdr_with_nextDecVar c s hl' qsi' qss').symm
  have hrest : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ nextDecVarArrs))
      (toArrVals s) =
      ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ nextDecVarArrs))
        (toArrVals s') := by
    rw [ArrSet.congr_hdr (rfl : (toFullHdr c s).CfgEq (toFullHdr c s'))]
    apply ArrSet.congr_vals; intro a ha
    cases a <;> first | exact absurd ha (by decide) | rfl
  have hm_out : (FullMem c s' ⋆ R) m' := by
    refine uncarve_mem nextDecVarArrs_nodup ?_
    rw [← hrest, ← hhdr, sep_assoc]
    exact hm'
  refine hQ (r, ()) s' m' hlen' ⟨rfl, ⟨rfl, rfl⟩, ?_⟩ hm_out
  rcases hr with rfl | ⟨hr_lt, hr_val⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hcv ▸ hr_lt, hr_val⟩

/-! ## 3. `kissat_next_random_decision_level` & `kissat_next_random_decision` Implementations -/

private def RdHInv (c : FullCfg) (s0 : FullState) (hp : BitVec 64) (h : FullHdr)
    (vs : ArrVals) (F : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧ ∃ s : FullState,
    s.LengthsOk c ∧ s.core = s0.core ∧ ScratchModifies.extPres s0 s ∧
    h = toFullHdr c s ∧ (∀ a ∈ randecArrs, vs a = toArrVals s a) ∧
    F = (ArrSet h (ArrayFieldTag.all.filter (· ∉ randecArrs)) (toArrVals s) ⋆ c.pad)

private theorem randecOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    RandecOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv_le := hlen.core_ok.cur_vars_le
  exact
    { cur_vars_lt := by rw [hcv]; omega
      values_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen.core_ok.vals_len]; omega
      flags_le := by rw [hcv]; dsimp only [toArrVals]; rw [hlen.core_ok.flags_len]; exact hcv_le
      glue_used_len := hlen.scratch_ok.glue_used_len }

private theorem adapt_rdMode {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hInit : Γ.Has "kissat_mode_state_init" Proof.Limits.Spec.step13M7StateInitSpec) :
    Γ.Has "kissat_mode_state_init" (rdModeSpecWith (fun _ _ => True) (RdHInv c s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _, ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  refine hInit (c.hdr, ()) m Q X
    ⟨c, s, R, rfl, hlen, carve_mem_agr randecArrs_nodup hagr hm, ?_⟩
  intro _ s' m' hcore' hlen' ⟨hext', hgu', hm7⟩ hm'
  dsimp only [fullSafetySlice, PreservesCoreSlice] at hcore' hlen' hm'
  have hcore'_eq : s'.core = s.core := hcore'
  have hagr' : ∀ a ∈ randecArrs,
      ({ vs with glue_used := s'.scratch.glue_used } : ArrVals) a = toArrVals s' a := by
    intro a ha
    have hfl := hagr .flags (by decide)
    have hvl := hagr .values (by decide)
    rcases (by simpa [randecArrs] using ha : a = .values ∨ a = .flags ∨ a = .glue_used) with
      rfl | rfl | rfl
    · exact hvl.trans (congrArg FullCoreState.vals hcore'_eq.symm)
    · exact hfl.trans (congrArg FullCoreState.flags hcore'_eq.symm)
    · rfl
  have hgu'' : GuPrefixPres vs.glue_used s'.scratch.glue_used := fun j hj => by
    rw [show vs.glue_used = s.scratch.glue_used from hagr .glue_used (by decide)]
    exact hgu' j hj
  have hok' : ModeStateInitOk s'.scratch.glue_used := by
    refine ⟨hm7.1, ?_⟩
    dsimp only [extGet64Val, u64Of32Pair, Spec.Limits.guMagicIdx, Spec.Limits.searchMagic]
    dsimp only [Proof.Limits.Spec.M7StateInitOk, Proof.Limits.Spec.m7Get64Val,
      Proof.Limits.Spec.u64Of32Pair, Proof.Limits.Spec.m7GuMagicIdx,
      Proof.Limits.Spec.m7SearchMagic] at hm7
    exact hm7.2
  exact hQ (toFullHdr c s') s'.scratch.glue_used _ m' (coreHdrEq_of_coreEq hcore'_eq) trivial
    hgu'' hok' ⟨rfl, s', hlen', hcore'_eq.trans hcore, ⟨hext'.1.trans hext.1, hext'.2.trans hext.2⟩,
      rfl, hagr', rfl⟩
    (uncarve_mem_agr randecArrs_nodup (fun a ha => (hagr' a ha).symm) hm')

private theorem adapt_rdGet64 {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hGet64 : Γ.Has "kissat_ext_get64" Proof.Limits.Spec.m7Get64Spec) :
    Γ.Has "kissat_ext_get64" (rdGet64SpecWith (RdHInv c s0)) := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _, ⟨rfl, s, hlen, _, _, rfl, hagr, rfl⟩, hm, hQ⟩
  have hgu : vs.glue_used = s.scratch.glue_used := hagr .glue_used (by decide)
  refine hGet64 (c.hdr, idx, ()) m Q X
    ⟨c, s, R, rfl, hlen, carve_mem_agr randecArrs_nodup hagr hm, ?_⟩
  simpa only [hgu, Proof.Limits.Spec.m7Get64Val, extGet64Val, u64Of32Pair,
    Proof.Limits.Spec.u64Of32Pair] using hQ

private theorem adapt_rdSet64 {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hSet64 : Γ.Has "kissat_ext_set64" Proof.Limits.Spec.m7Set64Spec) :
    Γ.Has "kissat_ext_set64" (rdSet64SpecWith (RdHInv c s0)) := by
  rintro ⟨hp, idx, val, ⟨⟩⟩ m Q X
    ⟨h, vs, F, R, _, ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  have hgu : vs.glue_used = s.scratch.glue_used := hagr .glue_used (by decide)
  refine hSet64 (c.hdr, idx, val, ()) m Q X
    ⟨c, s, R, rfl, hlen, carve_mem_agr randecArrs_nodup hagr hm, fun m' hm' => ?_⟩
  let gu' := if idx.toNat < 63 then extSet64List vs.glue_used idx.toNat val else vs.glue_used
  have hgu_eq : gu' = if idx.toNat < 63 then Proof.Limits.Spec.m7Set64List s.scratch.glue_used
      idx.toNat val else s.scratch.glue_used := by
    dsimp only [gu']; rw [hgu]; rfl
  have hgu_len : vs.glue_used.length = 64 := by
    rw [show vs.glue_used = s.scratch.glue_used from hgu]
    exact hlen.scratch_ok.glue_used_len
  let s' : FullState := { s with scratch := { s.scratch with glue_used := gu' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, { hlen.scratch_ok with
      glue_used_len := by
        dsimp only [s', gu']; split
        · simp [extSet64List, hgu_len]
        · exact hgu_len }⟩
  have hhdr : toFullHdr c s' = toFullHdr c s := by rcases s with ⟨kc, ⟨⟩⟩; rfl
  have hrest : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ randecArrs)) (toArrVals s) =
      ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ randecArrs)) (toArrVals s') := by
    rw [hhdr]; apply ArrSet.congr_vals; intro a ha
    cases a <;> first | exact absurd ha (by decide) | rfl
  have hagr' : ∀ a ∈ randecArrs, ({ vs with glue_used := gu' } : ArrVals) a = toArrVals s' a := by
    intro a ha
    rcases (by simpa [randecArrs] using ha : a = .values ∨ a = .flags ∨ a = .glue_used) with
      rfl | rfl | rfl
    · exact hagr .values (by decide)
    · exact hagr .flags (by decide)
    · rfl
  have hInv' : RdHInv c s0 c.hdr (toFullHdr c s) { vs with glue_used := gu' }
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ randecArrs)) (toArrVals s) ⋆ c.pad) :=
    ⟨rfl, s', hlen', hcore, hext, hhdr.symm, fun a ha => hagr' a ha, by rw [hrest, hhdr]⟩
  refine hQ m' hInv' ?_
  rw [hrest, ← hhdr]
  refine uncarve_mem_agr randecArrs_nodup (fun a ha => (hagr' a ha).symm) ?_
  simpa only [s', ← hgu_eq] using hm'

private theorem adapt_rdLcg {c : FullCfg} {s0 : FullState} {Γ : Env}
    (hLcg : Γ.Has "kissat_lcg_next" Proof.Limits.Spec.m7LcgNextSpec) :
    Γ.Has "kissat_lcg_next" (rdLcgSpecWith (RdHInv c s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _, ⟨rfl, s, hlen, hcore, hext, rfl, hagr, rfl⟩, hm, hQ⟩
  refine hLcg (c.hdr, ()) m Q X
    ⟨c, s, R, rfl, hlen, carve_mem_agr randecArrs_nodup hagr hm, fun m' hm' => ?_⟩
  obtain ⟨rng', hrng_def⟩ : ∃ r : BitVec 64, r = lcgNextVal (toFullHdr c s).rng_state := ⟨_, rfl⟩
  have hrng_eq : rng' = Proof.Limits.Spec.m7LcgNextVal s.scratch.rng_state := hrng_def
  let s' : FullState := { core := s.core, scratch := { s.scratch with rng_state := rng' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok, by cases hlen.scratch_ok; constructor <;> assumption⟩
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_rng_state rng' := by
    rcases s with ⟨kc, ⟨⟩⟩; unfold toFullHdr FullHdr.set_rng_state; rfl
  have hrest : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ randecArrs)) (toArrVals s) =
      ArrSet ((toFullHdr c s).set_rng_state rng') (ArrayFieldTag.all.filter (· ∉ randecArrs))
        (toArrVals s') := by
    rw [ArrSet.congr_hdr (rfl : (toFullHdr c s).CfgEq _)]
    apply ArrSet.congr_vals; intro a ha; cases a <;> first | exact absurd ha (by decide) | rfl
  have hInv' : RdHInv c s0 c.hdr ((toFullHdr c s).set_rng_state rng') vs
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ randecArrs)) (toArrVals s) ⋆ c.pad) :=
    ⟨rfl, s', hlen', hcore, hext, hhdr.symm, fun a ha => hagr a ha, congrArg (· ⋆ c.pad) hrest⟩
  rw [← hrng_def] at hQ
  rw [← hrng_eq]
  refine hQ m' hInv' ?_
  rw [← hhdr, hrest, ← hhdr]
  refine uncarve_mem_agr (s := s') randecArrs_nodup (fun a ha => (hagr a ha).symm) ?_
  rw [← hrng_eq] at hm'
  exact hm'

private theorem f64u1_to_log10 {Γ : Env} (h : Γ.Has "f64u_log10_u64" f64uPure1Spec) :
    Γ.Has "f64u_log10_u64" f64uLog10U64Spec := fun a m Q X hsp => h a m Q X hsp

private theorem f64u1_to_toU64 {Γ : Env} (h : Γ.Has "f64u_to_u64" f64uPure1Spec) :
    Γ.Has "f64u_to_u64" f64uToU64Spec := fun a m Q X hsp => h a m Q X hsp

private theorem f64u2_to_mul {Γ : Env} (h : Γ.Has "f64u_mul" f64uPure2Spec) :
    Γ.Has "f64u_mul" f64uMulSpec := fun a m Q X hsp => h a m Q X hsp

/-- Legacy-to-FrameCalc adapter for `kissat_next_random_decision_level`. -/
public theorem randecVarLvl_impl (Γ : Env)
    (hInit : Γ.Has "kissat_mode_state_init" Proof.Limits.Spec.step13M7StateInitSpec)
    (hGet64 : Γ.Has "kissat_ext_get64" Proof.Limits.Spec.m7Get64Spec)
    (hSet64 : Γ.Has "kissat_ext_set64" Proof.Limits.Spec.m7Set64Spec)
    (hLog : Γ.Has "f64u_log10_u64" f64uPure1Spec)
    (hMul : Γ.Has "f64u_mul" f64uPure2Spec)
    (hTo : Γ.Has "f64u_to_u64" f64uPure1Spec)
    (hLcg : Γ.Has "kissat_lcg_next" Proof.Limits.Spec.m7LcgNextSpec) :
    SpecEntry.Impl Γ Src.Decide.kissat_next_random_decision_level
      ⟨"kissat_next_random_decision_level", [i64, i64], [i64],
        Proof.Decide.Spec.randecVarLvlSpec, true⟩ := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, max_lvl, ⟨⟩⟩
  obtain ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩ := FullContract.elim hpre
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  refine kissat_next_random_decision_level_wp_framed (fun _ _ => True) (fun _ _ => True)
    (RdHInv c s) Γ (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (adapt_rdMode hInit) (adapt_rdGet64 hGet64) (adapt_rdSet64 hSet64)
    (f64u1_to_log10 hLog) (f64u1_to_toU64 hTo) (f64u2_to_mul hMul) (adapt_rdLcg hLcg)
    (c.hdr, max_lvl, ()) m Q X
    ⟨toFullHdr c s, toArrVals s, _, R, randecOk_of_legacy hlen,
      ⟨rfl, s, hlen, rfl, ⟨rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩,
      carve_mem randecArrs_nodup hm, ?_⟩
  intro h' gu' r F' m' _ _ _ hgu hrv _ ⟨_, s', hlen', hcore', hext', hh_eq, hagr', hFeq⟩ hm'
  subst hh_eq; rw [hFeq] at hm'
  have hgu_s' : s'.scratch.glue_used = gu' := (hagr' .glue_used (by decide)).symm
  have hrv' : Proof.Decide.Spec.RandecVarOk s r := by
    rcases hrv with rfl | ⟨hlt, hfl, hvl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hcv ▸ hlt, hfl, hvl⟩
  refine hQ (r, ()) s' m' hlen' ⟨hcore', hext', ?_, hrv'⟩
    (carve_mem_agr randecArrs_nodup hagr' hm')
  intro j hj
  rw [hgu_s']
  exact hgu j hj

/-- Legacy-to-FrameCalc adapter for `kissat_next_random_decision`. -/
public theorem randecVar_impl (Γ : Env)
    (hLvl : Γ.Has "kissat_next_random_decision_level" Proof.Decide.Spec.randecVarLvlSpec) :
    SpecEntry.Impl Γ Src.Decide.kissat_next_random_decision
      ⟨"kissat_next_random_decision", [i64], [i64],
        Proof.Decide.Spec.randecVarSpec, true⟩ := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  obtain ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩ := FullContract.elim hpre
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hLvlW : Γ.Has "kissat_next_random_decision_level"
      (randecVarLvlSpecWith (fun _ _ => True) (RdHInv c s)) := by
    rintro ⟨hp1, ml1, ⟨⟩⟩ m1 Q1 X1
      ⟨h1, vs1, F1, R1, _, ⟨rfl, s1, hlen1, hcore1, hext1, rfl, hagr1, rfl⟩, hm1, hQ1⟩
    have hcv1 : (toFullHdr c s1).cur_vars.toNat = s1.core.cur_vars :=
      (hdr_cur_toNat_eqs c s1 hlen1).1
    refine hLvl (c.hdr, ml1, ()) m1 Q1 X1
      ⟨c, s1, (), R1, rfl, hlen1, trivial, carve_mem_agr randecArrs_nodup hagr1 hm1, ?_⟩
    rintro ⟨r1, ⟨⟩⟩ s2 m2 hlen2 ⟨hcore2, hext2, hgu2, hrv2⟩ hm2
    have hcore2_eq : s2.core = s1.core := hcore2
    have hagr2 : ∀ a ∈ randecArrs,
        ({ vs1 with glue_used := s2.scratch.glue_used } : ArrVals) a = toArrVals s2 a := by
      intro a ha
      have hfl := hagr1 .flags (by decide)
      have hvl := hagr1 .values (by decide)
      rcases (by simpa [randecArrs] using ha : a = .values ∨ a = .flags ∨ a = .glue_used) with
        rfl | rfl | rfl
      · exact hvl.trans (congrArg FullCoreState.vals hcore2_eq.symm)
      · exact hfl.trans (congrArg FullCoreState.flags hcore2_eq.symm)
      · rfl
    have hrv2' : Spec.Decide.RandecVarOk (toFullHdr c s1) vs1.flags vs1.values r1 := by
      rw [show vs1.flags = s1.core.flags from hagr1 .flags (by decide),
        show vs1.values = s1.core.vals from hagr1 .values (by decide)]
      rcases hrv2 with rfl | ⟨hlt, hfl, hvl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hcv1.symm ▸ hlt, hfl, hvl⟩
    refine hQ1 (toFullHdr c s2) s2.scratch.glue_used r1 _ m2 (coreHdrEq_of_coreEq hcore2_eq) trivial
      hlen2.scratch_ok.glue_used_len ?_ hrv2'
      ⟨rfl, s2, hlen2, hcore2_eq.trans hcore1, ⟨hext2.1.trans hext1.1, hext2.2.trans hext1.2⟩,
        rfl, hagr2, rfl⟩
      (uncarve_mem_agr randecArrs_nodup (fun a ha => (hagr2 a ha).symm) hm2)
    intro j hj
    rw [show vs1.glue_used = s1.scratch.glue_used from hagr1 .glue_used (by decide)]
    exact hgu2 j hj
  refine kissat_next_random_decision_wp_framed (fun _ _ => True) (RdHInv c s) Γ hLvlW
    (c.hdr, ()) m Q X
    ⟨toFullHdr c s, toArrVals s, _, R, randecOk_of_legacy hlen,
      ⟨rfl, s, hlen, rfl, ⟨rfl, rfl⟩, rfl, fun _ _ => rfl, rfl⟩,
      carve_mem randecArrs_nodup hm, ?_⟩
  intro h' gu' r F' m' _ _ _ hgu hrv _ ⟨_, s', hlen', hcore', hext', hh_eq, hagr', hFeq⟩ hm'
  subst hh_eq; rw [hFeq] at hm'
  have hgu_s' : s'.scratch.glue_used = gu' := (hagr' .glue_used (by decide)).symm
  have hrv' : Proof.Decide.Spec.RandecVarOk s r := by
    rcases hrv with rfl | ⟨hlt, hfl, hvl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hcv ▸ hlt, hfl, hvl⟩
  refine hQ (r, ()) s' m' hlen' ⟨hcore', hext', ?_, hrv'⟩
    (carve_mem_agr randecArrs_nodup hagr' hm')
  intro j hj; rw [hgu_s']; exact hgu j hj

/-! ## 4. `kissat_decide_core` Implementation -/

private def DcUnowned (s : FullState) (vs : ArrVals) : Prop :=
  vs.arena = s.core.arena ∧ vs.watch_vec = s.core.wvec ∧ vs.watch_stk = s.core.wstk

private theorem dcCoreArrsEq_of {s s' : FullState} {vs : ArrVals}
    (hc : s'.core = s.core) (hagr : ∀ a ∈ decideArrs, vs a = toArrVals s a)
    (hu : DcUnowned s vs) : CoreArrsEq vs (toArrVals s') :=
  ⟨(congrArg FullCoreState.vals hc).trans (hagr .values (by decide)).symm,
   (congrArg FullCoreState.flags hc).trans (hagr .flags (by decide)).symm,
   (congrArg FullCoreState.lvl hc).trans (hagr .level (by decide)).symm,
   (congrArg FullCoreState.rsns hc).trans (hagr .reason (by decide)).symm,
   (congrArg FullCoreState.trl hc).trans (hagr .trail (by decide)).symm,
   (congrArg FullCoreState.trail_pos hc).trans (hagr .trail_pos (by decide)).symm,
   (congrArg FullCoreState.frame_trail hc).trans (hagr .frame_trail (by decide)).symm,
   (congrArg FullCoreState.frame_dec hc).trans (hagr .frame_dec (by decide)).symm,
   (congrArg FullCoreState.arena hc).trans hu.1.symm,
   (congrArg FullCoreState.wvec hc).trans hu.2.1.symm,
   (congrArg FullCoreState.wstk hc).trans hu.2.2.symm⟩

private inductive DcHInv (c : FullCfg) (F0 : CNF Nat) (s0 : FullState) :
    BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop where
  | pre (s : FullState) (vs : ArrVals) :
      s.LengthsOk c → s.core = s0.core → FullCoreInv c F0 s → ScratchModifies.extPres s0 s →
      (∀ a ∈ decideArrs, vs a = toArrVals s a) → DcUnowned s vs →
      DcHInv c F0 s0 c.hdr (toFullHdr c s) vs
        (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ decideArrs)) (toArrVals s) ⋆ c.pad)
  | post1 (s_pre s_out : FullState) (vs_out : ArrVals) (lit_d lit_a rsn_a : BitVec 32)
      (flags' : List (BitVec 32)) (unass' : BitVec 64) :
      s_pre.LengthsOk c → s_pre.core = s0.core → FullCoreInv c F0 s_pre →
      s_out.LengthsOk c → ScratchModifies.extPres s0 s_out →
      lit_d.toNat / 2 < s_pre.core.cur_vars →
      lit_a.toNat / 2 < s_pre.core.cur_vars →
      s_pre.core.vals[lit_a.toNat]?.getD 0#8 = 0#8 →
      s_pre.core.trail_end < s_pre.core.cur_vars →
      s_pre.core.cur_level + 1 ≤ c.max_vars →
      flags'.length = c.max_vars →
      s_out.core = { s_pre.core with
        vals := (s_pre.core.vals.set lit_a.toNat 1#8).set (lit_a.toNat ^^^ 1) 0xFF#8
        flags := flags'
        lvl := s_pre.core.lvl.set (lit_a.toNat / 2)
          (BitVec.ofNat 32 (s_pre.core.cur_level + 1))
        rsns := s_pre.core.rsns.set (lit_a.toNat / 2) rsn_a
        trl := s_pre.core.trl.set s_pre.core.trail_end lit_a
        trail_pos := s_pre.core.trail_pos.set (lit_a.toNat / 2)
          (BitVec.ofNat 32 s_pre.core.trail_end)
        frame_trail := s_pre.core.frame_trail.set (s_pre.core.cur_level + 1)
          (BitVec.ofNat 32 s_pre.core.trail_end)
        frame_dec := s_pre.core.frame_dec.set (s_pre.core.cur_level + 1) lit_d
        trail_end := s_pre.core.trail_end + 1
        cur_level := s_pre.core.cur_level + 1
        unassigned := unass' } →
      (∀ a ∈ decideArrs, vs_out a = toArrVals s_out a) → DcUnowned s_out vs_out →
      DcHInv c F0 s0 c.hdr (toFullHdr c s_out) vs_out
        (ArrSet (toFullHdr c s_out) (ArrayFieldTag.all.filter (· ∉ decideArrs))
          (toArrVals s_out) ⋆ c.pad)
  | post2 (s : FullState) (vs : ArrVals) :
      s.LengthsOk c → s0.core.trail_end + 2 ≤ s.core.trail_end →
      (∀ a ∈ decideArrs, vs a = toArrVals s a) → DcUnowned s vs →
      DcHInv c F0 s0 c.hdr (toFullHdr c s) vs
        (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ decideArrs)) (toArrVals s) ⋆ c.pad)

private def dcPushState (s : FullState) (lit_d : BitVec 32) : FullState :=
  let nlvl := s.core.cur_level + 1
  { core := { s.core with
      frame_trail := s.core.frame_trail.set nlvl (BitVec.ofNat 32 s.core.trail_end)
      frame_dec := s.core.frame_dec.set nlvl lit_d
      cur_level := nlvl }
    scratch := s.scratch }

private def dcPushArrVals (s : FullState) (vs : ArrVals) (lit_d : BitVec 32) : ArrVals :=
  let nlvl := s.core.cur_level + 1
  { vs with
    frame_trail := vs.frame_trail.set nlvl (BitVec.ofNat 32 s.core.trail_end)
    frame_dec := vs.frame_dec.set nlvl lit_d }

private inductive DcHAssignPre (c : FullCfg) (F0 : CNF Nat) (s0 : FullState) :
    BitVec 64 → FullHdr → ArrVals → (Mem 64 → Prop) → Prop where
  | push0 (s_pre : FullState) (vs_pre : ArrVals) (lit_d : BitVec 32) :
      s_pre.LengthsOk c → s_pre.core = s0.core → FullCoreInv c F0 s_pre →
      ScratchModifies.extPres s0 s_pre →
      lit_d.toNat / 2 < s_pre.core.cur_vars →
      s_pre.core.trail_end < s_pre.core.cur_vars →
      s_pre.core.cur_level + 1 ≤ c.max_vars →
      (∀ a ∈ decideArrs, vs_pre a = toArrVals s_pre a) → DcUnowned s_pre vs_pre →
      DcHAssignPre c F0 s0 c.hdr (toFullHdr c (dcPushState s_pre lit_d))
        (dcPushArrVals s_pre vs_pre lit_d)
        (ArrSet (toFullHdr c (dcPushState s_pre lit_d))
          (ArrayFieldTag.all.filter (· ∉ decideArrs))
          (toArrVals (dcPushState s_pre lit_d)) ⋆ c.pad)
  | pushHi (s : FullState) (vs : ArrVals) :
      s.LengthsOk c → s0.core.trail_end + 1 ≤ s.core.trail_end →
      s.core.trail_end < s.core.cur_vars →
      0 < s.core.cur_level → s.core.cur_level < 2 ^ 32 →
      (∀ a ∈ decideArrs, vs a = toArrVals s a) → DcUnowned s vs →
      DcHAssignPre c F0 s0 c.hdr (toFullHdr c s) vs
        (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ decideArrs)) (toArrVals s) ⋆ c.pad)

private def DcOut (h : FullHdr) (vs : ArrVals) (h' : FullHdr) (vs' : ArrVals) : Prop :=
  h'.cur_level = h.cur_level ∨
  ∃ lit : BitVec 32,
    vs'.trail = vs.trail.set h.trail_end.toNat lit ∧
    vs'.reason = vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32 ∧
    vs'.frame_dec = vs.frame_dec.set h'.cur_level.toNat lit

private theorem decide_assign_preserves_fullCore {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    (hinv : FullCoreInv c F0 s) {lit : BitVec 32} {flags' : List (BitVec 32)}
    {unass' : BitVec 64} {phases' : List (BitVec 8)}
    (hfll : flags'.length = c.max_vars) (hphl : phases'.length = c.max_vars)
    (hlit : lit.toNat < 2 * s.core.cur_vars) (hun : s.core.vals[lit.toNat]?.getD 0#8 = 0#8)
    (hnlvl_le : s.core.cur_level + 1 ≤ c.max_vars) :
    let nlvl := s.core.cur_level + 1
    let ftrl' := s.core.frame_trail.set nlvl (BitVec.ofNat 32 s.core.trail_end)
    let fdec' := s.core.frame_dec.set nlvl lit
    let s' : FullState :=
      { core := { s.core with
          vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := flags', lvl := s.core.lvl.set (lit.toNat / 2) (BitVec.ofNat 32 nlvl)
          rsns := s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
          trl := s.core.trl.set s.core.trail_end lit
          trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
          frame_trail := ftrl', frame_dec := fdec', trail_end := s.core.trail_end + 1
          cur_level := nlvl, unassigned := unass', unflushed := s.core.unflushed }
        scratch := { s.scratch with phases := phases' } }
    FullCoreInv c F0 s' := by
  intro nlvl ftrl' fdec' s'
  obtain ⟨F_cur, hw⟩ := hinv.witness
  have hcl := hinv.lengths.core_ok
  have hsok' : ({ s.scratch with phases := phases' } : FullScratch).LengthsOk c :=
    { hinv.lengths.scratch_ok with phases_len := hphl }
  have hmaxv := c.hmaxv; unfold dimacsBound at hmaxv
  have hcv := hcl.cur_vars_le
  have hte_lt : s.core.trail_end < s.core.cur_vars := hw.trail_end_lt_of_unassigned hlit hun
  have hte_lt32 : s.core.trail_end < 2 ^ 32 := by omega
  have hnot_var : ∀ i < s.core.trail_end, (s.core.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 :=
    (hw.vals_zero_iff hlit).mp hun
  have hft_get : ∀ L ≤ nlvl, (ftrl'[L]?.getD 0#32).toNat =
      if L = nlvl then s.core.trail_end
      else (s.core.frame_trail[L]?.getD 0#32).toNat := fun L _ => by
    by_cases hL : L = nlvl
    · subst hL; dsimp only [ftrl']
      rw [List.getElem?_set_self (by rw [hcl.frame_trail_len]; omega), Option.getD_some,
        bv32_ofNat_lt32 hte_lt32]; simp
    · dsimp only [ftrl']; rw [List.getElem?_set_ne (Ne.symm hL)]; simp [hL]
  have hfd_get : ∀ L ≤ nlvl, (fdec'[L]?.getD 0#32).toNat =
      if L = nlvl then lit.toNat else (s.core.frame_dec[L]?.getD 0#32).toNat := fun L _ => by
    by_cases hL : L = nlvl
    · subst hL; dsimp only [fdec']
      rw [List.getElem?_set_self (by rw [hcl.frame_dec_len]; omega), Option.getD_some]; simp
    · dsimp only [fdec']; rw [List.getElem?_set_ne (Ne.symm hL)]; simp [hL]
  have hcore' := chronoAssign_preserves_fullCore hinv (lit := lit) (rsn := 0xFFFFFFFF#32)
    (alvl := nlvl) (cur_level' := nlvl) (propagated' := s.core.propagated)
    (flags' := flags') (frame_trail' := ftrl') (frame_dec' := fdec')
    (unassigned' := unass') (unflushed' := s.core.unflushed)
    (scratch' := { s.scratch with phases := phases' })
    hsok' hfll (by simp [ftrl', hcl.frame_trail_len]) (by simp [fdec', hcl.frame_dec_len])
    hlit hun (Nat.le_refl _) (by have := hcl.propagated_le; omega)
    (by have := hw.cur_level_le; dsimp [nlvl]; omega)
    (fun L hL => by
      rw [hft_get L hL]; split
      · omega
      · have := hw.frame_trail_lt L (by dsimp [nlvl] at *; omega); omega)
    (fun L1 L2 h12 h2 => by
      rw [hft_get L1 (by omega), hft_get L2 h2]
      by_cases h2e : L2 = nlvl
      · by_cases h1e : L1 = nlvl
        · simp [h1e, h2e]
        · simp only [h1e, h2e, ↓reduceIte]; exact hw.frame_trail_lt L1 (by dsimp [nlvl] at *; omega)
      · have h1n : L1 ≠ nlvl := by omega
        simp only [h1n, h2e, ↓reduceIte]
        exact hw.frame_trail_mono L1 L2 h12 (by dsimp [nlvl] at *; omega))
    (fun L hL1 hLle i hi => by
      rw [hft_get L hLle] at hi
      by_cases hLe : L = nlvl
      · subst hLe; simp only [↓reduceIte] at hi
        have hne_i : i ≠ s.core.trail_end := by omega
        have hnv : (s.core.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := hnot_var i hi
        simp only [hne_i, hnv, ↓reduceIte]
        have := hw.lvl_le i hi; dsimp [nlvl]; omega
      · simp only [hLe, ↓reduceIte] at hi
        have hLle' : L ≤ s.core.cur_level := by dsimp [nlvl] at *; omega
        have hi_lt : i < s.core.trail_end := Nat.lt_of_lt_of_le hi (hw.frame_trail_lt L hLle')
        have hne_i : i ≠ s.core.trail_end := by omega
        have hnv : (s.core.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := hnot_var i hi_lt
        simp only [hne_i, hnv, ↓reduceIte]
        exact hw.frame_trail_before_lt L hL1 hLle' i hi)
    (fun L hL1 hLle => by
      rw [hfd_get L hLle]; split
      · exact hlit
      · exact hw.frame_dec_lt L hL1 (by dsimp [nlvl] at *; omega))
    (fun i hi => by have := hw.lvl_le i hi; dsimp [nlvl]; omega)
    (fun L hL1 hLle => by
      by_cases hLe : L = nlvl
      · exact Or.inl hLe
      · exact Or.inr (hw.levels_inhabited L hL1 (by dsimp [nlvl] at *; omega)))
    (fun _ _ i hi => by have := hw.lvl_le i hi; dsimp [nlvl]; omega)
    (fun hz => by dsimp [nlvl] at hz; omega)
    (fun _ hne => absurd rfl hne)
    (fun _ hne _ => absurd rfl hne)
  have hnlvl_ne0 : nlvl ≠ 0 := by dsimp [nlvl]; omega
  simpa only [s', hnlvl_ne0, ↓reduceIte] using hcore'

private theorem dcInv_cases {c : FullCfg} {F0 : CNF Nat} {s0 : FullState}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {F : Mem 64 → Prop}
    (hInv : DcHInv c F0 s0 hp h vs F) :
    hp = c.hdr ∧ ∃ s : FullState, s.LengthsOk c ∧ h = toFullHdr c s ∧
      (∀ a ∈ decideArrs, vs a = toArrVals s a) ∧ DcUnowned s vs ∧
      F = (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ decideArrs))
        (toArrVals s) ⋆ c.pad) ∧
      ∀ (s' : FullState) (vs' : ArrVals),
        s'.LengthsOk c → s'.core = s.core → ScratchModifies.extPres s s' →
        (∀ a ∈ decideArrs, vs' a = toArrVals s' a) → DcUnowned s' vs' →
        DcHInv c F0 s0 c.hdr (toFullHdr c s') vs'
          (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ decideArrs))
            (toArrVals s') ⋆ c.pad) := by
  cases hInv with
  | pre s _ hlen hcore hinv hext hagr hu =>
    exact ⟨rfl, s, hlen, rfl, hagr, hu, rfl, fun s' vs' hlen' hc' hx' hagr' hu' =>
      .pre s' vs' hlen' (hc'.trans hcore) (hinv.with_scratch hlen' hc')
        ⟨hx'.1.trans hext.1, hx'.2.trans hext.2⟩ hagr' hu'⟩
  | post1 s_pre s_out _ ld la rsn fl un hp1 hco1 hi1 hlo hext hld hla hva hte hnl hfl
      hco_out hagr hu =>
    exact ⟨rfl, s_out, hlo, rfl, hagr, hu, rfl, fun s' vs' hlen' hc' hx' hagr' hu' =>
      .post1 s_pre s' vs' ld la rsn fl un hp1 hco1 hi1 hlen'
        ⟨hx'.1.trans hext.1, hx'.2.trans hext.2⟩ hld hla hva hte hnl hfl
        (hc'.trans hco_out) hagr' hu'⟩
  | post2 s _ hlen hte hagr hu =>
    exact ⟨rfl, s, hlen, rfl, hagr, hu, rfl, fun s' vs' hlen' hc' _ hagr' hu' =>
      .post2 s' vs' hlen' (hc'.symm ▸ hte) hagr' hu'⟩

private theorem adapt_dcRand {c : FullCfg} {F0 : CNF Nat} {s0 : FullState} {Γ : Env}
    (hRand : Γ.Has "kissat_next_random_decision" Proof.Decide.Spec.randecVarSpec) :
    Γ.Has "kissat_next_random_decision"
      (dcRandSpecWith (fun _ _ => True) (fun _ _ => True) (DcHInv c F0 s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _, _, hInv, hm, hQ⟩
  obtain ⟨rfl, s, hlen, rfl, hagr, hu, rfl, hStep⟩ := dcInv_cases hInv
  have hcv : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars :=
    (hdr_cur_toNat_eqs c s hlen).1
  refine hRand (c.hdr, ()) m Q X
    ⟨c, s, (), R, rfl, hlen, trivial, carve_mem_agr decideArrs_nodup hagr hm, ?_⟩
  rintro ⟨r, ⟨⟩⟩ s' m' hlen' ⟨hcore', hext', hgu', hrv'⟩ hm'
  have hrv'' : Spec.Decide.RandecVarOk (toFullHdr c s) vs.flags vs.values r := by
    rw [show vs.flags = s.core.flags from hagr .flags (by decide),
      show vs.values = s.core.vals from hagr .values (by decide)]
    rcases hrv' with rfl | ⟨hlt, hfl, hvl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hcv.symm ▸ hlt, hfl, hvl⟩
  have hgu'' : GuPrefixPres vs.glue_used (toArrVals s').glue_used := by
    rw [show vs.glue_used = s.scratch.glue_used from hagr .glue_used (by decide)]
    exact hgu'
  have hc_eq : s'.core = s.core := hcore'
  refine hQ (toFullHdr c s') (toArrVals s') r _ m' (coreHdrEq_of_coreEq hc_eq) trivial
    (arrLensOk_of_legacy hlen' (by decide)) (dcCoreArrsEq_of hc_eq hagr hu)
    trivial hgu'' hrv''
    (hStep s' (toArrVals s') hlen' hc_eq hext' (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩)
    (carve_mem decideArrs_nodup hm')

private theorem adapt_dcNext {c : FullCfg} {F0 : CNF Nat} {s0 : FullState} {Γ : Env}
    (hNext : Γ.Has "kissat_next_decision_variable" Proof.Decide.Spec.nextDecVarSpec) :
    Γ.Has "kissat_next_decision_variable"
      (dcNextSpecWith (fun _ _ => True) (fun _ _ => True) (DcHInv c F0 s0)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, F, R, _, _, hInv, hm, hQ⟩
  obtain ⟨rfl, s, hlen, rfl, hagr, hu, rfl, hStep⟩ := dcInv_cases hInv
  have hcv : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars :=
    (hdr_cur_toNat_eqs c s hlen).1
  refine hNext (c.hdr, ()) m Q X
    ⟨c, s, (), R, rfl, hlen, trivial, carve_mem_agr decideArrs_nodup hagr hm, ?_⟩
  rintro ⟨r, ⟨⟩⟩ s' m' hlen' ⟨hcore', hext', hnd'⟩ hm'
  have hc_eq : s'.core = s.core := hcore'
  have hnd'' : r = 0xFFFFFFFFFFFFFFFF#64 ∨
      r.toNat < (toFullHdr c s).cur_vars.toNat ∧ vs.values[2 * r.toNat]?.getD 0#8 = 0#8 := by
    rw [show vs.values = s.core.vals from hagr .values (by decide)]
    rcases hnd' with rfl | ⟨hlt, hvl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hcv.symm ▸ hlt, hvl⟩
  refine hQ (toFullHdr c s') (toArrVals s') r _ m' (coreHdrEq_of_coreEq hc_eq) trivial
    (arrLensOk_of_legacy hlen' (by decide)) (dcCoreArrsEq_of hc_eq hagr hu)
    trivial hnd''
    (hStep s' (toArrVals s') hlen' hc_eq hext' (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩)
    (carve_mem decideArrs_nodup hm')

private theorem toFullHdr_set_cur_level_add1 (c : FullCfg) (s : FullState) (_hlen : s.LengthsOk c)
    (hcl_lt : (toFullHdr c s).cur_level.toNat = s.core.cur_level)
    (hnl : s.core.cur_level + 1 ≤ c.max_vars) (lit_d : BitVec 32) :
    toFullHdr c (dcPushState s lit_d) =
      (toFullHdr c s).set_cur_level ((toFullHdr c s).cur_level + 1#64) := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hc64 : s.core.cur_level < 2 ^ 64 := by omega
  have hc164 : s.core.cur_level + 1 < 2 ^ 64 := by omega
  dsimp only [dcPushState, toFullHdr, FullHdr.set_cur_level] at hcl_lt ⊢
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hc164, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)]

private theorem push_lengthsOk {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (lit_d : BitVec 32) : (dcPushState s lit_d).LengthsOk c :=
  ⟨{ hlen.core_ok with
      frame_trail_len := by simp [dcPushState, hlen.core_ok.frame_trail_len]
      frame_dec_len := by simp [dcPushState, hlen.core_ok.frame_dec_len] },
    hlen.scratch_ok⟩

private theorem dcPush_spec {c : FullCfg} {F0 : CNF Nat} {s0 : FullState}
    (hp : BitVec 64) (h_pre : FullHdr) (vs_pre : ArrVals) (F_pre : Mem 64 → Prop)
    (lit : BitVec 32) (hb : DenseHdrBounds h_pre) (_hlen : ArrLensOk h_pre decideArrs vs_pre)
    (hlit : lit.toNat / 2 < h_pre.cur_vars.toNat) (_hval : vs_pre.values[lit.toNat]?.getD 0#8 = 0#8)
    (hte : h_pre.trail_end.toNat < h_pre.cur_vars.toNat)
    (hnl_eq : (h_pre.cur_level + 1#64).toNat = h_pre.cur_level.toNat + 1)
    (hnl_le : (h_pre.cur_level + 1#64).toNat ≤ h_pre.max_vars.toNat)
    (hInv : DcHInv c F0 s0 hp h_pre vs_pre F_pre) :
    let nlvl := h_pre.cur_level + 1#64
    let ftrl' := vs_pre.frame_trail.set nlvl.toNat (BitVec.ofNat 32 h_pre.trail_end.toNat)
    let fdec' := vs_pre.frame_dec.set nlvl.toNat lit
    DcHAssignPre c F0 s0 hp (h_pre.set_cur_level nlvl)
      { vs_pre with frame_trail := ftrl', frame_dec := fdec' } F_pre := by
  have pushHi_of : ∀ (s : FullState) (vs : ArrVals) (hlen : s.LengthsOk c)
      (hte_ge : s0.core.trail_end + 1 ≤ s.core.trail_end)
      (hte_lt : s.core.trail_end < s.core.cur_vars)
      (hagr : ∀ a ∈ decideArrs, vs a = toArrVals s a) (hu : DcUnowned s vs)
      (hnl_eq_s : ((toFullHdr c s).cur_level + 1#64).toNat = (toFullHdr c s).cur_level.toNat + 1)
      (hnl_le_s : ((toFullHdr c s).cur_level + 1#64).toNat ≤ (toFullHdr c s).max_vars.toNat),
      DcHAssignPre c F0 s0 c.hdr
        ((toFullHdr c s).set_cur_level ((toFullHdr c s).cur_level + 1#64))
        { vs with
          frame_trail := vs.frame_trail.set ((toFullHdr c s).cur_level + 1#64).toNat
            (BitVec.ofNat 32 (toFullHdr c s).trail_end.toNat),
          frame_dec := vs.frame_dec.set ((toFullHdr c s).cur_level + 1#64).toNat lit }
        (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ decideArrs))
          (toArrVals s) ⋆ c.pad) := by
    intro s vs hlen hte_ge hte_lt hagr hu hnl_eq_s hnl_le_s
    obtain ⟨hmv, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
    obtain ⟨hcv_eq, _, _, hte_eq, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
    have hm_max := c.hmaxv; unfold dimacsBound at hm_max
    let nlvl := ((toFullHdr c s).cur_level + 1#64).toNat
    let s1 : FullState :=
      { core := { s.core with
          frame_trail := s.core.frame_trail.set nlvl (BitVec.ofNat 32 s.core.trail_end),
          frame_dec := s.core.frame_dec.set nlvl lit,
          cur_level := nlvl },
        scratch := s.scratch }
    have hlen1 : s1.LengthsOk c :=
      ⟨{ hlen.core_ok with
          frame_trail_len := by simp [s1, hlen.core_ok.frame_trail_len]
          frame_dec_len := by simp [s1, hlen.core_ok.frame_dec_len] },
        hlen.scratch_ok⟩
    have hhdr : toFullHdr c s1 =
        (toFullHdr c s).set_cur_level ((toFullHdr c s).cur_level + 1#64) := by
      dsimp only [s1, nlvl, toFullHdr, FullHdr.set_cur_level]
      congr 1; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hrest : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ decideArrs))
        (toArrVals s) =
        ArrSet (toFullHdr c s1) (ArrayFieldTag.all.filter (· ∉ decideArrs))
          (toArrVals s1) := by
      rw [hhdr, ArrSet.congr_hdr (rfl : (toFullHdr c s).CfgEq _)]
      apply ArrSet.congr_vals; intro a ha
      cases a <;> first | exact absurd ha (by decide) | rfl
    have hagr1 : ∀ a ∈ decideArrs,
        ({ vs with
          frame_trail := vs.frame_trail.set nlvl (BitVec.ofNat 32 (toFullHdr c s).trail_end.toNat),
          frame_dec := vs.frame_dec.set nlvl lit } : ArrVals) a = toArrVals s1 a := by
      have hft_eq : vs.frame_trail = s.core.frame_trail := hagr .frame_trail (by decide)
      have hfd_eq : vs.frame_dec = s.core.frame_dec := hagr .frame_dec (by decide)
      intro a ha
      cases a <;> first
        | exact absurd ha (by decide)
        | (dsimp only [ArrVals.get, toArrVals, s1]
           try simp only [hte_eq, hft_eq, hfd_eq]
           first | rfl | exact hagr _ ha)
    have hcl_pos : 0 < nlvl := by dsimp only [nlvl]; omega
    have hcl_lt32 : s1.core.cur_level < 2 ^ 32 := by dsimp only [s1, nlvl]; omega
    have hu1 : DcUnowned s1
        { vs with
          frame_trail := vs.frame_trail.set nlvl (BitVec.ofNat 32 (toFullHdr c s).trail_end.toNat),
          frame_dec := vs.frame_dec.set nlvl lit } := hu
    have hpre1 := DcHAssignPre.pushHi (F0 := F0) (s0 := s0) s1 _
      hlen1 hte_ge hte_lt hcl_pos hcl_lt32 hagr1 hu1
    rw [hrest, ← hhdr]
    exact hpre1
  cases hInv with
  | pre s _ hlen hcore hinv hext hagr hu =>
    obtain ⟨hmv, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
    obtain ⟨hcv, _, _, hte_eq, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
    have hcl_eq : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
      have h2 : s.core.cur_level ≤ s.core.trail_end := by
        obtain ⟨_, hw⟩ := hinv.witness; exact hw.cur_level_le
      exact hdr_cur_level_toNat hlen h2
    have hnl_eq' : ((toFullHdr c s).cur_level + 1#64).toNat = s.core.cur_level + 1 := by
      rw [hnl_eq, hcl_eq]
    have hnl_le' : s.core.cur_level + 1 ≤ c.max_vars := by rw [← hnl_eq', ← hmv]; exact hnl_le
    have hhdr := toFullHdr_set_cur_level_add1 c s hlen hcl_eq hnl_le' lit
    have hrest : ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ decideArrs))
        (toArrVals s) =
        ArrSet (toFullHdr c (dcPushState s lit)) (ArrayFieldTag.all.filter (· ∉ decideArrs))
          (toArrVals (dcPushState s lit)) := by
      rw [hhdr, ArrSet.congr_hdr (rfl : (toFullHdr c s).CfgEq _)]
      apply ArrSet.congr_vals; intro a ha
      cases a <;> first | exact absurd ha (by decide) | rfl
    have hpre_dc := DcHAssignPre.push0 (F0 := F0) (s0 := s0) s vs_pre lit hlen hcore hinv hext
      (hcv ▸ hlit) (hcv ▸ hte_eq ▸ hte) hnl_le' hagr hu
    simpa only [dcPushArrVals, hrest, ← hhdr, hnl_eq', hte_eq] using hpre_dc
  | post1 s_pre s_out _ ld la rsn fl un hp1 hco1 hi1 hlo hext hld hla hva hte0 hnl hfl
      hco_out hagr hu =>
    obtain ⟨hcv_o, _, _, hte_o, _, _, _⟩ := hdr_cur_toNat_eqs c s_out hlo
    exact pushHi_of s_out vs_pre hlo (by rw [hco_out, hco1]; dsimp only; omega)
      (hcv_o ▸ hte_o ▸ hte) hagr hu hnl_eq hnl_le
  | post2 s _ hlen hte0 hagr hu =>
    obtain ⟨hcv_s, _, _, hte_s, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
    exact pushHi_of s vs_pre hlen (by omega) (hcv_s ▸ hte_s ▸ hte) hagr hu hnl_eq hnl_le

private theorem adapt_dcAssign {c : FullCfg} {F0 : CNF Nat} {s0 : FullState} {Γ : Env}
    (hAssign : Γ.Has "kissat_assign" fullAssignSpec) :
    Γ.Has "kissat_assign" (dcAssignSpecWith (DcHAssignPre c F0 s0) (DcHInv c F0 s0)) := by
  rintro ⟨hp, lit_a, rsn_a, ⟨⟩⟩ m Q X ⟨h, vs, F, R, hok, hlv, hte, hv0, hPre, hm, hQ⟩
  cases hPre with
  | push0 s_pre vs_pre lit_d hlen_p hcore_p hinv_p hext_p hld hte_p hnl_p hagr_p hu_p =>
    let nlvl := s_pre.core.cur_level + 1
    let s_pushed := dcPushState s_pre lit_d
    have hlen_push : s_pushed.LengthsOk c := push_lengthsOk hlen_p lit_d
    have hagr_push : ∀ a ∈ decideArrs,
        (dcPushArrVals s_pre vs_pre lit_d) a = toArrVals s_pushed a := by
      have hft_eq : vs_pre.frame_trail = s_pre.core.frame_trail := hagr_p .frame_trail (by decide)
      have hfd_eq : vs_pre.frame_dec = s_pre.core.frame_dec := hagr_p .frame_dec (by decide)
      intro a ha
      cases a <;> first
        | exact absurd ha (by decide)
        | (dsimp only [dcPushArrVals, dcPushState, ArrVals.get, toArrVals]
           try simp only [hft_eq, hfd_eq]
           first | rfl | exact hagr_p _ ha)
    have hcv_p : (toFullHdr c s_pushed).cur_vars.toNat = s_pre.core.cur_vars :=
      (hdr_cur_toNat_eqs c s_pushed hlen_push).1
    have hte_max : s_pushed.core.trail_end < c.max_vars := by
      have := hlen_p.core_ok.cur_vars_le; change s_pre.core.trail_end < c.max_vars; omega
    have hcl32_p : s_pushed.core.cur_level < 2 ^ 32 := by
      have hm_max := c.hmaxv; unfold dimacsBound at hm_max
      dsimp only [s_pushed, dcPushState]; omega
    have hv0_p : s_pushed.core.vals[lit_a.toNat]?.getD 0#8 = 0#8 := by
      have heqv : s_pre.core.vals = vs_pre.values := (hagr_p .values (by decide)).symm
      change s_pre.core.vals[lit_a.toNat]?.getD 0#8 = 0#8
      rw [heqv]; exact hv0
    refine hAssign (c.hdr, lit_a, rsn_a, ()) m Q X
      ⟨c, s_pushed, R, rfl, hlen_push, hcl32_p, carve_mem_agr decideArrs_nodup hagr_push hm, ?_⟩
    have hng : ¬ (s_pushed.core.cur_vars ≤ lit_a.toNat / 2 ∨
        c.max_vars ≤ s_pushed.core.trail_end ∨
        s_pushed.core.vals[lit_a.toNat]?.getD 0#8 ≠ 0#8) := by
      have h1 : lit_a.toNat / 2 < s_pushed.core.cur_vars := hcv_p ▸ hlv
      simp only [hv0_p, ne_eq, not_true_eq_false, or_false]; omega
    simp only [hng, ↓reduceIte]
    intro flags' unass' phases' m' hfl' hph' hm'
    have hcl_nz : s_pushed.core.cur_level ≠ 0 := by dsimp only [s_pushed, dcPushState]; omega
    let s_out : FullState :=
      { core := { s_pre.core with
          vals := (s_pre.core.vals.set lit_a.toNat 1#8).set (lit_a.toNat ^^^ 1) 0xFF#8
          flags := flags'
          lvl := s_pre.core.lvl.set (lit_a.toNat / 2) (BitVec.ofNat 32 nlvl)
          rsns := s_pre.core.rsns.set (lit_a.toNat / 2) rsn_a
          trl := s_pre.core.trl.set s_pre.core.trail_end lit_a
          trail_pos := s_pre.core.trail_pos.set (lit_a.toNat / 2)
            (BitVec.ofNat 32 s_pre.core.trail_end)
          frame_trail := s_pre.core.frame_trail.set nlvl (BitVec.ofNat 32 s_pre.core.trail_end)
          frame_dec := s_pre.core.frame_dec.set nlvl lit_d
          trail_end := s_pre.core.trail_end + 1, cur_level := nlvl
          unassigned := unass', unflushed := s_pre.core.unflushed }
        scratch := { s_pre.scratch with phases := phases' } }
    have hs_out_eq :
        { s_pushed with
          core := { s_pushed.core with
            vals := (s_pushed.core.vals.set lit_a.toNat 1#8).set (lit_a.toNat ^^^ 1) 0xFF#8
            flags := flags'
            lvl := s_pushed.core.lvl.set (lit_a.toNat / 2)
              (BitVec.ofNat 32 s_pushed.core.cur_level)
            rsns := s_pushed.core.rsns.set (lit_a.toNat / 2)
              (if s_pushed.core.cur_level = 0 then 0xFFFFFFFF#32 else rsn_a)
            trl := s_pushed.core.trl.set s_pushed.core.trail_end lit_a
            trail_pos := s_pushed.core.trail_pos.set (lit_a.toNat / 2)
              (BitVec.ofNat 32 s_pushed.core.trail_end)
            trail_end := s_pushed.core.trail_end + 1
            unassigned := unass'
            unflushed := if s_pushed.core.cur_level = 0 then
              s_pushed.core.unflushed + 1#64 else s_pushed.core.unflushed }
          scratch := { s_pushed.scratch with phases := phases' } } = s_out := by
      have h1 : (if s_pushed.core.cur_level = 0 then (0xFFFFFFFF#32 : BitVec 32) else rsn_a) =
          rsn_a := by split; exact absurd ‹_› hcl_nz; rfl
      have h2 : (if s_pushed.core.cur_level = 0 then
            s_pushed.core.unflushed + 1#64 else s_pushed.core.unflushed) =
          s_pushed.core.unflushed := by split; exact absurd ‹_› hcl_nz; rfl
      rw [h1, h2]; rfl
    rw [hs_out_eq] at hm'
    have hm_max := c.hmaxv; unfold dimacsBound at hm_max
    have hte_p_max : s_pre.core.trail_end < c.max_vars := by
      have := hlen_p.core_ok.cur_vars_le; change s_pre.core.trail_end < c.max_vars; omega
    have hlen_o : s_out.LengthsOk c :=
      ⟨{ hlen_push.core_ok with
          vals_len := by simp [s_out, hlen_p.core_ok.vals_len]
          flags_len := hfl'
          lvl_len := by simp [s_out, hlen_p.core_ok.lvl_len]
          rsns_len := by simp [s_out, hlen_p.core_ok.rsns_len]
          trl_len := by simp [s_out, hlen_p.core_ok.trl_len]
          trail_pos_len := by simp [s_out, hlen_p.core_ok.trail_pos_len]
          trail_end_le := by change s_pre.core.trail_end + 1 ≤ s_pre.core.cur_vars; omega
          propagated_le := by
            change s_pre.core.propagated ≤ s_pre.core.trail_end + 1
            have := hlen_p.core_ok.propagated_le; omega },
        { hlen_p.scratch_ok with phases_len := hph' }⟩
    have hte_eq_p : (toFullHdr c s_pre).trail_end.toNat = s_pre.core.trail_end :=
      (hdr_cur_toNat_eqs c s_pre hlen_p).2.2.2.1
    have hte_eq_pu : (toFullHdr c s_pushed).trail_end.toNat = s_pre.core.trail_end := hte_eq_p
    have hhdr_o : ((toFullHdr c s_pushed).set_trail_end
        ((toFullHdr c s_pushed).trail_end + 1#64)).set_unassigned unass' = toFullHdr c s_out := by
      have h1 : s_pre.core.trail_end < 2 ^ 64 := by omega
      have h2 : s_pre.core.trail_end + 1 < 2 ^ 64 := by omega
      dsimp only [toFullHdr, s_pushed, dcPushState, s_out, nlvl, FullHdr.set_trail_end,
        FullHdr.set_unassigned]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    have hmv_eq : (toFullHdr c s_pushed).max_vars.toNat = c.max_vars :=
      (hdr_cap_toNat_eqs c s_pushed).1
    have hcl_pu : (toFullHdr c s_pushed).cur_level.toNat = nlvl := by
      dsimp only [toFullHdr, s_pushed, dcPushState, nlvl]
      exact ofNat64_toNat_of_lt (by omega)
    have hagr_o : ∀ a ∈ decideArrs,
        ({ dcPushArrVals s_pre vs_pre lit_d with
          values := (vs_pre.values.set lit_a.toNat 1#8).set (lit_a.toNat ^^^ 1) 0xFF#8,
          flags := flags',
          level := vs_pre.level.set (lit_a.toNat / 2)
            (BitVec.ofNat 32 (toFullHdr c s_pushed).cur_level.toNat),
          reason := vs_pre.reason.set (lit_a.toNat / 2) rsn_a,
          trail := vs_pre.trail.set (toFullHdr c s_pushed).trail_end.toNat lit_a,
          trail_pos := vs_pre.trail_pos.set (lit_a.toNat / 2)
            (BitVec.ofNat 32 (toFullHdr c s_pushed).trail_end.toNat),
          phases := phases' } : ArrVals) a = toArrVals s_out a := by
      have hv_eq : vs_pre.values = s_pre.core.vals := hagr_p .values (by decide)
      have hl_eq : vs_pre.level = s_pre.core.lvl := hagr_p .level (by decide)
      have hr_eq : vs_pre.reason = s_pre.core.rsns := hagr_p .reason (by decide)
      have ht_eq : vs_pre.trail = s_pre.core.trl := hagr_p .trail (by decide)
      have htp_eq : vs_pre.trail_pos = s_pre.core.trail_pos := hagr_p .trail_pos (by decide)
      have hft_eq : vs_pre.frame_trail = s_pre.core.frame_trail := hagr_p .frame_trail (by decide)
      have hfd_eq : vs_pre.frame_dec = s_pre.core.frame_dec := hagr_p .frame_dec (by decide)
      intro a ha
      cases a <;> first
        | exact absurd ha (by decide)
        | (dsimp only [ArrVals.get, toArrVals, s_out, nlvl, dcPushArrVals]
           try simp only [hv_eq, hcl_pu, hl_eq, hr_eq, hte_eq_pu, ht_eq, htp_eq, hft_eq, hfd_eq]
           try (first | rfl | exact hagr_p _ ha))
    have hfl_m : flags'.length = (toFullHdr c s_pushed).max_vars.toNat := by rw [hmv_eq, hfl']
    have hph_m : phases'.length = (toFullHdr c s_pushed).max_vars.toNat := by rw [hmv_eq, hph']
    have hu_o : DcUnowned s_out _ := hu_p
    have hInv_o := DcHInv.post1 (c := c) (F0 := F0) (s0 := s0) s_pre s_out _ lit_d lit_a rsn_a
      flags' unass' hlen_p hcore_p hinv_p hlen_o hext_p hld (hcv_p ▸ hlv) hv0_p hte_p hnl_p
      hfl' rfl hagr_o hu_o
    refine hQ flags' unass' phases' m' hfl_m hph_m ?_ ?_
    · rw [hhdr_o]
      exact hInv_o
    · rw [hhdr_o]
      exact uncarve_mem_agr decideArrs_nodup (fun a ha => (hagr_o a ha).symm) hm'
  | pushHi s vs hlen hte_ge hte_lt hcl_pos hcl_lt32 hagr hu =>
    have hmv_eq : (toFullHdr c s).max_vars.toNat = c.max_vars := (hdr_cap_toNat_eqs c s).1
    obtain ⟨hcv, _, _, hte_eq, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
    have hte_max : s.core.trail_end < c.max_vars := by
      have := hlen.core_ok.cur_vars_le; omega
    have hv0_s : s.core.vals[lit_a.toNat]?.getD 0#8 = 0#8 := by
      have hv_eq : s.core.vals = vs.values := (hagr .values (by decide)).symm
      rw [hv_eq]; exact hv0
    refine hAssign (c.hdr, lit_a, rsn_a, ()) m Q X
      ⟨c, s, R, rfl, hlen, hcl_lt32, carve_mem_agr decideArrs_nodup hagr hm, ?_⟩
    have hng : ¬ (s.core.cur_vars ≤ lit_a.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
        s.core.vals[lit_a.toNat]?.getD 0#8 ≠ 0#8) := by
      have h1 : lit_a.toNat / 2 < s.core.cur_vars := hcv ▸ hlv
      simp only [hv0_s, ne_eq, not_true_eq_false, or_false]; omega
    simp only [hng, ↓reduceIte]
    intro flags' unass' phases' m' hfl' hph' hm'
    have hcl_nz : s.core.cur_level ≠ 0 := by omega
    let s_out : FullState :=
      { core := { s.core with
          vals := (s.core.vals.set lit_a.toNat 1#8).set (lit_a.toNat ^^^ 1) 0xFF#8
          flags := flags'
          lvl := s.core.lvl.set (lit_a.toNat / 2) (BitVec.ofNat 32 s.core.cur_level)
          rsns := s.core.rsns.set (lit_a.toNat / 2) rsn_a
          trl := s.core.trl.set s.core.trail_end lit_a
          trail_pos := s.core.trail_pos.set (lit_a.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
          trail_end := s.core.trail_end + 1, unassigned := unass', unflushed := s.core.unflushed }
        scratch := { s.scratch with phases := phases' } }
    have hs_out_eq :
        { s with
          core := { s.core with
            vals := (s.core.vals.set lit_a.toNat 1#8).set (lit_a.toNat ^^^ 1) 0xFF#8
            flags := flags'
            lvl := s.core.lvl.set (lit_a.toNat / 2) (BitVec.ofNat 32 s.core.cur_level)
            rsns := s.core.rsns.set (lit_a.toNat / 2)
              (if s.core.cur_level = 0 then 0xFFFFFFFF#32 else rsn_a)
            trl := s.core.trl.set s.core.trail_end lit_a
            trail_pos := s.core.trail_pos.set (lit_a.toNat / 2)
              (BitVec.ofNat 32 s.core.trail_end)
            trail_end := s.core.trail_end + 1, unassigned := unass'
            unflushed := if s.core.cur_level = 0 then
              s.core.unflushed + 1#64 else s.core.unflushed }
          scratch := { s.scratch with phases := phases' } } = s_out := by
      simp only [s_out, hcl_nz, ↓reduceIte]
    rw [hs_out_eq] at hm'
    have hlen_o : s_out.LengthsOk c :=
      ⟨{ hlen.core_ok with
          vals_len := by simp [s_out, hlen.core_ok.vals_len]
          flags_len := hfl'
          lvl_len := by simp [s_out, hlen.core_ok.lvl_len]
          rsns_len := by simp [s_out, hlen.core_ok.rsns_len]
          trl_len := by simp [s_out, hlen.core_ok.trl_len]
          trail_pos_len := by simp [s_out, hlen.core_ok.trail_pos_len]
          trail_end_le := by change s.core.trail_end + 1 ≤ s.core.cur_vars; omega
          propagated_le := by
            change s.core.propagated ≤ s.core.trail_end + 1
            have := hlen.core_ok.propagated_le; omega },
        { hlen.scratch_ok with phases_len := hph' }⟩
    have hm_max := c.hmaxv; unfold dimacsBound at hm_max
    have hhdr_o : ((toFullHdr c s).set_trail_end
        ((toFullHdr c s).trail_end + 1#64)).set_unassigned unass' = toFullHdr c s_out := by
      have h1 : s.core.trail_end < 2 ^ 64 := by omega
      have h2 : s.core.trail_end + 1 < 2 ^ 64 := by omega
      dsimp only [toFullHdr, s_out, FullHdr.set_trail_end, FullHdr.set_unassigned]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    have hcl_bv32 : BitVec.ofNat 32 (toFullHdr c s).cur_level.toNat =
        BitVec.ofNat 32 s.core.cur_level := by
      dsimp only [toFullHdr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s.core.cur_level < 2 ^ 64)]
    have hagr_o : ∀ a ∈ decideArrs,
        ({ vs with
          values := (vs.values.set lit_a.toNat 1#8).set (lit_a.toNat ^^^ 1) 0xFF#8,
          flags := flags',
          level := vs.level.set (lit_a.toNat / 2)
            (BitVec.ofNat 32 (toFullHdr c s).cur_level.toNat),
          reason := vs.reason.set (lit_a.toNat / 2) rsn_a,
          trail := vs.trail.set (toFullHdr c s).trail_end.toNat lit_a,
          trail_pos := vs.trail_pos.set (lit_a.toNat / 2)
            (BitVec.ofNat 32 (toFullHdr c s).trail_end.toNat),
          phases := phases' } : ArrVals) a = toArrVals s_out a := by
      have hv_eq : vs.values = s.core.vals := hagr .values (by decide)
      have hl_eq : vs.level = s.core.lvl := hagr .level (by decide)
      have hr_eq : vs.reason = s.core.rsns := hagr .reason (by decide)
      have ht_eq : vs.trail = s.core.trl := hagr .trail (by decide)
      have htp_eq : vs.trail_pos = s.core.trail_pos := hagr .trail_pos (by decide)
      intro a ha
      cases a <;> first
        | exact absurd ha (by decide)
        | (dsimp only [ArrVals.get, toArrVals, s_out]
           try simp only [hv_eq, hcl_bv32, hl_eq, hr_eq, hte_eq, ht_eq, htp_eq]
           try (first | rfl | exact hagr _ ha))
    have hu_o : DcUnowned s_out _ := hu
    have hInv_o := DcHInv.post2 (c := c) (F0 := F0) (s0 := s0) s_out _ hlen_o
      (by change s0.core.trail_end + 2 ≤ s.core.trail_end + 1; omega) hagr_o hu_o
    refine hQ flags' unass' phases' m' (by rw [hmv_eq, hfl']) (by rw [hmv_eq, hph']) ?_ ?_
    · rw [hhdr_o]; exact hInv_o
    · rw [hhdr_o]; exact uncarve_mem_agr decideArrs_nodup (fun a ha => (hagr_o a ha).symm) hm'

/-- Legacy-to-FrameCalc adapter for `kissat_decide_core`. -/
public theorem decideCore_impl (Γ : Env)
    (hRandec : Γ.Has "kissat_next_random_decision" Proof.Decide.Spec.randecVarSpec)
    (hNextDec : Γ.Has "kissat_next_decision_variable" Proof.Decide.Spec.nextDecVarSpec)
    (hAssign : Γ.Has "kissat_assign" fullAssignSpec) :
    SpecEntry.Impl Γ Src.Decide.kissat_decide_core
      ⟨"kissat_decide_core", [i64], [i64], Proof.Decide.Spec.decideCoreSpec, true⟩ := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  obtain ⟨c, s0, F0, R, rfl, hlen0, hinv0, hm, hQ⟩ := FullContract.elim hpre
  obtain ⟨F_cur0, hw0⟩ := hinv0.witness
  have hte0 : (toFullHdr c s0).trail_end.toNat = s0.core.trail_end :=
    (hdr_cur_toNat_eqs c s0 hlen0).2.2.2.1
  have hcl0 : (toFullHdr c s0).cur_level.toNat = s0.core.cur_level :=
    hdr_cur_level_toNat hlen0 hw0.cur_level_le
  refine kissat_decide_core_wp_framed
    (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
    DcOut (DcHInv c F0 s0) (DcHAssignPre c F0 s0)
    (fun _ => trivial) (fun _ => trivial)
    (fun _ _ _ _ _ _ h1c _ _ _ _ h2c _ _ _ => Or.inl (h2c.cur_level.trans h1c.cur_level))
    (fun h vs h1 vs1 h2 vs2 flags' unass' phases' h1c _ h1a _ _ h2c _ h2a _ _ _ lit =>
      Or.inr ⟨lit,
        by simp only [h2c.trail_end, h1c.trail_end, h2a.trail, h1a.trail],
        by simp only [h2a.reason, h1a.reason],
        by simp only [h2a.frame_dec, h1a.frame_dec]; rfl⟩)
    (dcPush_spec)
    Γ (adapt_dcRand hRandec) (adapt_dcNext hNextDec) (adapt_dcAssign hAssign)
    (c.hdr, ()) m Q X
    ⟨F0, F_cur0, toFullHdr c s0, toArrVals s0, _, R,
      denseHdrBounds_of_legacy hlen0, arrLensOk_of_legacy hlen0 (by decide),
      coreWitnessInv_of_legacy hlen0 hw0, frameDecOk_of_legacy hlen0 hw0,
      .pre s0 (toArrVals s0) hlen0 rfl hinv0 ⟨rfl, rfl⟩ (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩,
      carve_mem decideArrs_nodup hm, ?_⟩
  intro r h' vs' F' m' hpst hdcOut hInv' hm'
  rcases hpst.ret_cases with rfl | rfl
  · obtain ⟨_, _, _, _, _, _, _, _, hte_eq⟩ := hpst.on_0 rfl
    cases hInv' with
    | pre s' _ hlen' hc' hinv' hext' hagr' _ =>
      have hcmod : Proof.Decide.Spec.DecideCoreMod s0 s' := by
        rw [Proof.Decide.Spec.DecideCoreMod, hc']
      refine hQ (0#64, ()) s' m' hlen'
        ⟨hcmod, hinv', hext', Or.inl rfl, fun _ => by simp [hc'], fun h1 => by cases h1⟩
        (carve_mem_agr decideArrs_nodup hagr' hm')
    | post1 _ s' _ _ _ _ _ _ hlen_p hc_p _ hlen' _ _ _ _ _ _ _ hc_out _ _ =>
      have hte' := (hdr_cur_toNat_eqs c s' hlen').2.2.2.1
      have hbad : (toFullHdr c s').trail_end.toNat = (toFullHdr c s0).trail_end.toNat :=
        congrArg BitVec.toNat hte_eq
      rw [hte', hte0, hc_out, hc_p] at hbad
      dsimp only at hbad; omega
    | post2 s' _ hlen' hge _ _ =>
      have hte' := (hdr_cur_toNat_eqs c s' hlen').2.2.2.1
      have hbad : (toFullHdr c s').trail_end.toNat = (toFullHdr c s0).trail_end.toNat :=
        congrArg BitVec.toNat hte_eq
      rw [hte', hte0] at hbad; omega
  · obtain ⟨_, _, _, _, _, _, _, hcl_eq, hte_eq⟩ := hpst.on_1 rfl
    cases hInv' with
    | pre s' _ hlen' hc' _ _ _ _ =>
      have hte' := (hdr_cur_toNat_eqs c s' hlen').2.2.2.1
      rw [hte', hte0, hc'] at hte_eq; omega
    | post2 s' _ hlen' hge _ _ =>
      have hte' := (hdr_cur_toNat_eqs c s' hlen').2.2.2.1
      rw [hte', hte0] at hte_eq; omega
    | post1 s_pre s_out _ lit_d lit_a rsn_a flags' unass'
        hlen_p hc_p hinv_p hlen_o hext_o hld hla hva hte_p hnl_p hfl_o hc_out hagr_o _ =>
      rcases hdcOut with hcl_same | ⟨lit, htrl, hrsn, hfd⟩
      · have hbad := congrArg BitVec.toNat hcl_same
        rw [hcl_eq] at hbad; omega
      · have hm_max := c.hmaxv; unfold dimacsBound at hm_max
        have hcv_p := hlen_p.core_ok.cur_vars_le
        have hte_p_max : s_pre.core.trail_end < c.max_vars := by omega
        have htr_o : vs'.trail = s_out.core.trl := hagr_o .trail (by decide)
        have hfd_o : vs'.frame_dec = s_out.core.frame_dec := hagr_o .frame_dec (by decide)
        have hrs_o : vs'.reason = s_out.core.rsns := hagr_o .reason (by decide)
        have htr_lhs : vs'.trail[(toFullHdr c s0).trail_end.toNat]? = some lit_a := by
          rw [htr_o, hc_out]; dsimp only
          rw [hte0, ← hc_p]
          exact List.getElem?_set_self (by rw [hlen_p.core_ok.trl_len]; exact hte_p_max)
        have htr_rhs : vs'.trail[(toFullHdr c s0).trail_end.toNat]? = some lit := by
          rw [htrl, List.getElem?_set_self (by
            dsimp only [toArrVals]; rw [hte0, hlen0.core_ok.trl_len, ← hc_p]; exact hte_p_max)]
        have hlit_a_eq : lit_a = lit := Option.some.inj (htr_lhs.symm.trans htr_rhs)
        subst hlit_a_eq
        have hcl_out : (toFullHdr c s_out).cur_level.toNat = s_pre.core.cur_level + 1 := by
          rw [hcl_eq, hcl0, hc_p]
        have hfd_lhs : vs'.frame_dec[(toFullHdr c s_out).cur_level.toNat]? = some lit_d := by
          rw [hfd_o, hc_out]; dsimp only
          rw [hcl_out, hc_p, List.getElem?_set_self (by
            rw [← hc_p, hlen_p.core_ok.frame_dec_len]; rw [hc_p] at hnl_p; omega)]
        have hfd_rhs : vs'.frame_dec[(toFullHdr c s_out).cur_level.toNat]? = some lit_a := by
          rw [hfd, List.getElem?_set_self (by
            dsimp only [toArrVals]; rw [hcl_out, hlen0.core_ok.frame_dec_len]
            rw [hc_p] at hnl_p; omega)]
        have hlit_d_eq : lit_d = lit_a := Option.some.inj (hfd_lhs.symm.trans hfd_rhs)
        subst hlit_d_eq
        have hrs_lhs : vs'.reason[lit_d.toNat / 2]? = some rsn_a := by
          rw [hrs_o, hc_out]; dsimp only
          rw [List.getElem?_set_self (by rw [hlen_p.core_ok.rsns_len]; omega)]
        have hrs_rhs : vs'.reason[lit_d.toNat / 2]? = some 0xFFFFFFFF#32 := by
          rw [hrsn, List.getElem?_set_self (by
            dsimp only [toArrVals]; rw [hlen0.core_ok.rsns_len]; omega)]
        have hrsn_eq : rsn_a = 0xFFFFFFFF#32 := Option.some.inj (hrs_lhs.symm.trans hrs_rhs)
        subst hrsn_eq
        have hcore_mid := decide_assign_preserves_fullCore hinv_p (lit := lit_d)
          (flags' := flags') (unass' := unass') (phases' := s_out.scratch.phases)
          hfl_o hlen_o.scratch_ok.phases_len (by omega) hva hnl_p
        have hinv_out : FullCoreInv c F0 s_out :=
          hcore_mid.with_scratch hlen_o hc_out
        have hcmod : Proof.Decide.Spec.DecideCoreMod s0 s_out := by
          rw [Proof.Decide.Spec.DecideCoreMod, hc_out, hc_p]
        have hcl_s : s_out.core.cur_level = s0.core.cur_level + 1 := by
          rw [hc_out, hc_p]
        have hte_s : s_out.core.trail_end = s0.core.trail_end + 1 := by
          rw [hc_out, hc_p]
        refine hQ (1#64, ()) s_out m' hlen_o
          ⟨hcmod, hinv_out, hext_o, Or.inr rfl, fun h0 => absurd h0 (by decide),
            fun _ => ⟨hcl_s, hte_s⟩⟩
          (carve_mem_agr decideArrs_nodup hagr_o hm')

/-! ## 5. `kissat_decide` Implementation -/

private def DecHInv (c : FullCfg) (s0 : FullState) (hp : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (F : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧ h = toFullHdr c s0 ∧ (∀ a ∈ decideArrs, vs a = toArrVals s0 a) ∧
  F = (ArrSet h (ArrayFieldTag.all.filter (· ∉ decideArrs)) (toArrVals s0) ⋆ c.pad)

private def DecHPost (c : FullCfg) (F0 : CNF Nat) (s0 : FullState) (r : BitVec 64)
    (hp : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (F' : Mem 64 → Prop) : Prop :=
  hp = c.hdr ∧ ∃ s' : FullState,
    s'.LengthsOk c ∧ Proof.Decide.Spec.DecidePost c F0 s0 r s' ∧
    h' = toFullHdr c s' ∧ (∀ a ∈ decideArrs, vs' a = toArrVals s' a) ∧
    F' = (ArrSet h' (ArrayFieldTag.all.filter (· ∉ decideArrs)) (toArrVals s') ⋆ c.pad)

private theorem decide_hdr_sub_eq (h : BitVec 64) : h - 2304#64 = h - 2304 := rfl

/-- Legacy-to-FrameCalc adapter for `kissat_decide`. -/
public theorem decide_impl (Γ : Env)
    (hDecide : Γ.Has "kissat_decide_core" Proof.Decide.Spec.decideCoreSpec)
    (hDrInit : Γ.Has "kissat_decision_rate_init" m6HdrDrMutSpec) :
    SpecEntry.Impl Γ Src.Decide.kissat_decide
      ⟨"kissat_decide", [i64], [i64], Proof.Decide.Spec.decideSpec, true⟩ := by
  refine SpecEntry.Impl.of fun xs m Q X hpre => ?_
  rcases xs with ⟨hp, ⟨⟩⟩
  obtain ⟨c, ext, s0, F0, R, rfl, hcfg, hext, hlen0, hinv0, hm, hQ⟩ := M6HdrContract.elim hpre
  rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s0 decideArrs decideArrs_nodup] at hm
  have hm0 : (Eq ((toFullHdr c s0).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      ArrSet (toFullHdr c s0) decideArrs (toArrVals s0) ⋆
      (ArrSet (toFullHdr c s0) (ArrayFieldTag.all.filter (· ∉ decideArrs))
        (toArrVals s0) ⋆ c.pad) ⋆ R) m := by
    rw [decide_hdr_sub_eq c.hdr]; simpa only [← sep_assoc] using hm
  have hCoreG : Γ.Has "kissat_decide_core"
      (decideCoreGenSpec (DecHInv c s0) (DecHPost c F0 s0)) := by
    rintro ⟨hp1, ⟨⟩⟩ m1 Q1 X1 ⟨h1, vs1, F1, R1, ⟨rfl, rfl, hagr1, rfl⟩, hm1, hQ1⟩
    refine hDecide (c.hdr, ()) m1 Q1 X1
      ⟨c, s0, F0, R1, rfl, hlen0, hinv0, carve_mem_agr decideArrs_nodup hagr1 hm1, ?_⟩
    rintro ⟨r, ⟨⟩⟩ s2 m2 hlen2 hpost2 hm2
    exact hQ1 r (toFullHdr c s2) (toArrVals s2) _ m2 hpost2.2.2.2.1
      ⟨rfl, s2, hlen2, hpost2, rfl, fun _ _ => rfl, rfl⟩ (carve_mem decideArrs_nodup hm2)
  have hDrG : Γ.Has "kissat_decision_rate_init"
      (dcDrInitSpecGen Proof.Spec.M6ExtW2aPres (DecHPost c F0 s0 1#64)) := by
    rintro ⟨hp1, ⟨⟩⟩ m1 Q1 X1
      ⟨h1, ext1, vs1, F1, R1, hg1, ⟨rfl, s1, hlen1, hpost1, rfl, hagr1, rfl⟩, hm1, hQ1⟩
    have hm1' : (FullM6HdrMem c ext1 s1 ⋆ R1) m1 := by
      rw [ArrSet.congr_vals hagr1] at hm1
      rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s1 decideArrs decideArrs_nodup]
      rw [decide_hdr_sub_eq c.hdr] at hm1
      simpa only [← sep_assoc] using hm1
    refine hDrInit (c.hdr, ()) m1 Q1 X1
      (m6HdrDrMutSpec_of hcfg hg1.len hlen1 hm1' ?_)
    intro ext' m' hi' hw2a' hm'
    rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s1 decideArrs decideArrs_nodup] at hm'
    have hm'' : (Eq ((toFullHdr c s1).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆
        ArrSet (toFullHdr c s1) decideArrs vs1 ⋆
        (ArrSet (toFullHdr c s1) (ArrayFieldTag.all.filter (· ∉ decideArrs))
          (toArrVals s1) ⋆ c.pad) ⋆ R1) m' := by
      rw [decide_hdr_sub_eq c.hdr, ArrSet.congr_vals hagr1]
      simpa only [← sep_assoc] using hm'
    have hi_c : Config.M6ExtInitOk ext' := (m6HdrExtInitOk_iff ext').mp hi'
    refine hQ1 ext' m' (m6Geom_of_legacy hg1.cfg hi'.1) hi_c
      (fun hi => hw2a' ((m6HdrExtInitOk_iff ext1).mpr hi))
      ⟨rfl, s1, hlen1, hpost1, rfl, hagr1, rfl⟩ hm''
  refine kissat_decide_wp_genW2a Proof.Spec.M6ExtW2aPres Proof.Spec.M6ExtW2aPres.refl
    (fun {_ _ _} h1 h2 => Proof.Spec.M6ExtW2aPres.trans h1 h2)
    (fun ext v => Proof.Spec.M6ExtW2aPres.set_w2b v (by decide) (by decide))
    (DecHInv c s0) (DecHPost c F0 s0) Γ hCoreG hDrG (c.hdr, ()) m Q X
    ⟨toFullHdr c s0, ext, toArrVals s0, _, R, m6Geom_of_legacy hcfg hext,
      ⟨rfl, rfl, fun _ _ => rfl, rfl⟩, hm0, ?_⟩
  intro r h' ext' vs' F' m' hg' hret ⟨_, s', hlen', hpost', hh_eq, hagr', hFeq⟩ h0 h1 hm'
  subst hh_eq; rw [hFeq] at hm'
  have hm_out : (FullM6HdrMem c ext' s' ⋆ R) m' := by
    rw [ArrSet.congr_vals hagr'] at hm'
    rw [fullM6HdrMem_hdr_ext, fullArrs_carve_arrSet c s' decideArrs decideArrs_nodup]
    rw [decide_hdr_sub_eq c.hdr] at hm'
    simpa only [← sep_assoc] using hm'
  refine hQ (r, ()) ext' s' m' hg'.len trivial hlen' ⟨hpost', ?_⟩ hm_out
  intro hr1
  have ⟨hi', hw2a'⟩ := h1 hr1
  exact ⟨(m6HdrExtInitOk_iff ext').mpr hi',
    fun hi => hw2a' ((m6HdrExtInitOk_iff ext).mp hi)⟩

end LeanQbe.T.Examples.Kissat.Proof.Decide.Shim