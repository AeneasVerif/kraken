/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Congruence
import LeanQbe.T.Examples.Kissat.Spec.Clause
import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_mark_trail
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_unit_fold
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_equiv_fold
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_has_clause_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor4
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_xor_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_try_xor_ite
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_count_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_binary
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find_units_equivs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_and_clause
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_gates
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_and
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_enqueue_var
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_eval_gate
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_worklist
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sort_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_forward_subsume
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sift
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sort
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_bsearch_u64
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_copy_condbin
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_condeq
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge_condeq
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_ites
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity, Legacy Entailment & Std3 Verification for `Congruence` (`KissatCongruenceSpecTest`)

Verifies:
1. `Spec.Congruence.specs` (`32` fns) table length and signature parity with `Src.Congruence.fns`.
2. `LegacyBridge` / `LegacyBridgeArrSet` entailment (`oldSpec.Le newSpec`) across all `32`
   Congruence functions and row-wise `congruence_specRowsLe : SpecRowsLe`.
3. `Proofs.Congruence.cert` and `#assert_std3` + single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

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

/-! ## 1. Table Length & Signature Parity -/

theorem congruence_specs_length :
    Spec.Congruence.specs.length = Src.Congruence.fns.length := rfl

theorem congruence_specs_sigs :
    Spec.Congruence.specs.map SpecEntry.sig = Src.Congruence.fns.map Fn.sig := rfl

/-! ## 2. Pure Arena, Witness & Congruence Invariant Bridges -/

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

private theorem hdr_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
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

private theorem watchHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, _, hwc, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  exact
    { max_vars_lt := hmv ▸ c.hmaxv
      wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le }

private theorem denseHdrBounds_of_legacy {c : FullCfg} {s : FullState}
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

private theorem congCapBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : CongCapBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, hrc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact { scratch_cap_lt := hsc ▸ c.hscr, red_cap_lt := hrc ▸ c.hred }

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

private theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : FullArenaClausesInv c F_cur k) :
    ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [arenaClauseRefs_eq_legacy] at hr; have hwf := h.refs_wf r hr
    simpa only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] using hwf
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.shrk_term r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.lits_lt r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.entails r hr

private theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena) :
    FullArenaClausesInv c F_cur k := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← arenaClauseRefs_eq_legacy] at hr; have hwf := h.refs_wf r hr
    simpa only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] using hwf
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
  rw [← arenaClauseRefs_eq_legacy] at hr
  exact h r hr hng

private theorem watchStackLayout_of_legacy {k : FullCoreState}
    (h : Proof.Spec.WatchStackLayout k) :
    Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

private theorem watchStackLayout_to_legacy {k : FullCoreState}
    (h : Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Spec.WatchStackLayout k :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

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

private theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout,
      fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

private theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_to_legacy h.layout,
      fun l hl => denseWatchSliceOk_to_legacy (h.slices l hl)⟩

private theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hle : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hte := hlen.core_ok.trail_end_le
  have hcv := hlen.core_ok.cur_vars_le
  dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)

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
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte ▸ hidx) }

private theorem fullWitnessInv_of_core_level0 {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hl0 : s'.core.cur_level = 0)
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
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem }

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

private theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (v : BitVec 64) :
    (if BitVec.ofNat 64 n = v then n else v.toNat) = v.toNat := by
  by_cases h : BitVec.ofNat 64 n = v
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

private theorem lengthsOk_of_arrSet {c : FullCfg} {s : FullState} (s0 : FullState) {h' : FullHdr}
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
    {h' : FullHdr} (hext' : h'.extend_len = (toFullHdr c s).extend_len)
    (hext_le : s.scratch.extend_len ≤ c.extend_cap)
    (he0 : s0.scratch.extend_len = s.scratch.extend_len) :
    (s0.withHdr h').scratch.extend_len = s.scratch.extend_len := by
  have hec := c.hext; unfold dimacsBound at hec
  have he_lt : s.scratch.extend_len < 2 ^ 64 := by omega
  simp only [withHdr_scratch_extend_len, he0, hext']
  rw [keep_nat_eq he_lt (toFullHdr c s).extend_len]; dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt he_lt

private theorem fullCongReprInv_iff {F_cur : List (List Nat)} {nlits : Nat}
    {repr : List (BitVec 32)} :
    FullCongReprInv F_cur nlits repr ↔ CongReprInv F_cur nlits repr := Iff.rfl

private theorem congDenseCore_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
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

private theorem congGateSeqOk_of_legacy {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr : List (BitVec 32)} {g_len g : Nat}
    (h : Proof.Congruence.Spec.CongGateSeqOk maxA F_cur cur_vars scr g_len g) :
    Spec.Congruence.CongGateSeqOk maxA F_cur cur_vars scr g_len g := by
  induction h with
  | done => exact .done
  | step hg _ ih => exact .step hg ih

private theorem congGateSeqOk_to_legacy {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr : List (BitVec 32)} {g_len g : Nat}
    (h : Spec.Congruence.CongGateSeqOk maxA F_cur cur_vars scr g_len g) :
    Proof.Congruence.Spec.CongGateSeqOk maxA F_cur cur_vars scr g_len g := by
  induction h with
  | done => exact .done
  | step hg _ ih => exact .step hg ih

private theorem congGateInSeq_of_legacy {scr : List (BitVec 32)} {g_len target cur : Nat}
    (h : Proof.Congruence.Spec.CongGateInSeq scr g_len target cur) :
    Spec.Congruence.CongGateInSeq scr g_len target cur := by
  induction h with
  | here hlt => exact .here hlt
  | step hlt _ ih => exact .step hlt ih

private theorem congGateInSeq_to_legacy {scr : List (BitVec 32)} {g_len target cur : Nat}
    (h : Spec.Congruence.CongGateInSeq scr g_len target cur) :
    Proof.Congruence.Spec.CongGateInSeq scr g_len target cur := by
  induction h with
  | here hlt => exact .here hlt
  | step hlt _ ih => exact .step hlt ih

private theorem congHtInv_of_legacy {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr0 scr : List (BitVec 32)} {g_len ht_off ht_sz : Nat}
    (h : Proof.Congruence.Spec.CongHtInv maxA F_cur cur_vars scr0 scr g_len ht_off ht_sz) :
    Spec.Congruence.CongHtInv maxA F_cur cur_vars scr0 scr g_len ht_off ht_sz := by
  intro k hk
  rcases h k hk with heq | ⟨ha, hs⟩
  · exact Or.inl heq
  · exact Or.inr ⟨ha, congGateInSeq_of_legacy hs⟩

private theorem congHtInv_to_legacy {maxA : Nat} {F_cur : List (List Nat)} {cur_vars : Nat}
    {scr0 scr : List (BitVec 32)} {g_len ht_off ht_sz : Nat}
    (h : Spec.Congruence.CongHtInv maxA F_cur cur_vars scr0 scr g_len ht_off ht_sz) :
    Proof.Congruence.Spec.CongHtInv maxA F_cur cur_vars scr0 scr g_len ht_off ht_sz := by
  intro k hk
  rcases h k hk with heq | ⟨ha, hs⟩
  · exact Or.inl heq
  · exact Or.inr ⟨ha, congGateInSeq_to_legacy hs⟩

private theorem congClHtInv_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {ht_off ht_sz : Nat} (h : Proof.Congruence.Spec.CongClHtInv c s ht_off ht_sz) :
    Spec.Congruence.CongClHtInv (toFullHdr c s) (toArrVals s) ht_off ht_sz := by
  intro hge
  obtain ⟨_, _, _, _, hsc, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  obtain ⟨h1, h2, h3, h4⟩ := h hge
  refine ⟨hsc ▸ h1, h2, h3, fun idx hi => ?_⟩
  dsimp only [toArrVals]
  rw [hal, arenaClauseRefs_eq_legacy]; exact h4 idx hi

private theorem congCtrlLayout_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr : List (BitVec 32)} {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    (h : Proof.Congruence.Spec.CongCtrlLayout c scr g_len ctrl_off occ_bkt bkt_off inq_off q_off
      ht_off ht_sz) :
    Spec.Congruence.CongCtrlLayout (toFullHdr c s) scr g_len ctrl_off occ_bkt bkt_off inq_off
      q_off ht_off ht_sz := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  simp only [Proof.Congruence.Spec.CongCtrlLayout, Proof.Congruence.Spec.congOccBktMax,
    Spec.Congruence.CongCtrlLayout, Spec.Congruence.congOccBktMax, hsc] at h ⊢
  exact h

private theorem congCtrlLayout_to_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr : List (BitVec 32)} {g_len ctrl_off occ_bkt bkt_off inq_off q_off ht_off ht_sz : Nat}
    (h : Spec.Congruence.CongCtrlLayout (toFullHdr c s) scr g_len ctrl_off occ_bkt bkt_off inq_off
      q_off ht_off ht_sz) :
    Proof.Congruence.Spec.CongCtrlLayout c scr g_len ctrl_off occ_bkt bkt_off inq_off q_off
      ht_off ht_sz := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  simp only [Proof.Congruence.Spec.CongCtrlLayout, Proof.Congruence.Spec.congOccBktMax,
    Spec.Congruence.CongCtrlLayout, Spec.Congruence.congOccBktMax, hsc] at h ⊢
  exact h

private theorem congQueueCtx_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr : List (BitVec 32)} {g_len ctrl_off ht_off ht_sz : Nat}
    (h : Proof.Congruence.Spec.CongQueueCtx c scr g_len ctrl_off ht_off ht_sz) :
    Spec.Congruence.CongQueueCtx (toFullHdr c s) scr g_len ctrl_off ht_off ht_sz := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rcases h with heq | ⟨ob, bo, io, qo, hl⟩
  · exact Or.inl (hsc ▸ heq)
  · exact Or.inr ⟨ob, bo, io, qo, congCtrlLayout_of_legacy hlen hl⟩

private theorem congQueueCtx_to_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr : List (BitVec 32)} {g_len ctrl_off ht_off ht_sz : Nat}
    (h : Spec.Congruence.CongQueueCtx (toFullHdr c s) scr g_len ctrl_off ht_off ht_sz) :
    Proof.Congruence.Spec.CongQueueCtx c scr g_len ctrl_off ht_off ht_sz := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rcases h with heq | ⟨ob, bo, io, qo, hl⟩
  · exact Or.inl (hsc ▸ heq)
  · exact Or.inr ⟨ob, bo, io, qo, congCtrlLayout_to_legacy hlen hl⟩

private def patchAll (s : FullState) (vs : ArrVals) : FullState :=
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

private theorem toArrVals_patchAll (s : FullState) (vs : ArrVals) :
    toArrVals (patchAll s vs) = vs := by
  cases vs; rfl

private theorem patchAll_scalar_cur_vars (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.cur_vars = s.core.cur_vars := rfl

private theorem patchAll_scalar_arena_len (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.arena_len = s.core.arena_len := rfl

private theorem patchAll_scalar_wlen (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.wlen = s.core.wlen := rfl

private theorem patchAll_scalar_trail_end (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.trail_end = s.core.trail_end := rfl

private theorem patchAll_scalar_propagated (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.propagated = s.core.propagated := rfl

private theorem patchAll_scalar_tmp_len (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.tmp_len = s.core.tmp_len := rfl

private theorem patchAll_scalar_min_clr_len (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.min_clr_len = s.core.min_clr_len := rfl

private theorem patchAll_scalar_cur_level (s : FullState) (vs : ArrVals) :
    (patchAll s vs).core.cur_level = s.core.cur_level := rfl

private theorem patchAll_scalar_extend_len (s : FullState) (vs : ArrVals) :
    (patchAll s vs).scratch.extend_len = s.scratch.extend_len := rfl

private theorem fullLastLearnedWf_of_refs {c : FullCfg} {s s' : FullState}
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

private def arrOverlay (as : List ArrayFieldTag) (vs1 vs2 : ArrVals) : ArrVals where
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

private theorem arrOverlay_mem {as : List ArrayFieldTag} {vs1 vs2 : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) : (arrOverlay as vs1 vs2) a = vs1 a := by
  cases a <;> simp [arrOverlay, ArrVals.get, ha] <;> rfl

private theorem arrOverlay_not_mem {as : List ArrayFieldTag} {vs1 vs2 : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ as) : (arrOverlay as vs1 vs2) a = vs2 a := by
  cases a <;> simp [arrOverlay, ArrVals.get, ha] <;> rfl

private theorem arrOverlay_lit_mark_mem {as : List ArrayFieldTag} {vs1 vs2 : ArrVals}
    (ha : .lit_mark ∈ as) : (arrOverlay as vs1 vs2).lit_mark = vs1.lit_mark := by
  simp [arrOverlay, ha]

private theorem arrOverlay_lit_mark_not_mem {as : List ArrayFieldTag} {vs1 vs2 : ArrVals}
    (ha : .lit_mark ∉ as) : (arrOverlay as vs1 vs2).lit_mark = vs2.lit_mark := by
  simp [arrOverlay, ha]

private theorem fullDenseInvW_of_arrSet {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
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
    refine fullWitnessInv_of_core_level0 hlen' hcl' ?_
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

private def noWks3Tags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ [.wsort, .work_stk1, .work_stk2])

private theorem noWks3Tags_nodup : noWks3Tags.Nodup :=
  ArrayFieldTag.all_nodup.filter _

private theorem fullMemNoWks3_eq_arrSet (c : FullCfg) (s : FullState) :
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

private theorem arrSet_copyCondbin (h : FullHdr) (vs : ArrVals) :
    ArrSet h congCopyCondbinArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values) := by
  simp only [congCopyCondbinArrs, ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp, sep_assoc]

private theorem arrSet_scratch_buf (h : FullHdr) (vs : ArrVals) :
    ArrSet h [.scratch_buf] vs = array (t := i32) h.scratch_buf vs.scratch_buf := by
  simp only [ArrSet, ArrSet.sepL, List.map, arrAtom, sep_emp]

/-! ## 3. All `32` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_congruence_find`. -/
theorem congFind_legacy_le :
    Proof.Congruence.Spec.fullCongFindSpec.Le Spec.Congruence.congFindSpec := by
  rintro ⟨rp, l, ⟨⟩⟩ m Q X ⟨F_cur, nlits, repr, R, hrepr, hl, hm, hQ⟩
  exact ⟨F_cur, nlits, repr, R, fullCongReprInv_iff.mp hrepr, hl, hm, fun r repr' m' h1 h2 =>
    hQ r repr' m' h1 (fullCongReprInv_iff.mpr h2)⟩

/-- `1`: `kissat_congruence_merge`. -/
theorem congMerge_legacy_le :
    Proof.Congruence.Spec.fullCongMergeSpec.Le Spec.Congruence.congMergeSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hext, hcl0, hdm,
    hrepr, ha, hb, heq, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hmws : ModeWatchesInv F_cur (toFullHdr c s).cur_vars.toNat
      (toFullHdr c s).arena_len.toNat (toFullHdr c s).wlen.toNat (toFullHdr c s).dense_mode
      (toArrVals s).arena (toArrVals s).watch_vec (toArrVals s).watch_stk := by
    simpa only [toArrVals] using hcw.watches
  rw [fullMem_carve_arrSet c s congMergeArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s, (toArrVals s).arena,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congMergeArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen congMergeArrs,
    coreWitnessInv_to_clauseTrailOk hcw,
    hmws, (by dsimp only [toFullHdr]; rw [hcl0]), hdm, hcv.symm ▸ hrepr, hcv.symm ▸ ha,
    hcv.symm ▸ hb, heq, by simpa only [sep_assoc] using hm, ?_⟩
  intro ch h' vs' m' hcfg hb' hlens' hct' hmws' hcl0' hdm' hcv' hfuel' hal' htl' hmc' hext'
    hdel' hd' hft' hrepr' hm'
  let vs_m := arrOverlay congMergeArrs vs' (toArrVals s)
  let s' := (patchAll s vs_m).withHdr h'
  have hin : ∀ x ∈ congMergeArrs, (toArrVals s') x = vs' x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = vs' x
    rw [toArrVals_patchAll]; exact arrOverlay_mem hx
  have hout : ∀ x ∉ congMergeArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = (toArrVals s) x
    rw [toArrVals_patchAll]; exact arrOverlay_not_mem hx
  obtain ⟨hlen', hcvs', hal_s', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet (patchAll s vs_m) hlen hcfg hb' hlens' rfl hcv' rfl rfl rfl rfl rfl htl'
      rfl hmc' hin hout
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hcl_s' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero (patchAll s vs_m) hlen rfl hw0.cur_level_le hcl0'
  have har_s' : (toArrVals s').arena = (toArrVals s).arena := hout .arena (by decide)
  have hcw' : CoreWitnessInv F0 F_cur h' (toArrVals s') := by
    have har_c : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat
        (toArrVals s').arena := by
      rw [congrArg BitVec.toNat hcv', congrArg BitVec.toNat hal', har_s']; exact hcw.arena
    have hwt_c : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode (toArrVals s').arena (toArrVals s').watch_vec (toArrVals s').watch_stk := by
      have hwv_s' : (toArrVals s').watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
      have hws_s' : (toArrVals s').watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
      rw [har_s', hwv_s', hws_s']; exact hmws'
    have hct_c : ClauseTrailOk F0 F_cur h' (toArrVals s') := by
      have hm9 := hct'
      have hf9 : (toArrVals s').values = vs'.values := hin .values (by decide)
      have hl9 : (toArrVals s').level = vs'.level := hin .level (by decide)
      have hr9 : (toArrVals s').reason = vs'.reason := hin .reason (by decide)
      have ht9 : (toArrVals s').trail = vs'.trail := hin .trail (by decide)
      have htp9 : (toArrVals s').trail_pos = vs'.trail_pos := hin .trail_pos (by decide)
      have hft9 : (toArrVals s').frame_trail = vs'.frame_trail :=
        (hout .frame_trail (by decide)).trans hft'.symm
      exact
        { ext_sound := hm9.ext_sound
          inconsistent_sound := hm9.inconsistent_sound
          cur_level_le := hm9.cur_level_le
          trail_lits_lt := ht9.symm ▸ hm9.trail_lits_lt
          trail_vars_nodup := ht9.symm ▸ hm9.trail_vars_nodup
          vals_domain := hf9.symm ▸ hm9.vals_domain
          vals_true_iff := hf9.symm ▸ ht9.symm ▸ hm9.vals_true_iff
          vals_false_iff := hf9.symm ▸ ht9.symm ▸ hm9.vals_false_iff
          lvl_le := hl9.symm ▸ ht9.symm ▸ hm9.lvl_le
          dec_earliest := hl9.symm ▸ hr9.symm ▸ ht9.symm ▸ hm9.dec_earliest
          levels_inhabited := hl9.symm ▸ ht9.symm ▸ hm9.levels_inhabited
          level0_sound := hl9.symm ▸ ht9.symm ▸ hm9.level0_sound
          trail_pos_inv := htp9.symm ▸ ht9.symm ▸ hm9.trail_pos_inv
          level0_rsn_none := hl9.symm ▸ hr9.symm ▸ ht9.symm ▸ hm9.level0_rsn_none
          frame_trail_lt := hft9.symm ▸ hm9.frame_trail_lt
          frame_trail_mono := hft9.symm ▸ hm9.frame_trail_mono
          frame_trail_before_lt := hft9.symm ▸ hl9.symm ▸ ht9.symm ▸ hm9.frame_trail_before_lt }
    exact coreWitnessInv_of_clauseTrailOk_lvl0 hct_c hcl0' har_c hwt_c
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core_level0 hlen' hcl_s' (hhdr ▸ hcw')
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => ?_, fun l hl => ?_⟩
    · change ((toArrVals s') .mark)[v]?.getD 0#8 = 0#8
      rw [hout .mark (by decide)]; exact hlm.1 v hv
    · change ((toArrVals s') .lit_mark)[l]?.getD 0#8 = 0#8
      rw [hout .lit_mark (by decide)]; exact hlm.2 l hl
  have hnd_leg : FullArenaVarsNodup s' := by
    refine arenaVarsNodup_to_legacy ?_
    have har_core : s'.core.arena = s.core.arena := har_s'
    rw [har_core, hal_s', congrArg BitVec.toNat hal', hal]
    exact arenaVarsNodup_of_legacy hnd
  have hll_leg : FullLastLearnedWf s' :=
    fullLastLearnedWf_of_refs hlen hlen' hext (hout .last_learned (by decide)) (by
      rw [hhdr, har_s', congrArg BitVec.toNat hal', hal])
  have hext_leg : FullExtScratchOk c s' :=
    ⟨hll_leg, (withHdr_extend_len_eq (patchAll s vs_m) hext' hext.2 rfl).symm ▸ hext.2⟩
  have hrepr_leg : FullCongReprInv F_cur (2 * s'.core.cur_vars) s'.core.repr := by
    rw [hcvs', ← hcv]
    change CongReprInv F_cur (2 * (toFullHdr c s).cur_vars.toNat) ((toArrVals s') .repr)
    rw [hin .repr (by decide), ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ ch s' m' hlen' hw_leg hlm_leg hnd_leg hext_leg hcl_s'
    (by dsimp only [s', withHdr_core_dense_mode]; rw [hdm']; exact hdm)
    hcvs' hfuel' har_s' (by rw [hal_s', congrArg BitVec.toNat hal', hal])
    (hout .tmp_lits (by decide)) (hout .scratch_buf (by decide)) hrepr_leg
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `2`: `kissat_congruence_mark_trail`. -/
theorem congMarkTrail_legacy_le :
    Proof.Congruence.Spec.fullCongMarkTrailSpec.Le Spec.Congruence.congMarkTrailSpec := by
  rintro ⟨hp, pte, ep, ⟨⟩⟩ m Q X ⟨c, F_cur, s, R, rfl, hlen, hrepr, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, _, hte, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congMarkTrailArrs (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congMarkTrailArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hte, hcv]; exact hlen.core_ok.trail_end_le,
    arrLensOk_of_legacy hlen congMarkTrailArrs, hcv.symm ▸ hrepr,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro repr' tmk' m' vs' hlens' hrepr' hm'
  let s' : FullState :=
    { s with
      core := { s.core with repr := repr' }
      scratch := { s.scratch with tarjan_mark := tmk' } }
  have hin : ∀ x ∈ congMarkTrailArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congMarkTrailArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length :=
      fun st => by cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ congMarkTrailArrs
    · rw [hin a.toTag hm, hlens' a.toTag hm, ← hlens_all a.toTag (ArrayFieldTag.mem_all _)]
    · rw [hout a.toTag hm]
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ repr' tmk' m' hlen' (hcv ▸ hrepr')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `3`: `kissat_congruence_unit_fold`. -/
theorem congUnitFold_legacy_le :
    Proof.Congruence.Spec.fullCongUnitFoldSpec.Le Spec.Congruence.congUnitFoldSpec := by
  rintro ⟨hp, lit, nep, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hext, hcl0, hdm,
    hrepr, hlit, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hdv : FullDenseInvW c F0 F_cur s := ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩
  rw [fullMem_carve_arrSet c s congUnitFoldArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congUnitFoldArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congUnitFoldArrs, congDenseCore_of_legacy hdv, hcv.symm ▸ hrepr,
    hcv.symm ▸ hlit, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm' : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congUnitFoldArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_not_mem (by decide)]
    intro l hl
    obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
    have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hcfg
    rw [hmv', hmv] at hl
    exact hlm.2 l hl
  obtain ⟨hdv', hcvs', hal_s', hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm' hcv' htl' hmc' hext' (by decide)
      (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congUnitFoldArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congUnitFoldArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congUnitFoldArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv'.1 hdv'.2.1 hdv'.2.2.1 hdv'.2.2.2.1 hdv'.2.2.2.2.1 hdv'.2.2.2.2.2.1
    hdv'.2.2.2.2.2.2 hcvs' hfuel' (by rw [hal_s', congrArg BitVec.toNat hal', hal])
    (hout .tmp_lits (by decide)) (hout .scratch_buf (by decide)) hrepr_leg hr
    (fun h2 => ⟨(by change h'.inconsistent ≠ 0#64; exact (huns h2).1), (huns h2).2⟩)
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `4`: `kissat_congruence_equiv_fold`. -/
theorem congEquivFold_legacy_le :
    Proof.Congruence.Spec.fullCongEquivFoldSpec.Le Spec.Congruence.congEquivFoldSpec := by
  rintro ⟨hp, a, b, nep, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hext, hcl0, hdm,
    hrepr, ha, hb, heq, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hdv : FullDenseInvW c F0 F_cur s := ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩
  rw [fullMem_carve_arrSet c s congEquivFoldArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congEquivFoldArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congEquivFoldArrs, congDenseCore_of_legacy hdv, hcv.symm ▸ hrepr,
    hcv.symm ▸ ha, hcv.symm ▸ hb, heq, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm' : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congEquivFoldArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_not_mem (by decide)]
    intro l hl
    obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
    have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hcfg
    rw [hmv', hmv] at hl
    exact hlm.2 l hl
  obtain ⟨hdv', hcvs', hal_s', hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm' hcv' htl' hmc' hext' (by decide)
      (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congEquivFoldArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congEquivFoldArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congEquivFoldArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv'.1 hdv'.2.1 hdv'.2.2.1 hdv'.2.2.2.1 hdv'.2.2.2.2.1 hdv'.2.2.2.2.2.1
    hdv'.2.2.2.2.2.2 hcvs' hfuel' (by rw [hal_s', congrArg BitVec.toNat hal', hal])
    (hout .tmp_lits (by decide)) (hout .scratch_buf (by decide)) hrepr_leg hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `5`: `kissat_congruence_emit_xor`. -/
theorem congEmitXor_legacy_le :
    Proof.Congruence.Spec.fullCongEmitXorSpec.Le Spec.Congruence.congEmitXorSpec := by
  rintro ⟨sp, gl, x0, x1, x2, ⟨⟩⟩ m Q X
    ⟨maxA, F_cur, cv, scr, R, h2, h64, hx0, hx1, hx2, hcv2, hgl, hlen, hxor, hseq, hm, hQ⟩
  exact ⟨maxA, F_cur, cv, scr, R, h2, h64, hx0, hx1, hx2, hcv2, hgl, hlen, hxor,
    congGateSeqOk_of_legacy hseq, hm, fun scr' m' h1 h2' h3' hseq' hm' =>
      hQ scr' m' h1 h2' h3' (congGateSeqOk_to_legacy hseq') hm'⟩

/-- `6`: `kissat_congruence_has_clause_k`. -/
theorem congHasClauseK_legacy_le :
    Proof.Congruence.Spec.fullCongHasClauseKSpec.Le Spec.Congruence.congHasClauseKSpec := by
  rintro ⟨hp, k, hto, hts, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hcl0, hk3,
    hk5, hkc, hclht, htl_lt, htl_nd, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  have hvs := cg_congValsSound_of_core hcw hcl_hdr
  rw [fullMem_carve_arrSet c s congHasClauseKArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congHasClauseKArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congHasClauseKArrs, hcw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcw.watches,
    hvs.domain, hvs.false_sound, hcw.ext_sound,
    (by obtain ⟨hmv, _⟩ := hdr_toNat_eqs c s hlen; exact hmv.symm ▸ hlm.2),
    hcl_hdr, hk3, hk5, hcv.symm ▸ hkc,
    congClHtInv_of_legacy hlen hclht, hcv.symm ▸ htl_lt, htl_nd,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok lm' m' vs' hlm_len hlm' hok hm'
  let s' : FullState := { s with core := { s.core with lit_mark := lm' } }
  have hin : ∀ x ∈ congHasClauseKArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congHasClauseKArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    cases a <;> try rfl
    have hlm_eq := hlens_all .lit_mark (ArrayFieldTag.mem_all _)
    dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at hlm_eq ⊢
    obtain ⟨hmv, _⟩ := hdr_toNat_eqs c s hlen
    rw [hmv] at hlm_len hlm_eq; exact hlm_len.trans hlm_eq.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => hlm.1 v hv, fun l hl => ?_⟩
    obtain ⟨hmv, _⟩ := hdr_toNat_eqs c s hlen
    exact hlm' l (hmv ▸ hl)
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ok s' m' hlen' rfl rfl hlm_leg hok
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `7`: `kissat_congruence_emit_xor4`. -/
theorem congEmitXor4_legacy_le :
    Proof.Congruence.Spec.fullCongEmitXor4Spec.Le Spec.Congruence.congEmitXor4Spec := by
  rintro ⟨sp, gl, x0, x1, x2, x3, ⟨⟩⟩ m Q X
    ⟨maxA, F_cur, cv, scr, R, h3, h64, hx0, hx1, hx2, hx3, hcv3, hgl, hlen, hxor, hseq, hm, hQ⟩
  exact ⟨maxA, F_cur, cv, scr, R, h3, h64, hx0, hx1, hx2, hx3, hcv3, hgl, hlen, hxor,
    congGateSeqOk_of_legacy hseq, hm, fun scr' m' h1 h2' h3' hseq' hm' =>
      hQ scr' m' h1 h2' h3' (congGateSeqOk_to_legacy hseq') hm'⟩

/-- `8`: `kissat_congruence_extract_xor_k`. -/
theorem congExtractXorK_legacy_le :
    Proof.Congruence.Spec.fullCongExtractXorKSpec.Le Spec.Congruence.congExtractXorKSpec := by
  rintro ⟨hp, kn, gl, gc, hto, hts, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, R, h4, h64, rfl, hlen,
    hw0, hlm, hnd, hcl0, hk3, hk5, hkc, hgl, hgc, hclht, hseq, hws2, hnp, hent, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  have hvs := cg_congValsSound_of_core hcw hcl_hdr
  rw [fullMem_carve_arrSet c s congExtractXorKArrs (by decide)] at hm
  refine ⟨maxA, F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractXorKArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    h4, h64, denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congExtractXorKArrs, hcw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcw.watches,
    hvs.domain, hvs.false_sound, hcw.ext_sound, hmv.symm ▸ hlm.2,
    hcl_hdr, hk3, hk5, hcv.symm ▸ hkc, hgl, hsc.symm ▸ hgc,
    congClHtInv_of_legacy hlen hclht, hcv.symm ▸ congGateSeqOk_of_legacy hseq, hcv.symm ▸ hws2,
    hnp, hent, by simpa only [sep_assoc] using hm, ?_⟩
  intro ret tmp' lm' scr' m' vs' htl htlm hscrl hlm' hret_ge hret_le hpre hpost hseq' hm'
  let s' : FullState :=
    { core := { s.core with tmp := tmp', lit_mark := lm' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have hin : ∀ x ∈ congExtractXorKArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congExtractXorKArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    cases a <;> try rfl
    · have := hlens_all .lit_mark (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hmv] at htlm this; exact htlm.trans this.symm
    · have := hlens_all .tmp_lits (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hmv] at htl this; exact htl.trans this.symm
    · have := hlens_all .scratch_buf (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hsc] at hscrl this; exact hscrl.trans this.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
  have hlm_leg : FullLitMarksClear c s' := ⟨fun v hv => hlm.1 v hv, fun l hl => hlm' l (hmv ▸ hl)⟩
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ret s' m' hlen' rfl rfl hlm_leg hret_ge hret_le hpre hpost
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `9`: `kissat_congruence_try_xor_ite`. -/
theorem congTryXorIte_legacy_le :
    Proof.Congruence.Spec.fullCongTryXorIteSpec.Le Spec.Congruence.congTryXorIteSpec := by
  rintro ⟨hp, ab, cl, glc, hto, hts, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, R, h2, h64, rfl, hlen,
    hw0, hlm, hnd, hcl0, ha, hb, hcl, hab, hac, hbc, hent, hgl5, hgc, hclht, hseq, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  have hvs := cg_congValsSound_of_core hcw hcl_hdr
  rw [fullMem_carve_arrSet c s congHasClauseKArrs (by decide)] at hm
  refine ⟨maxA, F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congHasClauseKArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    h2, h64, denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congHasClauseKArrs, hcw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcw.watches,
    hvs.domain, hvs.false_sound, hcw.ext_sound, hmv.symm ▸ hlm.2,
    hcl_hdr, hcv.symm ▸ ha, hcv.symm ▸ hb, hcv.symm ▸ hcl,
    hab, hac, hbc, hent, hgl5, hsc.symm ▸ hgc, congClHtInv_of_legacy hlen hclht,
    hcv.symm ▸ congGateSeqOk_of_legacy hseq, by simpa only [sep_assoc] using hm, ?_⟩
  intro ret tmp' lm' scr' m' vs' htl htlm hscrl hlm' hret_ge hret_le hpre hpost hseq' hm'
  let s' : FullState :=
    { core := { s.core with tmp := tmp', lit_mark := lm' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have hin : ∀ x ∈ congHasClauseKArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congHasClauseKArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    cases a <;> try rfl
    · have := hlens_all .lit_mark (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hmv] at htlm this; exact htlm.trans this.symm
    · have := hlens_all .tmp_lits (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hmv] at htl this; exact htl.trans this.symm
    · have := hlens_all .scratch_buf (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hsc] at hscrl this; exact hscrl.trans this.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
  have hlm_leg : FullLitMarksClear c s' := ⟨fun v hv => hlm.1 v hv, fun l hl => hlm' l (hmv ▸ hl)⟩
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ret s' m' hlen' rfl rfl hlm_leg hret_ge hret_le hpre hpost
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `10`: `kissat_congruence_count_binaries`. -/
theorem congCountBins_legacy_le :
    Proof.Congruence.Spec.fullCongCountBinsSpec.Le Spec.Congruence.congCountBinsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hbd, hm, hQ⟩
  obtain ⟨hmv, _, hwc, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congCountBinsArrs (by decide)] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congCountBinsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen congCountBinsArrs,
    (by intro l hl; rw [hcv] at hl; rw [hwc]; exact hbd l hl),
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ws1' m' hws1 hm'
  let s' : FullState := { s with scratch := { s.scratch with work_stk1 := ws1' } }
  have hin : ∀ x ∈ congCountBinsArrs, (toArrVals s') x =
      ((toArrVals s).set .work_stk1 ws1') x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congCountBinsArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ws1' m' (hmv ▸ hws1) (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `11`: `kissat_congruence_match_binary`. -/
theorem congMatchBinary_legacy_le :
    Proof.Congruence.Spec.fullCongEbMatchSpec.Le Spec.Congruence.congMatchBinarySpec := by
  rintro ⟨hp, x, l, k, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hx, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congCountBinsArrs (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, (toFullHdr c s).arena_len.toNat, (toArrVals s).arena,
    toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congCountBinsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen congCountBinsArrs,
    hcw.watches, hcv.symm ▸ hx, by simpa only [sep_assoc] using hm, hQ⟩

/-- `12`: `kissat_congruence_extract_binaries`. -/
theorem congExtractBinaries_legacy_le :
    Proof.Congruence.Spec.fullCongExtractBinariesSpec.Le
      Spec.Congruence.congExtractBinariesSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdv, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩ := hdv
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congExtractBinsArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractBinsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congExtractBinsArrs,
    congDenseCore_of_legacy ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' har' hft' hr
    huns hm'
  have hlm' : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congExtractBinsArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_not_mem (by decide)]
    intro l hl
    obtain ⟨hmv, _⟩ := hdr_toNat_eqs c s hlen
    have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hcfg
    rw [hmv', hmv] at hl
    exact hlm.2 l hl
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
    rw [har', hal']
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm' hcv' htl' hmc' hext' (by decide)
      (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inr hft' | exact Or.inl (by decide)) hrefs'
  exact hQ r _ m' hdv' hcvs' hfuel' hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `13`: `kissat_congruence_find_units_equivs`. -/
theorem congFindUnitsEquivs_legacy_le :
    Proof.Congruence.Spec.fullCongFindUnitsEquivsSpec.Le
      Spec.Congruence.congFindUnitsEquivsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdv, hrepr, hm, hQ⟩
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congFindUnitsArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congFindUnitsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congFindUnitsArrs, congDenseCore_of_legacy hdv, hmv.symm ▸ hlm.2,
    hcv.symm ▸ hrepr, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congFindUnitsArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congFindUnitsArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congFindUnitsArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congFindUnitsArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv' hcvs' hfuel' (hout .scratch_buf (by decide)) hrepr_leg hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `14`: `kissat_congruence_extract_and_clause`. -/
theorem congExtractAndClause_legacy_le :
    Proof.Congruence.Spec.fullCongExtractAndClauseFidSpec.Le
      Spec.Congruence.congExtractAndClauseSpec := by
  rintro ⟨hp, usz, gl, gc, tl, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, R, hmaxA, rfl, hdv, husz3,
    husz_m, husz_cv, hgl, hgc, hseq, hws2, hws2_nd, hent, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩ := hdv
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congExtractAndArrs (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, (toFullHdr c s).arena_len.toNat, (toArrVals s).arena,
    toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractAndArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmaxA, watchHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congExtractAndArrs, hcw.watches, hmv.symm ▸ hlm.2, husz3, husz_m,
    hcv.symm ▸ husz_cv, hgl, hsc.symm ▸ hgc, hcv.symm ▸ congGateSeqOk_of_legacy hseq,
    hcv.symm ▸ hws2, hws2_nd, hent, by simpa only [sep_assoc] using hm, ?_⟩
  intro ret rsz' tmp' lm' mclr' wsort' scr' m' h' vs' hlens' hlm' hret_ge hret_le hpre hpost hseq'
    hm'
  let s' : FullState :=
    { s with
      core := { s.core with tmp := tmp', lit_mark := lm', min_clr := mclr' }
      scratch := { s.scratch with wsort := wsort', scratch_buf := scr', res_sz := rsz' } }
  have hin : ∀ x ∈ congExtractAndArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congExtractAndArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_res_sz rsz' := rfl
  have hcfg : (toFullHdr c s).CfgEq ((toFullHdr c s).set_res_sz rsz') := rfl
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length :=
      fun st => by cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm_a : a.toTag ∈ congExtractAndArrs
    · rw [hin a.toTag hm_a, hlens' a.toTag hm_a, expectedArrLen_congr_hdr hcfg a.toTag,
        ← hlens_all a.toTag (ArrayFieldTag.mem_all _)]
    · rw [hout a.toTag hm_a]
  have hlen' : s'.LengthsOk c := LengthsOk.of_set hlen harr
  have hw_leg : FullWitnessInv c F0 F_cur s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl0 ?_
    rw [hhdr]
    have hcw_eq : CoreWitnessInv F0 F_cur ((toFullHdr c s).set_res_sz rsz') (toArrVals s) :=
      { hcw with
        arena := hcw.arena, watches := hcw.watches, ext_sound := hcw.ext_sound
        inconsistent_sound := hcw.inconsistent_sound, cur_level_le := hcw.cur_level_le
        trail_lits_lt := hcw.trail_lits_lt, trail_vars_nodup := hcw.trail_vars_nodup
        vals_domain := hcw.vals_domain, vals_true_iff := hcw.vals_true_iff
        vals_false_iff := hcw.vals_false_iff, lvl_le := hcw.lvl_le
        dec_earliest := hcw.dec_earliest, levels_inhabited := hcw.levels_inhabited
        level0_sound := hcw.level0_sound, trail_pos_inv := hcw.trail_pos_inv
        level0_rsn_none := hcw.level0_rsn_none, frame_trail_lt := hcw.frame_trail_lt
        frame_trail_mono := hcw.frame_trail_mono
        frame_trail_before_lt := hcw.frame_trail_before_lt
        reason_inv := hcw.reason_inv, reason_lit_mem := hcw.reason_lit_mem }
    exact coreWitnessInv_congr_vals (vs₁ := toArrVals s)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcw_eq
  have hlm_leg : FullLitMarksClear c s' :=
    ⟨fun v hv => hlm.1 v hv, fun l hl => hlm' l (by
      change l < 2 * (toFullHdr c s).max_vars.toNat; rwa [hmv])⟩
  have hdv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm_leg, hnd, hext, hcl0, hdm⟩
  exact hQ ret tmp' lm' mclr' wsort' scr' rsz' m' hdv' hret_ge hret_le hpre hpost
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `15`: `kissat_congruence_extract_gates`. -/
theorem congExtractGates_legacy_le :
    Proof.Congruence.Spec.fullCongExtractFromFidSpec.Le
      Spec.Congruence.congExtractGatesSpec := by
  rintro ⟨hp, gs, gc, tl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdv, hgs, hgc, hseq, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩ := hdv
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congExtractGatesArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractGatesArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congExtractGatesArrs, hcw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcw.watches,
    cg_congValsSound_of_core hcw (by dsimp only [toFullHdr]; rw [hcl0]),
    hcw.ext_sound, hmv.symm ▸ hlm.2,
    (by dsimp only [toFullHdr]; rw [hcl0]), hdm, hgs, hsc.symm ▸ hgc,
    hcv.symm ▸ congGateSeqOk_of_legacy hseq, by simpa only [sep_assoc] using hm, ?_⟩
  intro ret rsz' vs' m' h' hlens' har' hva' hwv' hws' hlm' hret_ge hret_le hseq' hm'
  let vs_m := arrOverlay congExtractGatesArrs vs' (toArrVals s)
  let s' := (patchAll s vs_m).withHdr h'
  have hin : ∀ x ∈ congExtractGatesArrs, (toArrVals s') x = vs' x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = vs' x
    rw [toArrVals_patchAll]; exact arrOverlay_mem hx
  have hout : ∀ x ∉ congExtractGatesArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = (toArrVals s) x
    rw [toArrVals_patchAll]; exact arrOverlay_not_mem hx
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  obtain ⟨hlen', hcvs', hal_s', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet (patchAll s vs_m) hlen hcfg
      (by
        have h0 := denseHdrBounds_of_legacy hlen
        exact
          { max_vars_lt := h0.max_vars_lt, arena_cap_lt := h0.arena_cap_lt
            wcap_lt := h0.wcap_lt, cur_vars_le := h0.cur_vars_le
            arena_len_le := h0.arena_len_le, wlen_le := h0.wlen_le
            trail_end_le := h0.trail_end_le, propagated_le := h0.propagated_le })
      hlens' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hin hout
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hva_s' : (toArrVals s').values = vs'.values := hin .values (by decide)
  have hlv_s' : (toArrVals s').level = (toArrVals s).level := hout .level (by decide)
  have hrs_s' : (toArrVals s').reason = (toArrVals s).reason := hout .reason (by decide)
  have htr_s' : (toArrVals s').trail = (toArrVals s).trail := hout .trail (by decide)
  have htp_s' : (toArrVals s').trail_pos = (toArrVals s).trail_pos := hout .trail_pos (by decide)
  have hft_s' : (toArrVals s').frame_trail = (toArrVals s).frame_trail :=
    hout .frame_trail (by decide)
  have hwv_s' : (toArrVals s').watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
  have har_s' : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
  have hws_s' : (toArrVals s').watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
  have hcw_eq : CoreWitnessInv F0 F_cur h' (toArrVals s) :=
    { hcw with
      arena := hcw.arena, watches := hcw.watches, ext_sound := hcw.ext_sound
      inconsistent_sound := hcw.inconsistent_sound, cur_level_le := hcw.cur_level_le
      trail_lits_lt := hcw.trail_lits_lt, trail_vars_nodup := hcw.trail_vars_nodup
      vals_domain := hcw.vals_domain, vals_true_iff := hcw.vals_true_iff
      vals_false_iff := hcw.vals_false_iff, lvl_le := hcw.lvl_le
      dec_earliest := hcw.dec_earliest, levels_inhabited := hcw.levels_inhabited
      level0_sound := hcw.level0_sound, trail_pos_inv := hcw.trail_pos_inv
      level0_rsn_none := hcw.level0_rsn_none, frame_trail_lt := hcw.frame_trail_lt
      frame_trail_mono := hcw.frame_trail_mono
      frame_trail_before_lt := hcw.frame_trail_before_lt
      reason_inv := hcw.reason_inv, reason_lit_mem := hcw.reason_lit_mem }
  have hcl_s' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero (patchAll s vs_m) hlen rfl hw0.cur_level_le
      (by dsimp only [h', FullHdr.set_res_sz, toFullHdr]; rw [hcl0])
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core_level0 hlen' hcl_s' (by
      rw [hhdr]
      exact coreWitnessInv_congr_vals (hva_s'.trans hva') hlv_s' hrs_s' htr_s' htp_s' hft_s'
        (hwv_s'.trans hwv') (har_s'.trans har') (hws_s'.trans hws') hcw_eq)
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => ?_, fun l hl => ?_⟩
    · change ((toArrVals s') .mark)[v]?.getD 0#8 = 0#8
      rw [hout .mark (by decide)]; exact hlm.1 v hv
    · have h1 := hlm' l (by change l < 2 * (toFullHdr c s).max_vars.toNat; rwa [hmv])
      change ((toArrVals s') .lit_mark)[l]?.getD 0#8 = 0#8
      rw [hin .lit_mark (by decide)]; exact h1
  have hnd_leg : FullArenaVarsNodup s' := by
    have ha_eq : s'.core.arena = s.core.arena := har_s'.trans har'
    have hal_eq : s'.core.arena_len = s.core.arena_len := hal_s'.trans hal
    refine arenaVarsNodup_to_legacy ?_
    rw [hal_eq, ha_eq]; exact arenaVarsNodup_of_legacy hnd
  have hll_leg : FullLastLearnedWf s' :=
    fullLastLearnedWf_of_refs hlen hlen' hext (hout .last_learned (by decide)) (by
      have ha_eq : (toArrVals s').arena = (toArrVals s).arena := har_s'.trans har'
      rw [hhdr, ha_eq]; rfl)
  have hdv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm_leg, hnd_leg,
      ⟨hll_leg, (withHdr_extend_len_eq (patchAll s vs_m) rfl hext.2 rfl).symm ▸ hext.2⟩,
      hcl_s', hdm⟩
  exact hQ ret s' m' hdv' hcvs' rfl (hout .repr (by decide)) rfl hret_ge hret_le
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `16`: `kissat_congruence_match_and`. -/
theorem congMatchAnd_legacy_le :
    Proof.Congruence.Spec.fullCongAndMatchSpec.Le Spec.Congruence.congMatchAndSpec := by
  rintro ⟨hp, ent, ua, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, scr0, glen, R, hmaxA, rfl, hlen, hw0,
    hlm, hcl0, hrepr, hgl, hpre, hgat, htag, hua, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congMatchAndArrs (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, toArrVals s, scr0, glen,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congMatchAndArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmaxA, hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hsc ▸ c.hscr,
    arrLensOk_of_legacy hlen congMatchAndArrs,
    cg_congValsSound_of_core hcw (by dsimp only [toFullHdr]; rw [hcl0]),
    hmv.symm ▸ hlm.2, hcv.symm ▸ hrepr, hsc.symm ▸ hgl, hpre, hcv.symm ▸ hgat, htag,
    hcv.symm ▸ hua, by simpa only [sep_assoc] using hm, ?_⟩
  intro ok repr' lm' m' vs' hrlen hlmlen hlm' hrepr' hok hm'
  let s' : FullState := { s with core := { s.core with repr := repr', lit_mark := lm' } }
  have hin : ∀ x ∈ congMatchAndArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congMatchAndArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlm_leg : FullLitMarksClear c s' := ⟨fun v hv => hlm.1 v hv, fun l hl => hlm' l (hmv ▸ hl)⟩
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ok repr' lm' m' (hmv ▸ hrlen) (hmv ▸ hlmlen) hlm_leg
    (hcv ▸ hrepr') hok (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `17`: `kissat_congruence_match_xor`. -/
theorem congMatchXor_legacy_le :
    Proof.Congruence.Spec.fullCongXorMatchSpec.Le Spec.Congruence.congMatchXorSpec := by
  rintro ⟨hp, ent, ua, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, scr0, glen, R, hmaxA, rfl, hlen, hw0,
    hcl0, hrepr, hcv2, hgl, hpre, hgat, htag, hua, htl_lt, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congMatchXorArrs (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, toArrVals s, scr0, glen,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congMatchXorArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmaxA, hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hsc ▸ c.hscr,
    arrLensOk_of_legacy hlen congMatchXorArrs,
    cg_congValsSound_of_core hcw (by dsimp only [toFullHdr]; rw [hcl0]),
    hcv.symm ▸ hrepr, hcv.symm ▸ hcv2, hsc.symm ▸ hgl, hpre, hcv.symm ▸ hgat, htag,
    hcv.symm ▸ hua, hcv.symm ▸ htl_lt, by simpa only [sep_assoc] using hm, ?_⟩
  intro ml repr' mclr' m' vs' hrlen hmclen hrepr' hml hm'
  let s' : FullState := { s with core := { s.core with repr := repr', min_clr := mclr' } }
  have hin : ∀ x ∈ congMatchXorArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congMatchXorArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ml repr' mclr' m' (hmv ▸ hrlen) (hmv ▸ hmclen) (hcv ▸ hrepr')
    (fun hne => by
      obtain ⟨h1, h2, h3, h4⟩ := hml hne
      exact ⟨h1, h2, hcv ▸ h3, h4⟩)
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `18`: `kissat_congruence_enqueue_var`. -/
theorem congEnqVar_legacy_le :
    Proof.Congruence.Spec.fullCongEnqVarSpec.Le Spec.Congruence.congEnqVarSpec := by
  rintro ⟨hp, co, v, ⟨⟩⟩ m Q X ⟨c, s, glen, hto, hts, R, rfl, hlen, hctx, hm, hQ⟩
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congEnqVarArrs (by decide)] at hm
  refine ⟨toFullHdr c s, toArrVals s, glen, hto, hts,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congEnqVarArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hsc ▸ c.hscr, arrLensOk_of_legacy hlen congEnqVarArrs, congQueueCtx_of_legacy hlen hctx,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro scr' m' hlen_scr hctx' heq hctrl hm'
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hin : ∀ x ∈ congEnqVarArrs, (toArrVals s') x =
      ((toArrVals s).set .scratch_buf scr') x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congEnqVarArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ scr' m' (hsc ▸ hlen_scr) (congQueueCtx_to_legacy hlen hctx') (fun hc => heq (hsc ▸ hc))
    (fun ob bo io qo hl => hctrl ob bo io qo (congCtrlLayout_of_legacy hlen hl))
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `19`: `kissat_congruence_eval_gate`. -/
theorem congEvalGate_legacy_le :
    Proof.Congruence.Spec.fullCongEvalGateSpec.Le Spec.Congruence.congEvalGateSpec := by
  rintro ⟨hp, g, hto, hts, nep, co, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, scr0, glen, R, hmaxA, rfl,
    hdv, hrepr, hts_pos, hts_lt, hg_lt, hgl_le, hht_le, hpre, hgat, hseq, hinseq, hhtinv, hctx,
    hm, hQ⟩
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congEvalGateArrs (by decide)] at hm
  refine ⟨maxA, F0, F_cur, toFullHdr c s, toArrVals s, scr0, glen,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congEvalGateArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmaxA, arrLensOk_of_legacy hlen congEvalGateArrs, congDenseCore_of_legacy hdv,
    hmv.symm ▸ hlm.2,
    hcv.symm ▸ hrepr, hts_pos, hts_lt, hg_lt, hgl_le, hsc.symm ▸ hht_le, hpre,
    hcv.symm ▸ hgat, hcv.symm ▸ congGateSeqOk_of_legacy hseq, congGateInSeq_of_legacy hinseq,
    hcv.symm ▸ congHtInv_of_legacy hhtinv, congQueueCtx_of_legacy hlen hctx,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hscr_o hseq' hstr hnon2 hht' hctx' hr0 huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congEvalGateArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', hal_s', hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  let vs_m := arrOverlay congEvalGateArrs vs' (toArrVals s)
  let s' := (patchAll s vs_m).withHdr h'
  have hscr_s' : s'.scratch.scratch_buf = vs'.scratch_buf := hin .scratch_buf (by decide)
  have hrepr_leg : FullCongReprInv F_cur (2 * s'.core.cur_vars) s'.core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq : s'.core.repr = vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  rw [congrArg BitVec.toNat hcv'] at hseq' hht'
  rw [← hhdr] at hctx'
  rw [← hscr_s'] at hctx'
  exact hQ r s' m' hdv' hcvs' hfuel' (by rw [hal_s', congrArg BitVec.toNat hal', hal])
    hrepr_leg (fun idx hi hor => by rw [hscr_s']; exact hscr_o idx hi hor)
    (by rw [hcvs', hscr_s']; exact hcv ▸ congGateSeqOk_to_legacy hseq')
    (by rw [hscr_s']; exact hstr) (fun hne idx hi => by rw [hscr_s']; exact hnon2 hne idx hi)
    (by rw [hcvs', hscr_s']; exact hcv ▸ congHtInv_to_legacy hht')
    (congQueueCtx_to_legacy hdv'.1 hctx')
    (fun h0 idx hi1 hi2 hi3 => by
      obtain ⟨hA, hB⟩ := hr0 h0 idx (hsc ▸ hi1) hi2 hi3
      refine ⟨fun heq => by rw [hscr_s']; exact hA (hsc ▸ heq), fun ob bo io qo hl => ?_⟩
      rw [hscr_s']; exact hB ob bo io qo (congCtrlLayout_of_legacy hlen hl))
    huns (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `20`: `kissat_congruence_worklist`. -/
theorem congWorklist_legacy_le :
    Proof.Congruence.Spec.fullCongWorklistSpec.Le Spec.Congruence.congWorklistSpec := by
  rintro ⟨hp, gl, co, tl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, scr0, ob, bo, io, qo, hto, hts, R, rfl,
    hdv, hrepr, hgl_pos, hht_le, hctrl, hseq, hpre, hhtinv, hm, hQ⟩
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congEvalGateArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s, scr0, ob, bo, io, qo, hto, hts,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congEvalGateArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congEvalGateArrs, congDenseCore_of_legacy hdv,
    hmv.symm ▸ hlm.2,
    hcv.symm ▸ hrepr, hgl_pos, hht_le, congCtrlLayout_of_legacy hlen hctrl,
    hcv.symm ▸ congGateSeqOk_of_legacy hseq, hpre, hcv.symm ▸ congHtInv_of_legacy hhtinv,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congEvalGateArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congEvalGateArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congEvalGateArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congEvalGateArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv' hcvs' hfuel' hrepr_leg hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `21`: `kissat_congruence_sift_pairs`. -/
theorem congSiftPairs_legacy_le :
    Proof.Congruence.Spec.fullCongSiftPairsFidSpec.Le Spec.Congruence.congSiftPairsSpec := by
  rintro ⟨ap, st, n, ⟨⟩⟩ m Q X ⟨P, a, R, h1, h2, h3, hp, hm, hQ⟩
  exact ⟨P, a, R, h1, h2, h3, hp, hm, hQ⟩

/-- `22`: `kissat_congruence_sort_pairs`. -/
theorem congSortPairs_legacy_le :
    Proof.Congruence.Spec.fullCongSortPairsFidSpec.Le Spec.Congruence.congSortPairsSpec := by
  rintro ⟨ap, n, ⟨⟩⟩ m Q X ⟨P, a, R, h1, h2, hp, hm, hQ⟩
  exact ⟨P, a, R, h1, h2, hp, hm, hQ⟩

/-- `23`: `kissat_congruence_forward_subsume`. -/
theorem congFwdSubsume_legacy_le :
    Proof.Congruence.Spec.fullCongFwdSubsumeSpec.Le Spec.Congruence.congFwdSubsumeSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdv, hrepr, hm, hQ⟩
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congFwdSubsumeArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congFwdSubsumeArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congFwdSubsumeArrs, congDenseCore_of_legacy hdv,
    hmv.symm ▸ hlm.2,
    hcv.symm ▸ hrepr, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congFwdSubsumeArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congFwdSubsumeArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congFwdSubsumeArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congFwdSubsumeArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv' hcvs' hfuel' hrepr_leg hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `24`: `kissat_congruence_u64_sift`. -/
theorem congU64Sift_legacy_le :
    Proof.Congruence.Spec.fullCongU64SiftM7Spec.Le Spec.Congruence.congU64SiftSpec := by
  rintro ⟨a, st, n, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, h3, hh, hm, hQ⟩
  exact ⟨xs, R, h1, h2, h3, hh, hm, hQ⟩

/-- `25`: `kissat_congruence_u64_sort`. -/
theorem congU64Sort_legacy_le :
    Proof.Congruence.Spec.fullCongU64SortM7Spec.Le Spec.Congruence.congU64SortSpec := by
  rintro ⟨a, n, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, hm, hQ⟩
  exact ⟨xs, R, h1, h2, hm, hQ⟩

/-- `26`: `kissat_congruence_bsearch_u64`. -/
theorem congBsearchU64_legacy_le :
    Proof.Congruence.Spec.fullCongBsearchU64M7Spec.Le Spec.Congruence.congBsearchU64Spec := by
  rintro ⟨a, lo, hi, key, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, h3, hs, hm, hQ⟩
  exact ⟨xs, R, h1, h2, h3, hs, hm, hQ⟩

/-- `27`: `kissat_congruence_copy_condbin`. -/
theorem congCopyCondbin_legacy_le :
    Proof.Congruence.Spec.fullCongCopyCondbinM7Spec.Le Spec.Congruence.congCopyCondbinSpec := by
  rintro ⟨hp, lit, out, cap, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, out0, R, rfl, hlen, hw0, hcl0, hdm,
    hlit, hout0, hcap, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0]
  rw [fullMemNoWks3_eq_arrSet c s,
    ArrSet.carve congCopyCondbinArrs (by decide) noWks3Tags_nodup (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s, out0,
    ArrSet (toFullHdr c s) (noWks3Tags.filter (· ∉ congCopyCondbinArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen congCopyCondbinArrs,
    hcw.arena, hcw.watches,
    cg_congValsSound_of_core hcw hcl_hdr, hcl_hdr, hdm, hcv.symm ▸ hlit, hout0, hcap, ?_, ?_⟩
  · refine sep_cast hm ?_
    rw [arrSet_copyCondbin]; ac_rfl
  · intro cnt out' m' hout' hcnt hsorted hcb hm'
    refine hQ cnt out' m' hout' hcnt hsorted (fun k hk => hcv ▸ hcb k hk) ?_
    rw [fullMemNoWks3_eq_arrSet c s,
      ArrSet.carve congCopyCondbinArrs (by decide) noWks3Tags_nodup (by decide)]
    refine sep_cast hm' ?_
    rw [arrSet_copyCondbin]; ac_rfl

/-- `28`: `kissat_congruence_extract_condeq`. -/
theorem congExtractCondeq_legacy_le :
    Proof.Congruence.Spec.fullCongExtractCondeqM7Spec.Le
      Spec.Congruence.congExtractCondeqSpec := by
  rintro ⟨cb, m0, ceq, cap, ⟨⟩⟩ m Q X
    ⟨F_cur, cv, lit, cbxs, ceq0, R, h1, h2, hs, hcb, h4, h5, hm, hQ⟩
  exact ⟨F_cur, cv, lit, cbxs, ceq0, R, h1, h2, hs, hcb, h4, h5, hm, hQ⟩

/-- `29`: `kissat_congruence_merge_condeq`. -/
theorem congMergeCondeq_legacy_le :
    Proof.Congruence.Spec.fullCongMergeCondeqM7Spec.Le
      Spec.Congruence.congMergeCondeqSpec := by
  rintro ⟨hp, cond, pn, nn, gl, gc, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, wk1, wk2, R, h3, hmaxA,
    rfl, hlen, hw0, hcv3, hcond, hgc, hpn, hnn, hwk1, hwk2, hpos, hneg, hseq, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hscr_len := hlen.scratch_ok.scratch_buf_len
  rw [fullMemNoWks3_eq_arrSet c s,
    ArrSet.carve [.scratch_buf] (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; decide)
      noWks3Tags_nodup (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, s.scratch.scratch_buf, wk1, wk2,
    ArrSet (toFullHdr c s) (noWks3Tags.filter (· ∉ [.scratch_buf])) (toArrVals s) ⋆
      c.pad ⋆ R,
    h3, hmaxA, hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hsc ▸ c.hscr,
    hcv.symm ▸ hcv3, hcv.symm ▸ hcond, hsc.symm ▸ hscr_len, hsc.symm ▸ hgc, hpn, hnn, hwk1, hwk2,
    hcv.symm ▸ hpos, hcv.symm ▸ hneg, hcv.symm ▸ congGateSeqOk_of_legacy hseq, ?_, ?_⟩
  · refine sep_cast hm ?_
    rw [arrSet_scratch_buf]; dsimp only [toArrVals]; ac_rfl
  · intro ret scr' m' hscrl hret hpre hseq' hm'
    let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
    have hno : ArrSet (toFullHdr c s') (noWks3Tags.filter (· ∉ [.scratch_buf])) (toArrVals s') =
        ArrSet (toFullHdr c s) (noWks3Tags.filter (· ∉ [.scratch_buf])) (toArrVals s) :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .scratch_buf := (List.mem_filter.mp ha).2 |> fun h => by
          simpa using h
        cases a <;> first | exact absurd rfl hne | rfl
    refine hQ ret scr' m' (hsc ▸ hscrl) hret hpre (hcv ▸ congGateSeqOk_to_legacy hseq') ?_
    rw [fullMemNoWks3_eq_arrSet c s',
      ArrSet.carve [.scratch_buf] (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; decide)
        noWks3Tags_nodup (by decide), hno]
    refine sep_cast hm' ?_
    rw [arrSet_scratch_buf]; dsimp only [toArrVals]; ac_rfl

/-- `30`: `kissat_congruence_extract_ites`. -/
theorem congExtractItes_legacy_le :
    Proof.Congruence.Spec.fullCongExtractIteAllM7Spec.Le
      Spec.Congruence.congExtractItesSpec := by
  rintro ⟨hp, gl, gc, tl, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, R, h3, hmaxA, rfl, hdv, hgl, hgc,
    hseq, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩ := hdv
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0]
  rw [fullMem_carve_arrSet c s congExtractItesArrs (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractItesArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    h3, hmaxA, denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congExtractItesArrs, hcw.arena,
    hcw.watches, cg_congValsSound_of_core hcw hcl_hdr, hcl_hdr, hdm, hgl,
    hsc.symm ▸ hgc, hcv.symm ▸ congGateSeqOk_of_legacy hseq, by simpa only [sep_assoc] using hm,
    ?_⟩
  intro ret wlen' wu' oom' vs' m' h' hb' hlens' hmws' hfl' hva' har' hret_ge hret_le hpre hseq' hm'
  let vs_m := arrOverlay congExtractItesArrs vs' (toArrVals s)
  let s' := (patchAll s vs_m).withHdr h'
  have hin : ∀ x ∈ congExtractItesArrs, (toArrVals s') x = vs' x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = vs' x
    rw [toArrVals_patchAll]; exact arrOverlay_mem hx
  have hout : ∀ x ∉ congExtractItesArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = (toArrVals s) x
    rw [toArrVals_patchAll]; exact arrOverlay_not_mem hx
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  obtain ⟨hlen', hcvs', hal_s', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet (patchAll s vs_m) hlen hcfg hb' hlens' rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl hin hout
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hcl_s' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero (patchAll s vs_m) hlen rfl hw0.cur_level_le hcl_hdr
  have har_s' : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
  have hwv_eq : (toArrVals s').watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
  have hws_eq : (toArrVals s').watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
  have hva_s' : (toArrVals s').values = vs'.values := hin .values (by decide)
  have har_eq : (toArrVals s').arena = (toArrVals s).arena := har_s'.trans har'
  have hva_eq : (toArrVals s').values = (toArrVals s).values := hva_s'.trans hva'
  have hlv_eq : (toArrVals s').level = (toArrVals s).level := hout .level (by decide)
  have hrs_eq : (toArrVals s').reason = (toArrVals s).reason := hout .reason (by decide)
  have htr_eq : (toArrVals s').trail = (toArrVals s).trail := hout .trail (by decide)
  have htp_eq : (toArrVals s').trail_pos = (toArrVals s).trail_pos := hout .trail_pos (by decide)
  have hft_eq : (toArrVals s').frame_trail = (toArrVals s).frame_trail :=
    hout .frame_trail (by decide)
  have hcw' : CoreWitnessInv F0 F_cur h' (toArrVals s') := by
    have har_c : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat
        (toArrVals s').arena := by
      rw [har_eq]; exact hcw.arena
    have hwt_c : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode (toArrVals s').arena (toArrVals s').watch_vec (toArrVals s').watch_stk := by
      rw [har_s', hwv_eq, hws_eq]; exact hmws'
    have hct_c : ClauseTrailOk F0 F_cur h' (toArrVals s') := by
      have hm9 := coreWitnessInv_to_clauseTrailOk hcw
      exact
        { ext_sound := hm9.ext_sound
          inconsistent_sound := hm9.inconsistent_sound
          cur_level_le := hm9.cur_level_le
          trail_lits_lt := htr_eq.symm ▸ hm9.trail_lits_lt
          trail_vars_nodup := htr_eq.symm ▸ hm9.trail_vars_nodup
          vals_domain := hva_eq.symm ▸ hm9.vals_domain
          vals_true_iff := hva_eq.symm ▸ htr_eq.symm ▸ hm9.vals_true_iff
          vals_false_iff := hva_eq.symm ▸ htr_eq.symm ▸ hm9.vals_false_iff
          lvl_le := hlv_eq.symm ▸ htr_eq.symm ▸ hm9.lvl_le
          dec_earliest := hlv_eq.symm ▸ hrs_eq.symm ▸ htr_eq.symm ▸ hm9.dec_earliest
          levels_inhabited := hlv_eq.symm ▸ htr_eq.symm ▸ hm9.levels_inhabited
          level0_sound := hlv_eq.symm ▸ htr_eq.symm ▸ hm9.level0_sound
          trail_pos_inv := htp_eq.symm ▸ htr_eq.symm ▸ hm9.trail_pos_inv
          level0_rsn_none := hlv_eq.symm ▸ hrs_eq.symm ▸ htr_eq.symm ▸ hm9.level0_rsn_none
          frame_trail_lt := hft_eq.symm ▸ hm9.frame_trail_lt
          frame_trail_mono := hft_eq.symm ▸ hm9.frame_trail_mono
          frame_trail_before_lt :=
            hft_eq.symm ▸ hlv_eq.symm ▸ htr_eq.symm ▸ hm9.frame_trail_before_lt }
    exact coreWitnessInv_of_clauseTrailOk_lvl0 hct_c hcl_hdr har_c hwt_c
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core_level0 hlen' hcl_s' (hhdr ▸ hcw')
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => ?_, fun l hl => ?_⟩
    · change ((toArrVals s') .mark)[v]?.getD 0#8 = 0#8
      rw [hout .mark (by decide)]; exact hlm.1 v hv
    · change ((toArrVals s') .lit_mark)[l]?.getD 0#8 = 0#8
      rw [hout .lit_mark (by decide)]; exact hlm.2 l hl
  have hnd_leg : FullArenaVarsNodup s' := by
    have ha_core : s'.core.arena = s.core.arena := har_eq
    have hal_eq : s'.core.arena_len = s.core.arena_len := hal_s'.trans hal
    refine arenaVarsNodup_to_legacy ?_
    rw [hal_eq, ha_core]; exact arenaVarsNodup_of_legacy hnd
  have hll_leg : FullLastLearnedWf s' :=
    fullLastLearnedWf_of_refs hlen hlen' hext (hout .last_learned (by decide)) (by
      rw [hhdr, har_eq]; rfl)
  have hext_len_eq : s'.scratch.extend_len = s.scratch.extend_len :=
    withHdr_extend_len_eq (patchAll s vs_m) rfl hext.2 rfl
  have hdv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm_leg, hnd_leg, ⟨hll_leg, hext_len_eq.symm ▸ hext.2⟩, hcl_s', hdm⟩
  exact hQ ret s' m' hdv' hcvs' rfl (hout .repr (by decide)) rfl
    (hout .tarjan_mark (by decide)) (hout .extend_stk (by decide)) hext_len_eq
    (hout .last_learned (by decide)) rfl rfl hret_ge hret_le
    (fun idx hi => by
      change ((toArrVals s') .scratch_buf)[idx]? = s.scratch.scratch_buf[idx]?
      rw [hin .scratch_buf (by decide)]; exact hpre idx hi)
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `31`: `kissat_congruence`. -/
theorem congDense_legacy_le :
    Proof.Congruence.Spec.fullCongruenceDenseSpec.Le Spec.Congruence.congDenseSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hd, hm, hQ⟩
  obtain ⟨F_cur, hdv⟩ := hd.exists_witness
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congAllArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congAllArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congAllArrs, congDenseCore_of_legacy hdv, hmv.symm ▸ hlm.2,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r F_cur' h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd'
    hrefs' hr huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congAllArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  exact hQ r _ m' hdv'.toDense hcvs' hfuel' hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-! ## 4. Row-Wise `SpecRowsLe` Refinement Table -/

/-- Row-wise refinement across all `32` `Proof.Congruence.Spec.specs` vs
`Spec.Congruence.specs`. -/
theorem congruence_specRowsLe :
    SpecRowsLe Proof.Congruence.Spec.specs Spec.Congruence.specs :=
  .cons (SpecEntryLe.of_same congFind_legacy_le) <|
  .cons (SpecEntryLe.of_same congMerge_legacy_le) <|
  .cons (SpecEntryLe.of_same congMarkTrail_legacy_le) <|
  .cons (SpecEntryLe.of_same congUnitFold_legacy_le) <|
  .cons (SpecEntryLe.of_same congEquivFold_legacy_le) <|
  .cons (SpecEntryLe.of_same congEmitXor_legacy_le) <|
  .cons (SpecEntryLe.of_same congHasClauseK_legacy_le) <|
  .cons (SpecEntryLe.of_same congEmitXor4_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractXorK_legacy_le) <|
  .cons (SpecEntryLe.of_same congTryXorIte_legacy_le) <|
  .cons (SpecEntryLe.of_same congCountBins_legacy_le) <|
  .cons (SpecEntryLe.of_same congMatchBinary_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractBinaries_legacy_le) <|
  .cons (SpecEntryLe.of_same congFindUnitsEquivs_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractAndClause_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractGates_legacy_le) <|
  .cons (SpecEntryLe.of_same congMatchAnd_legacy_le) <|
  .cons (SpecEntryLe.of_same congMatchXor_legacy_le) <|
  .cons (SpecEntryLe.of_same congEnqVar_legacy_le) <|
  .cons (SpecEntryLe.of_same congEvalGate_legacy_le) <|
  .cons (SpecEntryLe.of_same congWorklist_legacy_le) <|
  .cons (SpecEntryLe.of_same congSiftPairs_legacy_le) <|
  .cons (SpecEntryLe.of_same congSortPairs_legacy_le) <|
  .cons (SpecEntryLe.of_same congFwdSubsume_legacy_le) <|
  .cons (SpecEntryLe.of_same congU64Sift_legacy_le) <|
  .cons (SpecEntryLe.of_same congU64Sort_legacy_le) <|
  .cons (SpecEntryLe.of_same congBsearchU64_legacy_le) <|
  .cons (SpecEntryLe.of_same congCopyCondbin_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractCondeq_legacy_le) <|
  .cons (SpecEntryLe.of_same congMergeCondeq_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractItes_legacy_le) <|
  .cons (SpecEntryLe.of_same congDense_legacy_le) .nil

theorem congruence_cert :
    SegCert Proofs.Congruence.deps Src.Congruence.fns Spec.Congruence.specs :=
  Proofs.Congruence.cert

/-! ## 5. Single-Line `#print axioms` (`<= std3`) -/

#print axioms congruence_specs_length
#print axioms congruence_specs_sigs
#print axioms congFind_legacy_le
#print axioms congMerge_legacy_le
#print axioms congMarkTrail_legacy_le
#print axioms congUnitFold_legacy_le
#print axioms congEquivFold_legacy_le
#print axioms congEmitXor_legacy_le
#print axioms congHasClauseK_legacy_le
#print axioms congEmitXor4_legacy_le
#print axioms congExtractXorK_legacy_le
#print axioms congTryXorIte_legacy_le
#print axioms congCountBins_legacy_le
#print axioms congMatchBinary_legacy_le
#print axioms congExtractBinaries_legacy_le
#print axioms congFindUnitsEquivs_legacy_le
#print axioms congExtractAndClause_legacy_le
#print axioms congExtractGates_legacy_le
#print axioms congMatchAnd_legacy_le
#print axioms congMatchXor_legacy_le
#print axioms congEnqVar_legacy_le
#print axioms congEvalGate_legacy_le
#print axioms congWorklist_legacy_le
#print axioms congSiftPairs_legacy_le
#print axioms congSortPairs_legacy_le
#print axioms congFwdSubsume_legacy_le
#print axioms congU64Sift_legacy_le
#print axioms congU64Sort_legacy_le
#print axioms congBsearchU64_legacy_le
#print axioms congCopyCondbin_legacy_le
#print axioms congExtractCondeq_legacy_le
#print axioms congMergeCondeq_legacy_le
#print axioms congExtractItes_legacy_le
#print axioms congDense_legacy_le
#print axioms congruence_specRowsLe
#print axioms congruence_cert

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_mark_trail_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_unit_fold_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_equiv_fold_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_has_clause_k_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor4_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_xor_k_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_try_xor_ite_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_count_binaries_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_binary_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_binaries_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find_units_equivs_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_and_clause_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_gates_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_and_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_xor_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_enqueue_var_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_eval_gate_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_worklist_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_pairs_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sort_pairs_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_forward_subsume_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sift_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sort_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_bsearch_u64_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_copy_condbin_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_condeq_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge_condeq_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_ites_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.cert
#assert_std3 LeanQbeTest.T.KissatCongruenceSpecTest.congruence_specRowsLe

end LeanQbeTest.T.KissatCongruenceSpecTest
