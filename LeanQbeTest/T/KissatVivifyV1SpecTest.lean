/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Vivify
import LeanQbe.T.Examples.Kissat.Src.Vivify
import LeanQbe.T.Examples.Kissat.Proofs.VivifyV1
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_unreason
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_watch_rank
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_best_watch
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_mark_garbage
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_subsumes_binary
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_subsumes_clause
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_recompute_and_promote
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_best_implied
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_reestablish
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_instantiate_check
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sift_counts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_by_counts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_tier_match
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_clear_tier
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_collect
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_sift
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_schedule
import LeanQbe.T.Examples.Kissat.Proof.Vivify.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity, Legacy Entailment & Std3 Verification for `Vivify` V1 (`KissatVivifyV1SpecTest`)

Verifies:
1. Full `Spec.Vivify.specs` (`28` fns) table length and signature parity with `Src.Vivify.fns`.
2. `Proofs.VivifyV1.v1Specs` (`17` V1 leaves) signature parity and `SegCert`.
3. `LegacyBridge` / `LegacyBridgeArrSet` entailment (`oldSpec.Le newSpec`) across all `17` V1
   functions and row-wise `vivifyV1_specRowsLe : SpecRowsLe`.
4. Single-line `#print axioms` and `#assert_std3` (`<= std3`) on all `17` V1 `*_wp` proofs and
   hub theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatVivifyV1SpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity -/

theorem vivify_specs_length :
    Spec.Vivify.specs.length = Src.Vivify.fns.length := rfl

theorem vivify_specs_sigs :
    Spec.Vivify.specs.map SpecEntry.sig = Src.Vivify.fns.map Fn.sig := rfl

theorem vivifyV1_specs_sigs :
    Proofs.VivifyV1.v1Specs.map SpecEntry.sig = Proofs.VivifyV1.v1Fns.map Fn.sig :=
  Proofs.VivifyV1.specs_sigs

theorem vivifyV1_cert :
    SegCert Proofs.VivifyV1.deps Proofs.VivifyV1.v1Fns Proofs.VivifyV1.v1Specs :=
  Proofs.VivifyV1.cert

/-! ## 2. Pure Arena/Watch Projection Equalities & Shared Legacy Bridges -/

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

private theorem arenaWatchLargePairs_eq_legacy (wstk : List (BitVec 32)) :
    ∀ rem p,
      Spec.Arena.arenaWatchLargePairs wstk p rem = Proof.Spec.watchLargePairs wstk p rem
  | 0, _ => rfl
  | rem + 1, p => by
    unfold Spec.Arena.arenaWatchLargePairs Proof.Spec.watchLargePairs
    split
    · cases rem with
      | zero => rfl
      | succ rem' => dsimp only; rw [arenaWatchLargePairs_eq_legacy wstk rem' (p + 2)]
    · exact arenaWatchLargePairs_eq_legacy wstk rem (p + 1)

private theorem arenaClauseLits_eq_legacy (k : FullCoreState) (r : Nat) :
    arenaClauseLits k.arena r = fullArenaClauseLitsCore k r := rfl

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
  refine
    { max_vars_lt := hmv ▸ c.hmaxv, arena_cap_lt := hac ▸ c.harena, wcap_lt := hwc ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le }

private theorem vivCapBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    VivCapBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, hrc, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hdc : (toFullHdr c s).delayed_cap.toNat = c.delayed_cap := by
    have := c.hdel; unfold dimacsBound at this; dsimp only [toFullHdr]
    exact ofNat64_toNat_of_lt (by omega)
  exact ⟨hrc ▸ c.hred, hsc ▸ c.hscr, hdc ▸ c.hdel⟩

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
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k) ▸ h5) ih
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
  | occ h1 h2 h3 h4 h5 h6 _ ih => exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k) ▸ h6) ih

private theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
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

private theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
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

private theorem watchSliceOk_congr_refs {F_cur : List (List Nat)} {cv al : Nat}
    {ar ar' wstk : List (BitVec 32)} (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    {lit p rem : Nat} (h : Spec.Dense.WatchSliceOk F_cur cv al ar wstk lit p rem) :
    Spec.Dense.WatchSliceOk F_cur cv al ar' wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs ▸ h5) ih

private theorem denseWatchSliceOk_congr_refs {F_cur : List (List Nat)} {cv al : Nat}
    {ar ar' wstk : List (BitVec 32)} (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    {lit p rem : Nat} (h : Spec.Dense.DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    Spec.Dense.DenseWatchSliceOk F_cur cv al ar' wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih => exact .occ h1 h2 h3 h4 h5 (hrefs ▸ h6) ih

private theorem modeWatchesInv_congr_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    (h : Spec.Dense.ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    Spec.Dense.ModeWatchesInv F_cur cv al wl dm ar' wvec wstk := by
  by_cases hc : dm = 0#64
  · simp only [Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨h.layout, fun l hl => watchSliceOk_congr_refs hrefs (h.slices l hl)⟩
  · simp only [Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨h.layout, fun l hl => denseWatchSliceOk_congr_refs hrefs (h.slices l hl)⟩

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
      srch_ok := fun r hr hng => by
        dsimp only [toArrVals] at hr
        rw [hal, arenaClauseRefs_eq_legacy] at hr
        exact hw.bcp_ok.srch_ok r hr hng }

private theorem denseWatchLargeOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hbcp : FullBcpInv s.core) :
    DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  intro hdm l hl
  have hw0 := hbcp.watch_ok hdm l (hcv ▸ hl)
  simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
    fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy,
    Arena.arenaWatchLargePairsOk, WatchLargePairsOk, hal, hcv, arenaClauseRefs_eq_legacy,
    fullArenaClauseGarbCore, fullArenaHdrCore, arenaClauseGarb, arenaHdr,
    show (toFullHdr c s).oom = s.core.oom from rfl] using hw0

private theorem watchLargePairsOk_of_dense {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hdw : DenseWatchLargeOk (toFullHdr c s) (toArrVals s)) :
    s.core.dense_mode = 0#64 → ∀ l < 2 * s.core.cur_vars,
      WatchLargePairsOk s.core l
        (watchLargePairs s.core.wstk (fullWatchOffCore s.core l) (fullWatchSizeCore s.core l)) := by
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  intro hdm l hl
  have hw0 := hdw hdm l (hcv.symm ▸ hl)
  simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
    fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy,
    Arena.arenaWatchLargePairsOk, WatchLargePairsOk, hal, hcv, arenaClauseRefs_eq_legacy,
    fullArenaClauseGarbCore, fullArenaHdrCore, arenaClauseGarb, arenaHdr,
    show (toFullHdr c s).oom = s.core.oom from rfl] using hw0

private theorem fullWitnessInv_of_core {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd : ∀ L, 1 ≤ L → L ≤ s'.core.cur_level →
      (s'.core.frame_dec[L]?.getD 0#32).toNat < 2 * s'.core.cur_vars)
    (hbcp : FullBcpInv s'.core)
    (hw : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s' hlen'
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by
        have ha := hw.arena; rw [hcv, hal] at ha; exact arenaClausesInv_to_legacy ha
      watches := by
        have hw' := hw.watches; rw [hcv, hal, hwl] at hw'; exact modeWatchesInv_to_legacy hw'
      bcp_ok := hbcp
      cur_level_le := by have h := hw.cur_level_le; rwa [hcl, hte] at h
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rwa [hte, hcl] at h
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := fun L h1 h2 => by
        obtain ⟨i, hi, hlv⟩ := hw.levels_inhabited L h1 (hcl ▸ h2)
        exact ⟨i, hte ▸ hi, hlv⟩
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rwa [hcl, hte] at h
      frame_trail_mono := by have h := hw.frame_trail_mono; rwa [hcl] at h
      frame_trail_before_lt := fun L h1 h2 => by
        exact hw.frame_trail_before_lt L h1 (hcl ▸ h2)
      frame_dec_lt := hfd
      reason_inv := fun idx hidx => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx)
        dsimp only [toArrVals] at hrs
        rw [hcv, hal, arenaClauseRefs_eq_legacy] at hrs
        exact hrs
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte.symm ▸ hidx) }

private def patchAllArrVals (s : FullState) (vs : ArrVals) : FullState :=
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

private theorem toArrVals_patchAllArrVals (s : FullState) (vs : ArrVals) :
    toArrVals (patchAllArrVals s vs) = vs := by cases vs; rfl
private theorem patchAllArrVals_toArrVals (s : FullState) :
    patchAllArrVals s (toArrVals s) = s := by rcases s with ⟨c0, sc0⟩; cases c0; cases sc0; rfl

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

private theorem lengthsOk_of_vivArrSet {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hcfg : (toFullHdr c s).CfgEq h')
    (hcv_eq : h'.cur_vars = (toFullHdr c s).cur_vars)
    (htl_eq : h'.tmp_len = (toFullHdr c s).tmp_len)
    (hmc_eq : h'.min_clr_len = (toFullHdr c s).min_clr_len)
    (hal_le : h'.arena_len.toNat ≤ h'.arena_cap.toNat)
    (hwl_le : h'.wlen.toNat ≤ h'.wcap.toNat)
    (hte_le : h'.trail_end.toNat ≤ h'.cur_vars.toNat)
    (hpr_le : h'.propagated.toNat ≤ h'.trail_end.toNat)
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
    (s0.withHdr h').core.propagated = h'.propagated.toNat := by
  let s' := s0.withHdr h'
  obtain ⟨_, hac, hwc, _, _, hcv_eq0, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmx := c.hmaxv; have har := c.harena; have hwc_lt := c.hwcap
  unfold dimacsBound at hmx har hwc_lt
  have hal_s : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
  have hwl_s : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
  have hte_s : s.core.trail_end < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  have hpr_s : s.core.propagated < 2 ^ 64 := by
    have := hlen.core_ok.propagated_le; omega
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', withHdr_core_cur_vars, hcur, hcv_eq]; dsimp only [toFullHdr]; simp
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', withHdr_core_tmp_len, htl0, htl_eq]; dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', withHdr_core_min_clr_len, hmc0, hmc_eq]; dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', withHdr_core_arena_len, hal0]; exact keep_nat_eq hal_s h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', withHdr_core_wlen, hwl0]; exact keep_nat_eq hwl_s h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', withHdr_core_trail_end, hte0]; exact keep_nat_eq hte_s h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', withHdr_core_propagated, hpr0]; exact keep_nat_eq hpr_s h'.propagated
  have hcv_nat : h'.cur_vars.toNat = s.core.cur_vars := by rw [hcv_eq, hcv_eq0]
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
      (by rw [hcv']; exact Nat.le_refl _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal', ← hac_nat]; exact hal_le)
      (by rw [hwl', ← hwc_nat]; exact hwl_le)
      (by rw [hte', hcv', ← hcv_nat]; exact hte_le)
      (by rw [hpr', hte']; exact hpr_le)
      (by rw [htl']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  exact ⟨hok, hcv', hal', hwl', hte', hpr'⟩

private theorem withHdr_cur_level_eq {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} (hlen : s.LengthsOk c) (hcl_le : s.core.cur_level ≤ s.core.trail_end)
    (hcl0_s : s0.core.cur_level = s.core.cur_level) :
    (s0.withHdr h').core.cur_level = h'.cur_level.toNat := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  simp only [withHdr_core_cur_level, hcl0_s]
  exact keep_nat_eq hcl_lt h'.cur_level

private theorem fullExtScratchOk_withHdr {c : FullCfg} {s s0 : FullState} {h' : FullHdr}
    (hll : (s0.withHdr h').scratch.last_learned = s.scratch.last_learned)
    (hrefs : fullArenaClauseRefs (s0.withHdr h') = fullArenaClauseRefs s)
    (he0 : s0.scratch.extend_len = s.scratch.extend_len)
    (he_eq : h'.extend_len = (toFullHdr c s).extend_len)
    (hwf : FullExtScratchOk c s) : FullExtScratchOk c (s0.withHdr h') := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have h0 := hwf.1 i hi
    dsimp only at h0 ⊢
    change (s0.withHdr h').scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      ((s0.withHdr h').scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈
        fullArenaClauseRefs (s0.withHdr h')
    rwa [hll, hrefs]
  · simp only [withHdr_scratch_extend_len, he0, he_eq]
    dsimp only [toFullHdr]; simp only [↓reduceIte]; exact hwf.2

private theorem fullBcpInv_of_sameWatchPres {c : FullCfg} {F_cur : List (List Nat)}
    {k k' : FullCoreState}
    (hbcp : FullBcpInv k) (ha : FullArenaClausesInv c F_cur k)
    (ha' : FullArenaClausesInv c F_cur k')
    (hal_k : k.arena_len ≤ k.arena.length) (hal_k' : k'.arena_len ≤ k'.arena.length)
    (hcv : k'.cur_vars = k.cur_vars) (hdm : k'.dense_mode = k.dense_mode)
    (hoom : k'.oom = k.oom) (hwv : k'.wvec = k.wvec) (hws : k'.wstk = k.wstk)
    (hrefs : fullArenaClauseRefsCore k' = fullArenaClauseRefsCore k)
    (hpres : ∀ r ∈ fullArenaClauseRefsCore k,
      fullArenaClauseGarbCore k' r = fullArenaClauseGarbCore k r ∧
      fullArenaClauseSizeCore k' r = fullArenaClauseSizeCore k r ∧
      k'.arena[r + 1]?.getD 0#32 = k.arena[r + 1]?.getD 0#32 ∧
      fullArenaClauseLitsCore k' r = fullArenaClauseLitsCore k r) :
    FullBcpInv k' :=
  { srch_ok := fun r hr hng => by
      rw [hrefs] at hr
      obtain ⟨hg, hs, h1, _⟩ := hpres r hr
      rw [hg] at hng; rw [hs, h1]; exact hbcp.srch_ok r hr hng
    watch_ok := fun hdm' l hl => by
      have h0 := hbcp.watch_ok (hdm ▸ hdm') l (hcv ▸ hl)
      refine ⟨by simpa only [fullWatchOffCore, fullWatchSizeCore, hwv, hws] using h0.1,
        fun pr hmem => ?_⟩
      have hmem0 : pr ∈ watchLargePairs k.wstk (fullWatchOffCore k l) (fullWatchSizeCore k l) := by
        simpa only [fullWatchOffCore, fullWatchSizeCore, hwv, hws] using hmem
      have hp := h0.2 pr hmem0
      refine ⟨hcv ▸ hp.1, hrefs ▸ hp.2.1, fun hoom' hng => ?_⟩
      obtain ⟨hg, hs, _, hlits⟩ := hpres pr.2.toNat hp.2.1
      rw [hg] at hng
      have h32 := hp.2.2 (hoom ▸ hoom') hng
      have hwf := ha.refs_wf pr.2.toNat hp.2.1
      have hwf' := ha'.refs_wf pr.2.toNat (hrefs ▸ hp.2.1)
      have hsz3 : 3 ≤ fullArenaClauseSizeCore k pr.2.toNat := hwf.2.1
      have hget : ∀ i < 2, (k'.arena[pr.2.toNat + 3 + i]?.getD 0#32).toNat =
          (k.arena[pr.2.toNat + 3 + i]?.getD 0#32).toNat := fun i hi => by
        have hlen_k : pr.2.toNat + 3 + i < k.arena.length :=
          Nat.lt_of_lt_of_le (by omega) (Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 hal_k))
        have hlen_k' : pr.2.toNat + 3 + i < k'.arena.length := by
          have hwf1 := hwf'.2.2.1; rw [hs] at hwf1
          exact Nat.lt_of_lt_of_le (by omega)
            (Nat.le_trans hwf1 (Nat.le_trans hwf'.2.2.2.1 hal_k'))
        have hi_sz : i < fullArenaClauseSizeCore k pr.2.toNat := by omega
        have hi_sz' : i < fullArenaClauseSizeCore k' pr.2.toNat := by rw [hs]; exact hi_sz
        have hcong := congrArg (·[i]?) hlits
        unfold fullArenaClauseLitsCore at hcong
        rw [List.getElem?_map, List.getElem?_take_of_lt hi_sz', List.getElem?_drop,
          List.getElem?_map, List.getElem?_take_of_lt hi_sz, List.getElem?_drop,
          List.getElem?_eq_getElem hlen_k', List.getElem?_eq_getElem hlen_k] at hcong
        simp only [Option.map_some, Option.some.injEq] at hcong
        rw [List.getElem?_eq_getElem hlen_k', List.getElem?_eq_getElem hlen_k,
          Option.getD_some, Option.getD_some]
        exact hcong
      have he0 := hget 0 (by omega)
      have he1 := hget 1 (by omega)
      simp only [Nat.add_zero] at he0
      simp only [show pr.2.toNat + 3 + 1 = pr.2.toNat + 4 by omega] at he1
      rwa [he0, he1] }

private theorem fullWitnessInv_congr_arena_perm {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k k' : FullCoreState}
    (hw : FullWitnessInv c F0 F_cur k)
    (har : FullArenaClausesInv c F_cur k') (hwat : Proof.Spec.ModeWatchesInv F_cur k')
    (hbcp : FullBcpInv k')
    (hcv : k'.cur_vars = k.cur_vars) (hcl : k'.cur_level = k.cur_level)
    (hte : k'.trail_end = k.trail_end) (hinc : k'.inconsistent = k.inconsistent)
    (hva : k'.vals = k.vals) (hlv : k'.lvl = k.lvl) (hrs : k'.rsns = k.rsns)
    (htr : k'.trl = k.trl) (htp : k'.trail_pos = k.trail_pos)
    (hft : k'.frame_trail = k.frame_trail) (hfd : k'.frame_dec = k.frame_dec)
    (hrefs : fullArenaClauseRefsCore k' = fullArenaClauseRefsCore k)
    (hgarb : ∀ r ∈ fullArenaClauseRefsCore k,
      arenaClauseGarb k'.arena r = arenaClauseGarb k.arena r)
    (hperm : ∀ r ∈ fullArenaClauseRefsCore k,
      (arenaClauseLits k'.arena r).Perm (arenaClauseLits k.arena r)) :
    FullWitnessInv c F0 F_cur k' :=
  { arena := har, watches := hwat, bcp_ok := hbcp
    ext_sound := hcv.symm ▸ hw.ext_sound, inconsistent_sound := hinc.symm ▸ hw.inconsistent_sound
    cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
    trail_lits_lt := by rw [hte, hcv, htr]; exact hw.trail_lits_lt
    trail_vars_nodup := by rw [hte, htr]; exact hw.trail_vars_nodup
    vals_domain := by rw [hcv, hva]; exact hw.vals_domain
    vals_true_iff := by rw [hcv, hte, hva, htr]; exact hw.vals_true_iff
    vals_false_iff := by rw [hcv, hte, hva, htr]; exact hw.vals_false_iff
    lvl_le := by rw [hte, hcl, hlv, htr]; exact hw.lvl_le
    dec_earliest := by rw [hte, hlv, hrs, htr]; exact hw.dec_earliest
    levels_inhabited := by rw [hte, hcl, hlv, htr]; exact hw.levels_inhabited
    level0_sound := by rw [hte, hlv, htr]; exact hw.level0_sound
    trail_pos_inv := by rw [hte, htp, htr]; exact hw.trail_pos_inv
    level0_rsn_none := by rw [hte, hlv, hrs, htr]; exact hw.level0_rsn_none
    frame_trail_lt := by rw [hcl, hte, hft]; exact hw.frame_trail_lt
    frame_trail_mono := by rw [hcl, hft]; exact hw.frame_trail_mono
    frame_trail_before_lt := by rw [hcl, hlv, htr, hft]; exact hw.frame_trail_before_lt
    frame_dec_lt := by rw [hcl, hcv, hfd]; exact hw.frame_dec_lt
    reason_inv := fun idx hidx hne => by
      rw [hte] at hidx; rw [htr, hrs] at hne ⊢
      have h0 := hw.reason_inv idx hidx hne; dsimp only at h0 ⊢; rw [hlv]
      split at h0 <;> split
      · rwa [hcv]
      · contradiction
      · contradiction
      · refine ⟨hrefs.symm ▸ h0.1, ?_, fun q hq => ?_⟩
        · change arenaClauseGarb k'.arena _ = false; rw [hgarb _ h0.1]; exact h0.2.1
        · change q ∈ arenaClauseLits k'.arena _ at hq
          exact h0.2.2 q ((hperm _ h0.1).mem_iff.mp hq)
    reason_lit_mem := fun idx hidx hne hmask => by
      rw [hte] at hidx; rw [htr, hrs] at hne hmask ⊢
      have h0 := hw.reason_inv idx hidx hne; dsimp only at h0; simp only [hmask] at h0
      change _ ∈ arenaClauseLits k'.arena _; rw [(hperm _ h0.1).mem_iff]
      exact hw.reason_lit_mem idx hidx hne hmask }

private theorem fullSparseCommon_of_sameArena {c : FullCfg} {s s0 : FullState} {h' : FullHdr}
    (hal_eq : (s0.withHdr h').core.arena_len = s.core.arena_len)
    (har_eq : (s0.withHdr h').core.arena = s.core.arena)
    (hmrk : (s0.withHdr h').core.mrk = s.core.mrk)
    (hlm_eq : (s0.withHdr h').core.lit_mark = s.core.lit_mark)
    (hll : (s0.withHdr h').scratch.last_learned = s.scratch.last_learned)
    (he0 : s0.scratch.extend_len = s.scratch.extend_len)
    (he_eq : h'.extend_len = (toFullHdr c s).extend_len)
    (hlm : FullLitMarksClear c s) (hnd : FullArenaVarsNodup s) (hext : FullExtScratchOk c s) :
    fullArenaClauseRefs (s0.withHdr h') = fullArenaClauseRefs s ∧
    FullLitMarksClear c (s0.withHdr h') ∧ FullArenaVarsNodup (s0.withHdr h') ∧
    FullExtScratchOk c (s0.withHdr h') := by
  have hrefs : fullArenaClauseRefs (s0.withHdr h') = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore (s0.withHdr h').core = fullArenaClauseRefsCore s.core
    unfold fullArenaClauseRefsCore; rw [har_eq, hal_eq]
  refine ⟨hrefs,
    ⟨fun v hv => by rw [hmrk]; exact hlm.1 v hv, fun l hl => by rw [hlm_eq]; exact hlm.2 l hl⟩,
    fun r hr hng => ?_, fullExtScratchOk_withHdr hll hrefs he0 he_eq hext⟩
  rw [hrefs] at hr
  have hlits_eq : fullArenaClauseLits (s0.withHdr h') r = fullArenaClauseLits s r := by
    change fullArenaClauseLitsCore (s0.withHdr h').core r = fullArenaClauseLitsCore s.core r
    unfold fullArenaClauseLitsCore fullArenaClauseSizeCore; rw [har_eq]
  rw [hlits_eq]
  exact hnd r hr (by
    change fullArenaClauseGarbCore s.core r = false
    change fullArenaClauseGarbCore (s0.withHdr h').core r = false at hng
    unfold fullArenaClauseGarbCore fullArenaHdrCore at hng ⊢; rwa [← har_eq])

private theorem fullLastLearnedWf_eq {s s' : FullState}
    (hll : s'.scratch.last_learned = s.scratch.last_learned)
    (hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s)
    (hwf : FullLastLearnedWf s) : FullLastLearnedWf s' := fun i hi => by
  have h0 := hwf i hi
  dsimp only at h0 ⊢
  change s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
    (s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
  rwa [hll, hrefs]

/-! ## 3. All `17` V1 `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `[0]`: `kissat_vivify_unreason` (`13`-array `ArrSet` entailment). -/
theorem vivUnreason_legacy_le :
    Proof.Vivify.Spec.fullVivUnreasonM6Spec.Le Spec.Vivify.vivUnreasonSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm_nz⟩ := hinv
  obtain ⟨hmv, hac, hwc, _, _, hcv, hal, hwl, hte, hpr⟩ := hdr_toNat_eqs c s hlen
  have hcl_nat := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hcore := coreWitnessInv_of_legacy hlen hw0
  have hlens := arrLensOk_of_legacy hlen vivUnreasonArrs
  have hte_len : (toFullHdr c s).trail_end.toNat ≤ (toArrVals s).trail.length := by
    rw [hte]; change s.core.trail_end ≤ s.core.trl.length; rw [hlen.core_ok.trl_len]
    exact Nat.le_trans hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le
  rw [fullMem_carve_arrSet c s vivUnreasonArrs vivUnreasonArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivUnreasonArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hte, hcv]; exact hlen.core_ok.trail_end_le,
    by rw [hcl_nat, hte]; exact hw0.cur_level_le,
    hlens, Proofs.Vivify.coreWitnessInv_toBacktrackTrailInv hcore hte_len,
    Proofs.Vivify.coreWitnessInv_toLevel0RsnNone hcore,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro h' vs' m' hmp hlens' hnar hcl_le hcl0 hftr_eq hout hdisj hm'
  let s0 := patchAllArrVals s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ vivUnreasonArrs, (toArrVals s') a = vs' a := fun _ _ => rfl
  have hout' : ∀ a ∉ vivUnreasonArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    simp only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals]; exact hout a ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hmp.cfg
  have hte_le' : h'.trail_end.toNat ≤ h'.cur_vars.toNat := by
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨_, _, hbt, _⟩
    · rw [hte, hcv]; exact hlen.core_ok.trail_end_le
    · have := hbt.2.2.2.2.2.2.2.2.2.1; rw [hte] at this; rw [hmp.cur_vars, hcv]
      exact Nat.le_trans this hlen.core_ok.trail_end_le
  have hpr_le' : h'.propagated.toNat ≤ h'.trail_end.toNat := by
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨_, _, hbt, _⟩
    · rw [hte, hpr]; exact hlen.core_ok.propagated_le
    · exact hbt.2.2.2.2.2.2.2.2.2.2.1
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap := congrArg FullHdrCfg.arena_cap hmp.cfg
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hmp.cfg
  have hal_le' : h'.arena_len.toNat ≤ h'.arena_cap.toNat := by
    rw [hac_eq, hac, hmp.arena_len, hal]; exact hlen.core_ok.arena_len_le
  have hwl_le' : h'.wlen.toNat ≤ h'.wcap.toNat := by
    rw [hwc_eq, hwc, hmp.wlen, hwl]; exact hlen.core_ok.wlen_le
  obtain ⟨hlen', hcv', hal', _, _, _⟩ :=
    lengthsOk_of_vivArrSet s0 hlen hmp.cfg hmp.cur_vars hmp.tmp_len hmp.min_clr_len
      hal_le' hwl_le' hte_le' hpr_le' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout'
  have hcl' : s'.core.cur_level = h'.cur_level.toNat :=
    withHdr_cur_level_eq s0 hlen hw0.cur_level_le rfl
  have hcore' : CoreWitnessInv F0 F_cur h' vs' := by
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨hcl_zero, hpos, hbt, _⟩
    · exact hcore
    · exact Proofs.Vivify.coreWitnessInv_of_backtrack (target_lvl := 0#64) hcore hte_len hpos
        hmp.cur_vars hmp.arena_len hmp.wlen hmp.dense_mode hmp.inconsistent hcl_zero
        (hout .arena (by decide)) (hout .watch_vec (by decide)) (hout .watch_stk (by decide))
        hftr_eq hbt
  have hcore_s' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') := by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals, hhdr] using hcore'
  have har_eq : s'.core.arena = s.core.arena := hout' .arena (by decide)
  have hal_eq : s'.core.arena_len = s.core.arena_len := by rw [hal', hmp.arena_len, hal]
  have hoom_eq : s'.core.oom = s.core.oom := by
    change (toFullHdr c s').oom = (toFullHdr c s).oom; rw [hhdr, hmp.oom]
  have hdm_eq : s'.core.dense_mode = s.core.dense_mode := by
    change (toFullHdr c s').dense_mode = (toFullHdr c s).dense_mode; rw [hhdr, hmp.dense_mode]
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core hlen' (by rw [hhdr, hcl']) (fun L h1 h2 => by
      have hfd := hw0.frame_dec_lt L h1 (by omega)
      have hm_fd : s'.core.frame_dec = s.core.frame_dec := hout' .frame_dec (by decide)
      rwa [hm_fd, hcv'])
      (hw0.bcp_ok.with_eq hcv' hdm_eq har_eq hal_eq
        (hout' .watch_vec (by decide)) (hout' .watch_stk (by decide))
        (fun _ ho => hoom_eq ▸ ho))
      hcore_s'
  obtain ⟨_, hlm', hnd', hext'⟩ := fullSparseCommon_of_sameArena hal_eq har_eq
    (hout' .mark (by decide)) (hout' .lit_mark (by decide)) (hout' .last_learned (by decide))
    rfl hmp.extend_len hlm hnd hext_ok
  have hinv' : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm', hnd', hext',
     by change h'.dense_mode = 0#64; rw [hmp.dense_mode]; exact hdm_nz⟩
  have hnar' : Proof.Vivify.Spec.NonActiveReason s'.core cref.toNat := fun idx hidx hne hmask => by
    have hidx' : idx < h'.trail_end.toNat := by
      have hte_lt : s.core.trail_end < 2 ^ 64 := by
        have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le
        have := c.hmaxv; unfold dimacsBound at this; omega
      change idx < (s0.withHdr h').core.trail_end at hidx
      rw [withHdr_core_trail_end] at hidx
      rwa [← keep_nat_eq hte_lt h'.trail_end]
    exact hnar idx hidx' hne hmask
  refine hQ s' m' hinv' hnar' hcv' har_eq hal_eq
    (by simp only [s', withHdr_core_probing, hmp.probing]; rfl)
    (by simp only [s', withHdr_core_fuel, hmp.fuel]; rfl)
    (hout' .tmp_lits (by decide)) (hout' .work_stk2 (by decide))
    (hout' .red_refs (by decide)) (hout' .tarjan_reach (by decide))
    (by rw [hcl']; exact hcl_nat ▸ hcl_le)
    (fun h0 => by
      have h0bv : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [h0]
      obtain ⟨rfl, rfl⟩ := hcl0 h0bv
      simp only [s', s0, patchAllArrVals_toArrVals, withHdr_toFullHdr])
    hoom_eq
    (close_fullMem_arrSet vivUnreasonArrs_nodup hhdr hmp.cfg hin hout' hm')

/-- `[1]`: `kissat_vivify_watch_rank` (`2`-array read-only entailment). -/
theorem vivWatchRank_legacy_le :
    Proof.Vivify.Spec.fullVivWatchRankM6Spec.Le Spec.Vivify.vivWatchRankSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlit, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivWatchRankArrs vivWatchRankArrs_nodup] at hm
  exact ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivWatchRankArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    hcv ▸ hlit, arrLensOk_of_legacy hlen vivWatchRankArrs,
    by simpa only [sep_assoc] using hm, hQ⟩

/-- `[2]`: `kissat_vivify_best_watch` (`3`-array entailment). -/
theorem vivBestWatch_legacy_le :
    Proof.Vivify.Spec.fullVivBestWatchM6Spec.Le Spec.Vivify.vivBestWatchSpec := by
  rintro ⟨hp, olen, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hole, hws, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivBestWatchArrs vivBestWatchArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivBestWatchArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hmv ▸ hole,
    arrLensOk_of_legacy hlen vivBestWatchArrs, hcv ▸ hws,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ws2' m' hlen_ws hperm hm'
  let s' : FullState := { s with scratch := { s.scratch with work_stk2 := ws2' } }
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hin : ∀ a ∈ vivBestWatchArrs,
      (toArrVals s') a = ({ toArrVals s with work_stk2 := ws2' } : ArrVals) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ vivBestWatchArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  exact hQ ws2' m' (hmv ▸ hlen_ws) hperm
    (close_fullMem_arrSet vivBestWatchArrs_nodup hhdr rfl hin hout hm')

/-- `[5]`: `kissat_vivify_mark_garbage` (`16`-array `ArrSet` entailment). -/
theorem vivMarkGarb_legacy_le :
    Proof.Vivify.Spec.fullVivMarkGarbM6Spec.Le Spec.Vivify.vivMarkGarbSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, href, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm_nz⟩ := hinv
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_nat := hdr_cur_level_toNat hlen hw0.cur_level_le
  rw [fullMem_carve_arrSet c s vivMarkGarbArrs vivMarkGarbArrs_nodup] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivMarkGarbArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen vivMarkGarbArrs,
    coreWitnessInv_of_legacy hlen hw0, hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    by dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact href,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro h' vs' m' hmp hb' hlens' hcore' hnd' hcl_le hrefs' hwat' hout hm'
  let s0 := patchAllArrVals s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ vivMarkGarbArrs, (toArrVals s') a = vs' a := fun _ _ => rfl
  have hout' : ∀ a ∉ vivMarkGarbArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    simp only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals]; exact hout a ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hmp.cfg
  obtain ⟨hlen', hcv', hal', _, _, _⟩ :=
    lengthsOk_of_vivArrSet s0 hlen hmp.cfg hmp.cur_vars hmp.tmp_len hmp.min_clr_len
      hb'.arena_len_le hb'.wlen_le hb'.trail_end_le hb'.propagated_le hlens'
      rfl rfl rfl rfl rfl rfl rfl hin hout'
  have hcl' : s'.core.cur_level = h'.cur_level.toNat :=
    withHdr_cur_level_eq s0 hlen hw0.cur_level_le rfl
  have hcore_s' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') := by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals, hhdr] using hcore'
  have hdw' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    have h1 := hwat' (denseWatchLargeOk_of_legacy hlen hw0.bcp_ok)
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals, hhdr] using h1
  have hal_s' := (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.1
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core hlen' (by rw [hhdr, hcl']) (fun L h1 h2 => by
      have hfd := hw0.frame_dec_lt L h1 (by omega)
      have hm_fd : s'.core.frame_dec = s.core.frame_dec := hout' .frame_dec (by decide)
      rwa [hm_fd, hcv'])
      ⟨fun r hr hng => by
        rw [← arenaClauseRefs_eq_legacy, ← hal_s'] at hr
        exact hcore_s'.srch_ok r hr hng,
       watchLargePairsOk_of_dense hlen' hdw'⟩
      hcore_s'
  have hal_eq : s'.core.arena_len = s.core.arena_len := by
    rw [hal', hmp.arena_len, hal]
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, hal_eq]
    have har'_eq : s'.core.arena = vs'.arena := rfl
    have hrefs'' := hrefs'; dsimp only [toArrVals] at hrefs''
    rw [har'_eq]; rw [hmp.arena_len, hal] at hrefs''; exact hrefs''
  have hmrk_eq : s'.core.mrk = s.core.mrk := hout' .mark (by decide)
  have hlm_eq : s'.core.lit_mark = s.core.lit_mark := hout' .lit_mark (by decide)
  have hlm' : FullLitMarksClear c s' :=
    ⟨fun v hv => by rw [hmrk_eq]; exact hlm.1 v hv,
     fun l hl => by rw [hlm_eq]; exact hlm.2 l hl⟩
  have hnd_leg : FullArenaVarsNodup s' :=
    arenaVarsNodup_to_legacy (hal'.symm ▸ hnd')
  have hext' : FullExtScratchOk c s' :=
    fullExtScratchOk_withHdr (hout' .last_learned (by decide)) hrefs_leg rfl hmp.extend_len
      hext_ok
  have hinv' : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm', hnd_leg, hext',
     by change h'.dense_mode = 0#64; rw [hmp.dense_mode]; exact hdm_nz⟩
  refine hQ s' m' hinv' hcv' hal_eq
    (by simp only [s', withHdr_core_probing, hmp.probing]; rfl)
    (by simp only [s', withHdr_core_fuel, hmp.fuel]; rfl)
    hrefs_leg (hout' .red_refs (by decide)) (hout' .tarjan_reach (by decide))
    (by rw [hcl']; exact hcl_nat ▸ hcl_le)
    (close_fullMem_arrSet vivMarkGarbArrs_nodup hhdr hmp.cfg hin hout' hm')

/-- `[6]`: `kissat_vivify_subsumes_binary` (`3`-array read-only entailment). -/
theorem vivSubsumesBin_legacy_le :
    Proof.Vivify.Spec.fullVivSubsumesBinM6Spec.Le Spec.Vivify.vivSubsumesBinSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, ha, hb, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivSubsumesBinArrs vivSubsumesBinArrs_nodup] at hm
  exact ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivSubsumesBinArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    hcv ▸ ha, hcv ▸ hb, arrLensOk_of_legacy hlen vivSubsumesBinArrs,
    hcv ▸ hw0.vals_domain, by simpa only [sep_assoc] using hm,
    fun ok hok => hQ ok (by dsimp only [toArrVals] at hok; simpa only [hcv] using hok)⟩

/-- `[7]`: `kissat_vivify_subsumes_clause` (`4`-array read-only entailment). -/
theorem vivSubsumesCl_legacy_le :
    Proof.Vivify.Spec.fullVivSubsumesClM6Spec.Le Spec.Vivify.vivSubsumesClSpec := by
  rintro ⟨hp, rcr, sz, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, href, hng, hm, hQ⟩
  obtain ⟨hmv, hac, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivSubsumesClArrs vivSubsumesClArrs_nodup] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivSubsumesClArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hac ▸ c.harena, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hal, hac]; exact hlen.core_ok.arena_len_le,
    arrLensOk_of_legacy hlen vivSubsumesClArrs,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw0.arena,
    hcv ▸ hw0.vals_domain,
    by dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact href,
    hng, by simpa only [sep_assoc] using hm, ?_⟩
  intro ok hok
  exact hQ ok fun hokt l hl => by
    change l ∈ arenaClauseLits s.core.arena rcr.toNat at hl
    have := hok hokt l hl; dsimp only [toArrVals] at this; rwa [hcv] at this

/-- `[8]`: `kissat_recompute_and_promote` (`4`-array entailment). -/
theorem vivRecomputePromote_legacy_le :
    Proof.Vivify.Spec.vivRecomputePromoteSpec.Le Spec.Vivify.vivRecomputePromoteSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, href, hng, hm, hQ⟩
  obtain ⟨hlen, hw0, hnd, hext_ok, hdm_nz⟩ := hinv
  obtain ⟨hmv, hac, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_nat := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hcl_mv : (toFullHdr c s).cur_level.toNat ≤ (toFullHdr c s).max_vars.toNat := by
    rw [hcl_nat, hmv]
    exact Nat.le_trans hw0.cur_level_le (Nat.le_trans hlen.core_ok.trail_end_le
      hlen.core_ok.cur_vars_le)
  rw [fullMem_carve_arrSet c s vivRecomputeArrs vivRecomputeArrs_nodup] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivRecomputeArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hac ▸ c.harena, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hal, hac]; exact hlen.core_ok.arena_len_le, hcl_mv,
    arrLensOk_of_legacy hlen vivRecomputeArrs,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw0.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    fun L hL => by
      rw [hcl_nat] at hL
      exact hmv ▸ Nat.le_trans (hw0.frame_trail_lt L hL)
        (Nat.le_trans hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le),
    by dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact href, hng,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ar' mclr' m' _ har_len hmclr_len har' hnd' hpres hm'
  let s' : FullState := { s with core := { s.core with arena := ar', min_clr := mclr' } }
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hin : ∀ a ∈ vivRecomputeArrs,
      (toArrVals s') a = ({ toArrVals s with arena := ar', min_clr := mclr' } : ArrVals) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ vivRecomputeArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  have har_len' : ar'.length = c.arena_cap := hac ▸ har_len
  have hmclr_len' : mclr'.length = c.max_vars := hmv ▸ hmclr_len
  have hlen' : s'.LengthsOk c := LengthsOk.of_set hlen (fun a => by
    cases a <;> dsimp only [s', ArrayField.get] <;> first
      | exact har_len'.trans hlen.core_ok.arena_len_arr.symm
      | exact hmclr_len'.trans hlen.core_ok.min_clr_len_arr.symm
      | rfl)
  have hrefs_eq : arenaClauseRefs ar' s.core.arena_len =
      arenaClauseRefs s.core.arena s.core.arena_len := hal ▸ hpres.1
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy]
    exact hrefs_eq
  have hgarb_eq : ∀ r ∈ fullArenaClauseRefsCore s.core,
      arenaClauseGarb s'.core.arena r = arenaClauseGarb s.core.arena r := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    exact (hpres.2 r hr').1
  have hperm_eq : ∀ r ∈ fullArenaClauseRefsCore s.core,
      (arenaClauseLits s'.core.arena r).Perm (arenaClauseLits s.core.arena r) := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    exact List.Perm.of_eq (hpres.2 r hr').2.2.1
  have hpres_bcp : ∀ r ∈ fullArenaClauseRefsCore s.core,
      fullArenaClauseGarbCore s'.core r = fullArenaClauseGarbCore s.core r ∧
      fullArenaClauseSizeCore s'.core r = fullArenaClauseSizeCore s.core r ∧
      s'.core.arena[r + 1]?.getD 0#32 = s.core.arena[r + 1]?.getD 0#32 ∧
      fullArenaClauseLitsCore s'.core r = fullArenaClauseLitsCore s.core r := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    have hp := hpres.2 r hr'
    exact ⟨hp.1, hp.2.1, hp.2.2.2.2.2.2.2, hp.2.2.1⟩
  have har'_leg := arenaClausesInv_to_legacy (c := c) (k := s'.core) (hcv ▸ hal ▸ har')
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_congr_arena_perm hw0 har'_leg
      (modeWatchesInv_to_legacy (modeWatchesInv_congr_refs hrefs_eq
        (modeWatchesInv_of_legacy hw0.watches)))
      (fullBcpInv_of_sameWatchPres hw0.bcp_ok hw0.arena har'_leg
        (by rw [hlen.core_ok.arena_len_arr]; exact hlen.core_ok.arena_len_le)
        (by rw [hlen'.core_ok.arena_len_arr]; exact hlen'.core_ok.arena_len_le)
        rfl rfl rfl rfl rfl hrefs_leg hpres_bcp)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hrefs_leg hgarb_eq hperm_eq
  have hinv' : Proof.Vivify.Spec.S13SparseInvNoMark c F0 F_cur s' :=
    ⟨hlen', hw_leg, arenaVarsNodup_to_legacy (hal ▸ hnd'),
     ⟨fullLastLearnedWf_eq (s := s) (s' := s') rfl hrefs_leg hext_ok.1, hext_ok.2⟩, hdm_nz⟩
  refine hQ ar' mclr' m' hinv' hrefs_leg (fun r hr => ?_)
    (close_fullMem_arrSet vivRecomputeArrs_nodup hhdr rfl hin hout hm')
  have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
    dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
  have hp := hpres.2 r hr'
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- `[10]`: `kissat_vivify_best_implied` (`3`-array read-only entailment). -/
theorem vivBestImplied_legacy_le :
    Proof.Vivify.Spec.fullVivBestImpliedM6Spec.Le Spec.Vivify.vivBestImpliedSpec := by
  rintro ⟨hp, sz, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hsz, htmp, hm, hQ⟩
  obtain ⟨hlen, hw0, _, _, _, _⟩ := hinv
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivBestImpliedArrs vivBestImpliedArrs_nodup] at hm
  exact ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivBestImpliedArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hmv ▸ hsz,
    arrLensOk_of_legacy hlen vivBestImpliedArrs, hcv ▸ hw0.vals_domain, hcv ▸ htmp,
    by simpa only [sep_assoc] using hm, fun r hr => hQ r (hcv ▸ hr)⟩

/-- `[11]`: `kissat_vivify_reestablish` (`14`-array `ArrSet` entailment). -/
theorem vivReestablish_legacy_le :
    Proof.Vivify.Spec.fullVivReestablishM6Spec.Le Spec.Vivify.vivReestablishSpec := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, href, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm_nz⟩ := hinv
  obtain ⟨hmv, hac, hwc, _, _, hcv, hal, hwl, hte, hpr⟩ := hdr_toNat_eqs c s hlen
  have hcl_nat := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hcore := coreWitnessInv_of_legacy hlen hw0
  have hte_len : (toFullHdr c s).trail_end.toNat ≤ (toArrVals s).trail.length := by
    rw [hte]; change s.core.trail_end ≤ s.core.trl.length; rw [hlen.core_ok.trl_len]
    exact Nat.le_trans hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le
  rw [fullMem_carve_arrSet c s vivReestablishArrs vivReestablishArrs_nodup] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivReestablishArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hac ▸ c.harena, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hal, hac]; exact hlen.core_ok.arena_len_le,
    by rw [hte, hcv]; exact hlen.core_ok.trail_end_le,
    by rw [hcl_nat, hte]; exact hw0.cur_level_le,
    arrLensOk_of_legacy hlen vivReestablishArrs,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw0.arena,
    Proofs.Vivify.coreWitnessInv_toBacktrackTrailInv hcore hte_len,
    by dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact href,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro h' vs' m' hmp hlens' har_eq hfl_eq hftr_eq hout hcl_le hdisj hm'
  let s0 := patchAllArrVals s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ vivReestablishArrs, (toArrVals s') a = vs' a := fun _ _ => rfl
  have hout' : ∀ a ∉ vivReestablishArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    simp only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals]; exact hout a ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hmp.cfg
  have hte_le' : h'.trail_end.toNat ≤ h'.cur_vars.toNat := by
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨_, _, hbt, _⟩
    · rw [hte, hcv]; exact hlen.core_ok.trail_end_le
    · have := hbt.2.2.2.2.2.2.2.2.2.1; rw [hte] at this; rw [hmp.cur_vars, hcv]
      exact Nat.le_trans this hlen.core_ok.trail_end_le
  have hpr_le' : h'.propagated.toNat ≤ h'.trail_end.toNat := by
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨_, _, hbt, _⟩
    · rw [hte, hpr]; exact hlen.core_ok.propagated_le
    · exact hbt.2.2.2.2.2.2.2.2.2.2.1
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap := congrArg FullHdrCfg.arena_cap hmp.cfg
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hmp.cfg
  have hal_le' : h'.arena_len.toNat ≤ h'.arena_cap.toNat := by
    rw [hac_eq, hac, hmp.arena_len, hal]; exact hlen.core_ok.arena_len_le
  have hwl_le' : h'.wlen.toNat ≤ h'.wcap.toNat := by
    rw [hwc_eq, hwc, hmp.wlen, hwl]; exact hlen.core_ok.wlen_le
  obtain ⟨hlen', hcv', hal', _, _, _⟩ :=
    lengthsOk_of_vivArrSet s0 hlen hmp.cfg hmp.cur_vars hmp.tmp_len hmp.min_clr_len
      hal_le' hwl_le' hte_le' hpr_le' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout'
  have hcl' : s'.core.cur_level = h'.cur_level.toNat :=
    withHdr_cur_level_eq s0 hlen hw0.cur_level_le rfl
  have hcore' : CoreWitnessInv F0 F_cur h' vs' := by
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨tlvl, hlt, hbt, hset⟩
    · exact hcore
    · have hcl_eq : h'.cur_level = tlvl := by rw [hset]; rfl
      exact Proofs.Vivify.coreWitnessInv_of_backtrack hcore hte_len hlt hmp.cur_vars
        hmp.arena_len hmp.wlen hmp.dense_mode hmp.inconsistent hcl_eq
        har_eq (hout .watch_vec (by decide)) (hout .watch_stk (by decide))
        hftr_eq hbt
  have hcore_s' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') := by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals, hhdr] using hcore'
  have har_s' : s'.core.arena = s.core.arena := by
    change (toArrVals s').arena = (toArrVals s).arena
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals] using har_eq
  have hal_eq : s'.core.arena_len = s.core.arena_len := by rw [hal', hmp.arena_len, hal]
  have hoom_eq : s'.core.oom = s.core.oom := by
    change (toFullHdr c s').oom = (toFullHdr c s).oom; rw [hhdr, hmp.oom]
  have hdm_eq : s'.core.dense_mode = s.core.dense_mode := by
    change (toFullHdr c s').dense_mode = (toFullHdr c s).dense_mode; rw [hhdr, hmp.dense_mode]
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core hlen' (by rw [hhdr, hcl']) (fun L h1 h2 => by
      have hfd := hw0.frame_dec_lt L h1 (by omega)
      have hm_fd : s'.core.frame_dec = s.core.frame_dec := hout' .frame_dec (by decide)
      rwa [hm_fd, hcv'])
      (hw0.bcp_ok.with_eq hcv' hdm_eq har_s' hal_eq
        (hout' .watch_vec (by decide)) (hout' .watch_stk (by decide))
        (fun _ ho => hoom_eq ▸ ho))
      hcore_s'
  obtain ⟨_, hlm', hnd', hext'⟩ := fullSparseCommon_of_sameArena hal_eq har_s'
    (hout' .mark (by decide)) (hout' .lit_mark (by decide)) (hout' .last_learned (by decide))
    rfl hmp.extend_len hlm hnd hext_ok
  have hinv' : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm', hnd', hext',
     by change h'.dense_mode = 0#64; rw [hmp.dense_mode]; exact hdm_nz⟩
  refine hQ s' m' hinv' hcv' har_s' hal_eq
    (by simp only [s', withHdr_core_probing, hmp.probing]; rfl)
    (by simp only [s', withHdr_core_fuel, hmp.fuel]; rfl)
    (hout' .red_refs (by decide)) (hout' .tarjan_reach (by decide))
    (close_fullMem_arrSet vivReestablishArrs_nodup hhdr hmp.cfg hin hout' hm')

/-- `[12]`: `kissat_vivify_instantiate_check` (`3`-array entailment). -/
theorem vivInstCheck_legacy_le :
    Proof.Vivify.Spec.fullVivInstCheckM6Spec.Le Spec.Vivify.vivInstCheckSpec := by
  rintro ⟨hp, sz, iolen, not_lit, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hinv, hsz1, hsz, hio, htmp, hws2, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm_nz⟩ := hinv
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivInstCheckArrs vivInstCheckArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivInstCheckArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hsz1, hmv ▸ hsz, hmv ▸ hio,
    arrLensOk_of_legacy hlen vivInstCheckArrs, hmv ▸ hlm.2, hcv ▸ htmp, hcv ▸ hws2,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok lm' m' _ hlm_len hlm' hok hm'
  let s' : FullState := { s with core := { s.core with lit_mark := lm' } }
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hin : ∀ a ∈ vivInstCheckArrs,
      (toArrVals s') a = ({ toArrVals s with lit_mark := lm' } : ArrVals) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ vivInstCheckArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  have hlm_len' : lm'.length = 2 * c.max_vars := hmv ▸ hlm_len
  have hlen' : s'.LengthsOk c := LengthsOk.of_set hlen (fun a => by
    cases a <;> dsimp only [s', ArrayField.get] <;> first
      | exact hlm_len'.trans hlen.core_ok.lit_mark_len.symm
      | rfl)
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_congr_arena_perm hw0
      (arenaClausesInv_to_legacy (k := s'.core) (arenaClausesInv_of_legacy (k := s.core) hw0.arena))
      (modeWatchesInv_to_legacy (k := s'.core) (modeWatchesInv_of_legacy (k := s.core) hw0.watches))
      (hw0.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => .refl _)
  have hinv' : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, ⟨hlm.1, hmv ▸ hlm'⟩, hnd, hext_ok, hdm_nz⟩
  exact hQ ok lm' m' hinv' hok
    (close_fullMem_arrSet vivInstCheckArrs_nodup hhdr rfl hin hout hm')

/-- `[15]`: `kissat_vivify_sift_counts` (`2`-array entailment). -/
theorem vivSiftCounts_legacy_le :
    Proof.Vivify.Spec.fullVivSiftCountsM6Spec.Le Spec.Vivify.vivSiftCountsSpec := by
  rintro ⟨hp, start, n, ⟨⟩⟩ m Q X ⟨c, s, R, sz, rfl, hlen, hnsz, hsz, hst, htmp, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivSiftCountsArrs vivSiftCountsArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivSiftCountsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sz, hmv ▸ c.hmaxv, arrLensOk_of_legacy hlen vivSiftCountsArrs,
    hnsz, hmv ▸ hsz, hst, hmv ▸ htmp, by simpa only [sep_assoc] using hm, ?_⟩
  intro tmp' m' hlen_tmp hperm htail hm'
  let s' : FullState := { s with core := { s.core with tmp := tmp' } }
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hin : ∀ a ∈ vivSiftCountsArrs,
      (toArrVals s') a = ({ toArrVals s with tmp_lits := tmp' } : ArrVals) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ vivSiftCountsArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  exact hQ tmp' m' (hmv ▸ hlen_tmp) hperm (hmv ▸ htail)
    (close_fullMem_arrSet vivSiftCountsArrs_nodup hhdr rfl hin hout hm')

/-- `[16]`: `kissat_vivify_sort_by_counts` (`2`-array entailment). -/
theorem vivSortCounts_legacy_le :
    Proof.Vivify.Spec.fullVivSortCountsM6Spec.Le Spec.Vivify.vivSortCountsSpec := by
  rintro ⟨hp, sz, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hsz, htmp, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivSiftCountsArrs vivSiftCountsArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivSiftCountsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, arrLensOk_of_legacy hlen vivSiftCountsArrs,
    hmv ▸ hsz, hmv ▸ htmp, by simpa only [sep_assoc] using hm, ?_⟩
  intro tmp' m' hlen_tmp hperm htail hm'
  let s' : FullState := { s with core := { s.core with tmp := tmp' } }
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hin : ∀ a ∈ vivSiftCountsArrs,
      (toArrVals s') a = ({ toArrVals s with tmp_lits := tmp' } : ArrVals) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ vivSiftCountsArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  exact hQ tmp' m' (hmv ▸ hlen_tmp) hperm (hmv ▸ htail)
    (close_fullMem_arrSet vivSiftCountsArrs_nodup hhdr rfl hin hout hm')

/-- `[21]`: `kissat_vivify_tier_match` (`0`-array read-only entailment). -/
theorem vivTierMatch_legacy_le :
    Proof.Vivify.Spec.fullVivTierMatchM6Spec.Le Spec.Vivify.vivTierMatchSpec := by
  rintro ⟨hp, hdr, tm, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hm, hQ⟩
  rw [fullMem_eq_hdr] at hm
  exact ⟨toFullHdr c s, FullArrs c s ⋆ R, by simpa only [sep_assoc] using hm, hQ⟩

/-- `[22]`: `kissat_vivify_clear_tier` (`1`-array `ArrSet` entailment). -/
theorem vivClearTier_legacy_le :
    Proof.Vivify.Spec.fullVivClearTierM6Spec.Le Spec.Vivify.vivClearTierSpec := by
  rintro ⟨hp, tm, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hinv, hcl0, hm, hQ⟩
  obtain ⟨F_cur, hlen, hw0, hlm, hnd, hext_ok, hdm_nz⟩ := hinv.exists_witness
  obtain ⟨hmv, hac, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivClearTierArrs vivClearTierArrs_nodup] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivClearTierArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hac ▸ c.harena, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hal, hac]; exact hlen.core_ok.arena_len_le,
    arrLensOk_of_legacy hlen vivClearTierArrs,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw0.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ar' m' har_len har' hnd' hpres hm'
  let s' : FullState := { s with core := { s.core with arena := ar' } }
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hin : ∀ a ∈ vivClearTierArrs,
      (toArrVals s') a = ({ toArrVals s with arena := ar' } : ArrVals) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ vivClearTierArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  have har_len' : ar'.length = c.arena_cap := hac ▸ har_len
  have hlen' : s'.LengthsOk c := LengthsOk.of_set hlen (fun a => by
    cases a <;> dsimp only [s', ArrayField.get] <;> first
      | exact har_len'.trans hlen.core_ok.arena_len_arr.symm
      | rfl)
  have hrefs_eq : arenaClauseRefs ar' s.core.arena_len =
      arenaClauseRefs s.core.arena s.core.arena_len := hal ▸ hpres.1
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy]
    exact hrefs_eq
  have hl0_vac : ∀ idx < s.core.trail_end,
      s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hidx => hw0.level0_rsn_none idx hidx (Nat.le_zero.mp (hcl0 ▸ hw0.lvl_le idx hidx))
  have hpres_bcp : ∀ r ∈ fullArenaClauseRefsCore s.core,
      fullArenaClauseGarbCore s'.core r = fullArenaClauseGarbCore s.core r ∧
      fullArenaClauseSizeCore s'.core r = fullArenaClauseSizeCore s.core r ∧
      s'.core.arena[r + 1]?.getD 0#32 = s.core.arena[r + 1]?.getD 0#32 ∧
      fullArenaClauseLitsCore s'.core r = fullArenaClauseLitsCore s.core r := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    have hp := hpres.2 r hr'
    exact ⟨hp.1, hp.2.1, hp.2.2.2.2.2.2.2, hp.2.2.1⟩
  have har'_leg := arenaClausesInv_to_legacy (c := c) (k := s'.core) (hcv ▸ hal ▸ har')
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    { hw0 with
      arena := har'_leg
      watches := modeWatchesInv_to_legacy (modeWatchesInv_congr_refs hrefs_eq
        (modeWatchesInv_of_legacy hw0.watches))
      bcp_ok := fullBcpInv_of_sameWatchPres hw0.bcp_ok hw0.arena har'_leg
        (by rw [hlen.core_ok.arena_len_arr]; exact hlen.core_ok.arena_len_le)
        (by rw [hlen'.core_ok.arena_len_arr]; exact hlen'.core_ok.arena_len_le)
        rfl rfl rfl rfl rfl hrefs_leg hpres_bcp
      reason_inv := fun idx hidx hne => absurd (hl0_vac idx hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (hl0_vac idx hidx) hne }
  have hinv' : FullSparseInv c F0 s' :=
    FullSparseInvW.toSparse ⟨hlen', hw_leg, hlm, arenaVarsNodup_to_legacy (hal ▸ hnd'),
      ⟨fullLastLearnedWf_eq (s := s) (s' := s') rfl hrefs_leg hext_ok.1, hext_ok.2⟩, hdm_nz⟩
  exact hQ s' m' hinv' hcl0 rfl
    (close_fullMem_arrSet vivClearTierArrs_nodup hhdr rfl hin hout hm')

/-- `[23]`: `kissat_vivify_collect` (`2`-array entailment). -/
theorem vivCollect_legacy_le :
    Proof.Vivify.Spec.vivCollectFidSpec.Le Spec.Vivify.vivCollectSpec := by
  rintro ⟨hp, tm, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨F_cur, hlen, hw0, hlm, hnd, hext_ok, hdm_nz⟩ := hinv.exists_witness
  obtain ⟨hmv, hac, _, hrc, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivCollectArrs vivCollectArrs_nodup] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivCollectArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hac ▸ c.harena, hrc ▸ c.hred,
    by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hal, hac]; exact hlen.core_ok.arena_len_le,
    arrLensOk_of_legacy hlen vivCollectArrs,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw0.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro bn ar' rr' m' hbn har_len hrr_len har' hnd' hpres hrr hm'
  let s' : FullState :=
    { core := { s.core with arena := ar' }
      scratch := { s.scratch with red_refs := rr' } }
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hin : ∀ a ∈ vivCollectArrs,
      (toArrVals s') a = ({ toArrVals s with arena := ar', red_refs := rr' } : ArrVals) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ vivCollectArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  have har_len' : ar'.length = c.arena_cap := hac ▸ har_len
  have hrr_len' : rr'.length = c.red_cap := hrc ▸ hrr_len
  have hlen' : s'.LengthsOk c := LengthsOk.of_set hlen (fun a => by
    cases a <;> dsimp only [s', ArrayField.get] <;> first
      | exact har_len'.trans hlen.core_ok.arena_len_arr.symm
      | exact hrr_len'.trans hlen.scratch_ok.red_refs_len.symm
      | rfl)
  have hrefs_eq : arenaClauseRefs ar' s.core.arena_len =
      arenaClauseRefs s.core.arena s.core.arena_len := hal ▸ hpres.1
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy]
    exact hrefs_eq
  have hgarb_eq : ∀ r ∈ fullArenaClauseRefsCore s.core,
      arenaClauseGarb s'.core.arena r = arenaClauseGarb s.core.arena r := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    exact (hpres.2 r hr').1
  have hperm_eq : ∀ r ∈ fullArenaClauseRefsCore s.core,
      (arenaClauseLits s'.core.arena r).Perm (arenaClauseLits s.core.arena r) := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    exact List.Perm.of_eq (hpres.2 r hr').2.2.1
  have hpres_bcp : ∀ r ∈ fullArenaClauseRefsCore s.core,
      fullArenaClauseGarbCore s'.core r = fullArenaClauseGarbCore s.core r ∧
      fullArenaClauseSizeCore s'.core r = fullArenaClauseSizeCore s.core r ∧
      s'.core.arena[r + 1]?.getD 0#32 = s.core.arena[r + 1]?.getD 0#32 ∧
      fullArenaClauseLitsCore s'.core r = fullArenaClauseLitsCore s.core r := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    have hp := hpres.2 r hr'
    exact ⟨hp.1, hp.2.1, hp.2.2.2.2.2.2.2, hp.2.2.1⟩
  have har'_leg := arenaClausesInv_to_legacy (c := c) (k := s'.core) (hcv ▸ hal ▸ har')
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_congr_arena_perm hw0 har'_leg
      (modeWatchesInv_to_legacy (modeWatchesInv_congr_refs hrefs_eq
        (modeWatchesInv_of_legacy hw0.watches)))
      (fullBcpInv_of_sameWatchPres hw0.bcp_ok hw0.arena har'_leg
        (by rw [hlen.core_ok.arena_len_arr]; exact hlen.core_ok.arena_len_le)
        (by rw [hlen'.core_ok.arena_len_arr]; exact hlen'.core_ok.arena_len_le)
        rfl rfl rfl rfl rfl hrefs_leg hpres_bcp)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hrefs_leg hgarb_eq hperm_eq
  have hinv' : FullSparseInv c F0 s' :=
    FullSparseInvW.toSparse ⟨hlen', hw_leg, hlm, arenaVarsNodup_to_legacy (hal ▸ hnd'),
      ⟨fullLastLearnedWf_eq (s := s) (s' := s') rfl hrefs_leg hext_ok.1, hext_ok.2⟩, hdm_nz⟩
  have hrr_leg : ∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs s' :=
    fun k hk => by
      have hk' := hrr k hk
      change (rr'[k]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s'.core
      rw [← arenaClauseRefs_eq_legacy]; exact hal ▸ hk'
  exact hQ bn ar' rr' m' (hrc ▸ hbn) (hrc ▸ hrr_len) hinv' hrefs_leg hrr_leg
    (close_fullMem_arrSet vivCollectArrs_nodup hhdr rfl hin hout hm')

/-- `[24]`: `kissat_vivify_sort_sift` (`10`-array `ArrSet` entailment). -/
theorem vivSortSift_legacy_le :
    Proof.Vivify.Spec.fullVivSort2FidSpec.Le Spec.Vivify.vivSortSiftSpec := by
  rintro ⟨hp, bn, mode, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hinv, hbn, hmode, hrr, hm, hQ⟩
  obtain ⟨F_cur, hlen, hw0, hlm, hnd, hext_ok, hdm_nz⟩ := hinv.exists_witness
  obtain ⟨hmv, hac, hwc, hrc, hsc, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_nat := hdr_cur_level_toNat hlen hw0.cur_level_le
  rw [fullMem_carve_arrSet c s vivSortSiftArrs vivSortSiftArrs_nodup] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivSortSiftArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, vivCapBounds_of_legacy hlen, hdm_nz,
    arrLensOk_of_legacy hlen vivSortSiftArrs,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw0.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    by rw [hcv, hal, hwl]; exact modeWatchesInv_of_legacy hw0.watches,
    hrc ▸ hbn,
    by rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
       · exact Or.inl ⟨h1, hrc ▸ h2⟩
       · exact Or.inr (Or.inl ⟨h1, hsc ▸ h2⟩)
       · exact Or.inr (Or.inr ⟨h1, h2⟩),
    by intro k hk; dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hrr k hk,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro h' vs' m' hh' hwl_le' hlens' har' hnd' hwat' hperm hsrch' hwatch' hrr' hout hval' hlvl'
    hnon10 hm'
  let s0 := patchAllArrVals s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ vivSortSiftArrs, (toArrVals s') a = vs' a := fun _ _ => rfl
  have hout' : ∀ a ∉ vivSortSiftArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    simp only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals]; exact hout a ha
  have hcfg : (toFullHdr c s).CfgEq h' := by rw [hh']; rfl
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hcv_eq : h'.cur_vars = (toFullHdr c s).cur_vars := by rw [hh']; rfl
  have hal_eq_h : h'.arena_len = (toFullHdr c s).arena_len := by rw [hh']; rfl
  have htl_eq : h'.tmp_len = (toFullHdr c s).tmp_len := by rw [hh']; rfl
  have hmc_eq : h'.min_clr_len = (toFullHdr c s).min_clr_len := by rw [hh']; rfl
  have hte_eq : h'.trail_end = (toFullHdr c s).trail_end := by rw [hh']; rfl
  have hpr_eq : h'.propagated = (toFullHdr c s).propagated := by rw [hh']; rfl
  have hal_le' : h'.arena_len.toNat ≤ h'.arena_cap.toNat := by
    have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap := congrArg FullHdrCfg.arena_cap hcfg
    rw [hac_eq, hac, hal_eq_h, hal]; exact hlen.core_ok.arena_len_le
  have hwl_le'' : h'.wlen.toNat ≤ h'.wcap.toNat := by
    have hwc_eq : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hcfg
    rwa [hwc_eq]
  have hte_le' : h'.trail_end.toNat ≤ h'.cur_vars.toNat := by
    rw [hte_eq, (hdr_toNat_eqs c s hlen).2.2.2.2.2.2.2.2.1, hcv_eq, hcv]
    exact hlen.core_ok.trail_end_le
  have hpr_le' : h'.propagated.toNat ≤ h'.trail_end.toNat := by
    rw [hpr_eq, hte_eq, (hdr_toNat_eqs c s hlen).2.2.2.2.2.2.2.2.1,
      (hdr_toNat_eqs c s hlen).2.2.2.2.2.2.2.2.2]
    exact hlen.core_ok.propagated_le
  obtain ⟨hlen', hcv', hal', hwl', _, _⟩ :=
    lengthsOk_of_vivArrSet s0 hlen hcfg hcv_eq htl_eq hmc_eq
      hal_le' hwl_le'' hte_le' hpr_le' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout'
  have hcl' : s'.core.cur_level = s.core.cur_level := by
    rw [withHdr_cur_level_eq s0 hlen hw0.cur_level_le rfl, hh']
    exact hcl_nat
  have hrefs_eq : arenaClauseRefs vs'.arena s.core.arena_len =
      arenaClauseRefs s.core.arena s.core.arena_len := hal ▸ hperm.1
  have hal_s' : s'.core.arena_len = s.core.arena_len := by rw [hal', hal_eq_h, hal]
  have hrefs_leg : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy]
    change arenaClauseRefs vs'.arena s'.core.arena_len =
      arenaClauseRefs s.core.arena s.core.arena_len
    rw [hal_s']; exact hrefs_eq
  have hcore_ar' : FullArenaClausesInv c F_cur s'.core :=
    arenaClausesInv_to_legacy (by
      change ArenaClausesInv F_cur s'.core.cur_vars s'.core.arena_len vs'.arena
      rw [hcv', hal_s', ← hcv, ← hal, ← hcv_eq, ← hal_eq_h]; exact har')
  have hcore_wat' : Proof.Spec.ModeWatchesInv F_cur s'.core :=
    modeWatchesInv_to_legacy (by
      change Spec.Dense.ModeWatchesInv F_cur s'.core.cur_vars s'.core.arena_len s'.core.wlen
        s'.core.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk
      have hdm_eq : s'.core.dense_mode = h'.dense_mode := rfl
      have hdm_h' : h'.dense_mode = 0#64 := by rw [hh']; exact hdm_nz
      rw [hdm_eq, hdm_h', hcv', hal_s', hwl']
      have hcv_h' : h'.cur_vars.toNat = s.core.cur_vars := by rw [hcv_eq, hcv]
      have hal_h' : h'.arena_len.toNat = s.core.arena_len := by rw [hal_eq_h, hal]
      rw [← hcv_h', ← hal_h', ← hdm_h']; exact hwat')
  have hgarb_s : ∀ r ∈ fullArenaClauseRefsCore s.core,
      arenaClauseGarb s'.core.arena r = arenaClauseGarb s.core.arena r := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    exact (hperm.2 r hr').2.1
  have hperm_s : ∀ r ∈ fullArenaClauseRefsCore s.core,
      (arenaClauseLits s'.core.arena r).Perm (arenaClauseLits s.core.arena r) := fun r hr => by
    have hr' : r ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
      dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hr
    exact (hperm.2 r hr').2.2
  have hte_eq_nat : s'.core.trail_end = s.core.trail_end := by
    have := (hdr_toNat_eqs c s hlen).2.2.2.2.2.2.2.2.1
    have hs0_te : s0.core.trail_end = s.core.trail_end := rfl
    have hte_lt : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
    rw [withHdr_core_trail_end, hs0_te, keep_nat_eq hte_lt, hte_eq, this]
  have hinc_eq : s'.core.inconsistent = s.core.inconsistent := by
    have hin' : h'.inconsistent = (toFullHdr c s).inconsistent := by rw [hh']; rfl
    exact hin'
  have hdw' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    have h1 := hwatch' (denseWatchLargeOk_of_legacy hlen hw0.bcp_ok)
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals, hhdr] using h1
  have hsrch_s' : ∀ r ∈ fullArenaClauseRefsCore s'.core, fullArenaClauseGarbCore s'.core r = false →
      2 ≤ (s'.core.arena[r + 1]?.getD 0#32).toNat ∧
      (s'.core.arena[r + 1]?.getD 0#32).toNat < fullArenaClauseSizeCore s'.core r := by
    have h0' := hsrch' (fun r hr hng => by
      dsimp only [toArrVals] at hr
      rw [hal, arenaClauseRefs_eq_legacy] at hr
      exact hw0.bcp_ok.srch_ok r hr hng)
    intro r hr hng
    rw [← arenaClauseRefs_eq_legacy] at hr
    have hr' : r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat := by
      have hal_h' : h'.arena_len.toNat = s.core.arena_len := by rw [hal_eq_h, hal]
      rw [hal_h', ← hal_s']; exact hr
    exact h0' r hr' hng
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_congr_arena_perm hw0 hcore_ar' hcore_wat'
      ⟨hsrch_s', watchLargePairsOk_of_dense hlen' hdw'⟩
      hcv' hcl' hte_eq_nat hinc_eq hval' hlvl' (hout' .reason (by decide))
      (hout' .trail (by decide)) (hout' .trail_pos (by decide)) (hout' .frame_trail (by decide))
      (hout' .frame_dec (by decide)) hrefs_leg hgarb_s hperm_s
  have hlm' : FullLitMarksClear c s' :=
    ⟨fun v hv => by
       have h : s'.core.mrk = s.core.mrk := hout' .mark (by decide)
       rw [h]; exact hlm.1 v hv,
     fun l hl => by
       have h : s'.core.lit_mark = s.core.lit_mark := hout' .lit_mark (by decide)
       rw [h]; exact hlm.2 l hl⟩
  have hnd_leg : FullArenaVarsNodup s' :=
    arenaVarsNodup_to_legacy (by
      change ArenaVarsNodup s'.core.arena_len vs'.arena
      rw [hal_s', ← hal, ← hal_eq_h]; exact hnd')
  have hext' : FullExtScratchOk c s' :=
    fullExtScratchOk_withHdr (hout' .last_learned (by decide)) hrefs_leg rfl
      (by rw [hh']; rfl) hext_ok
  have hinv' : FullSparseInv c F0 s' :=
    FullSparseInvW.toSparse ⟨hlen', hw_leg, hlm', hnd_leg, hext', by
      have : h'.dense_mode = (toFullHdr c s).dense_mode := by rw [hh']; rfl
      change h'.dense_mode = 0#64; rw [this]; exact hdm_nz⟩
  have hrr_leg : ∀ k < bn.toNat,
      (s'.scratch.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefs s' :=
    fun k hk => by
      change (vs'.red_refs[k]?.getD 0#32).toNat ∈ fullArenaClauseRefsCore s'.core
      rw [← arenaClauseRefs_eq_legacy]
      change _ ∈ arenaClauseRefs vs'.arena s'.core.arena_len
      rw [hal_s', ← hal, ← hal_eq_h]; exact hrr' k hk
  refine hQ s' m' hinv' hcl' hcv' hal_s'
    (by simp only [s', withHdr_core_probing]
        have hprb : h'.probing = (toFullHdr c s).probing := by rw [hh']; rfl
        dsimp only [toFullHdr] at hprb ⊢; rw [hprb])
    (by simp only [s', withHdr_core_fuel]
        have hfl : h'.fuel = (toFullHdr c s).fuel := by rw [hh']; rfl
        dsimp only [toFullHdr] at hfl ⊢; rw [hfl])
    hrefs_leg
    (by change vs'.red_refs.length = c.red_cap
        have hrc_eq : h'.red_cap = (toFullHdr c s).red_cap := congrArg FullHdrCfg.red_cap hcfg
        rw [← hrc, ← hrc_eq]; exact hlens' .red_refs (by decide))
    hrr_leg ?_ (close_fullMem_arrSet vivSortSiftArrs_nodup hhdr hcfg hin hout' hm')
  intro hne
  obtain ⟨rr', scr', hrr_l, hscr_l, hh'_eq, hvs'_eq⟩ := hnon10 hne
  refine ⟨rr', scr', hrc ▸ hrr_l, hsc ▸ hscr_l, ?_⟩
  have hp0 : patchAllArrVals s vs' =
      { s with scratch := { s.scratch with red_refs := rr', scratch_buf := scr' } } := by
    rw [hvs'_eq]; rcases s with ⟨c0, sc0⟩; cases c0; cases sc0; rfl
  dsimp only [s', s0]; rw [hp0, hh'_eq]
  have hhdr_eq : toFullHdr c
      { s with scratch := { s.scratch with red_refs := rr', scratch_buf := scr' } } =
      toFullHdr c s := rfl
  rw [← hhdr_eq, withHdr_toFullHdr]

/-- `[25]`: `kissat_vivify_sort_schedule` (`4`-array entailment). -/
theorem vivSortSchedule_legacy_le :
    Proof.Vivify.Spec.fullVivSortFidSpec.Le Spec.Vivify.vivSortScheduleSpec := by
  rintro ⟨hp, bn, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hinv, hbn, hrr, hm, hQ⟩
  obtain ⟨F_cur, hlen, hw0, _, _, _⟩ := hinv.exists_witness
  obtain ⟨hmv, hac, _, hrc, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s vivSortScheduleArrs vivSortScheduleArrs_nodup] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ vivSortScheduleArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hac ▸ c.harena, hrc ▸ c.hred, hsc ▸ c.hscr,
    by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hal, hac]; exact hlen.core_ok.arena_len_le,
    arrLensOk_of_legacy hlen vivSortScheduleArrs,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw0.arena, hrc ▸ hbn,
    by intro k hk; dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hrr k hk,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro rr' scr' m' hrr_len hscr_len hrr' hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with red_refs := rr', scratch_buf := scr' } }
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hin : ∀ a ∈ vivSortScheduleArrs,
      (toArrVals s') a = ({ toArrVals s with red_refs := rr', scratch_buf := scr' } : ArrVals) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ vivSortScheduleArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  exact hQ rr' scr' m' (hrc ▸ hrr_len) (hsc ▸ hscr_len)
    (fun k hk => by
      have hk' := hrr' k hk
      dsimp only [toArrVals] at hk'
      change _ ∈ fullArenaClauseRefsCore s.core
      rw [← arenaClauseRefs_eq_legacy, ← hal]; exact hk')
    (close_fullMem_arrSet vivSortScheduleArrs_nodup hhdr rfl hin hout hm')

/-! ## 4. Row-Wise V1 `SpecRowsLe` Refinement Table -/

/-- Legacy V1 `SpecEntry` slice matching `Proofs.VivifyV1.v1Specs` 1:1. -/
def legacyV1Specs : List SpecEntry :=
  [ Proof.Vivify.Spec.specs[0], Proof.Vivify.Spec.specs[1], Proof.Vivify.Spec.specs[2],
    Proof.Vivify.Spec.specs[5], Proof.Vivify.Spec.specs[6], Proof.Vivify.Spec.specs[7],
    Proof.Vivify.Spec.specs[8], Proof.Vivify.Spec.specs[10], Proof.Vivify.Spec.specs[11],
    Proof.Vivify.Spec.specs[12], Proof.Vivify.Spec.specs[15], Proof.Vivify.Spec.specs[16],
    Proof.Vivify.Spec.specs[21], Proof.Vivify.Spec.specs[22], Proof.Vivify.Spec.specs[23],
    Proof.Vivify.Spec.specs[24], Proof.Vivify.Spec.specs[25] ]

/-- Row-wise refinement across all `17` V1 functions. -/
theorem vivifyV1_specRowsLe : SpecRowsLe legacyV1Specs Proofs.VivifyV1.v1Specs :=
  .cons (SpecEntryLe.of_same vivUnreason_legacy_le) <|
  .cons (SpecEntryLe.of_same vivWatchRank_legacy_le) <|
  .cons (SpecEntryLe.of_same vivBestWatch_legacy_le) <|
  .cons (SpecEntryLe.of_same vivMarkGarb_legacy_le) <|
  .cons (SpecEntryLe.of_same vivSubsumesBin_legacy_le) <|
  .cons (SpecEntryLe.of_same vivSubsumesCl_legacy_le) <|
  .cons (SpecEntryLe.of_same vivRecomputePromote_legacy_le) <|
  .cons (SpecEntryLe.of_same vivBestImplied_legacy_le) <|
  .cons (SpecEntryLe.of_same vivReestablish_legacy_le) <|
  .cons (SpecEntryLe.of_same vivInstCheck_legacy_le) <|
  .cons (SpecEntryLe.of_same vivSiftCounts_legacy_le) <|
  .cons (SpecEntryLe.of_same vivSortCounts_legacy_le) <|
  .cons (SpecEntryLe.of_same vivTierMatch_legacy_le) <|
  .cons (SpecEntryLe.of_same vivClearTier_legacy_le) <|
  .cons (SpecEntryLe.of_same vivCollect_legacy_le) <|
  .cons (SpecEntryLe.of_same vivSortSift_legacy_le) <|
  .cons (SpecEntryLe.of_same vivSortSchedule_legacy_le) .nil

/-! ## 5. Single-Line `#print axioms` (`<= std3`) -/
#print axioms vivify_specs_length
#print axioms vivify_specs_sigs
#print axioms vivifyV1_specs_sigs
#print axioms vivifyV1_cert
#print axioms vivUnreason_legacy_le
#print axioms vivWatchRank_legacy_le
#print axioms vivBestWatch_legacy_le
#print axioms vivMarkGarb_legacy_le
#print axioms vivSubsumesBin_legacy_le
#print axioms vivSubsumesCl_legacy_le
#print axioms vivRecomputePromote_legacy_le
#print axioms vivBestImplied_legacy_le
#print axioms vivReestablish_legacy_le
#print axioms vivInstCheck_legacy_le
#print axioms vivSiftCounts_legacy_le
#print axioms vivSortCounts_legacy_le
#print axioms vivTierMatch_legacy_le
#print axioms vivClearTier_legacy_le
#print axioms vivCollect_legacy_le
#print axioms vivSortSift_legacy_le
#print axioms vivSortSchedule_legacy_le
#print axioms vivifyV1_specRowsLe

/-! ## 6. `#assert_std3` on All `17` `Proofs.Vivify` V1 Leaves & Hub Theorems -/
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_unreason_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_watch_rank_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_best_watch_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_mark_garbage_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_subsumes_binary_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_subsumes_clause_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_recompute_and_promote_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_best_implied_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_reestablish_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_instantiate_check_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sift_counts_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_by_counts_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_tier_match_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_clear_tier_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_collect_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_sift_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_schedule_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.VivifyV1.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.VivifyV1.cert
#assert_std3 LeanQbeTest.T.KissatVivifyV1SpecTest.vivifyV1_specRowsLe

end LeanQbeTest.T.KissatVivifyV1SpecTest
