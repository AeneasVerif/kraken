/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Watch
import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_sift
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_radix_sort
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_defrag_vectors_impl
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_slow
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_impl
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_defrag_vectors
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_pop_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_unwatch_large
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_binary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_remove_binary_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_delete_binary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_prioritize_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_sort_binary_watches
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_ternary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_unwatch_large
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_flush_large
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity, Legacy Entailment & Std3 Verification for `Watch` (`KissatWatchSpecTest`)

Verifies:
1. `Spec.Watch.specs` (`17` fns) table length and signature parity with `Src.Watch.fns`.
2. `LegacyBridge` / `LegacyBridgeArrSet` entailment (`oldSpec.Le newSpec`) across all `17`
   Watch functions and row-wise `watch_specRowsLe : SpecRowsLe`.
3. `Proofs.Watch.cert : SegCert [] Src.Watch.fns Spec.Watch.specs` and `#assert_std3` +
   single-line `#print axioms` (`<= std3`) across all `17` `_wp` proofs and hub certificates.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatWatchSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity -/

theorem watch_specs_length :
    Spec.Watch.specs.length = Src.Watch.fns.length := rfl

theorem watch_specs_sigs :
    Spec.Watch.specs.map SpecEntry.sig = Src.Watch.fns.map Fn.sig := rfl

/-! ## 2. Pure Arena/Watch Projection Equalities & Shared Legacy Bridges -/

private theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel,
      Spec.Arena.arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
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
    ∀ pos fuel,
      arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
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

private theorem watchPrioBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchPrioBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact ⟨watchHdrBounds_of_legacy hlen, hsc ▸ c.hscr⟩

private theorem watchArenaBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchArenaBounds (toFullHdr c s) := by
  obtain ⟨_, hac, _, _, _, _, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  exact
    { hdr := watchHdrBounds_of_legacy hlen
      arena_cap_lt := hac ▸ c.harena
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le }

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

private theorem arenaVarsNodup_of_legacy {s : FullState} (h : FullArenaVarsNodup s) :
    ArenaVarsNodup s.core.arena_len s.core.arena := by
  intro r hr hng; rw [arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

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

private theorem watchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.WatchesInv F_cur k) :
    Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩

private theorem watchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.WatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩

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

private theorem factorWatchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.FactorWatchSliceOk F_cur k lit p rem) :
    Spec.Watch.FactorWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 _ ih =>
    exact .occ h1 h2 h3 ((arenaClauseRefs_eq_legacy k).symm ▸ h4) ih

private theorem factorWatchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Watch.FactorWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.FactorWatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 _ ih =>
    exact .occ h1 h2 h3 ((arenaClauseRefs_eq_legacy k) ▸ h4) ih

private theorem factorWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.FactorWatchesInv F_cur k) :
    Spec.Watch.FactorWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => factorWatchSliceOk_of_legacy (h.slices l hl)⟩

private theorem factorWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Watch.FactorWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.FactorWatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => factorWatchSliceOk_to_legacy (h.slices l hl)⟩

private theorem binFlushSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Watch.Spec.BinFlushSliceOk F_cur k lit p rem) :
    Spec.Watch.BinFlushSliceOk F_cur k.cur_vars k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | nonbin h1 h2 _ ih => exact .nonbin h1 h2 ih

private theorem binFlushWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Watch.Spec.BinFlushWatchesInv F_cur k) :
    Spec.Watch.BinFlushWatchesInv F_cur k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => binFlushSliceOk_of_legacy (h.slices l hl)⟩

private theorem watchLevel0ValsSound_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState}
    (hw : FullWitnessInv c F0 F_cur k) (hcl : k.cur_level = 0) :
    WatchLevel0ValsSound F_cur k.cur_vars k.vals := by
  refine ⟨fun l hl => hw.vals_domain l hl, fun l hl hval => ?_⟩
  obtain ⟨i, hi, htrl⟩ := (hw.vals_false_iff l hl).mp hval
  have hlv : (k.lvl[(k.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
    have := hw.lvl_le i hi
    omega
  simpa only [htrl] using hw.level0_sound i hi hlv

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

private theorem watchBaseArrs_nodup : watchBaseArrs.Nodup := by decide
private theorem watchPushArrs_nodup : watchPushArrs.Nodup := by decide
private theorem deleteBinaryArrs_nodup : deleteBinaryArrs.Nodup := by decide
private theorem prioBinArrs_nodup : prioBinArrs.Nodup := by decide
private theorem hasTernaryArrs_nodup : hasTernaryArrs.Nodup := by decide

private theorem lengthsOk_of_watchArrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hcfg : (toFullHdr c s).CfgEq h') (hb' : WatchHdrBounds h')
    (hlens' : ArrLensOk h' as vs')
    (hcur : s'.core.cur_vars = s.core.cur_vars)
    (hal : s'.core.arena_len = s.core.arena_len)
    (hwl : s'.core.wlen = h'.wlen.toNat)
    (hte : s'.core.trail_end = s.core.trail_end)
    (hpr : s'.core.propagated = s.core.propagated)
    (htl : s'.core.tmp_len = s.core.tmp_len)
    (hmc : s'.core.min_clr_len = s.core.min_clr_len)
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a) :
    s'.LengthsOk c := by
  obtain ⟨_, hac, hwc, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hcfg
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
  exact lengthsOk_of_arrays hlen harr
    (by rw [hcur]; exact Nat.le_refl _)
    (by rw [hcur]; exact hlen.core_ok.cur_vars_le)
    (by rw [hal]; exact hlen.core_ok.arena_len_le)
    (by rw [hwl, ← hwc_nat]; exact hb'.wlen_le)
    (by rw [hte, hcur]; exact hlen.core_ok.trail_end_le)
    (by rw [hpr, hte]; exact hlen.core_ok.propagated_le)
    (by rw [htl]; exact hlen.core_ok.tmp_len_le)
    (by rw [hmc]; exact hlen.core_ok.min_clr_len_le)

/-! ## 3. All `17` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_vector_sift`. -/
theorem vectorSift_legacy_le :
    fullWsortSiftSpec.Le vectorSiftSpec := by
  rintro ⟨wvec_ptr, ws_ptr, start, n, ⟨⟩⟩ m Q X
    ⟨nlits, wvec, ws, R, h2n, hsn, hn62, hnle, hlt, hheap, hm, hQ⟩
  exact ⟨nlits, wvec, ws, R, h2n, hsn, hn62, hnle, hlt, hheap, hm, hQ⟩

/-- `1`: `kissat_vector_radix_sort`. -/
theorem vectorRadixSort_legacy_le :
    fullWstackRadixSortSpec.Le vectorRadixSortSpec := by
  rintro ⟨wvec_ptr, ws_ptr, tmp_ptr, cnt_ptr, n, max_off, ⟨⟩⟩ m Q X
    ⟨wvec, ws, tmp, cnt, R, hws, htmp, hcnt, hn31, hm32, hbd, hm, hQ⟩
  exact ⟨wvec, ws, tmp, cnt, R, hws, htmp, hcnt, hn31, hm32, hbd, hm, hQ⟩

/-- `2`: `kissat_defrag_vectors_impl`. -/
theorem defragVectorsImpl_legacy_le :
    fullWstackDefragSpec.Le defragVectorsImplSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s watchPushArrs watchPushArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchPushArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen watchPushArrs,
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hlay,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wsort' wlen' m' _ _ hb' hlens' hlay' hnz hslices hm'
  let s0 : FullState :=
    { core := { s.core with wvec := wvec', wstk := wstk' }
      scratch := { s.scratch with wsort := wsort' } }
  let s' : FullState :=
    { core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen'.toNat, wusable := 0#64 }
      scratch := { s.scratch with wsort := wsort' } }
  have hin : ∀ a ∈ watchPushArrs, (toArrVals s') a =
      (((toArrVals s).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchPushArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = defragHdr (toFullHdr c s) wlen' := by
    have h1 := toFullHdr_setWord .wlen rfl c s0 wlen'
    have h2 := toFullHdr_setWord .wusable rfl c (HdrWordField.wlen.set s0 wlen') 0#64
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, defragHdr, s', s0] using (h1 ▸ h2).symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := defragHdr (toFullHdr c s) wlen') hlen rfl hb' hlens'
      rfl rfl rfl rfl rfl rfl rfl hin hout
  have hlay_leg : Proof.Spec.WatchStackLayout s'.core :=
    watchStackLayout_to_legacy (hcv ▸ hlay')
  refine hQ wvec' wstk' wlen'.toNat wsort' m' hlen' hlay_leg ?_ ?_
    (close_fullMem_arrSet watchPushArrs_nodup hhdr rfl hin hout hm')
  · intro hw1; exact hnz (hwl ▸ hw1)
  · intro l hl; exact hslices l (hcv ▸ hl)

/-- Shared bridge helper for `fullWatchPushSpec.Le pushWatch*Spec`. -/
private theorem watchPush_legacy_le_core
    {sp : Spec [i64, i32, i32, i32, i32] [.bool]} (heq : sp = pushWatchSlowSpec) :
    fullWatchPushSpec.Le sp := by
  subst heq
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X
    ⟨c, s, R, rfl, hlen, hlay, h1, h2, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s watchPushArrs watchPushArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchPushArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen watchPushArrs,
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hlay, h1, h2,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok wvec' wstk' wsort' wlen' wu' m' _ _ hb' hlens' hlay' hoth hokT hokF hm'
  let s0 : FullState :=
    { core := { s.core with wvec := wvec', wstk := wstk' }
      scratch := { s.scratch with wsort := wsort' } }
  let s' : FullState :=
    { core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen'.toNat, wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } }
  have hin : ∀ a ∈ watchPushArrs, (toArrVals s') a =
      (((toArrVals s).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchPushArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = pushWatchHdr (toFullHdr c s) wlen' wu' := by
    have h1 := toFullHdr_setWord .wlen rfl c s0 wlen'
    have h2 := toFullHdr_setWord .wusable rfl c (HdrWordField.wlen.set s0 wlen') wu'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, pushWatchHdr, s', s0] using (h1 ▸ h2).symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := pushWatchHdr (toFullHdr c s) wlen' wu') hlen rfl hb' hlens'
      rfl rfl rfl rfl rfl rfl rfl hin hout
  have hlay_leg : Proof.Spec.WatchStackLayout s'.core :=
    watchStackLayout_to_legacy (hcv ▸ hlay')
  refine hQ ok wvec' wstk' wlen'.toNat wu' wsort' m' hlen' hlay_leg
    (fun l hl hne => hoth l (hcv ▸ hl) hne) ?_ ?_
    (close_fullMem_arrSet watchPushArrs_nodup hhdr rfl hin hout hm')
  · intro ht; exact hcv ▸ hokT ht
  · intro hf
    obtain ⟨hkeep, hdisj⟩ := hokF hf
    refine ⟨fun hlt => hkeep (hcv ▸ hlt), ?_⟩
    rcases hdisj with hle | hcnt | ⟨hwv, hws, hwl_eq, hwu_eq, hwso⟩ | hwu0
    · exact Or.inl (hcv ▸ hle)
    · exact Or.inr (Or.inl hcnt)
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hwl_nat : wlen'.toNat = s.core.wlen := by rw [hwl_eq, hwl]
      have h_wu : wu' = s.core.wusable := hwu_eq
      dsimp only [toArrVals] at hwv hws hwso
      rcases s with ⟨c0, sc0⟩; cases c0; cases sc0
      change _ = FullState.mk _ _
      rw [hwv, hws, hwl_nat, h_wu, hwso]
    · exact Or.inr (Or.inr (Or.inr hwu0))

/-- `3`: `kissat_push_watch_slow`. -/
theorem pushWatchSlow_legacy_le :
    fullWatchPushSpec.Le pushWatchSlowSpec :=
  watchPush_legacy_le_core rfl

/-- `4`: `kissat_push_watch_impl`. -/
theorem pushWatchImpl_legacy_le :
    fullWatchPushSpec.Le pushWatchImplSpec :=
  watchPush_legacy_le_core rfl

/-- `5`: `kissat_defrag_vectors`. -/
theorem defragVectors_legacy_le :
    fullWstackDefragSpec.Le defragVectorsSpec :=
  defragVectorsImpl_legacy_le

/-- `6`: `kissat_push_watch`. -/
theorem pushWatch_legacy_le :
    fullWatchPushSpec.Le pushWatchSpec :=
  watchPush_legacy_le_core rfl

/-- `7`: `kissat_pop_watch`. -/
theorem popWatch_legacy_le :
    fullWatchPopC0Spec.Le popWatchSpec := by
  rintro ⟨hp, lit, cnt, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, hlit, hcnt0, hcnt_le, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hb := watchHdrBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen watchBaseArrs,
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hlay,
    hcv.symm ▸ hlit, hcnt0, hcnt_le, by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wu' m' _ _ hlens' hlay' hoth hoff hsize hk hm'
  let s0 : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk' } }
  let s' : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
  have hin : ∀ a ∈ watchBaseArrs, (toArrVals s') a =
      ((toArrVals s).set .watch_vec wvec').set .watch_stk wstk' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchBaseArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_wusable wu' := by
    have h1 := toFullHdr_setWord .wusable rfl c s0 wu'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, s', s0] using h1.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := (toFullHdr c s).set_wusable wu') hlen rfl
      ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩ hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  have hlay_leg : Proof.Spec.WatchStackLayout s'.core :=
    watchStackLayout_to_legacy (hcv ▸ hwl ▸ hlay')
  exact hQ wvec' wstk' wu' m' hlen' hlay_leg (fun l hl hne => hoth l (hcv ▸ hl) hne)
    hoff hsize hk (close_fullMem_arrSet watchBaseArrs_nodup hhdr rfl hin hout hm')

/-- `8`: `kissat_unwatch_large`. -/
theorem unwatchLarge_legacy_le :
    fullUnwatchLargeSpec.Le unwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hb := watchHdrBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen watchBaseArrs,
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hlay,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wu' m' _ _ hlens' hlay' hmode hsub_p hno_cr hm'
  let s0 : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk' } }
  let s' : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
  have hin : ∀ a ∈ watchBaseArrs, (toArrVals s') a =
      ((toArrVals s).set .watch_vec wvec').set .watch_stk wstk' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchBaseArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_wusable wu' := by
    have h1 := toFullHdr_setWord .wusable rfl c s0 wu'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, s', s0] using h1.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := (toFullHdr c s).set_wusable wu') hlen rfl
      ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩ hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  have hlay_leg : Proof.Spec.WatchStackLayout s'.core :=
    watchStackLayout_to_legacy (hcv ▸ hwl ▸ hlay')
  have hal_lt30 : s.core.arena_len < 2 ^ 30 := by
    have := c.harena; unfold dimacsBound at this; have := hlen.core_ok.arena_len_le; omega
  refine hQ wvec' wstk' wu' m' hlen' hlay_leg (fun F_cur hwF => ?_)
    (fun hdm F_cur hwF l hl => ?_) (fun hlit hcr hdm F_cur hwF hnd => ?_)
    (close_fullMem_arrSet watchBaseArrs_nodup hhdr rfl hin hout hm')
  · exact modeWatchesInv_to_legacy (hcv ▸ hwl ▸ hmode F_cur s.core.arena_len s.core.arena
      (hcv.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy hwF))
  · have hs_res := hsub_p hdm F_cur s.core.arena_len s.core.arena hal_lt30
      (hcv.symm ▸ hwl.symm ▸ watchesInv_of_legacy hwF) l (hcv ▸ hl)
    simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
      fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy] using hs_res
  · have hs_cr := hno_cr (hcv ▸ hlit) hcr hdm F_cur s.core.arena_len s.core.arena hal_lt30
      (hcv.symm ▸ hwl.symm ▸ watchesInv_of_legacy hwF) (by
        simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff,
          fullWatchSize, fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy]
          using hnd)
    simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
      fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy] using hs_cr

/-- `9`: `kissat_has_binary`. -/
theorem hasBinary_legacy_le :
    fullHasBinSpec.Le hasBinarySpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, ⟨oom0, hw⟩, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.arena_len, s.core.arena, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen watchBaseArrs,
    hcv.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy (k := { s.core with oom := oom0 }) hw.watches,
    by simpa only [sep_assoc] using hm, fun ok hok => hQ ok ?_⟩
  intro ht
  obtain ⟨ha, hb, hne, hopp, hent⟩ := hok ht
  exact ⟨hcv ▸ ha, hcv ▸ hb, hne, hopp, hent⟩

/-- `10`: `kissat_remove_binary_watch`. -/
theorem removeBinaryWatch_legacy_le :
    fullDeleteBinSideSpec.Le removeBinaryWatchSpec := by
  rintro ⟨hp, lit, other, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hbd, hm, hQ⟩
  obtain ⟨_, _, hwc, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hb := watchHdrBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen watchBaseArrs,
    fun hlt => hwl.symm ▸ hbd (hcv ▸ hlt),
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wu' m' _ _ hlens' hlit hoth hstk hwsl hdwsl hlay_fn hmode_fn hsub_p hm'
  let s0 : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk' } }
  let s' : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
  have hin : ∀ a ∈ watchBaseArrs, (toArrVals s') a =
      ((toArrVals s).set .watch_vec wvec').set .watch_stk wstk' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchBaseArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_wusable wu' := by
    have h1 := toFullHdr_setWord .wusable rfl c s0 wu'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, s', s0] using h1.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := (toFullHdr c s).set_wusable wu') hlen rfl
      ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩ hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  refine hQ wvec' wstk' wu' m' hlen' (fun hlt => hlit (hcv ▸ hlt))
    (fun l hl hne => hoth l (hcv ▸ hl) hne)
    (fun idx hidx hdisj => hstk idx (hwc ▸ hidx) (fun hlt => hdisj (hcv ▸ hlt)))
    (fun F_cur hw => watchSliceOk_to_legacy
      (hcv ▸ hwsl F_cur s.core.arena_len s.core.arena (hcv.symm ▸ watchSliceOk_of_legacy hw)))
    (fun F_cur hdw => denseWatchSliceOk_to_legacy
      (hcv ▸ hdwsl F_cur s.core.arena_len s.core.arena
        (hcv.symm ▸ denseWatchSliceOk_of_legacy hdw)))
    (fun hl => watchStackLayout_to_legacy
      (hcv ▸ hwl ▸ hlay_fn (hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hl)))
    (fun F_cur hmF => modeWatchesInv_to_legacy
      (hcv ▸ hwl ▸ hmode_fn F_cur s.core.arena_len s.core.arena
        (hcv.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy hmF)))
    (fun F_cur hw => by
      have hs_res := hsub_p F_cur s.core.arena_len s.core.arena
        (hcv.symm ▸ watchSliceOk_of_legacy hw)
      simpa only [toArrVals, Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOff, fullWatchSize,
        fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy] using hs_res)
    (close_fullMem_arrSet watchBaseArrs_nodup hhdr rfl hin hout hm')

/-- `11`: `kissat_delete_binary`. -/
theorem deleteBinary_legacy_le :
    Proof.Watch.Spec.fullDeleteBinarySpec.Le deleteBinarySpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, ha, hb_lt, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hb := watchHdrBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s deleteBinaryArrs deleteBinaryArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ deleteBinaryArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen deleteBinaryArrs,
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hlay,
    hmv.symm ▸ ha, hmv.symm ▸ hb_lt, by simpa only [sep_assoc] using hm, ?_⟩
  intro flags' wvec' wstk' wu' nb' m' _ _ hlens' hlay' hmode hm'
  let s0 : FullState :=
    { s with core := { s.core with flags := flags', wvec := wvec', wstk := wstk' } }
  let s' : FullState :=
    { s with core := { s.core with
        flags := flags', wvec := wvec', wstk := wstk', wusable := wu', num_binary := nb' } }
  have hin : ∀ a ∈ deleteBinaryArrs, (toArrVals s') a =
      (((toArrVals s).set .flags flags').set .watch_vec wvec').set .watch_stk wstk' a := by
    intro x hx; cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ a ∉ deleteBinaryArrs, (toArrVals s') a = (toArrVals s) a := by
    intro x hx; cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = deleteBinaryHdr (toFullHdr c s) wu' nb' := by
    have h1 := toFullHdr_setWord .wusable rfl c s0 wu'
    have h2 := toFullHdr_setWord .num_binary rfl c (HdrWordField.wusable.set s0 wu') nb'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, deleteBinaryHdr, s', s0] using (h1 ▸ h2).symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := deleteBinaryHdr (toFullHdr c s) wu' nb') hlen rfl
      ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩ hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  refine hQ flags' wvec' wstk' wu' nb' m' hlen' (watchStackLayout_to_legacy (hcv ▸ hwl ▸ hlay'))
    (fun F_cur hwF => modeWatchesInv_to_legacy
      (hcv ▸ hwl ▸ hmode F_cur s.core.arena_len s.core.arena
        (hcv.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy hwF)))
    (close_fullMem_arrSet deleteBinaryArrs_nodup hhdr rfl hin hout hm')

/-- `12`: `kissat_prioritize_binaries`. -/
theorem prioritizeBinaries_legacy_le :
    fullPrioritizeBinariesM6Spec.Le prioritizeBinariesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨hlen, hw, hlm, hnd, hext, hdm⟩ := hinv
  obtain ⟨_, _, hwc, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hwat0 : Proof.Spec.WatchesInv F_cur s.core := by
    have h := hw.watches
    simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte] at h
    exact h
  have hb := watchPrioBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s prioBinArrs prioBinArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.arena_len, s.core.arena, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ prioBinArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen prioBinArrs, hdm,
    hcv.symm ▸ hwl.symm ▸ watchesInv_of_legacy hwat0,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok wstk' scr' m' _ hlens' hwat' hlg' hm'
  let s' : FullState :=
    { core := { s.core with wstk := wstk' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have hin : ∀ a ∈ prioBinArrs, (toArrVals s') a =
      ((toArrVals s).set .watch_stk wstk').set .scratch_buf scr' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ prioBinArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := toFullHdr c s) hlen rfl hb.hdr hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  have hwat_leg : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    simp only [Proof.Spec.ModeWatchesInv, s', hdm, ↓reduceIte]
    exact watchesInv_to_legacy (hcv ▸ hwl ▸ hwat')
  have hbcp' : FullBcpInv s'.core :=
    hw.bcp_ok.with_wstk rfl rfl rfl rfl fun _ l hl => by
      have h_eq := hlg' l (hcv ▸ hl)
      simp only [s', fullWatchOffCore, fullWatchSizeCore, arenaWatchLargePairs_eq_legacy] at h_eq ⊢
      exact ⟨fun _ hm => h_eq ▸ hm, h_eq ▸ (hw.bcp_ok.watch_ok hdm l hl).1⟩
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw with
      arena := ⟨hw.arena.len_ok, hw.arena.refs_wf, hw.arena.shrk_term,
        hw.arena.lits_lt, hw.arena.entails⟩
      watches := hwat_leg
      bcp_ok := hbcp' }
  have hinv' : FullSparseInvW c F0 F_cur s' := ⟨hlen', hw', hlm, hnd, hext, hdm⟩
  exact hQ ok wstk' scr' m' hinv'
    (close_fullMem_arrSet prioBinArrs_nodup hhdr rfl hin hout hm')

/-- `13`: `kissat_sort_binary_watches`. -/
theorem sortBinaryWatches_legacy_le :
    fullSortBinWatchesSpec.Le sortBinaryWatchesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨hlen, hw, hlm, hnd, hext, hdm⟩ := hinv
  have hwat0 : Proof.Spec.WatchesInv F_cur s.core := by
    have h := hw.watches
    simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte] at h
    exact h
  have hs_eq :
      ({ core := { s.core with wstk := s.core.wstk }, scratch := s.scratch } : FullState) = s := by
    rcases s with ⟨c0, sc0⟩; cases c0; cases sc0; rfl
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen watchBaseArrs,
    by simpa only [sep_assoc] using hm, ?_⟩
  exact hQ s.core.wstk m hlen.core_ok.wstk_len_arr
    (hs_eq ▸ ⟨hlen, hw, hlm, hnd, hext, hdm⟩) (hs_eq ▸ hwat0)
    (by
      rw [hs_eq, fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup]
      simpa only [sep_assoc] using hm)

/-- `14`: `kissat_has_ternary`. -/
theorem hasTernary_legacy_le :
    fullHasTernarySpec.Le hasTernarySpec := by
  rintro ⟨hp, a, b, cl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hnd, hcl0, ha_lt, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s hasTernaryArrs hasTernaryArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ hasTernaryArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchArenaBounds_of_legacy hlen, arrLensOk_of_legacy hlen hasTernaryArrs,
    hcv.symm ▸ hal.symm ▸ arenaClausesInv_of_legacy hw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd,
    hcv.symm ▸ hal.symm ▸ hwl.symm ▸ modeWatchesInv_of_legacy hw.watches,
    hcv.symm ▸ watchLevel0ValsSound_of_legacy hw hcl0,
    hcv.symm ▸ ha_lt, by simpa only [sep_assoc] using hm, hQ⟩

/-- `15`: `kissat_factor_unwatch_large`. -/
theorem factorUnwatchLarge_legacy_le :
    fullFactorUnwatchSpec.Le factorUnwatchLargeSpec := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hb := watchHdrBounds_of_legacy hlen
  rw [fullMem_carve_arrSet c s watchBaseArrs watchBaseArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchBaseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen watchBaseArrs,
    hcv.symm ▸ hwl.symm ▸ watchStackLayout_of_legacy hlay,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wu' m' _ _ hlens' hlay' hoth hsame hfac hm'
  let s0 : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk' } }
  let s' : FullState :=
    { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
  have hin : ∀ a ∈ watchBaseArrs, (toArrVals s') a =
      ((toArrVals s).set .watch_vec wvec').set .watch_stk wstk' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchBaseArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_wusable wu' := by
    have h1 := toFullHdr_setWord .wusable rfl c s0 wu'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, s', s0] using h1.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := (toFullHdr c s).set_wusable wu') hlen rfl
      ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩ hlens'
      rfl rfl hwl.symm rfl rfl rfl rfl hin hout
  refine hQ wvec' wstk' wu' m' hlen' (watchStackLayout_to_legacy (hcv ▸ hwl ▸ hlay'))
    (fun l hl hne => hoth l (hcv ▸ hl) hne)
    (fun hlt => hsame (hcv ▸ hlt))
    (fun F_cur hwF => factorWatchesInv_to_legacy
      (hcv ▸ hwl ▸ hfac F_cur s.core.arena_len s.core.arena
        (hcv.symm ▸ hwl.symm ▸ factorWatchesInv_of_legacy hwF)))
    (close_fullMem_arrSet watchBaseArrs_nodup hhdr rfl hin hout hm')

/-- `16`: `kissat_factor_flush_large`. -/
theorem factorFlushLarge_legacy_le :
    fullFactorFlushLargeSpec.Le factorFlushLargeSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F_cur, s, R, rfl, hlen, hbf, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s watchPushArrs watchPushArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ watchPushArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen watchPushArrs,
    hcv.symm ▸ hwl.symm ▸ binFlushWatchesInv_of_legacy hbf,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' m' _ _ hb' hlens' hinv' hm'
  let s0 : FullState :=
    { core := { s.core with wvec := wvec', wstk := wstk' }
      scratch := { s.scratch with wsort := wsort' } }
  let s' : FullState :=
    { core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen'.toNat, wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } }
  have hin : ∀ a ∈ watchPushArrs, (toArrVals s') a =
      (((toArrVals s).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort' a := by
    intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ watchPushArrs, (toArrVals s') a = (toArrVals s) a := by
    intro a ha; cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = factorFlushHdr (toFullHdr c s) wlen' wu' := by
    have h1 := toFullHdr_setWord .wlen rfl c s0 wlen'
    have h2 := toFullHdr_setWord .wusable rfl c (HdrWordField.wlen.set s0 wlen') wu'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    simpa only [FullHdr.setWord, HdrWordField.set, factorFlushHdr, s', s0] using (h1 ▸ h2).symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_watchArrSet (h' := factorFlushHdr (toFullHdr c s) wlen' wu') hlen rfl hb' hlens'
      rfl rfl rfl rfl rfl rfl rfl hin hout
  obtain ⟨hdw', hfw'⟩ := hinv' s.core.arena_len s.core.arena
  refine hQ wvec' wstk' wlen'.toNat wu' wsort' m' hlen'
    (denseWatchesInv_to_legacy (hcv ▸ hdw'))
    (factorWatchesInv_to_legacy (hcv ▸ hfw'))
    (close_fullMem_arrSet watchPushArrs_nodup hhdr rfl hin hout hm')

/-! ## 4. Row-Wise `SpecRowsLe` Refinement Table -/

/-- Row-wise refinement across all `17` `Proof.Watch.Spec.specs` vs `Spec.Watch.specs`. -/
theorem watch_specRowsLe : SpecRowsLe Proof.Watch.Spec.specs Spec.Watch.specs :=
  .cons (SpecEntryLe.of_same vectorSift_legacy_le) <|
  .cons (SpecEntryLe.of_same vectorRadixSort_legacy_le) <|
  .cons (SpecEntryLe.of_same defragVectorsImpl_legacy_le) <|
  .cons (SpecEntryLe.of_same pushWatchSlow_legacy_le) <|
  .cons (SpecEntryLe.of_same pushWatchImpl_legacy_le) <|
  .cons (SpecEntryLe.of_same defragVectors_legacy_le) <|
  .cons (SpecEntryLe.of_same pushWatch_legacy_le) <|
  .cons (SpecEntryLe.of_same popWatch_legacy_le) <|
  .cons (SpecEntryLe.of_same unwatchLarge_legacy_le) <|
  .cons (SpecEntryLe.of_same hasBinary_legacy_le) <|
  .cons (SpecEntryLe.of_same removeBinaryWatch_legacy_le) <|
  .cons (SpecEntryLe.of_same deleteBinary_legacy_le) <|
  .cons (SpecEntryLe.of_same prioritizeBinaries_legacy_le) <|
  .cons (SpecEntryLe.of_same sortBinaryWatches_legacy_le) <|
  .cons (SpecEntryLe.of_same hasTernary_legacy_le) <|
  .cons (SpecEntryLe.of_same factorUnwatchLarge_legacy_le) <|
  .cons (SpecEntryLe.of_same factorFlushLarge_legacy_le) .nil

/-! ## 5. FrameCalc `SegCert` Re-export & Single-Line `#print axioms` (`<= std3`) -/

theorem watch_cert : SegCert [] Src.Watch.fns Spec.Watch.specs := Proofs.Watch.cert

#print axioms watch_specs_length
#print axioms watch_specs_sigs
#print axioms vectorSift_legacy_le
#print axioms vectorRadixSort_legacy_le
#print axioms defragVectorsImpl_legacy_le
#print axioms pushWatchSlow_legacy_le
#print axioms pushWatchImpl_legacy_le
#print axioms defragVectors_legacy_le
#print axioms pushWatch_legacy_le
#print axioms popWatch_legacy_le
#print axioms unwatchLarge_legacy_le
#print axioms hasBinary_legacy_le
#print axioms removeBinaryWatch_legacy_le
#print axioms deleteBinary_legacy_le
#print axioms prioritizeBinaries_legacy_le
#print axioms sortBinaryWatches_legacy_le
#print axioms hasTernary_legacy_le
#print axioms factorUnwatchLarge_legacy_le
#print axioms factorFlushLarge_legacy_le
#print axioms watch_specRowsLe
#print axioms watch_cert

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_sift_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_radix_sort_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_defrag_vectors_impl_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_slow_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_impl_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_defrag_vectors_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_pop_watch_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_unwatch_large_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_binary_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_remove_binary_watch_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_delete_binary_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_prioritize_binaries_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_sort_binary_watches_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_ternary_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_unwatch_large_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_flush_large_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Watch.cert
#assert_std3 LeanQbeTest.T.KissatWatchSpecTest.watch_specRowsLe

end LeanQbeTest.T.KissatWatchSpecTest
