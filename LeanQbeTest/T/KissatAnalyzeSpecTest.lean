/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Analyze
import LeanQbe.T.Examples.Kissat.Src.Analyze
import LeanQbe.T.Examples.Kissat.Proof.Analyze.Spec
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Parity & Legacy Entailment Verification for `Spec.Analyze` (`KissatAnalyzeSpecTest`)

Verifies:
1. `Spec.Analyze.specs.length = Src.Analyze.fns.length` (`5`) and signature parity
   (`analyze_specs_sigs`).
2. `LegacyBridge` / `LegacyBridgeArrSet` / `LegacyBridgeM6` entailment (`oldSpec.Le newSpec`)
   across all `5/5` functions in `Src.Analyze.fns`, plus row-wise `analyze_specRowsLe :
   SpecRowsLe Proof.Analyze.Spec.specs Spec.Analyze.specs`.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatAnalyzeSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity (`5` Functions) -/

theorem analyze_specs_length :
    Spec.Analyze.specs.length = Src.Analyze.fns.length := rfl

theorem analyze_specs_sigs :
    Spec.Analyze.specs.map SpecEntry.sig = Src.Analyze.fns.map Fn.sig := rfl

/-! ## 2. Pure Arena/Watch Projection Equalities & `toFullHdr` Helpers -/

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

private theorem arenaClauseRefs_eq_legacy {h : FullHdr} {k : FullCoreState}
    (hal : h.arena_len.toNat = k.arena_len) :
    arenaClauseRefs h k.arena = fullArenaClauseRefsCore k := by
  unfold arenaClauseRefs fullArenaClauseRefsCore
  rw [hal]
  exact arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

private theorem reduce_arenaScanRefs_eq_dense (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, Spec.Reduce.arenaScanRefs ar alen pos fuel =
      Spec.Dense.arenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold Spec.Reduce.arenaScanRefs Spec.Dense.arenaScanRefs
    split
    · rw [reduce_arenaScanRefs_eq_dense]
    · rfl

private theorem reduce_arenaClauseRefs_eq_dense (h : FullHdr) (ar : List (BitVec 32)) :
    Spec.Reduce.arenaClauseRefs h ar = Spec.Dense.arenaClauseRefs ar h.arena_len.toNat :=
  reduce_arenaScanRefs_eq_dense ar h.arena_len.toNat 0 h.arena_len.toNat

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

private theorem hdr_cap_toNat_eqs (c : FullCfg) (s : FullState) :
    let h := toFullHdr c s
    h.max_vars.toNat = c.max_vars ∧
    h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧
    h.delayed_cap.toNat = c.delayed_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧
    h.red_cap.toNat = c.red_cap ∧
    h.extend_cap.toNat = c.extend_cap ∧
    h.d.mv.toNat = c.mv ∧
    h.bva_cap.toNat = c.bva_cap := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hd := c.hdel; have hs := c.hscr; have hr := c.hred; have he := c.hext
  have hmv := c.hmv; have hbva := c.hbva
  unfold dimacsBound at hm ha hw hd hs hr he hmv
  dsimp only [toFullHdr, toKissatDimacs]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

private theorem hdr_cur_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    let h := toFullHdr c s
    h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧
    h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧
    h.propagated.toNat = s.core.propagated ∧
    h.tmp_len.toNat = s.core.tmp_len ∧
    h.min_clr_len.toNat = s.core.min_clr_len := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  unfold dimacsBound at hm ha hw
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le
  have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le
  have htl := hlen.core_ok.tmp_len_le
  have hmc := hlen.core_ok.min_clr_len_le
  dsimp only [toFullHdr]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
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
    (hext : s.scratch.extend_len ≤ c.extend_cap) :
    (toFullHdr c s).extend_len.toNat = s.scratch.extend_len := by
  have he := c.hext; unfold dimacsBound at he
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

private theorem legacy_m6ExtW2bPres_of_analyze {ext ext' : List (BitVec 64)}
    (hlen1 : ext.length = 288) (hlen2 : ext'.length = 288)
    (h0 : ext'[0]? = ext[0]?) (hw2b : Spec.Analyze.M6ExtW2bPres ext ext') :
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
      simp [v, hlt]
    · rw [List.getElem?_set_ne (Ne.symm hjk)]
      exact hagree j (by omega)

private theorem extFrame_w2aOnly_of_rel {ext ext' : List (BitVec 64)}
    (h : Spec.Analyze.M6ExtW2aRel ext ext') :
    ExtFrame.w2aOnly.rel ext ext' := by
  intro hi
  obtain ⟨hi', hw2b⟩ := h hi
  exact ⟨hi', legacy_m6ExtW2bPres_of_analyze hi.1 hi'.1 (hi'.2.trans hi.2.symm) hw2b⟩

private theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (h : FullArenaClausesInv c F_cur s.core) :
    ArenaClausesInv F_cur (toFullHdr c s) s.core.arena := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine ⟨hal.symm ▸ h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hrefs] at hr
    have hwf := h.refs_wf r hr
    simp only [hal, arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [hrefs] at hr; rw [hal]; exact h.shrk_term r hr
  · rw [hrefs] at hr; rw [hcv]; exact h.lits_lt r hr
  · rw [hrefs] at hr; exact h.entails r hr

private theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c)
    (h : ArenaClausesInv F_cur (toFullHdr c s) s.core.arena) :
    FullArenaClausesInv c F_cur s.core := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine ⟨hal ▸ h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← hrefs] at hr
    have hwf := h.refs_wf r hr
    simp only [hal, arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [← hrefs] at hr; have hs := h.shrk_term r hr; rwa [hal] at hs
  · rw [← hrefs] at hr; have hl := h.lits_lt r hr; rwa [hcv] at hl
  · rw [← hrefs] at hr; exact h.entails r hr

private theorem arenaVarsNodup_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : FullArenaVarsNodup s) :
    ArenaVarsNodup (toFullHdr c s) s.core.arena := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro r hr hng
  rw [arenaClauseRefs_eq_legacy hal] at hr
  exact h r hr hng

private theorem arenaVarsNodup_to_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : ArenaVarsNodup (toFullHdr c s) s.core.arena) :
    FullArenaVarsNodup s := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro r hr hng
  change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy hal] at hr
  exact h r hr hng

private theorem lastLearnedWf_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : FullLastLearnedWf s) :
    LastLearnedWf (toFullHdr c s) s.core.arena s.scratch.last_learned := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro i hi
  have h0 := h i hi
  dsimp only at h0 ⊢
  rwa [arenaClauseRefs_eq_legacy hal]

private theorem lastLearnedWf_to_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c)
    (h : LastLearnedWf (toFullHdr c s) s.core.arena s.scratch.last_learned) :
    FullLastLearnedWf s := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro i hi
  have h0 := h i hi
  dsimp only [fullArenaClauseRefs] at h0 ⊢
  rwa [← arenaClauseRefs_eq_legacy hal]

private theorem sparseWatchSliceOk_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) {lit p rem : Nat}
    (h : Proof.Spec.WatchSliceOk F_cur s.core lit p rem) :
    SparseWatchSliceOk F_cur (toFullHdr c s) s.core.arena s.core.wstk lit p rem := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 (hcv.symm ▸ h4) h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs.symm ▸ h5) ih

private theorem sparseWatchSliceOk_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) {lit p rem : Nat}
    (h : SparseWatchSliceOk F_cur (toFullHdr c s) s.core.arena s.core.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur s.core lit p rem := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 (hcv ▸ h4) h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs ▸ h5) ih

private theorem sparseWatchesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : Proof.Spec.ModeWatchesInv F_cur s.core) (hb : FullBcpInv s.core) :
    SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk := by
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte] at h
  exact
    { bounds := by rw [hcv, hwl]; exact h.layout.bounds
      pos_off := by rw [hcv]; exact h.layout.pos_off
      disjoint := by rw [hcv]; exact h.layout.disjoint
      no_sentinel := by rw [hcv]; exact h.layout.no_sentinel
      slices := fun l hl => sparseWatchSliceOk_of_legacy hlen (h.slices l (hcv ▸ hl))
      srch_ok := fun r hr hng => hb.srch_ok r (hrefs ▸ hr) hng
      large_pairs_ok := fun l hl => by
        have hwp := hb.watch_ok hdm l (hcv ▸ hl)
        have hoom : (toFullHdr c s).oom = s.core.oom := rfl
        unfold Spec.Arena.arenaWatchLargePairsOk
        unfold WatchLargePairsOk fullArenaClauseGarbCore fullArenaHdrCore at hwp
        rw [hcv, hoom, hrefs, ← Proof.Dense.Shim.watchLargePairs_eq_arena]
        simpa only [Spec.Reduce.watchOff, Spec.Reduce.watchSize, Spec.Dense.watchOff,
          Spec.Dense.watchSize, fullWatchOffCore, fullWatchSizeCore] using hwp }

private theorem sparseWatchSliceOk_congr {F_cur : List (List Nat)} {h h' : FullHdr}
    {ar ar' wstk : List (BitVec 32)} {lit p rem : Nat}
    (hcv : h'.cur_vars = h.cur_vars)
    (hrefs : arenaClauseRefs h' ar' = arenaClauseRefs h ar)
    (hs : SparseWatchSliceOk F_cur h ar wstk lit p rem) :
    SparseWatchSliceOk F_cur h' ar' wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 (hcv.symm ▸ h4) h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs.symm ▸ h5) ih

private theorem sparseWatchesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk) :
    Proof.Spec.ModeWatchesInv F_cur s.core := by
  obtain ⟨hcv, _, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte]
  exact
    { layout :=
        { bounds := by have hb := h.bounds; rwa [hcv, hwl] at hb
          pos_off := by have hp := h.pos_off; rwa [hcv] at hp
          disjoint := by have hd := h.disjoint; rwa [hcv] at hd
          no_sentinel := by have hn := h.no_sentinel; rwa [hcv] at hn }
      slices := fun l hl => sparseWatchSliceOk_to_legacy hlen (h.slices l (hcv.symm ▸ hl)) }

/-! ## 3. Witness, Conflict & Length Bridges (`of_legacy`, `congr_vals`, `to_legacy`) -/

private theorem failedLitCutCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {cut : Nat} {s : FullState} (hlen : s.LengthsOk c)
    (hdm : s.core.dense_mode = 0#64) (hw : FullWitnessCutInv c F0 F_cur cut s.core) :
    FailedLitCutCoreInvW F0 F_cur cut (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine
    { ext_sound := hcv.symm ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      dense_zero := hdm
      arena := arenaClausesInv_of_legacy hlen hw.arena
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
      reason_inv_below := fun idx hidx hlv hne => by
        rw [hte] at hidx; rw [hcl] at hlv
        have hrs := hw.reason_inv_below idx hidx hlv hne
        dsimp only [toArrVals] at hrs ⊢
        rw [hcv, hrefs]; exact hrs
      reason_lit_mem_below := fun idx hidx hlv hne hlg => by
        rw [hte] at hidx; rw [hcl] at hlv
        exact hw.reason_lit_mem_below idx hidx hlv hne hlg
      cut_le := hte.symm ▸ hw.cut_le
      reason_inv_cut := fun idx hidx hne => by
        have hrs := hw.reason_inv_cut idx hidx hne
        dsimp only [toArrVals] at hrs ⊢
        rw [hcv, hrefs]; exact hrs
      reason_lit_mem_cut := hw.reason_lit_mem_cut }

private theorem reduceSparseCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hlen : s.LengthsOk c)
    (hdm : s.core.dense_mode = 0#64) (hnd : FullArenaVarsNodup s)
    (hll : FullLastLearnedWf s) (hw : FullWitnessInv c F0 F_cur s.core) :
    ReduceSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine
    { ext_sound := hcv.symm ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      dense_zero := hdm
      arena := arenaClausesInv_of_legacy hlen hw.arena
      arena_nodup := arenaVarsNodup_of_legacy hlen hnd
      watches := sparseWatchesInv_of_legacy hlen hdm hw.watches hw.bcp_ok
      last_learned := lastLearnedWf_of_legacy hlen hll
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
        rw [hcv, hrefs]; exact hrs
      reason_lit_mem := fun idx hidx hne hlg => by
        rw [hte] at hidx
        exact hw.reason_lit_mem idx hidx hne hlg }

private theorem learnConflictOkW_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hcf : FullConflictOkW F_cur s) :
    LearnConflictOkW F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  rcases hcf with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, hcv.symm ▸ h2, hcv.symm ▸ h3, h4, h5, h6⟩
  · exact Or.inr ⟨h1, hrefs.symm ▸ h2, h3, h4⟩

private theorem learnConflictOkCut_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {cut : Nat}
    {s : FullState} (hlen : s.LengthsOk c) (hcl_le : s.core.cur_level ≤ s.core.trail_end)
    (hcf : FullConflictOkCut F_cur cut s) :
    LearnConflictOkCut F_cur cut (toFullHdr c s) (toArrVals s) := by
  have hcl := hdr_cur_level_toNat hlen hcl_le
  refine ⟨learnConflictOkW_of_legacy hlen hcf.1, ?_⟩
  have h2 := hcf.2
  dsimp only [toFullHdr, toArrVals] at hcl ⊢
  rw [hcl]; exact h2

private theorem failedLitOtfsCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (har : vs₂.arena = vs₁.arena)
    (hw : FailedLitOtfsCoreInvW F0 F_cur h vs₁) : FailedLitOtfsCoreInvW F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    dense_zero := hw.dense_zero
    arena := har.symm ▸ hw.arena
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
    reason_inv_below := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_inv_below
    reason_lit_mem_below := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_lit_mem_below }

private theorem failedLitSparseCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (har : vs₂.arena = vs₁.arena)
    (hw : FailedLitSparseCoreInvW F0 F_cur h vs₁) : FailedLitSparseCoreInvW F0 F_cur h vs₂ :=
  { toFailedLitOtfsCoreInvW :=
      failedLitOtfsCoreInvW_congr_vals hva hlv hrs htr htp hft har hw.toFailedLitOtfsCoreInvW
    reason_inv := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_inv
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem }

private theorem learnOtfsCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : LearnOtfsCoreInvW F0 F_cur h vs₁) : LearnOtfsCoreInvW F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    dense_zero := hw.dense_zero
    arena := har.symm ▸ hw.arena
    arena_nodup := har.symm ▸ hw.arena_nodup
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
    reason_inv_below := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_inv_below
    reason_lit_mem_below := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_lit_mem_below }

private theorem learnSparseCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : LearnSparseCoreInvW F0 F_cur h vs₁) : LearnSparseCoreInvW F0 F_cur h vs₂ :=
  { toLearnOtfsCoreInvW :=
      learnOtfsCoreInvW_congr_vals hva hlv hrs htr htp hft hwv har hws hw.toLearnOtfsCoreInvW
    reason_inv := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_inv
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem }

private theorem fullOtfsWitnessInv_of_learn {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw : LearnOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullOtfsWitnessInv c F0 F_cur s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := arenaClausesInv_to_legacy hlen' hw.arena
      watches := sparseWatchesInv_to_legacy hlen' hw.dense_zero hw.watches
      bcp_ok := Proof.Dense.Shim.fullBcpInv_of_dense hlen'
        (by
          have hs := hw.watches.srch_ok
          rw [reduce_arenaClauseRefs_eq_dense] at hs
          exact hs)
        fun _ l hl => by
          have hwp := hw.watches.large_pairs_ok l hl
          rw [reduce_arenaClauseRefs_eq_dense] at hwp
          unfold Spec.Arena.arenaWatchLargePairsOk at hwp ⊢
          simpa only [Spec.Reduce.watchOff, Spec.Reduce.watchSize,
            Spec.Dense.watchOff, Spec.Dense.watchSize] using hwp
      cur_level_le := by have h := hw.cur_level_le; rwa [hcl', hte] at h
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rwa [hte, hcl'] at h
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := by have h := hw.levels_inhabited; rwa [hcl', hte] at h
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rwa [hcl', hte] at h
      frame_trail_mono := by have h := hw.frame_trail_mono; rwa [hcl'] at h
      frame_trail_before_lt := by have h := hw.frame_trail_before_lt; rwa [hcl'] at h
      frame_dec_lt := fun L h1 hle => by
        have hf := hfd' L h1 (hcl'.symm ▸ hle); rwa [hcv] at hf
      reason_inv_below := fun idx hidx hlv hne => by
        have hrs := hw.reason_inv_below idx (hte.symm ▸ hidx) (hcl'.symm ▸ hlv) hne
        dsimp only [toArrVals] at hrs
        rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem_below := fun idx hidx hlv hne hlg =>
        hw.reason_lit_mem_below idx (hte.symm ▸ hidx) (hcl'.symm ▸ hlv) hne hlg }

private theorem fullWitnessInv_of_learnSparse {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw : LearnSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  have ho := fullOtfsWitnessInv_of_learn hlen' hcl' hfd' hw.toLearnOtfsCoreInvW
  exact
    { ext_sound := ho.ext_sound
      inconsistent_sound := ho.inconsistent_sound
      arena := ho.arena
      watches := ho.watches
      bcp_ok := ho.bcp_ok
      cur_level_le := ho.cur_level_le
      trail_lits_lt := ho.trail_lits_lt
      trail_vars_nodup := ho.trail_vars_nodup
      vals_domain := ho.vals_domain
      vals_true_iff := ho.vals_true_iff
      vals_false_iff := ho.vals_false_iff
      lvl_le := ho.lvl_le
      dec_earliest := ho.dec_earliest
      levels_inhabited := ho.levels_inhabited
      level0_sound := ho.level0_sound
      trail_pos_inv := ho.trail_pos_inv
      level0_rsn_none := ho.level0_rsn_none
      frame_trail_lt := ho.frame_trail_lt
      frame_trail_mono := ho.frame_trail_mono
      frame_trail_before_lt := ho.frame_trail_before_lt
      frame_dec_lt := ho.frame_dec_lt
      reason_inv := fun idx hidx hne => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx) hne
        dsimp only [toArrVals] at hrs
        rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem := fun idx hidx hne hlg =>
        hw.reason_lit_mem idx (hte.symm ▸ hidx) hne hlg }

private theorem restoreBumpLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) :
    RestoreBumpLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hmv, hac, _, _, hsc, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, _, _, _, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  exact
    { max_vars_lt := hmv.symm ▸ c.hmaxv
      arena_cap_lt := hac.symm ▸ c.harena
      scratch_cap_lt := hsc.symm ▸ c.hscr
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
      values_len := hmv.symm ▸ hlen.core_ok.vals_len
      mark_len := hmv.symm ▸ hlen.core_ok.mrk_len
      flags_len := hmv.symm ▸ hlen.core_ok.flags_len
      level_len := hmv.symm ▸ hlen.core_ok.lvl_len
      reason_len := hmv.symm ▸ hlen.core_ok.rsns_len
      tmp_lits_len := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      repr_len := hmv.symm ▸ hlen.core_ok.repr_len
      arena_len_arr := hac.symm ▸ hlen.core_ok.arena_len_arr
      heap_len_arr := hmv.symm ▸ hlen.scratch_ok.heap_len_arr
      pos_len := hmv.symm ▸ hlen.scratch_ok.pos_len
      q_prev_len := hmv.symm ▸ hlen.scratch_ok.q_prev_len
      q_next_len := hmv.symm ▸ hlen.scratch_ok.q_next_len
      q_stamp_len := hmv.symm ▸ hlen.scratch_ok.q_stamp_len
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      work_stk1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      score_len := hmv.symm ▸ hlen.scratch_ok.score_len
      scratch_buf_len := hsc.symm ▸ hlen.scratch_ok.scratch_buf_len }

private theorem failedLitLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) :
    FailedLitLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, hte, hpr, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact
    { toRestoreBumpLengthsOk := restoreBumpLengthsOk_of_legacy hlen
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le
      trail_len := hmv.symm ▸ hlen.core_ok.trl_len
      trail_pos_len := hmv.symm ▸ hlen.core_ok.trail_pos_len
      frame_trail_len := hmv.symm ▸ hlen.core_ok.frame_trail_len
      frame_dec_len := hmv.symm ▸ hlen.core_ok.frame_dec_len
      phases_len := hmv.symm ▸ hlen.scratch_ok.phases_len
      phases_target_len := hmv.symm ▸ hlen.scratch_ok.phases_target_len
      phases_best_len := hmv.symm ▸ hlen.scratch_ok.phases_best_len }

private theorem analyzeLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext_le : s.scratch.extend_len ≤ c.extend_cap) :
    AnalyzeLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec, hcmv, hbva⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, hte, hpr, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  have hel := hdr_extend_len_toNat hext_le
  have hdel2 : c.delayed_cap < 2 * dimacsBound := by have := c.hdel; omega
  exact
    { max_vars_lt := hmv.symm ▸ c.hmaxv
      arena_cap_lt := hac.symm ▸ c.harena
      wcap_lt := hwc.symm ▸ c.hwcap
      delayed_cap_lt := hdc.symm ▸ hdel2
      scratch_cap_lt := hsc.symm ▸ c.hscr
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le
      values_len := hmv.symm ▸ hlen.core_ok.vals_len
      flags_len := hmv.symm ▸ hlen.core_ok.flags_len
      level_len := hmv.symm ▸ hlen.core_ok.lvl_len
      reason_len := hmv.symm ▸ hlen.core_ok.rsns_len
      trail_len := hmv.symm ▸ hlen.core_ok.trl_len
      trail_pos_len := hmv.symm ▸ hlen.core_ok.trail_pos_len
      frame_trail_len := hmv.symm ▸ hlen.core_ok.frame_trail_len
      watch_vec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      arena_len_arr := hac.symm ▸ hlen.core_ok.arena_len_arr
      watch_stk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      phases_len := hmv.symm ▸ hlen.scratch_ok.phases_len
      phases_target_len := hmv.symm ▸ hlen.scratch_ok.phases_target_len
      phases_best_len := hmv.symm ▸ hlen.scratch_ok.phases_best_len
      heap_len_arr := hmv.symm ▸ hlen.scratch_ok.heap_len_arr
      pos_len := hmv.symm ▸ hlen.scratch_ok.pos_len
      q_stamp_len := hmv.symm ▸ hlen.scratch_ok.q_stamp_len
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      score_len := hmv.symm ▸ hlen.scratch_ok.score_len
      last_learned_len := hlen.scratch_ok.last_learned_len
      delayed_len_arr := hdc.symm ▸ hlen.scratch_ok.delayed_len_arr
      scratch_buf_len := hsc.symm ▸ hlen.scratch_ok.scratch_buf_len
      red_cap_lt := hrc.symm ▸ c.hred
      extend_cap_lt := hec.symm ▸ c.hext
      extend_len_le := by rw [hel, hec]; exact hext_le
      mv_le_max := by rw [hcmv, hmv]; have := c.hbva; omega
      bva_cap_eq := by rw [hbva, hmv, hcmv]; have := c.hbva; omega
      frame_dec_len := hmv.symm ▸ hlen.core_ok.frame_dec_len
      walk_best_len := hmv.symm ▸ hlen.scratch_ok.walk_best_len
      q_prev_len := hmv.symm ▸ hlen.scratch_ok.q_prev_len
      q_next_len := hmv.symm ▸ hlen.scratch_ok.q_next_len
      work_stk1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      work_stk2_len := hmv.symm ▸ hlen.scratch_ok.work_stk2_len
      red_refs_len := hrc.symm ▸ hlen.scratch_ok.red_refs_len
      extend_stk_len := hec.symm ▸ hlen.scratch_ok.extend_stk_len
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      lit_mark_len := hmv.symm ▸ hlen.core_ok.lit_mark_len
      tmp_lits_len := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      min_clr_len_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
      mark_len := hmv.symm ▸ hlen.core_ok.mrk_len
      min_clr_len_arr := hmv.symm ▸ hlen.core_ok.min_clr_len_arr
      repr_len := hmv.symm ▸ hlen.core_ok.repr_len
      shrink_stk_len := hmv.symm ▸ hlen.scratch_ok.shrink_stk_len }

/-! ## 4. Array-Patch Reconstructors & `ArrSet` M6 Close Helper -/

private def patchRestoreBump (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, mrk := vs'.mark, flags := vs'.flags, lvl := vs'.level
        rsns := vs'.reason, tmp := vs'.tmp_lits, repr := vs'.repr, arena := vs'.arena }
    scratch :=
      { s.scratch with
        heap := vs'.heap, pos := vs'.pos, q_prev := vs'.q_prev, q_next := vs'.q_next
        q_stamp := vs'.q_stamp, wsort := vs'.wsort, work_stk1 := vs'.work_stk1
        score := vs'.score, scratch_buf := vs'.scratch_buf } }

private def patchFailedLit (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, mrk := vs'.mark, flags := vs'.flags, lvl := vs'.level
        rsns := vs'.reason, trl := vs'.trail, trail_pos := vs'.trail_pos, tmp := vs'.tmp_lits
        frame_trail := vs'.frame_trail, frame_dec := vs'.frame_dec, repr := vs'.repr
        arena := vs'.arena }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_prev := vs'.q_prev, q_next := vs'.q_next, q_stamp := vs'.q_stamp
        wsort := vs'.wsort, work_stk1 := vs'.work_stk1, score := vs'.score
        scratch_buf := vs'.scratch_buf } }

private def patchAnalyze (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, lit_mark := vs'.lit_mark, mrk := vs'.mark, flags := vs'.flags
        lvl := vs'.level, rsns := vs'.reason, trl := vs'.trail, trail_pos := vs'.trail_pos
        tmp := vs'.tmp_lits, min_clr := vs'.min_clr, frame_trail := vs'.frame_trail
        frame_dec := vs'.frame_dec, wvec := vs'.watch_vec, repr := vs'.repr
        arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, walk_best := vs'.walk_best, heap := vs'.heap
        pos := vs'.pos, shrink_stk := vs'.shrink_stk, q_prev := vs'.q_prev
        q_next := vs'.q_next, q_stamp := vs'.q_stamp, wsort := vs'.wsort
        work_stk1 := vs'.work_stk1, work_stk2 := vs'.work_stk2, score := vs'.score
        last_learned := vs'.last_learned, delayed := vs'.delayed, red_refs := vs'.red_refs
        extend_stk := vs'.extend_stk, scratch_buf := vs'.scratch_buf } }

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

private theorem restoreBump_core_eq {c : FullCfg} {s : FullState} {h' : FullHdr} {vs' : ArrVals}
    (hcore : coreHdrExceptMcl h' = coreHdrExceptMcl (toFullHdr c s))
    (hva : vs'.values = s.core.vals) (hfl : vs'.flags = s.core.flags)
    (hlv : vs'.level = s.core.lvl) (hrs : vs'.reason = s.core.rsns)
    (htm : vs'.tmp_lits = s.core.tmp) (har : vs'.arena = s.core.arena) :
    let s' := (patchRestoreBump s vs').withHdr h'
    s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len,
                            repr := s'.core.repr } := by
  intro s'
  have hd_cur : h'.d.cur = s.core.d_cur := congrArg CoreHdrExceptMcl.d_cur hcore
  have hd_val : h'.d.val = s.core.d_val := congrArg CoreHdrExceptMcl.d_val hcore
  have hcv : h'.cur_vars = BitVec.ofNat 64 s.core.cur_vars :=
    congrArg CoreHdrExceptMcl.cur_vars hcore
  have hun : h'.unassigned = s.core.unassigned := congrArg CoreHdrExceptMcl.unassigned hcore
  have hal : h'.arena_len = BitVec.ofNat 64 s.core.arena_len :=
    congrArg CoreHdrExceptMcl.arena_len hcore
  have hwl : h'.wlen = BitVec.ofNat 64 s.core.wlen := congrArg CoreHdrExceptMcl.wlen hcore
  have hwu : h'.wusable = s.core.wusable := congrArg CoreHdrExceptMcl.wusable hcore
  have hag : h'.arena_garbage = s.core.arena_garbage :=
    congrArg CoreHdrExceptMcl.arena_garbage hcore
  have hfr : h'.first_reducible = s.core.first_reducible :=
    congrArg CoreHdrExceptMcl.first_reducible hcore
  have hni : h'.num_irred = s.core.num_irred := congrArg CoreHdrExceptMcl.num_irred hcore
  have hnr : h'.num_redundant = s.core.num_redundant :=
    congrArg CoreHdrExceptMcl.num_redundant hcore
  have hnb : h'.num_binary = s.core.num_binary := congrArg CoreHdrExceptMcl.num_binary hcore
  have huf : h'.unflushed = s.core.unflushed := congrArg CoreHdrExceptMcl.unflushed hcore
  have hpb : h'.probing = s.core.probing := congrArg CoreHdrExceptMcl.probing hcore
  have hte : h'.trail_end = BitVec.ofNat 64 s.core.trail_end :=
    congrArg CoreHdrExceptMcl.trail_end hcore
  have hpr : h'.propagated = BitVec.ofNat 64 s.core.propagated :=
    congrArg CoreHdrExceptMcl.propagated hcore
  have hcl : h'.cur_level = BitVec.ofNat 64 s.core.cur_level :=
    congrArg CoreHdrExceptMcl.cur_level hcore
  have hfu : h'.fuel = s.core.fuel := congrArg CoreHdrExceptMcl.fuel hcore
  have hcr : h'.confl_ref = s.core.confl_ref := congrArg CoreHdrExceptMcl.confl_ref hcore
  have hct : h'.confl_type = s.core.confl_type := congrArg CoreHdrExceptMcl.confl_type hcore
  have hc0 : h'.confl_lit0 = s.core.confl_lit0 := congrArg CoreHdrExceptMcl.confl_lit0 hcore
  have hc1 : h'.confl_lit1 = s.core.confl_lit1 := congrArg CoreHdrExceptMcl.confl_lit1 hcore
  have htc : h'.tmp_cnt = BitVec.ofNat 64 s.core.tmp_cnt :=
    congrArg CoreHdrExceptMcl.tmp_cnt hcore
  have htl : h'.tmp_len = BitVec.ofNat 64 s.core.tmp_len :=
    congrArg CoreHdrExceptMcl.tmp_len hcore
  have hmf : h'.min_clr_full = s.core.min_clr_full :=
    congrArg CoreHdrExceptMcl.min_clr_full hcore
  have hom : h'.oom = s.core.oom := congrArg CoreHdrExceptMcl.oom hcore
  have hdm : h'.dense_mode = s.core.dense_mode := congrArg CoreHdrExceptMcl.dense_mode hcore
  have hin : h'.inconsistent = s.core.inconsistent :=
    congrArg CoreHdrExceptMcl.inconsistent hcore
  rcases s with ⟨core, scratch⟩
  cases core
  dsimp only [s', patchRestoreBump, FullState.withHdr]
  simp only [hd_cur, hd_val, hcv, hun, hal, hwl, hwu, hag, hfr, hni, hnr, hnb, huf, hpb, hte, hpr,
    hcl, hfu, hcr, hct, hc0, hc1, htc, htl, hmf, hom, hdm, hin, hva, hfl, hlv, hrs, htm, har,
    ↓reduceIte]

/-! ## 5. All `5/5` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_analyze_failed_literal` (`24`-array `ArrSet` + M6 entailment). -/
theorem anaFailedLit_legacy_le :
    Proof.Analyze.Spec.anaFailedLitSpec.Le Spec.Analyze.anaFailedLitSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨F0, F_cur, cut⟩, R, rfl, hcfg, hext, _, hpre_leg, hm, hQ⟩
  obtain ⟨⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩, hpos, hcf⟩ := hpre_leg
  obtain ⟨hmv, hac, _, _, hsc, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, hal_s, hwl_s, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  rw [fullM6HdrMem_eq_hdr,
    fullArrs_carve_arrSet c s failedLitArrays failedLitArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hpre : FailedLitPre F0 F_cur cut c.hdr (toFullHdr c s) ext (toArrVals s) :=
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := failedLitLengthsOk_of_legacy hlen
      core := failedLitCutCoreInvW_of_legacy hlen hdm hw0
      frame_dec_ok := fun L h1 hL => by rw [hcv_s]; exact hw0.frame_dec_lt L h1 (hcl_s ▸ hL)
      mrk_zero := fun v hv => hlm.1 v (hmv ▸ hv)
      level_pos := hcl_s.symm ▸ hpos
      conflict_ok := learnConflictOkCut_of_legacy hlen hw0.cur_level_le hcf }
  refine ⟨F0, F_cur, cut, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ failedLitArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hpre, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let s0 := patchFailedLit s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ failedLitArrays, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ failedLitArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hpst.cfg_eq
  have hl' := hpst.lengths
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap
  unfold dimacsBound at hmx har hwcl
  have hte_lt : s.core.trail_end < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  have hpr_lt : s.core.propagated < 2 ^ 64 := by have := hlen.core_ok.propagated_le; omega
  have htl_lt : s.core.tmp_len < 2 ^ 64 := by have := hlen.core_ok.tmp_len_le; omega
  have hmc_lt : s.core.min_clr_len < 2 ^ 64 := by have := hlen.core_ok.min_clr_len_le; omega
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by have := hw0.cur_level_le; omega
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', s0, patchFailedLit, withHdr_core_cur_vars, hpst.cur_vars_eq]
    dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = s.core.arena_len := by
    simp only [s', s0, patchFailedLit, withHdr_core_arena_len, hpst.arena_len_eq]
    dsimp only [toFullHdr]; simp
  have hwl' : s'.core.wlen = s.core.wlen := by
    simp only [s', s0, patchFailedLit, withHdr_core_wlen, hpst.wlen_eq]
    dsimp only [toFullHdr]; simp
  have hel' : s'.scratch.extend_len = s.scratch.extend_len := by
    simp only [s', s0, patchFailedLit, withHdr_scratch_extend_len, hpst.extend_len_eq]
    dsimp only [toFullHdr]; simp
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', s0, patchFailedLit, withHdr_core_trail_end]
    exact keep_nat_eq hte_lt h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', s0, patchFailedLit, withHdr_core_propagated]
    exact keep_nat_eq hpr_lt h'.propagated
  have htl' : s'.core.tmp_len = h'.tmp_len.toNat := by
    simp only [s', s0, patchFailedLit, withHdr_core_tmp_len]
    exact keep_nat_eq htl_lt h'.tmp_len
  have hmc' : s'.core.min_clr_len = h'.min_clr_len.toNat := by
    simp only [s', s0, patchFailedLit, withHdr_core_min_clr_len]
    exact keep_nat_eq hmc_lt h'.min_clr_len
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    simp only [s', s0, patchFailedLit, withHdr_core_cur_level]
    exact keep_nat_eq hcl_lt h'.cur_level
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars :=
    congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap :=
    congrArg FullHdrCfg.arena_cap hpst.cfg_eq
  have hsc_eq : h'.scratch_cap = (toFullHdr c s).scratch_cap :=
    congrArg FullHdrCfg.scratch_cap hpst.cfg_eq
  have hmv' : h'.max_vars.toNat = c.max_vars := by rw [hmv_eq]; exact hmv
  have hac' : h'.arena_cap.toNat = c.arena_cap := by rw [hac_eq]; exact hac
  have hsc' : h'.scratch_cap.toNat = c.scratch_cap := by rw [hsc_eq]; exact hsc
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen
      (fun a => by
        cases a <;> first
          | rfl
          | exact (hl'.values_len.trans (by rw [hmv'])).trans hlen.core_ok.vals_len.symm
          | exact (hl'.mark_len.trans (by rw [hmv'])).trans hlen.core_ok.mrk_len.symm
          | exact (hl'.flags_len.trans (by rw [hmv'])).trans hlen.core_ok.flags_len.symm
          | exact (hl'.level_len.trans (by rw [hmv'])).trans hlen.core_ok.lvl_len.symm
          | exact (hl'.reason_len.trans (by rw [hmv'])).trans hlen.core_ok.rsns_len.symm
          | exact (hl'.trail_len.trans (by rw [hmv'])).trans hlen.core_ok.trl_len.symm
          | exact (hl'.trail_pos_len.trans (by rw [hmv'])).trans hlen.core_ok.trail_pos_len.symm
          | exact (hl'.tmp_lits_len.trans (by rw [hmv'])).trans hlen.core_ok.tmp_len_arr.symm
          | exact (hl'.frame_trail_len.trans (by rw [hmv'])).trans
              hlen.core_ok.frame_trail_len.symm
          | exact (hl'.frame_dec_len.trans (by rw [hmv'])).trans hlen.core_ok.frame_dec_len.symm
          | exact (hl'.repr_len.trans (by rw [hmv'])).trans hlen.core_ok.repr_len.symm
          | exact (hl'.arena_len_arr.trans (by rw [hac'])).trans hlen.core_ok.arena_len_arr.symm
          | exact (hl'.phases_len.trans (by rw [hmv'])).trans hlen.scratch_ok.phases_len.symm
          | exact (hl'.phases_target_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_target_len.symm
          | exact (hl'.phases_best_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_best_len.symm
          | exact (hl'.heap_len_arr.trans (by rw [hmv'])).trans hlen.scratch_ok.heap_len_arr.symm
          | exact (hl'.pos_len.trans (by rw [hmv'])).trans hlen.scratch_ok.pos_len.symm
          | exact (hl'.q_prev_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_prev_len.symm
          | exact (hl'.q_next_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_next_len.symm
          | exact (hl'.q_stamp_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_stamp_len.symm
          | exact (hl'.wsort_len.trans (by rw [hmv'])).trans hlen.scratch_ok.wsort_len.symm
          | exact (hl'.work_stk1_len.trans (by rw [hmv'])).trans hlen.scratch_ok.work_stk1_len.symm
          | exact (hl'.score_len.trans (by rw [hmv'])).trans hlen.scratch_ok.score_len.symm
          | exact (hl'.scratch_buf_len.trans (by rw [hsc'])).trans
              hlen.scratch_ok.scratch_buf_len.symm)
      (by rw [hcv']; exact Nat.le_refl _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal']; exact hlen.core_ok.arena_len_le)
      (by rw [hwl']; exact hlen.core_ok.wlen_le)
      (by rw [hte', hcv', ← hcv_s, ← hpst.cur_vars_eq]; exact hl'.trail_end_le)
      (by rw [hpr', hte']; exact hl'.propagated_le)
      (by rw [htl', ← hmv']; exact hl'.tmp_len_le)
      (by rw [hmc', ← hmv']; exact hl'.min_clr_len_le)
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr, hcl']
  have har_eq : s'.core.arena = s.core.arena := hpst.arena_eq
  have hfd_eq : s'.core.frame_dec = s.core.frame_dec := hpst.frame_dec_eq
  have hrefs_eq : arenaClauseRefs (toFullHdr c s') s'.core.arena =
      arenaClauseRefs (toFullHdr c s) s.core.arena := by
    rw [hhdr, har_eq]; unfold arenaClauseRefs; rw [hpst.arena_len_eq]
  have hnd' : ArenaVarsNodup (toFullHdr c s') s'.core.arena := by
    intro r hr hng
    rw [hrefs_eq] at hr
    rw [har_eq] at hng ⊢
    exact arenaVarsNodup_of_legacy hlen hnd r hr hng
  have hwat' : SparseWatchesInv F_cur (toFullHdr c s') s'.core.arena s'.core.wvec s'.core.wstk := by
    have hw_old := sparseWatchesInv_of_legacy hlen hdm hw0.watches hw0.bcp_ok
    have hcv_h : (toFullHdr c s').cur_vars = (toFullHdr c s).cur_vars := by
      rw [hhdr]; exact hpst.cur_vars_eq
    have hwl_h : (toFullHdr c s').wlen = (toFullHdr c s).wlen := by
      rw [hhdr]; exact hpst.wlen_eq
    have hoom_h : (toFullHdr c s').oom = (toFullHdr c s).oom := by
      rw [hhdr]; exact hpst.oom_eq
    have hwv_eq : s'.core.wvec = s.core.wvec := rfl
    have hws_eq : s'.core.wstk = s.core.wstk := rfl
    refine
      { bounds := by rw [hcv_h, hwl_h, hwv_eq]; exact hw_old.bounds
        pos_off := by rw [hcv_h, hwv_eq]; exact hw_old.pos_off
        disjoint := by rw [hcv_h, hwv_eq]; exact hw_old.disjoint
        no_sentinel := by rw [hcv_h, hwv_eq, hws_eq]; exact hw_old.no_sentinel
        slices := fun l hl => by
          rw [hcv_h] at hl
          rw [hwv_eq, hws_eq]
          exact sparseWatchSliceOk_congr hcv_h hrefs_eq (hw_old.slices l hl)
        srch_ok := fun r hr hng => by
          rw [hrefs_eq] at hr; rw [har_eq] at hng ⊢; exact hw_old.srch_ok r hr hng
        large_pairs_ok := fun l hl => by
          rw [hcv_h] at hl
          have hlp := hw_old.large_pairs_ok l hl
          rwa [hrefs_eq, har_eq, hoom_h, hcv_h, hwv_eq, hws_eq] }
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    intro L h1 hL
    rw [hhdr] at hL ⊢
    rw [hfd_eq, hpst.cur_vars_eq, hcv_s]
    exact hw0.frame_dec_lt L h1 (Nat.le_trans hL (hcl_s ▸ hpst.cur_level_le))
  have hlm' : FullLitMarksClear c s' :=
    ⟨fun v hv => by
      have hm0 := hpst.mrk_zero v (hmv'.symm ▸ hv)
      exact hm0,
     hlm.2⟩
  have hext' : FullExtScratchOk c s' := by
    refine ⟨fun i hi => ?_, hel'.symm ▸ hext_ok.2⟩
    have h0 := hext_ok.1 i hi
    dsimp only [fullArenaClauseRefs, fullArenaClauseRefsCore] at h0 ⊢
    change s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈
        fullArenaScanRefs s'.core.arena s'.core.arena_len 0 s'.core.arena_len
    rwa [har_eq, hal']
  have hcongr_otfs : ∀ hw : FailedLitOtfsCoreInvW F0 F_cur h' vs',
      LearnOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := fun hw => by
    have hw' : FailedLitOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
      rw [hhdr]
      exact failedLitOtfsCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
        (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
        (hin .frame_trail (by decide)) (hin .arena (by decide)) hw
    exact hw'.toLearn hnd' hwat'
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6)
    (extFrame_w2aOnly_of_rel hpst.ext_w2a) hlen'
    ⟨hpst.ret_cases, hcv', hpst.fuel_eq, rfl,
     fun hr => by
       obtain ⟨huns, ho⟩ := hpst.on_20 hr
       have ho' := hcongr_otfs ho
       exact ⟨huns,
         ⟨hlen', fullOtfsWitnessInv_of_learn hlen' hcl_hdr' hfd' ho', hlm',
          arenaVarsNodup_to_legacy hlen' ho'.arena_nodup, hext', ho'.dense_zero⟩,
         by rw [hcl', ← hcl_s]; exact hpst.cur_level_le, hpst.dense_mode_eq⟩,
     fun hr => by
       have ho' := hcongr_otfs (hpst.on_0 hr)
       exact ⟨hlen', fullOtfsWitnessInv_of_learn hlen' hcl_hdr' hfd' ho', hlm',
         arenaVarsNodup_to_legacy hlen' ho'.arena_nodup, hext', ho'.dense_zero⟩,
     fun hr => by
       obtain ⟨hsp, hlt⟩ := hpst.on_1 hr
       have hsp0 : FailedLitSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
         rw [hhdr]
         exact failedLitSparseCoreInvW_congr_vals (hin .values (by decide))
           (hin .level (by decide)) (hin .reason (by decide)) (hin .trail (by decide))
           (hin .trail_pos (by decide)) (hin .frame_trail (by decide))
           (hin .arena (by decide)) hsp
       have hsp' := hsp0.toLearn hnd' hwat'
       exact ⟨⟨hlen', fullWitnessInv_of_learnSparse hlen' hcl_hdr' hfd' hsp', hlm',
         arenaVarsNodup_to_legacy hlen' hsp'.arena_nodup, hext', hsp'.dense_zero⟩,
         by rw [hcl', ← hcl_s]; exact hlt⟩⟩
    (close_fullM6HdrMem_arrSet failedLitArrays_nodup hhdr hpst.cfg_eq hin hout hm')

/-- `1`: `kissat_restore_bump_analyzed_mode` (`17`-array `ArrSet` + M6 entailment). -/
theorem restoreBumpAnaMode_legacy_le :
    Proof.Analyze.Spec.restoreBumpAnaModeSpec.Le Spec.Analyze.restoreBumpAnaModeSpec := by
  rintro ⟨hp, allow_reasons, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨⟩, R, rfl, hcfg, hext, hlen, hmrk0, hm, hQ⟩
  obtain ⟨hmv, hac, _, _, hsc, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨_, _, _, _, _, _, hmc_s⟩ := hdr_cur_toNat_eqs c s hlen
  rw [fullM6HdrMem_eq_hdr,
    fullArrs_carve_arrSet c s restoreBumpArrays restoreBumpArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hpre : RestoreBumpPre c.hdr (toFullHdr c s) ext (toArrVals s) :=
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := restoreBumpLengthsOk_of_legacy hlen
      mrk_zero := fun v hv => hmrk0 v (hmv ▸ hv) }
  refine ⟨toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ restoreBumpArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hpre, by simpa only [sep_assoc] using hm, ?_⟩
  intro h' ext' vs' m' hpst hm'
  let s0 := patchRestoreBump s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ restoreBumpArrays, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ restoreBumpArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hpst.hdr.cfg
  have hcore_eq : s'.core = { s.core with mrk := s'.core.mrk, min_clr_len := s'.core.min_clr_len,
                                          repr := s'.core.repr } :=
    restoreBump_core_eq hpst.hdr.core hpst.values_eq hpst.flags_eq hpst.level_eq hpst.reason_eq
      hpst.tmp_lits_eq hpst.arena_eq
  have hl' := hpst.lengths
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hmc_lt : s.core.min_clr_len < 2 ^ 64 := by have := hlen.core_ok.min_clr_len_le; omega
  have hmc' : s'.core.min_clr_len = h'.min_clr_len.toNat := by
    simp only [s', s0, patchRestoreBump, withHdr_core_min_clr_len]
    exact keep_nat_eq hmc_lt h'.min_clr_len
  have hel' : s'.scratch.extend_len = s.scratch.extend_len := by
    simp only [s', s0, patchRestoreBump, withHdr_scratch_extend_len, hpst.hdr.extend_len]
    dsimp only [toFullHdr]; simp
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars :=
    congrArg FullHdrCfg.max_vars hpst.hdr.cfg
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap :=
    congrArg FullHdrCfg.arena_cap hpst.hdr.cfg
  have hsc_eq : h'.scratch_cap = (toFullHdr c s).scratch_cap :=
    congrArg FullHdrCfg.scratch_cap hpst.hdr.cfg
  have hmv' : h'.max_vars.toNat = c.max_vars := by rw [hmv_eq]; exact hmv
  have hac' : h'.arena_cap.toNat = c.arena_cap := by rw [hac_eq]; exact hac
  have hsc' : h'.scratch_cap.toNat = c.scratch_cap := by rw [hsc_eq]; exact hsc
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen
      (fun a => by
        cases a <;> first
          | rfl
          | exact (hl'.values_len.trans (by rw [hmv'])).trans hlen.core_ok.vals_len.symm
          | exact (hl'.mark_len.trans (by rw [hmv'])).trans hlen.core_ok.mrk_len.symm
          | exact (hl'.flags_len.trans (by rw [hmv'])).trans hlen.core_ok.flags_len.symm
          | exact (hl'.level_len.trans (by rw [hmv'])).trans hlen.core_ok.lvl_len.symm
          | exact (hl'.reason_len.trans (by rw [hmv'])).trans hlen.core_ok.rsns_len.symm
          | exact (hl'.tmp_lits_len.trans (by rw [hmv'])).trans hlen.core_ok.tmp_len_arr.symm
          | exact (hl'.repr_len.trans (by rw [hmv'])).trans hlen.core_ok.repr_len.symm
          | exact (hl'.arena_len_arr.trans (by rw [hac'])).trans hlen.core_ok.arena_len_arr.symm
          | exact (hl'.heap_len_arr.trans (by rw [hmv'])).trans hlen.scratch_ok.heap_len_arr.symm
          | exact (hl'.pos_len.trans (by rw [hmv'])).trans hlen.scratch_ok.pos_len.symm
          | exact (hl'.q_prev_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_prev_len.symm
          | exact (hl'.q_next_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_next_len.symm
          | exact (hl'.q_stamp_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_stamp_len.symm
          | exact (hl'.wsort_len.trans (by rw [hmv'])).trans hlen.scratch_ok.wsort_len.symm
          | exact (hl'.work_stk1_len.trans (by rw [hmv'])).trans hlen.scratch_ok.work_stk1_len.symm
          | exact (hl'.score_len.trans (by rw [hmv'])).trans hlen.scratch_ok.score_len.symm
          | exact (hl'.scratch_buf_len.trans (by rw [hsc'])).trans
              hlen.scratch_ok.scratch_buf_len.symm)
      (by rw [hcore_eq]; exact Nat.le_refl _)
      (by rw [hcore_eq]; exact hlen.core_ok.cur_vars_le)
      (by rw [hcore_eq]; exact hlen.core_ok.arena_len_le)
      (by rw [hcore_eq]; exact hlen.core_ok.wlen_le)
      (by rw [hcore_eq]; exact hlen.core_ok.trail_end_le)
      (by rw [hcore_eq]; exact hlen.core_ok.propagated_le)
      (by rw [hcore_eq]; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc', ← hmv']; exact hl'.min_clr_len_le)
  refine hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6)
    (extFrame_w2aOnly_of_rel hpst.ext_w2a) hlen'
    ⟨hcore_eq,
     fun v hv => hpst.mrk_zero v (hmv'.symm ▸ hv),
     fun hpb => by rw [hmc', hpst.probing_zero hpb]; rfl,
     fun hpb => by rw [hmc', hpst.probing_nz hpb, hmc_s],
     ⟨rfl, hel'⟩, rfl⟩
    (close_fullM6HdrMem_arrSet restoreBumpArrays_nodup hhdr hpst.hdr.cfg hin hout hm')

/-- `2`: `kissat_analyze_reason_side_literals` (`6`-array explicit-atom + M6 entailment). -/
theorem analyzeReasons_legacy_le :
    Proof.Analyze.Spec.analyzeReasonsSpec.Le Spec.Analyze.analyzeReasonsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨⟩, R, rfl, hcfg, hext, hlen, hmrk0, hm, hQ⟩
  obtain ⟨hmv, hac, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, _, _, _, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  have hpre : AnalyzeReasonsPre c.hdr (toFullHdr c s) ext s.core.mrk s.core.lvl s.core.rsns
      s.core.tmp s.core.arena s.scratch.work_stk1 :=
    { m6 := m6Geom_of_legacy hcfg hext
      max_vars_lt := hmv.symm ▸ c.hmaxv
      arena_cap_lt := hac.symm ▸ c.harena
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
      mrk_len := hmv.symm ▸ hlen.core_ok.mrk_len
      lvl_len := hmv.symm ▸ hlen.core_ok.lvl_len
      rsns_len := hmv.symm ▸ hlen.core_ok.rsns_len
      tmp_len_arr := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      ws1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      mrk_zero := fun v hv => hmrk0 v (hmv ▸ hv) }
  rw [fullM6HdrMem_open c ext s [.mrk, .lvl, .rsns, .tmp, .arena, .work_stk1] (by decide) R] at hm
  dsimp only [sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  refine ⟨toFullHdr c s, ext, s.core.mrk, s.core.lvl, s.core.rsns, s.core.tmp, s.core.arena,
    s.scratch.work_stk1, hole c s [.mrk, .lvl, .rsns, .tmp, .arena, .work_stk1] ⋆ R,
    hpre, ?_, ?_⟩
  · simp only [AnalyzeReasonsMem, sep_assoc] at hm ⊢
    exact hm
  intro mcl' ticks' ext' mrk' ws1' m' h' hpst hm'
  let s' : FullState :=
    { core := { s.core with mrk := mrk', min_clr_len := mcl'.toNat }
      scratch := { s.scratch with work_stk1 := ws1', search_ticks := ticks' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .min_clr_len rfl c s mcl'
    have h2 := toFullHdr_setWord .search_ticks rfl c (HdrWordField.min_clr_len.set s mcl') ticks'
    simpa only [FullHdr.setWord, HdrWordField.set, analyzeReasonsHdr, s', h'] using
      (h1 ▸ h2).symm
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen
      (fun a => by
        cases a <;> first
          | exact hpst.mrk_len
          | exact hpst.ws1_len
          | rfl)
      (hmc_le := hmv ▸ hpst.mcl_le)
  refine hQ () ext' s' m' (m6HdrExtOk_of_m6Geom hpst.m6)
    (extFrame_w2aOnly_of_rel hpst.ext_w2a) hlen'
    ⟨rfl,
     fun v hv => hpst.mrk_zero v (hmv.symm ▸ hv),
     fun hpb => by
       have ⟨h1, h2⟩ := hpst.probing_zero hpb
       exact ⟨hcv ▸ h1, fun k hk => hcv ▸ h2 k hk⟩,
     fun hpb => by
       change mcl'.toNat = s.core.min_clr_len
       rw [hpst.probing_nz hpb, hmc],
     ⟨rfl, rfl⟩, rfl⟩ ?_
  have hhole : hole c s' [.mrk, .lvl, .rsns, .tmp, .arena, .work_stk1] =
      hole c s [.mrk, .lvl, .rsns, .tmp, .arena, .work_stk1] :=
    hole_congr fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl
  rw [fullM6HdrMem_open c ext' s' [.mrk, .lvl, .rsns, .tmp, .arena, .work_stk1] (by decide) R]
  dsimp only [sepL_with, List.map, arrAt, ArrayField.ptr, ArrayField.get, ArrayField.elemTy]
  rw [hsub, hhole]
  rw [← hhdr_eq] at hm'
  simp only [AnalyzeReasonsMem, sep_assoc] at hm' ⊢
  exact hm'

/-- Shared entailment core for `kissat_analyze_core` and `kissat_analyze` (`35`-array `ArrSet`
+ M6). -/
private theorem analyze_legacy_le_core
    {a : Tup Val [i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : Proof.Analyze.Spec.analyzeSpec a m Q X) :
    Spec.Analyze.analyzeSpec a m Q X := by
  rcases a with ⟨hp, ⟨⟩⟩
  obtain ⟨c, ext, s, ⟨F0, F_cur⟩, R, rfl, hcfg, hext, _, ⟨hoom, hsp, hcf⟩, hm, hQ⟩ := hs
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hsp
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  rw [fullM6HdrMem_eq_hdr,
    fullArrs_carve_arrSet c s analyzeArrays analyzeArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hsp_w : AnalyzeSparseInvW F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) :=
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := analyzeLengthsOk_of_legacy hlen hext_ok.2
      core := reduceSparseCoreInvW_of_legacy hlen hdm hnd hext_ok.1 hw0
      frame_dec_ok := fun L h1 hL => by rw [hcv_s]; exact hw0.frame_dec_lt L h1 (hcl_s ▸ hL)
      mrk_zero := fun v hv => hlm.1 v (hmv ▸ hv)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }
  refine ⟨F0, F_cur, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ analyzeArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    ⟨hoom, hsp_w, learnConflictOkW_of_legacy hlen hcf⟩, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let s0 := patchAnalyze s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ analyzeArrays, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ analyzeArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hpst.cfg_eq
  have hotfs_w := hpst.otfsInvW
  have hl' := hotfs_w.lengths
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap; have hecl := c.hext
  unfold dimacsBound at hmx har hwcl hecl
  have hal_lt : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
  have hwl_lt : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
  have hte_lt : s.core.trail_end < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  have hpr_lt : s.core.propagated < 2 ^ 64 := by have := hlen.core_ok.propagated_le; omega
  have htl_lt : s.core.tmp_len < 2 ^ 64 := by have := hlen.core_ok.tmp_len_le; omega
  have hmc_lt : s.core.min_clr_len < 2 ^ 64 := by have := hlen.core_ok.min_clr_len_le; omega
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by have := hw0.cur_level_le; omega
  have hel_lt : s.scratch.extend_len < 2 ^ 64 := by have := hext_ok.2; omega
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', s0, patchAnalyze, withHdr_core_cur_vars, hpst.cur_vars_eq]
    dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', s0, patchAnalyze, withHdr_core_arena_len]; exact keep_nat_eq hal_lt h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', s0, patchAnalyze, withHdr_core_wlen]; exact keep_nat_eq hwl_lt h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', s0, patchAnalyze, withHdr_core_trail_end]; exact keep_nat_eq hte_lt h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', s0, patchAnalyze, withHdr_core_propagated]
    exact keep_nat_eq hpr_lt h'.propagated
  have htl' : s'.core.tmp_len = h'.tmp_len.toNat := by
    simp only [s', s0, patchAnalyze, withHdr_core_tmp_len]; exact keep_nat_eq htl_lt h'.tmp_len
  have hmc' : s'.core.min_clr_len = h'.min_clr_len.toNat := by
    simp only [s', s0, patchAnalyze, withHdr_core_min_clr_len]
    exact keep_nat_eq hmc_lt h'.min_clr_len
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    simp only [s', s0, patchAnalyze, withHdr_core_cur_level]; exact keep_nat_eq hcl_lt h'.cur_level
  have hel' : s'.scratch.extend_len = h'.extend_len.toNat := by
    simp only [s', s0, patchAnalyze, withHdr_scratch_extend_len]
    exact keep_nat_eq hel_lt h'.extend_len
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars :=
    congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap :=
    congrArg FullHdrCfg.arena_cap hpst.cfg_eq
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap :=
    congrArg FullHdrCfg.wcap hpst.cfg_eq
  have hdc_eq : h'.delayed_cap = (toFullHdr c s).delayed_cap :=
    congrArg FullHdrCfg.delayed_cap hpst.cfg_eq
  have hsc_eq : h'.scratch_cap = (toFullHdr c s).scratch_cap :=
    congrArg FullHdrCfg.scratch_cap hpst.cfg_eq
  have hrc_eq : h'.red_cap = (toFullHdr c s).red_cap :=
    congrArg FullHdrCfg.red_cap hpst.cfg_eq
  have hec_eq : h'.extend_cap = (toFullHdr c s).extend_cap :=
    congrArg FullHdrCfg.extend_cap hpst.cfg_eq
  have hmv' : h'.max_vars.toNat = c.max_vars := by rw [hmv_eq]; exact hmv
  have hac' : h'.arena_cap.toNat = c.arena_cap := by rw [hac_eq]; exact hac
  have hwc' : h'.wcap.toNat = c.wcap := by rw [hwc_eq]; exact hwc
  have hdc' : h'.delayed_cap.toNat = c.delayed_cap := by rw [hdc_eq]; exact hdc
  have hsc' : h'.scratch_cap.toNat = c.scratch_cap := by rw [hsc_eq]; exact hsc
  have hrc' : h'.red_cap.toNat = c.red_cap := by rw [hrc_eq]; exact hrc
  have hec' : h'.extend_cap.toNat = c.extend_cap := by rw [hec_eq]; exact hec
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen
      (fun a => by
        cases a <;> first
          | rfl
          | exact (hl'.values_len.trans (by rw [hmv'])).trans hlen.core_ok.vals_len.symm
          | exact (hl'.lit_mark_len.trans (by rw [hmv'])).trans hlen.core_ok.lit_mark_len.symm
          | exact (hl'.mark_len.trans (by rw [hmv'])).trans hlen.core_ok.mrk_len.symm
          | exact (hl'.flags_len.trans (by rw [hmv'])).trans hlen.core_ok.flags_len.symm
          | exact (hl'.level_len.trans (by rw [hmv'])).trans hlen.core_ok.lvl_len.symm
          | exact (hl'.reason_len.trans (by rw [hmv'])).trans hlen.core_ok.rsns_len.symm
          | exact (hl'.trail_len.trans (by rw [hmv'])).trans hlen.core_ok.trl_len.symm
          | exact (hl'.trail_pos_len.trans (by rw [hmv'])).trans hlen.core_ok.trail_pos_len.symm
          | exact (hl'.tmp_lits_len.trans (by rw [hmv'])).trans hlen.core_ok.tmp_len_arr.symm
          | exact (hl'.min_clr_len_arr.trans (by rw [hmv'])).trans
              hlen.core_ok.min_clr_len_arr.symm
          | exact (hl'.frame_trail_len.trans (by rw [hmv'])).trans
              hlen.core_ok.frame_trail_len.symm
          | exact (hl'.frame_dec_len.trans (by rw [hmv'])).trans hlen.core_ok.frame_dec_len.symm
          | exact (hl'.watch_vec_len.trans (by rw [hmv'])).trans hlen.core_ok.wvec_len.symm
          | exact (hl'.repr_len.trans (by rw [hmv'])).trans hlen.core_ok.repr_len.symm
          | exact (hl'.arena_len_arr.trans (by rw [hac'])).trans hlen.core_ok.arena_len_arr.symm
          | exact (hl'.watch_stk_len.trans (by rw [hwc'])).trans hlen.core_ok.wstk_len_arr.symm
          | exact (hl'.phases_len.trans (by rw [hmv'])).trans hlen.scratch_ok.phases_len.symm
          | exact (hl'.phases_target_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_target_len.symm
          | exact (hl'.phases_best_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_best_len.symm
          | exact (hl'.walk_best_len.trans (by rw [hmv'])).trans hlen.scratch_ok.walk_best_len.symm
          | exact (hl'.heap_len_arr.trans (by rw [hmv'])).trans hlen.scratch_ok.heap_len_arr.symm
          | exact (hl'.pos_len.trans (by rw [hmv'])).trans hlen.scratch_ok.pos_len.symm
          | exact (hl'.shrink_stk_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.shrink_stk_len.symm
          | exact (hl'.q_prev_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_prev_len.symm
          | exact (hl'.q_next_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_next_len.symm
          | exact (hl'.q_stamp_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_stamp_len.symm
          | exact (hl'.wsort_len.trans (by rw [hmv'])).trans hlen.scratch_ok.wsort_len.symm
          | exact (hl'.work_stk1_len.trans (by rw [hmv'])).trans hlen.scratch_ok.work_stk1_len.symm
          | exact (hl'.work_stk2_len.trans (by rw [hmv'])).trans hlen.scratch_ok.work_stk2_len.symm
          | exact (hl'.score_len.trans (by rw [hmv'])).trans hlen.scratch_ok.score_len.symm
          | exact hl'.last_learned_len.trans hlen.scratch_ok.last_learned_len.symm
          | exact (hl'.delayed_len_arr.trans (by rw [hdc'])).trans
              hlen.scratch_ok.delayed_len_arr.symm
          | exact (hl'.red_refs_len.trans (by rw [hrc'])).trans hlen.scratch_ok.red_refs_len.symm
          | exact (hl'.extend_stk_len.trans (by rw [hec'])).trans
              hlen.scratch_ok.extend_stk_len.symm
          | exact (hl'.scratch_buf_len.trans (by rw [hsc'])).trans
              hlen.scratch_ok.scratch_buf_len.symm)
      (by rw [hcv']; exact Nat.le_refl _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal', ← hac']; exact hl'.arena_len_le)
      (by rw [hwl', ← hwc']; exact hl'.wlen_le)
      (by rw [hte', hcv', ← hcv_s, ← hpst.cur_vars_eq]; exact hl'.trail_end_le)
      (by rw [hpr', hte']; exact hl'.propagated_le)
      (by rw [htl', ← hmv']; exact hl'.tmp_len_le)
      (by rw [hmc', ← hmv']; exact hl'.min_clr_len_le)
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr, hcl']
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr]; exact hotfs_w.frame_dec_ok
  have hlm' : FullLitMarksClear c s' :=
    ⟨fun v hv => hotfs_w.mrk_zero v (hmv'.symm ▸ hv),
     fun l hl => hotfs_w.lit_mark_zero l (hmv'.symm ▸ hl)⟩
  have hll' : FullLastLearnedWf s' := by
    refine lastLearnedWf_to_legacy hlen' ?_
    rw [hhdr]; exact hotfs_w.last_learned
  have hext' : FullExtScratchOk c s' := ⟨hll', by rw [hel', ← hec']; exact hl'.extend_len_le⟩
  have hotfs_core' : LearnOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact learnOtfsCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hotfs_w.core
  have hotfs_leg : FullOtfsInvW c F0 F_cur s' :=
    ⟨hlen', fullOtfsWitnessInv_of_learn hlen' hcl_hdr' hfd' hotfs_core', hlm',
     arenaVarsNodup_to_legacy hlen' hotfs_core'.arena_nodup, hext', hotfs_core'.dense_zero⟩
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hotfs_w.m6) trivial hlen'
    ⟨hpst.ret_cases, hcv', hpst.fuel_le, hpst.work_stk2_eq,
     fun hr => by
       obtain ⟨huns, _, hcl_le, hdm'⟩ := hpst.on_20 hr
       exact ⟨huns, hotfs_leg, by rw [hcl', ← hcl_s]; exact hcl_le, hdm'⟩,
     fun _ => hotfs_leg,
     fun hr => by
       obtain ⟨hsp', hlt⟩ := hpst.on_1 hr
       have hsp_core' : LearnSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
         rw [hhdr]
         exact learnSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
           (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
           (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
           (hin .watch_stk (by decide)) (ReduceSparseCoreInvW.toLearnSparse hsp'.core)
       exact ⟨⟨hlen', fullWitnessInv_of_learnSparse hlen' hcl_hdr' hfd' hsp_core', hlm',
         arenaVarsNodup_to_legacy hlen' hsp_core'.arena_nodup, hext', hsp_core'.dense_zero⟩,
         by rw [hcl', ← hcl_s]; exact hlt⟩⟩
    (close_fullM6HdrMem_arrSet analyzeArrays_nodup hhdr hpst.cfg_eq hin hout hm')

/-- `3`: `kissat_analyze_core` (`35`-array `ArrSet` + M6 entailment). -/
theorem analyzeCore_legacy_le :
    Proof.Analyze.Spec.analyzeSpec.Le Spec.Analyze.analyzeCoreSpec :=
  fun _ _ _ _ hs => analyze_legacy_le_core hs

/-- `4`: `kissat_analyze` (`35`-array `ArrSet` + M6 entailment). -/
theorem analyze_legacy_le :
    Proof.Analyze.Spec.analyzeSpec.Le Spec.Analyze.analyzeSpec :=
  fun _ _ _ _ hs => analyze_legacy_le_core hs

/-- Row-wise refinement across all `5` rows of `Proof.Analyze.Spec.specs` vs
`Spec.Analyze.specs`. -/
theorem analyze_specRowsLe :
    SpecRowsLe Proof.Analyze.Spec.specs Spec.Analyze.specs :=
  .cons (SpecEntryLe.of_same anaFailedLit_legacy_le) <|
  .cons (SpecEntryLe.of_same restoreBumpAnaMode_legacy_le) <|
  .cons (SpecEntryLe.of_same analyzeReasons_legacy_le) <|
  .cons (SpecEntryLe.of_same analyzeCore_legacy_le) <|
  .cons (SpecEntryLe.of_same analyze_legacy_le) .nil

/-! ## 6. Single-Line `#print axioms` (`<= std3`) -/

#print axioms analyze_specs_length
#print axioms analyze_specs_sigs
#print axioms anaFailedLit_legacy_le
#print axioms restoreBumpAnaMode_legacy_le
#print axioms analyzeReasons_legacy_le
#print axioms analyzeCore_legacy_le
#print axioms analyze_legacy_le
#print axioms analyze_specRowsLe

end LeanQbeTest.T.KissatAnalyzeSpecTest
