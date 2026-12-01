/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Lucky
import LeanQbe.T.Examples.Kissat.Src.Lucky
import LeanQbe.T.Examples.Kissat.Proof.Lucky.Spec
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Parity & Legacy Entailment Verification for `Spec.Lucky` (`KissatLuckySpecTest`)

Verifies:
1. `Spec.Lucky.specs.length = Src.Lucky.fns.length` (`4`) and signature parity
   (`lucky_specs_sigs`).
2. `LegacyBridge` / `LegacyBridgeArrSet` / `LegacyBridgeM6` entailment (`oldSpec.Le newSpec`)
   across all `4/4` functions in `Src.Lucky.fns`, plus row-wise `lucky_specRowsLe : SpecRowsLe
   Proof.Lucky.Spec.specs Spec.Lucky.specs`.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatLuckySpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity (`4` Functions) -/

theorem lucky_specs_length :
    Spec.Lucky.specs.length = Src.Lucky.fns.length := rfl

theorem lucky_specs_sigs :
    Spec.Lucky.specs.map SpecEntry.sig = Src.Lucky.fns.map Fn.sig := rfl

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
  rw [← arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal] at hr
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
  dsimp only at h0 ⊢
  change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s.core
  rwa [← arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal]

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

/-! ## 3. Sparse Witness & Lengths Bridges (`of_legacy`, `congr_vals`, `to_legacy`) -/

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

private theorem reduceSparseCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk) (hll : vs₂.last_learned = vs₁.last_learned)
    (hw : ReduceSparseCoreInvW F0 F_cur h vs₁) : ReduceSparseCoreInvW F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    dense_zero := hw.dense_zero
    arena := har.symm ▸ hw.arena
    arena_nodup := har.symm ▸ hw.arena_nodup
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    last_learned := har.symm ▸ hll.symm ▸ hw.last_learned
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

private theorem fullWitnessInv_of_reduceSparse {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw : ReduceSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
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
      reason_inv := fun idx hidx hne => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx) hne
        dsimp only [toArrVals] at hrs
        rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem := fun idx hidx hne hlg =>
        hw.reason_lit_mem idx (hte.symm ▸ hidx) hne hlg }

private theorem luckyLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext_le : s.scratch.extend_len ≤ c.extend_cap) :
    LuckyLengthsOk (toFullHdr c s) (toArrVals s) := by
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
      shrink_stk_len := hmv.symm ▸ hlen.scratch_ok.shrink_stk_len
      tarjan_mark_len := hmv.symm ▸ hlen.scratch_ok.tarjan_mark_len
      tarjan_reach_len := hmv.symm ▸ hlen.scratch_ok.tarjan_reach_len }

private theorem luckySparseInv_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (hsp : FullSparseInv c F0 s) :
    LuckySparseInv F0 c.hdr (toFullHdr c s) ext (toArrVals s) := by
  obtain ⟨⟨hlen, F_cur, hw0⟩, hlm, hnd, hext_ok, hdm⟩ := hsp
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw0.cur_level_le
  exact ⟨F_cur,
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := luckyLengthsOk_of_legacy hlen hext_ok.2
      core := reduceSparseCoreInvW_of_legacy hlen hdm hnd hext_ok.1 hw0
      frame_dec_ok := fun L h1 hL => by
        rw [hcv]; exact hw0.frame_dec_lt L h1 (hcl ▸ hL)
      mark_zero := fun v hv => hlm.1 v (hmv ▸ hv)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }⟩

/-! ## 4. Array-Patch Reconstructor, `ArrSet` Close & Shared Postcondition Bridge -/

private def patchLucky (s : FullState) (vs' : ArrVals) : FullState :=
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
        work_stk1 := vs'.work_stk1, work_stk2 := vs'.work_stk2
        tarjan_mark := vs'.tarjan_mark, tarjan_reach := vs'.tarjan_reach
        score := vs'.score, last_learned := vs'.last_learned, delayed := vs'.delayed
        red_refs := vs'.red_refs, extend_stk := vs'.extend_stk
        scratch_buf := vs'.scratch_buf } }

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

private theorem luckyScanPost_to_legacy {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    {r : BitVec 64} {h' : FullHdr} {ext' : List (BitVec 64)} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hsp : FullSparseInv c F0 s)
    (hpst : LuckyScanPost F0 c.hdr (toFullHdr c s) h' ext' vs' r)
    (hm' : (LuckyMem c.hdr h' ext' vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ luckyArrays)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    let s' := (patchLucky s vs').withHdr h'
    M6HdrExtOk ext' ∧ s'.LengthsOk c ∧
    s'.core.fuel = h'.fuel ∧ s'.core.probing = h'.probing ∧
    (r = 0#64 ∨ r = 2#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    s'.core.fuel.toNat ≤ s.core.fuel.toNat ∧
    (r = 20#64 → F0.Unsat) ∧
    (r = 0#64 ∨ r = 2#64 → FullSparseInv c F0 s' ∧ s'.core.cur_level = 0) ∧
    (r = 10#64 → s'.scratch.extend_len ≤ c.extend_cap) ∧
    (FullM6HdrMem c ext' s' ⋆ R) m' := by
  obtain ⟨⟨hlen, _, hw0⟩, _, _, hext_ok, _⟩ := hsp
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  let s0 := patchLucky s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ luckyArrays, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ luckyArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hpst.cfg_eq
  have hl' := hpst.lengths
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
    simp only [s', s0, patchLucky, withHdr_core_cur_vars, hpst.cur_vars_eq]
    dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', s0, patchLucky, withHdr_core_arena_len]; exact keep_nat_eq hal_lt h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', s0, patchLucky, withHdr_core_wlen]; exact keep_nat_eq hwl_lt h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', s0, patchLucky, withHdr_core_trail_end]; exact keep_nat_eq hte_lt h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', s0, patchLucky, withHdr_core_propagated]; exact keep_nat_eq hpr_lt h'.propagated
  have htl' : s'.core.tmp_len = h'.tmp_len.toNat := by
    simp only [s', s0, patchLucky, withHdr_core_tmp_len]; exact keep_nat_eq htl_lt h'.tmp_len
  have hmc' : s'.core.min_clr_len = h'.min_clr_len.toNat := by
    simp only [s', s0, patchLucky, withHdr_core_min_clr_len]
    exact keep_nat_eq hmc_lt h'.min_clr_len
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    simp only [s', s0, patchLucky, withHdr_core_cur_level]; exact keep_nat_eq hcl_lt h'.cur_level
  have hel' : s'.scratch.extend_len = h'.extend_len.toNat := by
    simp only [s', s0, patchLucky, withHdr_scratch_extend_len]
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
          | exact (hl'.tarjan_mark_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.tarjan_mark_len.symm
          | exact (hl'.tarjan_reach_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.tarjan_reach_len.symm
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
  have hfuel_eq : s'.core.fuel = h'.fuel := by simp [s', s0, patchLucky]
  have hprobe_eq : s'.core.probing = h'.probing := by simp [s', s0, patchLucky]
  have hext_le' : s'.scratch.extend_len ≤ c.extend_cap := by
    rw [hel', ← hec']; exact hl'.extend_len_le
  refine ⟨m6HdrExtOk_of_m6Geom hpst.m6, hlen', hfuel_eq, hprobe_eq, hpst.ret_cases,
    hfuel_eq.symm ▸ hpst.fuel_le, hpst.unsat_of_20, ?_, fun _ => hext_le',
    close_fullM6HdrMem_arrSet luckyArrays_nodup hhdr hpst.cfg_eq hin hout
      (by simpa only [LuckyMem, sep_assoc] using hm')⟩
  intro h02
  obtain ⟨⟨F_cur', hinv'⟩, hcl0'⟩ := hpst.on_02 h02
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr, hcl']
  have hcore' : ReduceSparseCoreInvW F0 F_cur' (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact reduceSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) (hin .last_learned (by decide)) hinv'.core
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr]; exact hinv'.frame_dec_ok
  have hll' : FullLastLearnedWf s' :=
    lastLearnedWf_to_legacy hlen' (by rw [hhdr]; exact hinv'.core.last_learned)
  have hsp' : FullSparseInv c F0 s' :=
    ⟨⟨hlen', F_cur', fullWitnessInv_of_reduceSparse hlen' hcl_hdr' hfd' hcore'⟩,
     ⟨fun v hv => hinv'.mark_zero v (hmv'.symm ▸ hv),
      fun l hl => hinv'.lit_mark_zero l (hmv'.symm ▸ hl)⟩,
     arenaVarsNodup_to_legacy hlen' hcore'.arena_nodup,
     ⟨hll', hext_le'⟩, hcore'.dense_zero⟩
  exact ⟨hsp', by rw [hcl', hcl0']; rfl⟩

/-! ## 5. All `4/4` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_lucky_order` (`3`-array explicit-atom entailment). -/
theorem luckyOrder_legacy_le :
    Proof.Lucky.Spec.luckyOrdSpec.Le Spec.Lucky.luckyOrderSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hmx := c.hmaxv; have hex := c.hext; unfold dimacsBound at hmx hex
  have hok : LuckyOrderOk (toFullHdr c s) s.scratch.tarjan_reach s.scratch.tarjan_mark
      s.scratch.extend_stk :=
    { max_vars_lt := hmv.symm ▸ c.hmaxv
      extend_cap_lt := hec.symm ▸ c.hext
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      ord_len := by rw [hmv, hlen.scratch_ok.tarjan_reach_len]; omega
      ord_lt := by rw [hlen.scratch_ok.tarjan_reach_len]; omega
      tmk_len := by rw [hmv, hlen.scratch_ok.tarjan_mark_len]; omega
      tmk_lt := by rw [hlen.scratch_ok.tarjan_mark_len]; omega
      ext_len := by rw [hec, hlen.scratch_ok.extend_stk_len]; omega
      ext_lt := by rw [hlen.scratch_ok.extend_stk_len]; omega }
  legacy_open [.tarjan_reach, .tarjan_mark, .extend_stk] at hm
  refine ⟨toFullHdr c s, s.scratch.tarjan_reach, s.scratch.tarjan_mark, s.scratch.extend_stk,
    hole c s [.tarjan_reach, .tarjan_mark, .extend_stk] ⋆ R, hok, ?_, ?_⟩
  · simp only [LuckyOrderMem, sep_assoc] at hm ⊢
    exact hm
  intro n ord' tmk' m' hord_len htmk_len hn_le hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with tarjan_reach := ord', tarjan_mark := tmk' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok,
     { hlen.scratch_ok with
       tarjan_reach_len := hord_len.trans hlen.scratch_ok.tarjan_reach_len
       tarjan_mark_len := htmk_len.trans hlen.scratch_ok.tarjan_mark_len }⟩
  refine hQ (n, ()) s' m' hlen' ⟨rfl, hcv ▸ hn_le, rfl, rfl⟩ ?_
  simp only [LuckyOrderMem, sep_assoc] at hm'
  legacy_close [.tarjan_reach, .tarjan_mark, .extend_stk] (s := s') at hm'

/-- `1`: `kissat_lucky_scan` (`37`-array `ArrSet` + M6 entailment). -/
theorem luckyScan_legacy_le :
    Proof.Lucky.Spec.luckyScanSpec.Le Spec.Lucky.luckyScanSpec := by
  rintro ⟨hp, pos_mode, fwd, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, _, ⟨hsp, hcl0⟩, hm, hQ⟩
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s luckyArrays luckyArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  refine ⟨F0, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ luckyArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    luckySparseInv_of_legacy hcfg hext hsp, hcl_bv,
    by simpa only [LuckyMem, sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  obtain ⟨hext', hlen', _, _, hret, hfuel, h20, h02, h10, hm_cl⟩ :=
    luckyScanPost_to_legacy hsp hpst hm'
  exact hQ (r, ()) ext' ((patchLucky s vs').withHdr h') m' hext' trivial hlen'
    ⟨hret, hfuel, h20, h02, h10⟩ hm_cl

/-- `2`: `kissat_lucky_polar` (`5`-array read-only explicit-atom entailment). -/
theorem luckyPolar_legacy_le :
    Proof.Lucky.Spec.luckyPolarSpec.Le Spec.Lucky.luckyPolarSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  obtain ⟨hmv, hac, hwc, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hok : LuckyPolarOk (toFullHdr c s) s.core.vals s.core.flags s.core.arena
      s.core.wvec s.core.wstk :=
    { max_vars_lt := hmv.symm ▸ c.hmaxv
      arena_cap_lt := hac.symm ▸ c.harena
      wcap_lt := hwc.symm ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      fl_len := hmv.symm ▸ hlen.core_ok.flags_len
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr }
  have hm0 := hm
  legacy_open [.vals, .flags, .arena, .wvec, .wstk] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.core.flags, s.core.arena, s.core.wvec, s.core.wstk,
    hole c s [.vals, .flags, .arena, .wvec, .wstk] ⋆ R, hok, ?_, ?_⟩
  · simp only [LuckyPolarMem, sep_assoc] at hm ⊢
    exact hm
  intro r hr
  exact hQ (r, ()) s m hlen ⟨rfl, hr⟩ hm0

/-- `3`: `kissat_lucky` (`37`-array `ArrSet` + M6 entailment). -/
theorem lucky_legacy_le :
    Proof.Lucky.Spec.luckySpec.Le Spec.Lucky.luckySpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, _, hsp, hm, hQ⟩
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s luckyArrays luckyArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  refine ⟨F0, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ luckyArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    luckySparseInv_of_legacy hcfg hext hsp,
    by simpa only [LuckyMem, sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  obtain ⟨hext', hlen', _, hprobe_eq, hret, hfuel, h20, h02, h10, hm_cl⟩ :=
    luckyScanPost_to_legacy hsp hpst.toLuckyScanPost hm'
  exact hQ (r, ()) ext' ((patchLucky s vs').withHdr h') m' hext' trivial hlen'
    ⟨hret, hfuel, hprobe_eq.trans hpst.probing_zero, h20, h02, h10⟩ hm_cl

/-- Row-wise refinement across all `4` rows of `Proof.Lucky.Spec.specs` vs
`Spec.Lucky.specs`. -/
theorem lucky_specRowsLe :
    SpecRowsLe Proof.Lucky.Spec.specs Spec.Lucky.specs :=
  .cons (SpecEntryLe.of_same luckyOrder_legacy_le) <|
  .cons (SpecEntryLe.of_same luckyScan_legacy_le) <|
  .cons (SpecEntryLe.of_same luckyPolar_legacy_le) <|
  .cons (SpecEntryLe.of_same lucky_legacy_le) .nil

/-! ## 6. Single-Line `#print axioms` (`<= std3`) -/

#print axioms lucky_specs_length
#print axioms lucky_specs_sigs
#print axioms luckyOrder_legacy_le
#print axioms luckyScan_legacy_le
#print axioms luckyPolar_legacy_le
#print axioms lucky_legacy_le
#print axioms lucky_specRowsLe

end LeanQbeTest.T.KissatLuckySpecTest
