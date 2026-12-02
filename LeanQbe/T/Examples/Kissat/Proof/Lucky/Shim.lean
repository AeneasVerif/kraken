/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Analyze.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Lucky.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Stage-2a Legacy Bridge & Callee Adapters for `Proof.Lucky.Cert` (`Proof.Lucky.Shim`)

Bridges legacy `FullMem` / `FullM6HdrMem` contracts (`Proof.Lucky.Spec`, `Proof.Backtrack.Spec`,
`Proof.PropSearch.Spec`, `Proof.Analyze.Spec`) to the small-footprint FrameCalc WP proofs in
`Proofs.Lucky.*` via the framed extra-array predicate `luckyExtraFrame c`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Lucky.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Proofs.Lucky
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Arena/Watch Projection Equalities & `toFullHdr`/`withHdr` Helpers -/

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

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

private theorem toFullHdr_cfgEq (c : FullCfg) (s₁ s₂ : FullState) :
    (toFullHdr c s₁).CfgEq (toFullHdr c s₂) := rfl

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

private theorem watchLargePairs_eq_arena {wstk : List (BitVec 32)} :
    ∀ rem p : Nat,
      Proof.Spec.watchLargePairs wstk p rem = Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _ => rfl
  | r + 1, p => by
    unfold Proof.Spec.watchLargePairs Spec.Arena.arenaWatchLargePairs
    by_cases hfl : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl | succ r' => exact congrArg _ (watchLargePairs_eq_arena r' (p + 2))
    · simp only [hfl, ↓reduceIte]; exact watchLargePairs_eq_arena r (p + 1)

private theorem sparseWatchesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : Proof.Spec.ModeWatchesInv F_cur s.core) (hb : Proof.Spec.FullBcpInv s.core) :
    SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk := by
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte] at h
  exact
    { bounds := by
        rw [hcv, hwl]; exact h.layout.bounds, pos_off := by rw [hcv]; exact h.layout.pos_off
      disjoint := by
        rw [hcv]; exact h.layout.disjoint, no_sentinel := by rw [hcv]; exact h.layout.no_sentinel
      slices := fun l hl => sparseWatchSliceOk_of_legacy hlen (h.slices l (hcv ▸ hl))
      srch_ok := fun r hr hng => by
        rw [hrefs] at hr; exact hb.srch_ok r hr (by
            simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)
      large_pairs_ok := fun l hl => by
        obtain ⟨hnd, hall⟩ := hb.watch_ok hdm l (hcv ▸ hl); rw [← watchLargePairs_eq_arena]
        refine ⟨by
            simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hnd,
              fun pr hmem => ?_⟩
        have hmem' : pr ∈ Proof.Spec.watchLargePairs s.core.wstk (fullWatchOffCore s.core l)
          (fullWatchSizeCore s.core l) := by
          simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
        obtain ⟨h1, h2, h3⟩ := hall pr hmem'
        exact ⟨hcv ▸ h1, hrefs ▸ h2, fun hoom hng => h3 hoom (by
            simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩ }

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

/-! ## 2. Sparse / OTFS / Conflict / Lengths Bridges -/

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
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    dense_zero := hw.dense_zero, arena := har.symm ▸ hw.arena
    arena_nodup := har.symm ▸ hw.arena_nodup
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    last_learned := har.symm ▸ hll.symm ▸ hw.last_learned
    cur_level_le := hw.cur_level_le, trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup, vals_domain := hva.symm ▸ hw.vals_domain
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

private theorem learnOtfsCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hlen : s.LengthsOk c)
    (hdm : s.core.dense_mode = 0#64) (hnd : FullArenaVarsNodup s)
    (hw : FullOtfsWitnessInv c F0 F_cur s.core) :
    LearnOtfsCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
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
        exact hw.reason_lit_mem_below idx hidx hlv hne hlg }

private theorem learnOtfsCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : LearnOtfsCoreInvW F0 F_cur h vs₁) : LearnOtfsCoreInvW F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    dense_zero := hw.dense_zero, arena := har.symm ▸ hw.arena
    arena_nodup := har.symm ▸ hw.arena_nodup
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    cur_level_le := hw.cur_level_le, trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup, vals_domain := hva.symm ▸ hw.vals_domain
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
      bcp_ok :=
        { srch_ok := fun r hr hng => hw.watches.srch_ok r (hrefs ▸ hr) hng
          watch_ok := fun _ l hl => by
            obtain ⟨hnd, hall⟩ := hw.watches.large_pairs_ok l (hcv.symm ▸ hl)
            dsimp only [toArrVals] at hnd hall; rw [watchLargePairs_eq_arena]
            refine ⟨by
                simpa only [fullWatchOffCore, fullWatchSizeCore, watchOff, watchSize] using hnd,
                  fun pr hmem => ?_⟩
            have hmem' : pr ∈ Spec.Arena.arenaWatchLargePairs s'.core.wstk
                (watchOff s'.core.wvec l) (watchSize s'.core.wvec l) := by
              simpa only [fullWatchOffCore, fullWatchSizeCore, watchOff, watchSize] using hmem
            obtain ⟨h1, h2, h3⟩ := hall pr hmem'
            exact ⟨hcv ▸ h1, hrefs ▸ h2, fun hoom hng => h3 hoom hng⟩ }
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

private theorem fullOtfsWitnessInv_of_learnOtfs {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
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
      bcp_ok :=
        { srch_ok := fun r hr hng => hw.watches.srch_ok r (hrefs ▸ hr) hng
          watch_ok := fun _ l hl => by
            obtain ⟨hnd, hall⟩ := hw.watches.large_pairs_ok l (hcv.symm ▸ hl)
            dsimp only [toArrVals] at hnd hall; rw [watchLargePairs_eq_arena]
            refine ⟨by
                simpa only [fullWatchOffCore, fullWatchSizeCore, watchOff, watchSize] using hnd,
                  fun pr hmem => ?_⟩
            have hmem' : pr ∈ Spec.Arena.arenaWatchLargePairs s'.core.wstk
                (watchOff s'.core.wvec l) (watchSize s'.core.wvec l) := by
              simpa only [fullWatchOffCore, fullWatchSizeCore, watchOff, watchSize] using hmem
            obtain ⟨h1, h2, h3⟩ := hall pr hmem'
            exact ⟨hcv ▸ h1, hrefs ▸ h2, fun hoom hng => h3 hoom hng⟩ }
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

private theorem fullOtfsWitnessInv_toWitness_of_level0 {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState}
    (ho : FullOtfsWitnessInv c F0 F_cur k) (hl0 : k.cur_level = 0) :
    FullWitnessInv c F0 F_cur k :=
  { ext_sound := ho.ext_sound, inconsistent_sound := ho.inconsistent_sound
    arena := ho.arena, watches := ho.watches, bcp_ok := ho.bcp_ok, cur_level_le := ho.cur_level_le
    trail_lits_lt := ho.trail_lits_lt, trail_vars_nodup := ho.trail_vars_nodup
    vals_domain := ho.vals_domain, vals_true_iff := ho.vals_true_iff
    vals_false_iff := ho.vals_false_iff, lvl_le := ho.lvl_le, dec_earliest := ho.dec_earliest
    levels_inhabited := ho.levels_inhabited, level0_sound := ho.level0_sound
    trail_pos_inv := ho.trail_pos_inv, level0_rsn_none := ho.level0_rsn_none
    frame_trail_lt := ho.frame_trail_lt, frame_trail_mono := ho.frame_trail_mono
    frame_trail_before_lt := ho.frame_trail_before_lt, frame_dec_lt := ho.frame_dec_lt
    reason_inv := fun idx hi hne =>
      absurd (ho.level0_rsn_none idx hi (by have := ho.lvl_le idx hi; omega)) hne
    reason_lit_mem := fun idx hi hne _ =>
      absurd (ho.level0_rsn_none idx hi (by have := ho.lvl_le idx hi; omega)) hne }

private theorem learnConflictOkW_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hcf : FullConflictOkW F_cur s) :
    LearnConflictOkW F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  rcases hcf with ⟨ht, h0, h1, hf0, hf1, he⟩ | ⟨ht, hr, hg, hf⟩
  · exact Or.inl ⟨ht, hcv.symm ▸ h0, hcv.symm ▸ h1, hf0, hf1, he⟩
  · exact Or.inr ⟨ht, hrefs.symm ▸ hr, hg, hf⟩

private theorem fullConflictOkW_of_learn {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hcf : LearnConflictOkW F_cur (toFullHdr c s) (toArrVals s)) :
    FullConflictOkW F_cur s := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  rcases hcf with ⟨ht, h0, h1, hf0, hf1, he⟩ | ⟨ht, hr, hg, hf⟩
  · exact Or.inl ⟨ht, hcv ▸ h0, hcv ▸ h1, hf0, hf1, he⟩
  · exact Or.inr ⟨ht,
      by change s.core.confl_ref.toNat ∈ fullArenaClauseRefsCore s.core; rwa [← hrefs],
      hg, hf⟩

private theorem luckyBaseLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : LuckyBaseLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec, hcmv, hbva⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, hte, hpr, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  have hdel2 : c.delayed_cap < 2 * dimacsBound := by have := c.hdel; omega
  exact
    { max_vars_lt := hmv.symm ▸ c.hmaxv, arena_cap_lt := hac.symm ▸ c.harena
      wcap_lt := hwc.symm ▸ c.hwcap, delayed_cap_lt := hdc.symm ▸ hdel2
      scratch_cap_lt := hsc.symm ▸ c.hscr, red_cap_lt := hrc.symm ▸ c.hred
      extend_cap_lt := hec.symm ▸ c.hext
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmc, hmv]; exact hlen.core_ok.min_clr_len_le
      mv_le_max := by rw [hcmv, hmv]; have := c.hbva; omega
      bva_cap_eq := by rw [hbva, hmv, hcmv]; have := c.hbva; omega
      values_len := hmv.symm ▸ hlen.core_ok.vals_len
      lit_mark_len := hmv.symm ▸ hlen.core_ok.lit_mark_len
      mark_len := hmv.symm ▸ hlen.core_ok.mrk_len
      flags_len := hmv.symm ▸ hlen.core_ok.flags_len
      level_len := hmv.symm ▸ hlen.core_ok.lvl_len
      reason_len := hmv.symm ▸ hlen.core_ok.rsns_len
      trail_len := hmv.symm ▸ hlen.core_ok.trl_len
      trail_pos_len := hmv.symm ▸ hlen.core_ok.trail_pos_len
      tmp_lits_len := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      min_clr_len_arr := hmv.symm ▸ hlen.core_ok.min_clr_len_arr
      frame_trail_len := hmv.symm ▸ hlen.core_ok.frame_trail_len
      frame_dec_len := hmv.symm ▸ hlen.core_ok.frame_dec_len
      watch_vec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      repr_len := hmv.symm ▸ hlen.core_ok.repr_len
      arena_len_arr := hac.symm ▸ hlen.core_ok.arena_len_arr
      watch_stk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr
      phases_len := hmv.symm ▸ hlen.scratch_ok.phases_len
      phases_target_len := hmv.symm ▸ hlen.scratch_ok.phases_target_len
      phases_best_len := hmv.symm ▸ hlen.scratch_ok.phases_best_len
      walk_best_len := hmv.symm ▸ hlen.scratch_ok.walk_best_len
      heap_len_arr := hmv.symm ▸ hlen.scratch_ok.heap_len_arr
      pos_len := hmv.symm ▸ hlen.scratch_ok.pos_len
      shrink_stk_len := hmv.symm ▸ hlen.scratch_ok.shrink_stk_len
      q_prev_len := hmv.symm ▸ hlen.scratch_ok.q_prev_len
      q_next_len := hmv.symm ▸ hlen.scratch_ok.q_next_len
      q_stamp_len := hmv.symm ▸ hlen.scratch_ok.q_stamp_len
      wsort_len := hmv.symm ▸ hlen.scratch_ok.wsort_len
      work_stk1_len := hmv.symm ▸ hlen.scratch_ok.work_stk1_len
      work_stk2_len := hmv.symm ▸ hlen.scratch_ok.work_stk2_len
      tarjan_mark_len := hmv.symm ▸ hlen.scratch_ok.tarjan_mark_len
      tarjan_reach_len := hmv.symm ▸ hlen.scratch_ok.tarjan_reach_len
      score_len := hmv.symm ▸ hlen.scratch_ok.score_len
      last_learned_len := hlen.scratch_ok.last_learned_len
      delayed_len_arr := hdc.symm ▸ hlen.scratch_ok.delayed_len_arr
      red_refs_len := hrc.symm ▸ hlen.scratch_ok.red_refs_len
      extend_stk_len := hec.symm ▸ hlen.scratch_ok.extend_stk_len
      scratch_buf_len := hsc.symm ▸ hlen.scratch_ok.scratch_buf_len }

private theorem luckyLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext_le : s.scratch.extend_len ≤ c.extend_cap) :
    LuckyLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  exact (luckyBaseLengthsOk_of_legacy hlen).toLucky
    (by rw [hdr_extend_len_toNat hext_le, hec]; exact hext_le)

private theorem luckySparseInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (hsp : FullSparseInvW c F0 F_cur s) :
    LuckySparseInvW F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) := by
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hsp
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw0.cur_level_le
  exact
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := luckyLengthsOk_of_legacy hlen hext_ok.2
      core := reduceSparseCoreInvW_of_legacy hlen hdm hnd hext_ok.1 hw0
      frame_dec_ok := fun L h1 hL => by rw [hcv]; exact hw0.frame_dec_lt L h1 (hcl ▸ hL)
      mark_zero := fun v hv => hlm.1 v (hmv ▸ hv)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }

private theorem luckySparseInv_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (hsp : FullSparseInv c F0 s) :
    LuckySparseInv F0 c.hdr (toFullHdr c s) ext (toArrVals s) :=
  let ⟨F_cur, hw⟩ := hsp.exists_witness
  ⟨F_cur, luckySparseInvW_of_legacy hcfg hext hw⟩

private theorem luckyOtfsInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState}
    (hcfg : FullM6HdrCfgOk c) (hext : M6HdrExtOk ext) (ho : FullOtfsInvW c F0 F_cur s) :
    LuckyOtfsInvW F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) := by
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := ho
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw0.cur_level_le
  exact
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := luckyLengthsOk_of_legacy hlen hext_ok.2
      core := learnOtfsCoreInvW_of_legacy hlen hdm hnd hw0
      last_learned := lastLearnedWf_of_legacy hlen hext_ok.1
      frame_dec_ok := fun L h1 hL => by rw [hcv]; exact hw0.frame_dec_lt L h1 (hcl ▸ hL)
      mark_zero := fun v hv => hlm.1 v (hmv ▸ hv)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }

/-! ## 3. `luckyExtraFrame` & Bidirectional `FullM6HdrMem` ↔ `LuckyMem` Reconstructor -/

@[expose] public def luckyExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ luckyArrays)

/-- Framed legacy state carried through `F` in `Proof.Lucky.Cert`: pins `hp = c.hdr`, ties `h`
to `c`'s config pointers/capacities, and owns `c.pad` + the `4` arrays outside `luckyArrays`. -/
@[expose] public def luckyExtraFrame (c : FullCfg) (hp : BitVec 64) (h : FullHdr) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (s_ex : FullState),
      hp = c.hdr ∧ (toFullHdr c s_ex).CfgEq h ∧ s_ex.LengthsOk c ∧
      (ArrSet h luckyExtraTags (toArrVals s_ex) ⋆ c.pad) m

public theorem luckyExtraFrame_cfgEq (c : FullCfg) :
    ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars →
      luckyExtraFrame c hp h = luckyExtraFrame c hp h' := by
  intro hp h h' hc _hcv
  funext m
  apply propext
  constructor
  · rintro ⟨s_ex, rfl, hcs, hlen, hm⟩
    exact ⟨s_ex, rfl, FullHdr.CfgEq.trans hcs hc, hlen,
      by rwa [← ArrSet.congr_hdr hc]⟩
  · rintro ⟨s_ex, rfl, hcs, hlen, hm⟩
    exact ⟨s_ex, rfl, FullHdr.CfgEq.trans hcs hc.symm, hlen,
      by rwa [ArrSet.congr_hdr hc]⟩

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

private def zeroNatScalars (s : FullState) : FullState :=
  { core := { s.core with cur_level := 0 }
    scratch := { s.scratch with extend_len := 0 } }

private theorem open_luckyM6 {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : s.LengthsOk c)
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (LuckyMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      luckyExtraFrame c c.hdr (toFullHdr c s) ⋆ R) m := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s luckyArrays luckyArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hm1 : (LuckyMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) luckyExtraTags (toArrVals s) ⋆ c.pad) ⋆ R) m := by
    simpa only [LuckyMem, luckyExtraTags, sep_assoc] using hm
  exact sep_mono_mid (fun _ h2 => ⟨s, rfl, rfl, hlen, h2⟩) hm1

private theorem reconstruct_luckyM6 {c : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : LuckyBaseLengthsOk h vs)
    (hm : (LuckyMem hp h ext vs ⋆ luckyExtraFrame c hp h ⋆ R) m) :
    ∃ (s_ex s : FullState),
      hp = c.hdr ∧
      s_ex.LengthsOk c ∧
      toFullHdr c s = h ∧
      s.LengthsOk c ∧
      (∀ a ∈ luckyArrays, (toArrVals s) a = vs a) ∧
      (∀ a ∉ luckyArrays, (toArrVals s) a = (toArrVals s_ex) a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧
      s.core.arena_len = h.arena_len.toNat ∧
      s.core.wlen = h.wlen.toNat ∧
      s.core.trail_end = h.trail_end.toNat ∧
      s.core.propagated = h.propagated.toNat ∧
      s.core.tmp_len = h.tmp_len.toNat ∧
      s.core.min_clr_len = h.min_clr_len.toNat ∧
      s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s.core.fuel = h.fuel ∧
      s.core.probing = h.probing ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  rw [sep_iff] at hm
  rcases hm with ⟨m12, m3, hu1, hd1, hm12, h3⟩
  rw [sep_iff] at hm12
  rcases hm12 with ⟨m1, m2, hu2, hd2, h1, ⟨s_ex, rfl, hcfg, hlen_ex, h2⟩⟩
  have hm : (LuckyMem c.hdr h ext vs ⋆
      (ArrSet h luckyExtraTags (toArrVals s_ex) ⋆ c.pad) ⋆ R) m :=
    sep_iff.mpr ⟨m12, m3, hu1, hd1, sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, h2⟩, h3⟩
  let s0 := zeroNatScalars (patchLucky s_ex vs)
  let s := s0.withHdr h
  have hcfg0 : (toFullHdr c s0).CfgEq h := hcfg
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr hcfg0
  have hin : ∀ a ∈ luckyArrays, (toArrVals s) a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ luckyArrays, (toArrVals s) a = (toArrVals s_ex) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap
  unfold dimacsBound at hmx har hwcl
  have hcv_ex_lt : s_ex.core.cur_vars < 2 ^ 64 := by have := hlen_ex.core_ok.cur_vars_le; omega
  have hal_ex_lt : s_ex.core.arena_len < 2 ^ 64 := by have := hlen_ex.core_ok.arena_len_le; omega
  have hwl_ex_lt : s_ex.core.wlen < 2 ^ 64 := by have := hlen_ex.core_ok.wlen_le; omega
  have hte_ex_lt : s_ex.core.trail_end < 2 ^ 64 := by have := hlen_ex.core_ok.trail_end_le; omega
  have hpr_ex_lt : s_ex.core.propagated < 2 ^ 64 := by have := hlen_ex.core_ok.propagated_le; omega
  have htl_ex_lt : s_ex.core.tmp_len < 2 ^ 64 := by have := hlen_ex.core_ok.tmp_len_le; omega
  have hmc_ex_lt : s_ex.core.min_clr_len < 2 ^ 64 := by
    have := hlen_ex.core_ok.min_clr_len_le; omega
  have hcv : s.core.cur_vars = h.cur_vars.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_core_cur_vars]
    exact keep_nat_eq hcv_ex_lt h.cur_vars
  have hal : s.core.arena_len = h.arena_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_core_arena_len]
    exact keep_nat_eq hal_ex_lt h.arena_len
  have hwl : s.core.wlen = h.wlen.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_core_wlen]
    exact keep_nat_eq hwl_ex_lt h.wlen
  have hte : s.core.trail_end = h.trail_end.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_core_trail_end]
    exact keep_nat_eq hte_ex_lt h.trail_end
  have hpr : s.core.propagated = h.propagated.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_core_propagated]
    exact keep_nat_eq hpr_ex_lt h.propagated
  have htl : s.core.tmp_len = h.tmp_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_core_tmp_len]
    exact keep_nat_eq htl_ex_lt h.tmp_len
  have hmc : s.core.min_clr_len = h.min_clr_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_core_min_clr_len]
    exact keep_nat_eq hmc_ex_lt h.min_clr_len
  have hcl : s.core.cur_level = h.cur_level.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_core_cur_level]; exact keep_nat_eq (by
        decide) h.cur_level
  have hel : s.scratch.extend_len = h.extend_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchLucky, withHdr_scratch_extend_len]; exact keep_nat_eq (by
        decide) h.extend_len
  obtain ⟨hmv_c, hac_c, hwc_c, hdc_c, hsc_c, hrc_c, hec_c, _, _⟩ := hdr_cap_toNat_eqs c s_ex
  have hmv_eq : h.max_vars = (toFullHdr c s_ex).max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac_eq : h.arena_cap = (toFullHdr c s_ex).arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc_eq : h.wcap = (toFullHdr c s_ex).wcap := congrArg FullHdrCfg.wcap hcfg
  have hdc_eq : h.delayed_cap = (toFullHdr c s_ex).delayed_cap :=
    congrArg FullHdrCfg.delayed_cap hcfg
  have hsc_eq : h.scratch_cap = (toFullHdr c s_ex).scratch_cap :=
    congrArg FullHdrCfg.scratch_cap hcfg
  have hrc_eq : h.red_cap = (toFullHdr c s_ex).red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hec_eq : h.extend_cap = (toFullHdr c s_ex).extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hmv : h.max_vars.toNat = c.max_vars := by rw [hmv_eq]; exact hmv_c
  have hac : h.arena_cap.toNat = c.arena_cap := by rw [hac_eq]; exact hac_c
  have hwc : h.wcap.toNat = c.wcap := by rw [hwc_eq]; exact hwc_c
  have hdc : h.delayed_cap.toNat = c.delayed_cap := by rw [hdc_eq]; exact hdc_c
  have hsc : h.scratch_cap.toNat = c.scratch_cap := by rw [hsc_eq]; exact hsc_c
  have hrc : h.red_cap.toNat = c.red_cap := by rw [hrc_eq]; exact hrc_c
  have hec : h.extend_cap.toNat = c.extend_cap := by rw [hec_eq]; exact hec_c
  have hlen : s.LengthsOk c :=
    { core_ok :=
        { vals_len := hb.values_len.trans (by
            rw [hmv]), lit_mark_len := hb.lit_mark_len.trans (by rw [hmv])
          mrk_len := hb.mark_len.trans (by rw [hmv]), flags_len := hb.flags_len.trans (by rw [hmv])
          lvl_len := hb.level_len.trans (by rw [hmv]), rsns_len := hb.reason_len.trans (by rw [hmv])
          trl_len := hb.trail_len.trans (by
              rw [hmv]), trail_pos_len := hb.trail_pos_len.trans (by rw [hmv])
          tmp_len_arr := hb.tmp_lits_len.trans (by
              rw [hmv]), min_clr_len_arr := hb.min_clr_len_arr.trans (by rw [hmv])
          frame_trail_len := hb.frame_trail_len.trans (by
              rw [hmv]), frame_dec_len := hb.frame_dec_len.trans (by rw [hmv])
          wvec_len := hb.watch_vec_len.trans (by
              rw [hmv]), repr_len := hb.repr_len.trans (by rw [hmv])
          min_stk_len := hlen_ex.core_ok.min_stk_len, arena_len_arr := hb.arena_len_arr.trans (by
              rw [hac])
          wstk_len_arr := hb.watch_stk_len.trans (by rw [hwc]), cur_vars_ge := Nat.zero_le _
          cur_vars_le := by
            rw [hcv, ← hmv]; exact hb.cur_vars_le, arena_len_le := by
              rw [hal, ← hac]; exact hb.arena_len_le
          wlen_le := by rw [hwl, ← hwc]; exact hb.wlen_le
          trail_end_le := by rw [hte, hcv]; exact hb.trail_end_le
          propagated_le := by rw [hpr, hte]; exact hb.propagated_le
          tmp_len_le := by rw [htl, ← hmv]; exact hb.tmp_len_le
          min_clr_len_le := by rw [hmc, ← hmv]; exact hb.min_clr_len_le }
      scratch_ok :=
        { walk_vals_len := hlen_ex.scratch_ok.walk_vals_len, phases_len := hb.phases_len.trans (by
            rw [hmv])
          phases_target_len := hb.phases_target_len.trans (by
              rw [hmv]), phases_best_len := hb.phases_best_len.trans (by rw [hmv])
          walk_best_len := hb.walk_best_len.trans (by
              rw [hmv]), heap_len_arr := hb.heap_len_arr.trans (by rw [hmv])
          pos_len := hb.pos_len.trans (by
              rw [hmv]), shrink_stk_len := hb.shrink_stk_len.trans (by rw [hmv])
          q_prev_len := hb.q_prev_len.trans (by
              rw [hmv]), q_next_len := hb.q_next_len.trans (by rw [hmv])
          q_stamp_len := hb.q_stamp_len.trans (by
              rw [hmv]), wsort_len := hb.wsort_len.trans (by rw [hmv])
          work_stk1_len := hb.work_stk1_len.trans (by
              rw [hmv]), work_stk2_len := hb.work_stk2_len.trans (by rw [hmv])
          tarjan_mark_len := hb.tarjan_mark_len.trans (by
              rw [hmv]), tarjan_reach_len := hb.tarjan_reach_len.trans (by rw [hmv])
          score_len := hb.score_len.trans (by
              rw [hmv]), sim_sig_len := hlen_ex.scratch_ok.sim_sig_len
          glue_used_len := hlen_ex.scratch_ok.glue_used_len, last_learned_len := hb.last_learned_len
          delayed_len_arr := hb.delayed_len_arr.trans (by
              rw [hdc]), red_refs_len := hb.red_refs_len.trans (by rw [hrc])
          extend_stk_len := hb.extend_stk_len.trans (by
              rw [hec]), scratch_buf_len := hb.scratch_buf_len.trans (by rw [hsc]) } }
  have hm_out : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s luckyArrays luckyArrays_nodup, hhdr]
    have ha1 : ArrSet h luckyArrays (toArrVals s) = ArrSet h luckyArrays vs :=
      ArrSet.congr_vals hin
    have ha2 : ArrSet h luckyExtraTags (toArrVals s) = ArrSet h luckyExtraTags (toArrVals s_ex) :=
      ArrSet.congr_vals fun a ha => hout a (by
        simp only [luckyExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub, ha1]
    change ((Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      (ArrSet h luckyArrays vs ⋆ ArrSet h luckyExtraTags (toArrVals s) ⋆ c.pad)) ⋆ R) m
    rw [ha2]
    simpa only [LuckyMem, sep_assoc] using hm
  exact ⟨s_ex, s, rfl, hlen_ex, hhdr, hlen, hin, hout, hcv, hal, hwl, hte, hpr, htl, hmc, hcl,
    hel, by simp [s, s0, zeroNatScalars, patchLucky], by simp [s, s0, zeroNatScalars, patchLucky],
    hm_out⟩

private theorem fullSparseInvW_of_lucky {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext : List (BitVec 64)} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ luckyArrays, (toArrVals s) a = vs a)
    (hcl : s.core.cur_level = h.cur_level.toNat) (hel : s.scratch.extend_len = h.extend_len.toNat)
    (hinv : LuckySparseInvW F0 F_cur c.hdr h ext vs) :
    FullSparseInvW c F0 F_cur s := by
  obtain ⟨hmv, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  have hcl_hdr : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl]
  have hcore : ReduceSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact reduceSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) (hin .last_learned (by decide)) hinv.core
  have hfd : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have hfd_eq := hin .frame_dec (by decide); change s.core.frame_dec = vs.frame_dec at hfd_eq
    rw [hhdr, hfd_eq]; exact hinv.frame_dec_ok
  have hll : FullLastLearnedWf s := lastLearnedWf_to_legacy hlen hcore.last_learned
  have hext_le : s.scratch.extend_len ≤ c.extend_cap := by
    rw [hel, ← hec, hhdr]; exact hinv.lengths.extend_len_le
  exact ⟨hlen, fullWitnessInv_of_reduceSparse hlen hcl_hdr hfd hcore,
    ⟨fun v hv => by
      have hm := hin .mark (by decide); change s.core.mrk = vs.mark at hm
      rw [hm]; exact hinv.mark_zero v (by rw [← hhdr, hmv]; exact hv),
     fun l hl => by
      have hm := hin .lit_mark (by decide); change s.core.lit_mark = vs.lit_mark at hm
      rw [hm]; exact hinv.lit_mark_zero l (by rw [← hhdr, hmv]; exact hl)⟩,
    arenaVarsNodup_to_legacy hlen hcore.arena_nodup, ⟨hll, hext_le⟩, hcore.dense_zero⟩

private theorem fullOtfsInvW_of_lucky {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {ext : List (BitVec 64)} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ luckyArrays, (toArrVals s) a = vs a)
    (hcl : s.core.cur_level = h.cur_level.toNat) (hel : s.scratch.extend_len = h.extend_len.toNat)
    (hinv : LuckyOtfsInvW F0 F_cur c.hdr h ext vs) :
    FullOtfsInvW c F0 F_cur s := by
  obtain ⟨hmv, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  have hcl_hdr : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl]
  have hcore : LearnOtfsCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact learnOtfsCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hinv.core
  have hfd : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have hfd_eq := hin .frame_dec (by decide); change s.core.frame_dec = vs.frame_dec at hfd_eq
    rw [hhdr, hfd_eq]; exact hinv.frame_dec_ok
  have hll : FullLastLearnedWf s := by
    refine lastLearnedWf_to_legacy hlen ?_
    rw [hhdr]
    have h1 := hin .arena (by decide); change s.core.arena = vs.arena at h1
    have h2 := hin .last_learned (by decide); change s.scratch.last_learned = vs.last_learned at h2
    rw [h1, h2]; exact hinv.last_learned
  have hext_le : s.scratch.extend_len ≤ c.extend_cap := by
    rw [hel, ← hec, hhdr]; exact hinv.lengths.extend_len_le
  exact ⟨hlen, fullOtfsWitnessInv_of_learnOtfs hlen hcl_hdr hfd hcore,
    ⟨fun v hv => by
      have hm := hin .mark (by decide); change s.core.mrk = vs.mark at hm
      rw [hm]; exact hinv.mark_zero v (by rw [← hhdr, hmv]; exact hv),
     fun l hl => by
      have hm := hin .lit_mark (by decide); change s.core.lit_mark = vs.lit_mark at hm
      rw [hm]; exact hinv.lit_mark_zero l (by rw [← hhdr, hmv]; exact hl)⟩,
    arenaVarsNodup_to_legacy hlen hcore.arena_nodup, ⟨hll, hext_le⟩, hcore.dense_zero⟩

/-! ## 4. Seven Framed Callee Adapters (`F := luckyExtraFrame c`) -/

private theorem fullM6_focus_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (FullMem c s ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr at hm
  rw [sep_assoc] at hm
  exact sep_swap_l hm

private theorem fullM6_unfocus_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m) :
    (FullM6HdrMem c ext s ⋆ R) m := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr
  rw [sep_assoc]
  exact sep_swap_l hm

public theorem adapt_luckyOrder {Γ : Env} (c : FullCfg)
    (hOrd : Γ.Has "kissat_lucky_order" Proof.Lucky.Spec.luckyOrdSpec) :
    Γ.Has "kissat_lucky_order" (luckyOrderCallSpecWith (luckyExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, ⟨F_cur, hinv⟩, hm, hQ⟩
  obtain ⟨_, s, rfl, _, hhdr, hlen, hin, _, hcv, _, _, _, _, _, _, hcl, hel, _, _, hmf⟩ :=
    reconstruct_luckyM6 (luckyLengthsOk_toBase hinv.lengths) hm
  have hspW := fullSparseInvW_of_lucky hhdr hlen hin hcl hel hinv
  refine hOrd (c.hdr, ()) m Q X ?_
  refine ⟨c, s, (), array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen, trivial,
    fullM6_focus_fullMem hmf, ?_⟩
  rintro ⟨n, ⟨⟩⟩ s' m' hlen' ⟨hcore_eq, hn_le, hll_eq, hel_eq⟩ hm'
  have hspW' : FullSparseInvW c F0 F_cur s' := by
    obtain ⟨_, hw, hlm, hnd, ⟨hll, hel_le⟩, hdm⟩ := hspW
    refine ⟨hlen', hcore_eq.symm ▸ hw, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨fun v hv => ?_, fun l hl => ?_⟩
      · change s'.core.mrk[v]?.getD 0#8 = 0#8; rw [hcore_eq]; exact hlm.1 v hv
      · change s'.core.lit_mark[l]?.getD 0#8 = 0#8; rw [hcore_eq]; exact hlm.2 l hl
    · intro r hr hng
      change ((fullArenaClauseLitsCore s'.core r).map (· / 2)).Nodup
      change r ∈ fullArenaClauseRefsCore s'.core at hr
      change fullArenaClauseGarbCore s'.core r = false at hng
      rw [hcore_eq] at hr hng ⊢; exact hnd r hr hng
    · intro i hi
      change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
      rw [hll_eq, hcore_eq]; exact hll i hi
    · rw [hel_eq]; exact hel_le
    · rw [hcore_eq]; exact hdm
  refine hQ n (toFullHdr c s') (toArrVals s') m' (hhdr ▸ toFullHdr_cfgEq c s s')
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcore_eq])
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcore_eq])
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcore_eq])
    (by rw [← hcv]; exact hn_le)
    ⟨F_cur, luckySparseInvW_of_legacy hinv.m6.cfg hinv.m6.len hspW'⟩
    (open_luckyM6 hlen' (fullM6_unfocus_fullMem hm'))

public theorem adapt_luckyPolar {Γ : Env} (c : FullCfg)
    (hPolar : Γ.Has "kissat_lucky_polar" Proof.Lucky.Spec.luckyPolarSpec) :
    Γ.Has "kissat_lucky_polar" (luckyPolarCallSpecWith (luckyExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, ⟨F_cur, hinv⟩, hm, hQ⟩
  obtain ⟨_, s, rfl, _, hhdr, hlen, hin, _, _, _, _, _, _, _, _, hcl, hel, _, _, hmf⟩ :=
    reconstruct_luckyM6 (luckyLengthsOk_toBase hinv.lengths) hm
  have hspW := fullSparseInvW_of_lucky hhdr hlen hin hcl hel hinv
  refine hPolar (c.hdr, ()) m Q X ?_
  refine ⟨c, s, F0, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen, ⟨hlen, F_cur, hspW.2.1⟩,
    fullM6_focus_fullMem hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ s' m' hlen' ⟨hs', hr⟩ hm'
  subst s'
  have hm_out := open_luckyM6 hlen' (fullM6_unfocus_fullMem hm')
  rw [hhdr] at hm_out
  have ha1 : ArrSet h luckyArrays (toArrVals s) = ArrSet h luckyArrays vs := ArrSet.congr_vals hin
  dsimp only [LuckyMem] at hm_out
  rw [ha1] at hm_out
  exact hQ r m' hr hm_out

public theorem adapt_luckyScan {Γ : Env} (c : FullCfg)
    (hScan : Γ.Has "kissat_lucky_scan" Proof.Lucky.Spec.luckyScanSpec) :
    Γ.Has "kissat_lucky_scan" (luckyScanCallSpecWith false (luckyExtraFrame c)) := by
  rintro ⟨hp, pos_mode, fwd, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, ⟨F_cur, hinv⟩, hcl0, hm, hQ⟩
  obtain ⟨_, s, rfl, _, hhdr, hlen, hin, _, _, _, _, _, _, _, _, hcl, hel, hfl, _, hmf⟩ :=
    reconstruct_luckyM6 (luckyLengthsOk_toBase hinv.lengths) hm
  have hspW := fullSparseInvW_of_lucky hhdr hlen hin hcl hel hinv
  have hcl_s : s.core.cur_level = 0 := by rw [hcl, hcl0]; rfl
  refine hScan (c.hdr, pos_mode, fwd, ()) m Q X ?_
  refine ⟨c, ext, s, F0, R, rfl, hinv.m6.cfg, hinv.m6.len, hlen, ⟨hspW.toSparse, hcl_s⟩, hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ext' s' m' hext' _ hlen' ⟨hret, hfl', h20, h02, h10⟩ hm'
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m'
    { cfg_eq := hhdr ▸ toFullHdr_cfgEq c s s'
      m6 := m6Geom_of_legacy hinv.m6.cfg hext'
      base_lengths := luckyBaseLengthsOk_of_legacy hlen'
      ret_cases := hret
      fuel_le := by change s'.core.fuel.toNat ≤ _; rw [← hfl]; exact hfl'
      unsat_of_20 := h20
      on_02 := fun h02' =>
        let ⟨hsp', hcl'⟩ := h02 h02'
        ⟨luckySparseInv_of_legacy hinv.m6.cfg hext' hsp',
          by dsimp only [toFullHdr]; rw [hcl']⟩
      on_10 := fun h10' => by
        obtain ⟨_, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s'
        rw [hdr_extend_len_toNat (h10 h10'), hec]; exact h10 h10'
      strong_extra := fun hs => by cases hs }
    (open_luckyM6 hlen' hm')

private theorem bv64_ofNat_32_eq_setWidth (x : BitVec 64) :
    BitVec.ofNat 32 x.toNat = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

public theorem adapt_assign {Γ : Env} (c : FullCfg)
    (hAssign : Γ.Has "kissat_assign" Proof.Spec.fullAssignSpec) :
    Γ.Has "kissat_assign" (luckyAssignSpecWith (luckyExtraFrame c)) := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X
    ⟨h, ext, vs, R, _, hl, hcl32, hcl_ne, hlit_lt, hte_lt, hval0, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, hlen_ex, hhdr, hlen, hin, hout, hcv, _, _, hte, _, _, _, hcl, _, _, _,
    hmf⟩ := reconstruct_luckyM6 (luckyLengthsOk_toBase hl) hm
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv
  have hvals_eq : s.core.vals = vs.values := hin .values (by decide)
  have hcond : ¬ (s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
      s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    rw [hcv, hte, ← hmv_h, hvals_eq]; intro hc
    rcases hc with h1 | h2 | h3
    · omega
    · omega
    · exact h3 hval0
  have hcl_ne_nat : s.core.cur_level ≠ 0 := by
    rw [hcl]; intro hz; apply hcl_ne; apply BitVec.eq_of_toNat_eq; exact hz
  refine hAssign (c.hdr, lit, rsn, ()) m Q X ?_
  refine ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen, by rw [hcl]; exact hcl32,
    fullM6_focus_fullMem hmf, ?_⟩
  simp only [hcond, ↓reduceIte]
  intro flags' unass' phases' m' hfl_len hph_len hm'
  let s' : FullState :=
    { s with
      core :=
        { s.core with
          vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := flags'
          lvl := s.core.lvl.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.cur_level)
          rsns := s.core.rsns.set (lit.toNat / 2)
            (if s.core.cur_level = 0 then 0xFFFFFFFF#32 else rsn)
          trl := s.core.trl.set s.core.trail_end lit
          trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
          trail_end := s.core.trail_end + 1
          unassigned := unass'
          unflushed := if s.core.cur_level = 0 then s.core.unflushed + 1#64 else s.core.unflushed }
      scratch := { s.scratch with phases := phases' } }
  let h' : FullHdr := { h with trail_end := h.trail_end + 1#64, unassigned := unass' }
  let vs' : ArrVals :=
    { vs with
      values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
      flags := flags'
      level := vs.level.set (lit.toNat / 2) (h.cur_level.setWidth 32)
      reason := vs.reason.set (lit.toNat / 2) rsn
      trail := vs.trail.set h.trail_end.toNat lit
      trail_pos := vs.trail_pos.set (lit.toNat / 2) (h.trail_end.setWidth 32)
      phases := phases' }
  have hhdr' : toFullHdr c s' = h' := by
    have hte_bv : BitVec.ofNat 64 (s.core.trail_end + 1) =
        BitVec.ofNat 64 s.core.trail_end + 1#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    dsimp only [h', s']
    rw [← hhdr]
    dsimp only [toFullHdr]
    simp only [hcl_ne_nat, ↓reduceIte, hte_bv]
  have hin' : ∀ a ∈ luckyArrays, (toArrVals s') a = vs' a := fun a ha => by
    have h1 := hin a ha
    cases a <;> first
      | exact h1
      | exact absurd ha (by decide)
      | (change ((s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8) = _;
         change s.core.vals = vs.values at h1; rw [h1]; rfl)
      | rfl
      | (change s.core.lvl.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.cur_level) = _;
         change s.core.lvl = vs.level at h1
         rw [h1, hcl, bv64_ofNat_32_eq_setWidth]; rfl)
      | (change s.core.rsns.set (lit.toNat / 2) _ = _;
         change s.core.rsns = vs.reason at h1; simp [h1, hcl_ne_nat]; rfl)
      | (change s.core.trl.set s.core.trail_end lit = _;
         change s.core.trl = vs.trail at h1; rw [h1, hte]; rfl)
      | (change s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end) = _;
         change s.core.trail_pos = vs.trail_pos at h1
         rw [h1, hte, bv64_ofNat_32_eq_setWidth]; rfl)
  have hout' : ∀ a ∉ luckyArrays, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
    have h1 := hout a ha
    cases a <;> first | exact h1 | exact absurd (by decide) ha
  have hm_out : (LuckyMem c.hdr h' ext vs' ⋆ luckyExtraFrame c c.hdr h' ⋆ R) m' := by
    have hm_m6 : (FullM6HdrMem c ext s' ⋆ R) m' := fullM6_unfocus_fullMem hm'
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s' luckyArrays luckyArrays_nodup, hhdr']
      at hm_m6
    have ha1 : ArrSet h' luckyArrays (toArrVals s') = ArrSet h' luckyArrays vs' :=
      ArrSet.congr_vals hin'
    have ha2 : ArrSet h' luckyExtraTags (toArrVals s') =
        ArrSet h' luckyExtraTags (toArrVals s_ex) :=
      ArrSet.congr_vals fun a ha => hout' a (by
        simp only [luckyExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub, ha1] at hm_m6
    change ((Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      (ArrSet h' luckyArrays vs' ⋆ ArrSet h' luckyExtraTags (toArrVals s') ⋆ c.pad)) ⋆ R) m'
      at hm_m6
    rw [ha2] at hm_m6
    have hm1 : (LuckyMem c.hdr h' ext vs' ⋆
        (ArrSet h' luckyExtraTags (toArrVals s_ex) ⋆ c.pad) ⋆ R) m' := by
      simpa only [LuckyMem, sep_assoc] using hm_m6
    exact sep_mono_mid
      (fun _ h2 => ⟨s_ex, rfl, hhdr' ▸ toFullHdr_cfgEq c s_ex s', hlen_ex, h2⟩) hm1
  exact hQ flags' phases' unass' m' (by rw [hmv_h]; exact hfl_len) (by rw [hmv_h]; exact hph_len)
    hm_out

public theorem adapt_backtrack {Γ : Env} (c : FullCfg)
    (hBt : Γ.Has "kissat_backtrack" Proof.Spec.fullBacktrackSpec) :
    Γ.Has "kissat_backtrack" (luckyBacktrackSpecWith (luckyExtraFrame c)) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hotfs, htl_le, htl_lt, hm, hQ⟩
  obtain ⟨_, s, rfl, _, hhdr, hlen, hin, _, hcv, _, _, hte, _, _, _, hcl, hel, _, _, hmf⟩ :=
    reconstruct_luckyM6 (luckyLengthsOk_toBase hotfs.lengths) hm
  have ho := fullOtfsInvW_of_lucky hhdr hlen hin hcl hel hotfs
  obtain ⟨hmv, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv
  have hcl_lt64 : s.core.cur_level < 2 ^ 64 := by rw [hcl]; exact h.cur_level.isLt
  refine hBt (c.hdr, target_lvl, ()) m Q X ?_
  refine ⟨c, s, array64 (c.hdr - 2304) ext ⋆ R, rfl, hlen, hcl_lt64,
    fun hlt => by rw [← hmv_h]; exact htl_lt (by rwa [← hcl]),
    ho.2.1.trail_lits_lt, fullM6_focus_fullMem hmf, ?_⟩
  dsimp only
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' hlen' _ _ hcl_min hps _ _ hvals_bt
    hwt hot hm'
  let s' : FullState :=
    { s with
      core := { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                            trail_pos := tp', trail_end := te', propagated := prop',
                            cur_level := cl', unassigned := unass' }
      scratch := sc' }
  have hcl'_eq : cl' = target_lvl.toNat := by rw [hcl_min, hcl]; omega
  have hhdr_cl : (toFullHdr c s').cur_level = target_lvl := by
    dsimp only [toFullHdr, s']; rw [hcl'_eq]; exact BitVec.eq_of_toNat_eq (by simp)
  have hll_eq : s'.scratch.last_learned = s.scratch.last_learned := hps.1.1
  have hel_eq : s'.scratch.extend_len = s.scratch.extend_len := hps.1.2
  have mkSp : FullWitnessInv c F0 F_cur s'.core →
      LuckySparseInvW F0 F_cur c.hdr (toFullHdr c s') ext (toArrVals s') := fun hw' => by
    have hsp' : FullSparseInvW c F0 F_cur s' :=
      ⟨hlen', hw', ho.2.2.1,
        (fun r hr hng => ho.2.2.2.1 r hr hng),
        ⟨fun i hi => by
          change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
          rw [hll_eq]; exact ho.2.2.2.2.1.1 i hi,
         by rw [hel_eq]; exact ho.2.2.2.2.1.2⟩,
        ho.2.2.2.2.2⟩
    exact luckySparseInvW_of_legacy hotfs.m6.cfg hotfs.m6.len hsp'
  have hv_all := (hvals_bt ⟨F0, F_cur, Or.inr ho.2.1⟩).1
  have hvs_val : s.core.vals = vs.values := hin .values (by decide)
  have hvs_lvl : s.core.lvl = vs.level := hin .level (by decide)
  refine hQ (toFullHdr c s') (toArrVals s') m' (hhdr ▸ toFullHdr_cfgEq c s s')
    (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) hhdr_cl
    (luckyLengthsOk_of_legacy hlen' (by rw [hel_eq]; exact ho.2.2.2.2.1.2))
    (fun l hl => by
      have h1 := hv_all l (by rw [hcv]; exact hl)
      rwa [hvs_val, hvs_lvl] at h1)
    (fun hsp_in => mkSp (hwt F0 F_cur
      (fullSparseInvW_of_lucky hhdr hlen hin hcl hel hsp_in).2.1 (by rw [hcl]; exact htl_le)))
    (fun hlt => mkSp (hot F0 F_cur ho.2.1 (by rw [hcl]; exact hlt)))
    (fun hz => mkSp (by
      have htl0 : target_lvl.toNat = 0 := by rw [hz]; rfl
      by_cases hs0 : s.core.cur_level = 0
      · exact hwt F0 F_cur (fullOtfsWitnessInv_toWitness_of_level0 ho.2.1 hs0) (by omega)
      · exact hot F0 F_cur ho.2.1 (by omega)))
    (open_luckyM6 hlen' (fullM6_unfocus_fullMem hm'))

public theorem adapt_propagate {Γ : Env} (c : FullCfg)
    (hProp : Γ.Has "kissat_search_propagate" Proof.PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate" (luckyPropagateSpecWith (luckyExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hinv, hm, hQ⟩
  obtain ⟨_, s, rfl, _, hhdr, hlen, hin, _, _, _, _, hte, _, _, _, hcl, hel, hfl, _, hmf⟩ :=
    reconstruct_luckyM6 (luckyLengthsOk_toBase hinv.lengths) hm
  have hspW := fullSparseInvW_of_lucky hhdr hlen hin hcl hel hinv
  refine hProp (c.hdr, ()) m Q X ?_
  refine ⟨c, F0, F_cur, ext, s, R, rfl, hinv.m6.cfg, hinv.m6.len, hlen, hspW.2.1,
    hspW.2.2.2.1, hspW.2.2.2.2.2, hmf, ?_⟩
  dsimp only
  intro r ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk' wlen'
    wu' fuel' ctype' cref' c0' c1' oom' sc' m' hext' _ hlen' hw' htr' _ hperm' hps' _ _ _ _
    hfl' hr_cases _ h1_cf _ _ hm'
  let s' : FullState :=
    { s with
      core :=
        { s.core with
          vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl',
          trail_pos := tp', trail_end := te', propagated := prop', unassigned := unass',
          unflushed := unfl', wvec := wvec', arena := arena', wstk := wstk', wlen := wlen',
          wusable := wu', fuel := fuel', confl_type := ctype', confl_ref := cref',
          confl_lit0 := c0', confl_lit1 := c1', oom := oom' }
      scratch := sc' }
  have hll_eq : s'.scratch.last_learned = s.scratch.last_learned := hps'.1.1
  have hel_eq : s'.scratch.extend_len = s.scratch.extend_len := hps'.1.2
  have hspW' : FullSparseInvW c F0 F_cur s' := by
    refine ⟨hlen', hw', hspW.2.2.1, ?_, ⟨?_, ?_⟩, hspW.2.2.2.2.2⟩
    · intro r_a hr_a hg_a
      have hr0 : r_a ∈ fullArenaClauseRefs s := by
        change r_a ∈ fullArenaClauseRefsCore s.core; rw [← hperm'.2.1]; exact hr_a
      have hg0 : fullArenaClauseGarb s r_a = false := by
        change fullArenaClauseGarbCore s.core r_a = false
        rw [← (hperm'.2.2 r_a hr0).2.1]; exact hg_a
      exact (((hperm'.2.2 r_a hr0).2.2).map (· / 2)).nodup_iff.mpr (hspW.2.2.2.1 r_a hr0 hg0)
    · intro i hi
      change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
      rw [hll_eq, hperm'.2.1]; exact hspW.2.2.2.2.1.1 i hi
    · rw [hel_eq]; exact hspW.2.2.2.2.1.2
  obtain ⟨_, _, _, hte', _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hvs_trl : s.core.trl = vs.trail := hin .trail (by decide)
  have hvs_lvl : s.core.lvl = vs.level := hin .level (by decide)
  have htr_l : LuckyTrailExt h (toFullHdr c s') vs (toArrVals s') :=
    ⟨by rw [hte', ← hte]; exact htr'.1,
     fun i hi => by rw [← hvs_trl]; exact htr'.2.1 i (by rwa [hte]),
     fun i hi => by rw [← hvs_trl, ← hvs_lvl]; exact htr'.2.2 i (by rwa [hte])⟩
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m' (hhdr ▸ toFullHdr_cfgEq c s s') hr_cases
    (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl)
    (by change fuel'.toNat ≤ _; rw [← hfl]; exact hfl')
    (luckySparseInvW_of_legacy hinv.m6.cfg hext' hspW') htr_l
    (fun h1 => ⟨(h1_cf h1).2.1, learnConflictOkW_of_legacy hlen' (h1_cf h1).2.2⟩)
    (open_luckyM6 hlen' hm')

public theorem adapt_analyze {Γ : Env} (c : FullCfg)
    (hAna : Γ.Has "kissat_analyze" Proof.Analyze.Spec.analyzeSpec) :
    Γ.Has "kissat_analyze" (luckyAnalyzeSpecWith (luckyExtraFrame c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hinv, hoom, hcf, hm, hQ⟩
  obtain ⟨_, s, rfl, _, hhdr, hlen, hin, _, _, _, _, _, _, _, _, hcl, hel, hfl, _, hmf⟩ :=
    reconstruct_luckyM6 (luckyLengthsOk_toBase hinv.lengths) hm
  have hspW := fullSparseInvW_of_lucky hhdr hlen hin hcl hel hinv
  have hcf_s : FullConflictOkW F_cur s := by
    refine fullConflictOkW_of_learn hlen ?_
    rw [hhdr]
    have h1 := hin .values (by decide); change s.core.vals = vs.values at h1
    have h2 := hin .arena (by decide); change s.core.arena = vs.arena at h2
    dsimp only [toArrVals, LearnConflictOkW] at hcf ⊢
    rw [h1, h2]; exact hcf
  refine hAna (c.hdr, ()) m Q X ?_
  refine ⟨c, ext, s, (F0, F_cur), R, rfl, hinv.m6.cfg, hinv.m6.len, hlen,
    ⟨(congrArg FullHdr.oom hhdr).trans hoom, hspW, hcf_s⟩, hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ ext' s' m' hext' _ hlen' ⟨hr_cases, hcv', hfl', _, h20, h0, h1⟩ hm'
  refine hQ r (toFullHdr c s') ext' (toArrVals s') m' (hhdr ▸ toFullHdr_cfgEq c s s') hr_cases
    (by rw [← hhdr]; dsimp only [toFullHdr]; rw [hcv'])
    (by change s'.core.fuel.toNat ≤ _; rw [← hfl]; exact hfl')
    (fun eq20 => let ⟨hu, ho, _, _⟩ := h20 eq20
      ⟨hu, luckyOtfsInvW_of_legacy hinv.m6.cfg hext' ho⟩)
    (fun eq0 => luckyOtfsInvW_of_legacy hinv.m6.cfg hext' (h0 eq0))
    (fun eq1 =>
      let ⟨hs', hcl_lt⟩ := h1 eq1
      ⟨luckySparseInvW_of_legacy hinv.m6.cfg hext' hs',
       by rw [hdr_cur_level_toNat hlen' hs'.2.1.cur_level_le, ← hcl]; exact hcl_lt⟩)
    (open_luckyM6 hlen' hm')

/-! ## 5. Top-Level Legacy Entry/Exit Wrappers for `Proof.Lucky.Cert` -/

public theorem luckyOrder_legacy_le :
    Proof.Lucky.Spec.luckyOrdSpec.Le Spec.Lucky.luckyOrderSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hmx := c.hmaxv; have hex := c.hext; unfold dimacsBound at hmx hex
  have hok : LuckyOrderOk (toFullHdr c s) s.scratch.tarjan_reach s.scratch.tarjan_mark
      s.scratch.extend_stk :=
    { max_vars_lt := hmv.symm ▸ c.hmaxv, extend_cap_lt := hec.symm ▸ c.hext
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
  · change (Eq ((toFullHdr c s).At c.hdr) ⋆
        array (t := i32) c.pTarjanReach s.scratch.tarjan_reach ⋆
        array (t := i32) c.pTarjanMark s.scratch.tarjan_mark ⋆
        array (t := i32) c.pExtendStk s.scratch.extend_stk ⋆
        (hole c s [.tarjan_reach, .tarjan_mark, .extend_stk] ⋆ R)) m
    simpa only [sep_assoc] using hm
  intro n ord' tmk' m' hord_len htmk_len hn_le hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with tarjan_reach := ord', tarjan_mark := tmk' } }
  have hlen' : s'.LengthsOk c :=
    ⟨hlen.core_ok,
     { hlen.scratch_ok with
       tarjan_reach_len := hord_len.trans hlen.scratch_ok.tarjan_reach_len
       tarjan_mark_len := htmk_len.trans hlen.scratch_ok.tarjan_mark_len }⟩
  refine hQ (n, ()) s' m' hlen' ⟨rfl, hcv ▸ hn_le, rfl, rfl⟩ ?_
  change (Eq ((toFullHdr c s).At c.hdr) ⋆ array (t := i32) c.pTarjanReach ord' ⋆
      array (t := i32) c.pTarjanMark tmk' ⋆
      array (t := i32) c.pExtendStk s.scratch.extend_stk ⋆
      (hole c s [.tarjan_reach, .tarjan_mark, .extend_stk] ⋆ R)) m' at hm'
  simp only [sep_assoc] at hm'
  legacy_close [.tarjan_reach, .tarjan_mark, .extend_stk] (s := s') at hm'

public theorem luckyPolar_legacy_le :
    Proof.Lucky.Spec.luckyPolarSpec.Le Spec.Lucky.luckyPolarSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, _, hm, hQ⟩
  obtain ⟨hmv, hac, hwc, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hok : LuckyPolarOk (toFullHdr c s) s.core.vals s.core.flags s.core.arena
      s.core.wvec s.core.wstk :=
    { max_vars_lt := hmv.symm ▸ c.hmaxv, arena_cap_lt := hac.symm ▸ c.harena
      wcap_lt := hwc.symm ▸ c.hwcap
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len, fl_len := hmv.symm ▸ hlen.core_ok.flags_len
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      wvec_len := hmv.symm ▸ hlen.core_ok.wvec_len
      wstk_len := hwc.symm ▸ hlen.core_ok.wstk_len_arr }
  have hm0 := hm
  legacy_open [.vals, .flags, .arena, .wvec, .wstk] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.core.flags, s.core.arena, s.core.wvec, s.core.wstk,
    hole c s [.vals, .flags, .arena, .wvec, .wstk] ⋆ R, hok, ?_,
    fun r hr => hQ (r, ()) s m hlen ⟨rfl, hr⟩ hm0⟩
  change (Eq ((toFullHdr c s).At c.hdr) ⋆ array (t := i8) c.pVals s.core.vals ⋆
      array (t := i32) c.pFlags s.core.flags ⋆ array (t := i32) c.pArena s.core.arena ⋆
      array (t := i32) c.pWvec s.core.wvec ⋆ array (t := i32) c.pWstk s.core.wstk ⋆
      (hole c s [.vals, .flags, .arena, .wvec, .wstk] ⋆ R)) m
  simpa only [sep_assoc] using hm

public theorem legacy_luckyScan_of_framed {Γ : Env}
    (hWp : ∀ c : FullCfg, ∀ a m Q X,
      luckyScanCallSpecWith true (luckyExtraFrame c) a m Q X →
      Func.wp Γ Src.Lucky.kissat_lucky_scan_body a m Q X) :
    ∀ a m Q X, Proof.Lucky.Spec.luckyScanSpec a m Q X →
      Func.wp Γ Src.Lucky.kissat_lucky_scan_body a m Q X := by
  rintro ⟨hp, pos_mode, fwd, ⟨⟩⟩ m Q X
    ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, ⟨hsp, hcl0⟩, hm, hQ⟩
  refine hWp c (c.hdr, pos_mode, fwd, ()) m Q X ?_
  refine ⟨F0, toFullHdr c s, ext, toArrVals s, R, luckySparseInv_of_legacy hcfg hext hsp,
    by dsimp only [toFullHdr]; rw [hcl0], open_luckyM6 hlen hm, ?_⟩
  intro r h' ext' vs' m' hres hm'
  obtain ⟨_, s', _, _, hhdr', hlen', hin', _, _, _, _, _, _, _, _, hcl', hel', hfl', _, hm_out⟩ :=
    reconstruct_luckyM6 hres.base_lengths hm'
  obtain ⟨_, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s'
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hres.m6) trivial hlen'
    ⟨hres.ret_cases, hfl'.symm ▸ hres.fuel_le, hres.unsat_of_20, ?_, ?_⟩ hm_out
  · intro h02
    obtain ⟨⟨F_cur', hi'⟩, hcl0'⟩ := hres.on_02 h02
    exact ⟨(fullSparseInvW_of_lucky hhdr' hlen' hin' hcl' hel' hi').toSparse,
      by rw [hcl', hcl0']; rfl⟩
  · intro h10
    rw [hel', ← hec, hhdr']; exact hres.on_10 h10

public theorem legacy_lucky_of_framed {Γ : Env}
    (hWp : ∀ c : FullCfg, ∀ a m Q X,
      luckyCallSpecWith false (luckyExtraFrame c) a m Q X →
      Func.wp Γ Src.Lucky.kissat_lucky_body a m Q X) :
    ∀ a m Q X, Proof.Lucky.Spec.luckySpec a m Q X →
      Func.wp Γ Src.Lucky.kissat_lucky_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, hsp, hm, hQ⟩
  refine hWp c (c.hdr, ()) m Q X ?_
  refine ⟨F0, toFullHdr c s, ext, toArrVals s, R, luckySparseInv_of_legacy hcfg hext hsp,
    open_luckyM6 hlen hm, ?_⟩
  intro r h' ext' vs' m' hres hpr hm'
  obtain ⟨_, s', _, _, hhdr', hlen', hin', _, _, _, _, _, _, _, _, hcl', hel', hfl', hpr',
    hm_out⟩ := reconstruct_luckyM6 hres.base_lengths hm'
  obtain ⟨_, _, _, _, _, _, hec, _, _⟩ := hdr_cap_toNat_eqs c s'
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hres.m6) trivial hlen'
    ⟨hres.ret_cases, hfl'.symm ▸ hres.fuel_le, hpr'.trans hpr, hres.unsat_of_20, ?_, ?_⟩ hm_out
  · intro h02
    obtain ⟨⟨F_cur', hi'⟩, hcl0'⟩ := hres.on_02 h02
    exact ⟨(fullSparseInvW_of_lucky hhdr' hlen' hin' hcl' hel' hi').toSparse,
      by rw [hcl', hcl0']; rfl⟩
  · intro h10
    rw [hel', ← hec, hhdr']; exact hres.on_10 h10

end LeanQbe.T.Examples.Kissat.Proof.Lucky.Shim
