/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Stage-2a Legacy Bridge Primitives for `Proof.Dense.Shim` (`Proof.Dense.ShimBase`)

Pure projection equalities, bidirectional invariant bridges (`FullWitnessInv` ↔ `CoreWitnessInv` /
`Level0WitnessInv`, `FullArenaClausesInv` ↔ `ArenaClausesInv`, `ModeWatchesInv` ↔ `ModeWatchesInv`),
generic `denseExtraFrame` parameterized by array footprint `as` and extra-state predicate `P_ex`,
and bidirectional `FullMem` / `FullM6HdrMem` ↔ `ArrSet` open/reconstruct theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Dense.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Arena/Watch Projection Equalities & Header `toNat` Helpers -/

public theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, Spec.Arena.arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold Spec.Arena.arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_legacy ar alen (p + 1) fuel
      · rfl
    · rfl

public theorem arenaNextOff_eq_legacy (ar : List (BitVec 32)) (alen cref : Nat) :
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

public theorem arenaScanRefs_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, Spec.Dense.arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold Spec.Dense.arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, arenaScanRefs_eq_legacy]
    · rfl

public theorem arenaClauseRefs_eq_legacy (k : FullCoreState) :
    Spec.Dense.arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

public theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

public theorem hdr_cap_toNat_eqs (c : FullCfg) (s : FullState) :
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

public theorem hdr_cur_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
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
  have hcv := hlen.core_ok.cur_vars_le; have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le; have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le; have htl := hlen.core_ok.tmp_len_le
  have hmc := hlen.core_ok.min_clr_len_le
  dsimp only [toFullHdr]
  exact ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

public theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le; have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

public theorem hdr_extend_len_toNat {c : FullCfg} {s : FullState}
    (hext : s.scratch.extend_len ≤ c.extend_cap) :
    (toFullHdr c s).extend_len.toNat = s.scratch.extend_len := by
  have he := c.hext; unfold dimacsBound at he
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

public theorem denseHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : DenseHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, hac, hwc, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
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

public theorem denseM6CapBounds_of_legacy (c : FullCfg) (s : FullState) :
    DenseM6CapBounds (toFullHdr c s) := by
  obtain ⟨_, _, _, hdc, hsc, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  exact ⟨hdc.symm ▸ c.hdel, hsc.symm ▸ c.hscr⟩

public theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) {as : List ArrayFieldTag} (hmin : .min_stk ∉ as) :
    ArrLensOk (toFullHdr c s) as (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec, _, _⟩ := hdr_cap_toNat_eqs c s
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

public theorem watchLargeOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64) :
    WatchLargeOk (toFullHdr c s) s.core.arena s.core.vals s.core.lvl
      s.core.wvec s.core.wstk s.scratch.wsort := by
  have hb := denseHdrBounds_of_legacy hlen
  obtain ⟨hmv, hac, hwc, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  exact
    { max_vars_lt := hb.max_vars_lt, arena_cap_lt := hb.arena_cap_lt, wcap_lt := hb.wcap_lt
      cur_vars_le := hb.cur_vars_le, arena_len_le := hb.arena_len_le, wlen_le := hb.wlen_le
      ar_len := hlen.core_ok.arena_len_arr.trans hac.symm
      vals_len := hlen.core_ok.vals_len.trans (by rw [hmv])
      lvl_len := hlen.core_ok.lvl_len.trans hmv.symm
      wvec_len := hlen.core_ok.wvec_len.trans (by rw [hmv])
      wstk_len := hlen.core_ok.wstk_len_arr.trans hwc.symm
      wsort_len := hlen.scratch_ok.wsort_len.trans (by rw [hmv])
      dense_zero := hdm }

/-! ## 2. Bidirectional Arena, Watch & Witness Invariant Bridges -/

public theorem watchStackLayout_of_legacy {k : FullCoreState}
    (h : Proof.Spec.WatchStackLayout k) :
    Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk :=
  { bounds := h.bounds, pos_off := h.pos_off, disjoint := h.disjoint
    no_sentinel := h.no_sentinel }

public theorem watchStackLayout_to_legacy {k : FullCoreState}
    (h : Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk) :
    Proof.Spec.WatchStackLayout k :=
  { bounds := h.bounds, pos_off := h.pos_off, disjoint := h.disjoint
    no_sentinel := h.no_sentinel }

public theorem occCountOk_of_legacy {c : FullCfg} {s : FullState} {lit : BitVec 32}
    (hlen : s.LengthsOk c) (hlay : Proof.Spec.WatchStackLayout s.core)
    (hlit : lit.toNat < 2 * s.core.cur_vars) :
    OccCountOk s.core.wvec s.core.wstk lit := by
  have hb := denseHdrBounds_of_legacy hlen
  obtain ⟨hmv, _, hwc, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, _, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact occCountOk_of_layout hb (hcv.symm ▸ hlit)
    (hlen.core_ok.wvec_len.trans (by rw [hmv]))
    (hlen.core_ok.wstk_len_arr.trans hwc.symm)
    (by rw [hcv, hwl]; exact watchStackLayout_of_legacy hlay)

public theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : FullArenaClausesInv c F_cur k) :
    Spec.Dense.ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena := by
  have hrefs := arenaClauseRefs_eq_legacy k
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hrefs] at hr
    have hwf := h.refs_wf r hr
    simp only [arenaNextOff_eq_legacy] at hwf ⊢
    exact hwf
  · rw [hrefs] at hr; exact h.shrk_term r hr
  · rw [hrefs] at hr; exact h.lits_lt r hr
  · rw [hrefs] at hr; exact h.entails r hr

public theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : Spec.Dense.ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena) :
    FullArenaClausesInv c F_cur k := by
  have hrefs := arenaClauseRefs_eq_legacy k
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← hrefs] at hr
    have hwf := h.refs_wf r hr
    simp only [arenaNextOff_eq_legacy] at hwf ⊢
    exact hwf
  · rw [← hrefs] at hr; exact h.shrk_term r hr
  · rw [← hrefs] at hr; exact h.lits_lt r hr
  · rw [← hrefs] at hr; exact h.entails r hr

public theorem arenaVarsNodup_of_legacy {s : FullState} (h : FullArenaVarsNodup s) :
    Spec.Dense.ArenaVarsNodup s.core.arena_len s.core.arena := fun r hr hng => by
  rw [arenaClauseRefs_eq_legacy] at hr
  exact h r hr hng

public theorem arenaVarsNodup_to_legacy {s : FullState}
    (h : Spec.Dense.ArenaVarsNodup s.core.arena_len s.core.arena) :
    FullArenaVarsNodup s := fun r hr hng => by
  change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy] at hr
  exact h r hr hng

public theorem arenaPermEq_of_legacy {k k' : FullCoreState}
    (h : FullArenaPermEq k k') :
    Spec.Dense.ArenaPermEq k.arena_len k.arena k'.arena := by
  have hr1 := arenaClauseRefs_eq_legacy k
  have hr2 : Spec.Dense.arenaClauseRefs k'.arena k.arena_len = fullArenaClauseRefsCore k' := by
    rw [← h.1]; exact arenaClauseRefs_eq_legacy k'
  refine ⟨by rw [hr2, hr1]; exact h.2.1, fun r hr => ?_⟩
  rw [hr1] at hr
  exact h.2.2 r hr

public theorem arenaPermEq_to_legacy {k k' : FullCoreState} (hal : k'.arena_len = k.arena_len)
    (h : Spec.Dense.ArenaPermEq k.arena_len k.arena k'.arena) :
    FullArenaPermEq k k' := by
  have hr1 := arenaClauseRefs_eq_legacy k
  have hr2 := arenaClauseRefs_eq_legacy k'
  refine ⟨hal, by rw [← hr2, ← hr1, hal]; exact h.1, fun r hr => ?_⟩
  rw [← hr1] at hr
  exact h.2 r hr

public theorem lastLearnedWf_of_legacy {s : FullState} (h : FullLastLearnedWf s) :
    Spec.Dense.LastLearnedWf s.core.arena_len s.core.arena s.scratch.last_learned := fun i hi => by
  have h0 := h i hi
  dsimp only at h0 ⊢
  rwa [arenaClauseRefs_eq_legacy]

public theorem lastLearnedWf_to_legacy {s : FullState}
    (h : Spec.Dense.LastLearnedWf s.core.arena_len s.core.arena s.scratch.last_learned) :
    FullLastLearnedWf s := fun i hi => by
  have h0 := h i hi
  dsimp only at h0 ⊢
  change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s.core
  rwa [← arenaClauseRefs_eq_legacy]

public theorem watchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.WatchSliceOk F_cur k lit p rem) :
    Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs.symm ▸ h5) ih

public theorem watchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur k lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih => exact .large h1 h2 h3 h4 (hrefs ▸ h5) ih

public theorem watchLargePairs_eq_arena {wstk : List (BitVec 32)} :
    ∀ rem p : Nat,
      Proof.Spec.watchLargePairs wstk p rem = Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _ => rfl
  | r + 1, p => by
    unfold Proof.Spec.watchLargePairs Spec.Arena.arenaWatchLargePairs
    by_cases hfl : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl | succ r' => exact congrArg _ (watchLargePairs_eq_arena r' (p + 2))
    · simp only [hfl, ↓reduceIte]; exact watchLargePairs_eq_arena r (p + 1)

public theorem denseWatchLargeOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hb : FullBcpInv s.core) :
    DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  have hdm_eq : (toFullHdr c s).dense_mode = s.core.dense_mode := rfl
  intro hdm l hl
  have hwp := hb.watch_ok (hdm_eq ▸ hdm) l (hcv ▸ hl)
  unfold WatchLargePairsOk at hwp
  unfold Spec.Arena.arenaWatchLargePairsOk
  unfold fullArenaClauseGarbCore fullArenaHdrCore at hwp
  dsimp only [toArrVals]
  rw [hal, hcv, hoom, hrefs, ← watchLargePairs_eq_arena]
  simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOffCore, fullWatchSizeCore]
    using hwp

public theorem fullBcpInv_of_dense {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c)
    (hsrch : Spec.Arena.arenaLargeSrchOk (Spec.Dense.arenaClauseRefs (toArrVals s).arena
      (toFullHdr c s).arena_len.toNat) (toArrVals s).arena)
    (hwat : DenseWatchLargeOk (toFullHdr c s) (toArrVals s)) :
    FullBcpInv s.core := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  have hdm_eq : (toFullHdr c s).dense_mode = s.core.dense_mode := rfl
  refine ⟨?_, fun hdm l hl => ?_⟩
  · change Spec.Arena.arenaLargeSrchOk (Spec.Dense.arenaClauseRefs s.core.arena
      (toFullHdr c s).arena_len.toNat) s.core.arena at hsrch
    rwa [hal, hrefs] at hsrch
  · have hwp := hwat (hdm_eq.symm ▸ hdm) l (hcv.symm ▸ hl)
    unfold Spec.Arena.arenaWatchLargePairsOk at hwp
    dsimp only [toArrVals] at hwp
    rw [hal, hcv, hoom, hrefs, ← watchLargePairs_eq_arena] at hwp
    unfold WatchLargePairsOk fullArenaClauseGarbCore fullArenaHdrCore
    simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOffCore, fullWatchSizeCore]
      using hwp

public theorem denseWatchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.DenseWatchSliceOk F_cur k lit p rem) :
    Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih => exact .occ h1 h2 h3 h4 h5 (hrefs.symm ▸ h6) ih

public theorem denseWatchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.DenseWatchSliceOk F_cur k lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih => exact .occ h1 h2 h3 h4 h5 (hrefs ▸ h6) ih

public theorem watchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.WatchesInv F_cur k) :
    Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩

public theorem watchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.WatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.WatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => watchSliceOk_to_legacy (h.slices l hl)⟩

public theorem denseWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.DenseWatchesInv F_cur k) :
    Spec.Dense.DenseWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk :=
  ⟨watchStackLayout_of_legacy h.layout, fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

public theorem denseWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.DenseWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.arena k.wvec k.wstk) :
    Proof.Spec.DenseWatchesInv F_cur k :=
  ⟨watchStackLayout_to_legacy h.layout, fun l hl => denseWatchSliceOk_to_legacy (h.slices l hl)⟩

public theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  unfold Proof.Spec.ModeWatchesInv at h
  unfold Spec.Dense.ModeWatchesInv
  split
  · exact watchesInv_of_legacy (by simpa [*] using h)
  · exact denseWatchesInv_of_legacy (by simpa [*] using h)

public theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk) :
    Proof.Spec.ModeWatchesInv F_cur k := by
  unfold Spec.Dense.ModeWatchesInv at h
  unfold Proof.Spec.ModeWatchesInv
  split
  · exact watchesInv_to_legacy (by simpa [*] using h)
  · exact denseWatchesInv_to_legacy (by simpa [*] using h)

/-- Decision-literal bounds for `frame_dec[1 ..= cur_level]` (vacuous at `cur_level = 0`). -/
@[expose] public def FrameDecOk (h : FullHdr) (fd : List (BitVec 32)) : Prop :=
  ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat → (fd[L]?.getD 0#32).toNat < 2 * h.cur_vars.toNat

public theorem frameDecOk_of_level0 {h : FullHdr} {fd : List (BitVec 32)}
    (hl0 : h.cur_level = 0#64) : FrameDecOk h fd := fun L h1 hle => by
  have : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  omega

public theorem frameDecOk_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core) :
    FrameDecOk (toFullHdr c s) s.core.frame_dec := fun L h1 hle => by
  obtain ⟨hcv, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  rw [hcv]; exact hw.frame_dec_lt L h1 (hcl ▸ hle)

public theorem coreWitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core) :
    CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, hwl, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy s.core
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
      reason_inv := fun idx hidx hne => by
        rw [hte] at hidx
        have hrs := hw.reason_inv idx hidx hne
        dsimp only [toArrVals] at hrs ⊢
        rw [hcv, hal, hrefs]; exact hrs
      reason_lit_mem := fun idx hidx hne hlg => by
        rw [hte] at hidx
        exact hw.reason_lit_mem idx hidx hne hlg
      srch_ok := by
        dsimp only [toArrVals]
        rw [hal, hrefs]; exact hw.bcp_ok.srch_ok }

public theorem coreWitnessInv_to_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c)
    (hcl : (toFullHdr c s).cur_level.toNat = s.core.cur_level)
    (hfd : FrameDecOk (toFullHdr c s) s.core.frame_dec)
    (hw : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s))
    (hwat : DenseWatchLargeOk (toFullHdr c s) (toArrVals s)) :
    FullWitnessInv c F0 F_cur s.core := by
  obtain ⟨hcv, hal, hwl, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := arenaClausesInv_to_legacy (by have ha := hw.arena; rwa [hcv, hal] at ha)
      watches := modeWatchesInv_to_legacy (by have hm := hw.watches; rwa [hcv, hal, hwl] at hm)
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
      frame_dec_lt := fun L h1 hle => by
        have hf := hfd L h1 (hcl.symm ▸ hle); rwa [hcv] at hf
      reason_inv := fun idx hidx hne => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx) hne
        dsimp only [toArrVals] at hrs
        rw [hcv, hal, hrefs] at hrs; exact hrs
      reason_lit_mem := fun idx hidx hne hlg =>
        hw.reason_lit_mem idx (hte.symm ▸ hidx) hne hlg
      bcp_ok := fullBcpInv_of_dense hlen hw.srch_ok hwat }

public theorem level0WitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core)
    (hl0 : s.core.cur_level = 0) :
    Level0WitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) :=
  (coreWitnessInv_of_legacy hlen hw).toLevel0 (by simp [toFullHdr, hl0])

public theorem level0WitnessInv_to_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c)
    (hcl : (toFullHdr c s).cur_level.toNat = s.core.cur_level)
    (hft0 : (s.core.frame_trail[0]?.getD 0#32).toNat ≤ s.core.trail_end)
    (hw : Level0WitnessInv F0 F_cur (toFullHdr c s) (toArrVals s))
    (hwat : DenseWatchLargeOk (toFullHdr c s) (toArrVals s)) :
    FullWitnessInv c F0 F_cur s.core := by
  obtain ⟨_, _, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact coreWitnessInv_to_legacy hlen hcl (frameDecOk_of_level0 hw.cur_level_zero)
    (hw.toCore (by rw [hte]; exact hft0)) hwat

public theorem coreWitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : CoreWitnessInv F0 F_cur h vs₁) : CoreWitnessInv F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    arena := har.symm ▸ hw.arena, watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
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
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hw.srch_ok }

public theorem level0WitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hwv : vs₂.watch_vec = vs₁.watch_vec)
    (har : vs₂.arena = vs₁.arena) (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : Level0WitnessInv F0 F_cur h vs₁) : Level0WitnessInv F0 F_cur h vs₂ :=
  { cur_level_zero := hw.cur_level_zero, ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound, arena := har.symm ▸ hw.arena
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup, vals_domain := hva.symm ▸ hw.vals_domain
    vals_true_iff := hva.symm ▸ htr.symm ▸ hw.vals_true_iff
    vals_false_iff := hva.symm ▸ htr.symm ▸ hw.vals_false_iff
    lvl_zero := hlv.symm ▸ htr.symm ▸ hw.lvl_zero
    level0_sound := htr.symm ▸ hw.level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hw.trail_pos_inv
    level0_rsn_none := hrs.symm ▸ htr.symm ▸ hw.level0_rsn_none
    srch_ok := har.symm ▸ hw.srch_ok }

/-- Transport `FullWitnessInv` across an arena permutation and watch-table update (all other
witness-bearing fields unchanged), used by `kissat_watch_large_clauses`. -/
public theorem fullWitnessInv_of_arenaPermEq_watches {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k k' : FullCoreState}
    (hw : FullWitnessInv c F0 F_cur k)
    (ha' : FullArenaClausesInv c F_cur k')
    (hmw' : Proof.Spec.ModeWatchesInv F_cur k')
    (hbcp' : FullBcpInv k')
    (hperm : FullArenaPermEq k k')
    (hcv : k'.cur_vars = k.cur_vars) (hinc : k'.inconsistent = k.inconsistent)
    (hcl : k'.cur_level = k.cur_level) (hte : k'.trail_end = k.trail_end)
    (hva : k'.vals = k.vals) (hlv : k'.lvl = k.lvl) (hrs : k'.rsns = k.rsns)
    (htr : k'.trl = k.trl) (htp : k'.trail_pos = k.trail_pos)
    (hft : k'.frame_trail = k.frame_trail) (hfd : k'.frame_dec = k.frame_dec) :
    FullWitnessInv c F0 F_cur k' :=
  { ext_sound := hcv.symm ▸ hw.ext_sound
    inconsistent_sound := hinc.symm ▸ hw.inconsistent_sound
    arena := ha', watches := hmw'
    cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
    trail_lits_lt := by rw [hte, hcv, htr]; exact hw.trail_lits_lt
    trail_vars_nodup := by rw [hte, htr]; exact hw.trail_vars_nodup
    vals_domain := by rw [hcv, hva]; exact hw.vals_domain
    vals_true_iff := by rw [hcv, hva, hte, htr]; exact hw.vals_true_iff
    vals_false_iff := by rw [hcv, hva, hte, htr]; exact hw.vals_false_iff
    lvl_le := by rw [hte, hcl, hlv, htr]; exact hw.lvl_le
    dec_earliest := by rw [hte, hlv, hrs, htr]; exact hw.dec_earliest
    levels_inhabited := by rw [hcl, hte, hlv, htr]; exact hw.levels_inhabited
    level0_sound := by rw [hte, hlv, htr]; exact hw.level0_sound
    trail_pos_inv := by rw [hte, htp, htr]; exact hw.trail_pos_inv
    level0_rsn_none := by rw [hte, hlv, hrs, htr]; exact hw.level0_rsn_none
    frame_trail_lt := by rw [hcl, hte, hft]; exact hw.frame_trail_lt
    frame_trail_mono := by rw [hcl, hft]; exact hw.frame_trail_mono
    frame_trail_before_lt := by rw [hcl, hft, hlv, htr]; exact hw.frame_trail_before_lt
    frame_dec_lt := by rw [hcl, hcv, hfd]; exact hw.frame_dec_lt
    reason_inv := fun idx hidx hne => by
      rw [hte] at hidx
      have hne0 :
          k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
        rwa [htr, hrs] at hne
      have hr := hw.reason_inv idx hidx hne0
      dsimp only at hr ⊢
      rw [htr, hrs]
      by_cases hbin : (k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32
      · simp only [eq_true hbin, ↓reduceIte] at hr ⊢
        rwa [hcv, hlv]
      · simp only [eq_false hbin, ↓reduceIte] at hr ⊢
        obtain ⟨hmem, hng, hq⟩ := hr
        obtain ⟨_, hg, hp⟩ := hperm.2.2 _ hmem
        refine ⟨hperm.2.1.symm ▸ hmem, hg.trans hng, fun q hql => ?_⟩
        rw [hlv]
        exact hq q (hp.mem_iff.mp hql)
    reason_lit_mem := fun idx hidx hne hlg => by
      rw [hte] at hidx
      rw [htr, hrs] at hne hlg ⊢
      have hr := hw.reason_inv idx hidx hne
      have hm := hw.reason_lit_mem idx hidx hne hlg
      dsimp only at hr hm ⊢
      simp only [hlg, ne_eq, not_true_eq_false, ↓reduceIte] at hr
      exact (hperm.2.2 _ hr.1).2.2.mem_iff.mpr hm
    bcp_ok := hbcp' }

/-- Legacy M6 extension relation (`Proof.Spec.M6ExtW2bPres`), instantiated as `ExtRel` in
Stage-2a framed proofs. -/
@[expose] public def M6ExtW2aRelLegacy (ext ext' : List (BitVec 64)) : Prop :=
  M6HdrExtInitOk ext → M6HdrExtInitOk ext' ∧ Proof.Spec.M6ExtW2bPres ext ext'

public theorem m6ExtW2aRelLegacy_refl (ext : List (BitVec 64)) : M6ExtW2aRelLegacy ext ext :=
  fun hi => ⟨hi, Proof.Spec.M6ExtW2bPres.refl ext⟩

public theorem m6ExtW2aRelLegacy_trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : M6ExtW2aRelLegacy e1 e2) (h23 : M6ExtW2aRelLegacy e2 e3) :
    M6ExtW2aRelLegacy e1 e3 := fun hi =>
  let ⟨hi2, p12⟩ := h12 hi
  let ⟨hi3, p23⟩ := h23 hi2
  ⟨hi3, Proof.Spec.M6ExtW2bPres.trans p12 p23⟩

/-! ## 3. Generic `denseExtraFrame`, `patchArrs` & `FullMem` / `FullM6HdrMem` Reconstructors -/

/-- Complement of footprint `as` inside `ArrayFieldTag.all`. -/
@[expose] public def denseExtraTags (as : List ArrayFieldTag) : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ as)

/-- Generic framed legacy state carried through `F` in `Proof.Dense.Cert`: pins `hp = c.hdr`,
ties `h.cfg` to `c`, keeps legacy length bounds for scalar cursors outside `DenseHdrBounds`,
enforces a caller-chosen predicate `P_ex s_ex h`, and owns `c.pad` + all arrays outside `as`. -/
@[expose] public def denseExtraFrame (c : FullCfg) (as : List ArrayFieldTag)
    (P_ex : FullState → FullHdr → Prop) (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop :=
  fun m =>
    ∃ s_ex : FullState,
      hp = c.hdr ∧ (toFullHdr c s_ex).CfgEq h ∧ s_ex.LengthsOk c ∧
      h.tmp_len.toNat ≤ c.max_vars ∧
      h.min_clr_len.toNat ≤ c.max_vars ∧ h.extend_len.toNat ≤ c.extend_cap ∧
      P_ex s_ex h ∧ (ArrSet h (denseExtraTags as) (toArrVals s_ex) ⋆ c.pad) m

public theorem denseExtraFrame_congr {c : FullCfg} {as : List ArrayFieldTag}
    {P_ex : FullState → FullHdr → Prop} {hp : BitVec 64} {h h' : FullHdr}
    (hfr : DenseHdrFrame h h') (hP : ∀ s_ex, P_ex s_ex h ↔ P_ex s_ex h') :
    denseExtraFrame c as P_ex hp h = denseExtraFrame c as P_ex hp h' := by
  funext m; apply propext; constructor
  · rintro ⟨s_ex, rfl, hcs, hlen, htl, hmcl, hel, hpex, hm⟩
    exact ⟨s_ex, rfl, hcs.trans hfr.cfg, hlen,
      by rw [hfr.tmp_len]; exact htl,
      by rw [hfr.min_clr_len]; exact hmcl, by rw [hfr.extend_len]; exact hel,
      (hP s_ex).mp hpex, by rwa [← ArrSet.congr_hdr hfr.cfg]⟩
  · rintro ⟨s_ex, rfl, hcs, hlen, htl, hmcl, hel, hpex, hm⟩
    exact ⟨s_ex, rfl, hcs.trans hfr.cfg.symm, hlen,
      by rw [← hfr.tmp_len]; exact htl,
      by rw [← hfr.min_clr_len]; exact hmcl, by rw [← hfr.extend_len]; exact hel,
      (hP s_ex).mpr hpex, by rwa [ArrSet.congr_hdr hfr.cfg]⟩

/-- Select array `a` from `vs` when `a ∈ as`, else keep `s`'s existing array. -/
private def pickArr (as : List ArrayFieldTag) (s : FullState) (vs : ArrVals)
    (a : ArrayFieldTag) : List (Val a.elemTy) :=
  if a ∈ as then vs a else (toArrVals s) a

/-- Patch only the array fields in `as` of `s` with values from `vs`. -/
private def patchArrs (as : List ArrayFieldTag) (s : FullState) (vs : ArrVals) :
    FullState :=
  { core :=
      { s.core with
        vals := pickArr as s vs .values, lit_mark := pickArr as s vs .lit_mark
        mrk := pickArr as s vs .mark, flags := pickArr as s vs .flags
        lvl := pickArr as s vs .level, rsns := pickArr as s vs .reason
        trl := pickArr as s vs .trail, trail_pos := pickArr as s vs .trail_pos
        tmp := pickArr as s vs .tmp_lits, min_clr := pickArr as s vs .min_clr
        frame_trail := pickArr as s vs .frame_trail, frame_dec := pickArr as s vs .frame_dec
        wvec := pickArr as s vs .watch_vec, repr := pickArr as s vs .repr
        min_stk := pickArr as s vs .min_stk, arena := pickArr as s vs .arena
        wstk := pickArr as s vs .watch_stk }
    scratch :=
      { s.scratch with
        walk_vals := pickArr as s vs .walk_vals, phases := pickArr as s vs .phases
        phases_target := pickArr as s vs .phases_target
        phases_best := pickArr as s vs .phases_best, walk_best := pickArr as s vs .walk_best
        heap := pickArr as s vs .heap, pos := pickArr as s vs .pos
        shrink_stk := pickArr as s vs .shrink_stk, q_prev := pickArr as s vs .q_prev
        q_next := pickArr as s vs .q_next, q_stamp := pickArr as s vs .q_stamp
        wsort := pickArr as s vs .wsort, work_stk1 := pickArr as s vs .work_stk1
        work_stk2 := pickArr as s vs .work_stk2, tarjan_mark := pickArr as s vs .tarjan_mark
        tarjan_reach := pickArr as s vs .tarjan_reach, score := pickArr as s vs .score
        sim_sig := pickArr as s vs .sim_sig, glue_used := pickArr as s vs .glue_used
        last_learned := pickArr as s vs .last_learned, delayed := pickArr as s vs .delayed
        red_refs := pickArr as s vs .red_refs, extend_stk := pickArr as s vs .extend_stk
        scratch_buf := pickArr as s vs .scratch_buf } }

private theorem toArrVals_patchArrs_mem {as : List ArrayFieldTag} {s : FullState} {vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ as) :
    (toArrVals (patchArrs as s vs)) a = vs a := by
  cases a <;> (simp only [ArrVals.get, toArrVals, patchArrs, pickArr, ha, ↓reduceIte]; rfl)

private theorem toArrVals_patchArrs_not_mem {as : List ArrayFieldTag} {s : FullState}
    {vs : ArrVals} {a : ArrayFieldTag} (ha : a ∉ as) :
    (toArrVals (patchArrs as s vs)) a = (toArrVals s) a := by
  cases a <;> (simp only [ArrVals.get, toArrVals, patchArrs, pickArr, ha, ↓reduceIte]; rfl)

private def zeroNatScalars (s : FullState) : FullState :=
  { core := { s.core with cur_level := 0 }
    scratch := { s.scratch with extend_len := 0 } }

public theorem fullM6_focus_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (FullMem c s ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr at hm
  rw [sep_assoc] at hm
  exact sep_swap_l hm

public theorem fullM6_unfocus_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullMem c s ⋆ (array64 (c.hdr - 2304) ext ⋆ R)) m) :
    (FullM6HdrMem c ext s ⋆ R) m := by
  unfold FullM6HdrMem m6ExtMem m6ExtAddr
  rw [sep_assoc]
  exact sep_swap_l hm

public theorem open_dense {c : FullCfg} {as : List ArrayFieldTag} (hnd : as.Nodup)
    {P_ex : FullState → FullHdr → Prop} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : s.LengthsOk c) (hext : s.scratch.extend_len ≤ c.extend_cap)
    (hP : P_ex s (toFullHdr c s)) (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) as (toArrVals s) ⋆
      denseExtraFrame c as P_ex c.hdr (toFullHdr c s) ⋆ R) m := by
  rw [fullMem_carve_arrSet c s as hnd] at hm
  obtain ⟨_, _, _, _, _, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  have hel := hdr_extend_len_toNat hext
  have hm1 : ((Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) as (toArrVals s)) ⋆
      (ArrSet (toFullHdr c s) (denseExtraTags as) (toArrVals s) ⋆ c.pad) ⋆ R) m := by
    simpa only [denseExtraTags, sep_assoc] using hm
  exact sep_mono_mid (fun _ h2 =>
    ⟨s, rfl, rfl, hlen,
      by rw [htl]; exact hlen.core_ok.tmp_len_le,
      by rw [hmc]; exact hlen.core_ok.min_clr_len_le,
      by rw [hel]; exact hext, hP, h2⟩) hm1

public theorem open_denseM6 {c : FullCfg} {as : List ArrayFieldTag} (hnd : as.Nodup)
    {P_ex : FullState → FullHdr → Prop} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : s.LengthsOk c)
    (hext : s.scratch.extend_len ≤ c.extend_cap) (hP : P_ex s (toFullHdr c s))
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      ArrSet (toFullHdr c s) as (toArrVals s) ⋆
      denseExtraFrame c as P_ex c.hdr (toFullHdr c s) ⋆ R) m := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s as hnd] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  obtain ⟨_, _, _, _, _, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  have hel := hdr_extend_len_toNat hext
  have hm1 : (((Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext) ⋆
      ArrSet (toFullHdr c s) as (toArrVals s)) ⋆
      (ArrSet (toFullHdr c s) (denseExtraTags as) (toArrVals s) ⋆ c.pad) ⋆ R) m := by
    simpa only [denseExtraTags, sep_assoc] using hm
  exact sep_mono_mid (fun _ h2 =>
    ⟨s, rfl, rfl, hlen,
      by rw [htl]; exact hlen.core_ok.tmp_len_le,
      by rw [hmc]; exact hlen.core_ok.min_clr_len_le,
      by rw [hel]; exact hext, hP, h2⟩) hm1

private theorem patchArrs_tag_len {c : FullCfg} {as : List ArrayFieldTag}
    {s_ex : FullState} {h : FullHdr} {vs : ArrVals}
    (hcfg : (toFullHdr c s_ex).CfgEq h) (hlen_ex : s_ex.LengthsOk c)
    (hlen : ArrLensOk h as vs) (a : ArrayFieldTag) (hnotmin : a ≠ .min_stk)
    {n : Nat} (hexp : expectedArrLen (toFullHdr c s_ex) a = n) :
    ((toArrVals (patchArrs as s_ex vs)) a).length = n := by
  by_cases ha : a ∈ as
  · rw [toArrVals_patchArrs_mem ha, hlen a ha, expectedArrLen_congr_hdr hcfg, hexp]
  · rw [toArrVals_patchArrs_not_mem ha]
    have h0 := arrLensOk_of_legacy hlen_ex (as := [a]) (by simp [Ne.symm hnotmin]) a (by simp)
    exact h0.trans hexp

public theorem reconstruct_dense {c : FullCfg} {as : List ArrayFieldTag} (hnd : as.Nodup)
    (hmin : .min_stk ∉ as) {P_ex : FullState → FullHdr → Prop}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DenseHdrBounds h) (hlen_vs : ArrLensOk h as vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ denseExtraFrame c as P_ex hp h ⋆ R) m) :
    ∃ (s_ex s : FullState),
      hp = c.hdr ∧ s_ex.LengthsOk c ∧ P_ex s_ex h ∧
      toFullHdr c s = h ∧ s.LengthsOk c ∧ s.scratch.extend_len ≤ c.extend_cap ∧
      (∀ a ∈ as, (toArrVals s) a = vs a) ∧
      (∀ a ∉ as, (toArrVals s) a = (toArrVals s_ex) a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧ s.core.arena_len = h.arena_len.toNat ∧
      s.core.wlen = h.wlen.toNat ∧ s.core.trail_end = h.trail_end.toNat ∧
      s.core.propagated = h.propagated.toNat ∧ s.core.tmp_len = h.tmp_len.toNat ∧
      s.core.min_clr_len = h.min_clr_len.toNat ∧ s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s.core.fuel = h.fuel ∧ s.core.dense_mode = h.dense_mode ∧
      s.core.inconsistent = h.inconsistent ∧ s.core.oom = h.oom ∧
      s.core.d_cur = h.d.cur ∧ s.core.d_val = h.d.val ∧ s.core.probing = h.probing ∧
      (FullMem c s ⋆ R) m := by
  rw [sep_iff] at hm; rcases hm with ⟨m123, m4, hu1, hd1, hm123, hm4⟩
  rw [sep_iff] at hm123; rcases hm123 with ⟨m12, m3, hu2, hd2, hm12, hm3⟩
  rcases hm3 with ⟨s_ex, rfl, hcfg, hlen_ex, htl_le, hmcl_le, hel_le, hP, hm3⟩
  let s0 := zeroNatScalars (patchArrs as s_ex vs)
  let s := s0.withHdr h
  have hcfg0 : (toFullHdr c s0).CfgEq h := hcfg
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr hcfg0
  have hin : ∀ a ∈ as, (toArrVals s) a = vs a := fun a ha => by
    change (toArrVals (patchArrs as s_ex vs)) a = vs a
    exact toArrVals_patchArrs_mem ha
  have hout : ∀ a ∉ as, (toArrVals s) a = (toArrVals s_ex) a := fun a ha => by
    change (toArrVals (patchArrs as s_ex vs)) a = (toArrVals s_ex) a
    exact toArrVals_patchArrs_not_mem ha
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap
  unfold dimacsBound at hmx har hwcl
  have hcv : s.core.cur_vars = h.cur_vars.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_core_cur_vars]
    exact keep_nat_eq (by have := hlen_ex.core_ok.cur_vars_le; omega) h.cur_vars
  have hal : s.core.arena_len = h.arena_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_core_arena_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.arena_len_le; omega) h.arena_len
  have hwl : s.core.wlen = h.wlen.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_core_wlen]
    exact keep_nat_eq (by have := hlen_ex.core_ok.wlen_le; omega) h.wlen
  have hte : s.core.trail_end = h.trail_end.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_core_trail_end]
    have h1 := hlen_ex.core_ok.trail_end_le; have h2 := hlen_ex.core_ok.cur_vars_le
    exact keep_nat_eq (by omega) h.trail_end
  have hpr : s.core.propagated = h.propagated.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_core_propagated]
    have h1 := hlen_ex.core_ok.propagated_le; have h2 := hlen_ex.core_ok.trail_end_le
    have h3 := hlen_ex.core_ok.cur_vars_le
    exact keep_nat_eq (by omega) h.propagated
  have htl : s.core.tmp_len = h.tmp_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_core_tmp_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.tmp_len_le; omega) h.tmp_len
  have hmc : s.core.min_clr_len = h.min_clr_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_core_min_clr_len]
    exact keep_nat_eq (by have := hlen_ex.core_ok.min_clr_len_le; omega) h.min_clr_len
  have hcl : s.core.cur_level = h.cur_level.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_core_cur_level]
    exact keep_nat_eq (by decide) h.cur_level
  have hel : s.scratch.extend_len = h.extend_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchArrs, withHdr_scratch_extend_len]
    exact keep_nat_eq (by decide) h.extend_len
  obtain ⟨hmv_c, hac_c, hwc_c, hdc_c, hsc_c, hrc_c, hec_c, _, _⟩ := hdr_cap_toNat_eqs c s_ex
  have hmv_eq : h.max_vars = (toFullHdr c s_ex).max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac_eq : h.arena_cap = (toFullHdr c s_ex).arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc_eq : h.wcap = (toFullHdr c s_ex).wcap := congrArg FullHdrCfg.wcap hcfg
  have hmv : h.max_vars.toNat = c.max_vars := by rw [hmv_eq]; exact hmv_c
  have hac : h.arena_cap.toNat = c.arena_cap := by rw [hac_eq]; exact hac_c
  have hwc : h.wcap.toNat = c.wcap := by rw [hwc_eq]; exact hwc_c
  have htag := fun a hnm n hexp => patchArrs_tag_len hcfg hlen_ex hlen_vs a hnm (n := n) hexp
  have hlen : s.LengthsOk c :=
    { core_ok :=
        { vals_len := htag .values (by decide) _ (by simp [expectedArrLen, hmv_c])
          lit_mark_len := htag .lit_mark (by decide) _ (by simp [expectedArrLen, hmv_c])
          mrk_len := htag .mark (by decide) _ (by simp [expectedArrLen, hmv_c])
          flags_len := htag .flags (by decide) _ (by simp [expectedArrLen, hmv_c])
          lvl_len := htag .level (by decide) _ (by simp [expectedArrLen, hmv_c])
          rsns_len := htag .reason (by decide) _ (by simp [expectedArrLen, hmv_c])
          trl_len := htag .trail (by decide) _ (by simp [expectedArrLen, hmv_c])
          trail_pos_len := htag .trail_pos (by decide) _ (by simp [expectedArrLen, hmv_c])
          tmp_len_arr := htag .tmp_lits (by decide) _ (by simp [expectedArrLen, hmv_c])
          min_clr_len_arr := htag .min_clr (by decide) _ (by simp [expectedArrLen, hmv_c])
          frame_trail_len := htag .frame_trail (by decide) _ (by simp [expectedArrLen, hmv_c])
          frame_dec_len := htag .frame_dec (by decide) _ (by simp [expectedArrLen, hmv_c])
          wvec_len := htag .watch_vec (by decide) _ (by simp [expectedArrLen, hmv_c])
          repr_len := htag .repr (by decide) _ (by simp [expectedArrLen, hmv_c])
          min_stk_len := by
            have := hout .min_stk hmin; change s.core.min_stk = s_ex.core.min_stk at this
            rw [this]; exact hlen_ex.core_ok.min_stk_len
          arena_len_arr := htag .arena (by decide) _ (by simp [expectedArrLen, hac_c])
          wstk_len_arr := htag .watch_stk (by decide) _ (by simp [expectedArrLen, hwc_c])
          cur_vars_ge := Nat.zero_le _
          cur_vars_le := by rw [hcv, ← hmv]; exact hb.cur_vars_le
          arena_len_le := by rw [hal, ← hac]; exact hb.arena_len_le
          wlen_le := by rw [hwl, ← hwc]; exact hb.wlen_le
          trail_end_le := by rw [hte, hcv]; exact hb.trail_end_le
          propagated_le := by rw [hpr, hte]; exact hb.propagated_le
          tmp_len_le := by rw [htl]; exact htl_le
          min_clr_len_le := by rw [hmc]; exact hmcl_le }
      scratch_ok :=
        { walk_vals_len := htag .walk_vals (by decide) _ (by simp [expectedArrLen, hmv_c])
          phases_len := htag .phases (by decide) _ (by simp [expectedArrLen, hmv_c])
          phases_target_len := htag .phases_target (by decide) _ (by simp [expectedArrLen, hmv_c])
          phases_best_len := htag .phases_best (by decide) _ (by simp [expectedArrLen, hmv_c])
          walk_best_len := htag .walk_best (by decide) _ (by simp [expectedArrLen, hmv_c])
          heap_len_arr := htag .heap (by decide) _ (by simp [expectedArrLen, hmv_c])
          pos_len := htag .pos (by decide) _ (by simp [expectedArrLen, hmv_c])
          shrink_stk_len := htag .shrink_stk (by decide) _ (by simp [expectedArrLen, hmv_c])
          q_prev_len := htag .q_prev (by decide) _ (by simp [expectedArrLen, hmv_c])
          q_next_len := htag .q_next (by decide) _ (by simp [expectedArrLen, hmv_c])
          q_stamp_len := htag .q_stamp (by decide) _ (by simp [expectedArrLen, hmv_c])
          wsort_len := htag .wsort (by decide) _ (by simp [expectedArrLen, hmv_c])
          work_stk1_len := htag .work_stk1 (by decide) _ (by simp [expectedArrLen, hmv_c])
          work_stk2_len := htag .work_stk2 (by decide) _ (by simp [expectedArrLen, hmv_c])
          tarjan_mark_len := htag .tarjan_mark (by decide) _ (by simp [expectedArrLen, hmv_c])
          tarjan_reach_len := htag .tarjan_reach (by decide) _ (by simp [expectedArrLen, hmv_c])
          score_len := htag .score (by decide) _ (by simp [expectedArrLen, hmv_c])
          sim_sig_len := htag .sim_sig (by decide) _ (by simp [expectedArrLen, hmv_c])
          glue_used_len := htag .glue_used (by decide) _ rfl
          last_learned_len := htag .last_learned (by decide) _ rfl
          delayed_len_arr := htag .delayed (by decide) _ (by simp [expectedArrLen, hdc_c])
          red_refs_len := htag .red_refs (by decide) _ (by simp [expectedArrLen, hrc_c])
          extend_stk_len := htag .extend_stk (by decide) _ (by simp [expectedArrLen, hec_c])
          scratch_buf_len := htag .scratch_buf (by decide) _ (by simp [expectedArrLen, hsc_c]) } }
  have hm_out : (FullMem c s ⋆ R) m := by
    rw [fullMem_carve_arrSet c s as hnd, hhdr]
    have ha1 : ArrSet h as (toArrVals s) = ArrSet h as vs := ArrSet.congr_vals hin
    have ha2 : ArrSet h (denseExtraTags as) (toArrVals s) =
        ArrSet h (denseExtraTags as) (toArrVals s_ex) :=
      ArrSet.congr_vals fun a ha => hout a (by
        simp only [denseExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have h1234 : (((Eq (h.At c.hdr) ⋆ ArrSet h as vs) ⋆
        (ArrSet h (denseExtraTags as) (toArrVals s_ex) ⋆ c.pad)) ⋆ R) m :=
      sep_iff.mpr ⟨m123, m4, hu1, hd1, sep_iff.mpr ⟨m12, m3, hu2, hd2, hm12, hm3⟩, hm4⟩
    rw [ha1]
    change ((Eq (h.At c.hdr) ⋆ ArrSet h as vs ⋆
      ArrSet h (denseExtraTags as) (toArrVals s) ⋆ c.pad) ⋆ R) m
    rw [ha2]
    simpa only [sep_assoc] using h1234
  exact ⟨s_ex, s, rfl, hlen_ex, hP, hhdr, hlen, by rw [hel]; exact hel_le, hin, hout,
    hcv, hal, hwl, hte, hpr, htl, hmc, hcl, hel,
    withHdr_core_fuel s0 h, withHdr_core_dense_mode s0 h, withHdr_core_inconsistent s0 h,
    withHdr_core_oom s0 h, withHdr_core_d_cur s0 h, withHdr_core_d_val s0 h,
    withHdr_core_probing s0 h, hm_out⟩

public theorem reconstruct_denseM6 {c : FullCfg} {as : List ArrayFieldTag} (hnd : as.Nodup)
    (hmin : .min_stk ∉ as) {P_ex : FullState → FullHdr → Prop}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DenseHdrBounds h) (hlen_vs : ArrLensOk h as vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆
      denseExtraFrame c as P_ex hp h ⋆ R) m) :
    ∃ (s_ex s : FullState),
      hp = c.hdr ∧ s_ex.LengthsOk c ∧ P_ex s_ex h ∧
      toFullHdr c s = h ∧ s.LengthsOk c ∧ s.scratch.extend_len ≤ c.extend_cap ∧
      (∀ a ∈ as, (toArrVals s) a = vs a) ∧
      (∀ a ∉ as, (toArrVals s) a = (toArrVals s_ex) a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧ s.core.arena_len = h.arena_len.toNat ∧
      s.core.wlen = h.wlen.toNat ∧ s.core.trail_end = h.trail_end.toNat ∧
      s.core.propagated = h.propagated.toNat ∧ s.core.tmp_len = h.tmp_len.toNat ∧
      s.core.min_clr_len = h.min_clr_len.toNat ∧ s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s.core.fuel = h.fuel ∧ s.core.dense_mode = h.dense_mode ∧
      s.core.inconsistent = h.inconsistent ∧ s.core.oom = h.oom ∧
      s.core.d_cur = h.d.cur ∧ s.core.d_val = h.d.val ∧ s.core.probing = h.probing ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  have hm' : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ denseExtraFrame c as P_ex hp h ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m := by
    have h1 : (array64 (hp - 2304#64) ext ⋆ Eq (h.At hp) ⋆ ArrSet h as vs ⋆
        denseExtraFrame c as P_ex hp h ⋆ R) m := by
      rwa [sep_comm (Eq (h.At hp))] at hm
    have h2 : (array64 (hp - 2304#64) ext ⋆
        (Eq (h.At hp) ⋆ (ArrSet h as vs ⋆ (denseExtraFrame c as P_ex hp h ⋆ R)))) m := by
      simpa only [sep_assoc] using h1
    rw [sep_comm] at h2
    have h3 : (Eq (h.At hp) ⋆ (ArrSet h as vs ⋆
        (denseExtraFrame c as P_ex hp h ⋆ (R ⋆ array64 (hp - 2304#64) ext)))) m := by
      simpa only [sep_assoc] using h2
    rw [sep_comm R (array64 (hp - 2304#64) ext)] at h3
    simpa only [sep_assoc] using h3
  obtain ⟨s_ex, s, rfl, hlen_ex, hP, hhdr, hlen, hel_le, hin, hout,
    hcv, hal, hwl, hte, hpr, htl, hmc, hcl, hel, hfl, hdm, hinc, hoom, hdc, hdv, hpb, hm_f⟩ :=
    reconstruct_dense hnd hmin hb hlen_vs hm'
  exact ⟨s_ex, s, rfl, hlen_ex, hP, hhdr, hlen, hel_le, hin, hout,
    hcv, hal, hwl, hte, hpr, htl, hmc, hcl, hel, hfl, hdm, hinc, hoom, hdc, hdv, hpb,
    fullM6_unfocus_fullMem hm_f⟩

end LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
