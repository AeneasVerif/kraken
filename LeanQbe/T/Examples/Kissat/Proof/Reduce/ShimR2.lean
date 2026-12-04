/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Reduce.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reduce.ShimR1
public import LeanQbe.T.Examples.Kissat.Spec.Reduce
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Spec Adapters for `Kissat.Proof.Reduce` R2 Functions (`Proof.Reduce.ShimR2`)

Proves `oldSpec.Le newSpec` via `LegacyBridge` / `LegacyBridgeArrSet` / `LegacyBridgeM6` for the
`2` R2 orchestrators of `Src.Reduce.fns` (`kissat_reduce_purge` and `kissat_reduce`), plus the
complete `5`-row `reduce_specRowsLe : SpecRowsLe Proof.Reduce.Spec.specs Spec.Reduce.specs`
combining `ShimR1` and `ShimR2`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Reduce

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Arena, Watch, Header & `ArrSet` Legacy Bridges -/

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
  intro r hr hng; rw [arenaClauseRefs_eq_legacy hal] at hr; exact h r hr hng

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
  intro i hi; have h0 := h i hi; dsimp only at h0 ⊢; rwa [arenaClauseRefs_eq_legacy hal]

private theorem lastLearnedWf_to_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : LastLearnedWf (toFullHdr c s) s.core.arena s.scratch.last_learned) :
    FullLastLearnedWf s := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro i hi; have h0 := h i hi; dsimp only [fullArenaClauseRefs] at h0 ⊢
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

private theorem watchLargePairs_eq_arena {wstk : List (BitVec 32)} :
    ∀ rem p : Nat,
      Proof.Spec.watchLargePairs wstk p rem = Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _ => rfl
  | r + 1, p => by
    unfold Proof.Spec.watchLargePairs Spec.Arena.arenaWatchLargePairs
    by_cases hfl : (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl
      | succ r' => dsimp only; exact congrArg _ (watchLargePairs_eq_arena r' (p + 2))
    · simp only [hfl, ↓reduceIte]; exact watchLargePairs_eq_arena r (p + 1)

private theorem sparseWatchesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : Proof.Spec.ModeWatchesInv F_cur s.core) (hb : Proof.Spec.FullBcpInv s.core) :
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
      srch_ok := fun r hr hng => by
        rw [hrefs] at hr; exact hb.srch_ok r hr (by
            simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)
      large_pairs_ok := fun l hl => by
        obtain ⟨hnd, hall⟩ := hb.watch_ok hdm l (hcv ▸ hl)
        rw [← watchLargePairs_eq_arena]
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

/-! ## 2. `ReduceSparseCoreInvW`, `ReducePurgeLengthsOk`, `ReduceLengthsOk` Bridges -/

private theorem reducePurgeLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : ReducePurgeLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hm, ha, hw, hd, hs, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, hte, hpr, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact
    { max_vars_lt := hm ▸ c.hmaxv
      arena_cap_lt := ha ▸ c.harena
      wcap_lt := hw ▸ c.hwcap
      delayed_cap_lt := by have := c.hdel; rw [hd]; omega
      scratch_cap_lt := hs ▸ c.hscr
      cur_vars_le := by rw [hcv, hm]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, ha]; exact hlen.core_ok.arena_len_le
      wlen_le := by rw [hwl, hw]; exact hlen.core_ok.wlen_le
      trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
      propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le
      values_len := by rw [hm]; exact hlen.core_ok.vals_len
      flags_len := by rw [hm]; exact hlen.core_ok.flags_len
      level_len := by rw [hm]; exact hlen.core_ok.lvl_len
      reason_len := by rw [hm]; exact hlen.core_ok.rsns_len
      trail_len := by rw [hm]; exact hlen.core_ok.trl_len
      trail_pos_len := by rw [hm]; exact hlen.core_ok.trail_pos_len
      frame_trail_len := by rw [hm]; exact hlen.core_ok.frame_trail_len
      watch_vec_len := by rw [hm]; exact hlen.core_ok.wvec_len
      arena_len_arr := by rw [ha]; exact hlen.core_ok.arena_len_arr
      watch_stk_len := by rw [hw]; exact hlen.core_ok.wstk_len_arr
      phases_len := by rw [hm]; exact hlen.scratch_ok.phases_len
      phases_target_len := by rw [hm]; exact hlen.scratch_ok.phases_target_len
      phases_best_len := by rw [hm]; exact hlen.scratch_ok.phases_best_len
      heap_len_arr := by rw [hm]; exact hlen.scratch_ok.heap_len_arr
      pos_len := by rw [hm]; exact hlen.scratch_ok.pos_len
      q_stamp_len := by rw [hm]; exact hlen.scratch_ok.q_stamp_len
      wsort_len := by rw [hm]; exact hlen.scratch_ok.wsort_len
      score_len := by rw [hm]; exact hlen.scratch_ok.score_len
      last_learned_len := hlen.scratch_ok.last_learned_len
      delayed_len_arr := by rw [hd]; exact hlen.scratch_ok.delayed_len_arr
      scratch_buf_len := by rw [hs]; exact hlen.scratch_ok.scratch_buf_len }

private theorem reduceLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext_le : s.scratch.extend_len ≤ c.extend_cap) :
    ReduceLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hm, _, _, _, _, hr, he, hmv, hbv⟩ := hdr_cap_toNat_eqs c s
  have hel := hdr_extend_len_toNat hext_le
  exact
    { toReducePurgeLengthsOk := reducePurgeLengthsOk_of_legacy hlen
      red_cap_lt := hr ▸ c.hred
      extend_cap_lt := he ▸ c.hext
      extend_len_le := by rw [hel, he]; exact hext_le
      mv_le_max := by rw [hmv, hm]; have := c.hbva; omega
      bva_cap_eq := by rw [hbv, hm, hmv]; have := c.hbva; omega
      frame_dec_len := by rw [hm]; exact hlen.core_ok.frame_dec_len
      walk_best_len := by rw [hm]; exact hlen.scratch_ok.walk_best_len
      q_prev_len := by rw [hm]; exact hlen.scratch_ok.q_prev_len
      q_next_len := by rw [hm]; exact hlen.scratch_ok.q_next_len
      work_stk1_len := by rw [hm]; exact hlen.scratch_ok.work_stk1_len
      work_stk2_len := by rw [hm]; exact hlen.scratch_ok.work_stk2_len
      red_refs_len := by rw [hr]; exact hlen.scratch_ok.red_refs_len
      extend_stk_len := by rw [he]; exact hlen.scratch_ok.extend_stk_len }

private theorem reduceSparseCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hlen : s.LengthsOk c)
    (hdm : s.core.dense_mode = 0#64) (hnd : FullArenaVarsNodup s)
    (hll : FullLastLearnedWf s) (hw : FullWitnessInv c F0 F_cur s.core) :
    ReduceSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  exact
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
        dsimp only [toArrVals] at hrs ⊢; rw [hcv, hrefs]; exact hrs
      reason_lit_mem := fun idx hidx hne hlg =>
        hw.reason_lit_mem idx (hte ▸ hidx) hne hlg }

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

private theorem fullWitnessInv_of_reduce {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : ∀ L, 1 ≤ L → L ≤ s'.core.cur_level →
      (s'.core.frame_dec[L]?.getD 0#32).toNat < 2 * s'.core.cur_vars)
    (hw : ReduceSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  exact
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := arenaClausesInv_to_legacy hlen' hw.arena
      watches := sparseWatchesInv_to_legacy hlen' hw.dense_zero hw.watches
      bcp_ok :=
        { srch_ok := fun r hr hng => hw.watches.srch_ok r (hrefs ▸ hr) hng
          watch_ok := fun _ l hl => by
            obtain ⟨hnd, hall⟩ := hw.watches.large_pairs_ok l (hcv.symm ▸ hl)
            rw [watchLargePairs_eq_arena]
            refine ⟨by
                simpa only [toArrVals, fullWatchOffCore, fullWatchSizeCore, watchOff,
                  watchSize] using hnd, fun pr hmem => ?_⟩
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
      frame_dec_lt := hfd'
      reason_inv := fun idx hidx hne => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx) hne
        dsimp only [toArrVals] at hrs; rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem := fun idx hidx hne hlg =>
        hw.reason_lit_mem idx (hte.symm ▸ hidx) hne hlg }

/-! ## 3. Patching, `FullCfgCompat` & `FullM6HdrMem` Closing Helpers -/

private def patchPurge (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, flags := vs'.flags, lvl := vs'.level, rsns := vs'.reason
        trl := vs'.trail, trail_pos := vs'.trail_pos, frame_trail := vs'.frame_trail
        wvec := vs'.watch_vec, arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_stamp := vs'.q_stamp, wsort := vs'.wsort, score := vs'.score
        last_learned := vs'.last_learned, delayed := vs'.delayed
        scratch_buf := vs'.scratch_buf } }

private def patchReduce (s : FullState) (vs' : ArrVals) : FullState :=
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
        red_refs := vs'.red_refs, extend_stk := vs'.extend_stk
        scratch_buf := vs'.scratch_buf } }

private theorem cfg_of_reduceCompat {c : FullCfg} {s : FullState} {h' : FullHdr}
    (hcmp : ReduceCfgCompat (toFullHdr c s) h') :
    ∃ c' : FullCfg,
      FullCfgCompat c c' ∧ c'.hdr = c.hdr ∧ c'.pad = c.pad ∧ c'.mv = h'.d.mv.toNat ∧
      (h'.d.mv = (toFullHdr c s).d.mv → c' = c) ∧ (toFullHdr c' s).CfgEq h' := by
  obtain ⟨hmax0, _, _, _, _, _, _, hmv0, hbv0⟩ := hdr_cap_toNat_eqs c s
  have hmv_le : h'.d.mv.toNat ≤ c.mv := by rw [← hmv0]; exact hcmp.mv_le
  by_cases heq : h'.d.mv.toNat = c.mv
  · refine ⟨c, FullCfgCompat.refl c, rfl, rfl, heq.symm, fun _ => rfl, ?_⟩
    have hmv_eq : h'.d.mv = (toFullHdr c s).d.mv :=
      BitVec.eq_of_toNat_eq (heq.trans hmv0.symm)
    have hbva_eq : h'.bva_cap = (toFullHdr c s).bva_cap := by
      apply BitVec.eq_of_toNat_eq
      rw [hcmp.bva_cap_eq, hmax0, heq, hbv0]; have := c.hbva; omega
    have h1 : { h'.cfg with mv := (toFullHdr c s).d.mv, bva_cap := (toFullHdr c s).bva_cap } =
        h'.cfg := by rw [← hmv_eq, ← hbva_eq]
    exact h1.symm.trans hcmp.cfg_eq
  · let c' := fullCfgShrinkMv c h'.d.mv.toNat hmv_le
    refine ⟨c', FullCfgCompat.shrinkMv c h'.d.mv.toNat hmv_le, rfl, rfl, rfl,
      (fun hmv_eq => absurd ((congrArg BitVec.toNat hmv_eq).trans hmv0) heq), ?_⟩
    have hbva_c' : BitVec.ofNat 64 (c.max_vars - h'.d.mv.toNat) = h'.bva_cap := by
      have hsub : c.max_vars - h'.d.mv.toNat = h'.bva_cap.toNat := by
        rw [hcmp.bva_cap_eq, hmax0]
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
    unfold FullHdr.CfgEq; rw [hbase]
    exact (show { h'.cfg with mv := h'.d.mv, bva_cap := h'.bva_cap } = h'.cfg from rfl).symm.trans
      (by simpa only using hproj)

private theorem lengthsOk_of_compat_arrays {c c' : FullCfg} {s s' : FullState}
    (hc : FullCfgCompat c c') (hlen : s.LengthsOk c)
    (harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length)
    (hcv_ge : 0 ≤ s'.core.cur_vars) (hcv_le : s'.core.cur_vars ≤ c'.max_vars)
    (hal_le : s'.core.arena_len ≤ c'.arena_cap) (hwl_le : s'.core.wlen ≤ c'.wcap)
    (hte_le : s'.core.trail_end ≤ s'.core.cur_vars)
    (hpr_le : s'.core.propagated ≤ s'.core.trail_end)
    (htl_le : s'.core.tmp_len ≤ c'.max_vars) (hmc_le : s'.core.min_clr_len ≤ c'.max_vars) :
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
          cur_vars_ge := hcv_ge, cur_vars_le := hcv_le, arena_len_le := hal_le
          wlen_le := hwl_le, trail_end_le := hte_le, propagated_le := hpr_le
          tmp_len_le := htl_le, min_clr_len_le := hmc_le }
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

private theorem close_fullM6HdrMem_compat {c c' : FullCfg} {s s' : FullState} {h' : FullHdr}
    {ext' : List (BitVec 64)} {as : List ArrayFieldTag} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr_c : c'.hdr = c.hdr) (hpad_c : c'.pad = c.pad)
    (hhdr : toFullHdr c' s' = h') (hcmp : ReduceCfgCompat (toFullHdr c s) h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : ((Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as vs') ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullM6HdrMem c' ext' s' ⋆ R) m' := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c' s' as hnd, hhdr_c, hpad_c, hhdr]
  have hsub : ArrSet h' as (toArrVals s') = ArrSet h' as vs' :=
    ArrSet.congr_vals fun a ha => hin a ha
  have hrem : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) := by
    unfold ArrSet
    refine congrArg ArrSet.sepL (List.map_congr_left fun a ha => ?_)
    have hna : a ∉ as := by simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    rw [arrAtom_eq_array, arrAtom_eq_array, hcmp.ptr_eq a, hout a hna]
  rw [hsub, hrem]
  have h2304 : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [h2304]
  exact sep_eq_mp (by ac_rfl) hm'

/-! ## 4. R2 Legacy Entailment Theorems (`reducePurge_legacy_le`, `reduce_legacy_le`) -/

/-- Row refinement `Proof.Reduce.Spec.reducePurgeSpec.Le Spec.Reduce.reducePurgeSpec`. -/
public theorem reducePurge_legacy_le :
    Proof.Reduce.Spec.reducePurgeSpec.Le Spec.Reduce.reducePurgeSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨F0, F_cur⟩, R, rfl, hcfg, hext, hlen, hinv0, hm, hQ⟩
  obtain ⟨_, hw0, hlm, hnd, hext_ok, hdm0⟩ := hinv0.sparseW
  obtain ⟨hmv, hac, hwc, hdc, hsc, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, hal_s, _, hte_s, _, htl_s, hmc_s⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hel_s := hdr_extend_len_toNat hext_ok.2
  rw [fullM6HdrMem_eq_hdr,
    fullArrs_carve_arrSet c s reducePurgeArrays reducePurgeArrays_nodup] at hm
  have h2304 : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [h2304] at hm
  refine ⟨F0, F_cur, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ reducePurgeArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    ⟨m6Geom_of_legacy hcfg hext, reducePurgeLengthsOk_of_legacy hlen,
     reduceSparseCoreInvW_of_legacy hlen hdm0 hnd hext_ok.1 hw0⟩,
    by unfold ReducePurgeMem; exact sep_eq_mp (by ac_rfl) hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let s0 := patchPurge s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ reducePurgeArrays, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ reducePurgeArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hpst.cfg_eq
  have hl' := hpst.invW.lengths
  have hmx_lt := c.hmaxv; have har_lt := c.harena; have hwc_lt := c.hwcap
  unfold dimacsBound at hmx_lt har_lt hwc_lt
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', s0, patchPurge, withHdr_core_cur_vars, hpst.cur_vars_eq]
    dsimp only [toFullHdr]; simp
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', s0, patchPurge, withHdr_core_tmp_len, hpst.tmp_len_eq]
    dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', s0, patchPurge, withHdr_core_min_clr_len, hpst.min_clr_len_eq]
    dsimp only [toFullHdr]; simp
  have hel' : s'.scratch.extend_len = s.scratch.extend_len := by
    simp only [s', s0, patchPurge, withHdr_scratch_extend_len, hpst.extend_len_eq]
    dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    have : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
    simp only [s', s0, patchPurge, withHdr_core_arena_len]; exact keep_nat_eq this _
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    have : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
    simp only [s', s0, patchPurge, withHdr_core_wlen]; exact keep_nat_eq this _
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    have : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchPurge, withHdr_core_trail_end]; exact keep_nat_eq this _
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    have : s.core.propagated < 2 ^ 64 := by
      have := hlen.core_ok.propagated_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchPurge, withHdr_core_propagated]; exact keep_nat_eq this _
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    have : s.core.cur_level < 2 ^ 64 := by
      have := hw0.cur_level_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchPurge, withHdr_core_cur_level]; exact keep_nat_eq this _
  have hmv' : h'.max_vars.toNat = c.max_vars := by
    rw [show h'.max_vars = (toFullHdr c s).max_vars from congrArg FullHdrCfg.max_vars hpst.cfg_eq,
      hmv]
  have hac' : h'.arena_cap.toNat = c.arena_cap := by
    rw [show h'.arena_cap = (toFullHdr c s).arena_cap from
      congrArg FullHdrCfg.arena_cap hpst.cfg_eq, hac]
  have hwc' : h'.wcap.toNat = c.wcap := by
    rw [show h'.wcap = (toFullHdr c s).wcap from congrArg FullHdrCfg.wcap hpst.cfg_eq, hwc]
  have hdc' : h'.delayed_cap.toNat = c.delayed_cap := by
    rw [show h'.delayed_cap = (toFullHdr c s).delayed_cap from
      congrArg FullHdrCfg.delayed_cap hpst.cfg_eq, hdc]
  have hsc' : h'.scratch_cap.toNat = c.scratch_cap := by
    rw [show h'.scratch_cap = (toFullHdr c s).scratch_cap from
      congrArg FullHdrCfg.scratch_cap hpst.cfg_eq, hsc]
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_compat_arrays (FullCfgCompat.refl c) hlen
      (fun a => by
        cases a <;> first
          | rfl
          | exact (hl'.values_len.trans (by rw [hmv'])).trans hlen.core_ok.vals_len.symm
          | exact (hl'.flags_len.trans (by rw [hmv'])).trans hlen.core_ok.flags_len.symm
          | exact (hl'.level_len.trans (by rw [hmv'])).trans hlen.core_ok.lvl_len.symm
          | exact (hl'.reason_len.trans (by rw [hmv'])).trans hlen.core_ok.rsns_len.symm
          | exact (hl'.trail_len.trans (by rw [hmv'])).trans hlen.core_ok.trl_len.symm
          | exact (hl'.trail_pos_len.trans (by rw [hmv'])).trans hlen.core_ok.trail_pos_len.symm
          | exact (hl'.frame_trail_len.trans (by rw [hmv'])).trans
              hlen.core_ok.frame_trail_len.symm
          | exact (hl'.watch_vec_len.trans (by rw [hmv'])).trans hlen.core_ok.wvec_len.symm
          | exact (hl'.arena_len_arr.trans (by rw [hac'])).trans hlen.core_ok.arena_len_arr.symm
          | exact (hl'.watch_stk_len.trans (by rw [hwc'])).trans hlen.core_ok.wstk_len_arr.symm
          | exact (hl'.phases_len.trans (by rw [hmv'])).trans hlen.scratch_ok.phases_len.symm
          | exact (hl'.phases_target_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_target_len.symm
          | exact (hl'.phases_best_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_best_len.symm
          | exact (hl'.heap_len_arr.trans (by rw [hmv'])).trans hlen.scratch_ok.heap_len_arr.symm
          | exact (hl'.pos_len.trans (by rw [hmv'])).trans hlen.scratch_ok.pos_len.symm
          | exact (hl'.q_stamp_len.trans (by rw [hmv'])).trans hlen.scratch_ok.q_stamp_len.symm
          | exact (hl'.wsort_len.trans (by rw [hmv'])).trans hlen.scratch_ok.wsort_len.symm
          | exact (hl'.score_len.trans (by rw [hmv'])).trans hlen.scratch_ok.score_len.symm
          | exact hl'.last_learned_len.trans hlen.scratch_ok.last_learned_len.symm
          | exact (hl'.delayed_len_arr.trans (by rw [hdc'])).trans
              hlen.scratch_ok.delayed_len_arr.symm
          | exact (hl'.scratch_buf_len.trans (by rw [hsc'])).trans
              hlen.scratch_ok.scratch_buf_len.symm)
      (Nat.zero_le _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal', ← hac']; exact hl'.arena_len_le)
      (by rw [hwl', ← hwc']; exact hl'.wlen_le)
      (by rw [hte', hcv', ← hcv_s, ← hpst.cur_vars_eq]; exact hl'.trail_end_le)
      (by rw [hpr', hte']; exact hl'.propagated_le)
      (by rw [htl']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  have hcl_le' : s'.core.cur_level ≤ s.core.cur_level := by
    rw [hcl', ← hcl_s]; exact hpst.cur_level_le
  have hcore' : ReduceSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact reduceSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) (hin .last_learned (by decide)) hpst.invW.core
  have hfd' : ∀ L, 1 ≤ L → L ≤ s'.core.cur_level →
      (s'.core.frame_dec[L]?.getD 0#32).toNat < 2 * s'.core.cur_vars := fun L h1 hL => by
    rw [hcv']; exact hw0.frame_dec_lt L h1 (Nat.le_trans hL hcl_le')
  have hinvW' : FullM6HdrInvW c F0 F_cur ext' s' :=
    FullM6HdrInvW.mk_inv hcfg (m6HdrExtOk_of_m6Geom hpst.invW.m6)
      ⟨hlen', fullWitnessInv_of_reduce hlen' (by rw [hhdr, hcl']) hfd' hcore',
       hlm, arenaVarsNodup_to_legacy hlen' hcore'.arena_nodup,
       ⟨lastLearnedWf_to_legacy hlen' hcore'.last_learned, hel'.symm ▸ hext_ok.2⟩,
       hcore'.dense_zero⟩
  have htr' : Proof.Reduce.Spec.ReduceTrailPres s s' := fun hpos => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpst.trail_pres (hcl' ▸ hpos)
    exact ⟨by rw [hcl', h1, hcl_s], h2, h3, h4, h5, by rw [hte', h6, hte_s]⟩
  have hcompat : ReduceCfgCompat (toFullHdr c s) h' := by
    obtain ⟨hmax0, _, _, _, _, _, _, hmv0, hbv0⟩ := hdr_cap_toNat_eqs c s
    exact ReduceCfgCompat.of_cfgEq hpst.cfg_eq
      (by rw [hbv0, hmax0, hmv0]; have := c.hbva; omega)
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hpst.invW.m6) trivial hlen'
    ⟨hpst.ret_cases, hpst.fuel_le, hpst.unsat_of_20,
     ⟨hinvW', hcl_le', hcv', rfl, htl', hpst.probing_eq, hmc', rfl, rfl, hpst.oom_pres, htr'⟩⟩
    (close_fullM6HdrMem_compat reducePurgeArrays_nodup rfl rfl hhdr hcompat hin hout
      (by unfold ReducePurgeMem at hm'; exact hm'))

/-- Row refinement `Proof.Reduce.Spec.reduceSpec.Le Spec.Reduce.reduceSpec`. -/
public theorem reduce_legacy_le :
    Proof.Reduce.Spec.reduceSpec.Le Spec.Reduce.reduceSpec := by
  rintro ⟨hp, force, ⟨⟩⟩ m Q X ⟨c, ext, s, ⟨F0, F_cur⟩, R, rfl, hcfg, hext, hlen, hinv0, hm, hQ⟩
  obtain ⟨_, hw0, hlm, hnd, hext_ok, hdm0⟩ := hinv0.sparseW
  obtain ⟨hmv_c, hac_c, hwc_c, hdc_c, hsc_c, hrc_c, hec_c, _, hbv_c⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, hal_s, _, hte_s, _, htl_s, hmc_s⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s reduceArrays reduceArrays_nodup] at hm
  have h2304 : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [h2304] at hm
  have hfd0 : FrameDecOk (toFullHdr c s) (toArrVals s).frame_dec := fun L h1 hL => by
    rw [hcl_s] at hL; rw [hcv_s]; exact hw0.frame_dec_lt L h1 hL
  refine ⟨F0, F_cur, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ reduceArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    ⟨m6Geom_of_legacy hcfg hext, reduceLengthsOk_of_legacy hlen hext_ok.2,
     reduceSparseCoreInvW_of_legacy hlen hdm0 hnd hext_ok.1 hw0, hfd0⟩,
    (fun _ => hdc_c ▸ c.hdel),
    by unfold ReduceMem; exact sep_eq_mp (by ac_rfl) hm, ?_⟩
  intro r h' ext' vs' m' hcmp hinv' hret hcv_le hfu_le htl_eq hmc_eq huns20 hcl1 hforce hm'
  obtain ⟨c', hcompat, hhdr_c', hpad_c', _, hc'_eq, hcfg_c'⟩ := cfg_of_reduceCompat hcmp
  let s0 := patchReduce s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ reduceArrays, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ reduceArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c' s' = h' := toFullHdr_withHdr (hcfg_c' : (toFullHdr c' s0).CfgEq h')
  obtain ⟨F_c', hinvW'⟩ := hinv'
  have hl' := hinvW'.lengths
  have hmx_lt := c.hmaxv; have har_lt := c.harena; have hwc_lt := c.hwcap; have hec_lt := c.hext
  unfold dimacsBound at hmx_lt har_lt hwc_lt hec_lt
  have hcv' : s'.core.cur_vars = h'.cur_vars.toNat := by
    have : s.core.cur_vars < 2 ^ 64 := by have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchReduce, withHdr_core_cur_vars]; exact keep_nat_eq this _
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', s0, patchReduce, withHdr_core_tmp_len, htl_eq]; dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', s0, patchReduce, withHdr_core_min_clr_len, hmc_eq]; dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    have : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
    simp only [s', s0, patchReduce, withHdr_core_arena_len]; exact keep_nat_eq this _
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    have : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
    simp only [s', s0, patchReduce, withHdr_core_wlen]; exact keep_nat_eq this _
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    have : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchReduce, withHdr_core_trail_end]; exact keep_nat_eq this _
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    have : s.core.propagated < 2 ^ 64 := by
      have := hlen.core_ok.propagated_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchReduce, withHdr_core_propagated]; exact keep_nat_eq this _
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    have : s.core.cur_level < 2 ^ 64 := by
      have := hw0.cur_level_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchReduce, withHdr_core_cur_level]; exact keep_nat_eq this _
  have hel' : s'.scratch.extend_len = h'.extend_len.toNat := by
    have : s.scratch.extend_len < 2 ^ 64 := by have := hext_ok.2; omega
    simp only [s', s0, patchReduce, withHdr_scratch_extend_len]; exact keep_nat_eq this _
  have hmax_eq : h'.max_vars.toNat = c'.max_vars := by
    rw [show h'.max_vars = (toFullHdr c s).max_vars from congrArg FullHdrCfg.max_vars hcmp.cfg_eq,
      hmv_c, hcompat.max_vars]
  have hac_eq : h'.arena_cap.toNat = c'.arena_cap := by
    rw [show h'.arena_cap = (toFullHdr c s).arena_cap from
      congrArg FullHdrCfg.arena_cap hcmp.cfg_eq, hac_c, hcompat.arena_cap]
  have hwc_eq : h'.wcap.toNat = c'.wcap := by
    rw [show h'.wcap = (toFullHdr c s).wcap from congrArg FullHdrCfg.wcap hcmp.cfg_eq,
      hwc_c, hcompat.wcap]
  have hdc_eq : h'.delayed_cap.toNat = c'.delayed_cap := by
    rw [show h'.delayed_cap = (toFullHdr c s).delayed_cap from
      congrArg FullHdrCfg.delayed_cap hcmp.cfg_eq, hdc_c, hcompat.delayed_cap]
  have hsc_eq : h'.scratch_cap.toNat = c'.scratch_cap := by
    rw [show h'.scratch_cap = (toFullHdr c s).scratch_cap from
      congrArg FullHdrCfg.scratch_cap hcmp.cfg_eq, hsc_c, hcompat.scratch_cap]
  have hrc_eq : h'.red_cap.toNat = c'.red_cap := by
    rw [show h'.red_cap = (toFullHdr c s).red_cap from congrArg FullHdrCfg.red_cap hcmp.cfg_eq,
      hrc_c, hcompat.red_cap]
  have hec_eq : h'.extend_cap.toNat = c'.extend_cap := by
    rw [show h'.extend_cap = (toFullHdr c s).extend_cap from congrArg FullHdrCfg.extend_cap
      hcmp.cfg_eq, hec_c, hcompat.extend_cap]
  have hlen' : s'.LengthsOk c' :=
    lengthsOk_of_compat_arrays hcompat hlen
      (fun a => by
        cases a <;> first
          | rfl
          | exact (hl'.values_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.vals_len.symm
          | exact (hl'.flags_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.flags_len.symm
          | exact (hl'.level_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.lvl_len.symm
          | exact (hl'.reason_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.rsns_len.symm
          | exact (hl'.trail_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.trl_len.symm
          | exact (hl'.trail_pos_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.trail_pos_len.symm
          | exact (hl'.frame_trail_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.frame_trail_len.symm
          | exact (hl'.frame_dec_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.frame_dec_len.symm
          | exact (hl'.watch_vec_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.core_ok.wvec_len.symm
          | exact (hl'.arena_len_arr.trans (by
                rw [hac_eq, ← hcompat.arena_cap])).trans hlen.core_ok.arena_len_arr.symm
          | exact (hl'.watch_stk_len.trans (by
                rw [hwc_eq, ← hcompat.wcap])).trans hlen.core_ok.wstk_len_arr.symm
          | exact (hl'.phases_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.phases_len.symm
          | exact (hl'.phases_target_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.phases_target_len.symm
          | exact (hl'.phases_best_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.phases_best_len.symm
          | exact (hl'.walk_best_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.walk_best_len.symm
          | exact (hl'.heap_len_arr.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.heap_len_arr.symm
          | exact (hl'.pos_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.pos_len.symm
          | exact (hl'.q_prev_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.q_prev_len.symm
          | exact (hl'.q_next_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.q_next_len.symm
          | exact (hl'.q_stamp_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.q_stamp_len.symm
          | exact (hl'.wsort_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.wsort_len.symm
          | exact (hl'.work_stk1_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.work_stk1_len.symm
          | exact (hl'.work_stk2_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.work_stk2_len.symm
          | exact (hl'.score_len.trans (by
                rw [hmax_eq, ← hcompat.max_vars])).trans hlen.scratch_ok.score_len.symm
          | exact hl'.last_learned_len.trans hlen.scratch_ok.last_learned_len.symm
          | exact (hl'.delayed_len_arr.trans (by
                rw [hdc_eq, ← hcompat.delayed_cap])).trans hlen.scratch_ok.delayed_len_arr.symm
          | exact (hl'.red_refs_len.trans (by
                rw [hrc_eq, ← hcompat.red_cap])).trans hlen.scratch_ok.red_refs_len.symm
          | exact (hl'.extend_stk_len.trans (by
                rw [hec_eq, ← hcompat.extend_cap])).trans hlen.scratch_ok.extend_stk_len.symm
          | exact (hl'.scratch_buf_len.trans (by
                rw [hsc_eq, ← hcompat.scratch_cap])).trans hlen.scratch_ok.scratch_buf_len.symm)
      (Nat.zero_le _) (by
          rw [hcv', ← hmax_eq]; exact hl'.cur_vars_le) (by
              rw [hal', ← hac_eq]; exact hl'.arena_len_le)
      (by rw [hwl', ← hwc_eq]; exact hl'.wlen_le) (by
          rw [hte', hcv']; exact hl'.trail_end_le) (by rw [hpr', hte']; exact hl'.propagated_le)
      (by rw [htl', hcompat.max_vars]; exact hlen.core_ok.tmp_len_le) (by
          rw [hmc', hcompat.max_vars]; exact hlen.core_ok.min_clr_len_le)
  have hfd' : ∀ L, 1 ≤ L → L ≤ s'.core.cur_level →
      (s'.core.frame_dec[L]?.getD 0#32).toNat < 2 * s'.core.cur_vars := fun L h1 hL => by
    rw [hcv']; exact hinvW'.frame_dec_ok L h1 (hcl' ▸ hL)
  have hcore' : ReduceSparseCoreInvW F0 F_c' (toFullHdr c' s') (toArrVals s') := by
    rw [hhdr]
    exact reduceSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) (hin .last_learned (by decide)) hinvW'.core
  have hcfg_c'Ok : FullM6HdrCfgOk c' := by
    unfold FullM6HdrCfgOk; rw [hhdr_c']; exact fullM6HdrCfgOk_of_m6Geom hinvW'.m6
  have hlm' : FullLitMarksClear c' s' :=
    ⟨fun v hv => hlm.1 v (hcompat.max_vars ▸ hv), fun l hl => hlm.2 l (hcompat.max_vars ▸ hl)⟩
  have hinv_leg : FullM6HdrInv c' F0 ext' s' :=
    FullM6HdrInv.mk_inv hcfg_c'Ok (m6HdrExtOk_of_m6Geom hinvW'.m6)
      ⟨⟨hlen', F_c', fullWitnessInv_of_reduce hlen' (by rw [hhdr, hcl']) hfd' hcore'⟩,
       hlm', arenaVarsNodup_to_legacy hlen' hcore'.arena_nodup,
       ⟨lastLearnedWf_to_legacy hlen' hcore'.last_learned,
        by rw [hel', ← hec_eq]; exact hl'.extend_len_le⟩,
       hcore'.dense_zero⟩
  refine hQ (r, ()) c' ext' s' m' hcompat hcfg_c'Ok (m6HdrExtOk_of_m6Geom hinvW'.m6) trivial hlen'
    ⟨hinv_leg, hret, by rw [hcv', ← hcv_s]; exact hcv_le, hfu_le, huns20,
     fun hr1 => by rw [hcl', ← hcl_s]; exact hcl1 hr1, fun hft => ?_⟩
    (close_fullM6HdrMem_compat reduceArrays_nodup hhdr_c' hpad_c' hhdr hcmp hin hout
      (by unfold ReduceMem at hm'; exact hm'))
  have fp := hforce hft
  have hceq : c' = c := hc'_eq (congrArg FullHdrCfg.mv fp.cfg_eq)
  rcases hceq.symm with rfl
  have hcoreF' : ReduceSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact reduceSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) (hin .last_learned (by decide)) fp.invW.core
  have hinvW_leg : FullM6HdrInvW c F0 F_cur ext' s' :=
    FullM6HdrInvW.mk_inv hcfg_c'Ok (m6HdrExtOk_of_m6Geom fp.invW.m6)
      ⟨hlen', fullWitnessInv_of_reduce hlen' (by rw [hhdr, hcl']) hfd' hcoreF',
       hlm', arenaVarsNodup_to_legacy hlen' hcoreF'.arena_nodup,
       ⟨lastLearnedWf_to_legacy hlen' hcoreF'.last_learned,
        by rw [hel', ← hec_eq]; exact hl'.extend_len_le⟩,
       hcoreF'.dense_zero⟩
  have htrF' : Proof.Reduce.Spec.ReduceTrailPres s s' := fun hpos => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fp.trail_pres (hcl' ▸ hpos)
    exact ⟨by rw [hcl', h1, hcl_s], h2, h3, h4, h5, by rw [hte', h6, hte_s]⟩
  exact ⟨rfl,
    ⟨hinvW_leg, by rw [hcl', ← hcl_s]; exact fp.cur_level_le,
     by rw [hcv', fp.cur_vars_eq, hcv_s], rfl, htl', fp.probing_eq, hmc',
     fp.work_stk1_eq, fp.work_stk2_eq, fp.oom_pres, htrF'⟩⟩

/-- Complete `5`-row refinement across all rows of `Proof.Reduce.Spec.specs` vs
`Spec.Reduce.specs` (combining `ShimR1` and `ShimR2`). -/
public theorem reduce_specRowsLe :
    SpecRowsLe Proof.Reduce.Spec.specs Spec.Reduce.specs :=
  .cons (SpecEntryLe.of_same reducibleLess_legacy_le) <|
  .cons (SpecEntryLe.of_same reducibleSift_legacy_le) <|
  .cons (SpecEntryLe.of_same sortReducibles_legacy_le) <|
  .cons (SpecEntryLe.of_same reduce_legacy_le) <|
  .cons (SpecEntryLe.of_same reducePurge_legacy_le) .nil

end LeanQbe.T.Examples.Kissat.Proof.Reduce
