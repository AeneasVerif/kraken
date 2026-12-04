/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proof.Sweep.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefine
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefineBase
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Helpers for `KissatSweepSpecTest` (`KissatSweepSpecBase`)

Pure arena/watch/header/Kitten/witness bridge lemmas and universal `patchSweepVars`
reconstruction helpers shared by `LeanQbeTest.T.KissatSweepSpecTest`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.KissatSweepSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Kitten
open LeanQbe.T.Examples.Kissat.Proof.Sweep
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Arena, Header, Kitten & Witness Bridges -/

theorem arenaSkipShrk_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ p fuel, Spec.Arena.arenaSkipShrk ar alen p fuel = fullArenaSkipShrk ar alen p fuel
  | _, 0 => rfl
  | p, fuel + 1 => by
    unfold Spec.Arena.arenaSkipShrk fullArenaSkipShrk
    split
    · split
      · exact arenaSkipShrk_eq_legacy ar alen (p + 1) fuel
      · rfl
    · rfl

theorem arenaNextOff_eq_legacy (ar : List (BitVec 32)) (alen cref : Nat) :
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

theorem arenaScanRefs_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, arenaScanRefs_eq_legacy]
    · rfl

theorem arenaClauseRefs_eq_legacy (k : FullCoreState) :
    arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

theorem hdr_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    let h := toFullHdr c s
    h.max_vars.toNat = c.max_vars ∧
    h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧
    h.red_cap.toNat = c.red_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧
    h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧
    h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧
    h.propagated.toNat = s.core.propagated := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hr := c.hred; have hs := c.hscr
  unfold dimacsBound at hm ha hw hr hs
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le
  have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le
  dsimp only [toFullHdr]
  refine ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)⟩

theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le
  have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

theorem sweepHdrBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    SweepHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, hac, hwc, _, hsc, hcv, hal, hwl, hte, hpr⟩ := hdr_toNat_eqs c s hlen
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv_le := hlen.core_ok.cur_vars_le
  have htl_lt : (toFullHdr c s).tmp_len.toNat = s.core.tmp_len := by
    have := hlen.core_ok.tmp_len_le
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  have hml_lt : (toFullHdr c s).min_clr_len.toNat = s.core.min_clr_len := by
    have := hlen.core_ok.min_clr_len_le
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  exact
    { dense :=
        { max_vars_lt := hmv ▸ c.hmaxv
          arena_cap_lt := hac ▸ c.harena
          wcap_lt := hwc ▸ c.hwcap
          cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
          arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
          wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
          trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
          propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le }
      scratch_cap_lt := hsc ▸ c.hscr
      tmp_len_le := by rw [htl_lt, hmv]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hml_lt, hmv]; exact hlen.core_ok.min_clr_len_le }

theorem sweepHdrBase_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    SweepHdrBase (toFullHdr c s) c.hdr c.avail := by
  have hdb : dimacsBound < 2 ^ 64 := by unfold dimacsBound; decide
  have h2db : 2 * dimacsBound < 2 ^ 64 := by unfold dimacsBound; decide
  have hmx : c.max_vars < 2 ^ 64 := Nat.lt_trans c.hmaxv h2db
  have hmv_lt := ofNat64_toNat_of_lt (Nat.lt_trans c.hmv hdb)
  have hbva_lt := ofNat64_toNat_of_lt (show c.bva_cap < 2 ^ 64 by have := c.hbva; omega)
  have hnc_lt := ofNat64_toNat_of_lt (Nat.lt_trans c.hnc hdb)
  have hdc_lt := ofNat64_toNat_of_lt (Nat.lt_trans c.hdel hdb)
  have hrc_lt := ofNat64_toNat_of_lt (Nat.lt_trans c.hred h2db)
  have hec_lt := ofNat64_toNat_of_lt (Nat.lt_trans c.hext hdb)
  obtain ⟨hmv, hac, hwc, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hb := sweepHdrBounds_of_legacy hlen
  have hav_ge : 1152 ≤ c.avail := by
    have := c.hsize; unfold Proof.Spec.fullFixedBytes at *; omega
  exact
    { mv_lt := by change (BitVec.ofNat 64 c.mv).toNat < dimacsBound; rw [hmv_lt]; exact c.hmv
      max_vars_eq := by
        rw [hmv]
        change c.max_vars = (BitVec.ofNat 64 c.mv).toNat + (BitVec.ofNat 64 c.bva_cap).toNat
        rw [hmv_lt, hbva_lt]; exact c.hbva
      max_vars_lt := hb.dense.max_vars_lt
      nc_lt := by change (BitVec.ofNat 64 c.nc).toNat < dimacsBound; rw [hnc_lt]; exact c.hnc
      arena_cap_lt := hb.dense.arena_cap_lt
      wcap_lt := hb.dense.wcap_lt
      delayed_cap_lt := by
        change (BitVec.ofNat 64 c.delayed_cap).toNat < dimacsBound; rw [hdc_lt]; exact c.hdel
      red_cap_lt := by
        change (BitVec.ofNat 64 c.red_cap).toNat < 2 * dimacsBound; rw [hrc_lt]; exact c.hred
      extend_cap_lt := by
        change (BitVec.ofNat 64 c.extend_cap).toNat < dimacsBound; rw [hec_lt]; exact c.hext
      scratch_cap_lt := hb.scratch_cap_lt
      avail_ge := hav_ge
      hp_fit := c.havail_fit
      hsize := by
        rw [hmv, hac, hwc, hsc]
        change Proof.Spec.fullFixedBytes c.max_vars + 4 * c.arena_cap + 4 * c.wcap +
          12 * (BitVec.ofNat 64 c.delayed_cap).toNat + 4 * (BitVec.ofNat 64 c.red_cap).toNat +
          4 * (BitVec.ofNat 64 c.extend_cap).toNat + 4 * c.scratch_cap ≤ c.avail
        rw [hdc_lt, hrc_lt, hec_lt]; exact c.hsize
      ptrs_eq := by rw [hmv]; rfl
      watch_stk_eq := by rw [hac]; rfl
      delayed_eq := by rw [hwc]; rfl
      red_refs_eq := by
        change c.pRedRefs = c.pDelayed +
          BitVec.ofNat 64 (12 * (BitVec.ofNat 64 c.delayed_cap).toNat)
        rw [hdc_lt]; rfl
      extend_stk_eq := by
        change c.pExtendStk = c.pRedRefs +
          BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.red_cap).toNat)
        rw [hrc_lt]; rfl
      scratch_buf_eq := by
        change c.pScratchBuf = c.pExtendStk +
          BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.extend_cap).toNat)
        rw [hec_lt]; rfl
      cur_vars_le := hb.dense.cur_vars_le
      arena_len_le := hb.dense.arena_len_le
      wlen_le := hb.dense.wlen_le
      trail_end_le := hb.dense.trail_end_le
      propagated_le := hb.dense.propagated_le
      tmp_len_le := hb.tmp_len_le
      min_clr_len_le := hb.min_clr_len_le }

theorem sweepHdrGeom_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    SweepHdrGeom (toFullHdr c s) c.hdr :=
  ⟨c.avail, sweepHdrBase_of_legacy hlen⟩

theorem k6MaxV_eq_kittenMaxVars (n : Nat) : k6MaxV n = kittenMaxVars n := by
  unfold k6MaxV kittenMaxVars k6MinScr kittenMinScr k6MaxVCap kittenMaxVCap; rfl

theorem sweepKittenHdr_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (hscr_ge : k6MinScr ≤ c.scratch_cap) :
    SweepKittenHdr (toFullHdr c s) c.hdr := by
  have hbase := sweepHdrBase_of_legacy hlen
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hpos : 0 < kittenMaxVars (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, ← k6MaxV_eq_kittenMaxVars]; have := (k6MaxV_bounds hscr_ge).1; omega
  exact ⟨c.avail, kittenMaxVars (toFullHdr c s).scratch_cap.toNat, hbase.toKittenHdrOk hpos⟩

theorem k6MinScr_of_k6MaxV_pos {cap : Nat} (hpos : 0 < k6MaxV cap) :
    k6MinScr ≤ cap := by
  by_cases h : k6MinScr ≤ cap
  · exact h
  · exfalso; have hz := k6MaxV_eq_zero (Nat.lt_of_not_le h); omega

theorem kittenMinScr_of_k6Inv {L : K6Layout} {P : (Nat → Bool) → Prop} {ks : K6State}
    {ks_cap : Nat} (_hLscr : L.scrLen = ks_cap) (hLmv : L.maxV = k6MaxV ks_cap)
    (hki : K6Inv L P ks) :
    k6MinScr ≤ ks_cap :=
  k6MinScr_of_k6MaxV_pos (by rw [← hLmv]; have := hki.heff; omega)

theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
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
  cases a <;> dsimp only [toArrVals, ArrVals.get, expectedArrLen]
  · rw [hmv]; exact hlen.core_ok.vals_len
  · rw [hmv]; exact hlen.core_ok.lit_mark_len
  · rw [hmv]; exact hlen.core_ok.mrk_len
  · rw [hmv]; exact hlen.core_ok.flags_len
  · rw [hmv]; exact hlen.core_ok.lvl_len
  · rw [hmv]; exact hlen.core_ok.rsns_len
  · rw [hmv]; exact hlen.core_ok.trl_len
  · rw [hmv]; exact hlen.core_ok.trail_pos_len
  · rw [hmv]; exact hlen.core_ok.tmp_len_arr
  · rw [hmv]; exact hlen.core_ok.min_clr_len_arr
  · rw [hmv]; exact hlen.core_ok.frame_trail_len
  · rw [hmv]; exact hlen.core_ok.frame_dec_len
  · rw [hmv]; exact hlen.core_ok.wvec_len
  · rw [hmv]; exact hlen.core_ok.repr_len
  · rw [hmd]; exact hlen.core_ok.min_stk_len
  · rw [hac]; exact hlen.core_ok.arena_len_arr
  · rw [hwc]; exact hlen.core_ok.wstk_len_arr
  · rw [hmv]; exact hlen.scratch_ok.walk_vals_len
  · rw [hmv]; exact hlen.scratch_ok.phases_len
  · rw [hmv]; exact hlen.scratch_ok.phases_target_len
  · rw [hmv]; exact hlen.scratch_ok.phases_best_len
  · rw [hmv]; exact hlen.scratch_ok.walk_best_len
  · rw [hmv]; exact hlen.scratch_ok.heap_len_arr
  · rw [hmv]; exact hlen.scratch_ok.pos_len
  · rw [hmv]; exact hlen.scratch_ok.shrink_stk_len
  · rw [hmv]; exact hlen.scratch_ok.q_prev_len
  · rw [hmv]; exact hlen.scratch_ok.q_next_len
  · rw [hmv]; exact hlen.scratch_ok.q_stamp_len
  · rw [hmv]; exact hlen.scratch_ok.wsort_len
  · rw [hmv]; exact hlen.scratch_ok.work_stk1_len
  · rw [hmv]; exact hlen.scratch_ok.work_stk2_len
  · rw [hmv]; exact hlen.scratch_ok.tarjan_mark_len
  · rw [hmv]; exact hlen.scratch_ok.tarjan_reach_len
  · rw [hmv]; exact hlen.scratch_ok.score_len
  · rw [hmv]; exact hlen.scratch_ok.sim_sig_len
  · exact hlen.scratch_ok.glue_used_len
  · exact hlen.scratch_ok.last_learned_len
  · rw [hdc]; exact hlen.scratch_ok.delayed_len_arr
  · rw [hrc]; exact hlen.scratch_ok.red_refs_len
  · rw [hec]; exact hlen.scratch_ok.extend_stk_len
  · rw [hsc]; exact hlen.scratch_ok.scratch_buf_len

theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : FullArenaClausesInv c F_cur k) :
    ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [arenaClauseRefs_eq_legacy] at hr
    have hwf := h.refs_wf r hr
    simp only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.shrk_term r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.lits_lt r hr
  · rw [arenaClauseRefs_eq_legacy] at hr; exact h.entails r hr

theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (h : ArenaClausesInv F_cur k.cur_vars k.arena_len k.arena) :
    FullArenaClausesInv c F_cur k := by
  refine ⟨h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← arenaClauseRefs_eq_legacy] at hr
    have hwf := h.refs_wf r hr
    simp only [arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.shrk_term r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.lits_lt r hr
  · rw [← arenaClauseRefs_eq_legacy] at hr; exact h.entails r hr

theorem arenaVarsNodup_of_legacy {s : FullState} (h : FullArenaVarsNodup s) :
    ArenaVarsNodup s.core.arena_len s.core.arena := by
  intro r hr hng; rw [arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

theorem arenaVarsNodup_to_legacy {s : FullState}
    (h : ArenaVarsNodup s.core.arena_len s.core.arena) : FullArenaVarsNodup s := by
  intro r hr hng
  change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

theorem watchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.WatchSliceOk F_cur k lit p rem) :
    Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k).symm ▸ h5) ih

theorem watchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.WatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.WatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large h1 h2 h3 h4 ((arenaClauseRefs_eq_legacy k) ▸ h5) ih

theorem denseWatchSliceOk_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : Proof.Spec.DenseWatchSliceOk F_cur k lit p rem) :
    Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih =>
    exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k).symm ▸ h6) ih

theorem denseWatchSliceOk_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat}
    (h : Spec.Dense.DenseWatchSliceOk F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem) :
    Proof.Spec.DenseWatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 h4 h5 h6 _ ih =>
    exact .occ h1 h2 h3 h4 h5 ((arenaClauseRefs_eq_legacy k) ▸ h6) ih

theorem watchStackLayout_of_legacy {k : FullCoreState}
    (h : Proof.Spec.WatchStackLayout k) :
    Spec.Dense.WatchStackLayout k.cur_vars k.wlen k.wvec k.wstk :=
  ⟨h.bounds, h.pos_off, h.disjoint, h.no_sentinel⟩

theorem modeWatchesInv_of_legacy {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Proof.Spec.ModeWatchesInv F_cur k) :
    Spec.Dense.ModeWatchesInv F_cur k.cur_vars k.arena_len k.wlen k.dense_mode
      k.arena k.wvec k.wstk := by
  by_cases hc : k.dense_mode = 0#64
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout, fun l hl => watchSliceOk_of_legacy (h.slices l hl)⟩
  · simp only [Proof.Spec.ModeWatchesInv, Spec.Dense.ModeWatchesInv, hc, ↓reduceIte] at h ⊢
    exact ⟨watchStackLayout_of_legacy h.layout,
      fun l hl => denseWatchSliceOk_of_legacy (h.slices l hl)⟩

theorem modeWatchesInv_to_legacy {F_cur : List (List Nat)} {k : FullCoreState}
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

theorem coreWitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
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
      srch_ok := by
        dsimp only [toArrVals]
        rw [hal, arenaClauseRefs_eq_legacy]
        exact hw.bcp_ok.srch_ok }

theorem coreWitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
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
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hw.srch_ok }

theorem fullWitnessInv_of_core_level0 {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hl0 : s'.core.cur_level = 0)
    (hwat : DenseWatchLargeOk (toFullHdr c s') (toArrVals s'))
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
      bcp_ok := Proof.Dense.Shim.fullBcpInv_of_dense hlen' hw.srch_ok hwat
      cur_level_le := by rw [hl0]; exact Nat.zero_le _
      trail_lits_lt := by have h := hw.trail_lits_lt; rwa [hte, hcv] at h
      trail_vars_nodup := by have h := hw.trail_vars_nodup; rwa [hte] at h
      vals_domain := by have h := hw.vals_domain; rwa [hcv] at h
      vals_true_iff := by have h := hw.vals_true_iff; rwa [hcv, hte] at h
      vals_false_iff := by have h := hw.vals_false_iff; rwa [hcv, hte] at h
      lvl_le := by have h := hw.lvl_le; rw [hte, hcl] at h; rwa [hl0]
      dec_earliest := by have h := hw.dec_earliest; rwa [hte] at h
      levels_inhabited := fun L h1 hle => by omega
      level0_sound := by have h := hw.level0_sound; rwa [hte] at h
      trail_pos_inv := by have h := hw.trail_pos_inv; rwa [hte] at h
      level0_rsn_none := by have h := hw.level0_rsn_none; rwa [hte] at h
      frame_trail_lt := by have h := hw.frame_trail_lt; rw [hcl, hte] at h; rwa [hl0]
      frame_trail_mono := by have h := hw.frame_trail_mono; rw [hcl] at h; rwa [hl0]
      frame_trail_before_lt := fun L h1 hle => by omega
      frame_dec_lt := fun L h1 hle => by omega
      reason_inv := fun idx hidx => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx)
        dsimp only [toArrVals] at hrs
        rw [hcv, hal, arenaClauseRefs_eq_legacy] at hrs
        exact hrs
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte.symm ▸ hidx) }

theorem sweepCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hd : FullDenseInvW c F0 F_cur s) :
    SweepCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) :=
  { witness := coreWitnessInv_of_legacy hd.1 hd.2.1
    cur_level_zero := by dsimp only [toFullHdr]; rw [hd.2.2.2.2.2.1]
    arena_nodup := by
      have := (hdr_toNat_eqs c s hd.1).2.2.2.2.2.2.1
      rw [this]; exact arenaVarsNodup_of_legacy hd.2.2.2.1
    dense_nz := hd.2.2.2.2.2.2 }

theorem sweepDenseInvW_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hd : FullDenseInvW c F0 F_cur s) :
    SweepDenseInvW F0 F_cur (toFullHdr c s) (toArrVals s) :=
  (sweepCoreInvW_of_legacy hd).toDenseInvW (by
    have hmv := (hdr_toNat_eqs c s hd.1).1
    rw [hmv]; exact hd.2.2.1.2)

/-! ## 2. Shared `K6` ↔ `Kitten` Layout & Cone Bridges -/

theorem sweepConeOk_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    {nv : Nat} (hlen : s.LengthsOk c) (hm6 : M6SweepConeOk F_cur s nv) :
    SweepConeOk F_cur (toFullHdr c s) (toArrVals s) nv := by
  rcases hm6 with ⟨h1, hle_mv, hle_cv, hws, ⟨hge, hlt, hki⟩, hge2, hlt2, hnv⟩
  obtain ⟨_, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hscr_len : s.scratch.scratch_buf.length = c.scratch_cap := hlen.scratch_ok.scratch_buf_len
  have hL : toKittenLayout (k6LayoutOfCap s.scratch.scratch_buf.length hge hlt) =
      kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, ← hscr_len]
    exact toKittenLayout_k6LayoutOfCap hge hlt
  have hki' : KittenInv (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
      (Spec.Sweep.ConeModelSet F_cur s.scratch.work_stk1 nv)
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hL, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hki
  have hL2 : k6LayoutOfCap s.scratch.scratch_buf.length hge2 hlt2 =
      k6LayoutOfCap s.scratch.scratch_buf.length hge hlt :=
    K6Layout.eq_of_scrLen_maxV
      ((k6LayoutOfCap_scrLen hge2 hlt2).trans (k6LayoutOfCap_scrLen hge hlt).symm) rfl
  have hnv' : (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
      s.scratch.scratch_buf).nv = BitVec.ofNat 32 nv := by
    rw [← hL, ← toKittenState_ofScratch]; dsimp only [toKittenState]; rw [← hL2]; exact hnv
  exact
    { nv_pos := h1
      nv_le_maxV := by rw [hsc, ← hscr_len, ← k6MaxV_eq_kittenMaxVars]; exact hle_mv
      nv_le_cv := hcv.symm ▸ hle_cv
      cone_lt := fun i hi => hcv.symm ▸ hws i hi
      scr_ge := by rw [hsc, ← hscr_len]; exact hge
      inv := hki'
      nv_eq := hnv' }

theorem sweepConeOk_to_legacy {c : FullCfg} {F_cur : List (List Nat)} {s' : FullState}
    {nv : Nat} (hlen' : s'.LengthsOk c)
    (hsc_lt : (toFullHdr c s').scratch_cap.toNat < dimacsBound)
    (hc : SweepConeOk F_cur (toFullHdr c s') (toArrVals s') nv) :
    M6SweepConeOk F_cur s' nv := by
  obtain ⟨_, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s' hlen'
  have hscr_len : s'.scratch.scratch_buf.length = c.scratch_cap := hlen'.scratch_ok.scratch_buf_len
  have hge : k6MinScr ≤ s'.scratch.scratch_buf.length := by rw [hscr_len, ← hsc]; exact hc.scr_ge
  have hlt : s'.scratch.scratch_buf.length < dimacsBound := by rw [hscr_len, ← hsc]; exact hsc_lt
  have hL : toKittenLayout (k6LayoutOfCap s'.scratch.scratch_buf.length hge hlt) =
      kittenLayoutOfCap (toFullHdr c s').scratch_cap.toNat := by
    rw [hsc, ← hscr_len]
    exact toKittenLayout_k6LayoutOfCap hge hlt
  have hki : K6Inv (k6LayoutOfCap s'.scratch.scratch_buf.length hge hlt)
      (Proof.Sweep.ConeModelSet F_cur s'.scratch.work_stk1 nv)
      (k6StateOfScratch (k6LayoutOfCap s'.scratch.scratch_buf.length hge hlt)
        s'.scratch.scratch_buf) := by
    rw [k6Inv_iff, toKittenState_ofScratch, hL]; exact hc.inv
  have hnv : (k6StateOfScratch (k6LayoutOfCap s'.scratch.scratch_buf.length hge hlt)
      s'.scratch.scratch_buf).nv = BitVec.ofNat 32 nv := by
    have h0 := hc.nv_eq
    rw [← hL, ← toKittenState_ofScratch] at h0
    exact h0
  exact ⟨hc.nv_pos, by rw [hscr_len, ← hsc, k6MaxV_eq_kittenMaxVars]; exact hc.nv_le_maxV,
    hcv ▸ hc.nv_le_cv, fun i hi => hcv ▸ hc.cone_lt i hi, ⟨hge, hlt, hki⟩, hge, hlt, hnv⟩

theorem sweepHwmOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (hL : ∃ L : K6Layout, L.scrLen = c.scratch_cap ∧ L.maxV = k6MaxV c.scratch_cap ∧
      K6HwmClean L (s.scratch.glue_used[33]?.getD 0#32)
        (k6StateOfScratch L s.scratch.scratch_buf) ∧
      (s.scratch.glue_used[33]? = some 0xFFFFFFFF#32 ∨
        (k6StateOfScratch L s.scratch.scratch_buf).nv.toNat ≤
          (s.scratch.glue_used[33]?.getD 0#32).toNat)) :
    SweepHwmOk (toFullHdr c s) (toArrVals s).glue_used (toArrVals s).scratch_buf ∧
      k6MinScr ≤ c.scratch_cap := by
  rcases hL with ⟨L, hLs, hLm, hhwm, hbd⟩
  have hge : k6MinScr ≤ c.scratch_cap :=
    k6MinScr_of_k6MaxV_pos (by rw [← hLm]; have := L.hmaxV.1; omega)
  have hsc := (hdr_toNat_eqs c s hlen).2.2.2.2.1
  have hLeq : L = k6LayoutOfCap c.scratch_cap hge c.hscr :=
    (k6LayoutOfCap_eq hLs hLm hge c.hscr).symm
  have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  have hhwm' : KittenHwmClean (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
      ((toArrVals s).glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        (toArrVals s).scratch_buf) := by
    rw [← hkL, ← toKittenState_ofScratch]; exact k6HwmClean_iff.mp hhwm
  have hbd' : (toArrVals s).glue_used[swpGuHwm]? = some 0xFFFFFFFF#32 ∨
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        (toArrVals s).scratch_buf).nv.toNat ≤
        ((toArrVals s).glue_used[swpGuHwm]?.getD 0#32).toNat := by
    rw [← hkL, ← toKittenState_ofScratch]; exact hbd
  exact ⟨⟨hhwm', hbd'⟩, hge⟩

theorem sweepHwmOk_to_legacy {c : FullCfg} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hge : k6MinScr ≤ c.scratch_cap)
    (hhwm : SweepHwmOk (toFullHdr c s') (toArrVals s').glue_used (toArrVals s').scratch_buf) :
    ∃ L : K6Layout, L.scrLen = c.scratch_cap ∧ L.maxV = k6MaxV c.scratch_cap ∧
      K6HwmClean L (s'.scratch.glue_used[33]?.getD 0#32)
        (k6StateOfScratch L s'.scratch.scratch_buf) ∧
      (s'.scratch.glue_used[33]? = some 0xFFFFFFFF#32 ∨
        (k6StateOfScratch L s'.scratch.scratch_buf).nv.toNat ≤
          (s'.scratch.glue_used[33]?.getD 0#32).toNat) := by
  let L := k6LayoutOfCap c.scratch_cap hge c.hscr
  have hsc := (hdr_toNat_eqs c s' hlen').2.2.2.2.1
  have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s').scratch_cap.toNat := by
    rw [hsc]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  refine ⟨L, k6LayoutOfCap_scrLen hge c.hscr, rfl, ?_, ?_⟩
  · rw [k6HwmClean_iff, toKittenState_ofScratch, hkL]; exact hhwm.1
  · have := hhwm.2; rw [← hkL, ← toKittenState_ofScratch] at this; exact this

/-! ## 3. Universal `Sweep` Array-Patch & Close Helpers -/

@[expose] def patchSweepVars (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, lit_mark := vs'.lit_mark, flags := vs'.flags,
        lvl := vs'.level, rsns := vs'.reason, trl := vs'.trail,
        trail_pos := vs'.trail_pos, tmp := vs'.tmp_lits, min_clr := vs'.min_clr,
        frame_trail := vs'.frame_trail, wvec := vs'.watch_vec, repr := vs'.repr,
        arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target,
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos,
        shrink_stk := vs'.shrink_stk, q_stamp := vs'.q_stamp, wsort := vs'.wsort,
        work_stk1 := vs'.work_stk1, work_stk2 := vs'.work_stk2,
        tarjan_mark := vs'.tarjan_mark, tarjan_reach := vs'.tarjan_reach,
        score := vs'.score, sim_sig := vs'.sim_sig, glue_used := vs'.glue_used,
        scratch_buf := vs'.scratch_buf } }

theorem toArrVals_patchSweepVars_in (s : FullState) (vs' : ArrVals)
    (a : ArrayFieldTag) (ha : a ∈ sweepVarsArrs) :
    (toArrVals (patchSweepVars s vs')) a = vs' a := by
  cases a <;> first | rfl | exact absurd ha (by decide)

theorem toArrVals_patchSweepVars_out (s : FullState) (vs' : ArrVals)
    (a : ArrayFieldTag) (ha : a ∉ sweepVarsArrs) :
    (toArrVals (patchSweepVars s vs')) a = (toArrVals s) a := by
  cases a <;> first | rfl | exact absurd (by decide) ha

theorem close_fullMem_arrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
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

theorem lengthsOk_of_arrSet {c : FullCfg} {s : FullState} (s0 : FullState) {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hfr : DenseHdrFrame (toFullHdr c s) h') (hb' : DenseHdrBounds h')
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
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', withHdr_core_cur_vars, hcur, hfr.cur_vars]; dsimp only [toFullHdr]; simp
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', withHdr_core_tmp_len, htl0, hfr.tmp_len]; dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', withHdr_core_min_clr_len, hmc0, hfr.min_clr_len]; dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', withHdr_core_arena_len, hal0]; exact keep_nat_eq hal_s h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', withHdr_core_wlen, hwl0]; exact keep_nat_eq hwl_s h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', withHdr_core_trail_end, hte0]; exact keep_nat_eq hte_s h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', withHdr_core_propagated, hpr0]; exact keep_nat_eq hpr_s h'.propagated
  have hcv_nat : h'.cur_vars.toNat = s.core.cur_vars := by rw [hfr.cur_vars, hcv_eq]
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap := congrArg FullHdrCfg.arena_cap hfr.cfg
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap := congrArg FullHdrCfg.wcap hfr.cfg
  have hac_nat : h'.arena_cap.toNat = c.arena_cap := by rw [hac_eq, hac]
  have hwc_nat : h'.wcap.toNat = c.wcap := by rw [hwc_eq, hwc]
  have hlens_orig := arrLensOk_of_legacy hlen as
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := by
    intro a
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length := by
      intro st; cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ as
    · rw [hin a.toTag hm, hlens' a.toTag hm, expectedArrLen_congr_hdr hfr.cfg a.toTag,
        ← hlens_orig a.toTag hm]
    · rw [hout a.toTag hm]
  have hok : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr
      (by rw [hcv']; exact Nat.le_refl _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal', ← hac_nat]; exact hb'.arena_len_le)
      (by rw [hwl', ← hwc_nat]; exact hb'.wlen_le)
      (by rw [hte', hcv', ← hcv_nat]; exact hb'.trail_end_le)
      (by rw [hpr', hte']; exact hb'.propagated_le)
      (by rw [htl']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  exact ⟨hok, hcv', hal', hwl', hte', hpr', htl', hmc'⟩

theorem withHdr_cur_level_zero {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} (hlen : s.LengthsOk c) (hcl0_s : s0.core.cur_level = s.core.cur_level)
    (hcl_le : s.core.cur_level ≤ s.core.trail_end) (hz : h'.cur_level = 0#64) :
    (s0.withHdr h').core.cur_level = 0 := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  simp only [withHdr_core_cur_level, hcl0_s]
  rw [keep_nat_eq hcl_lt h'.cur_level, hz]; rfl

theorem withHdr_extend_len_eq {c : FullCfg} {s : FullState} (s0 : FullState)
    {h' : FullHdr} (hfr : DenseHdrFrame (toFullHdr c s) h')
    (he0 : s0.scratch.extend_len = s.scratch.extend_len) :
    (s0.withHdr h').scratch.extend_len = s.scratch.extend_len := by
  simp only [withHdr_scratch_extend_len, he0, hfr.extend_len]; dsimp only [toFullHdr]; simp

theorem fullFuelLe_of_hdr {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    (h1 : h' = toFullHdr c s') (hle : h'.fuel.toNat ≤ (toFullHdr c s).fuel.toNat) :
    s'.core.fuel.toNat ≤ s.core.fuel.toNat := by
  have h1' : (toFullHdr c s').fuel = h'.fuel := congrArg FullHdr.fuel h1.symm
  dsimp only [toFullHdr] at h1' hle
  rwa [h1']

theorem fullDenseInvW_of_sweepCore {c : FullCfg} {F0 : CNF Nat} {F_cur F_cur' : List (List Nat)}
    {s : FullState} {h' : FullHdr} {as : List ArrayFieldTag} {vs' : ArrVals}
    (hd : FullDenseInvW c F0 F_cur s)
    (hsub : as ⊆ sweepVarsArrs) (hfr : SweepDenseFrame (toFullHdr c s) h')
    (hb' : DenseHdrBounds h') (hlens' : ArrLensOk h' as vs')
    (hout : ∀ a ∉ as, (toArrVals ((patchSweepVars s vs').withHdr h')) a = (toArrVals s) a)
    (hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag),
      (toArrVals ((patchSweepVars s vs').withHdr h')) a = vs' a)
    (hlm_ok : ∀ l < 2 * h'.max_vars.toNat,
      (toArrVals ((patchSweepVars s vs').withHdr h')).lit_mark[l]?.getD 0#8 = 0#8)
    (hrefs_eq : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat)
    (hcinv : SweepCoreInvW F0 F_cur' h' vs') :
    let s' := (patchSweepVars s vs').withHdr h'
    FullDenseInvW c F0 F_cur' s' ∧
    s'.core.cur_vars = s.core.cur_vars ∧
    s'.core.arena_len = s.core.arena_len ∧
    (∀ a ∈ as, (toArrVals s') a = vs' a) := by
  let s0 := patchSweepVars s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ as, (toArrVals s') a = vs' a := fun a ha =>
    toArrVals_patchSweepVars_in s vs' a (hsub ha)
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  obtain ⟨hlen', hcv', hal', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet s0 hd.1 hfr.hdr hb' hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero s0 hd.1 rfl hd.2.1.cur_level_le hfr.cur_level_zero
  have hw_leg : FullWitnessInv c F0 F_cur' s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl'
      (fun h0 => absurd h0 (by rw [hhdr, hfr.dense_mode]; exact hd.2.2.2.2.2.2)) ?_
    rw [hhdr]
    exact coreWitnessInv_congr_vals
      (hcore .values (by decide)) (hcore .level (by decide)) (hcore .reason (by decide))
      (hcore .trail (by decide)) (hcore .trail_pos (by decide)) (hcore .frame_trail (by decide))
      (hcore .watch_vec (by decide)) (hcore .arena (by decide)) (hcore .watch_stk (by decide))
      hcinv.witness
  have hal_s' : s'.core.arena_len = s.core.arena_len := by
    rw [hal', hfr.arena_len]; exact (hdr_toNat_eqs c s hd.1).2.2.2.2.2.2.1
  have hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy]
    have hal0 := (hdr_toNat_eqs c s hd.1).2.2.2.2.2.2.1
    have har_eq : s'.core.arena = vs'.arena := hcore .arena (by decide)
    rw [hal', har_eq]
    exact hal0 ▸ hrefs_eq
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have h0 := hd.2.2.2.2.1.1 i hi
    change s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
    rwa [hrefs]
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hfr.hdr.cfg
  have hmv_nat : h'.max_vars.toNat = c.max_vars := by
    rw [hmv_eq]; exact (hdr_toNat_eqs c s hd.1).1
  have hlm_leg : FullLitMarksClear c s' :=
    ⟨hd.2.2.1.1, fun l hl => hlm_ok l (hmv_nat.symm ▸ hl)⟩
  have hnd_leg : FullArenaVarsNodup s' := by
    have har_s' : (toArrVals s').arena = vs'.arena := hcore .arena (by decide)
    dsimp only [toArrVals] at har_s'
    exact arenaVarsNodup_to_legacy (hal'.symm ▸ har_s'.symm ▸ hcinv.arena_nodup)
  have hdm' : s'.core.dense_mode ≠ 0#64 := by
    change h'.dense_mode ≠ 0#64; rw [hfr.dense_mode]; exact hd.2.2.2.2.2.2
  have hext' : FullExtScratchOk c s' :=
    ⟨hll', (withHdr_extend_len_eq s0 hfr.hdr rfl).symm ▸ hd.2.2.2.2.1.2⟩
  exact ⟨⟨hlen', hw_leg, hlm_leg, hnd_leg, hext', hcl', hdm'⟩, hcv', hal_s', hin⟩

theorem sweepConeOk_congr_vals {F_cur : List (List Nat)} {h : FullHdr} {vs₁ vs₂ : ArrVals}
    {nv : Nat} (hws1 : vs₂.work_stk1 = vs₁.work_stk1) (hscr : vs₂.scratch_buf = vs₁.scratch_buf)
    (hc : SweepConeOk F_cur h vs₁ nv) : SweepConeOk F_cur h vs₂ nv :=
  { nv_pos := hc.nv_pos
    nv_le_maxV := hc.nv_le_maxV
    nv_le_cv := hc.nv_le_cv
    cone_lt := fun i hi => by rw [hws1]; exact hc.cone_lt i hi
    scr_ge := hc.scr_ge
    inv := by rw [hws1, hscr]; exact hc.inv
    nv_eq := by rw [hscr]; exact hc.nv_eq }

theorem fullDenseInvW_set_sim {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {fuel' : BitVec 64} {sig' : List (BitVec 64)} {scr' : List (BitVec 32)}
    (hd : FullDenseInvW c F0 F_cur s)
    (hsig : sig'.length = c.max_vars) (hscr : scr'.length = c.scratch_cap) :
    let s' : FullState :=
      { s with
        core := { s.core with fuel := fuel' }
        scratch := { s.scratch with sim_sig := sig', scratch_buf := scr' } }
    FullDenseInvW c F0 F_cur s' := by
  intro s'
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hd.1 (fun a => by
      cases a <;> first
        | exact hsig.trans hd.1.scratch_ok.sim_sig_len.symm
        | exact hscr.trans hd.1.scratch_ok.scratch_buf_len.symm
        | rfl)
      (Nat.le_refl _) hd.1.core_ok.cur_vars_le hd.1.core_ok.arena_len_le hd.1.core_ok.wlen_le
      hd.1.core_ok.trail_end_le hd.1.core_ok.propagated_le hd.1.core_ok.tmp_len_le
      hd.1.core_ok.min_clr_len_le
  have hcw := coreWitnessInv_of_legacy hd.1 hd.2.1
  have hcw' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') :=
    { ext_sound := hcw.ext_sound
      inconsistent_sound := hcw.inconsistent_sound
      arena := hcw.arena
      watches := hcw.watches
      cur_level_le := hcw.cur_level_le
      trail_lits_lt := hcw.trail_lits_lt
      trail_vars_nodup := hcw.trail_vars_nodup
      vals_domain := hcw.vals_domain
      vals_true_iff := hcw.vals_true_iff
      vals_false_iff := hcw.vals_false_iff
      lvl_le := hcw.lvl_le
      dec_earliest := hcw.dec_earliest
      levels_inhabited := hcw.levels_inhabited
      level0_sound := hcw.level0_sound
      trail_pos_inv := hcw.trail_pos_inv
      level0_rsn_none := hcw.level0_rsn_none
      frame_trail_lt := hcw.frame_trail_lt
      frame_trail_mono := hcw.frame_trail_mono
      frame_trail_before_lt := hcw.frame_trail_before_lt
      reason_inv := hcw.reason_inv
      reason_lit_mem := hcw.reason_lit_mem
      srch_ok := hcw.srch_ok }
  have hw' := fullWitnessInv_of_core_level0 hlen' hd.2.2.2.2.2.1
    (fun h0 => absurd h0 hd.2.2.2.2.2.2) hcw'
  have hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s := rfl
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have := hd.2.2.2.2.1.1 i hi; simpa only [s', hrefs] using this
  exact ⟨hlen', hw', hd.2.2.1, hd.2.2.2.1, ⟨hll', hd.2.2.2.2.1.2⟩, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩

theorem fullDenseInvW_set_flags {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {flags' : List (BitVec 32)} (hd : FullDenseInvW c F0 F_cur s)
    (hfl : flags'.length = c.max_vars) :
    let s' : FullState := { s with core := { s.core with flags := flags' } }
    FullDenseInvW c F0 F_cur s' := by
  intro s'
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hd.1 (fun a => by
      cases a <;> first | exact hfl.trans hd.1.core_ok.flags_len.symm | rfl)
      (Nat.le_refl _) hd.1.core_ok.cur_vars_le hd.1.core_ok.arena_len_le hd.1.core_ok.wlen_le
      hd.1.core_ok.trail_end_le hd.1.core_ok.propagated_le hd.1.core_ok.tmp_len_le
      hd.1.core_ok.min_clr_len_le
  have hcw := coreWitnessInv_of_legacy hd.1 hd.2.1
  have hcw' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') :=
    coreWitnessInv_congr_vals (h := toFullHdr c s) (vs₁ := toArrVals s)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcw
  have hw' := fullWitnessInv_of_core_level0 hlen' hd.2.2.2.2.2.1
    (fun h0 => absurd h0 hd.2.2.2.2.2.2) hcw'
  have hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s := rfl
  have hll' : FullLastLearnedWf s' := fun i hi => by
    have := hd.2.2.2.2.1.1 i hi; simpa only [s', hrefs] using this
  exact ⟨hlen', hw', hd.2.2.1, hd.2.2.2.1, ⟨hll', hd.2.2.2.2.1.2⟩, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩

end LeanQbeTest.T.KissatSweepSpecTest
