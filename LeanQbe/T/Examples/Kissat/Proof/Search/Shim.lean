/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Search.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Search
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic

/-!
# Legacy-to-FrameCalc Refinement Adapters for `Search` (`Proof.Search.Shim`)

Proves `oldSpec.Le newSpec` via `LegacyBridge` / `LegacyBridgeArrSet` / `LegacyBridgeM6` for all
`5/5` functions of `Src.Search.fns` (`kissat_preprocess`, `kissat_simplify`, `kissat_search`,
`kissat_solve_bytes_seeded`, `kissat_solve_bytes`), plus `search_specRowsLe` against
`Proof.Search.Spec.specs`. Supports Stage-2a retirement in `Proof/Search/Cert.lean`
via `CalleeShim0` and `CalleeShim1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Search

/-! ## 1. Table Length & Signature Parity (`5` Functions) -/

public theorem search_specs_length :
    Spec.Search.specs.length = Src.Search.fns.length := rfl

public theorem search_specs_sigs :
    Spec.Search.specs.map SpecEntry.sig = Src.Search.fns.map Fn.sig := rfl

/-! ## 2. Pure Arena/Watch/Witness Bridges & `toFullHdr` Bounds -/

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

public theorem arenaClauseRefs_eq_legacy (k : FullCoreState) :
    arenaClauseRefs k.arena k.arena_len = fullArenaClauseRefsCore k :=
  arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

public theorem hdr_cap_toNat_eqs (c : FullCfg) (s : FullState) :
    let h := toFullHdr c s
    h.d.mv.toNat = c.mv ∧
    h.d.nc.toNat = c.nc ∧
    h.max_vars.toNat = c.max_vars ∧
    h.bva_cap.toNat = c.bva_cap ∧
    h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧
    h.delayed_cap.toNat = c.delayed_cap ∧
    h.red_cap.toNat = c.red_cap ∧
    h.extend_cap.toNat = c.extend_cap ∧
    h.scratch_cap.toNat = c.scratch_cap := by
  have hmv := c.hmv; have hnc := c.hnc; have hm := c.hmaxv; have hbva := c.hbva
  have ha := c.harena; have hw := c.hwcap; have hd := c.hdel
  have hr := c.hred; have he := c.hext; have hs := c.hscr
  unfold dimacsBound at hmv hnc hm ha hw hd hr he hs
  dsimp only [toFullHdr, toKissatDimacs]
  refine ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)⟩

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
  have hcv := hlen.core_ok.cur_vars_le
  have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le
  have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le
  have htl := hlen.core_ok.tmp_len_le
  have hmc := hlen.core_ok.min_clr_len_le
  dsimp only [toFullHdr]
  refine ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega)⟩

public theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le
  have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

public theorem hdr_extend_len_toNat {c : FullCfg} {s : FullState}
    (he : s.scratch.extend_len ≤ c.extend_cap) :
    (toFullHdr c s).extend_len.toNat = s.scratch.extend_len := by
  have hec := c.hext; unfold dimacsBound at hec
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

public theorem searchHdrBounds_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    SearchHdrBounds (toFullHdr c s) := by
  obtain ⟨hmv, hnc, hmax, hbva, hac, hwc, hdc, hrc, hec, hsc⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, hte, hpr, htl, hmc⟩ := hdr_cur_toNat_eqs c s hlen
  exact
    { dense :=
        { max_vars_lt := hmax ▸ c.hmaxv
          arena_cap_lt := hac ▸ c.harena
          wcap_lt := hwc ▸ c.hwcap
          cur_vars_le := by rw [hcv, hmax]; exact hlen.core_ok.cur_vars_le
          arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
          wlen_le := by rw [hwl, hwc]; exact hlen.core_ok.wlen_le
          trail_end_le := by rw [hte, hcv]; exact hlen.core_ok.trail_end_le
          propagated_le := by rw [hpr, hte]; exact hlen.core_ok.propagated_le }
      tmp_len_le := by rw [htl, hmax]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by rw [hmc, hmax]; exact hlen.core_ok.min_clr_len_le
      mv_lt := hmv ▸ c.hmv
      nc_lt := hnc ▸ c.hnc
      bva_sum := by rw [hmv, hbva, hmax]; exact c.hbva.symm
      delayed_cap_lt := hdc ▸ c.hdel
      red_cap_lt := hrc ▸ c.hred
      extend_cap_lt := hec ▸ c.hext
      scratch_cap_lt := hsc ▸ c.hscr }

public theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (as : List ArrayFieldTag) : ArrLensOk (toFullHdr c s) as (toArrVals s) := by
  obtain ⟨_, _, hmax, _, hac, hwc, hdc, hrc, hec, hsc⟩ := hdr_cap_toNat_eqs c s
  have hmd : (toFullHdr c s).min_depth.toNat = c.minDepth := by
    have hle : c.minDepth ≤ 1000 := fullMinDepthOf_le c.max_vars
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt (by omega)
  intro a _
  cases a <;> dsimp only [toArrVals, ArrVals.get, expectedArrLen]
  · rw [hmax]; exact hlen.core_ok.vals_len
  · rw [hmax]; exact hlen.core_ok.lit_mark_len
  · rw [hmax]; exact hlen.core_ok.mrk_len
  · rw [hmax]; exact hlen.core_ok.flags_len
  · rw [hmax]; exact hlen.core_ok.lvl_len
  · rw [hmax]; exact hlen.core_ok.rsns_len
  · rw [hmax]; exact hlen.core_ok.trl_len
  · rw [hmax]; exact hlen.core_ok.trail_pos_len
  · rw [hmax]; exact hlen.core_ok.tmp_len_arr
  · rw [hmax]; exact hlen.core_ok.min_clr_len_arr
  · rw [hmax]; exact hlen.core_ok.frame_trail_len
  · rw [hmax]; exact hlen.core_ok.frame_dec_len
  · rw [hmax]; exact hlen.core_ok.wvec_len
  · rw [hmax]; exact hlen.core_ok.repr_len
  · rw [hmd]; exact hlen.core_ok.min_stk_len
  · rw [hac]; exact hlen.core_ok.arena_len_arr
  · rw [hwc]; exact hlen.core_ok.wstk_len_arr
  · rw [hmax]; exact hlen.scratch_ok.walk_vals_len
  · rw [hmax]; exact hlen.scratch_ok.phases_len
  · rw [hmax]; exact hlen.scratch_ok.phases_target_len
  · rw [hmax]; exact hlen.scratch_ok.phases_best_len
  · rw [hmax]; exact hlen.scratch_ok.walk_best_len
  · rw [hmax]; exact hlen.scratch_ok.heap_len_arr
  · rw [hmax]; exact hlen.scratch_ok.pos_len
  · rw [hmax]; exact hlen.scratch_ok.shrink_stk_len
  · rw [hmax]; exact hlen.scratch_ok.q_prev_len
  · rw [hmax]; exact hlen.scratch_ok.q_next_len
  · rw [hmax]; exact hlen.scratch_ok.q_stamp_len
  · rw [hmax]; exact hlen.scratch_ok.wsort_len
  · rw [hmax]; exact hlen.scratch_ok.work_stk1_len
  · rw [hmax]; exact hlen.scratch_ok.work_stk2_len
  · rw [hmax]; exact hlen.scratch_ok.tarjan_mark_len
  · rw [hmax]; exact hlen.scratch_ok.tarjan_reach_len
  · rw [hmax]; exact hlen.scratch_ok.score_len
  · rw [hmax]; exact hlen.scratch_ok.sim_sig_len
  · exact hlen.scratch_ok.glue_used_len
  · exact hlen.scratch_ok.last_learned_len
  · rw [hdc]; exact hlen.scratch_ok.delayed_len_arr
  · rw [hrc]; exact hlen.scratch_ok.red_refs_len
  · rw [hec]; exact hlen.scratch_ok.extend_stk_len
  · rw [hsc]; exact hlen.scratch_ok.scratch_buf_len

private theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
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

private theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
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

private theorem arenaVarsNodup_of_legacy {s : FullState} (h : FullArenaVarsNodup s) :
    ArenaVarsNodup s.core.arena_len s.core.arena := fun r hr hng => by
  rw [arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

private theorem arenaVarsNodup_to_legacy {s : FullState}
    (h : ArenaVarsNodup s.core.arena_len s.core.arena) : FullArenaVarsNodup s := fun r hr hng => by
  change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy] at hr; exact h r hr hng

private theorem lastLearnedWf_of_legacy {s : FullState} (h : FullLastLearnedWf s) :
    LastLearnedWf s.core.arena_len s.core.arena s.scratch.last_learned := fun i hi => by
  have h0 := h i hi
  dsimp only at h0 ⊢
  rwa [arenaClauseRefs_eq_legacy]

private theorem lastLearnedWf_to_legacy {s : FullState}
    (h : LastLearnedWf s.core.arena_len s.core.arena s.scratch.last_learned) :
    FullLastLearnedWf s := fun i hi => by
  have h0 := h i hi
  dsimp only [fullArenaClauseRefs] at h0 ⊢
  rwa [← arenaClauseRefs_eq_legacy]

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

private theorem denseWatchLargeOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hb : FullBcpInv s.core) :
    DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  have hdm_eq : (toFullHdr c s).dense_mode = s.core.dense_mode := rfl
  intro hdm l hl
  have hwp := hb.watch_ok (hdm_eq ▸ hdm) l (hcv ▸ hl)
  unfold WatchLargePairsOk fullArenaClauseGarbCore fullArenaHdrCore at hwp
  unfold Spec.Arena.arenaWatchLargePairsOk
  dsimp only [toArrVals]
  rw [hal, hcv, hoom, hrefs, ← watchLargePairs_eq_arena]
  simpa only [Spec.Dense.watchOff, Spec.Dense.watchSize, fullWatchOffCore, fullWatchSizeCore]
    using hwp

private theorem fullBcpInv_of_dense {c : FullCfg} {s : FullState}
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

private theorem coreWitnessInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core) :
    CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, hwl, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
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
    reason_lit_mem := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hw.srch_ok }

private theorem fullWitnessInv_of_core {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd : SearchFrameDecOk (toFullHdr c s') (toArrVals s').frame_dec)
    (hw : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s'))
    (hwat : DenseWatchLargeOk (toFullHdr c s') (toArrVals s')) :
    FullWitnessInv c F0 F_cur s'.core := by
  obtain ⟨hcv, hal, hwl, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by
        have ha := hw.arena; rw [hcv, hal] at ha; exact arenaClausesInv_to_legacy ha
      watches := by
        have hw' := hw.watches; rw [hcv, hal, hwl] at hw'; exact modeWatchesInv_to_legacy hw'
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
      frame_dec_lt := fun L h1 hL => by
        have h0 := hfd L h1 (hcl.symm ▸ hL)
        rwa [hcv] at h0
      reason_inv := fun idx hidx => by
        have hrs := hw.reason_inv idx (hte.symm ▸ hidx)
        dsimp only [toArrVals] at hrs
        rw [hcv, hal, arenaClauseRefs_eq_legacy] at hrs
        exact hrs
      reason_lit_mem := fun idx hidx => hw.reason_lit_mem idx (hte.symm ▸ hidx)
      bcp_ok := fullBcpInv_of_dense hlen' hw.srch_ok hwat }

public theorem searchSparseInvW_of_legacy {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hw0 : FullWitnessInv c F0 F_cur s.core)
    (hlm : FullLitMarksClear c s) (hnd : FullArenaVarsNodup s)
    (hext_ok : FullExtScratchOk c s) (hdm0 : s.core.dense_mode = 0#64) :
    SearchSparseInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, hmax, _, _, _, _, _, hec, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hel := hdr_extend_len_toNat hext_ok.2
  exact
    { witness := coreWitnessInv_of_legacy hlen hw0
      watch_ok := denseWatchLargeOk_of_legacy hlen hw0.bcp_ok
      frame_dec_ok := fun L h1 hL => by
        rw [hcv]; exact hw0.frame_dec_lt L h1 (hcl ▸ hL)
      marks_clear := ⟨fun v hv => hlm.1 v (hmax ▸ hv), fun l hl => hlm.2 l (hmax ▸ hl)⟩
      arena_nodup := hal.symm ▸ arenaVarsNodup_of_legacy hnd
      last_learned := hal.symm ▸ lastLearnedWf_of_legacy hext_ok.1
      extend_len_le := by rw [hel, hec]; exact hext_ok.2
      dense_zero := hdm0 }

public theorem searchSparseInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    (hsp : FullSparseInv c F0 s) :
    SearchSparseInv F0 (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcore, hlm, hnd, hext_ok, hdm0⟩ := hsp
  obtain ⟨F_cur, hw0⟩ := hcore.witness
  exact ⟨F_cur, searchSparseInvW_of_legacy hcore.lengths hw0 hlm hnd hext_ok hdm0⟩

public theorem searchSparseInvW_to_legacy {c' : FullCfg} {F0 : CNF Nat}
    {F_cur' : List (List Nat)} {s' : FullState}
    {h' : FullHdr} {as : List ArrayFieldTag} {vs' : ArrVals}
    (hsub : preprocessArrs ⊆ as)
    (hhdr : toFullHdr c' s' = h')
    (hlen' : s'.LengthsOk c')
    (hcl' : s'.core.cur_level = h'.cur_level.toNat)
    (hel' : s'.scratch.extend_len = h'.extend_len.toNat)
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hspW' : SearchSparseInvW F0 F_cur' h' vs') :
    FullSparseInv c' F0 s' ∧ FullWitnessInv c' F0 F_cur' s'.core := by
  obtain ⟨hw', hwat', hfd', hmk', hnd', hll', hel_le', hdm'⟩ := hspW'
  obtain ⟨_, _, hmax', _, _, _, _, _, hec', _⟩ := hdr_cap_toNat_eqs c' s'
  obtain ⟨_, hal', _, _, _, _, _⟩ := hdr_cur_toNat_eqs c' s' hlen'
  have hget : ∀ a ∈ preprocessArrs, (toArrVals s') a = vs' a := fun a ha => hin a (hsub ha)
  have hw_s : CoreWitnessInv F0 F_cur' (toFullHdr c' s') (toArrVals s') := by
    rw [hhdr]
    exact coreWitnessInv_congr_vals
      (hget .values (by decide)) (hget .level (by decide)) (hget .reason (by decide))
      (hget .trail (by decide)) (hget .trail_pos (by decide)) (hget .frame_trail (by decide))
      (hget .watch_vec (by decide)) (hget .arena (by decide)) (hget .watch_stk (by decide)) hw'
  have hwat_s : DenseWatchLargeOk (toFullHdr c' s') (toArrVals s') := by
    rw [hhdr]
    exact Proofs.Dense.denseWatchLargeOk_congr hwat' rfl rfl rfl rfl
      (hget .arena (by decide)) (hget .watch_vec (by decide)) (hget .watch_stk (by decide))
  have hfd_s : SearchFrameDecOk (toFullHdr c' s') (toArrVals s').frame_dec := by
    have hfd_eq : (toArrVals s').frame_dec = vs'.frame_dec := hget .frame_dec (by decide)
    rw [hhdr, hfd_eq]; exact hfd'
  have hw_leg : FullWitnessInv c' F0 F_cur' s'.core :=
    fullWitnessInv_of_core hlen' (by rw [hhdr, hcl']) hfd_s hw_s hwat_s
  have hmrk_s : (toArrVals s').mark = vs'.mark := hget .mark (by decide)
  have hlm_s : (toArrVals s').lit_mark = vs'.lit_mark := hget .lit_mark (by decide)
  have har_s : (toArrVals s').arena = vs'.arena := hget .arena (by decide)
  have hll_s : (toArrVals s').last_learned = vs'.last_learned := hget .last_learned (by decide)
  have hlm_leg : FullLitMarksClear c' s' :=
    ⟨fun v hv => by
      change (toArrVals s').mark[v]?.getD 0#8 = 0#8
      rw [hmrk_s]; exact hmk'.1 v (by rw [← hhdr, hmax']; exact hv),
     fun l hl => by
      change (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8
      rw [hlm_s]; exact hmk'.2 l (by rw [← hhdr, hmax']; exact hl)⟩
  have hnd_leg : FullArenaVarsNodup s' :=
    arenaVarsNodup_to_legacy (by
      change ArenaVarsNodup s'.core.arena_len (toArrVals s').arena
      rw [har_s, ← hal', hhdr]; exact hnd')
  have hll_leg : FullLastLearnedWf s' :=
    lastLearnedWf_to_legacy (by
      change LastLearnedWf s'.core.arena_len (toArrVals s').arena (toArrVals s').last_learned
      rw [har_s, hll_s, ← hal', hhdr]; exact hll')
  have hel_leg : s'.scratch.extend_len ≤ c'.extend_cap := by
    rw [hel', ← hec', hhdr]; exact hel_le'
  have hdm_leg : s'.core.dense_mode = 0#64 := by
    change (toFullHdr c' s').dense_mode = 0#64; rw [hhdr]; exact hdm'
  exact ⟨⟨⟨hlen', ⟨F_cur', hw_leg⟩⟩, hlm_leg, hnd_leg, ⟨hll_leg, hel_leg⟩, hdm_leg⟩, hw_leg⟩

public theorem searchSparseInv_to_legacy {c' : FullCfg} {F0 : CNF Nat} {s' : FullState}
    {h' : FullHdr} {as : List ArrayFieldTag} {vs' : ArrVals}
    (hsub : preprocessArrs ⊆ as)
    (hhdr : toFullHdr c' s' = h')
    (hlen' : s'.LengthsOk c')
    (hcl' : s'.core.cur_level = h'.cur_level.toNat)
    (hel' : s'.scratch.extend_len = h'.extend_len.toNat)
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hsp' : SearchSparseInv F0 h' vs') :
    FullSparseInv c' F0 s' :=
  let ⟨_, hspW'⟩ := hsp'
  (searchSparseInvW_to_legacy hsub hhdr hlen' hcl' hel' hin hspW').1

/-! ## 3. Generic `ArrSet` State Patching, `CompactCfgCompat` Lift & Postcondition Adapter -/

private def patchFromArrVals (s : FullState) (vs : ArrVals) : FullState :=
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
        pos := vs.pos, shrink_stk := vs.shrink_stk, q_prev := vs.q_prev
        q_next := vs.q_next, q_stamp := vs.q_stamp, wsort := vs.wsort
        work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2
        tarjan_mark := vs.tarjan_mark, tarjan_reach := vs.tarjan_reach
        score := vs.score, sim_sig := vs.sim_sig, glue_used := vs.glue_used
        last_learned := vs.last_learned, delayed := vs.delayed, red_refs := vs.red_refs
        extend_stk := vs.extend_stk, scratch_buf := vs.scratch_buf } }

private theorem toArrVals_patchFromArrVals (s : FullState) (vs : ArrVals) :
    toArrVals (patchFromArrVals s vs) = vs := by
  ext a; cases a <;> rfl

private theorem cfg_of_compactCompat {c : FullCfg} {s : FullState} {h' : FullHdr}
    (hcmp : CompactCfgCompat (toFullHdr c s) h') :
    ∃ c' : FullCfg,
      FullCfgCompat c c' ∧
      c'.hdr = c.hdr ∧ c'.pad = c.pad ∧ c'.mv = h'.d.mv.toNat ∧
      (toFullHdr c' s).CfgEq h' := by
  obtain ⟨hmv0, _, hmax0, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_le : h'.d.mv.toNat ≤ c.mv := by rw [← hmv0]; exact hcmp.mv_le
  rcases hcmp.bva_upd with ⟨hmv_eq, hbva_eq⟩ | hsum
  · refine ⟨c, FullCfgCompat.refl c, rfl, rfl, ?_, ?_⟩
    · rw [hmv_eq, hmv0]
    · have h1 :
          { h'.cfg with mv := (toFullHdr c s).d.mv, bva_cap := (toFullHdr c s).bva_cap } =
            h'.cfg := by rw [← hmv_eq, ← hbva_eq]
      exact h1.symm.trans hcmp.cfg_eq
  · let c' := fullCfgShrinkMv c h'.d.mv.toNat hmv_le
    refine ⟨c', FullCfgCompat.shrinkMv c h'.d.mv.toNat hmv_le, rfl, rfl, rfl, ?_⟩
    have hbva_c' : BitVec.ofNat 64 (c.max_vars - h'.d.mv.toNat) = h'.bva_cap := by
      have hsub : c.max_vars - h'.d.mv.toNat = h'.bva_cap.toNat := by omega
      rw [hsub]; simp [BitVec.ofNat_toNat]
    have hmv_c' : BitVec.ofNat 64 h'.d.mv.toNat = h'.d.mv := by simp [BitVec.ofNat_toNat]
    have hbase : (toFullHdr c' s).cfg =
        { (toFullHdr c s).cfg with mv := h'.d.mv, bva_cap := h'.bva_cap } := by
      change { (toFullHdr c s).cfg with
        mv := BitVec.ofNat 64 h'.d.mv.toNat,
        bva_cap := BitVec.ofNat 64 (c.max_vars - h'.d.mv.toNat) } = _
      rw [hmv_c', hbva_c']
    have hproj :=
      congrArg (fun g : FullHdrCfg => { g with mv := h'.d.mv, bva_cap := h'.bva_cap })
        hcmp.cfg_eq
    have hleft : { h'.cfg with mv := h'.d.mv, bva_cap := h'.bva_cap } = h'.cfg := rfl
    unfold FullHdr.CfgEq
    rw [hbase]
    exact hleft.symm.trans (by simpa only using hproj)

private theorem lengthsOk_of_compat_arrays {c c' : FullCfg} {s s' : FullState}
    (hc : FullCfgCompat c c') (hlen : s.LengthsOk c)
    (harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length)
    (hcv_le : s'.core.cur_vars ≤ c'.max_vars)
    (hal_le : s'.core.arena_len ≤ c'.arena_cap)
    (hwl_le : s'.core.wlen ≤ c'.wcap)
    (hte_le : s'.core.trail_end ≤ s'.core.cur_vars)
    (hpr_le : s'.core.propagated ≤ s'.core.trail_end)
    (htl_le : s'.core.tmp_len ≤ c'.max_vars)
    (hmc_le : s'.core.min_clr_len ≤ c'.max_vars) :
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
          cur_vars_ge := Nat.zero_le _
          cur_vars_le := hcv_le
          arena_len_le := hal_le
          wlen_le := hwl_le
          trail_end_le := hte_le
          propagated_le := hpr_le
          tmp_len_le := htl_le
          min_clr_len_le := hmc_le }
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

private theorem close_fullM6HdrMem_arrSet_compat {c c' : FullCfg} {s s' : FullState}
    {h' : FullHdr} {ext' : List (BitVec 64)} {as : List ArrayFieldTag} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr_c : c'.hdr = c.hdr) (hpad_c : c'.pad = c.pad)
    (hhdr : toFullHdr c' s' = h') (hcmp : CompactCfgCompat (toFullHdr c s) h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : (Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullM6HdrMem c' ext' s' ⋆ R) m' := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c' s' as hnd, hhdr, hhdr_c, hpad_c]
  have h1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin
  have h2 : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) := by
    rw [← hcmp.arrSet_congr]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub, h1, h2]
  simpa only [sep_assoc] using hm'

private theorem lift_search_post {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    {h' : FullHdr} {ext' : List (BitVec 64)} {as : List ArrayFieldTag} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hsp : FullSparseInv c F0 s)
    (hm6' : M6Geom c.hdr ext') (hcmp : CompactCfgCompat (toFullHdr c s) h')
    (hb' : SearchHdrBounds h') (hlens' : ArrLensOk h' as vs')
    (hm' : (Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    ∃ (c' : FullCfg) (s' : FullState),
      FullCfgCompat c c' ∧ FullM6HdrCfgOk c' ∧ M6HdrExtOk ext' ∧ s'.LengthsOk c' ∧
      toFullHdr c' s' = h' ∧
      s'.core.fuel = h'.fuel ∧
      s'.core.cur_level = h'.cur_level.toNat ∧
      s'.scratch.extend_len = h'.extend_len.toNat ∧
      h'.extend_cap.toNat = c'.extend_cap ∧
      (∀ a ∈ as, (toArrVals s') a = vs' a) ∧
      (FullM6HdrMem c' ext' s' ⋆ R) m' := by
  have hlen := hsp.1.lengths
  obtain ⟨_, hw0⟩ := hsp.1.witness
  have hext_le0 := hsp.2.2.2.1.2
  obtain ⟨c', hcompat, hhdr_c', hpad_c', hmv_c', hcfg_c'⟩ := cfg_of_compactCompat hcmp
  let vsM := ArrVals.ofFn fun a => if a ∈ as then vs' a else (toArrVals s) a
  let s0 := patchFromArrVals s vsM
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ as, (toArrVals s') a = vs' a := fun a ha => by
    simp only [s', s0, vsM, toArrVals_withHdr, toArrVals_patchFromArrVals,
      ArrVals.get_ofFn, ha, ↓reduceIte]
  have hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    simp only [s', s0, vsM, toArrVals_withHdr, toArrVals_patchFromArrVals,
      ArrVals.get_ofFn, ha, ↓reduceIte]
  have hhdr : toFullHdr c' s' = h' := toFullHdr_withHdr hcfg_c'
  have hmx := c.hmaxv; have har := c.harena; have hwc_lt := c.hwcap; have hec_lt := c.hext
  unfold dimacsBound at hmx har hwc_lt hec_lt
  have hcv' : s'.core.cur_vars = h'.cur_vars.toNat := by
    have : s.core.cur_vars < 2 ^ 64 := by have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchFromArrVals, withHdr_core_cur_vars]; exact keep_nat_eq this _
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    have : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
    simp only [s', s0, patchFromArrVals, withHdr_core_arena_len]; exact keep_nat_eq this _
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    have : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
    simp only [s', s0, patchFromArrVals, withHdr_core_wlen]; exact keep_nat_eq this _
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    have : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchFromArrVals, withHdr_core_trail_end]; exact keep_nat_eq this _
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    have : s.core.propagated < 2 ^ 64 := by
      have := hlen.core_ok.propagated_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchFromArrVals, withHdr_core_propagated]; exact keep_nat_eq this _
  have htl' : s'.core.tmp_len = h'.tmp_len.toNat := by
    have : s.core.tmp_len < 2 ^ 64 := by have := hlen.core_ok.tmp_len_le; omega
    simp only [s', s0, patchFromArrVals, withHdr_core_tmp_len]; exact keep_nat_eq this _
  have hmc' : s'.core.min_clr_len = h'.min_clr_len.toNat := by
    have : s.core.min_clr_len < 2 ^ 64 := by have := hlen.core_ok.min_clr_len_le; omega
    simp only [s', s0, patchFromArrVals, withHdr_core_min_clr_len]; exact keep_nat_eq this _
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    have : s.core.cur_level < 2 ^ 64 := by
      have := hw0.cur_level_le; have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le; omega
    simp only [s', s0, patchFromArrVals, withHdr_core_cur_level]; exact keep_nat_eq this _
  have hel' : s'.scratch.extend_len = h'.extend_len.toNat := by
    have : s.scratch.extend_len < 2 ^ 64 := by omega
    simp only [s', s0, patchFromArrVals, withHdr_scratch_extend_len]; exact keep_nat_eq this _
  have hlens_orig := arrLensOk_of_legacy hlen as
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length :=
      fun st => by cases a <;> rfl
    rw [hget s', hget s]
    by_cases hmem : a.toTag ∈ as
    · rw [hin a.toTag hmem, hlens' a.toTag hmem, hcmp.expectedArrLen_eq a.toTag,
        ← hlens_orig a.toTag hmem]
    · rw [hout a.toTag hmem]
  obtain ⟨_, _, hmax_s, _, hac_s, hwc_s, _, _, hec_s, _⟩ := hdr_cap_toNat_eqs c s
  have hmax_eq : h'.max_vars.toNat = c'.max_vars := by
    rw [hcmp.max_vars_eq, hmax_s, hcompat.max_vars]
  have hac_eq : h'.arena_cap.toNat = c'.arena_cap := by
    rw [hcmp.arena_cap_eq, hac_s, hcompat.arena_cap]
  have hwc_eq : h'.wcap.toNat = c'.wcap := by
    rw [hcmp.wcap_eq, hwc_s, hcompat.wcap]
  have hec_eq : h'.extend_cap.toNat = c'.extend_cap := by
    rw [hcmp.extend_cap_eq, hec_s, hcompat.extend_cap]
  have hlen' : s'.LengthsOk c' :=
    lengthsOk_of_compat_arrays hcompat hlen harr
      (by rw [hcv', ← hmax_eq]; exact hb'.dense.cur_vars_le)
      (by rw [hal', ← hac_eq]; exact hb'.dense.arena_len_le)
      (by rw [hwl', ← hwc_eq]; exact hb'.dense.wlen_le)
      (by rw [hte', hcv']; exact hb'.dense.trail_end_le)
      (by rw [hpr', hte']; exact hb'.dense.propagated_le)
      (by rw [htl', ← hmax_eq]; exact hb'.tmp_len_le)
      (by rw [hmc', ← hmax_eq]; exact hb'.min_clr_len_le)
  have hcfg_ok' : FullM6HdrCfgOk c' := by
    unfold FullM6HdrCfgOk; rw [hhdr_c']; exact fullM6HdrCfgOk_of_m6Geom hm6'
  exact ⟨c', s', hcompat, hcfg_ok', m6HdrExtOk_of_m6Geom hm6', hlen', hhdr, rfl, hcl', hel',
    hec_eq, hin,
    close_fullM6HdrMem_arrSet_compat hnd hhdr_c' hpad_c' hhdr hcmp hin hout hm'⟩

/-! ## 4. Shared `legacyPadOk` & Split `SearchPrepMem` / `SearchMem` Reconstructors -/

private theorem fullCfgCompat_pad {c c' : FullCfg} (hc : FullCfgCompat c c') :
    c'.pad = c.pad := by
  simp only [FullCfg.pad, FullCfg.padBytes, FullCfg.padU32A, FullCfg.padU32B, FullCfg.padU32C,
    FullCfg.pSlack, FullCfg.slack, FullCfg.pVals, FullCfg.pWalkVals, FullCfg.pLitMark,
    FullCfg.pMark, FullCfg.pPhases, FullCfg.pPhasesTarget, FullCfg.pPhasesBest, FullCfg.pWalkBest,
    FullCfg.pFlags, FullCfg.pLevel, FullCfg.pReason, FullCfg.pTrail, FullCfg.pTrailPos,
    FullCfg.pTmp, FullCfg.pHeap, FullCfg.pPos, FullCfg.pMinClr, FullCfg.pShrinkStk,
    FullCfg.pQPrev, FullCfg.pQNext, FullCfg.pQStamp, FullCfg.pFrameTrail, FullCfg.pFrameDec,
    FullCfg.pWvec, FullCfg.pRepr, FullCfg.pWsort, FullCfg.pWorkStk1, FullCfg.pWorkStk2,
    FullCfg.pTarjanMark, FullCfg.pTarjanReach, FullCfg.pScore, FullCfg.pSimSig, FullCfg.pGlueUsed,
    FullCfg.pLastLearned, FullCfg.pDelayed, FullCfg.pRedRefs, FullCfg.pExtendStk,
    FullCfg.pScratchBuf, FullCfg.pArena, FullCfg.pWstk, FullCfg.pMinStk, FullCfg.minDepth,
    hc.hdr, hc.avail, hc.max_vars, hc.arena_cap, hc.wcap, hc.delayed_cap, hc.red_cap,
    hc.extend_cap, hc.scratch_cap]

public theorem fullM6HdrMem_eq_init_arrSet (c : FullCfg) (ext : List (BitVec 64))
    (s : FullState) :
    FullM6HdrMem c ext s =
      (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
        ArrSet (toFullHdr c s) ArrayFieldTag.all (toArrVals s) ⋆ c.pad) := by
  rw [fullM6HdrMem_eq_hdr, fullArrs_eq_arrSet]
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub]
  simp only [sep_assoc]

public theorem init_body_to_region (c : FullCfg) (s : FullState) {work_base : BitVec 64}
    {avail : Nat} (hwb : c.hdr = work_base + BitVec.ofNat 64 fullM6ExtBytes)
    (hav : c.avail = avail - fullM6ExtBytes) (hle : fullM6ExtBytes ≤ avail)
    (hfit : avail ≤ 2 ^ 64) {m_body : Mem 64}
    (hm : (region c.hdr 1152 ⋆ region (c.hdr - 2304#64) 2304 ⋆
      ArrRegionSet (toFullHdr c s) ArrayFieldTag.all ⋆ c.pad) m_body) :
    region work_base avail m_body := by
  obtain ⟨_, _, hmax, _, hac, hwc, hdc, hrc, hec, hsc⟩ := hdr_cap_toNat_eqs c s
  have hmd : (toFullHdr c s).min_depth.toNat = c.minDepth := by
    have hle_m := fullMinDepthOf_le c.max_vars
    dsimp only [toFullHdr, FullCfg.minDepth] at hle_m ⊢
    exact ofNat64_toNat_of_lt (by omega)
  have hh1 : region c.hdr 1152 =
      (region c.hdr 32 ⋆ region (c.hdr + BitVec.ofNat 64 32) 1120) := by
    simpa only using region_split (a := c.hdr) (n1 := 32) (n2 := 1120) (by decide)
  have harr : ArrRegionSet (toFullHdr c s) ArrayFieldTag.all =
      (((region c.pVals (2 * c.max_vars) ⋆ region c.pWalkVals (2 * c.max_vars) ⋆
        region c.pLitMark (2 * c.max_vars)) ⋆
       (region c.pMark c.max_vars ⋆ region c.pPhases c.max_vars ⋆
        region c.pPhasesTarget c.max_vars ⋆ region c.pPhasesBest c.max_vars ⋆
        region c.pWalkBest c.max_vars)) ⋆
      (region c.pFlags (4 * c.max_vars) ⋆ region c.pLevel (4 * c.max_vars) ⋆
       region c.pReason (4 * c.max_vars) ⋆ region c.pTrail (4 * c.max_vars) ⋆
       region c.pTrailPos (4 * c.max_vars)) ⋆
      (region c.pTmp (4 * c.max_vars) ⋆ region c.pHeap (4 * c.max_vars) ⋆
       region c.pPos (4 * c.max_vars) ⋆ region c.pMinClr (4 * c.max_vars) ⋆
       region c.pShrinkStk (4 * c.max_vars)) ⋆
      (region c.pQPrev (4 * c.max_vars) ⋆ region c.pQNext (4 * c.max_vars) ⋆
       region c.pQStamp (4 * c.max_vars) ⋆ region c.pFrameTrail (4 * (c.max_vars + 1)) ⋆
       region c.pFrameDec (4 * (c.max_vars + 1))) ⋆
      (region c.pWvec (16 * c.max_vars) ⋆ region c.pRepr (8 * c.max_vars) ⋆
       region c.pWsort (8 * c.max_vars) ⋆ region c.pWorkStk1 (8 * c.max_vars) ⋆
       region c.pWorkStk2 (8 * c.max_vars) ⋆ region c.pTarjanMark (8 * c.max_vars) ⋆
       region c.pTarjanReach (8 * c.max_vars) ⋆ region c.pScore (8 * c.max_vars) ⋆
       region c.pSimSig (8 * c.max_vars)) ⋆
      (region c.pMinStk (8 * c.minDepth) ⋆ region c.pGlueUsed 256 ⋆
       region c.pLastLearned 64 ⋆ region c.pArena (4 * c.arena_cap) ⋆
       region c.pWstk (4 * c.wcap) ⋆ region c.pDelayed (12 * c.delayed_cap) ⋆
       region c.pRedRefs (4 * c.red_cap) ⋆ region c.pExtendStk (4 * c.extend_cap) ⋆
       region c.pScratchBuf (4 * c.scratch_cap))) := by
    unfold ArrRegionSet ArrayFieldTag.all ArrayFieldTag.coreArrays ArrayFieldTag.scratchArrays
    dsimp only [toFullHdr]
    have hmax' : (BitVec.ofNat 64 c.max_vars).toNat = c.max_vars := hmax
    have hmd' : (BitVec.ofNat 64 c.minDepth).toNat = c.minDepth := hmd
    have hac' : (BitVec.ofNat 64 c.arena_cap).toNat = c.arena_cap := hac
    have hwc' : (BitVec.ofNat 64 c.wcap).toNat = c.wcap := hwc
    have hdc' : (BitVec.ofNat 64 c.delayed_cap).toNat = c.delayed_cap := hdc
    have hrc' : (BitVec.ofNat 64 c.red_cap).toNat = c.red_cap := hrc
    have hec' : (BitVec.ofNat 64 c.extend_cap).toNat = c.extend_cap := hec
    have hsc' : (BitVec.ofNat 64 c.scratch_cap).toNat = c.scratch_cap := hsc
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, ArrSet.sepL,
      expectedArrLen, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, Ty.bytes, Ty.size, i8, i32, i64,
      hmax', hmd', hac', hwc', hdc', hrc', hec', hsc']
    have hdiv8 : (8 + 7) / 8 = 1 := rfl
    have h4m : c.max_vars * ((32 + 7) / 8) = 4 * c.max_vars := by
      have : (32 + 7) / 8 = 4 := rfl; rw [this, Nat.mul_comm]
    have h8mv : c.max_vars * ((64 + 7) / 8) = 8 * c.max_vars := by
      have : (64 + 7) / 8 = 8 := rfl; rw [this, Nat.mul_comm]
    have h4mp : (c.max_vars + 1) * ((32 + 7) / 8) = 4 * (c.max_vars + 1) := by
      have : (32 + 7) / 8 = 4 := rfl; rw [this, Nat.mul_comm]
    have h8m : 2 * c.max_vars * ((32 + 7) / 8) = 8 * c.max_vars := by
      have : (32 + 7) / 8 = 4 := rfl; omega
    have h16 : 4 * c.max_vars * ((32 + 7) / 8) = 16 * c.max_vars := by
      have : (32 + 7) / 8 = 4 := rfl; omega
    have h8d : 2 * c.minDepth * ((32 + 7) / 8) = 8 * c.minDepth := by
      have : (32 + 7) / 8 = 4 := rfl; omega
    have h4a : c.arena_cap * ((32 + 7) / 8) = 4 * c.arena_cap := by
      have : (32 + 7) / 8 = 4 := rfl; rw [this, Nat.mul_comm]
    have h4w : c.wcap * ((32 + 7) / 8) = 4 * c.wcap := by
      have : (32 + 7) / 8 = 4 := rfl; rw [this, Nat.mul_comm]
    have h12 : 3 * c.delayed_cap * ((32 + 7) / 8) = 12 * c.delayed_cap := by
      have : (32 + 7) / 8 = 4 := rfl; omega
    have h4r : c.red_cap * ((32 + 7) / 8) = 4 * c.red_cap := by
      have : (32 + 7) / 8 = 4 := rfl; rw [this, Nat.mul_comm]
    have h4e : c.extend_cap * ((32 + 7) / 8) = 4 * c.extend_cap := by
      have : (32 + 7) / 8 = 4 := rfl; rw [this, Nat.mul_comm]
    have h4s : c.scratch_cap * ((32 + 7) / 8) = 4 * c.scratch_cap := by
      have : (32 + 7) / 8 = 4 := rfl; rw [this, Nat.mul_comm]
    have h256 : 64 * ((32 + 7) / 8) = 256 := rfl
    have h64 : 16 * ((32 + 7) / 8) = 64 := rfl
    rw [hdiv8, h4m, h8mv, h4mp, h8m, h16, h8d, h4a, h4w, h12, h4r, h4e, h4s, h256, h64]
    simp only [Nat.mul_one]
    funext x
    apply propext
    exact ⟨fun hx => sep_cast hx (by ac_rfl), fun hx => sep_cast hx (by ac_rfl)⟩
  rw [hh1, harr] at hm
  have hm_ext : (region (c.hdr - 2304#64) 2304 ⋆
      (((region c.hdr 32 ⋆ region (c.hdr + BitVec.ofNat 64 32) 1120) ⋆
        ((region c.pVals (2 * c.max_vars) ⋆ region c.pWalkVals (2 * c.max_vars) ⋆
          region c.pLitMark (2 * c.max_vars)) ⋆
         (region c.pMark c.max_vars ⋆ region c.pPhases c.max_vars ⋆
          region c.pPhasesTarget c.max_vars ⋆ region c.pPhasesBest c.max_vars ⋆
          region c.pWalkBest c.max_vars)) ⋆
        (region c.pFlags (4 * c.max_vars) ⋆ region c.pLevel (4 * c.max_vars) ⋆
         region c.pReason (4 * c.max_vars) ⋆ region c.pTrail (4 * c.max_vars) ⋆
         region c.pTrailPos (4 * c.max_vars)) ⋆
        (region c.pTmp (4 * c.max_vars) ⋆ region c.pHeap (4 * c.max_vars) ⋆
         region c.pPos (4 * c.max_vars) ⋆ region c.pMinClr (4 * c.max_vars) ⋆
         region c.pShrinkStk (4 * c.max_vars)) ⋆
        (region c.pQPrev (4 * c.max_vars) ⋆ region c.pQNext (4 * c.max_vars) ⋆
         region c.pQStamp (4 * c.max_vars) ⋆ region c.pFrameTrail (4 * (c.max_vars + 1)) ⋆
         region c.pFrameDec (4 * (c.max_vars + 1))) ⋆
        (region c.pWvec (16 * c.max_vars) ⋆ region c.pRepr (8 * c.max_vars) ⋆
         region c.pWsort (8 * c.max_vars) ⋆ region c.pWorkStk1 (8 * c.max_vars) ⋆
         region c.pWorkStk2 (8 * c.max_vars) ⋆ region c.pTarjanMark (8 * c.max_vars) ⋆
         region c.pTarjanReach (8 * c.max_vars) ⋆ region c.pScore (8 * c.max_vars) ⋆
         region c.pSimSig (8 * c.max_vars)) ⋆
        (region c.pMinStk (8 * c.minDepth) ⋆ region c.pGlueUsed 256 ⋆
         region c.pLastLearned 64 ⋆ region c.pArena (4 * c.arena_cap) ⋆
         region c.pWstk (4 * c.wcap) ⋆ region c.pDelayed (12 * c.delayed_cap) ⋆
         region c.pRedRefs (4 * c.red_cap) ⋆ region c.pExtendStk (4 * c.extend_cap) ⋆
         region c.pScratchBuf (4 * c.scratch_cap)) ⋆
        c.pad))) m_body :=
    sep_cast hm (by ac_rfl)
  have hm_av : (region (c.hdr - 2304#64) 2304 ⋆ region c.hdr c.avail) m_body :=
    sep_mono_r (fun _ hsub => c.regions_to_avail hsub) hm_ext
  have hsub : c.hdr - 2304#64 = work_base := by
    rw [hwb]; change work_base + 2304#64 - 2304#64 = work_base
    exact BitVec.add_sub_cancel work_base 2304#64
  have hext : fullM6ExtBytes = 2304 := rfl
  have hadd : work_base + BitVec.ofNat 64 2304 = c.hdr := hwb.symm
  rw [hsub, ← hadd, hav] at hm_av
  exact (congrFun (region_merge_eq (a := work_base) (n1 := 2304)
    (n2 := avail - fullM6ExtBytes) (by omega) hfit) m_body).mp hm_av

private theorem reduceArenaScanRefs_eq_legacy (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel, Reduce.arenaScanRefs ar alen pos fuel = fullArenaScanRefs ar alen pos fuel
  | _, 0 => rfl
  | pos, fuel + 1 => by
    unfold Reduce.arenaScanRefs fullArenaScanRefs
    split
    · rw [arenaNextOff_eq_legacy, reduceArenaScanRefs_eq_legacy]
    · rfl

public theorem learnConflictOkW_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hcf : FullConflictOkW F_cur s) :
    LearnConflictOkW F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs : Reduce.arenaClauseRefs (toFullHdr c s) (toArrVals s).arena =
      fullArenaClauseRefsCore s.core := by
    unfold Reduce.arenaClauseRefs
    rw [hal]
    exact reduceArenaScanRefs_eq_legacy s.core.arena s.core.arena_len 0 s.core.arena_len
  rcases hcf with ⟨ht, h0, h1, hf0, hf1, he⟩ | ⟨ht, hr, hg, hf⟩
  · exact Or.inl ⟨ht, hcv.symm ▸ h0, hcv.symm ▸ h1, hf0, hf1, he⟩
  · exact Or.inr ⟨ht, hrefs.symm ▸ hr, hg, hf⟩

public theorem fullConflictOkW_of_learn {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hcf : LearnConflictOkW F_cur (toFullHdr c s) (toArrVals s)) :
    FullConflictOkW F_cur s := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs : Reduce.arenaClauseRefs (toFullHdr c s) (toArrVals s).arena =
      fullArenaClauseRefsCore s.core := by
    unfold Reduce.arenaClauseRefs
    rw [hal]
    exact reduceArenaScanRefs_eq_legacy s.core.arena s.core.arena_len 0 s.core.arena_len
  rcases hcf with ⟨ht, h0, h1, hf0, hf1, he⟩ | ⟨ht, hr, hg, hf⟩
  · exact Or.inl ⟨ht, hcv ▸ h0, hcv ▸ h1, hf0, hf1, he⟩
  · exact Or.inr ⟨ht,
      by change s.core.confl_ref.toNat ∈ fullArenaClauseRefsCore s.core; exact hrefs ▸ hr,
      hg, hf⟩

/-- Rooted legacy `Ok` predicate threaded through `extraArrFrame (legacyPadOkFrom r) as Pad hp h`:
asserts `Pad = c0.pad` for some valid M6 `c0, s_ex` compatible with any fixed root `cr ∈ r`. -/
@[expose] public def legacyPadOkFrom (r : Option FullCfg)
    (hp : BitVec 64) (h : FullHdr) (Pad : Mem 64 → Prop) : Prop :=
  ∃ (c0 : FullCfg) (s_ex : FullState),
    (∀ cr, r = some cr → FullCfgCompat cr c0) ∧
    c0.hdr = hp ∧ FullM6HdrCfgOk c0 ∧
    CompactCfgCompat (toFullHdr c0 s_ex) h ∧ s_ex.LengthsOk c0 ∧ Pad = c0.pad

/-- Unrooted legacy `Ok` predicate for dynamically allocated workspace (`kissat_solve_bytes`). -/
@[expose] public def legacyPadOk : BitVec 64 → FullHdr → (Mem 64 → Prop) → Prop :=
  legacyPadOkFrom none

public theorem legacyPadOkFrom_ok (r : Option FullCfg) :
    CompactOkFrame (legacyPadOkFrom r) := by
  rintro hp h h' Pad hc ⟨c0, s_ex, hrt, hhp, hcfg0, hcmp0, hlen0, hpad⟩
  exact ⟨c0, s_ex, hrt, hhp, hcfg0, hcmp0.trans hc, hlen0, hpad⟩

private def zeroNatScalars (s : FullState) : FullState :=
  { core :=
      { s.core with
        cur_vars := 0, arena_len := 0, wlen := 0, trail_end := 0,
        propagated := 0, tmp_len := 0, min_clr_len := 0, cur_level := 0 }
    scratch := { s.scratch with extend_len := 0 } }

private theorem toArrVals_zeroNatScalars (s : FullState) :
    toArrVals (zeroNatScalars s) = toArrVals s := by
  ext a; cases a <;> rfl

public theorem open_m6_split (r : Option FullCfg) (as : List ArrayFieldTag) (hnd : as.Nodup)
    {c c' : FullCfg} {ext' : List (BitVec 64)} {s' : FullState}
    {Pad R : Mem 64 → Prop} {m' : Mem 64}
    (hroot : ∀ cr, r = some cr → FullCfgCompat cr c)
    (hcomp : FullCfgCompat c c') (hpad_eq : Pad = c.pad)
    (hcfg' : FullM6HdrCfgOk c') (hext' : M6HdrExtOk ext') (hlen' : s'.LengthsOk c')
    (hm' : (FullM6HdrMem c' ext' s' ⋆ R) m') :
    let h' := toFullHdr c' s'
    M6Geom c.hdr ext' ∧ SearchHdrBounds h' ∧ ArrLensOk h' as (toArrVals s') ∧
      (Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as (toArrVals s') ⋆
        extraArrFrame (legacyPadOkFrom r) as Pad c.hdr h' ⋆ R) m' := by
  intro h'
  have hm6' : M6Geom c.hdr ext' := by
    rw [← hcomp.hdr]; exact m6Geom_of_legacy hcfg' hext'
  have hb' := searchHdrBounds_of_legacy hlen'
  have hl' := arrLensOk_of_legacy hlen' as
  have hl_ex := arrLensOk_of_legacy hlen' (ArrayFieldTag.all.filter (· ∉ as))
  have hpad' : Pad = c'.pad := hpad_eq.trans (fullCfgCompat_pad hcomp).symm
  have hok' : legacyPadOkFrom r c.hdr h' Pad :=
    ⟨c', s', fun cr hr => (hroot cr hr).trans hcomp, hcomp.hdr, hcfg', .refl h', hlen', hpad'⟩
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c' s' as hnd, hcomp.hdr, ← hpad'] at hm'
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm'
  have hm_raw : ((Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as (toArrVals s')) ⋆
      ((ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') ⋆ Pad) ⋆ R)) m' :=
    sep_cast hm' (by ac_rfl)
  refine ⟨hm6', hb', hl', sep_cast (sep_mono_r
    (P := Eq (h'.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆ ArrSet h' as (toArrVals s'))
    (Q := (ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') ⋆ Pad) ⋆ R)
    (Q' := extraArrFrame (legacyPadOkFrom r) as Pad c.hdr h' ⋆ R)
    (fun _ hx => sep_mono (fun _ hy => ⟨hok', toArrVals s', hl_ex, hy⟩) hx) hm_raw) (by ac_rfl)⟩

/-- Reconstruct `(c, s)` and `FullM6HdrMem c ext s ⋆ R` without assuming `M6HdrExtOk ext`
(`ext.length = 288`), for callers needing only `FullMem c s` (e.g. `schedScaleDeltaSpec`,
`compactNeededSpec`). -/
public theorem reconstruct_fullMem_split (r : Option FullCfg) (as : List ArrayFieldTag)
    (hnd : as.Nodup) {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {Pad R : Mem 64 → Prop} {m : Mem 64}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h as vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆
      extraArrFrame (legacyPadOkFrom r) as Pad hp h ⋆ R) m) :
    ∃ (c : FullCfg) (s : FullState),
      (∀ cr, r = some cr → FullCfgCompat cr c) ∧
      c.hdr = hp ∧ Pad = c.pad ∧ FullM6HdrCfgOk c ∧ s.LengthsOk c ∧
      toFullHdr c s = h ∧
      s.core.cur_vars = h.cur_vars.toNat ∧
      s.core.arena_len = h.arena_len.toNat ∧
      s.core.trail_end = h.trail_end.toNat ∧
      s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s.core.fuel = h.fuel ∧
      s.core.oom = h.oom ∧
      s.core.inconsistent = h.inconsistent ∧
      (∀ a ∈ as, (toArrVals s) a = vs a) ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  have hm_sep : ((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs) ⋆
      extraArrFrame (legacyPadOkFrom r) as Pad hp h ⋆ R) m := sep_cast hm (by ac_rfl)
  rw [sep_iff] at hm_sep
  rcases hm_sep with ⟨m_ab, m_r, hu_o, hd_o, hm_ab, h_r⟩
  rw [sep_iff] at hm_ab
  rcases hm_ab with ⟨m_p, m_ex, hu_i, hd_i, hm_p,
    ⟨⟨c0, s_ex, hcroot0, rfl, hcfg0, hcmp0, hlen0, hpad0⟩, vs_ex, hl_ex, hm_ex⟩⟩
  obtain ⟨c, hcompat, hhdr_c, hpad_c, _, hcfg_c⟩ := cfg_of_compactCompat hcmp0
  let vsM := ArrVals.ofFn fun a => if a ∈ as then vs a else vs_ex a
  let s0 := zeroNatScalars (patchFromArrVals s_ex vsM)
  let s := s0.withHdr h
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr hcfg_c
  have hin : ∀ a ∈ as, (toArrVals s) a = vs a := fun a ha => by
    rw [toArrVals_withHdr, toArrVals_zeroNatScalars, toArrVals_patchFromArrVals]
    simp only [vsM, ArrVals.get_ofFn, ha, ↓reduceIte]
  have hout : ∀ a ∉ as, (toArrVals s) a = vs_ex a := fun a ha => by
    rw [toArrVals_withHdr, toArrVals_zeroNatScalars, toArrVals_patchFromArrVals]
    simp only [vsM, ArrVals.get_ofFn, ha, ↓reduceIte]
  have hcv : s.core.cur_vars = h.cur_vars.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_core_cur_vars]
    exact keep_nat_eq (by decide) _
  have hal : s.core.arena_len = h.arena_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_core_arena_len]
    exact keep_nat_eq (by decide) _
  have hwl : s.core.wlen = h.wlen.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_core_wlen]
    exact keep_nat_eq (by decide) _
  have hte : s.core.trail_end = h.trail_end.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_core_trail_end]
    exact keep_nat_eq (by decide) _
  have hpr : s.core.propagated = h.propagated.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_core_propagated]
    exact keep_nat_eq (by decide) _
  have htl : s.core.tmp_len = h.tmp_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_core_tmp_len]
    exact keep_nat_eq (by decide) _
  have hmc : s.core.min_clr_len = h.min_clr_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_core_min_clr_len]
    exact keep_nat_eq (by decide) _
  have hcl : s.core.cur_level = h.cur_level.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_core_cur_level]
    exact keep_nat_eq (by decide) _
  have hel : s.scratch.extend_len = h.extend_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchFromArrVals, withHdr_scratch_extend_len]
    exact keep_nat_eq (by decide) _
  obtain ⟨_, _, hmax_0, _, hac_0, hwc_0, hdc_0, hrc_0, hec_0, hsc_0⟩ := hdr_cap_toNat_eqs c0 s_ex
  have hmax_eq : h.max_vars.toNat = c.max_vars := by
    rw [hcmp0.max_vars_eq, hmax_0, hcompat.max_vars]
  have hac_eq : h.arena_cap.toNat = c.arena_cap := by
    rw [hcmp0.arena_cap_eq, hac_0, hcompat.arena_cap]
  have hwc_eq : h.wcap.toNat = c.wcap := by
    rw [hcmp0.wcap_eq, hwc_0, hcompat.wcap]
  have hdc_eq : h.delayed_cap.toNat = c.delayed_cap := by
    rw [hcmp0.delayed_cap_eq, hdc_0, hcompat.delayed_cap]
  have hrc_eq : h.red_cap.toNat = c.red_cap := by
    rw [hcmp0.red_cap_eq, hrc_0, hcompat.red_cap]
  have hec_eq : h.extend_cap.toNat = c.extend_cap := by
    rw [hcmp0.extend_cap_eq, hec_0, hcompat.extend_cap]
  have hsc_eq : h.scratch_cap.toNat = c.scratch_cap := by
    rw [hcmp0.scratch_cap_eq, hsc_0, hcompat.scratch_cap]
  have hmd_eq : h.min_depth.toNat = c.minDepth := by
    have hmd0 : (toFullHdr c0 s_ex).min_depth.toNat = c0.minDepth := by
      have hle := fullMinDepthOf_le c0.max_vars
      dsimp only [toFullHdr, FullCfg.minDepth] at hle ⊢
      exact ofNat64_toNat_of_lt (by omega)
    have hmde : h.min_depth = (toFullHdr c0 s_ex).min_depth := by
      simpa only using congrArg (fun g : FullHdrCfg => g.min_depth) hcmp0.cfg_eq
    change h.min_depth.toNat = c.minDepth
    rw [hmde, hmd0]
    simp only [FullCfg.minDepth, hcompat.max_vars]
  have hl_all : ∀ a : ArrayFieldTag, ((toArrVals s) a).length = expectedArrLen h a := by
    intro a
    by_cases hm_a : a ∈ as
    · rw [hin a hm_a]; exact hl a hm_a
    · rw [hout a hm_a]
      exact hl_ex a (List.mem_filter.mpr ⟨ArrayFieldTag.mem_all a, decide_eq_true hm_a⟩)
  have hlen : s.LengthsOk c :=
    { core_ok :=
        { vals_len := hmax_eq ▸ hl_all .values
          lit_mark_len := hmax_eq ▸ hl_all .lit_mark
          mrk_len := hmax_eq ▸ hl_all .mark
          flags_len := hmax_eq ▸ hl_all .flags
          lvl_len := hmax_eq ▸ hl_all .level
          rsns_len := hmax_eq ▸ hl_all .reason
          trl_len := hmax_eq ▸ hl_all .trail
          trail_pos_len := hmax_eq ▸ hl_all .trail_pos
          tmp_len_arr := hmax_eq ▸ hl_all .tmp_lits
          min_clr_len_arr := hmax_eq ▸ hl_all .min_clr
          frame_trail_len := hmax_eq ▸ hl_all .frame_trail
          frame_dec_len := hmax_eq ▸ hl_all .frame_dec
          wvec_len := hmax_eq ▸ hl_all .watch_vec
          repr_len := hmax_eq ▸ hl_all .repr
          min_stk_len := hmd_eq ▸ hl_all .min_stk
          arena_len_arr := hac_eq ▸ hl_all .arena
          wstk_len_arr := hwc_eq ▸ hl_all .watch_stk
          cur_vars_ge := Nat.zero_le _
          cur_vars_le := by rw [hcv, ← hmax_eq]; exact hb.dense.cur_vars_le
          arena_len_le := by rw [hal, ← hac_eq]; exact hb.dense.arena_len_le
          wlen_le := by rw [hwl, ← hwc_eq]; exact hb.dense.wlen_le
          trail_end_le := by rw [hte, hcv]; exact hb.dense.trail_end_le
          propagated_le := by rw [hpr, hte]; exact hb.dense.propagated_le
          tmp_len_le := by rw [htl, ← hmax_eq]; exact hb.tmp_len_le
          min_clr_len_le := by rw [hmc, ← hmax_eq]; exact hb.min_clr_len_le }
      scratch_ok :=
        { walk_vals_len := hmax_eq ▸ hl_all .walk_vals
          phases_len := hmax_eq ▸ hl_all .phases
          phases_target_len := hmax_eq ▸ hl_all .phases_target
          phases_best_len := hmax_eq ▸ hl_all .phases_best
          walk_best_len := hmax_eq ▸ hl_all .walk_best
          heap_len_arr := hmax_eq ▸ hl_all .heap
          pos_len := hmax_eq ▸ hl_all .pos
          shrink_stk_len := hmax_eq ▸ hl_all .shrink_stk
          q_prev_len := hmax_eq ▸ hl_all .q_prev
          q_next_len := hmax_eq ▸ hl_all .q_next
          q_stamp_len := hmax_eq ▸ hl_all .q_stamp
          wsort_len := hmax_eq ▸ hl_all .wsort
          work_stk1_len := hmax_eq ▸ hl_all .work_stk1
          work_stk2_len := hmax_eq ▸ hl_all .work_stk2
          tarjan_mark_len := hmax_eq ▸ hl_all .tarjan_mark
          tarjan_reach_len := hmax_eq ▸ hl_all .tarjan_reach
          score_len := hmax_eq ▸ hl_all .score
          sim_sig_len := hmax_eq ▸ hl_all .sim_sig
          glue_used_len := hl_all .glue_used
          last_learned_len := hl_all .last_learned
          delayed_len_arr := hdc_eq ▸ hl_all .delayed
          red_refs_len := hrc_eq ▸ hl_all .red_refs
          extend_stk_len := hec_eq ▸ hl_all .extend_stk
          scratch_buf_len := hsc_eq ▸ hl_all .scratch_buf } }
  have hm_raw : (Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆ ArrSet h as vs ⋆
      (ArrSet h (ArrayFieldTag.all.filter (· ∉ as)) vs_ex ⋆ c.pad) ⋆ R) m := by
    have hm1 : ((Eq (h.At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆ ArrSet h as vs) ⋆
        (ArrSet h (ArrayFieldTag.all.filter (· ∉ as)) vs_ex ⋆ c.pad) ⋆ R) m := by
      rw [hhdr_c, hpad_c, ← hpad0]
      exact sep_iff.mpr ⟨m_ab, m_r, hu_o, hd_o,
        sep_iff.mpr ⟨m_p, m_ex, hu_i, hd_i, hm_p, hm_ex⟩, h_r⟩
    exact sep_cast hm1 (by ac_rfl)
  have hm_full : (FullM6HdrMem c ext s ⋆ R) m := by
    rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s as hnd, hhdr]
    have h1 : ArrSet h as (toArrVals s) = ArrSet h as vs := ArrSet.congr_vals hin
    have h2 : ArrSet h (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) =
        ArrSet h (ArrayFieldTag.all.filter (· ∉ as)) vs_ex :=
      ArrSet.congr_vals fun a ha => hout a (by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
    rw [hsub, h1, h2]
    exact sep_cast hm_raw (by ac_rfl)
  have hcfg_ok : FullM6HdrCfgOk c := by
    unfold FullM6HdrCfgOk; rw [hhdr_c]; exact hcfg0
  exact ⟨c, s, fun cr hr => (hcroot0 cr hr).trans hcompat, hhdr_c, hpad0.trans hpad_c.symm,
    hcfg_ok, hlen, hhdr, hcv, hal, hte, hcl, hel, rfl, rfl, rfl, hin, hm_full⟩

public theorem reconstruct_m6_split (r : Option FullCfg) (as : List ArrayFieldTag) (hnd : as.Nodup)
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {Pad R : Mem 64 → Prop} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hb : SearchHdrBounds h) (hl : ArrLensOk h as vs)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆
      extraArrFrame (legacyPadOkFrom r) as Pad hp h ⋆ R) m) :
    ∃ (c : FullCfg) (s : FullState),
      (∀ cr, r = some cr → FullCfgCompat cr c) ∧
      c.hdr = hp ∧ Pad = c.pad ∧ FullM6HdrCfgOk c ∧ M6HdrExtOk ext ∧ s.LengthsOk c ∧
      toFullHdr c s = h ∧
      s.core.cur_vars = h.cur_vars.toNat ∧
      s.core.arena_len = h.arena_len.toNat ∧
      s.core.trail_end = h.trail_end.toNat ∧
      s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s.core.fuel = h.fuel ∧
      s.core.oom = h.oom ∧
      s.core.inconsistent = h.inconsistent ∧
      (∀ a ∈ as, (toArrVals s) a = vs a) ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  obtain ⟨c, s, hroot, hhdr, hpad, hcfg, hlen, hto, hcv, hal, hte, hcl, hel, hfl, hoom, hinc,
      hin, hm_f⟩ :=
    reconstruct_fullMem_split r as hnd hb hl hm
  exact ⟨c, s, hroot, hhdr, hpad, hcfg, m6HdrExtOk_of_m6Geom (hhdr ▸ hm6), hlen, hto, hcv, hal, hte,
    hcl, hel, hfl, hoom, hinc, hin, hm_f⟩

/-! ## 5. `Spec.UnsatPkg` ↔ Legacy `Proof.Spec.Solver` Equivalence -/

public theorem unitUnsatTrace_iff (mv : Nat) (vals : List (BitVec 8))
    (bs : List UInt8) (nc : Nat) :
    Kissat.Spec.UnitUnsatTrace mv vals bs nc ↔ Proof.Spec.UnitUnsatTrace mv vals bs nc := by
  constructor
  · intro h
    induction h with
    | conflict hl hpc hv htail => exact Proof.Spec.UnitUnsatTrace.conflict hl hpc hv htail
    | step hl hpc hv _ ih => exact Proof.Spec.UnitUnsatTrace.step hl hpc hv ih
  · intro h
    induction h with
    | conflict hl hpc hv htail => exact Kissat.Spec.UnitUnsatTrace.conflict hl hpc hv htail
    | step hl hpc hv _ ih => exact Kissat.Spec.UnitUnsatTrace.step hl hpc hv ih

private theorem unitUnsatForced_iff (bs : List UInt8) (cp wp fuel : BitVec 64) (w : Nat) :
    Kissat.Spec.Solver.UnitUnsatForced bs cp wp fuel w ↔
      Proof.Spec.Solver.UnitUnsatForced bs cp wp fuel w := by
  constructor
  · rintro ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, (unitUnsatTrace_iff _ _ _ _).mp h7⟩
  · rintro ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨mv, nc, i0, h1, h2, h3, h4, h5, h6, (unitUnsatTrace_iff _ _ _ _).mpr h7⟩

private theorem solveBytesPost_iff (bs : List UInt8) (cp wp fuel : BitVec 64) (w : Nat)
    (r : BitVec 64) :
    Kissat.Spec.Solver.SolveBytesPost bs cp wp fuel w r ↔
      Proof.Spec.Solver.SolveBytesPost bs cp wp fuel w r :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hu => h3 ((unitUnsatForced_iff _ _ _ _ _).mpr hu)⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hu => h3 ((unitUnsatForced_iff _ _ _ _ _).mp hu)⟩⟩

/-! ## 5. All `5/5` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_preprocess` (`39`-array `ArrSet` + M6 + `CompactCfgCompat` entailment). -/
public theorem preprocess_legacy_le :
    Proof.Search.Spec.preprocessSpec.Le Spec.Search.preprocessSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, ⟨hsp, hl0⟩, hm, hQ⟩
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s preprocessArrs preprocessArrs_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  refine ⟨F0, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    m6Geom_of_legacy hcfg hext, searchHdrBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen preprocessArrs, searchSparseInv_of_legacy hsp,
    by dsimp only [toFullHdr]; rw [hl0],
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hm6' hcmp' hb' hlens' hr hfuel h20 h1 h10 hm'
  obtain ⟨c', s', hcompat, hcfg', hext', hlen', hhdr, hfl_eq, hcl', hel', hec_eq, hin, hm_out⟩ :=
    lift_search_post preprocessArrs_nodup hsp hm6' hcmp' hb' hlens' hm'
  refine hQ (r, ()) c' ext' s' m' hcompat hcfg' hext' trivial hlen'
    ⟨hr, hfl_eq ▸ hfuel, h20, fun hr1 => ?_, fun hr10 => ?_⟩ hm_out
  · obtain ⟨hsp', hcl0'⟩ := h1 hr1
    exact ⟨searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen' hcl' hel' hin hsp',
      by rw [hcl', hcl0']; rfl⟩
  · rw [hel', ← hec_eq]; exact h10 hr10

/-- `1`: `kissat_simplify` (`39`-array `ArrSet` + M6 + `CompactCfgCompat` entailment). -/
public theorem simplify_legacy_le :
    Proof.Search.Spec.simplifySpec.Le Spec.Search.simplifySpec := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, hsp, hm, hQ⟩
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s preprocessArrs preprocessArrs_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  refine ⟨F0, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    m6Geom_of_legacy hcfg hext, searchHdrBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen preprocessArrs, searchSparseInv_of_legacy hsp,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hm6' hcmp' hb' hlens' hr hfuel h20 h1 hm'
  obtain ⟨c', s', hcompat, hcfg', hext', hlen', hhdr, hfl_eq, hcl', hel', _, hin, hm_out⟩ :=
    lift_search_post preprocessArrs_nodup hsp hm6' hcmp' hb' hlens' hm'
  refine hQ (r, ()) c' ext' s' m' hcompat hcfg' hext' trivial hlen'
    ⟨hr, hfl_eq ▸ hfuel, h20, fun hr1 => ?_⟩ hm_out
  obtain ⟨hsp', hcl0'⟩ := h1 hr1
  exact ⟨searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen' hcl' hel' hin hsp',
    by rw [hcl', hcl0']; rfl⟩

/-- `2`: `kissat_search` (`40`-array `ArrSet` + M6 + `CompactCfgCompat` entailment). -/
public theorem search_legacy_le :
    Proof.Search.Spec.searchSpec.Le Spec.Search.searchSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, ⟨hsp, hl0⟩, hm, hQ⟩
  rw [fullM6HdrMem_eq_hdr, fullArrs_carve_arrSet c s searchArrs searchArrs_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  refine ⟨F0, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ searchArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    m6Geom_of_legacy hcfg hext, searchHdrBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen searchArrs, searchSparseInv_of_legacy hsp,
    by dsimp only [toFullHdr]; rw [hl0],
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hm6' hcmp' hb' hlens' hr h20 h10 hm'
  obtain ⟨c', s', hcompat, hcfg', hext', hlen', _, _, _, hel', hec_eq, _, hm_out⟩ :=
    lift_search_post searchArrs_nodup hsp hm6' hcmp' hb' hlens' hm'
  refine hQ (r, ()) c' ext' s' m' hcompat hcfg' hext' trivial hlen'
    ⟨hr, h20, fun hr10 => by rw [hel', ← hec_eq]; exact h10 hr10⟩ hm_out

/-- `3`: `kissat_solve_bytes_seeded` (`Spec.UnsatPkg` ↔ legacy `Proof.Spec.Solver` entailment). -/
public theorem solveBytesSeeded_legacy_le :
    Proof.Search.Spec.solveBytesSeededSpec.Le Spec.Search.solveBytesSeededSpec := by
  rintro ⟨cp, cl, wp, wl, fuel, seed, ⟨⟩⟩ m Q X ⟨⟨bs, w⟩, R, hpre, hm, hQ⟩
  refine ⟨⟨bs, w⟩, R, hpre, hm, fun ⟨r, ()⟩ () m' hp hm' => ?_⟩
  exact hQ (r, ()) () m' ((solveBytesPost_iff bs cp wp fuel w r).mp hp) hm'

/-- Reverse `kissat_solve_bytes_seeded` entailment (`Spec.UnsatPkg` → `Proof.Spec.Solver`). -/
public theorem solveBytesSeeded_new_le_legacy :
    Spec.Search.solveBytesSeededSpec.Le Proof.Search.Spec.solveBytesSeededSpec := by
  rintro ⟨cp, cl, wp, wl, fuel, seed, ⟨⟩⟩ m Q X ⟨⟨bs, w⟩, R, hpre, hm, hQ⟩
  refine ⟨⟨bs, w⟩, R, hpre, hm, fun ⟨r, ()⟩ () m' hp hm' => ?_⟩
  exact hQ (r, ()) () m' ((solveBytesPost_iff bs cp wp fuel w r).mpr hp) hm'

/-- `4`: `kissat_solve_bytes` (`Spec.UnsatPkg` ↔ legacy `Proof.Spec.Solver` entailment). -/
public theorem solveBytes_legacy_le :
    Proof.Spec.Solver.solveBytesSpec.Le Spec.Search.solveBytesSpec := by
  rintro ⟨cp, cl, wp, wl, fuel, ⟨⟩⟩ m Q X ⟨⟨bs, w⟩, R, hpre, hm, hQ⟩
  refine ⟨⟨bs, w⟩, R, hpre, hm, fun ⟨r, ()⟩ () m' hp hm' => ?_⟩
  exact hQ (r, ()) () m' ((solveBytesPost_iff bs cp wp fuel w r).mp hp) hm'

/-- Row-wise refinement across all `5` rows of `Proof.Search.Spec.specs` vs `Spec.Search.specs`. -/
public theorem search_specRowsLe :
    SpecRowsLe Proof.Search.Spec.specs Spec.Search.specs :=
  .cons (SpecEntryLe.of_same preprocess_legacy_le) <|
  .cons (SpecEntryLe.of_same simplify_legacy_le) <|
  .cons (SpecEntryLe.of_same search_legacy_le) <|
  .cons (SpecEntryLe.of_same solveBytesSeeded_legacy_le) <|
  .cons (SpecEntryLe.of_same solveBytes_legacy_le) .nil

end LeanQbe.T.Examples.Kissat.Proof.Search
