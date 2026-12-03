/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Learn.Spec
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Learn
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Spec Adapters for `Kissat.Proof.Learn` (`Proof.Learn.Shim`)

Proves `oldSpec.Le newSpec` via `LegacyBridge` / `LegacyBridgeArrSet` / `LegacyBridgeM6` across all
`4/4` functions of `Src.Learn.fns`, plus row-wise `learn_specRowsLe : SpecRowsLe
Proof.Learn.Spec.specs Spec.Learn.specs`, keeping `Proof/Learn/{Spec,Cert}.lean` unflipped while
upstream Wave 2/3 callees (`Backtrack`, `Clause`, `Reduce`, `Watch`) remain on legacy `FullMem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Learn

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity (`4` Functions) -/

/-- Table-length parity between `Spec.Learn.specs` and `Src.Learn.fns` (`4` functions). -/
public theorem learn_specs_length :
    Spec.Learn.specs.length = Src.Learn.fns.length := rfl

/-- Exact 1:1 signature and row-order parity between `Spec.Learn.specs` and `Src.Learn.fns`. -/
public theorem learn_specs_sigs :
    Spec.Learn.specs.map SpecEntry.sig = Src.Learn.fns.map Fn.sig := rfl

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

public theorem arenaClauseRefs_eq_legacy {h : FullHdr} {k : FullCoreState}
    (hal : h.arena_len.toNat = k.arena_len) :
    arenaClauseRefs h k.arena = fullArenaClauseRefsCore k := by
  unfold arenaClauseRefs fullArenaClauseRefsCore
  rw [hal]
  exact arenaScanRefs_eq_legacy k.arena k.arena_len 0 k.arena_len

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

public theorem hdr_cur_level_toNat {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hcl : s.core.cur_level ≤ s.core.trail_end) :
    (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
  have hm := c.hmaxv; unfold dimacsBound at hm
  have hcv := hlen.core_ok.cur_vars_le
  have hte := hlen.core_ok.trail_end_le
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

public theorem hdr_extend_len_toNat {c : FullCfg} {s : FullState}
    (hext : s.scratch.extend_len ≤ c.extend_cap) :
    (toFullHdr c s).extend_len.toNat = s.scratch.extend_len := by
  have he := c.hext; unfold dimacsBound at he
  dsimp only [toFullHdr]
  exact ofNat64_toNat_of_lt (by omega)

public theorem arenaClausesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (h : FullArenaClausesInv c F_cur s.core) :
    ArenaClausesInv F_cur (toFullHdr c s) s.core.arena := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs : arenaClauseRefs (toFullHdr c s) s.core.arena = fullArenaClauseRefsCore s.core :=
    arenaClauseRefs_eq_legacy hal
  refine ⟨hal.symm ▸ h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hrefs] at hr
    have hwf := h.refs_wf r hr
    simp only [hal, arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [hrefs] at hr; rw [hal]; exact h.shrk_term r hr
  · rw [hrefs] at hr; rw [hcv]; exact h.lits_lt r hr
  · rw [hrefs] at hr; exact h.entails r hr

public theorem arenaClausesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c)
    (h : ArenaClausesInv F_cur (toFullHdr c s) s.core.arena) :
    FullArenaClausesInv c F_cur s.core := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs : arenaClauseRefs (toFullHdr c s) s.core.arena = fullArenaClauseRefsCore s.core :=
    arenaClauseRefs_eq_legacy hal
  refine ⟨hal ▸ h.len_ok, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← hrefs] at hr
    have hwf := h.refs_wf r hr
    simp only [hal, arenaNextOff_eq_legacy, arenaClauseSize, fullArenaClauseSizeCore] at hwf ⊢
    exact hwf
  · rw [← hrefs] at hr; have hs := h.shrk_term r hr; rwa [hal] at hs
  · rw [← hrefs] at hr; have hl := h.lits_lt r hr; rwa [hcv] at hl
  · rw [← hrefs] at hr; exact h.entails r hr

public theorem arenaVarsNodup_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : FullArenaVarsNodup s) :
    ArenaVarsNodup (toFullHdr c s) s.core.arena := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro r hr hng
  rw [arenaClauseRefs_eq_legacy hal] at hr
  exact h r hr hng

public theorem arenaVarsNodup_to_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : ArenaVarsNodup (toFullHdr c s) s.core.arena) :
    FullArenaVarsNodup s := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro r hr hng
  change r ∈ fullArenaClauseRefsCore s.core at hr
  rw [← arenaClauseRefs_eq_legacy hal] at hr
  exact h r hr hng

public theorem lastLearnedWf_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : FullLastLearnedWf s) :
    LastLearnedWf (toFullHdr c s) s.core.arena s.scratch.last_learned := by
  obtain ⟨_, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro i hi
  have h0 := h i hi
  dsimp only at h0 ⊢
  rwa [arenaClauseRefs_eq_legacy hal]

public theorem lastLearnedWf_to_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : LastLearnedWf (toFullHdr c s) s.core.arena s.scratch.last_learned) :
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

public theorem watchStackLayout_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (h : Proof.Spec.WatchStackLayout s.core) :
    Proofs.Learn.WatchStackLayout (toFullHdr c s) s.core.wvec s.core.wstk := by
  obtain ⟨hcv, _, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact ⟨by rw [hcv, hwl]; exact h.bounds, by rw [hcv]; exact h.pos_off,
    by rw [hcv]; exact h.disjoint, by rw [hcv]; exact h.no_sentinel⟩

public theorem watchStackLayout_to_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (h : Proofs.Learn.WatchStackLayout (toFullHdr c s) s.core.wvec s.core.wstk) :
    Proof.Spec.WatchStackLayout s.core := by
  obtain ⟨hcv, _, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  exact ⟨by have hb := h.bounds; rwa [hcv, hwl] at hb,
    by have hp := h.pos_off; rwa [hcv] at hp,
    by have hd := h.disjoint; rwa [hcv] at hd,
    by have hn := h.no_sentinel; rwa [hcv] at hn⟩

public theorem watchLargePairs_eq_arena (wstk : List (BitVec 32)) :
    ∀ (rem p : Nat),
      Proof.Spec.watchLargePairs wstk p rem = Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _ => rfl
  | rem + 1, p => by
    unfold Proof.Spec.watchLargePairs Spec.Arena.arenaWatchLargePairs
    split
    · cases rem with
      | zero => rfl
      | succ rem' => simp [watchLargePairs_eq_arena wstk rem' (p + 2)]
    · exact watchLargePairs_eq_arena wstk rem (p + 1)

public theorem sparseWatchSlicesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : Proof.Spec.ModeWatchesInv F_cur s.core) :
    SparseWatchSlicesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk := by
  obtain ⟨hcv, _, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  simp only [Proof.Spec.ModeWatchesInv, hdm, ↓reduceIte] at h
  exact
    { bounds := by rw [hcv, hwl]; exact h.layout.bounds
      pos_off := by rw [hcv]; exact h.layout.pos_off
      disjoint := by rw [hcv]; exact h.layout.disjoint
      no_sentinel := by rw [hcv]; exact h.layout.no_sentinel
      slices := fun l hl => sparseWatchSliceOk_of_legacy hlen (h.slices l (hcv ▸ hl)) }

public theorem sparseWatchSlicesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : SparseWatchSlicesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk) :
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

public theorem sparseWatchesInv_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : Proof.Spec.ModeWatchesInv F_cur s.core) (hb : Proof.Spec.FullBcpInv s.core) :
    SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  have hs := sparseWatchSlicesInv_of_legacy hlen hdm h
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  exact
    { bounds := hs.bounds
      pos_off := hs.pos_off
      disjoint := hs.disjoint
      no_sentinel := hs.no_sentinel
      slices := hs.slices
      srch_ok := by
        intro r hr hng
        exact hb.srch_ok r (hrefs ▸ hr)
          (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)
      large_pairs_ok := fun l hl => by
        have hwp := hb.watch_ok hdm l (hcv ▸ hl)
        rw [← watchLargePairs_eq_arena]
        refine ⟨by simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using
          hwp.1, fun pr hmem => ?_⟩
        have hmem' : pr ∈ Proof.Spec.watchLargePairs s.core.wstk (fullWatchOffCore s.core l)
            (fullWatchSizeCore s.core l) := by
          simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
        have hpr := hwp.2 pr hmem'
        exact ⟨hcv ▸ hpr.1, hrefs ▸ hpr.2.1, fun ho hng =>
          hpr.2.2 (hoom ▸ ho)
            (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩ }

public theorem fullBcpInv_of_sparse {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (_hdm : s.core.dense_mode = 0#64)
    (hw : SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk) :
    FullBcpInv s.core := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  have hoom : (toFullHdr c s).oom = s.core.oom := rfl
  refine ⟨fun r hr hng => ?_, fun _ l hl => ?_⟩
  · exact hw.srch_ok r (hrefs ▸ hr)
      (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)
  · have hwp := hw.large_pairs_ok l (hcv.symm ▸ hl)
    rw [← watchLargePairs_eq_arena] at hwp
    refine ⟨by simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hwp.1,
      fun pr hmem => ?_⟩
    rw [watchLargePairs_eq_arena] at hwp
    have hmem' : pr ∈ Spec.Arena.arenaWatchLargePairs s.core.wstk (watchOff s.core.wvec l)
        (watchSize s.core.wvec l) := by
      rw [← watchLargePairs_eq_arena]
      simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
    have hpr := hwp.2 pr hmem'
    exact ⟨hcv.symm ▸ hpr.1, hrefs.symm ▸ hpr.2.1, fun ho hng =>
      hpr.2.2 (hoom.symm ▸ ho)
        (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩

public theorem watchLargePairs0_of_sparse {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c)
    (hp : SparseWatchLargePairs0 (toFullHdr c s) (toArrVals s)) :
    WatchLargePairs0 s.core := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  intro hdm l hl
  have hwp := hp hdm l (hcv.symm ▸ hl)
  dsimp only [toArrVals] at hwp
  rw [← watchLargePairs_eq_arena] at hwp
  refine ⟨by simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hwp.1,
    fun pr hmem => ?_⟩
  have hmem' : pr ∈ Spec.Arena.arenaWatchLargePairs s.core.wstk (watchOff s.core.wvec l)
      (watchSize s.core.wvec l) := by
    rw [← watchLargePairs_eq_arena]
    simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
  rw [watchLargePairs_eq_arena] at hwp
  have hpr := hwp.2 pr hmem'
  exact ⟨hcv.symm ▸ hpr.1, hrefs.symm ▸ hpr.2.1, fun _ hng =>
    hpr.2.2 rfl (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩

public theorem sparseWatchLargePairs0_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hp : WatchLargePairs0 s.core) :
    SparseWatchLargePairs0 (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  intro hdm l hl
  have hwp := hp hdm l (hcv ▸ hl)
  dsimp only [toArrVals]
  rw [← watchLargePairs_eq_arena]
  refine ⟨by simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hwp.1,
    fun pr hmem => ?_⟩
  have hmem' : pr ∈ Proof.Spec.watchLargePairs s.core.wstk (fullWatchOffCore s.core l)
      (fullWatchSizeCore s.core l) := by
    simpa only [watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using hmem
  have hpr := hwp.2 pr hmem'
  exact ⟨hcv ▸ hpr.1, hrefs ▸ hpr.2.1, fun _ hng =>
    hpr.2.2 rfl (by simpa only [fullArenaClauseGarbCore, fullArenaHdrCore] using hng)⟩

public theorem sparseWatchesInv_to_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (h : SparseWatchesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk) :
    Proof.Spec.ModeWatchesInv F_cur s.core :=
  sparseWatchSlicesInv_to_legacy hlen hdm h.toSlices

private theorem watchSliceOk_of_refs_eq {F_cur : List (List Nat)} {k k' : FullCoreState}
    {lit p rem : Nat} (hcv : k'.cur_vars = k.cur_vars) (hws : k'.wstk = k.wstk)
    (hrefs : fullArenaClauseRefsCore k' = fullArenaClauseRefsCore k)
    (h : Proof.Spec.WatchSliceOk F_cur k lit p rem) :
    Proof.Spec.WatchSliceOk F_cur k' lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin (hws.symm ▸ h1) h2 h3 (hcv.symm ▸ h4) h5 ih
  | large h1 h2 h3 h4 h5 _ ih =>
    exact .large (hws.symm ▸ h1) (hws.symm ▸ h2) h3 h4 (hrefs.symm ▸ h5) ih

/-! ## 3. Witness & Conflict Bridges (`of_legacy`, `congr_vals`, `to_legacy`) -/

public theorem learnOtfsCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (hnd : FullArenaVarsNodup s) (hw : FullOtfsWitnessInv c F0 F_cur s.core) :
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

public theorem learnSparseCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (hnd : FullArenaVarsNodup s) (hw : FullWitnessInv c F0 F_cur s.core) :
    LearnSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  have hotfs : FullOtfsWitnessInv c F0 F_cur s.core :=
    { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena, watches := hw.watches, bcp_ok := hw.bcp_ok
      cur_level_le := hw.cur_level_le
      trail_lits_lt := hw.trail_lits_lt, trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain, vals_true_iff := hw.vals_true_iff
      vals_false_iff := hw.vals_false_iff, lvl_le := hw.lvl_le, dec_earliest := hw.dec_earliest
      levels_inhabited := hw.levels_inhabited, level0_sound := hw.level0_sound
      trail_pos_inv := hw.trail_pos_inv, level0_rsn_none := hw.level0_rsn_none
      frame_trail_lt := hw.frame_trail_lt, frame_trail_mono := hw.frame_trail_mono
      frame_trail_before_lt := hw.frame_trail_before_lt, frame_dec_lt := hw.frame_dec_lt
      reason_inv_below := fun i hi _ => hw.reason_inv i hi
      reason_lit_mem_below := fun i hi _ => hw.reason_lit_mem i hi }
  exact
    { toLearnOtfsCoreInvW := learnOtfsCoreInvW_of_legacy hlen hdm hnd hotfs
      reason_inv := fun idx hidx hne => by
        rw [hte] at hidx
        have hrs := hw.reason_inv idx hidx hne
        dsimp only [toArrVals] at hrs ⊢
        rw [hcv, hrefs]; exact hrs
      reason_lit_mem := fun idx hidx hne hlg => by
        rw [hte] at hidx
        exact hw.reason_lit_mem idx hidx hne hlg }

public theorem learnCutCoreInvW_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {s : FullState} (hlen : s.LengthsOk c) (hdm : s.core.dense_mode = 0#64)
    (hnd : FullArenaVarsNodup s) (hw : FullWitnessCutInv c F0 F_cur cut s.core) :
    LearnCutCoreInvW F0 F_cur cut (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  exact
    { toLearnOtfsCoreInvW := learnOtfsCoreInvW_of_legacy hlen hdm hnd hw.toFullOtfsWitnessInv
      cut_le := hte.symm ▸ hw.cut_le
      reason_inv_cut := fun idx hidx hne => by
        have hrs := hw.reason_inv_cut idx hidx hne
        dsimp only [toArrVals] at hrs ⊢
        rw [hcv, hrefs]; exact hrs
      reason_lit_mem_cut := hw.reason_lit_mem_cut }

public theorem learnConflictOkCut_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {cut : Nat}
    {s : FullState} (hlen : s.LengthsOk c) (hcl_le : s.core.cur_level ≤ s.core.trail_end)
    (hcf : FullConflictOkCut F_cur cut s) :
    LearnConflictOkCut F_cur cut (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl := hdr_cur_level_toNat hlen hcl_le
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal
  refine ⟨?_, ?_⟩
  · rcases hcf.1 with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, hcv.symm ▸ h2, hcv.symm ▸ h3, h4, h5, h6⟩
    · exact Or.inr ⟨h1, hrefs.symm ▸ h2, h3, h4⟩
  · have h2 := hcf.2
    dsimp only [toFullHdr, toArrVals] at hcl ⊢
    rw [hcl]; exact h2

public theorem learnOtfsCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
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

public theorem learnCutCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : LearnCutCoreInvW F0 F_cur cut h vs₁) : LearnCutCoreInvW F0 F_cur cut h vs₂ :=
  { toLearnOtfsCoreInvW :=
      learnOtfsCoreInvW_congr_vals hva hlv hrs htr htp hft hwv har hws hw.toLearnOtfsCoreInvW
    cut_le := hw.cut_le
    reason_inv_cut := htr.symm ▸ hrs.symm ▸ hlv.symm ▸ har.symm ▸ hw.reason_inv_cut
    reason_lit_mem_cut := htr.symm ▸ hrs.symm ▸ har.symm ▸ hw.reason_lit_mem_cut }

public theorem learnSparseCoreInvW_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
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

public theorem learnConflictOkCut_congr_vals {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (htr : vs₂.trail = vs₁.trail) (har : vs₂.arena = vs₁.arena)
    (hcf : LearnConflictOkCut F_cur cut h vs₁) : LearnConflictOkCut F_cur cut h vs₂ := by
  unfold LearnConflictOkCut LearnConflictOkW at hcf ⊢
  rw [hva, hlv, htr, har]
  exact hcf

public theorem fullOtfsWitnessInv_of_learn {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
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
      bcp_ok := fullBcpInv_of_sparse hlen' hw.dense_zero
        (by rw [show s'.core.arena = (toArrVals s').arena from rfl,
                show s'.core.wvec = (toArrVals s').watch_vec from rfl,
                show s'.core.wstk = (toArrVals s').watch_stk from rfl]; exact hw.watches)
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

public theorem fullWitnessCutInv_of_learn {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec)
    (hw : LearnCutCoreInvW F0 F_cur cut (toFullHdr c s') (toArrVals s')) :
    FullWitnessCutInv c F0 F_cur cut s'.core := by
  obtain ⟨hcv, hal, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  exact
    { toFullOtfsWitnessInv := fullOtfsWitnessInv_of_learn hlen' hcl' hfd' hw.toLearnOtfsCoreInvW
      cut_le := hte ▸ hw.cut_le
      reason_inv_cut := fun idx hidx hne => by
        have hrs := hw.reason_inv_cut idx hidx hne
        dsimp only [toArrVals] at hrs
        rw [hcv, hrefs] at hrs; exact hrs
      reason_lit_mem_cut := hw.reason_lit_mem_cut }

public theorem fullWitnessInv_of_learnSparse {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s' : FullState} (hlen' : s'.LengthsOk c)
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

public theorem fullConflictOkCut_of_learn {c : FullCfg} {F_cur : List (List Nat)} {cut : Nat}
    {s' : FullState} (hlen' : s'.LengthsOk c)
    (hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level)
    (hcf : LearnConflictOkCut F_cur cut (toFullHdr c s') (toArrVals s')) :
    FullConflictOkCut F_cur cut s' := by
  obtain ⟨hcv, hal, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s' hlen'
  have hrefs := arenaClauseRefs_eq_legacy (h := toFullHdr c s') hal
  refine ⟨?_, ?_⟩
  · rcases hcf.1 with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, hcv ▸ h2, hcv ▸ h3, h4, h5, h6⟩
    · exact Or.inr ⟨h1,
        by change _ ∈ fullArenaClauseRefsCore s'.core; rw [← hrefs]; exact h2, h3, h4⟩
  · have h2 := hcf.2
    dsimp only [toFullHdr, toArrVals] at hcl' h2 ⊢
    rwa [hcl'] at h2

/-! ## 4. Array-Patch Reconstructors & Generic `ArrSet` Close Helpers -/

@[expose] public def zeroNatScalars (s : FullState) : FullState :=
  { s with
    core := { s.core with cur_level := 0 }
    scratch := { s.scratch with extend_len := 0 } }

@[expose] public def patchOneLit (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, flags := vs'.flags, lvl := vs'.level, rsns := vs'.reason
        trl := vs'.trail, trail_pos := vs'.trail_pos, frame_trail := vs'.frame_trail
        wvec := vs'.watch_vec, arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, heap := vs'.heap, pos := vs'.pos
        q_stamp := vs'.q_stamp, wsort := vs'.wsort, score := vs'.score } }

@[expose] public def patchLearnClause (s : FullState) (vs' : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs'.values, lit_mark := vs'.lit_mark, flags := vs'.flags, lvl := vs'.level
        rsns := vs'.reason, trl := vs'.trail, trail_pos := vs'.trail_pos
        tmp := vs'.tmp_lits, frame_trail := vs'.frame_trail, frame_dec := vs'.frame_dec
        wvec := vs'.watch_vec, arena := vs'.arena, wstk := vs'.watch_stk }
    scratch :=
      { s.scratch with
        phases := vs'.phases, phases_target := vs'.phases_target
        phases_best := vs'.phases_best, walk_best := vs'.walk_best, heap := vs'.heap
        pos := vs'.pos, q_prev := vs'.q_prev, q_next := vs'.q_next, q_stamp := vs'.q_stamp
        wsort := vs'.wsort, work_stk1 := vs'.work_stk1, work_stk2 := vs'.work_stk2
        score := vs'.score, last_learned := vs'.last_learned, delayed := vs'.delayed
        red_refs := vs'.red_refs, extend_stk := vs'.extend_stk
        scratch_buf := vs'.scratch_buf } }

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

public theorem oneLitLengthsOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    OneLitLengthsOk (toFullHdr c s) (toArrVals s) := by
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
      score_len := hmv.symm ▸ hlen.scratch_ok.score_len }

public theorem learnClauseLengthsOk_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext_le : s.scratch.extend_len ≤ c.extend_cap) :
    LearnClauseLengthsOk (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec, hcmv, hbva⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, hwl, hte, hpr, htl, _⟩ := hdr_cur_toNat_eqs c s hlen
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
      tmp_lits_len := hmv.symm ▸ hlen.core_ok.tmp_len_arr }

/-! ## 5. All `4/4` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_determine_new_level` (header-only read-only entailment). -/
public theorem detNewLevel_legacy_le :
    Proof.Learn.Spec.detNewLevelSpec.Le Spec.Learn.detNewLevelSpec := by
  rintro ⟨hp, jump, ⟨⟩⟩ m Q X ⟨c, s, _, R, rfl, hlen, hcl_lt, hm, hQ⟩
  have hm_hdr : (Eq ((toFullHdr c s).At c.hdr) ⋆ (FullArrs c s ⋆ R)) m := by
    rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm
  refine ⟨toFullHdr c s, FullArrs c s ⋆ R, hm_hdr, ?_⟩
  have hcl_nat : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
    dsimp only [toFullHdr]; exact ofNat64_toNat_of_lt hcl_lt
  refine hQ (detNewLevel (toFullHdr c s).cur_level (toFullHdr c s).chrono_levels jump, ())
    s m hlen ⟨rfl, ?_, ?_⟩ hm
  · intro h0
    have hbv : (toFullHdr c s).cur_level = 0#64 := BitVec.eq_of_toNat_eq (by rw [hcl_nat, h0]; rfl)
    rw [hbv, detNewLevel_zero]
  · intro hpos hlt
    rw [← hcl_nat]
    exact detNewLevel_bounds (hcl_nat.symm ▸ hpos) (hcl_nat.symm ▸ hlt)

/-- `1`: `kissat_one_literal_on_conflict_level` (`18`-array `ArrSet` entailment). -/
public theorem oneLitConfl_legacy_le :
    Proof.Learn.Spec.oneLitConflSpec.Le Spec.Learn.oneLitConflSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨F0, F_cur, cut⟩, R, rfl, _, ⟨hcutInv, hwl, hconfl⟩, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hcutInv
  obtain ⟨hmv, hac, hwc, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, hal_s, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  rw [fullMem_carve_arrSet c s oneLitArrays oneLitArrays_nodup] at hm
  refine ⟨F0, F_cur, cut, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ oneLitArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    oneLitLengthsOk_of_legacy hlen,
    learnCutCoreInvW_of_legacy hlen hdm hnd hw0,
    sparseWatchLargePairs0_of_legacy hlen hwl,
    learnConflictOkCut_of_legacy hlen hw0.cur_level_le hconfl,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hpst hm'
  let s0 := patchOneLit s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ oneLitArrays, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ oneLitArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hpst.cfg_eq
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap
  unfold dimacsBound at hmx har hwcl
  have hal_lt : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
  have hwl_lt : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
  have hte_lt : s.core.trail_end < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  have hpr_lt : s.core.propagated < 2 ^ 64 := by have := hlen.core_ok.propagated_le; omega
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by have := hw0.cur_level_le; omega
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', s0, patchOneLit, withHdr_core_cur_vars, hpst.cur_vars_eq]
    dsimp only [toFullHdr]; simp
  have htl' : s'.core.tmp_len = s.core.tmp_len := by
    simp only [s', s0, patchOneLit, withHdr_core_tmp_len, hpst.tmp_len_eq]
    dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', s0, patchOneLit, withHdr_core_min_clr_len, hpst.min_clr_len_eq]
    dsimp only [toFullHdr]; simp
  have hel' : s'.scratch.extend_len = s.scratch.extend_len := by
    simp only [s', s0, patchOneLit, withHdr_scratch_extend_len, hpst.extend_len_eq]
    dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', s0, patchOneLit, withHdr_core_arena_len]; exact keep_nat_eq hal_lt h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', s0, patchOneLit, withHdr_core_wlen]; exact keep_nat_eq hwl_lt h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', s0, patchOneLit, withHdr_core_trail_end]; exact keep_nat_eq hte_lt h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', s0, patchOneLit, withHdr_core_propagated]; exact keep_nat_eq hpr_lt h'.propagated
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    simp only [s', s0, patchOneLit, withHdr_core_cur_level]; exact keep_nat_eq hcl_lt h'.cur_level
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars :=
    congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap :=
    congrArg FullHdrCfg.arena_cap hpst.cfg_eq
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap :=
    congrArg FullHdrCfg.wcap hpst.cfg_eq
  have hmv' : h'.max_vars.toNat = c.max_vars := by rw [hmv_eq]; exact hmv
  have hac' : h'.arena_cap.toNat = c.arena_cap := by rw [hac_eq]; exact hac
  have hwc' : h'.wcap.toNat = c.wcap := by rw [hwc_eq]; exact hwc
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen
      (fun a => by
        cases a <;> first
          | rfl
          | exact (hpst.lengths.values_len.trans (by rw [hmv'])).trans hlen.core_ok.vals_len.symm
          | exact (hpst.lengths.flags_len.trans (by rw [hmv'])).trans hlen.core_ok.flags_len.symm
          | exact (hpst.lengths.level_len.trans (by rw [hmv'])).trans hlen.core_ok.lvl_len.symm
          | exact (hpst.lengths.reason_len.trans (by rw [hmv'])).trans hlen.core_ok.rsns_len.symm
          | exact (hpst.lengths.trail_len.trans (by rw [hmv'])).trans hlen.core_ok.trl_len.symm
          | exact (hpst.lengths.trail_pos_len.trans (by rw [hmv'])).trans
              hlen.core_ok.trail_pos_len.symm
          | exact (hpst.lengths.frame_trail_len.trans (by rw [hmv'])).trans
              hlen.core_ok.frame_trail_len.symm
          | exact (hpst.lengths.watch_vec_len.trans (by rw [hmv'])).trans
              hlen.core_ok.wvec_len.symm
          | exact (hpst.lengths.arena_len_arr.trans (by rw [hac'])).trans
              hlen.core_ok.arena_len_arr.symm
          | exact (hpst.lengths.watch_stk_len.trans (by rw [hwc'])).trans
              hlen.core_ok.wstk_len_arr.symm
          | exact (hpst.lengths.phases_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_len.symm
          | exact (hpst.lengths.phases_target_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_target_len.symm
          | exact (hpst.lengths.phases_best_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.phases_best_len.symm
          | exact (hpst.lengths.heap_len_arr.trans (by rw [hmv'])).trans
              hlen.scratch_ok.heap_len_arr.symm
          | exact (hpst.lengths.pos_len.trans (by rw [hmv'])).trans hlen.scratch_ok.pos_len.symm
          | exact (hpst.lengths.q_stamp_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.q_stamp_len.symm
          | exact (hpst.lengths.wsort_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.wsort_len.symm
          | exact (hpst.lengths.score_len.trans (by rw [hmv'])).trans
              hlen.scratch_ok.score_len.symm)
      (by rw [hcv']; exact Nat.le_refl _)
      (by rw [hcv']; exact hlen.core_ok.cur_vars_le)
      (by rw [hal', ← hac']; exact hpst.lengths.arena_len_le)
      (by rw [hwl', ← hwc']; exact hpst.lengths.wlen_le)
      (by rw [hte', hcv', ← hcv_s, ← hpst.cur_vars_eq]; exact hpst.lengths.trail_end_le)
      (by rw [hpr', hte']; exact hpst.lengths.propagated_le)
      (by rw [htl']; exact hlen.core_ok.tmp_len_le)
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr, hcl']
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    intro L h1 hL
    rw [hhdr] at hL ⊢
    rw [hpst.cur_vars_eq, hcv_s]
    exact hw0.frame_dec_lt L h1 (Nat.le_trans hL (hcl_s ▸ hpst.cur_level_le))
  have hrefs_eq : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy (h := toFullHdr c s') (hhdr.symm ▸ hal').symm,
      ← arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal_s, hhdr]
    have har' : s'.core.arena = vs'.arena := rfl
    rw [har']; exact hpst.arena_refs_eq
  have hext' : FullExtScratchOk c s' :=
    ⟨fun i hi => by
      have h0 := hext_ok.1 i hi
      dsimp only at h0 ⊢
      change s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
      rwa [hrefs_eq],
     hel'.symm ▸ hext_ok.2⟩
  have hlm' : FullLitMarksClear c s' := hlm
  have hcongr_otfs : ∀ hw : LearnOtfsCoreInvW F0 F_cur h' vs',
      LearnOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := fun hw => by
    rw [hhdr]
    exact learnOtfsCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw
  refine hQ (r, ()) s' m' hlen'
    { ret_cases := hpst.ret_cases
      cur_vars_eq := hcv'
      fuel_eq := hpst.fuel_eq
      work_stk2_eq := rfl
      on_20 := fun hr => by
        obtain ⟨huns, ho, hdm'⟩ := hpst.on_20 hr
        have ho' := hcongr_otfs ho
        exact ⟨huns,
          ⟨hlen', fullOtfsWitnessInv_of_learn hlen' hcl_hdr' hfd' ho', hlm',
           arenaVarsNodup_to_legacy hlen' ho'.arena_nodup, hext', ho'.dense_zero⟩,
          by rw [hcl', ← hcl_s]; exact hpst.cur_level_le, hdm'⟩
      on_1 := fun hr => by
        obtain ⟨hsp, hlt⟩ := hpst.on_1 hr
        have hsp' : LearnSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
          rw [hhdr]
          exact learnSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
            (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
            (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
            (hin .watch_stk (by decide)) hsp
        exact ⟨⟨hlen', fullWitnessInv_of_learnSparse hlen' hcl_hdr' hfd' hsp', hlm',
          arenaVarsNodup_to_legacy hlen' hsp'.arena_nodup, hext', hsp'.dense_zero⟩,
          by rw [hcl', ← hcl_s]; exact hlt⟩
      on_2 := fun hr => by
        have ho' := hcongr_otfs (hpst.on_2 hr)
        exact ⟨hlen', fullOtfsWitnessInv_of_learn hlen' hcl_hdr' hfd' ho', hlm',
          arenaVarsNodup_to_legacy hlen' ho'.arena_nodup, hext', ho'.dense_zero⟩
      on_0 := fun hr => by
        obtain ⟨cut', hcut'le, hcw, hpos, hcf', hlp_fn⟩ := hpst.on_0 hr
        have hcw' : LearnCutCoreInvW F0 F_cur cut' (toFullHdr c s') (toArrVals s') := by
          rw [hhdr]
          exact learnCutCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
            (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
            (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
            (hin .watch_stk (by decide)) hcw
        have hcf'' : LearnConflictOkCut F_cur cut' (toFullHdr c s') (toArrVals s') := by
          rw [hhdr]
          exact learnConflictOkCut_congr_vals (hin .values (by decide)) (hin .level (by decide))
            (hin .trail (by decide)) (hin .arena (by decide)) hcf'
        have hlp' : SparseWatchLargePairs0 (toFullHdr c s') (toArrVals s') := by
          rw [hhdr]
          exact SparseWatchLargePairs0.congr rfl rfl rfl (hin .arena (by decide))
            (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
            (hlp_fn (sparseWatchLargePairs0_of_legacy hlen hwl))
        exact ⟨cut', hte'.symm ▸ hcut'le,
          ⟨hlen', fullWitnessCutInv_of_learn hlen' hcl_hdr' hfd' hcw', hlm',
           arenaVarsNodup_to_legacy hlen' hcw'.arena_nodup, hext', hcw'.dense_zero⟩,
          by rw [hcl']; exact hpos, by rw [hcl', ← hcl_s]; exact hpst.cur_level_le,
          fullConflictOkCut_of_learn hlen' hcl_hdr' hcf'',
          fun _ => watchLargePairs0_of_sparse hlen' hlp'⟩ }
    (close_fullMem_arrSet oneLitArrays_nodup hhdr hpst.cfg_eq hin hout hm')

/-- `2`: `kissat_eagerly_subsume_last_learned` (`7`-array explicit-atom entailment). -/
public theorem eagerSubsume_legacy_le :
    Proof.Learn.Spec.eagerSubsumeSpec.Le Spec.Learn.eagerSubsumeSpec := by
  rintro ⟨hp, new_ref, ⟨⟩⟩ m Q X ⟨c, s, ⟨F0, F_cur⟩, R, rfl, _, ⟨hsp, htmp_lt, href_ok⟩, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hsp
  obtain ⟨hmv, hac, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv, hal, _, _, _, htl, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hpre : EagerSubsumePre (toFullHdr c s) new_ref s.core.lit_mark s.core.vals
      s.core.tmp s.core.arena s.scratch.last_learned s.core.lvl s.core.rsns :=
    { max_vars_lt := hmv.symm ▸ c.hmaxv
      arena_cap_lt := hac.symm ▸ c.harena
      cur_vars_le := by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact hlen.core_ok.arena_len_le
      tmp_len_le := by rw [htl, hmv]; exact hlen.core_ok.tmp_len_le
      lm_len := hmv.symm ▸ hlen.core_ok.lit_mark_len
      tmp_len_arr := hmv.symm ▸ hlen.core_ok.tmp_len_arr
      ar_len := hac.symm ▸ hlen.core_ok.arena_len_arr
      ll_len := hlen.scratch_ok.last_learned_len
      vals_len := hmv.symm ▸ hlen.core_ok.vals_len
      lvl_len := hmv.symm ▸ hlen.core_ok.lvl_len
      rsns_len := hmv.symm ▸ hlen.core_ok.rsns_len
      lm_zero := fun l hl => hlm.2 l (hmv ▸ hl)
      tmp_lits_lt := fun k hk => hmv.symm ▸ htmp_lt k (htl ▸ hk)
      arena_struct := Spec.Learn.ArenaClausesInv.toStruct (arenaClausesInv_of_legacy hlen hw0.arena)
      last_learned_wf := lastLearnedWf_of_legacy hlen hext_ok.1
      new_ref_ok := fun hlt => by
        rw [arenaClauseRefs_eq_legacy hal]; exact href_ok hlt }
  legacy_open [.lit_mark, .tmp, .arena, .last_learned, .vals, .lvl, .rsns] at hm
  refine ⟨toFullHdr c s, s.core.lit_mark, s.core.vals, s.core.tmp, s.core.arena,
    s.scratch.last_learned, s.core.lvl, s.core.rsns,
    hole c s [.lit_mark, .tmp, .arena, .last_learned, .vals, .lvl, .rsns] ⋆ R,
    hpre, ?_, ?_⟩
  · simp only [EagerSubsumeMem, sep_assoc] at hm ⊢
    exact hm
  intro ag' nr' es' ar' ll' m' h' hrel hll_len hll_wf hm'
  let s' : FullState :=
    { core := { s.core with arena := ar', arena_garbage := ag', num_redundant := nr' }
      scratch := { s.scratch with last_learned := ll', eager_sub_cnt := es' } }
  have hhdr_eq : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .arena_garbage rfl c s ag'
    have h2 := toFullHdr_setWord .num_redundant rfl c
      (HdrWordField.arena_garbage.set s ag') nr'
    have h3 := toFullHdr_setWord .eager_sub_cnt rfl c
      (HdrWordField.num_redundant.set (HdrWordField.arena_garbage.set s ag') nr') es'
    simpa only [FullHdr.setWord, HdrWordField.set, eagerSubsumeHdr, s', h'] using
      (h1 ▸ h2 ▸ h3).symm
  have hlen' : s'.LengthsOk c :=
    LengthsOk.of_set hlen
      (fun a => by
        cases a <;> first
          | exact hrel.ar_len
          | exact hll_len.trans hlen.scratch_ok.last_learned_len.symm
          | rfl)
  have hal' : (toFullHdr c s').arena_len.toNat = s'.core.arena_len := by
    rw [hhdr_eq]; exact hal
  have hrefs_leg : fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core := by
    rw [← arenaClauseRefs_eq_legacy hal', ← arenaClauseRefs_eq_legacy hal, hhdr_eq]
    exact hrel.refs_eq
  have hcv_h : h'.cur_vars = (toFullHdr c s).cur_vars := by
    simp only [h', eagerSubsumeHdr, FullHdr.set_arena_garbage, FullHdr.set_num_redundant,
      FullHdr.set_eager_sub_cnt]
  have hal_h : h'.arena_len = (toFullHdr c s).arena_len := by
    simp only [h', eagerSubsumeHdr, FullHdr.set_arena_garbage, FullHdr.set_num_redundant,
      FullHdr.set_eager_sub_cnt]
  have hre_h : arenaClauseRefs h' ar' = arenaClauseRefs (toFullHdr c s) ar' := by
    unfold arenaClauseRefs; rw [hal_h]
  have har_inv' : ArenaClausesInv F_cur (toFullHdr c s') s'.core.arena := by
    have har0 := hrel.preserve_arenaClausesInv (arenaClausesInv_of_legacy hlen hw0.arena)
    rw [hhdr_eq]
    exact ⟨hal_h.symm ▸ har0.len_ok,
      fun r hr => by rw [hre_h] at hr; rw [hal_h]; exact har0.refs_wf r hr,
      fun r hr => by rw [hre_h] at hr; rw [hal_h]; exact har0.shrk_term r hr,
      fun r hr => by rw [hre_h] at hr; rw [hcv_h]; exact har0.lits_lt r hr,
      fun r hr => by rw [hre_h] at hr; exact har0.entails r hr⟩
  have hnd' : FullArenaVarsNodup s' := by
    have hnd0 := hrel.preserve_arenaVarsNodup (arenaVarsNodup_of_legacy hlen hnd)
    refine arenaVarsNodup_to_legacy hlen' ?_
    rw [hhdr_eq]
    intro r hr hng; rw [hre_h] at hr; exact hnd0 r hr hng
  have hwat' : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    have hw := hw0.watches
    have hdm' : s'.core.dense_mode = 0#64 := hdm
    simp only [Proof.Spec.ModeWatchesInv, hdm, hdm', ↓reduceIte] at hw ⊢
    exact ⟨⟨hw.layout.bounds, hw.layout.pos_off, hw.layout.disjoint, hw.layout.no_sentinel⟩,
      fun l hl => watchSliceOk_of_refs_eq (k := s.core) (k' := s'.core)
        rfl rfl hrefs_leg (hw.slices l hl)⟩
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { hw0 with
      arena := arenaClausesInv_to_legacy hlen' har_inv'
      watches := hwat'
      bcp_ok :=
        { srch_ok := fun r hr hng => by
            have hr0 : r ∈ arenaClauseRefs (toFullHdr c s) s.core.arena := by
              rw [arenaClauseRefs_eq_legacy hal]; exact hrefs_leg ▸ hr
            have hng0 : arenaClauseGarb s.core.arena r = false :=
              hrel.garb_mono r hr0
                (by simpa only [arenaClauseGarb, arenaHdr, fullArenaClauseGarbCore,
                  fullArenaHdrCore] using hng)
            have hr_leg : r ∈ fullArenaClauseRefsCore s.core := hrefs_leg ▸ hr
            have hs0 := hw0.bcp_ok.srch_ok r hr_leg hng0
            have hsr := hrel.srch_eq r hr0
            have hsz := hrel.size_eq r hr0
            dsimp only [s', fullArenaClauseSizeCore] at hsr hsz ⊢
            unfold arenaClauseSize at hsz
            rw [hsr]; simpa [fullArenaClauseSizeCore, hsz] using hs0
          watch_ok := fun hdm_s' l hl => by
            obtain ⟨hnd0, hall0⟩ := hw0.bcp_ok.watch_ok (by simpa [s'] using hdm_s') l hl
            refine ⟨hnd0, fun pr hmem => ?_⟩
            obtain ⟨h1, h2, h3⟩ := hall0 pr hmem
            refine ⟨h1, hrefs_leg.symm ▸ h2, fun hoom hng => ?_⟩
            have hrm : pr.2.toNat ∈ arenaClauseRefs (toFullHdr c s) s.core.arena := by
              rw [arenaClauseRefs_eq_legacy hal]; exact h2
            have hng0 : fullArenaClauseGarbCore s.core pr.2.toNat = false :=
              hrel.garb_mono _ hrm
                (by simpa only [arenaClauseGarb, arenaHdr, fullArenaClauseGarbCore,
                  fullArenaHdrCore] using hng)
            have hsz3 : 3 ≤ arenaClauseSize s.core.arena pr.2.toNat :=
              (arenaClausesInv_of_legacy hlen hw0.arena |>.refs_wf _ hrm).2.1
            have hsz3' : 3 ≤ arenaClauseSize ar' pr.2.toNat := (hrel.size_eq _ hrm).symm ▸ hsz3
            have hbd0 : pr.2.toNat + 3 + arenaClauseSize s.core.arena pr.2.toNat ≤
                s.core.arena.length := by
              have hwf0 := (arenaClausesInv_of_legacy hlen hw0.arena |>.refs_wf _ hrm)
              have := hwf0.2.2.1; have := hwf0.2.2.2.1
              have := hlen.core_ok.arena_len_le; have := hlen.core_ok.arena_len_arr
              change (toFullHdr c s).arena_len.toNat = s.core.arena_len at hal
              omega
            have hbd' : pr.2.toNat + 3 + arenaClauseSize ar' pr.2.toNat ≤ ar'.length := by
              rw [hrel.size_eq _ hrm, hrel.ar_len]; exact hbd0
            have hle := hrel.lits_eq _ hrm
            have hl3 : ar'[pr.2.toNat + 3]? = s.core.arena[pr.2.toNat + 3]? := by
              have h3' : (arenaClauseLits ar' pr.2.toNat)[0]? =
                  (arenaClauseLits s.core.arena pr.2.toNat)[0]? := by rw [hle]
              unfold arenaClauseLits at h3'
              rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
                List.getElem?_drop, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
                List.getElem?_drop, List.getElem?_eq_getElem (by omega),
                List.getElem?_eq_getElem (by omega)] at h3'
              simp only [Option.map_some, Option.some.injEq] at h3'
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
              exact congrArg some (BitVec.eq_of_toNat_eq h3')
            have hl4 : ar'[pr.2.toNat + 4]? = s.core.arena[pr.2.toNat + 4]? := by
              have h4' : (arenaClauseLits ar' pr.2.toNat)[1]? =
                  (arenaClauseLits s.core.arena pr.2.toNat)[1]? := by rw [hle]
              unfold arenaClauseLits at h4'
              rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
                List.getElem?_drop, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega),
                List.getElem?_drop, List.getElem?_eq_getElem (by omega),
                List.getElem?_eq_getElem (by omega)] at h4'
              simp only [Option.map_some, Option.some.injEq] at h4'
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
              exact congrArg some (BitVec.eq_of_toNat_eq h4')
            dsimp only [s'] at hoom ⊢; rw [hl3, hl4]; exact h3 hoom hng0 }
      reason_inv := fun idx hidx hne => by
        have hrs := hw0.reason_inv idx hidx hne
        dsimp only [s'] at hrs ⊢
        by_cases hb : (s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
        · rw [ite_eq_left hb] at hrs ⊢; exact hrs
        · rw [ite_eq_right hb] at hrs ⊢
          have hlg : (s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 := Classical.byContradiction hb
          let p := (s.core.trl[idx]?.getD 0#32).toNat
          let rsn := s.core.rsns[p / 2]?.getD 0xFFFFFFFF#32
          have hrm : rsn.toNat ∈ arenaClauseRefs (toFullHdr c s) s.core.arena := by
            rw [arenaClauseRefs_eq_legacy hal]; exact hrs.1
          have hp_lt : p < 2 * (toFullHdr c s).cur_vars.toNat := by
            rw [hcv]; exact hw0.trail_lits_lt idx hidx
          have hp_val : s.core.vals[p]?.getD 0#8 = 1#8 :=
            (hw0.vals_true_iff p (hw0.trail_lits_lt idx hidx)).mpr ⟨idx, hidx, rfl⟩
          have hp_lvl : 0 < (s.core.lvl[p / 2]?.getD 0#32).toNat :=
            Nat.pos_of_ne_zero fun h0 => hne (hw0.level0_rsn_none idx hidx h0)
          have hp_mem : p ∈ arenaClauseLits s.core.arena rsn.toNat :=
            hw0.reason_lit_mem idx hidx hne hlg
          have hlive : arenaClauseGarb ar' rsn.toNat = false :=
            hrel.active_rsn_live rsn.toNat hrm hrs.2.1 ⟨p, hp_mem, hp_lt, hp_val, hp_lvl, rfl⟩
          refine ⟨hrefs_leg.symm ▸ hrs.1, hlive, fun q hq => ?_⟩
          change q ∈ arenaClauseLits ar' rsn.toNat at hq
          rw [hrel.lits_eq rsn.toNat hrm] at hq
          exact hrs.2.2 q hq
      reason_lit_mem := fun idx hidx hne hlg => by
        have hrs := hw0.reason_inv idx hidx hne
        dsimp only at hrs hlg
        have hb : ¬ (s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 := fun h => absurd hlg h
        rw [ite_eq_right hb] at hrs
        have hrm : (s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat ∈ arenaClauseRefs (toFullHdr c s) s.core.arena := by
          rw [arenaClauseRefs_eq_legacy hal]; exact hrs.1
        change (s.core.trl[idx]?.getD 0#32).toNat ∈ arenaClauseLits ar' _
        rw [hrel.lits_eq _ hrm]
        exact hw0.reason_lit_mem idx hidx hne hlg }
  have hll_leg : FullLastLearnedWf s' := lastLearnedWf_to_legacy hlen' (hhdr_eq.symm ▸ hll_wf)
  have hsp' : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', hw', hlm, hnd', ⟨hll_leg, hext_ok.2⟩, hdm⟩
  refine hQ () s' m' hlen' ⟨rfl, hsp', rfl, rfl⟩ ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.lit_mark, .tmp, .arena, .last_learned, .vals, .lvl, .rsns] (s := s') at hm'

/-- `3`: `kissat_learn_clause` (`31`-array `ArrSet` + M6 entailment). -/
public theorem learnClause_legacy_le :
    Proof.Learn.Spec.learnClauseSpec.Le Spec.Learn.learnClauseSpec := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X
    ⟨c, ext, s, ⟨F0, F_cur⟩, R, rfl, hcfg, hext, _, hpre_leg, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hpre_leg.otfs_inv
  obtain ⟨hmv, hac, hwc, hdc, hsc, hrc, hec, _, _⟩ := hdr_cap_toNat_eqs c s
  obtain ⟨hcv_s, _, _, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  have htl_s := (hdr_cur_toNat_eqs c s hlen).2.2.2.2.2.1
  rw [fullM6HdrMem_eq_hdr,
    fullArrs_carve_arrSet c s learnClauseArrays learnClauseArrays_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hotfs : LearnClauseOtfsInvW F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) :=
    { m6 := m6Geom_of_legacy hcfg hext
      lengths := learnClauseLengthsOk_of_legacy hlen hext_ok.2
      core := learnOtfsCoreInvW_of_legacy hlen hdm hnd hw0
      last_learned := lastLearnedWf_of_legacy hlen hext_ok.1
      frame_dec_ok := fun L h1 hL => by
        rw [hcv_s]; exact hw0.frame_dec_lt L h1 (hcl_s ▸ hL)
      lit_mark_zero := fun l hl => hlm.2 l (hmv ▸ hl) }
  have hpre : LearnClausePre F0 F_cur c.hdr (toFullHdr c s) ext (toArrVals s) :=
    { otfs_inv := hotfs
      level_pos := hcl_s.symm ▸ hpre_leg.level_pos
      tmp_len_bounds := by rw [htl_s, hcv_s]; exact hpre_leg.tmp_len_bounds
      vars_nodup := by rw [htl_s]; exact hpre_leg.vars_nodup
      lits_falsified := fun k hk => by
        rw [hcv_s]; exact hpre_leg.lits_falsified k (htl_s ▸ hk)
      tail_levels := fun k h1 hk => by
        rw [hcl_s]; exact hpre_leg.tail_levels k h1 (htl_s ▸ hk)
      entails := by rw [htl_s]; exact hpre_leg.entails }
  refine ⟨F0, F_cur, toFullHdr c s, ext, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ learnClauseArrays)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hpre, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' ext' vs' m' hpst hm'
  let s0 := patchLearnClause s vs'
  let s' := s0.withHdr h'
  have hin : ∀ a ∈ learnClauseArrays, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ learnClauseArrays, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hpst.cfg_eq
  have hsp_w := hpst.sparseInvW
  have hl' := hsp_w.lengths
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap; have hecl := c.hext
  unfold dimacsBound at hmx har hwcl hecl
  have hal_lt : s.core.arena_len < 2 ^ 64 := by have := hlen.core_ok.arena_len_le; omega
  have hwl_lt : s.core.wlen < 2 ^ 64 := by have := hlen.core_ok.wlen_le; omega
  have hte_lt : s.core.trail_end < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  have hpr_lt : s.core.propagated < 2 ^ 64 := by have := hlen.core_ok.propagated_le; omega
  have htl_lt : s.core.tmp_len < 2 ^ 64 := by have := hlen.core_ok.tmp_len_le; omega
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by have := hw0.cur_level_le; omega
  have hel_lt : s.scratch.extend_len < 2 ^ 64 := by have := hext_ok.2; omega
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    simp only [s', s0, patchLearnClause, withHdr_core_cur_vars, hpst.cur_vars_eq]
    dsimp only [toFullHdr]; simp
  have hmc' : s'.core.min_clr_len = s.core.min_clr_len := by
    simp only [s', s0, patchLearnClause, withHdr_core_min_clr_len, hpst.min_clr_len_eq]
    dsimp only [toFullHdr]; simp
  have hal' : s'.core.arena_len = h'.arena_len.toNat := by
    simp only [s', s0, patchLearnClause, withHdr_core_arena_len]
    exact keep_nat_eq hal_lt h'.arena_len
  have hwl' : s'.core.wlen = h'.wlen.toNat := by
    simp only [s', s0, patchLearnClause, withHdr_core_wlen]; exact keep_nat_eq hwl_lt h'.wlen
  have hte' : s'.core.trail_end = h'.trail_end.toNat := by
    simp only [s', s0, patchLearnClause, withHdr_core_trail_end]
    exact keep_nat_eq hte_lt h'.trail_end
  have hpr' : s'.core.propagated = h'.propagated.toNat := by
    simp only [s', s0, patchLearnClause, withHdr_core_propagated]
    exact keep_nat_eq hpr_lt h'.propagated
  have htl' : s'.core.tmp_len = h'.tmp_len.toNat := by
    simp only [s', s0, patchLearnClause, withHdr_core_tmp_len]; exact keep_nat_eq htl_lt h'.tmp_len
  have hcl' : s'.core.cur_level = h'.cur_level.toNat := by
    simp only [s', s0, patchLearnClause, withHdr_core_cur_level]
    exact keep_nat_eq hcl_lt h'.cur_level
  have hel' : s'.scratch.extend_len = h'.extend_len.toNat := by
    simp only [s', s0, patchLearnClause, withHdr_scratch_extend_len]
    exact keep_nat_eq hel_lt h'.extend_len
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars :=
    congrArg FullHdrCfg.max_vars hpst.cfg_eq
  have hac_eq : h'.arena_cap = (toFullHdr c s).arena_cap :=
    congrArg FullHdrCfg.arena_cap hpst.cfg_eq
  have hwc_eq : h'.wcap = (toFullHdr c s).wcap :=
    congrArg FullHdrCfg.wcap hpst.cfg_eq
  have hmv' : h'.max_vars.toNat = c.max_vars := by rw [hmv_eq]; exact hmv
  have hac' : h'.arena_cap.toNat = c.arena_cap := by rw [hac_eq]; exact hac
  have hwc' : h'.wcap.toNat = c.wcap := by rw [hwc_eq]; exact hwc
  have hdc_eq : h'.delayed_cap = (toFullHdr c s).delayed_cap :=
    congrArg FullHdrCfg.delayed_cap hpst.cfg_eq
  have hsc_eq : h'.scratch_cap = (toFullHdr c s).scratch_cap :=
    congrArg FullHdrCfg.scratch_cap hpst.cfg_eq
  have hrc_eq : h'.red_cap = (toFullHdr c s).red_cap :=
    congrArg FullHdrCfg.red_cap hpst.cfg_eq
  have hec_eq : h'.extend_cap = (toFullHdr c s).extend_cap :=
    congrArg FullHdrCfg.extend_cap hpst.cfg_eq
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
          | exact (hl'.flags_len.trans (by rw [hmv'])).trans hlen.core_ok.flags_len.symm
          | exact (hl'.level_len.trans (by rw [hmv'])).trans hlen.core_ok.lvl_len.symm
          | exact (hl'.reason_len.trans (by rw [hmv'])).trans hlen.core_ok.rsns_len.symm
          | exact (hl'.trail_len.trans (by rw [hmv'])).trans hlen.core_ok.trl_len.symm
          | exact (hl'.trail_pos_len.trans (by rw [hmv'])).trans hlen.core_ok.trail_pos_len.symm
          | exact (hl'.tmp_lits_len.trans (by rw [hmv'])).trans hlen.core_ok.tmp_len_arr.symm
          | exact (hl'.frame_trail_len.trans (by rw [hmv'])).trans
              hlen.core_ok.frame_trail_len.symm
          | exact (hl'.frame_dec_len.trans (by rw [hmv'])).trans hlen.core_ok.frame_dec_len.symm
          | exact (hl'.watch_vec_len.trans (by rw [hmv'])).trans hlen.core_ok.wvec_len.symm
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
      (by rw [hmc']; exact hlen.core_ok.min_clr_len_le)
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr, hcl']
  have hsp_core' : LearnSparseCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact learnSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) (Spec.Learn.ReduceSparseCoreInvW.toLearnSparse hsp_w.core)
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr]; exact hsp_w.frame_dec_ok
  have hll' : FullLastLearnedWf s' := by
    refine lastLearnedWf_to_legacy hlen' ?_
    rw [hhdr]; exact hsp_w.core.last_learned
  have hsp_leg : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', fullWitnessInv_of_learnSparse hlen' hcl_hdr' hfd' hsp_core',
     ⟨hlm.1, fun l hl => hsp_w.lit_mark_zero l (hmv'.symm ▸ hl)⟩,
     arenaVarsNodup_to_legacy hlen' hsp_core'.arena_nodup,
     ⟨hll', by rw [hel', ← hec']; exact hl'.extend_len_le⟩, hsp_core'.dense_zero⟩
  refine hQ (r, ()) ext' s' m' (m6HdrExtOk_of_m6Geom hsp_w.m6) trivial hlen'
    { ret_cases := hpst.ret_cases
      cur_vars_eq := hcv'
      fuel_le := hpst.fuel_le
      probing_eq := hpst.probing_eq
      min_clr_len_eq := hmc'
      work_stk1_eq := hpst.work_stk1_eq
      work_stk2_eq := hpst.work_stk2_eq
      on_20 := fun hr =>
        ⟨(hpst.on_20 hr).1, hsp_leg, by rw [hcl', ← hcl_s]; exact (hpst.on_20 hr).2.2⟩
      on_0 := fun _ => hsp_leg
      on_1 := fun hr =>
        ⟨hsp_leg, by rw [hcl', ← hcl_s]; exact (hpst.on_1 hr).2⟩ }
    (close_fullM6HdrMem_arrSet learnClauseArrays_nodup hhdr hpst.cfg_eq hin hout hm')

/-- Row-wise refinement across all `4` rows of `Proof.Learn.Spec.specs` vs `Spec.Learn.specs`. -/
public theorem learn_specRowsLe :
    SpecRowsLe Proof.Learn.Spec.specs Spec.Learn.specs :=
  .cons (SpecEntryLe.of_same detNewLevel_legacy_le) <|
  .cons (SpecEntryLe.of_same oneLitConfl_legacy_le) <|
  .cons (SpecEntryLe.of_same eagerSubsume_legacy_le) <|
  .cons (SpecEntryLe.of_same learnClause_legacy_le) .nil

end LeanQbe.T.Examples.Kissat.Proof.Learn
