/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Learn.Spec
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitCtx
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Learn.Shim
import LeanQbe.T.Logic.MemLemmas

/-!
# Stage-2a Legacy Bridge & Callee Adapters for `kissat_one_literal_on_conflict_level`

Bridges legacy `FullMem` contracts (`Proof.Learn.Spec`, `Proof.Backtrack.Spec`, `Proof.Watch.Spec`)
to the framed FrameCalc WP proof `Proofs.Learn.kissat_one_literal_on_conflict_level_wp_framed`
via `oneLitExtraFrame c s_init`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Learn

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Learn
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Extra-Array Frame & `FullMem` Open / Reconstruct -/

private def oneLitExtraTags : List ArrayFieldTag :=
  ArrayFieldTag.all.filter (· ∉ oneLitArrays)

/-- Non-`oneLitArrays` arrays + `c.pad` + preserved scalar/frame-dec invariants from `s_init`. -/
public def oneLitExtraFrame (c : FullCfg) (s_init : FullState)
    (hp : BitVec 64) (h : FullHdr) : Mem 64 → Prop :=
  fun m =>
    hp = c.hdr ∧
    (toFullHdr c s_init).CfgEq h ∧
    s_init.LengthsOk c ∧
    s_init.core.cur_vars = h.cur_vars.toNat ∧
    s_init.core.tmp_len = h.tmp_len.toNat ∧
    s_init.core.min_clr_len = h.min_clr_len.toNat ∧
    FrameDecOk h s_init.core.frame_dec ∧
    (ArrSet h oneLitExtraTags (toArrVals s_init) ⋆ c.pad) m

public theorem oneLitExtraFrame_inv (c : FullCfg) (s_init : FullState) :
    ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ →
      oneLitExtraFrame c s_init hp h₁ = oneLitExtraFrame c s_init hp h₂ := by
  intro hp h₁ h₂ ⟨hcfg, hcv, htl, hmcl, hcl⟩
  funext m
  apply propext
  constructor
  · rintro ⟨rfl, hc0, hl0, hcv0, htl0, hmcl0, hfd0, hm⟩
    exact ⟨rfl, FullHdr.CfgEq.trans hc0 hcfg, hl0, hcv ▸ hcv0, htl ▸ htl0, hmcl ▸ hmcl0,
      fun L h1 hL => by rw [hcv]; exact hfd0 L h1 (hcl ▸ hL),
      by rwa [← ArrSet.congr_hdr hcfg]⟩
  · rintro ⟨rfl, hc0, hl0, hcv0, htl0, hmcl0, hfd0, hm⟩
    exact ⟨rfl, FullHdr.CfgEq.trans hc0 hcfg.symm, hl0, hcv.symm ▸ hcv0, htl.symm ▸ htl0,
      hmcl.symm ▸ hmcl0,
      fun L h1 hL => by rw [← hcv]; exact hfd0 L h1 (hcl.symm ▸ hL),
      by rwa [ArrSet.congr_hdr hcfg]⟩

private theorem open_oneLit {c : FullCfg} {s_init s : FullState} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen_init : s_init.LengthsOk c) (hhdr : toFullHdr c s = h)
    (hcv : s_init.core.cur_vars = h.cur_vars.toNat)
    (htl : s_init.core.tmp_len = h.tmp_len.toNat)
    (hmcl : s_init.core.min_clr_len = h.min_clr_len.toNat)
    (hfd : FrameDecOk h s_init.core.frame_dec)
    (hin : ∀ a ∈ oneLitArrays, (toArrVals s) a = vs a)
    (hout : ∀ a ∉ oneLitArrays, (toArrVals s) a = (toArrVals s_init) a)
    (hm : (FullMem c s ⋆ R) m) :
    (OneLitMem c.hdr h vs ⋆ (oneLitExtraFrame c s_init c.hdr h ⋆ R)) m := by
  rw [fullMem_carve_arrSet c s oneLitArrays oneLitArrays_nodup, hhdr] at hm
  have ha1 : ArrSet h oneLitArrays (toArrVals s) = ArrSet h oneLitArrays vs :=
    ArrSet.congr_vals hin
  have ha2 : ArrSet h oneLitExtraTags (toArrVals s) =
      ArrSet h oneLitExtraTags (toArrVals s_init) :=
    ArrSet.congr_vals fun a ha => hout a (by
      simp only [oneLitExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  have hm1 : (OneLitMem c.hdr h vs ⋆
      ((ArrSet h oneLitExtraTags (toArrVals s_init) ⋆ c.pad) ⋆ R)) m := by
    change (Eq (h.At c.hdr) ⋆ ArrSet h oneLitArrays (toArrVals s) ⋆
      ArrSet h oneLitExtraTags (toArrVals s) ⋆ c.pad ⋆ R) m at hm
    rw [ha1, ha2] at hm
    simpa only [OneLitMem, sep_assoc] using hm
  have hcfg : (toFullHdr c s_init).CfgEq h := hhdr ▸ (rfl : (toFullHdr c s_init).CfgEq
    (toFullHdr c s))
  exact sep_mono_r (fun _ => sep_mono fun _ h2 =>
    ⟨rfl, hcfg, hlen_init, hcv, htl, hmcl, hfd, h2⟩) hm1

private theorem reconstruct_oneLit {c : FullCfg} {s_init : FullState} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen_ol : OneLitLengthsOk h vs)
    (hm : (OneLitMem hp h vs ⋆ (oneLitExtraFrame c s_init hp h ⋆ R)) m) :
    ∃ s : FullState,
      hp = c.hdr ∧
      s_init.LengthsOk c ∧
      toFullHdr c s = h ∧
      s.LengthsOk c ∧
      (∀ a ∈ oneLitArrays, (toArrVals s) a = vs a) ∧
      (∀ a ∉ oneLitArrays, (toArrVals s) a = (toArrVals s_init) a) ∧
      s.core.cur_vars = h.cur_vars.toNat ∧
      s.core.cur_vars = s_init.core.cur_vars ∧
      s.core.arena_len = h.arena_len.toNat ∧
      s.core.wlen = h.wlen.toNat ∧
      s.core.trail_end = h.trail_end.toNat ∧
      s.core.propagated = h.propagated.toNat ∧
      s.core.tmp_len = s_init.core.tmp_len ∧
      s.core.min_clr_len = s_init.core.min_clr_len ∧
      s.core.cur_level = h.cur_level.toNat ∧
      s.scratch.extend_len = h.extend_len.toNat ∧
      s_init.core.tmp_len = h.tmp_len.toNat ∧
      s_init.core.min_clr_len = h.min_clr_len.toNat ∧
      FrameDecOk h s_init.core.frame_dec ∧
      (FullMem c s ⋆ R) m := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m23, hu1, hd1, h1, h23⟩
  rw [sep_iff] at h23
  rcases h23 with ⟨m2, m3, hu2, hd2, ⟨rfl, hcfg, hlen_init, hcv0, htl0, hmcl0, hfd0, h2⟩, h3⟩
  have hm_raw : (OneLitMem c.hdr h vs ⋆
      ((ArrSet h oneLitExtraTags (toArrVals s_init) ⋆ c.pad) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m23, hu1, hd1, h1, sep_iff.mpr ⟨m2, m3, hu2, hd2, h2, h3⟩⟩
  let s0 := zeroNatScalars (patchOneLit s_init vs)
  let s := s0.withHdr h
  have hhdr : toFullHdr c s = h := toFullHdr_withHdr (show (toFullHdr c s0).CfgEq h from hcfg)
  have hin : ∀ a ∈ oneLitArrays, (toArrVals s) a = vs a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ oneLitArrays, (toArrVals s) a = (toArrVals s_init) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hmx := c.hmaxv; have har := c.harena; have hwcl := c.hwcap
  unfold dimacsBound at hmx har hwcl
  have hcv_lt : s_init.core.cur_vars < 2 ^ 64 := by have := hlen_init.core_ok.cur_vars_le; omega
  have hal_lt : s_init.core.arena_len < 2 ^ 64 := by have := hlen_init.core_ok.arena_len_le; omega
  have hwl_lt : s_init.core.wlen < 2 ^ 64 := by have := hlen_init.core_ok.wlen_le; omega
  have hte_lt : s_init.core.trail_end < 2 ^ 64 := by
    have := hlen_init.core_ok.trail_end_le; have := hlen_init.core_ok.cur_vars_le; omega
  have hpr_lt : s_init.core.propagated < 2 ^ 64 := by
    have := hlen_init.core_ok.propagated_le; omega
  have htl_lt : s_init.core.tmp_len < 2 ^ 64 := by have := hlen_init.core_ok.tmp_len_le; omega
  have hmc_lt : s_init.core.min_clr_len < 2 ^ 64 := by
    have := hlen_init.core_ok.min_clr_len_le; omega
  have hcv : s.core.cur_vars = h.cur_vars.toNat := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_core_cur_vars]
    exact keep_nat_eq hcv_lt h.cur_vars
  have hcv_eq : s.core.cur_vars = s_init.core.cur_vars := hcv.trans hcv0.symm
  have hal : s.core.arena_len = h.arena_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_core_arena_len]
    exact keep_nat_eq hal_lt h.arena_len
  have hwl : s.core.wlen = h.wlen.toNat := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_core_wlen]
    exact keep_nat_eq hwl_lt h.wlen
  have hte : s.core.trail_end = h.trail_end.toNat := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_core_trail_end]
    exact keep_nat_eq hte_lt h.trail_end
  have hpr : s.core.propagated = h.propagated.toNat := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_core_propagated]
    exact keep_nat_eq hpr_lt h.propagated
  have htl : s.core.tmp_len = s_init.core.tmp_len := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_core_tmp_len]
    exact (keep_nat_eq htl_lt h.tmp_len).trans htl0.symm
  have hmc : s.core.min_clr_len = s_init.core.min_clr_len := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_core_min_clr_len]
    exact (keep_nat_eq hmc_lt h.min_clr_len).trans hmcl0.symm
  have hcl : s.core.cur_level = h.cur_level.toNat := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_core_cur_level]
    exact keep_nat_eq (by decide) h.cur_level
  have hel : s.scratch.extend_len = h.extend_len.toNat := by
    simp only [s, s0, zeroNatScalars, patchOneLit, withHdr_scratch_extend_len]
    exact keep_nat_eq (by decide) h.extend_len
  obtain ⟨hmv_c, hac_c, hwc_c, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s_init
  have hmv : h.max_vars.toNat = c.max_vars := by
    change h.cfg.max_vars.toNat = c.max_vars
    rw [congrArg FullHdrCfg.max_vars hcfg]; exact hmv_c
  have hac : h.arena_cap.toNat = c.arena_cap := by
    change h.cfg.arena_cap.toNat = c.arena_cap
    rw [congrArg FullHdrCfg.arena_cap hcfg]; exact hac_c
  have hwc : h.wcap.toNat = c.wcap := by
    change h.cfg.wcap.toNat = c.wcap
    rw [congrArg FullHdrCfg.wcap hcfg]; exact hwc_c
  have hlen : s.LengthsOk c :=
    lengthsOk_of_arrays hlen_init
      (fun a => by
        cases a <;> first
          | rfl
          | exact (hlen_ol.values_len.trans (by rw [hmv])).trans hlen_init.core_ok.vals_len.symm
          | exact (hlen_ol.flags_len.trans (by rw [hmv])).trans hlen_init.core_ok.flags_len.symm
          | exact (hlen_ol.level_len.trans (by rw [hmv])).trans hlen_init.core_ok.lvl_len.symm
          | exact (hlen_ol.reason_len.trans (by rw [hmv])).trans hlen_init.core_ok.rsns_len.symm
          | exact (hlen_ol.trail_len.trans (by rw [hmv])).trans hlen_init.core_ok.trl_len.symm
          | exact (hlen_ol.trail_pos_len.trans (by rw [hmv])).trans
              hlen_init.core_ok.trail_pos_len.symm
          | exact (hlen_ol.frame_trail_len.trans (by rw [hmv])).trans
              hlen_init.core_ok.frame_trail_len.symm
          | exact (hlen_ol.watch_vec_len.trans (by rw [hmv])).trans hlen_init.core_ok.wvec_len.symm
          | exact (hlen_ol.arena_len_arr.trans (by rw [hac])).trans
              hlen_init.core_ok.arena_len_arr.symm
          | exact (hlen_ol.watch_stk_len.trans (by rw [hwc])).trans
              hlen_init.core_ok.wstk_len_arr.symm
          | exact (hlen_ol.phases_len.trans (by rw [hmv])).trans
              hlen_init.scratch_ok.phases_len.symm
          | exact (hlen_ol.phases_target_len.trans (by rw [hmv])).trans
              hlen_init.scratch_ok.phases_target_len.symm
          | exact (hlen_ol.phases_best_len.trans (by rw [hmv])).trans
              hlen_init.scratch_ok.phases_best_len.symm
          | exact (hlen_ol.heap_len_arr.trans (by rw [hmv])).trans
              hlen_init.scratch_ok.heap_len_arr.symm
          | exact (hlen_ol.pos_len.trans (by rw [hmv])).trans hlen_init.scratch_ok.pos_len.symm
          | exact (hlen_ol.q_stamp_len.trans (by rw [hmv])).trans
              hlen_init.scratch_ok.q_stamp_len.symm
          | exact (hlen_ol.wsort_len.trans (by rw [hmv])).trans hlen_init.scratch_ok.wsort_len.symm
          | exact (hlen_ol.score_len.trans (by rw [hmv])).trans hlen_init.scratch_ok.score_len.symm)
      (by rw [hcv_eq]; exact Nat.le_refl _)
      (by rw [hcv_eq]; exact hlen_init.core_ok.cur_vars_le)
      (by rw [hal, ← hac]; exact hlen_ol.arena_len_le)
      (by rw [hwl, ← hwc]; exact hlen_ol.wlen_le)
      (by rw [hte, hcv]; exact hlen_ol.trail_end_le)
      (by rw [hpr, hte]; exact hlen_ol.propagated_le)
      (by rw [htl]; exact hlen_init.core_ok.tmp_len_le)
      (by rw [hmc]; exact hlen_init.core_ok.min_clr_len_le)
  have hm_out : (FullMem c s ⋆ R) m := by
    rw [fullMem_carve_arrSet c s oneLitArrays oneLitArrays_nodup, hhdr]
    have ha1 : ArrSet h oneLitArrays (toArrVals s) = ArrSet h oneLitArrays vs :=
      ArrSet.congr_vals hin
    have ha2 : ArrSet h oneLitExtraTags (toArrVals s) =
        ArrSet h oneLitExtraTags (toArrVals s_init) :=
      ArrSet.congr_vals fun a ha => hout a (by
        simp only [oneLitExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    change (Eq (h.At c.hdr) ⋆ ArrSet h oneLitArrays (toArrVals s) ⋆
      ArrSet h oneLitExtraTags (toArrVals s) ⋆ c.pad ⋆ R) m
    rw [ha1, ha2]
    simpa only [OneLitMem, sep_assoc] using hm_raw
  exact ⟨s, rfl, hlen_init, hhdr, hlen, hin, hout, hcv, hcv_eq, hal, hwl, hte, hpr, htl, hmc,
    hcl, hel, htl0, hmcl0, hfd0, hm_out⟩

private theorem bv64_ofNat_32_eq_setWidth (x : BitVec 64) :
    BitVec.ofNat 32 x.toNat = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

/-! ## 2. Six Framed Callee Adapters -/

public theorem ol_adapt_det {Γ : Env} (c : FullCfg) (s_init : FullState)
    (hDet : Γ.Has "kissat_determine_new_level" Proof.Learn.Spec.detNewLevelSpec) :
    Γ.Has "kissat_determine_new_level" (oneLitDetSpecWith (oneLitExtraFrame c s_init)) := by
  rintro ⟨hp, jump, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen_ol, hm, hQ⟩
  obtain ⟨s, rfl, hlen_init, hhdr, hlen, hin, hout, hcv, hcv_eq, _, _, _, _, _, _, hcl, _,
    htl0, hmcl0, hfd0, hmf⟩ := reconstruct_oneLit hlen_ol hm
  refine hDet (c.hdr, jump, ()) m Q X
    ⟨c, s, (), R, rfl, hlen, by show s.core.cur_level < 2 ^ 64; rw [hcl]; exact h.cur_level.isLt,
      hmf, ?_⟩
  rintro ⟨r, ⟨⟩⟩ s' m' _ ⟨rfl, hz, hbds⟩ hm'
  exact hQ r m'
    (fun h0 => hz (by rw [hcl, h0]; rfl))
    (fun hpos hlt => by rw [← hcl]; exact hbds (hcl.symm ▸ hpos) (hcl.symm ▸ hlt))
    (open_oneLit hlen_init hhdr (hcv_eq.symm.trans hcv) htl0 hmcl0 hfd0 hin hout hm')

public theorem ol_adapt_defrag {Γ : Env} (c : FullCfg) (s_init : FullState)
    (hDefrag : Γ.Has "kissat_defrag_vectors" Proof.Spec.fullWstackDefragSpec) :
    Γ.Has "kissat_defrag_vectors" (oneLitDefragSpecWith (oneLitExtraFrame c s_init)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen_ol, hlay, hm, hQ⟩
  obtain ⟨s, rfl, hlen_init, hhdr, hlen, hin, hout, hcv, hcv_eq, _, hwl, _, _, _, _, _, _,
    htl0, hmcl0, hfd0, hmf⟩ := reconstruct_oneLit hlen_ol hm
  have hlay_s : Proof.Spec.WatchStackLayout s.core :=
    watchStackLayout_to_legacy hlen (by
      rw [hhdr, show s.core.wvec = vs.watch_vec from hin .watch_vec (by decide),
        show s.core.wstk = vs.watch_stk from hin .watch_stk (by decide)]; exact hlay)
  refine hDefrag (c.hdr, ()) m Q X ⟨c, s, R, rfl, hlen, hlay_s, hmf, ?_⟩
  intro wvec' wstk' wlen' wsort' m' s' hlen' hlay' h1 hsame hm'
  let wlen_bv := BitVec.ofNat 64 wlen'
  have hhdr' : toFullHdr c s' = defragHdr h wlen_bv := by
    dsimp only [defragHdr, s', wlen_bv]; rw [← hhdr]; rfl
  have hwl'_lt : wlen' < 2 ^ 64 := by
    have := c.hwcap; unfold dimacsBound at this
    have hle : wlen' ≤ c.wcap := hlen'.core_ok.wlen_le; omega
  have hwl'_toNat : wlen_bv.toNat = wlen' := ofNat64_toNat_of_lt hwl'_lt
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hin' : ∀ a ∈ oneLitArrays, (toArrVals s') a = vs' a := fun a ha => by
    have h1 := hin a ha
    cases a <;> first | exact h1 | rfl | exact absurd ha (by decide)
  have hout' : ∀ a ∉ oneLitArrays, (toArrVals s') a = (toArrVals s_init) a := fun a ha => by
    have h1 := hout a ha
    cases a <;> first | exact h1 | exact absurd (by decide) ha
  have hws_ok : WatchSortLengthsOk (defragHdr h wlen_bv) vs' := by
    have hol' := oneLitLengthsOk_of_legacy hlen'
    rw [hhdr'] at hol'
    exact
      { wcap_lt := hol'.wcap_lt, max_vars_lt := hol'.max_vars_lt
        cur_vars_le := hol'.cur_vars_le, wlen_le := hol'.wlen_le
        watch_vec_len := hol'.watch_vec_len, watch_stk_len := hol'.watch_stk_len
        wsort_len := hol'.wsort_len }
  have hlay_n : Proofs.Learn.WatchStackLayout (defragHdr h wlen_bv) wvec' wstk' := by
    have h0 := watchStackLayout_of_legacy hlen' hlay'; rwa [hhdr'] at h0
  have hvs_wv : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
  have hvs_ws : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
  refine hQ wvec' wstk' wsort' wlen_bv m' hws_ok hlay_n
    (fun hge => by rw [hwl'_toNat]; exact h1 (hwl.symm ▸ hge))
    (fun l hl => by
      have hs := hsame l (hcv.symm ▸ hl)
      dsimp only [fullWatchSize, fullWatchOff, fullWatchSizeCore, fullWatchOffCore, s'] at hs
      rw [hvs_wv, hvs_ws] at hs; exact hs)
    (open_oneLit hlen_init hhdr' (hcv_eq.symm.trans hcv) htl0 hmcl0 hfd0 hin' hout' hm')

public theorem ol_adapt_push {Γ : Env} (c : FullCfg) (s_init : FullState)
    (hPush : Γ.Has "kissat_push_watch" Proof.Spec.fullWatchPushSpec) :
    Γ.Has "kissat_push_watch" (oneLitPushSpecWith (oneLitExtraFrame c s_init)) := by
  rintro ⟨hp, lit, w0, w1, cnt, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen_ol, hlay, hc1, hc2, hm, hQ⟩
  obtain ⟨s, rfl, hlen_init, hhdr, hlen, hin, hout, hcv, hcv_eq, _, _, _, _, _, _, _, _,
    htl0, hmcl0, hfd0, hmf⟩ := reconstruct_oneLit hlen_ol hm
  have hlay_s : Proof.Spec.WatchStackLayout s.core :=
    watchStackLayout_to_legacy hlen (by
      rw [hhdr, show s.core.wvec = vs.watch_vec from hin .watch_vec (by decide),
        show s.core.wstk = vs.watch_stk from hin .watch_stk (by decide)]; exact hlay)
  refine hPush (c.hdr, lit, w0, w1, cnt, ()) m Q X ⟨c, s, R, rfl, hlen, hlay_s, hc1, hc2, hmf, ?_⟩
  intro ok wvec' wstk' wlen' wusable' wsort' m' s' hlen' hlay' hoth hT hF_p hm'
  let wlen_bv := BitVec.ofNat 64 wlen'
  have hhdr' : toFullHdr c s' = pushWatchHdr h wlen_bv wusable' := by
    dsimp only [pushWatchHdr, s', wlen_bv]; rw [← hhdr]; rfl
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hin' : ∀ a ∈ oneLitArrays, (toArrVals s') a = vs' a := fun a ha => by
    have h1 := hin a ha
    cases a <;> first | exact h1 | rfl | exact absurd ha (by decide)
  have hout' : ∀ a ∉ oneLitArrays, (toArrVals s') a = (toArrVals s_init) a := fun a ha => by
    have h1 := hout a ha
    cases a <;> first | exact h1 | exact absurd (by decide) ha
  have hws_ok : WatchSortLengthsOk (pushWatchHdr h wlen_bv wusable') vs' := by
    have hol' := oneLitLengthsOk_of_legacy hlen'
    rw [hhdr'] at hol'
    exact
      { wcap_lt := hol'.wcap_lt, max_vars_lt := hol'.max_vars_lt
        cur_vars_le := hol'.cur_vars_le, wlen_le := hol'.wlen_le
        watch_vec_len := hol'.watch_vec_len, watch_stk_len := hol'.watch_stk_len
        wsort_len := hol'.wsort_len }
  have hlay_n : Proofs.Learn.WatchStackLayout (pushWatchHdr h wlen_bv wusable') wvec' wstk' := by
    have h0 := watchStackLayout_of_legacy hlen' hlay'; rwa [hhdr'] at h0
  have hvs_wv : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
  have hvs_ws : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
  refine hQ ok wvec' wstk' wsort' wlen_bv wusable' m' hws_ok hlay_n
    (fun l hl hne => by
      have hs := hoth l (hcv.symm ▸ hl) hne
      dsimp only [fullWatchSize, fullWatchOff, fullWatchSizeCore, fullWatchOffCore, s'] at hs
      rw [hvs_wv, hvs_ws] at hs; exact hs)
    (fun ht => by
      have hs := hT ht
      dsimp only [fullWatchSize, fullWatchOff, fullWatchSizeCore, fullWatchOffCore, s'] at hs
      rw [hcv, hvs_wv, hvs_ws] at hs; exact hs)
    (fun hf hlt => by
      have hs := (hF_p hf).1 (hcv.symm ▸ hlt)
      dsimp only [fullWatchSize, fullWatchOff, fullWatchSizeCore, fullWatchOffCore, s'] at hs
      rw [hvs_wv, hvs_ws] at hs; exact hs)
    (open_oneLit hlen_init hhdr' (hcv_eq.symm.trans hcv) htl0 hmcl0 hfd0 hin' hout' hm')

public theorem ol_adapt_unw {Γ : Env} (c : FullCfg) (s_init : FullState)
    (hUnw : Γ.Has "kissat_unwatch_large" Proof.Spec.fullUnwatchLargeSpec) :
    Γ.Has "kissat_unwatch_large" (oneLitUnwSpecWith (oneLitExtraFrame c s_init)) := by
  rintro ⟨hp, lit, cref, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, hlen_ol, hdm, hsw, hm, hQ⟩
  obtain ⟨s, rfl, hlen_init, hhdr, hlen, hin, hout, hcv, hcv_eq, _, _, _, _, _, _, _, _,
    htl0, hmcl0, hfd0, hmf⟩ := reconstruct_oneLit hlen_ol hm
  have hdm_s : s.core.dense_mode = 0#64 := by
    have h1 : (toFullHdr c s).dense_mode = 0#64 := hhdr.symm ▸ hdm; exact h1
  have hsw_s : SparseWatchSlicesInv F_cur (toFullHdr c s) s.core.arena s.core.wvec s.core.wstk := by
    rw [hhdr, show s.core.arena = vs.arena from hin .arena (by decide),
      show s.core.wvec = vs.watch_vec from hin .watch_vec (by decide),
      show s.core.wstk = vs.watch_stk from hin .watch_stk (by decide)]
    exact hsw
  have hmode_s : Proof.Spec.ModeWatchesInv F_cur s.core :=
    sparseWatchSlicesInv_to_legacy hlen hdm_s hsw_s
  have hwat_s : Proof.Spec.WatchesInv F_cur s.core := by
    have hm' := hmode_s; unfold Proof.Spec.ModeWatchesInv at hm'; simpa [hdm_s] using hm'
  have hlay_s : Proof.Spec.WatchStackLayout s.core :=
    watchStackLayout_to_legacy hlen ⟨hsw_s.bounds, hsw_s.pos_off, hsw_s.disjoint, hsw_s.no_sentinel⟩
  refine hUnw (c.hdr, lit, cref, ()) m Q X ⟨c, s, R, rfl, hlen, hlay_s, hmf, ?_⟩
  intro wvec' wstk' wu' m' s' hlen' hlay' hpres hsub hnot hm'
  have hhdr' : toFullHdr c s' = h.set_wusable wu' := by
    dsimp only [FullHdr.set_wusable, s']; rw [← hhdr]; rfl
  let vs' : ArrVals := { vs with watch_vec := wvec', watch_stk := wstk' }
  have hin' : ∀ a ∈ oneLitArrays, (toArrVals s') a = vs' a := fun a ha => by
    have h1 := hin a ha
    cases a <;> first | exact h1 | rfl | exact absurd ha (by decide)
  have hout' : ∀ a ∉ oneLitArrays, (toArrVals s') a = (toArrVals s_init) a := fun a ha => by
    have h1 := hout a ha
    cases a <;> first | exact h1 | exact absurd (by decide) ha
  obtain ⟨hmv_c, _, hwc_c, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hwc_h : h.wcap.toNat = c.wcap := by rw [← hhdr]; exact hwc_c
  have hlay_n : Proofs.Learn.WatchStackLayout (h.set_wusable wu') wvec' wstk' := by
    have h0 := watchStackLayout_of_legacy hlen' hlay'; rwa [hhdr'] at h0
  have hsw_n : SparseWatchSlicesInv F_cur (h.set_wusable wu') vs.arena wvec' wstk' := by
    have h0 := sparseWatchSlicesInv_of_legacy hlen' hdm_s (hpres F_cur hmode_s)
    rwa [hhdr', show s'.core.arena = vs.arena from hin .arena (by decide)] at h0
  have hwv_eq : s.core.wvec = vs.watch_vec := hin .watch_vec (by decide)
  have hws_eq : s.core.wstk = vs.watch_stk := hin .watch_stk (by decide)
  have hsub_n : ∀ l < 2 * h.cur_vars.toNat,
      (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)) :=
          by
    intro l hl
    have h0 := hsub hdm_s F_cur hwat_s l (by rw [hcv]; exact hl)
    rw [← watchLargePairs_eq_arena, ← watchLargePairs_eq_arena, ← hwv_eq, ← hws_eq]
    simpa only [fullWatchOff, fullWatchSize, fullWatchOffCore, fullWatchSizeCore, watchOff,
      watchSize] using h0
  have hnot_n : lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
      ((arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
          (watchSize vs.watch_vec lit.toNat)).map (·.2.toNat)).Nodup →
      ∀ pr ∈ arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
          (watchSize wvec' lit.toNat), pr.2 ≠ cref := by
    intro hlt hcr hnd pr hmem
    have hnd' : ((watchLargePairs s.core.wstk (fullWatchOff s lit.toNat)
        (fullWatchSize s lit.toNat)).map (·.2.toNat)).Nodup := by
      rw [watchLargePairs_eq_arena]
      simpa only [fullWatchOff, fullWatchSize, fullWatchOffCore, fullWatchSizeCore, watchOff,
        watchSize,
        hwv_eq, hws_eq] using hnd
    have hmem' : pr ∈ watchLargePairs wstk' (fullWatchOff s' lit.toNat)
      (fullWatchSize s' lit.toNat) := by
      rw [watchLargePairs_eq_arena]
      simpa only [fullWatchOff, fullWatchSize, fullWatchOffCore, fullWatchSizeCore, watchOff,
        watchSize] using hmem
    exact hnot (by rw [hcv]; exact hlt) hcr hdm_s F_cur hwat_s hnd' pr hmem'
  exact hQ wvec' wstk' wu' m' (by rw [hmv_h]; exact hlen'.core_ok.wvec_len)
    (by rw [hwc_h]; exact hlen'.core_ok.wstk_len_arr) hlay_n hsw_n hsub_n hnot_n
    (open_oneLit hlen_init hhdr' (hcv_eq.symm.trans hcv) htl0 hmcl0 hfd0 hin' hout' hm')

public theorem ol_adapt_asgn {Γ : Env} (c : FullCfg) (s_init : FullState)
    (hAsgn : Γ.Has "kissat_assign_at_level" Proof.Spec.fullAssignLvlSpec) :
    Γ.Has "kissat_assign_at_level" (oneLitAsgnSpecWith (oneLitExtraFrame c s_init)) := by
  rintro ⟨hp, lit, rsn, alvl, ⟨⟩⟩ m Q X ⟨h, vs, R, hlen_ol, hm, hQ⟩
  obtain ⟨s, rfl, hlen_init, hhdr, hlen, hin, hout, hcv, hcv_eq, _, _, hte, _, _, _, _, _,
    htl0, hmcl0, hfd0, hmf⟩ := reconstruct_oneLit hlen_ol hm
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hvals_eq : s.core.vals = vs.values := hin .values (by decide)
  refine hAsgn (c.hdr, lit, rsn, alvl, ()) m Q X ⟨c, s, R, rfl, hlen, hmf, ?_⟩
  have hcond_iff :
      (s.core.cur_vars ≤ lit.toNat / 2 ∨ c.max_vars ≤ s.core.trail_end ∨
        s.core.vals[lit.toNat]?.getD 0#8 ≠ 0#8) ↔
      (h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
        vs.values[lit.toNat]?.getD 0#8 ≠ 0#8) := by
    rw [hcv, hmv_h, hte, hvals_eq]
  by_cases hc : h.cur_vars.toNat ≤ lit.toNat / 2 ∨ h.max_vars.toNat ≤ h.trail_end.toNat ∨
      vs.values[lit.toNat]?.getD 0#8 ≠ 0#8
  · simp only [hcond_iff.mpr hc, hc, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [mt hcond_iff.mp hc, hc, ↓reduceIte] at hQ ⊢
    intro flags' unass' phases' m' hfl_len hph_len hm'
    let v := lit.toNat / 2
    let rsn' := if alvl = 0#32 then 0xFFFFFFFF#32 else rsn
    let unfl' := if alvl = 0#32 then s.core.unflushed + 1#64 else s.core.unflushed
    let s' : FullState :=
      { s with
        core :=
          { s.core with
            vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
            flags := flags', lvl := s.core.lvl.set v alvl, rsns := s.core.rsns.set v rsn'
            trl := s.core.trl.set s.core.trail_end lit
            trail_pos := s.core.trail_pos.set v (BitVec.ofNat 32 s.core.trail_end)
            trail_end := s.core.trail_end + 1
            unassigned := unass', unflushed := unfl' }
        scratch := { s.scratch with phases := phases' } }
    have hhdr' : toFullHdr c s' = assignLvlHdr h alvl unass' := by
      have hte_bv : BitVec.ofNat 64 (s.core.trail_end + 1) =
          BitVec.ofNat 64 s.core.trail_end + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      dsimp only [assignLvlHdr, s', unfl']; rw [← hhdr]
      dsimp only [toFullHdr, FullHdr.set_trail_end, FullHdr.set_unassigned, FullHdr.set_unflushed]
      simp only [hte_bv]
    let vs' := assignLvlArrVals h vs lit rsn alvl flags' phases'
    have hin' : ∀ a ∈ oneLitArrays, (toArrVals s') a = vs' a := fun a ha => by
      have h1 := hin a ha
      cases a <;> first
        | exact h1
        | rfl
        | exact absurd ha (by decide)
        | (change ((s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8) = _
           change s.core.vals = vs.values at h1; rw [h1]; rfl)
        | (change s.core.lvl.set v alvl = _
           change s.core.lvl = vs.level at h1; rw [h1]; rfl)
        | (change s.core.rsns.set v rsn' = _
           change s.core.rsns = vs.reason at h1; rw [h1]; rfl)
        | (change s.core.trl.set s.core.trail_end lit = _
           change s.core.trl = vs.trail at h1; rw [h1, hte]; rfl)
        | (change s.core.trail_pos.set v (BitVec.ofNat 32 s.core.trail_end) = _
           change s.core.trail_pos = vs.trail_pos at h1
           rw [h1, hte, bv64_ofNat_32_eq_setWidth]; rfl)
    have hout' : ∀ a ∉ oneLitArrays, (toArrVals s') a = (toArrVals s_init) a := fun a ha => by
      have h1 := hout a ha
      cases a <;> first | exact h1 | exact absurd (by decide) ha
    exact hQ flags' unass' phases' m' (by rw [hmv_h]; exact hfl_len)
      (by rw [hmv_h]; exact hph_len)
      (open_oneLit hlen_init hhdr' (hcv_eq.symm.trans hcv) htl0 hmcl0 hfd0 hin' hout' hm')

public theorem ol_adapt_bt {Γ : Env} (c : FullCfg) (s_init : FullState)
    (hBt : Γ.Has "kissat_backtrack_after_conflict" Proof.Spec.fullBacktrackSpec) :
    Γ.Has "kissat_backtrack_after_conflict" (oneLitBtSpecWith (oneLitExtraFrame c s_init)) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hlen_ol, hw, htl_lt, hm, hQ⟩
  obtain ⟨s, rfl, hlen_init, hhdr, hlen, hin, hout, hcv, hcv_eq, _, _, hte, _, _, _, hcl, _,
    htl0, hmcl0, hfd0, hmf⟩ := reconstruct_oneLit hlen_ol hm
  obtain ⟨hmv_c, _, _, _, _, _, _, _, _⟩ := hdr_cap_toNat_eqs c s
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [← hhdr]; exact hmv_c
  have hw_s : LearnOtfsCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact learnOtfsCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    rw [hhdr, show s.core.frame_dec = s_init.core.frame_dec from hout .frame_dec (by decide)]
    exact hfd0
  have ho_leg : FullOtfsWitnessInv c F0 F_cur s.core :=
    fullOtfsWitnessInv_of_learn hlen (by rw [hhdr, hcl]) hfd_s hw_s
  have hnd_s : FullArenaVarsNodup s := arenaVarsNodup_to_legacy hlen hw_s.arena_nodup
  refine hBt (c.hdr, target_lvl, ()) m Q X
    ⟨c, s, R, rfl, hlen, by rw [hcl]; exact h.cur_level.isLt,
      fun hlt => by rw [← hmv_h]; exact htl_lt (hcl.symm ▸ hlt),
      ho_leg.trail_lits_lt, hmf, ?_⟩
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' s' hlen' hte_le hpr_le hcl_min _
    ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', hsc_eq⟩ _ hvals_bt hwt hot hm'
  let te_bv := BitVec.ofNat 64 te'
  let prop_bv := BitVec.ofNat 64 prop'
  let cl_bv := BitVec.ofNat 64 cl'
  have hhdr' : toFullHdr c s' =
      backtrackHdr h te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss' := by
    dsimp only [backtrackHdr, s', te_bv, prop_bv, cl_bv]
    rw [hsc_eq, ← hhdr]; rfl
  let vs' : ArrVals :=
    { vs with
      values := vals', level := lvl', reason := rsns', trail := trl', trail_pos := tp'
      phases_target := pt', phases_best := pb', heap := hp', pos := ps' }
  have hin' : ∀ a ∈ oneLitArrays, (toArrVals s') a = vs' a := fun a ha => by
    have h1 := hin a ha
    cases a <;> first
      | exact absurd ha (by decide)
      | rfl
      | exact h1
      | (dsimp only [ArrVals.get, toArrVals, s', vs'] at h1 ⊢; rw [hsc_eq];
         all_goals first | rfl | exact h1)
  have hout' : ∀ a ∉ oneLitArrays, (toArrVals s') a = (toArrVals s_init) a := fun a ha => by
    have h1 := hout a ha
    cases a <;> first
      | exact absurd (by decide) ha
      | exact h1
      | (dsimp only [ArrVals.get, toArrVals, s'] at h1 ⊢; rw [hsc_eq];
         all_goals first | rfl | exact h1)
  have hcl'_le_cl : cl' ≤ s.core.cur_level := by rw [hcl_min]; exact Nat.min_le_left _ _
  have hcl'_lt64 : cl' < 2 ^ 64 := by have := h.cur_level.isLt; omega
  have hcl'_toNat : cl_bv.toNat = cl' := ofNat64_toNat_of_lt hcl'_lt64
  have hte'_toNat : te_bv.toNat = te' := by
    have := c.hmaxv; unfold dimacsBound at this
    have := hlen'.core_ok.trail_end_le; have := hlen'.core_ok.cur_vars_le
    exact ofNat64_toNat_of_lt (by omega)
  have hfd' : FrameDecOk (toFullHdr c s') s_init.core.frame_dec := by
    intro L h1 hL
    rw [hhdr'] at hL ⊢
    change L ≤ cl_bv.toNat at hL
    rw [hcl'_toNat] at hL
    exact hfd0 L h1 (by rw [← hcl]; exact Nat.le_trans hL hcl'_le_cl)
  have hblen' : BacktrackLengthsOk
      (backtrackHdr h te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss') vs' := by
    have hol' := oneLitLengthsOk_of_legacy hlen'
    rw [hhdr'] at hol'
    have hbt0 := OneLitLengthsOk.toBacktrack hol'
    have hl := fun a ha => congrArg List.length (hin' a ha).symm
    exact
      { max_vars_lt := hbt0.max_vars_lt, cur_vars_le := hbt0.cur_vars_le
        trail_end_le := hbt0.trail_end_le, propagated_le := hbt0.propagated_le
        values_len := (hl .values (by decide)).trans hbt0.values_len
        flags_len := (hl .flags (by decide)).trans hbt0.flags_len
        level_len := (hl .level (by decide)).trans hbt0.level_len
        reason_len := (hl .reason (by decide)).trans hbt0.reason_len
        trail_len := (hl .trail (by decide)).trans hbt0.trail_len
        trail_pos_len := (hl .trail_pos (by decide)).trans hbt0.trail_pos_len
        frame_trail_len := (hl .frame_trail (by decide)).trans hbt0.frame_trail_len
        phases_target_len := (hl .phases_target (by decide)).trans hbt0.phases_target_len
        phases_best_len := (hl .phases_best (by decide)).trans hbt0.phases_best_len
        heap_len_arr := (hl .heap (by decide)).trans hbt0.heap_len_arr
        pos_len := (hl .pos (by decide)).trans hbt0.pos_len
        q_stamp_len := (hl .q_stamp (by decide)).trans hbt0.q_stamp_len
        score_len := (hl .score (by decide)).trans hbt0.score_len }
  have hbt_pair := hvals_bt ⟨F0, F_cur, Or.inr ho_leg⟩
  have hvs_val : s.core.vals = vs.values := hin .values (by decide)
  have hvs_lvl : s.core.lvl = vs.level := hin .level (by decide)
  have hvs_trl : s.core.trl = vs.trail := hin .trail (by decide)
  have hdm_s : s'.core.dense_mode = 0#64 := by
    have : (toFullHdr c s).dense_mode = 0#64 := hhdr.symm ▸ hw.dense_zero; exact this
  have hnd_s' : FullArenaVarsNodup s' := by
    intro r hr hng; exact hnd_s r hr hng
  have mkSp : FullWitnessInv c F0 F_cur s'.core →
      LearnSparseCoreInvW F0 F_cur
        (backtrackHdr h te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss') vs' := fun hw' => by
    have hsp0 := learnSparseCoreInvW_of_legacy hlen' hdm_s hnd_s' hw'
    rw [hhdr'] at hsp0
    exact learnSparseCoreInvW_congr_vals
      (hin' .values (by decide)).symm (hin' .level (by decide)).symm
      (hin' .reason (by decide)).symm (hin' .trail (by decide)).symm
      (hin' .trail_pos (by decide)).symm (hin' .frame_trail (by decide)).symm
      (hin' .watch_vec (by decide)).symm (hin' .arena (by decide)).symm
      (hin' .watch_stk (by decide)).symm hsp0
  have hpost : BacktrackPost F0 F_cur h
      (backtrackHdr h te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss') vs vs' target_lvl :=
    { lengths := hblen'
      unowned_eq := fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
      trail_end_le := by change te_bv.toNat ≤ _; rw [hte'_toNat, ← hte]; exact hte_le
      cur_level_eq := by change cl_bv.toNat = _; rw [hcl'_toNat, hcl_min, hcl]
      vals_eq := fun l hl => by
        have h1 := hbt_pair.1 l (hcv.symm ▸ hl); rwa [hvs_val, hvs_lvl] at h1
      lvl_eq := fun i hi => by
        have h1 := hbt_pair.2 i (hte.symm ▸ hi); dsimp only at h1 ⊢; rwa [hvs_trl, hvs_lvl] at h1
      sparse_of_otfs := fun hlt => mkSp (hot F0 F_cur ho_leg (hcl.symm ▸ hlt))
      sparse_of_sparse := fun hsp_in hle => by
        have hsp_s : LearnSparseCoreInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
          rw [hhdr]
          exact learnSparseCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
            (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
            (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
            (hin .watch_stk (by decide)) hsp_in
        exact mkSp (hwt F0 F_cur
          (fullWitnessInv_of_learnSparse hlen (by rw [hhdr, hcl]) hfd_s hsp_s) (hcl.symm ▸ hle)) }
  exact hQ te_bv prop_bv cl_bv unass' ta' ba' hl' qsi' qss' vs' m' hpost
    (open_oneLit hlen_init hhdr' (hcv_eq.symm.trans hcv) htl0 hmcl0 (hhdr' ▸ hfd') hin' hout' hm')

/-! ## 3. Legacy Entry-Point Wrapper (`legacy_oneLit_of_framed`) -/

/-- Discharges legacy `Proof.Learn.Spec.oneLitConflSpec` from the framed FrameCalc WP theorem. -/
public theorem legacy_oneLit_of_framed {Γ : Env}
    (hWp : ∀ (c : FullCfg) (s_init : FullState),
      ∀ xs m Q X, oneLitConflSpecWith (oneLitExtraFrame c s_init) xs m Q X →
        Func.wp Γ Src.Learn.kissat_one_literal_on_conflict_level_body xs m Q X) :
    ∀ xs m Q X, Proof.Learn.Spec.oneLitConflSpec xs m Q X →
      Func.wp Γ Src.Learn.kissat_one_literal_on_conflict_level_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, ⟨F0, F_cur, cut⟩, R, rfl, _, ⟨hcutInv, hwl, hconfl⟩, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext_ok, hdm⟩ := hcutInv
  obtain ⟨hcv_s, hal_s, _, _, _, htl_s, hmcl_s⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_s := hdr_cur_level_toNat hlen hw0.cur_level_le
  have hfd_init : FrameDecOk (toFullHdr c s) s.core.frame_dec := fun L h1 hL => by
    rw [hcv_s]; exact hw0.frame_dec_lt L h1 (hcl_s ▸ hL)
  refine hWp c s (c.hdr, ()) m Q X
    ⟨F0, F_cur, cut, toFullHdr c s, toArrVals s, R,
      oneLitLengthsOk_of_legacy hlen,
      learnCutCoreInvW_of_legacy hlen hdm hnd hw0,
      sparseWatchLargePairs0_of_legacy hlen hwl,
      learnConflictOkCut_of_legacy hlen hw0.cur_level_le hconfl,
      open_oneLit hlen rfl hcv_s.symm htl_s.symm hmcl_s.symm hfd_init
        (fun _ _ => rfl) (fun _ _ => rfl) hm,
      ?_⟩
  intro r h' vs' m' hpst hm'
  obtain ⟨s', _, _, hhdr, hlen', hin, hout, _, hcv', hal', _, hte', _, _, _, hcl', hel',
    _, _, hfd0', hm_out⟩ := reconstruct_oneLit hpst.lengths hm'
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr, hcl']
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr, show s'.core.frame_dec = s.core.frame_dec from hout .frame_dec (by decide)]
    exact hfd0'
  have hrefs_eq : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy (h := toFullHdr c s') (hhdr.symm ▸ hal').symm,
      ← arenaClauseRefs_eq_legacy (h := toFullHdr c s) hal_s, hhdr,
      show s'.core.arena = vs'.arena from hin .arena (by decide)]
    exact hpst.arena_refs_eq
  have hel_eq : s'.scratch.extend_len = s.scratch.extend_len := by
    rw [hel', hpst.extend_len_eq, hdr_extend_len_toNat hext_ok.2]
  have hext' : FullExtScratchOk c s' :=
    ⟨fun i hi => by
      have h0 := hext_ok.1 i hi
      dsimp only at h0 ⊢
      have hll_eq : s'.scratch.last_learned = s.scratch.last_learned :=
        hout .last_learned (by decide)
      change s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
        (s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefs s'
      rw [hll_eq, hrefs_eq]; exact h0,
     hel_eq.symm ▸ hext_ok.2⟩
  have hlm' : FullLitMarksClear c s' := by
    have hm_eq : s'.core.mrk = s.core.mrk := hout .mark (by decide)
    have hlm_eq : s'.core.lit_mark = s.core.lit_mark := hout .lit_mark (by decide)
    exact ⟨fun v hv => by rw [hm_eq]; exact hlm.1 v hv,
      fun l hl => by rw [hlm_eq]; exact hlm.2 l hl⟩
  have hcongr_otfs : ∀ hw : LearnOtfsCoreInvW F0 F_cur h' vs',
      LearnOtfsCoreInvW F0 F_cur (toFullHdr c s') (toArrVals s') := fun hw => by
    rw [hhdr]
    exact learnOtfsCoreInvW_congr_vals (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide)) (hin .trail_pos (by decide))
      (hin .frame_trail (by decide)) (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hw
  have hfuel_eq : s'.core.fuel = s.core.fuel := by
    have h1 : (toFullHdr c s').fuel = (toFullHdr c s).fuel := by rw [hhdr]; exact hpst.fuel_eq
    exact h1
  refine hQ (r, ()) s' m' hlen'
    { ret_cases := hpst.ret_cases
      cur_vars_eq := hcv'
      fuel_eq := hfuel_eq
      work_stk2_eq := hout .work_stk2 (by decide)
      on_20 := fun hr => by
        obtain ⟨huns, ho, hdm'⟩ := hpst.on_20 hr
        have ho' := hcongr_otfs ho
        have hdm_eq : s'.core.dense_mode = s.core.dense_mode := by
          have h1 : (toFullHdr c s').dense_mode = (toFullHdr c s).dense_mode := by
            rw [hhdr]; exact hdm'
          exact h1
        exact ⟨huns,
          ⟨hlen', fullOtfsWitnessInv_of_learn hlen' hcl_hdr' hfd' ho', hlm',
           arenaVarsNodup_to_legacy hlen' ho'.arena_nodup, hext', ho'.dense_zero⟩,
          by rw [hcl', ← hcl_s]; exact hpst.cur_level_le, hdm_eq⟩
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
    hm_out

end LeanQbe.T.Examples.Kissat.Proof.Learn
