/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Transitive.Spec
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proof.Transitive.ShimBase
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_sort_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_reduce_literal
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_reduction
import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Shims for `Kissat.Proof.Transitive` (`Proof.Transitive.Shim`)

Bridges `Proofs.Transitive` (`_wp` / `_wp_ctx` / `_wp_mode`) to `Proof.Transitive.Spec` and
upstream `Backtrack`/`Clause`/`PropSearch`/`Watch` legacy contracts via `FullLitCtx` and
`FullRedCtx` from `Proof.Transitive.ShimBase`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Transitive

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proofs.Transitive

/-! ## 1. Upstream Legacy Callee Adapters (`FullLitCtx` & `FullRedCtx`) -/

private theorem removeBinWatch_full_bridge {Γ : Env} {c : FullCfg}
    {ar_ref ws1_ref : List (BitVec 32)}
    (hDel : Γ.Has "kissat_remove_binary_watch" fullDeleteBinSideSpec) :
    Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec (FullLitCtx c ar_ref ws1_ref)) := by
  rintro ⟨hp, lit, other, ⟨⟩⟩ m Q X
    ⟨h, vs, R_ctx, R, hb, hlens, hbnd,
      ⟨s, rfl, rfl, hagr, har_s0, hvs_ar0, hws1_s, hlen, hcl0, hlm, hnd, hext, rfl⟩, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hmem := open_fullMem_arrSet transLitArrs_nodup hagr (by simpa only [sep_assoc] using hm)
  have hcl_bnd : lit.toNat < 2 * s.core.cur_vars →
      fullWatchOff s lit.toNat + fullWatchSize s lit.toNat ≤ s.core.wlen := by
    intro hlt
    have hlt' : lit.toNat < 2 * (toFullHdr c s).cur_vars.toNat := hcv.symm ▸ hlt
    have h1 := hbnd hlt'
    have hwv_eq : vs.watch_vec = s.core.wvec := (hagr .watch_vec (by decide)).symm
    change fullWatchOffCore s.core lit.toNat + fullWatchSizeCore s.core lit.toNat ≤ s.core.wlen
    simpa only [fullWatchOffCore, fullWatchSizeCore, watchOff, watchSize, hwv_eq, hwl] using h1
  refine hDel (c.hdr, lit, other, ()) m Q X ⟨c, s, R, rfl, hlen, hcl_bnd, hmem, ?_⟩
  intro wvec' wstk' wu' m' s' hlen' hslice_l hothers hrest hws_l hdws_l hlay_l _ hsub_l hm'
  let h' := (toFullHdr c s).set_wusable wu'
  let vs' := (vs.set .watch_vec wvec').set .watch_stk wstk'
  have hhdr : h' = toFullHdr c s' := rfl
  have hagr' : ∀ a ∈ transLitArrs, (toArrVals s') a = vs' a := by
    intro a ha
    by_cases hws : a = .watch_stk
    · subst hws; rfl
    · by_cases hwv : a = .watch_vec
      · subst hwv
        rw [ArrVals.get_set_ne (vs.set .watch_vec wvec') (a := .watch_stk) (b := .watch_vec)
          (by decide) wstk']
        rfl
      · rw [ArrVals.get_set_ne (vs.set .watch_vec wvec') hws wstk',
          ArrVals.get_set_ne vs hwv wvec']
        have heq : (toArrVals s') a = (toArrVals s) a := by
          cases a <;> first | exact absurd rfl hws | exact absurd rfl hwv | rfl
        rw [heq, hagr a ha]
  have hlens' : ArrLensOk h' transLitArrs vs' := by
    have hs'_ok := arrLensOk_of_legacy hlen' transLitArrs
    intro a ha; rw [← hagr' a ha, hhdr]; exact hs'_ok a ha
  have hwv_s : vs.watch_vec = s.core.wvec := (hagr .watch_vec (by decide)).symm
  have hws_s : vs.watch_stk = s.core.wstk := (hagr .watch_stk (by decide)).symm
  have hself' : lit.toNat < 2 * (toFullHdr c s).cur_vars.toNat →
      watchOff wvec' lit.toNat = watchOff vs.watch_vec lit.toNat ∧
      watchSize wvec' lit.toNat ≤ watchSize vs.watch_vec lit.toNat := by
    intro hlt
    have h1 := hslice_l (hcv ▸ hlt)
    simpa only [fullWatchOff, fullWatchSize, fullWatchOffCore, fullWatchSizeCore, watchOff,
      watchSize, hwv_s] using h1
  have hoth' : ∀ l < 2 * (toFullHdr c s).cur_vars.toNat, l ≠ lit.toNat →
      watchOff wvec' l = watchOff vs.watch_vec l ∧
      watchSize wvec' l = watchSize vs.watch_vec l := by
    intro l hl hne
    have h1 := hothers l (hcv ▸ hl) hne
    simpa only [fullWatchOff, fullWatchSize, fullWatchOffCore, fullWatchSizeCore, watchOff,
      watchSize, hwv_s] using h1
  have hstk_r' : ∀ idx < (toFullHdr c s).wcap.toNat,
      (lit.toNat < 2 * (toFullHdr c s).cur_vars.toNat →
        idx < watchOff vs.watch_vec lit.toNat ∨
        watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat ≤ idx) →
      wstk'[idx]? = vs.watch_stk[idx]? := by
    intro idx hidx hcond
    have hwc_s : (toFullHdr c s).wcap.toNat = c.wcap := (hdr_toNat_eqs c s hlen).2.2.1
    have h1 := hrest idx (hwc_s ▸ hidx) fun hlt => by
      have h2 := hcond (hcv.symm ▸ hlt)
      simpa only [fullWatchOff, fullWatchSize, fullWatchOffCore, fullWatchSizeCore, watchOff,
        watchSize, hwv_s] using h2
    exact h1.trans (congrArg (·[idx]?) hws_s.symm)
  have hslice_dense : ∀ F_cur,
      Spec.Dense.WatchSliceOk F_cur (toFullHdr c s).cur_vars.toNat (toFullHdr c s).arena_len.toNat
        vs.arena vs.watch_stk lit.toNat (watchOff vs.watch_vec lit.toNat)
        (watchSize vs.watch_vec lit.toNat) →
      Spec.Dense.WatchSliceOk F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena wstk' lit.toNat
        (watchOff wvec' lit.toNat) (watchSize wvec' lit.toNat) := by
    intro F_cur hsl
    have har_eq : vs.arena = s.core.arena := hvs_ar0.trans har_s0.symm
    have har'_eq : vs'.arena = s'.core.arena := hvs_ar0.trans har_s0.symm
    have hcv_eq : h'.cur_vars.toNat = s'.core.cur_vars := hcv
    have hal_eq : h'.arena_len.toNat = s'.core.arena_len := hal
    rw [hcv, hal, har_eq, hws_s, hwv_s] at hsl
    have hsl_leg : Proof.Spec.WatchSliceOk F_cur s.core lit.toNat (fullWatchOff s lit.toNat)
        (fullWatchSize s lit.toNat) := watchSliceOk_to_legacy hsl
    have hsl'_leg := hws_l F_cur hsl_leg
    have hsl'_d := watchSliceOk_of_legacy hsl'_leg
    rw [← hcv_eq, ← hal_eq, ← har'_eq] at hsl'_d
    exact hsl'_d
  have hlay_dense :
      Spec.Dense.WatchStackLayout (toFullHdr c s).cur_vars.toNat (toFullHdr c s).wlen.toNat
        vs.watch_vec vs.watch_stk →
      Spec.Dense.WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' := by
    intro hl_d
    rw [hcv, hwl, hwv_s, hws_s] at hl_d
    have hl_leg := hlay_l (watchStackLayout_to_legacy hl_d)
    have hl'_d := watchStackLayout_of_legacy hl_leg
    rw [← hcv, ← hwl] at hl'_d
    exact hl'_d
  have hsub_dense : ∀ F_cur,
      Spec.Dense.WatchSliceOk F_cur (toFullHdr c s).cur_vars.toNat (toFullHdr c s).arena_len.toNat
        vs.arena vs.watch_stk lit.toNat (watchOff vs.watch_vec lit.toNat)
        (watchSize vs.watch_vec lit.toNat) →
      (Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' lit.toNat)
        (watchSize wvec' lit.toNat)).Sublist
        (Spec.Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
          (watchSize vs.watch_vec lit.toNat)) := by
    intro F_cur hsl
    have har_eq : vs.arena = s.core.arena := hvs_ar0.trans har_s0.symm
    rw [hcv, hal, har_eq, hws_s, hwv_s] at hsl
    have hsub := hsub_l F_cur (watchSliceOk_to_legacy hsl)
    rw [watchLargePairs_eq_arena, watchLargePairs_eq_arena] at hsub
    simpa only [fullWatchOff, fullWatchSize, fullWatchOffCore, fullWatchSizeCore, watchOff,
      watchSize, hwv_s, hws_s] using hsub
  have hvs'_ar : vs'.arena = ar_ref := hvs_ar0
  have hcx' : FullLitCtx c ar_ref ws1_ref c.hdr h' vs'
      (ArrSet h' (ArrayFieldTag.all.filter (· ∉ transLitArrs)) (toArrVals s') ⋆ c.pad) :=
    ⟨s', rfl, hhdr, hagr', har_s0, hvs'_ar, hws1_s, hlen', hcl0, hlm, hnd, hext, rfl⟩
  have hm_r := reclose_arrSet_ctx transLitArrs_nodup hhdr hm'
  rw [ArrSet.congr_vals hagr'] at hm_r
  exact hQ wvec' wstk' wu' _ m' hlens' hself' hoth' hstk_r' hslice_dense hlay_dense hsub_dense hcx'
    hm_r

private theorem assignUnit_full_bridge {Γ : Env} {c : FullCfg}
    {ar_ref ws1_ref : List (BitVec 32)}
    (hAu : Γ.Has "kissat_assign_unit" fullAddUnitSpec) :
    Γ.Has "kissat_assign_unit" (assignUnitCtxSpec (FullLitCtx c ar_ref ws1_ref)) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R_ctx, R, hb, hlens, hw, hwat, hdm, hent,
      ⟨s, rfl, rfl, hagr, har_s0, hvs_ar0, hws1_s, hlen, hcl0, hlm, hnd, hext, rfl⟩, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) :=
    denseWatchLargeOk_of_lit_agree hagr (har_s0.trans hvs_ar0.symm) hwat
  have hw_leg : FullWitnessInv c F0 F_cur s.core :=
    fullWitnessInv_of_core hlen (hcl0 ▸ Nat.zero_le _) (fun _ h1 _ => by omega)
      (coreWitnessInv_of_lit_agree hagr (har_s0.trans hvs_ar0.symm) hw) hwat_s
  have hmem := open_fullMem_arrSet transLitArrs_nodup hagr (by simpa only [sep_assoc] using hm)
  refine hAu (c.hdr, lit, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen,
    ⟨s.core.oom, fun _ => rfl, hw_leg⟩, fun hlt => hent (hcv.symm ▸ hlt), hmem, ?_⟩
  intro ok vals' flags' lvl' rsns' trl' tp' te' prop' cl' unass' unfl' inc'
    phases' ta' ba' pt' pb' hp' ps' hl' qsi' qss' m' s' hlen' _ hpres hcl' hu_lt _ hm'
  have hw' := hpres hw_leg
  let h' := toFullHdr c s'
  let vs' := toArrVals s'
  have hcl_bv : h'.cur_level = 0#64 := by
    have hcl0' : s'.core.cur_level = 0 := hcl'
    dsimp only [h', toFullHdr]; rw [hcl0']
  have hfr' : TransLitFrame (toFullHdr c s) h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, hdm, hcl_bv⟩
  have har_eq : vs'.arena = vs.arena := har_s0.trans hvs_ar0.symm
  have hw'_c : CoreWitnessInv F0 F_cur h' vs' := coreWitnessInv_of_legacy hlen' hw'
  have hcx' : FullLitCtx c ar_ref ws1_ref c.hdr h' vs'
      (ArrSet h' (ArrayFieldTag.all.filter (· ∉ transLitArrs)) (toArrVals s') ⋆ c.pad) :=
    ⟨s', rfl, rfl, fun _ _ => rfl, har_s0, har_s0, hws1_s, hlen', hcl', hlm, hnd, hext, rfl⟩
  exact hQ ok h' vs' _ m' hfr' har_eq (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' transLitArrs) hw'_c (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (fun hlt hok => (hu_lt (hcv ▸ hlt) hok).1) hcx' (reclose_arrSet_ctx transLitArrs_nodup rfl hm')

private theorem backtrack_full_bridge {Γ : Env} {c : FullCfg}
    (hBt : Γ.Has "kissat_backtrack" fullBacktrackSpec) :
    Γ.Has "kissat_backtrack" (backtrackCtxSpec (FullRedCtx c)) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R_ctx, R, hb, hlens, hw, hwat, hdm, htgt,
      ⟨s, rfl, rfl, hagr, hlen, hdm_s, hcl_le, hlm, hnd, hext, hfd, rfl⟩, hm, hQ⟩
  subst htgt
  have hm_c := c.hmaxv; unfold dimacsBound at hm_c
  have hcl_lt64 : s.core.cur_level < 2 ^ 64 := by
    have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le; omega
  have htrl_lt : ∀ i < s.core.trail_end,
      (s.core.trl[i]?.getD 0#32).toNat < 2 * s.core.cur_vars := by
    have ht := hw.trail_lits_lt
    have hte_eq := (hdr_toNat_eqs c s hlen).2.2.2.2.2.2.2.2.1
    have hcv_eq := (hdr_toNat_eqs c s hlen).2.2.2.2.2.1
    have htrl_eq := hagr .trail (by decide)
    intro i hi
    have h1 := ht i (hte_eq.symm ▸ hi)
    rw [hcv_eq] at h1
    change (((toArrVals s).get .trail)[i]?.getD 0#32).toNat < 2 * s.core.cur_vars
    rwa [htrl_eq]
  have hmem := open_fullMem_arrSet transReductionArrs_nodup hagr
    (by simpa only [sep_assoc] using hm)
  refine hBt (c.hdr, 0#64, ()) m Q X ⟨c, s, R, rfl, hlen, hcl_lt64,
    fun hpos => by
      have := hlen.core_ok.trail_end_le
      have := hlen.core_ok.cur_vars_le
      have : (0#64 : BitVec 64).toNat = 0 := rfl
      change (0#64).toNat < s.core.cur_level at hpos
      change (0#64).toNat < c.max_vars
      omega,
    htrl_lt, hmem, ?_⟩
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' s'
    hlen' _ _ hcl' hprs hsc' _ _ hwf _ hm'
  have hcl0' : s'.core.cur_level = 0 := by dsimp only [s']; rw [hcl']; simp
  have hw_in : FullWitnessInv c F0 F_cur s.core :=
    fullWitnessInv_of_core hlen hcl_le hfd (coreWitnessInv_of_red_agree hagr hw)
      (denseWatchLargeOk_of_red_agree hagr hwat)
  have hw'_leg : FullWitnessInv c F0 F_cur s'.core := hwf F0 F_cur hw_in (Nat.zero_le _)
  rcases hsc' with ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', hsc_eq⟩
  have hdm_eq : s'.core.dense_mode = 0#64 := hdm
  have hcl_bv : (toFullHdr c s').cur_level = 0#64 := by
    dsimp only [toFullHdr, s']; rw [hcl']; simp
  have hfr' : TransReductionFrame (toFullHdr c s) (toFullHdr c s') := by
    refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩, rfl, rfl, hdm_eq, hcl_bv, Nat.le_refl _⟩ <;>
      · dsimp only [toFullHdr, s']; rw [hsc_eq]
  have hws1' : (toArrVals s').work_stk1 = vs.work_stk1 := by
    have h1 : (toArrVals s').work_stk1 = s.scratch.work_stk1 := by
      dsimp only [toArrVals, s']; rw [hsc_eq]
    exact h1.trans (hagr .work_stk1 (by decide))
  have har' : (toArrVals s').arena = vs.arena := hagr .arena (by decide)
  have hflg' : (toArrVals s').flags = vs.flags := hagr .flags (by decide)
  have hfl' : (toFullHdr c s').fuel = (toFullHdr c s).fuel := rfl
  have hext' : FullExtScratchOk c s' := by
    refine ⟨fun i hi => ?_, hprs.1.2.symm ▸ hext.2⟩
    have hll_s : s'.scratch.last_learned = s.scratch.last_learned := hprs.1.1
    have har_s : s'.core.arena = s.core.arena := rfl
    have hal_s : s'.core.arena_len = s.core.arena_len := rfl
    have hrefs : fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core := by
      unfold fullArenaClauseRefsCore; rw [har_s, hal_s]
    change s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefsCore s'.core
    rw [hll_s, hrefs]; exact hext.1 i hi
  have hcx' : FullRedCtx c c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ transReductionArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨s', rfl, rfl, fun _ _ => rfl, hlen', hdm_eq, hcl0' ▸ Nat.zero_le _, hlm, hnd, hext',
      fun _ h1 _ => by omega, rfl⟩
  exact hQ (toFullHdr c s') (toArrVals s') _ m' hfr' har' hws1' hflg' hfl'
    (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' transReductionArrs)
    (coreWitnessInv_of_legacy hlen' hw'_leg) (denseWatchLargeOk_of_legacy hlen' hw'_leg.bcp_ok)
    hcx' (reclose_arrSet_ctx transReductionArrs_nodup rfl hm')

private theorem prioritizeBinaries_full_bridge {Γ : Env} {c : FullCfg}
    (hPri : Γ.Has "kissat_prioritize_binaries" Watch.Spec.fullPrioritizeBinariesM6Spec) :
    Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCtxSpec (FullRedCtx c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R_ctx, R, hb, hlens, hw, hwat, hcl0, hdm,
      ⟨s, rfl, rfl, hagr, hlen, _, hcl_le, hlm, hnd, hext, hfd, rfl⟩, hm, hQ⟩
  have hw_leg : FullWitnessInv c F0 F_cur s.core :=
    fullWitnessInv_of_core hlen hcl_le hfd (coreWitnessInv_of_red_agree hagr hw)
      (denseWatchLargeOk_of_red_agree hagr hwat)
  have hspW : FullSparseInvW c F0 F_cur s := ⟨hlen, hw_leg, hlm, hnd, hext, hdm⟩
  have hmem := open_fullMem_arrSet transReductionArrs_nodup hagr
    (by simpa only [sep_assoc] using hm)
  refine hPri (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hspW, hmem, ?_⟩
  intro ok wstk' scr' m' s' hspW' hm'
  have hhdr : toFullHdr c s = toFullHdr c s' := rfl
  have hcx' : FullRedCtx c c.hdr (toFullHdr c s) (toArrVals s')
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transReductionArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨s', rfl, rfl, fun _ _ => rfl, hspW'.1, hspW'.2.2.2.2.2, hspW'.2.1.cur_level_le, hspW'.2.2.1,
      hspW'.2.2.2.1, hspW'.2.2.2.2.1, hspW'.2.1.frame_dec_lt, rfl⟩
  refine hQ ok (toArrVals s') _ m' (hagr .arena (by decide)) (hagr .values (by decide))
    (hagr .flags (by decide)) (hagr .work_stk1 (by decide))
    (hhdr ▸ arrLensOk_of_legacy hspW'.1 transReductionArrs)
    (hhdr ▸ coreWitnessInv_of_legacy hspW'.1 hspW'.2.1)
    (hhdr ▸ denseWatchLargeOk_of_legacy hspW'.1 hspW'.2.1.bcp_ok) hcx' ?_
  rw [hhdr]
  exact reclose_arrSet_ctx transReductionArrs_nodup rfl hm'

private theorem searchPropagate_full_bridge {Γ : Env} {c : FullCfg}
    (hProp : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate"
      (searchPropagateRelCtxSpec
        (fun ext ext' =>
          M6HdrExtInitOk ext → M6HdrExtInitOk ext' ∧ Proof.Spec.M6ExtW2bPres ext ext')
        (FullRedCtx c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ext, vs, R_ctx, R, hm6, hb, hcap, hlens, hw, hwat, hcl0, hdm,
      ⟨s, rfl, rfl, hagr, hlen, _, hcl_le, hlm, hnd, hext, hfd, rfl⟩, hm, hQ⟩
  have hcl_s : s.core.cur_level = 0 := cur_level_eq_zero_of_hdr hlen hcl_le hcl0
  have hw_leg : FullWitnessInv c F0 F_cur s.core :=
    fullWitnessInv_of_core hlen hcl_le hfd (coreWitnessInv_of_red_agree hagr hw)
      (denseWatchLargeOk_of_red_agree hagr hwat)
  have hmem := open_fullM6HdrMem_arrSet transReductionArrs_nodup hagr
    (by simpa only [sep_assoc] using hm)
  refine hProp (c.hdr, ()) m Q X ⟨c, F0, F_cur, ext, s, R, rfl, hm6.cfg, hm6.len,
    hlen, hw_leg, hnd, hdm, hmem, ?_⟩
  intro r ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk' wlen'
    wu' fuel' ctype' cref' c0' c1' oom' sc' m' s' hext'_ok hext'_rel hlen' hw' _ _ hperm' hprs'
    _ hdl_eq _ _ hfl_le hr _ hr1 _ _ hm'
  have hfr' : TransReductionFrame (toFullHdr c s) (toFullHdr c s') := by
    refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩, rfl, rfl, hdm, hcl0, ?_⟩
    · dsimp only [toFullHdr, s']; rw [hprs'.1.2]
    · dsimp only [toFullHdr, s']; simp only [hdl_eq]
    · have hb_f := c.hmaxv; unfold dimacsBound at hb_f
      simpa only [toFullHdr, s'] using hfl_le
  have hal_s : (toFullHdr c s).arena_len.toNat = s.core.arena_len :=
    (hdr_toNat_eqs c s hlen).2.2.2.2.2.2.1
  have hperm_core : ArenaPermEq s.core.arena_len s.core.arena s'.core.arena := by
    refine ⟨?_, fun r hr => ?_⟩
    · rw [← hperm'.1, arenaClauseRefs_eq_legacy s'.core, arenaClauseRefs_eq_legacy s.core,
        hperm'.2.1]
    · rw [arenaClauseRefs_eq_legacy s.core] at hr
      exact hperm'.2.2 r hr
  have hperm_dense : ArenaPermEq (toFullHdr c s).arena_len.toNat vs.arena (toArrVals s').arena := by
    have ha1 : (toArrVals s).arena = vs.arena := hagr .arena (by decide)
    rw [hal_s, ← ha1]
    exact hperm_core
  have hws1' : (toArrVals s').work_stk1 = vs.work_stk1 :=
    hprs'.2.1.trans (hagr .work_stk1 (by decide))
  have hnd' : FullArenaVarsNodup s' :=
    arenaVarsNodup_to_legacy (hperm'.1 ▸ arenaPermEq_arenaVarsNodup hperm_core
      (arenaVarsNodup_of_legacy hnd))
  have hext_sc' : FullExtScratchOk c s' := by
    refine ⟨fun i hi => ?_, hprs'.1.2.symm ▸ hext.2⟩
    have hll_s : s'.scratch.last_learned = s.scratch.last_learned := hprs'.1.1
    have hrefs : fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core := hperm'.2.1
    change s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefsCore s'.core
    rw [hll_s, hrefs]; exact hext.1 i hi
  have hlm' : FullLitMarksClear c s' := ⟨hlm.1, hlm.2⟩
  have hcx' : FullRedCtx c c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ transReductionArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨s', rfl, rfl, fun _ _ => rfl, hlen', hdm, hw'.cur_level_le, hlm', hnd', hext_sc',
      hw'.frame_dec_lt, rfl⟩
  have hu' : r = 1#64 → F0.Unsat := fun h1 =>
    level0_unsat_of_conflict_okW hw' hcl_s (hr1 h1).2.2
  have hrel' : M6HdrExtInitOk ext → M6HdrExtInitOk ext' ∧ Proof.Spec.M6ExtW2bPres ext ext' :=
    hext'_rel
  exact hQ r (toFullHdr c s') ext' (toArrVals s') _ m' ⟨hm6.cfg, hext'_ok⟩ hrel' hfr'
    (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' transReductionArrs)
    (coreWitnessInv_of_legacy hlen' hw') (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    hperm_dense hws1' hr hu' hcx' (reclose_m6_arrSet_ctx transReductionArrs_nodup rfl hm')

private theorem defragVectors_full_bridge {Γ : Env} {c : FullCfg}
    (hDefrag : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec) :
    Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec (FullRedCtx c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R_ctx, R, hb, hlens, hw, hwat, hcl0, hdm,
      ⟨s, rfl, rfl, hagr, hlen, _, hcl_le, hlm, hnd, hext, hfd, rfl⟩, hm, hQ⟩
  have hw_leg : FullWitnessInv c F0 F_cur s.core :=
    fullWitnessInv_of_core hlen hcl_le hfd (coreWitnessInv_of_red_agree hagr hw)
      (denseWatchLargeOk_of_red_agree hagr hwat)
  have hmw_s : Proof.Spec.WatchesInv F_cur s.core := by
    have := hw_leg.watches
    dsimp only [toFullHdr] at hdm
    unfold Proof.Spec.ModeWatchesInv at this
    simp only [hdm, ↓reduceIte] at this
    exact this
  have hmem := open_fullMem_arrSet transReductionArrs_nodup hagr
    (by simpa only [sep_assoc] using hm)
  refine hDefrag (c.hdr, ()) m Q X ⟨c, s, R, rfl, hlen, hmw_s.layout, hmem, ?_⟩
  intro wvec' wstk' wlen' wsort' m' s' hlen' hlay' _ hslice' hm'
  have hmw'_leg : Proof.Spec.ModeWatchesInv F_cur s'.core :=
    fullWstackDefrag_preserves_modeWatchesInv hw_leg.watches hlay' rfl rfl (fun _ h => h) hslice'
  have hbcp'_leg : FullBcpInv s'.core :=
    { srch_ok := hw_leg.bcp_ok.srch_ok
      watch_ok := fun hdm' l hl => by
        obtain ⟨hsz, hpre⟩ := hslice' l hl
        have heq := (congrArg _ hsz).trans (watchLargePairs_congr hpre)
        dsimp only [WatchLargePairsOk] at heq ⊢
        change WatchLargePairsOk s'.core l
          (watchLargePairs wstk' (fullWatchOff s' l) (fullWatchSize s' l))
        unfold WatchLargePairsOk
        rw [heq]
        exact hw_leg.bcp_ok.watch_ok hdm' l hl }
  have hw'_leg : FullWitnessInv c F0 F_cur s'.core :=
    { hw_leg with
      arena := ⟨hw_leg.arena.len_ok, hw_leg.arena.refs_wf, hw_leg.arena.shrk_term,
        hw_leg.arena.lits_lt, hw_leg.arena.entails⟩
      watches := hmw'_leg
      bcp_ok := hbcp'_leg }
  have hfr' : TransReductionFrame (toFullHdr c s) (toFullHdr c s') :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hdm, hcl0, Nat.le_refl _⟩
  have hcx' : FullRedCtx c c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ transReductionArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨s', rfl, rfl, fun _ _ => rfl, hlen', hdm, hcl_le, hlm, hnd, hext, hfd, rfl⟩
  exact hQ (toFullHdr c s') (toArrVals s') _ m' hfr' (hagr .arena (by decide))
    (denseHdrBounds_of_legacy hlen') (arrLensOk_of_legacy hlen' transReductionArrs)
    (coreWitnessInv_of_legacy hlen' hw'_leg) (denseWatchLargeOk_of_legacy hlen' hbcp'_leg) hcx'
    (reclose_arrSet_ctx transReductionArrs_nodup rfl hm')

private theorem sortCandidates_full_bridge {Γ : Env} {c : FullCfg}
    (hSort : Γ.Has "kissat_transitive_sort_candidates" Spec.fullTransSortM6Spec) :
    Γ.Has "kissat_transitive_sort_candidates"
      (transitiveSortCandidatesCtxSpec (FullRedCtx c)) := by
  rintro ⟨hp_s, n_s, ⟨⟩⟩ m_s Q_s X_s
    ⟨h_s, vs_s, R_ctx_s, R_s, hb_s, hlens_s, ⟨F0_s, F_cur_s, hw_s, hwat_s⟩, hn_s, hcands_s,
      ⟨s_s, rfl, rfl, hagr_s, hlen_s, hdm_s, hcl_le_s, hlm_s, hnd_s, hext_s, hfd_s, rfl⟩,
      hm_s, hQ_s⟩
  have hcv_eq := (hdr_toNat_eqs c s_s hlen_s).2.2.2.2.2.1
  have hw_leg := fullWitnessInv_of_core hlen_s hcl_le_s hfd_s
    (coreWitnessInv_of_red_agree hagr_s hw_s) (denseWatchLargeOk_of_red_agree hagr_s hwat_s)
  have hsp_s : FullSparseInv c F0_s s_s :=
    ⟨⟨hlen_s, F_cur_s, hw_leg⟩, hlm_s, hnd_s, hext_s, hdm_s⟩
  have hmem := open_fullMem_arrSet transReductionArrs_nodup hagr_s
    (by simpa only [sep_assoc] using hm_s)
  refine hSort (c.hdr, n_s, ()) m_s Q_s X_s
    ⟨c, F0_s, s_s, R_s, rfl, hsp_s, hcv_eq ▸ hn_s, fun i hi => ?_, hmem, ?_⟩
  · have h1 := hcands_s i hi
    change ((vs_s.get .work_stk1)[i]?.getD 0#32).toNat < (toFullHdr c s_s).cur_vars.toNat at h1
    rw [← hagr_s .work_stk1 (by decide)] at h1
    exact hcv_eq ▸ h1
  · intro ws1' m' s' hlen_ws1' hsp' hcands' hm'
    have hhdr : toFullHdr c s' = toFullHdr c s_s := rfl
    have hws1_eq_len : ws1'.length = vs_s.work_stk1.length := by
      rw [hlen_ws1', ← hlen_s.scratch_ok.work_stk1_len]
      change ((toArrVals s_s).get .work_stk1).length = vs_s.work_stk1.length
      rw [hagr_s .work_stk1 (by decide)]; rfl
    have hagr' : ∀ a ∈ transReductionArrs, (toArrVals s') a = (vs_s.set .work_stk1 ws1') a := by
      intro a ha
      by_cases hws : a = .work_stk1
      · subst hws; rfl
      · rw [ArrVals.get_set_ne vs_s hws ws1']
        have heq : (toArrVals s') a = (toArrVals s_s) a := by
          cases a <;> first | exact absurd rfl hws | rfl
        exact heq.trans (hagr_s a ha)
    have hout' : ∀ a ∉ transReductionArrs, (toArrVals s') a = (toArrVals s_s) a := fun a ha => by
      have hne : a ≠ .work_stk1 := fun e => ha (e ▸ by decide)
      cases a <;> first | exact absurd rfl hne | rfl
    have hcx' : FullRedCtx c c.hdr (toFullHdr c s_s) (vs_s.set .work_stk1 ws1')
        (ArrSet (toFullHdr c s_s) (ArrayFieldTag.all.filter (· ∉ transReductionArrs))
          (toArrVals s_s) ⋆ c.pad) := by
      refine ⟨s', rfl, hhdr.symm, hagr', hsp'.1.1, hsp'.2.2.2.2, hcl_le_s, hsp'.2.1, hsp'.2.2.1,
        hsp'.2.2.2.1, hfd_s, ?_⟩
      rw [← hhdr]
      exact congrArg (· ⋆ c.pad) (ArrSet.congr_vals fun a ha => (hout' a (by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)).symm)
    refine hQ_s ws1' m' hws1_eq_len (fun i hi => hcv_eq.symm ▸ hcands' i hi) hcx' ?_
    rw [fullMem_carve_arrSet c s' transReductionArrs transReductionArrs_nodup] at hm'
    rw [hhdr] at hm'
    rw [ArrSet.congr_vals hagr', ArrSet.congr_vals fun a ha => hout' a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)] at hm'
    simpa only [sep_assoc] using hm'

private theorem reduceLiteral_full_bridge {Γ : Env} {c : FullCfg}
    (hLit : Γ.Has "kissat_transitive_reduce_literal" Spec.fullTransLitM6Spec) :
    ∀ vs_ref, Γ.Has "kissat_transitive_reduce_literal"
      (transitiveReduceLiteralModeCtxSpec false (FullRedCtx c) vs_ref) := by
  intro vs_ref ⟨hp_l, src_l, stop_l, ⟨⟩⟩ m_l Q_l X_l
    ⟨h_l, F0_l, F_c_l, vs_l, R_l, R_rest, hb_l, hl_l, hw_l, hwat_l, hcl0_l, hdm_l, hsrc_l,
      hvs_ar_eq,
      ⟨vs_f, R_r, hagr_f, har_f, hws1_f, hl_ex_f,
        ⟨s_l, h_hp_eq, h_hl_eq, hagr_s, hlen_l, hdm_s, hcl_le_l, hlm_l, hnd_l, hext_l, hfd_l,
          hR_r_eq⟩,
        hR_l_eq⟩,
      hm_l, hQ_l⟩
  subst h_hp_eq
  subst h_hl_eq
  rw [hR_l_eq, hR_r_eq] at hm_l
  have hagr_sl : ∀ a ∈ transLitArrs, (toArrVals s_l) a = vs_l a := fun a ha =>
    (hagr_s a (transLitArrs_subset_transReductionArrs ha)).trans (hagr_f a ha)
  have har_sl : (toArrVals s_l).arena = vs_l.arena :=
    (hagr_s .arena (by decide)).trans ((har_f vs_ref.arena rfl).trans hvs_ar_eq.symm)
  have hcl_s : s_l.core.cur_level = 0 := cur_level_eq_zero_of_hdr hlen_l hcl_le_l hcl0_l
  have hcv_eq := (hdr_toNat_eqs c s_l hlen_l).2.2.2.2.2.1
  have hwat_s : DenseWatchLargeOk (toFullHdr c s_l) (toArrVals s_l) :=
    denseWatchLargeOk_of_lit_agree hagr_sl har_sl hwat_l
  have hw_leg := fullWitnessInv_of_core hlen_l hcl_le_l hfd_l
    (coreWitnessInv_of_lit_agree hagr_sl har_sl hw_l) hwat_s
  have hsp_l : FullSparseInv c F0_l s_l :=
    ⟨⟨hlen_l, F_c_l, hw_leg⟩, hlm_l, hnd_l, hext_l, hdm_s⟩
  have hm_full : (FullMem c s_l ⋆ R_rest) m_l := by
    rw [fullMem_carve_arrSet c s_l transReductionArrs transReductionArrs_nodup,
      arrSet_transReduction_eq_lit_extra]
    rw [ArrSet.congr_vals hagr_sl]
    have h_ex_eq : ArrSet (toFullHdr c s_l) transRedExtraArrs (toArrVals s_l) =
        ArrSet (toFullHdr c s_l) transRedExtraArrs vs_f :=
      ArrSet.congr_vals fun a ha => hagr_s a (by
        have : transReductionArrs = transLitArrs ++ transRedExtraArrs := rfl
        rw [this, List.mem_append]; exact Or.inr ha)
    rw [h_ex_eq]
    simpa only [sep_assoc] using hm_l
  refine hLit (c.hdr, src_l, stop_l, ()) m_l Q_l X_l
    ⟨c, F0_l, s_l, R_rest, rfl, hsp_l, hcl_s, hcv_eq.symm ▸ hsrc_l, hm_full, ?_⟩
  intro ok s' m' hsp' hcl0' hcv' hfl' hws1' hu' hm'
  obtain ⟨⟨hlen', ⟨F_cur', hw'⟩⟩, hlm', hnd', hext', hdm'⟩ := hsp'
  have hcl_bv' : (toFullHdr c s').cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0']
  have hbase' : TransRedLoopBase (toFullHdr c s_l) (toFullHdr c s') :=
    { cfg := rfl
      cur_vars := by dsimp only [toFullHdr]; rw [hcv']
      dense_mode := hdm'
      cur_level_zero := hcl_bv'
      fuel_le := by dsimp only [toFullHdr]; rw [hfl']; exact Nat.le_refl _ }
  have hws1_ref' : (toArrVals s').work_stk1 = vs_ref.work_stk1 := by
    change s'.scratch.work_stk1 = vs_ref.work_stk1
    rw [hws1']
    have h1 : (toArrVals s_l).work_stk1 = vs_f.work_stk1 := hagr_s .work_stk1 (by decide)
    exact h1.trans hws1_f
  have hset_eq : (toArrVals s').set .arena (toArrVals s').arena = toArrVals s' := by
    apply ArrVals.ext; intro a; cases a <;> rfl
  have hw_c' : CoreWitnessInv F0_l F_cur' (toFullHdr c s')
      ((toArrVals s').set .arena (toArrVals s').arena) := by
    rw [hset_eq]; exact coreWitnessInv_of_legacy hlen' hw'
  have hwat_c' : DenseWatchLargeOk (toFullHdr c s')
      ((toArrVals s').set .arena (toArrVals s').arena) := by
    rw [hset_eq]; exact denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok
  have hcx_r' : FullRedCtx c c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ transReductionArrs))
        (toArrVals s') ⋆ c.pad) :=
    ⟨s', rfl, rfl, fun _ _ => rfl, hlen', hdm', hw'.cur_level_le, hlm', hnd', hext',
      hw'.frame_dec_lt, rfl⟩
  have hcx_l' : liftTransLitModeCtx (FullRedCtx c) (some (toArrVals s').arena) vs_ref.work_stk1
      c.hdr (toFullHdr c s') (toArrVals s')
      (ArrSet (toFullHdr c s') transRedExtraArrs (toArrVals s') ⋆
        (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ transReductionArrs))
          (toArrVals s') ⋆ c.pad)) :=
    ⟨toArrVals s', _, fun _ _ => rfl, fun _ heq => Option.some.inj heq, hws1_ref',
      arrLensOk_of_legacy hlen' transRedExtraArrs, hcx_r', rfl⟩
  refine hQ_l ok (toFullHdr c s') (toArrVals s') (toArrVals s').arena F_cur' _ m'
    hbase' (fun h => by cases h) (denseHdrBounds_of_legacy hlen')
    (arrLensOk_of_legacy hlen' transLitArrs) hw_c' hwat_c' hu' hcx_l' ?_
  rw [fullMem_carve_arrSet c s' transReductionArrs transReductionArrs_nodup,
    arrSet_transReduction_eq_lit_extra] at hm'
  simpa only [sep_assoc] using hm'

/-! ## 2. Segment Export Proofs (`Proof.Transitive.Cert` Shells) -/

/-- Bridges `Proofs.Transitive.kissat_transitive_reduction_wp_mode` (`strict = false`) to
`Proof.Transitive.Spec.fullTransitiveM6Spec`. -/
public theorem kissat_transitive_reduction_full_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" fullBacktrackSpec)
    (hPri : Γ.Has "kissat_prioritize_binaries" Watch.Spec.fullPrioritizeBinariesM6Spec)
    (hSort : Γ.Has "kissat_transitive_sort_candidates" Spec.fullTransSortM6Spec)
    (hLit : Γ.Has "kissat_transitive_reduce_literal" Spec.fullTransLitM6Spec)
    (hProp : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec) :
    ∀ a m Q X, Spec.fullTransitiveM6Spec a m Q X →
      Func.wp Γ Src.Transitive.kissat_transitive_reduction_body a m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨c, F0, ext, s, R, rfl, hcfg, hext, hsp, hm, hQ⟩
  obtain ⟨⟨hlen, ⟨F_cur, hw0⟩⟩, hlm, hnd, hext_ok, hdm⟩ := hsp
  rw [fullM6HdrMem_eq_hdr,
    fullArrs_carve_arrSet c s transReductionArrs transReductionArrs_nodup] at hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at hm
  have hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      ArrSet (toFullHdr c s) transReductionArrs (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transReductionArrs))
        (toArrVals s) ⋆ c.pad) ⋆ R) m := by
    simpa only [sep_assoc] using hm
  refine kissat_transitive_reduction_wp_mode (strict := false)
    (fun ext hi => ⟨hi, Proof.Spec.M6ExtW2bPres.refl ext⟩)
    (fun h12 h23 hi =>
      let ⟨hi2, w12⟩ := h12 hi
      let ⟨hi3, w23⟩ := h23 hi2
      ⟨hi3, Proof.Spec.M6ExtW2bPres.trans w12 w23⟩)
    (transRedCtxOk_full c)
    (backtrack_full_bridge hBt) (prioritizeBinaries_full_bridge hPri)
    (sortCandidates_full_bridge hSort) (reduceLiteral_full_bridge hLit)
    (searchPropagate_full_bridge hProp) (defragVectors_full_bridge hDefrag)
    (c.hdr, tick_lim, ()) m Q X
    ⟨toFullHdr c s, F0, F_cur, ext, toArrVals s, _, R,
      m6Geom_of_legacy hcfg hext, denseHdrBounds_of_legacy hlen, denseM6CapBounds_of_legacy hlen,
      arrLensOk_of_legacy hlen transReductionArrs, coreWitnessInv_of_legacy hlen hw0,
      denseWatchLargeOk_of_legacy hlen hw0.bcp_ok, hdm,
      ⟨s, rfl, rfl, fun _ _ => rfl, hlen, hdm, hw0.cur_level_le, hlm, hnd, hext_ok,
        hw0.frame_dec_lt, rfl⟩,
      hm',
      fun r h' ext' vs' F_cur' R_ctx' m' hm6' hrel' hbase' hpr' _ hb' hlens' hw' hwat' hr hu hcx'
        hm' => ?_⟩
  rcases hcx' with ⟨s', _, rfl, hagr', hlen', hdm', hcl_le', hlm', hnd', hext_ok', hfd', rfl⟩
  have hcl' : s'.core.cur_level = 0 :=
    cur_level_eq_zero_of_hdr hlen' hcl_le' hbase'.cur_level_zero
  have hw'_leg : FullWitnessInv c F0 F_cur' s'.core :=
    fullWitnessInv_of_core hlen' hcl_le' hfd' (coreWitnessInv_of_red_agree hagr' hw')
      (denseWatchLargeOk_of_red_agree hagr' hwat')
  have hsp' : FullSparseInv c F0 s' :=
    ⟨⟨hlen', F_cur', hw'_leg⟩, hlm', hnd', hext_ok', hdm'⟩
  have hext_post : M6HdrExtOk ext' ∧
      (M6HdrExtInitOk ext → M6HdrExtInitOk ext' ∧ Proof.Spec.M6ExtW2bPres ext ext') :=
    ⟨hm6'.len, hrel'⟩
  have hpr_s : s'.core.probing = s.core.probing := hpr'
  refine hQ r ext' s' m' hext_post hsp' (fun _ => hcl') hpr_s ⟨hcl', hpr_s⟩ ?_ hr hu ?_
  · have hfl_s := hbase'.fuel_le
    simpa only [toFullHdr] using hfl_s
  · rw [fullM6HdrMem_eq_hdr,
      fullArrs_carve_arrSet c s' transReductionArrs transReductionArrs_nodup, hsub]
    rw [ArrSet.congr_vals hagr']
    simpa only [sep_assoc] using hm'

/-- Bridges `Proofs.Transitive.kissat_transitive_reduce_literal_wp_ctx` to
`Proof.Transitive.Spec.fullTransLitM6Spec`. -/
public theorem kissat_transitive_reduce_literal_full_wp (Γ : Env)
    (hDel : Γ.Has "kissat_remove_binary_watch" fullDeleteBinSideSpec)
    (hAu : Γ.Has "kissat_assign_unit" fullAddUnitSpec) :
    ∀ a m Q X, Spec.fullTransLitM6Spec a m Q X →
      Func.wp Γ Src.Transitive.kissat_transitive_reduce_literal_body a m Q X := by
  rintro ⟨hp, src, stop_early, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hsp, hcl0, hsrc_lt, hm, hQ⟩
  obtain ⟨⟨hlen, ⟨F_cur, hw0⟩⟩, hlm, hnd, hext, hdm⟩ := hsp
  have hcv := (hdr_toNat_eqs c s hlen).2.2.2.2.2.1
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  rw [fullMem_carve_arrSet c s transLitArrs transLitArrs_nodup] at hm
  have hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) transLitArrs (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ transLitArrs)) (toArrVals s) ⋆
        c.pad) ⋆ R) m := by
    simpa only [sep_assoc] using hm
  refine kissat_transitive_reduce_literal_wp_ctx
    (transLitCtxOk_full c s.core.arena s.scratch.work_stk1)
    (removeBinWatch_full_bridge hDel) (assignUnit_full_bridge hAu)
    (c.hdr, src, stop_early, ()) m Q X
    ⟨toFullHdr c s, F0, F_cur, toArrVals s, _, R,
      denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen transLitArrs,
      coreWitnessInv_of_legacy hlen hw0, denseWatchLargeOk_of_legacy hlen hw0.bcp_ok, hcl_bv,
      hdm, hcv.symm ▸ hsrc_lt,
      ⟨s, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, hlen, hcl0, hlm, hnd, hext, rfl⟩, hm',
      fun ok h' vs' R_ctx' m' hfr' har' hb' hlens' hw' hwat' hu' hcx' hm' => ?_⟩
  rcases hcx' with
    ⟨s', _, rfl, hagr', har_s', hvs_ar', hws1', hlen', hcl0', hlm', hnd', hext', rfl⟩
  have hwat_s' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') :=
    denseWatchLargeOk_of_lit_agree hagr' (har_s'.trans hvs_ar'.symm) hwat'
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core hlen' (hcl0' ▸ Nat.zero_le _) (fun _ h1 _ => by omega)
      (coreWitnessInv_of_lit_agree hagr' (har_s'.trans hvs_ar'.symm) hw') hwat_s'
  have hsp' : FullSparseInv c F0 s' :=
    ⟨⟨hlen', F_cur, hw_leg⟩, hlm', hnd', hext', hfr'.dense_mode⟩
  have hcv' : s'.core.cur_vars = s.core.cur_vars := by
    have h1 := (hdr_toNat_eqs c s' hlen').2.2.2.2.2.1
    rw [← h1, hfr'.hdr.cur_vars, hcv]
  exact hQ ok s' m' hsp' hcl0' hcv' hfr'.fuel hws1' hu'
    (open_fullMem_arrSet transLitArrs_nodup hagr' (by simpa only [sep_assoc] using hm'))

/-- Bridges `Proofs.Transitive.kissat_transitive_sort_candidates_wp` to
`Proof.Transitive.Spec.fullTransSortM6Spec`. -/
public theorem kissat_transitive_sort_candidates_full_wp (Γ : Env) :
    ∀ a m Q X, Spec.fullTransSortM6Spec a m Q X →
      Func.wp Γ Src.Transitive.kissat_transitive_sort_candidates_body a m Q X := by
  rintro ⟨hp, n, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hsp, hn_le, hok0, hm, hQ⟩
  obtain ⟨⟨hlen, ⟨F_cur, hw0⟩⟩, hlm, hnd, hext_ok, hdm_zero⟩ := hsp
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv := hlen.core_ok.cur_vars_le
  have hws1_len := hlen.scratch_ok.work_stk1_len
  have hsc_len := hlen.scratch_ok.score_len
  have hqs_len := hlen.scratch_ok.q_stamp_len
  have hok : TransSortOk s.scratch.work_stk1 s.scratch.score s.scratch.q_stamp n :=
    { n_le := by omega
      ws1_lt := by omega
      sc_lt := by omega
      qs_lt := by omega
      cands_lt_sc := fun i hi => by have := hok0 i hi; omega
      cands_lt_qs := fun i hi => by have := hok0 i hi; omega }
  legacy_open [.work_stk1, .score, .q_stamp] at hm
  refine kissat_transitive_sort_candidates_wp Γ (c.hdr, n, ()) m Q X
    ⟨toFullHdr c s, s.scratch.work_stk1, s.scratch.score, s.scratch.q_stamp,
      hole c s [.work_stk1, .score, .q_stamp] ⋆ R, hok, ?_, ?_⟩
  · simp only [sep_assoc] at hm ⊢; exact hm
  · intro ws1' m' hlen_ws1' hsub' hm'
    let s' : FullState := { s with scratch := { s.scratch with work_stk1 := ws1' } }
    have hws1_eq : ws1'.length = 2 * c.max_vars := hlen_ws1'.trans hws1_len
    have hlen' : s'.LengthsOk c :=
      ⟨hlen.core_ok, { hlen.scratch_ok with work_stk1_len := hws1_eq }⟩
    have hsp' : FullSparseInv c F0 s' :=
      ⟨⟨hlen', F_cur, hw0⟩, hlm, hnd, hext_ok, hdm_zero⟩
    refine hQ ws1' m' hws1_eq hsp' (hsub'.lt_bound hok0) ?_
    legacy_close [.work_stk1, .score, .q_stamp] (s := s') at hm'

end LeanQbe.T.Examples.Kissat.Proof.Transitive
