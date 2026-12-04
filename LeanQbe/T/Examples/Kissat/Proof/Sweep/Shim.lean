/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_partition
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proof.Sweep.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Kitten.Layout
import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefineBase
import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefine
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Spec Bridges for `Sweep` (`Proof.Sweep.Shim`)

Refinement bridges from `Proof.Sweep.Spec.*` (`FullMem`) to canonical FrameCalc specs in
`Spec.Sweep.*` for `kissat_sweep_refine_partition` plus `kittenMaxVars_le_m6`, retiring `WpPart1`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Sweep.Shim

open Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Kitten
open LeanQbe.T.Examples.Kissat.Proof.Sweep.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Header & `ArrSet` Helpers -/

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem hdr_toNat_eqs (c : FullCfg) (s : FullState) (hlen : s.LengthsOk c) :
    let h := toFullHdr c s
    h.max_vars.toNat = c.max_vars ∧ h.arena_cap.toNat = c.arena_cap ∧
    h.wcap.toNat = c.wcap ∧ h.red_cap.toNat = c.red_cap ∧
    h.scratch_cap.toNat = c.scratch_cap ∧ h.cur_vars.toNat = s.core.cur_vars ∧
    h.arena_len.toNat = s.core.arena_len ∧ h.wlen.toNat = s.core.wlen ∧
    h.trail_end.toNat = s.core.trail_end ∧ h.propagated.toNat = s.core.propagated := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  have hr := c.hred; have hs := c.hscr; unfold dimacsBound at hm ha hw hr hs
  have hcv := hlen.core_ok.cur_vars_le; have hal := hlen.core_ok.arena_len_le
  have hwl := hlen.core_ok.wlen_le; have hte := hlen.core_ok.trail_end_le
  have hpr := hlen.core_ok.propagated_le; dsimp only [toFullHdr]
  refine ⟨ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega),
    ofNat64_toNat_of_lt (by omega), ofNat64_toNat_of_lt (by omega)⟩

private theorem k6MinScr_of_k6MaxV_pos {cap : Nat} (hpos : 0 < k6MaxV cap) :
    k6MinScr ≤ cap := by
  by_cases h : k6MinScr ≤ cap
  · exact h
  · exfalso; have hz := k6MaxV_eq_zero (Nat.lt_of_not_le h); omega

private theorem arrLensOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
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
  cases a <;> dsimp only [toArrVals, ArrVals.get, expectedArrLen] <;>
    (try rw [hmv]) <;> (try rw [hac]) <;> (try rw [hwc]) <;> (try rw [hrc]) <;>
    (try rw [hsc]) <;> (try rw [hmd]) <;> (try rw [hdc]) <;> (try rw [hec]) <;> first
      | exact hlen.core_ok.vals_len | exact hlen.core_ok.lit_mark_len | exact hlen.core_ok.mrk_len
      | exact hlen.core_ok.flags_len | exact hlen.core_ok.lvl_len | exact hlen.core_ok.rsns_len
      | exact hlen.core_ok.trl_len | exact hlen.core_ok.trail_pos_len
      | exact hlen.core_ok.tmp_len_arr | exact hlen.core_ok.min_clr_len_arr
      | exact hlen.core_ok.frame_trail_len | exact hlen.core_ok.frame_dec_len
      | exact hlen.core_ok.wvec_len | exact hlen.core_ok.repr_len | exact hlen.core_ok.min_stk_len
      | exact hlen.core_ok.arena_len_arr | exact hlen.core_ok.wstk_len_arr
      | exact hlen.scratch_ok.walk_vals_len | exact hlen.scratch_ok.phases_len
      | exact hlen.scratch_ok.phases_target_len | exact hlen.scratch_ok.phases_best_len
      | exact hlen.scratch_ok.walk_best_len | exact hlen.scratch_ok.heap_len_arr
      | exact hlen.scratch_ok.pos_len | exact hlen.scratch_ok.shrink_stk_len
      | exact hlen.scratch_ok.q_prev_len | exact hlen.scratch_ok.q_next_len
      | exact hlen.scratch_ok.q_stamp_len | exact hlen.scratch_ok.wsort_len
      | exact hlen.scratch_ok.work_stk1_len | exact hlen.scratch_ok.work_stk2_len
      | exact hlen.scratch_ok.tarjan_mark_len | exact hlen.scratch_ok.tarjan_reach_len
      | exact hlen.scratch_ok.score_len | exact hlen.scratch_ok.sim_sig_len
      | exact hlen.scratch_ok.glue_used_len | exact hlen.scratch_ok.last_learned_len
      | exact hlen.scratch_ok.delayed_len_arr | exact hlen.scratch_ok.red_refs_len
      | exact hlen.scratch_ok.extend_stk_len | exact hlen.scratch_ok.scratch_buf_len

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

/-! ## 2. Public Bridges (`kittenMaxVars_le_m6` + `kissat_sweep_refine_partition`) -/

/-- Exact bridge from `Spec.Kitten.kittenMaxVarsSpec` to `Proof.Kitten.Spec.m6MaxVSpec`. -/
public theorem kittenMaxVars_le_m6 :
    Spec.Kitten.kittenMaxVarsSpec.Le Proof.Kitten.Spec.m6MaxVSpec :=
  Proof.Kitten.kittenMaxVarsSpec_le_m6

/-- `10/20`: `kissat_sweep_refine_partition` (`6`-array `ArrSet` entailment). -/
public theorem sweepRefinePart_legacy_le :
    fullM6RefinePartitionSpec.Le Spec.Sweep.sweepRefinePartSpec := by
  rintro ⟨hp, nv, ncls, ⟨⟩⟩ m Q X
    ⟨c, s, L, R, rfl, hlen, hLs, hLm, heff, hnv, hnv1, hnc, hws, hpart, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hge := k6MinScr_of_k6MaxV_pos (by rw [← hLm]; have := L.hmaxV.1; omega)
  have hLeq : L = k6LayoutOfCap c.scratch_cap hge c.hscr :=
    (k6LayoutOfCap_eq hLs hLm hge c.hscr).symm
  have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  have heff' : swpValidEffV (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat).maxV
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        (toArrVals s).scratch_buf).max_v.toNat := by
    rw [← hkL, ← toKittenState_ofScratch]; exact heff
  have hnv' : nv.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        (toArrVals s).scratch_buf).max_v.toNat := by
    rw [← hkL, ← toKittenState_ofScratch]; exact hnv
  rw [fullMem_carve_arrSet c s sweepRefinePartArrs sweepRefinePartArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepRefinePartArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hsc ▸ c.hscr, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    arrLensOk_of_legacy hlen sweepRefinePartArrs, heff', hnv', hmv ▸ hnv1, hmv ▸ hnc,
    fun i hi => hcv.symm ▸ hws i hi, hpart, by simpa only [sep_assoc] using hm, ?_⟩
  intro new_n scr' sstk' wsort' m'
  dsimp only
  intro hscr' hsstk' hwsort' hpref' hncls' hpart' hm'
  let s' : FullState :=
    { s with scratch :=
      { s.scratch with scratch_buf := scr', shrink_stk := sstk', wsort := wsort' } }
  have hscr_len : scr'.length = c.scratch_cap := hsc ▸ hscr'
  have hin : ∀ a ∈ sweepRefinePartArrs,
      (toArrVals s') a =
        ({ toArrVals s with scratch_buf := scr', shrink_stk := sstk', wsort := wsort' }) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ sweepRefinePartArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hpref_leg : ∀ i < c.scratch_cap, i < k6PhtNext ∨ L.phtMerged ≤ i →
      scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi hor => by
    refine hpref' i (hsc ▸ hi) ?_
    dsimp only [K6Layout.phtMerged, KittenLayout.phtMerged, toKittenLayout, swpPhtNext,
      k6PhtNext] at hkL hor ⊢
    rcases hor with hlt | hle
    · exact .inl hlt
    · exact .inr
        (by have := congrArg KittenLayout.maxV hkL; dsimp only at this; rw [← this]; exact hle)
  exact hQ new_n scr' sstk' wsort' m' hscr_len (hmv ▸ hsstk') (hmv ▸ hwsort') hpref_leg
    (hmv ▸ hncls') hpart'
    (close_fullMem_arrSet (s := s) (s' := s') sweepRefinePartArrs_nodup rfl (FullHdr.CfgEq.refl _)
      hin hout hm')

end LeanQbe.T.Examples.Kissat.Proof.Sweep.Shim
