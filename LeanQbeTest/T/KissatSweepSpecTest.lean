/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.KissatSweepSpecBase
import LeanQbe.T.Examples.Kissat.Spec.Sweep
import LeanQbe.T.Examples.Kissat.Src.Sweep
import LeanQbe.T.Examples.Kissat.Proofs.Sweep
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_add_cone
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_signatures
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_randomize_phases
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_solve
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_flip_round
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_simulate
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_rearm
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_build_partition_table
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_extract_partition_table
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_partition
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_backbone_units
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_equivalence_classes
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_arena
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_literal
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_dense_substitute
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variable
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_candidate_sift
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_collect_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variables
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep
import LeanQbe.T.Examples.Kissat.Proof.Sweep.Spec
import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefine
import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefineBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity & Legacy Entailment Verification for `Spec.Sweep` (`KissatSweepSpecTest`)

Verifies:
1. `Spec.Sweep.specs.length = Src.Sweep.fns.length` (`20`) and signature parity (`specs_sigs`).
2. `LegacyBridge` / `LegacyBridgeArrSet` entailment (`oldSpec.Le newSpec`) across all `20`
   functions in `Src.Sweep.fns`, plus row-wise `sweep_specRowsLe : SpecRowsLe` between
   `Proof.Sweep.Spec.specs` and `Spec.Sweep.specs`.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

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

/-! ## 1. Table Length & Signature Parity (`20` Functions) -/

theorem sweep_specs_length :
    Spec.Sweep.specs.length = Src.Sweep.fns.length := rfl

theorem sweep_specs_sigs :
    Spec.Sweep.specs.map SpecEntry.sig = Src.Sweep.fns.map Fn.sig := rfl

/-! ## 2. All `20` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0/20`: `kissat_sweep_add_cone` (`10`-array `ArrSet` entailment). -/
theorem sweepCone_legacy_le :
    Proof.Sweep.Spec.fullM6SweepConeSpec.Le Spec.Sweep.sweepConeSpec := by
  rintro ⟨hp, root_v, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hmin, hrv, htmk, hL0, hm, hQ⟩
  rcases hL0 with ⟨L0, hL0s, hL0m, hhwm0⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hd.1
  have hLeq0 : L0 = k6LayoutOfCap c.scratch_cap hmin c.hscr :=
    (k6LayoutOfCap_eq hL0s hL0m hmin c.hscr).symm
  have hkL0 : toKittenLayout L0 = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq0]; exact toKittenLayout_k6LayoutOfCap hmin c.hscr
  have hhwm_st : KittenHwmClean (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
      ((toArrVals s).glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        (toArrVals s).scratch_buf) := by
    rw [← hkL0, ← toKittenState_ofScratch]; exact k6HwmClean_iff.mp hhwm0
  rw [fullMem_carve_arrSet c s sweepConeArrs sweepConeArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepConeArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepHdrBounds_of_legacy hd.1, hsc.symm ▸ hmin, sweepDenseInvW_of_legacy hd,
    arrLensOk_of_legacy hd.1 sweepConeArrs, hcv.symm ▸ hrv, hcv.symm ▸ htmk, hhwm_st,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m'
  dsimp only
  intro hh_eq hout_vs hva_eq hfl_eq hwv_eq har_eq hws_eq hd' hlens' hcone' hnc hrat hgu'
    hhwm' hnvbd htmk' hm'
  subst hh_eq
  let s' : FullState :=
    { s with
      core := { s.core with tmp := vs'.tmp_lits }
      scratch :=
        { s.scratch with
          work_stk1 := vs'.work_stk1, tarjan_mark := vs'.tarjan_mark,
          scratch_buf := vs'.scratch_buf, glue_used := vs'.glue_used } }
  have hin : ∀ a ∈ sweepConeArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact hva_eq.symm | exact hfl_eq.symm | exact hwv_eq.symm |
      exact har_eq.symm | exact hws_eq.symm | exact absurd ha (by decide)
  have hout : ∀ a ∉ sweepConeArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have h_get : ∀ a : ArrayFieldTag, (toArrVals s') a = vs' a := fun a => by
    by_cases hm_tag : a ∈ sweepConeArrs
    · exact hin a hm_tag
    · exact (hout a hm_tag).trans (hout_vs a hm_tag).symm
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hlens_orig := arrLensOk_of_legacy hd.1 sweepConeArrs
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length := by
      intro st; cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm_tag : a.toTag ∈ sweepConeArrs
    · rw [hin a.toTag hm_tag, hlens' a.toTag hm_tag, ← hlens_orig a.toTag hm_tag]
    · rw [hout a.toTag hm_tag]
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hd.1 harr (Nat.le_refl _) hd.1.core_ok.cur_vars_le
      hd.1.core_ok.arena_len_le hd.1.core_ok.wlen_le hd.1.core_ok.trail_end_le
      hd.1.core_ok.propagated_le hd.1.core_ok.tmp_len_le hd.1.core_ok.min_clr_len_le
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core_level0 hlen' hd.2.2.2.2.2.1 (fun h0 => absurd h0 hd.2.2.2.2.2.2) (by
      rw [hhdr]
      exact coreWitnessInv_congr_vals (h_get .values) (h_get .level) (h_get .reason)
        (h_get .trail) (h_get .trail_pos) (h_get .frame_trail) (h_get .watch_vec)
        (h_get .arena) (h_get .watch_stk) hd'.witness)
  have hrefs : fullArenaClauseRefs s' = fullArenaClauseRefs s := rfl
  have hext' : FullExtScratchOk c s' :=
    ⟨fun i hi => by have := hd.2.2.2.2.1.1 i hi; simpa only [s', hrefs] using this, hd.2.2.2.2.1.2⟩
  have hd_leg' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hd.2.2.1, hd.2.2.2.1, hext', hd.2.2.2.2.2.1, hd.2.2.2.2.2.2⟩
  have hcone_leg := sweepConeOk_to_legacy hlen' (hsc ▸ c.hscr)
    (hhdr ▸ sweepConeOk_congr_vals (h_get .work_stk1) (h_get .scratch_buf) hcone')
  have hL' : ∃ L : K6Layout, L.scrLen = c.scratch_cap ∧ L.maxV = k6MaxV c.scratch_cap ∧
      K6HwmClean L (vs'.glue_used[33]?.getD 0#32) (k6StateOfScratch L vs'.scratch_buf) ∧
      (2 ≤ (r &&& 0xFFFF#64).toNat →
        vs'.glue_used[33]? = some 0xFFFFFFFF#32 ∨
        (r &&& 0xFFFF#64).toNat ≤ (vs'.glue_used[33]?.getD 0#32).toNat) := by
    let L := k6LayoutOfCap c.scratch_cap hmin c.hscr
    have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
      rw [hsc]; exact toKittenLayout_k6LayoutOfCap hmin c.hscr
    refine ⟨L, k6LayoutOfCap_scrLen hmin c.hscr, rfl, ?_, hnvbd⟩
    rw [k6HwmClean_iff, toKittenState_ofScratch, hkL]; exact hhwm'
  exact hQ r vs'.tmp_lits vs'.work_stk1 vs'.tarjan_mark vs'.scratch_buf vs'.glue_used m'
    hd_leg' rfl rfl rfl rfl hcone_leg (by rw [k6MaxV_eq_kittenMaxVars, ← hsc]; exact hnc) hrat
    hgu' hL' (by rw [← hcv]; exact htmk')
    (close_fullMem_arrSet sweepConeArrs_nodup hhdr (FullHdr.CfgEq.refl _) hin hout hm')

/-- `1/20`: `kissat_sweep_refine_signatures` (`3`-array `ArrSet` entailment). -/
theorem sweepRefineSig_legacy_le :
    Proof.Sweep.Spec.fullM6SweepRefineSigSpec.Le Spec.Sweep.sweepRefineSigSpec := by
  rintro ⟨hp, nv, _bit_idx, ⟨⟩⟩ m Q X
    ⟨c, s, L, R, rfl, hlen, hLs, hLm, heff, hnv, hnv2, hws, hm, hQ⟩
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
  rw [fullMem_carve_arrSet c s sweepSimArrs sweepSimArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepSimArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hsc ▸ c.hscr, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    arrLensOk_of_legacy hlen sweepSimArrs, heff', hnv', hmv ▸ hnv2,
    fun i hi => hcv.symm ▸ hws i hi, by simpa only [sep_assoc] using hm, ?_⟩
  intro sig' m' hsig' hm'
  let s' : FullState := { s with scratch := { s.scratch with sim_sig := sig' } }
  have hin : ∀ a ∈ sweepSimArrs, (toArrVals s') a = ({ toArrVals s with sim_sig := sig' }) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ sweepSimArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  exact hQ sig' m' (hmv ▸ hsig')
    (close_fullMem_arrSet (s := s) (s' := s') sweepSimArrs_nodup rfl (FullHdr.CfgEq.refl _)
      hin hout hm')

/-- `2/20`: `kissat_sweep_randomize_phases` (`scratch_buf`-only entailment). -/
theorem sweepRandPhases_legacy_le :
    Proof.Sweep.Spec.fullM6SweepRandPhasesSpec.Le Spec.Sweep.sweepRandPhasesSpec := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨c, s, P, L, R, rfl, hlen, hLs, hLm, hki, hnv, hm, hQ⟩
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hge := kittenMinScr_of_k6Inv hLs hLm hki
  have hLeq : L = k6LayoutOfCap c.scratch_cap hge c.hscr :=
    (k6LayoutOfCap_eq hLs hLm hge c.hscr).symm
  have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  have hki' : KittenInv (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat) P
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hkL, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hki
  have hnv' : (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
      s.scratch.scratch_buf).nv = nv := by
    rw [← hkL, ← toKittenState_ofScratch]; exact hnv
  legacy_open [.scratch_buf] at hm
  change (Eq ((toFullHdr c s).At c.hdr) ⋆
    (@array i32 (toFullHdr c s).scratch_buf s.scratch.scratch_buf ⋆
      (hole c s [.scratch_buf] ⋆ R))) m at hm
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, P, hole c s [.scratch_buf] ⋆ R,
    hsc ▸ c.hscr, hsc.symm ▸ hlen.scratch_ok.scratch_buf_len, hki', hnv',
    by simpa only [sep_assoc] using hm, ?_⟩
  intro scr' m'
  dsimp only
  intro hscr' hpref' hki_st hnv_st htail_st hnass_st hass_st hneq_st hm'
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hscr_len : scr'.length = c.scratch_cap := hsc ▸ hscr'
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen (fun a => by
      cases a <;> first | exact hscr_len.trans hlen.scratch_ok.scratch_buf_len.symm | rfl)
      (Nat.le_refl _) hlen.core_ok.cur_vars_le hlen.core_ok.arena_len_le hlen.core_ok.wlen_le
      hlen.core_ok.trail_end_le hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le
      hlen.core_ok.min_clr_len_le
  have hpref_leg : ∀ i < L.k6Base, scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi =>
    hpref' i (by rw [← hkL]; exact hi)
  have hki_leg : K6Inv L P (k6StateOfScratch L scr') := by
    rw [k6Inv_iff, toKittenState_ofScratch, hkL]; exact hki_st
  have hnv_leg : (k6StateOfScratch L scr').nv = nv := by
    have := hnv_st; rw [← hkL, ← toKittenState_ofScratch] at this; exact this
  have htail_leg :
      K6TailEq L (k6StateOfScratch L s.scratch.scratch_buf) (k6StateOfScratch L scr') := by
    change kittenTailEq (toKittenLayout L)
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf))
      (toKittenState (k6StateOfScratch L scr'))
    rw [hkL, toKittenState_ofScratch, toKittenState_ofScratch, hkL]; exact htail_st
  have hnass_leg : (k6StateOfScratch L scr').nassump =
      (k6StateOfScratch L s.scratch.scratch_buf).nassump := by
    have := hnass_st; rw [← hkL, ← toKittenState_ofScratch, ← toKittenState_ofScratch] at this
    exact this
  have hass_leg : k6AssumpLitsS L scr' = k6AssumpLitsS L s.scratch.scratch_buf := by
    change kittenAssumpLits (toKittenState (k6StateOfScratch L scr')) =
      kittenAssumpLits (toKittenState (k6StateOfScratch L s.scratch.scratch_buf))
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hkL]; exact hass_st
  have hneq_leg :
      (k6StateOfScratch L scr').neq = (k6StateOfScratch L s.scratch.scratch_buf).neq := by
    have := hneq_st; rw [← hkL, ← toKittenState_ofScratch, ← toKittenState_ofScratch] at this
    exact this
  refine hQ scr' m' hlen' hpref_leg hki_leg hnv_leg htail_leg hnass_leg hass_leg hneq_leg ?_
  legacy_close [.scratch_buf] (s := s') at hm'

/-- `3/20`: `kissat_sweep_solve` (`scratch_buf`-only entailment). -/
theorem sweepSolve_legacy_le :
    Proof.Sweep.Spec.fullM6SweepSolveSpec.Le Spec.Sweep.sweepSolveSpec := by
  rintro ⟨hp, nv, _tick_lim, ⟨⟩⟩ m Q X ⟨c, s, P, L, R, rfl, hlen, hLs, hLm, hki, hnv, hm, hQ⟩
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hge := kittenMinScr_of_k6Inv hLs hLm hki
  have hLeq : L = k6LayoutOfCap c.scratch_cap hge c.hscr :=
    (k6LayoutOfCap_eq hLs hLm hge c.hscr).symm
  have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  have hki' : KittenInv (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat) P
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hkL, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hki
  have hnv' : (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
      s.scratch.scratch_buf).nv = nv := by
    rw [← hkL, ← toKittenState_ofScratch]; exact hnv
  legacy_open [.scratch_buf] at hm
  change (Eq ((toFullHdr c s).At c.hdr) ⋆
    (@array i32 (toFullHdr c s).scratch_buf s.scratch.scratch_buf ⋆
      (hole c s [.scratch_buf] ⋆ R))) m at hm
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, P, hole c s [.scratch_buf] ⋆ R,
    hsc ▸ c.hscr, hsc.symm ▸ hlen.scratch_ok.scratch_buf_len, hki', hnv',
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r fuel' scr' m'
  dsimp only
  intro hscr' hfuel' hpref' hki_st hsync_st hnv_st htail_st hnass_st hass_st hneq_st hr huns hm'
  let s' : FullState :=
    { s with
      core := { s.core with fuel := fuel' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have hhdr_eq : toFullHdr c s' = (toFullHdr c s).set_fuel fuel' :=
    (toFullHdr_setWord .fuel rfl c s fuel').symm
  have hscr_len : scr'.length = c.scratch_cap := hsc ▸ hscr'
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen (fun a => by
      cases a <;> first | exact hscr_len.trans hlen.scratch_ok.scratch_buf_len.symm | rfl)
      (Nat.le_refl _) hlen.core_ok.cur_vars_le hlen.core_ok.arena_len_le hlen.core_ok.wlen_le
      hlen.core_ok.trail_end_le hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le
      hlen.core_ok.min_clr_len_le
  have hpref_leg : ∀ i < L.k6Base, scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi =>
    hpref' i (by rw [← hkL]; exact hi)
  have hki_leg : K6Inv L P (k6StateOfScratch L scr') := by
    rw [k6Inv_iff, toKittenState_ofScratch, hkL]; exact hki_st
  have hsync_leg : K6TrailSynced (k6StateOfScratch L scr') := by
    rw [k6TrailSynced_iff, toKittenState_ofScratch, hkL]; exact hsync_st
  have hnv_leg : (k6StateOfScratch L scr').nv = nv := by
    have := hnv_st; rw [← hkL, ← toKittenState_ofScratch] at this; exact this
  have htail_leg :
      K6TailEq L (k6StateOfScratch L s.scratch.scratch_buf) (k6StateOfScratch L scr') := by
    change kittenTailEq (toKittenLayout L)
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf))
      (toKittenState (k6StateOfScratch L scr'))
    rw [hkL, toKittenState_ofScratch, toKittenState_ofScratch, hkL]; exact htail_st
  have hnass_leg : (k6StateOfScratch L scr').nassump =
      (k6StateOfScratch L s.scratch.scratch_buf).nassump := by
    have := hnass_st; rw [← hkL, ← toKittenState_ofScratch, ← toKittenState_ofScratch] at this
    exact this
  have hass_leg : k6AssumpLitsS L scr' = k6AssumpLitsS L s.scratch.scratch_buf := by
    change kittenAssumpLits (toKittenState (k6StateOfScratch L scr')) =
      kittenAssumpLits (toKittenState (k6StateOfScratch L s.scratch.scratch_buf))
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hkL]; exact hass_st
  have hneq_leg :
      (k6StateOfScratch L scr').neq = (k6StateOfScratch L s.scratch.scratch_buf).neq := by
    have := hneq_st; rw [← hkL, ← toKittenState_ofScratch, ← toKittenState_ofScratch] at this
    exact this
  have huns_leg : r = 20#64 → ∀ β, P β → ¬ (unitsCnf (k6AssumpLitsS L scr')).Sat β := by
    intro hr20 β hP
    have h0 := huns hr20 β hP
    change ¬ (unitsCnf (kittenAssumpLits (toKittenState (k6StateOfScratch L scr')))).Sat β
    rwa [toKittenState_ofScratch, hkL]
  refine hQ r fuel' scr' m' hlen' hfuel' hpref_leg hki_leg hsync_leg hnv_leg htail_leg hnass_leg
    hass_leg hneq_leg hr huns_leg ?_
  rw [← hhdr_eq] at hm'
  legacy_close [.scratch_buf] (s := s') at hm'

/-- `4/20`: `kissat_sweep_flip_round` (`scratch_buf`-only entailment). -/
theorem sweepFlipRound_legacy_le :
    Proof.Sweep.Spec.fullM6SweepFlipRoundSpec.Le Spec.Sweep.sweepFlipRoundSpec := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨c, s, P, L, R, rfl, hlen, hLs, hLm, hki, hnv, hm, hQ⟩
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hge := kittenMinScr_of_k6Inv hLs hLm hki
  have hLeq : L = k6LayoutOfCap c.scratch_cap hge c.hscr :=
    (k6LayoutOfCap_eq hLs hLm hge c.hscr).symm
  have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  have hki' : KittenInv (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat) P
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hkL, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hki
  have hnv' : (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
      s.scratch.scratch_buf).nv = nv := by
    rw [← hkL, ← toKittenState_ofScratch]; exact hnv
  legacy_open [.scratch_buf] at hm
  change (Eq ((toFullHdr c s).At c.hdr) ⋆
    (@array i32 (toFullHdr c s).scratch_buf s.scratch.scratch_buf ⋆
      (hole c s [.scratch_buf] ⋆ R))) m at hm
  refine ⟨toFullHdr c s, s.scratch.scratch_buf, P, hole c s [.scratch_buf] ⋆ R,
    sweepKittenHdr_of_legacy hlen hge, hsc.symm ▸ hlen.scratch_ok.scratch_buf_len, hki', hnv',
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ret scr' m'
  dsimp only
  intro hscr' hpref' hki_st hnv_st htail_st hnass_st hass_st hneq_st hm'
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hscr_len : scr'.length = c.scratch_cap := hsc ▸ hscr'
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen (fun a => by
      cases a <;> first | exact hscr_len.trans hlen.scratch_ok.scratch_buf_len.symm | rfl)
      (Nat.le_refl _) hlen.core_ok.cur_vars_le hlen.core_ok.arena_len_le hlen.core_ok.wlen_le
      hlen.core_ok.trail_end_le hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le
      hlen.core_ok.min_clr_len_le
  have hpref_leg : ∀ i < L.k6Base, scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi =>
    hpref' i (by rw [← hkL]; exact hi)
  have hki_leg : K6Inv L P (k6StateOfScratch L scr') := by
    rw [k6Inv_iff, toKittenState_ofScratch, hkL]; exact hki_st
  have hnv_leg : (k6StateOfScratch L scr').nv = nv := by
    have := hnv_st; rw [← hkL, ← toKittenState_ofScratch] at this; exact this
  have htail_leg :
      K6TailEq L (k6StateOfScratch L s.scratch.scratch_buf) (k6StateOfScratch L scr') := by
    change kittenTailEq (toKittenLayout L)
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf))
      (toKittenState (k6StateOfScratch L scr'))
    rw [hkL, toKittenState_ofScratch, toKittenState_ofScratch, hkL]; exact htail_st
  have hnass_leg : (k6StateOfScratch L scr').nassump =
      (k6StateOfScratch L s.scratch.scratch_buf).nassump := by
    have := hnass_st; rw [← hkL, ← toKittenState_ofScratch, ← toKittenState_ofScratch] at this
    exact this
  have hass_leg : k6AssumpLitsS L scr' = k6AssumpLitsS L s.scratch.scratch_buf := by
    change kittenAssumpLits (toKittenState (k6StateOfScratch L scr')) =
      kittenAssumpLits (toKittenState (k6StateOfScratch L s.scratch.scratch_buf))
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hkL]; exact hass_st
  have hneq_leg :
      (k6StateOfScratch L scr').neq = (k6StateOfScratch L s.scratch.scratch_buf).neq := by
    have := hneq_st; rw [← hkL, ← toKittenState_ofScratch, ← toKittenState_ofScratch] at this
    exact this
  refine hQ ret scr' m' hlen' hpref_leg hki_leg hnv_leg htail_leg hnass_leg hass_leg hneq_leg ?_
  legacy_close [.scratch_buf] (s := s') at hm'

/-- `5/20`: `kissat_sweep_simulate` (`3`-array `ArrSet` entailment). -/
theorem sweepSim_legacy_le :
    Proof.Sweep.Spec.fullM6SweepSimSpec.Le Spec.Sweep.sweepSimSpec := by
  rintro ⟨hp, nv, _tick_lim, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hcone, hhwm, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hd.1
  obtain ⟨hhwm_st, hge⟩ := sweepHwmOk_of_legacy hd.1 hhwm
  rw [fullMem_carve_arrSet c s sweepSimArrs sweepSimArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepSimArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepKittenHdr_of_legacy hd.1 hge, arrLensOk_of_legacy hd.1 sweepSimArrs,
    sweepConeOk_of_legacy hd.1 hcone, hhwm_st, by simpa only [sep_assoc] using hm, ?_⟩
  intro r fuel' sig' scr' m'
  dsimp only
  intro hsig' hscr' hfuel' hcone' hhwm' huns hbd hm'
  let s' : FullState :=
    { s with
      core := { s.core with fuel := fuel' }
      scratch := { s.scratch with sim_sig := sig', scratch_buf := scr' } }
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_fuel fuel' :=
    (toFullHdr_setWord .fuel rfl c s fuel').symm
  have hsig_len : sig'.length = c.max_vars := hmv ▸ hsig'
  have hscr_len : scr'.length = c.scratch_cap := hsc ▸ hscr'
  have hd_leg' := fullDenseInvW_set_sim (fuel' := fuel') hd hsig_len hscr_len
  have hin : ∀ a ∈ sweepSimArrs,
      (toArrVals s') a = ({ toArrVals s with sim_sig := sig', scratch_buf := scr' }) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ sweepSimArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hcfg : (toFullHdr c s).CfgEq ((toFullHdr c s).set_fuel fuel') := FullHdr.CfgEq.refl _
  have hcone_leg := sweepConeOk_to_legacy hd_leg'.1 (by rw [hhdr]; exact hsc ▸ c.hscr)
    (hhdr ▸ hcone')
  have hhwm_leg := sweepHwmOk_to_legacy hd_leg'.1 hge (hhdr ▸ hhwm')
  exact hQ r fuel' sig' scr' m' hd_leg' hfuel' hcone_leg hhwm_leg huns hbd
    (close_fullMem_arrSet (s' := s') sweepSimArrs_nodup hhdr hcfg hin hout hm')

/-- `6/20`: `kissat_sweep_rearm` (`4`-array `ArrSet` entailment). -/
theorem sweepRearm_legacy_le :
    Proof.Sweep.Spec.fullM6SweepRearmSpec.Le Spec.Sweep.sweepRearmSpec := by
  rintro ⟨hp, _v, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hd.1
  rw [fullMem_carve_arrSet c s sweepRearmArrs sweepRearmArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepRearmArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    (sweepHdrBounds_of_legacy hd.1).dense, arrLensOk_of_legacy hd.1 sweepRearmArrs,
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hd.2.1.arena,
    by rw [hcv, hal, hwl]; exact modeWatchesInv_of_legacy hd.2.1.watches,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro flags' m' hfl' hm'
  let s' : FullState := { s with core := { s.core with flags := flags' } }
  have hfl_len : flags'.length = c.max_vars := hmv ▸ hfl'
  have hd_leg' := fullDenseInvW_set_flags hd hfl_len
  have hin : ∀ a ∈ sweepRearmArrs, (toArrVals s') a = ({ toArrVals s with flags := flags' }) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ sweepRearmArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  exact hQ flags' m' hfl_len hd_leg'
    (close_fullMem_arrSet (s := s) (s' := s') sweepRearmArrs_nodup rfl (FullHdr.CfgEq.refl _)
      hin hout hm')

/-- `7/20`: `kissat_sweep_build_partition_table` (`4`-array `ArrSet` entailment). -/
theorem sweepBuildPht_legacy_le :
    Proof.Sweep.Spec.fullM6SweepBuildPhtSpec.Le Spec.Sweep.sweepBuildPhtSpec := by
  rintro ⟨hp, nv, _smask, ⟨⟩⟩ m Q X ⟨c, s, L, R, rfl, hlen, hLs, hLm, hnv, hnv2, hws, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hge := k6MinScr_of_k6MaxV_pos (by rw [← hLm]; have := L.hmaxV.1; omega)
  have hLeq : L = k6LayoutOfCap c.scratch_cap hge c.hscr :=
    (k6LayoutOfCap_eq hLs hLm hge c.hscr).symm
  have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  rw [fullMem_carve_arrSet c s sweepBuildPhtArrs sweepBuildPhtArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepBuildPhtArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hsc ▸ c.hscr, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    arrLensOk_of_legacy hlen sweepBuildPhtArrs,
    (by rw [← hkL]; dsimp only [toKittenLayout]; have := L.hmaxV.1; omega :
      0 < (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat).maxV),
    by rw [← hkL]; exact hnv, hmv ▸ hnv2,
    fun i hi => hcv.symm ▸ hws i hi, by simpa only [sep_assoc] using hm, ?_⟩
  intro scr' m' hscr' hpref' hpht' hm'
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hscr_len : scr'.length = c.scratch_cap := hsc ▸ hscr'
  have hin : ∀ a ∈ sweepBuildPhtArrs,
      (toArrVals s') a = ({ toArrVals s with scratch_buf := scr' }) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ sweepBuildPhtArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hpref_leg : ∀ i < c.scratch_cap, i < k6PhtHead ∨ L.phtMerged ≤ i →
      scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi hor => by
    refine hpref' i (hsc ▸ hi) ?_
    dsimp only [K6Layout.phtMerged, KittenLayout.phtMerged, toKittenLayout, swpPhtHead,
      k6PhtHead] at hkL hor ⊢
    rcases hor with hlt | hle
    · exact .inl hlt
    · exact .inr
        (by have := congrArg KittenLayout.maxV hkL; dsimp only at this; rw [← this]; exact hle)
  exact hQ scr' m' hscr_len hpref_leg hpht'
    (close_fullMem_arrSet (s := s) (s' := s') sweepBuildPhtArrs_nodup rfl (FullHdr.CfgEq.refl _)
      hin hout hm')

/-- `8/20`: `kissat_sweep_extract_partition_table` (`5`-array `ArrSet` entailment). -/
theorem sweepExtractPht_legacy_le :
    Proof.Sweep.Spec.fullM6ExtractPhtSpec.Le Spec.Sweep.sweepExtractPhtSpec := by
  rintro ⟨hp, nv, _smask, ⟨⟩⟩ m Q X ⟨c, s, L, R, rfl, hlen, hLs, hLm, hnv, hnv1, hws, hpht, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hge := k6MinScr_of_k6MaxV_pos (by rw [← hLm]; have := L.hmaxV.1; omega)
  have hLeq : L = k6LayoutOfCap c.scratch_cap hge c.hscr :=
    (k6LayoutOfCap_eq hLs hLm hge c.hscr).symm
  have hkL : toKittenLayout L = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  rw [fullMem_carve_arrSet c s sweepExtractPhtArrs sweepExtractPhtArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepExtractPhtArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, hsc ▸ c.hscr, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    arrLensOk_of_legacy hlen sweepExtractPhtArrs, by rw [← hkL]; exact hnv, hmv ▸ hnv1,
    fun i hi => hcv.symm ▸ hws i hi, hpht, by simpa only [sep_assoc] using hm, ?_⟩
  intro ncls scr' sstk' mclr' m'
  dsimp only
  intro hscr' hsstk' hmclr' hpref' hncls' hpart' hm'
  let s' : FullState :=
    { s with core := { s.core with min_clr := mclr' }
             scratch := { s.scratch with scratch_buf := scr', shrink_stk := sstk' } }
  have hscr_len : scr'.length = c.scratch_cap := hsc ▸ hscr'
  have hin : ∀ a ∈ sweepExtractPhtArrs,
      (toArrVals s') a =
        ({ toArrVals s with scratch_buf := scr', shrink_stk := sstk', min_clr := mclr' }) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ sweepExtractPhtArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hpref_leg : ∀ i < c.scratch_cap, i < k6PhtHead ∨ L.phtMerged ≤ i →
      scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi hor => by
    refine hpref' i (hsc ▸ hi) ?_
    dsimp only [K6Layout.phtMerged, KittenLayout.phtMerged, toKittenLayout, swpPhtHead,
      k6PhtHead] at hkL hor ⊢
    rcases hor with hlt | hle
    · exact .inl hlt
    · exact .inr
        (by have := congrArg KittenLayout.maxV hkL; dsimp only at this; rw [← this]; exact hle)
  exact hQ ncls scr' sstk' mclr' m' hscr_len (hmv ▸ hsstk') (hmv ▸ hmclr') hpref_leg (hmv ▸ hncls')
    hpart'
    (close_fullMem_arrSet (s := s) (s' := s') sweepExtractPhtArrs_nodup rfl (FullHdr.CfgEq.refl _)
      hin hout hm')

/-- `9/20`: `kissat_sweep_refine_partition` (`6`-array `ArrSet` entailment). -/
theorem sweepRefinePart_legacy_le :
    Proof.Sweep.Spec.fullM6RefinePartitionSpec.Le Spec.Sweep.sweepRefinePartSpec := by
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

/-- `10/20`: `kissat_sweep_backbone_units` (`20`-array `ArrSet` entailment). -/
theorem sweepUnits_legacy_le :
    Proof.Sweep.Spec.fullM6SweepUnitsSpec.Le Spec.Sweep.sweepUnitsSpec := by
  rintro ⟨hp, nv, rbit_in, _tlim, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hd, hcone, hrb, hhwm, hm, hQ⟩
  obtain ⟨hhwm_st, hge⟩ := sweepHwmOk_of_legacy hd.1 hhwm
  rw [fullMem_carve_arrSet c s sweepUnitsArrs sweepUnitsArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepUnitsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepKittenHdr_of_legacy hd.1 hge, sweepCoreInvW_of_legacy hd,
    arrLensOk_of_legacy hd.1 sweepUnitsArrs, sweepConeOk_of_legacy hd.1 hcone, hrb, hhwm_st,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hfr hcv hfl hb' hcinv hlens' hout_vs har_eq hws1' hcone' hhwm' huns hbd hm'
  have hsub : sweepUnitsArrs ⊆ sweepVarsArrs := fun a ha =>
    sweepVarArrs_sub_sweepVars (sweepUnitsArrs_sub_sweepVar ha)
  let s' := (patchSweepVars s vs').withHdr h'
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  have hout : ∀ a ∉ sweepUnitsArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    by_cases hs : a ∈ sweepVarsArrs
    · exact (toArrVals_patchSweepVars_in s vs' a hs).trans (hout_vs a ha)
    · exact toArrVals_patchSweepVars_out s vs' a hs
  have hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag), (toArrVals s') a = vs' a := fun a ha =>
    toArrVals_patchSweepVars_in s vs' a (hsub (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hfr.hdr.cfg
  have hmv_nat : h'.max_vars.toNat = c.max_vars := by
    rw [hmv_eq]; exact (hdr_toNat_eqs c s hd.1).1
  have hlm_ok : ∀ l < 2 * h'.max_vars.toNat, (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8 := by
    intro l hl
    have hlo : (toArrVals s') .lit_mark = (toArrVals s) .lit_mark := hout .lit_mark (by decide)
    change ((toArrVals s') .lit_mark)[l]?.getD 0#8 = 0#8
    rw [hlo]; exact hd.2.2.1.2 l (hmv_nat ▸ hl)
  have hrefs_eq : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
    rw [har_eq, congrArg BitVec.toNat hfr.arena_len]
  obtain ⟨hd_leg', hcv_s', _, hin⟩ :=
    fullDenseInvW_of_sweepCore hd hsub hfr hb'.dense hlens' hout hcore hlm_ok hrefs_eq hcinv
  have hfl_s' : s'.core.fuel.toNat ≤ s.core.fuel.toNat := fullFuelLe_of_hdr hhdr.symm hfl
  have hrepr : s'.core.repr = s.core.repr := hout .repr (by decide)
  have hws1 : s'.scratch.work_stk1 = s.scratch.work_stk1 :=
    (hin .work_stk1 (by decide)).trans hws1'
  have htmk : s'.scratch.tarjan_mark = s.scratch.tarjan_mark := hout .tarjan_mark (by decide)
  have htrc : s'.scratch.tarjan_reach = s.scratch.tarjan_reach := hout .tarjan_reach (by decide)
  have hws2 : s'.scratch.work_stk2 = s.scratch.work_stk2 := hout .work_stk2 (by decide)
  have hgu : s'.scratch.glue_used = s.scratch.glue_used := hout .glue_used (by decide)
  have hsc_lt : h'.scratch_cap.toNat < dimacsBound := hb'.scratch_cap_lt
  have hcone_leg := sweepConeOk_to_legacy hd_leg'.1 (hhdr.symm ▸ hsc_lt)
    (hhdr ▸ sweepConeOk_congr_vals (hin .work_stk1 (by decide)) (hin .scratch_buf (by decide))
      hcone')
  have hhwm_leg := sweepHwmOk_to_legacy hd_leg'.1 hge (hhdr ▸ hhwm')
  exact hQ r s' m' hd_leg' hcv_s' hfl_s' hrepr hws1 htmk htrc hws2 hgu hcone_leg hhwm_leg huns hbd
    (close_fullMem_arrSet sweepUnitsArrs_nodup hhdr hfr.hdr.cfg hin hout hm')

/-- `11/20`: `kissat_sweep_equivalence_classes` (`12`-array `ArrSet` entailment). -/
theorem sweepClasses_legacy_le :
    Proof.Sweep.Spec.fullM6SweepClassesSpec.Le Spec.Sweep.sweepClassesSpec := by
  rintro ⟨hp, nv, rbit_in, _tlim, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hd, hcone, hrb, hhwm, hm, hQ⟩
  obtain ⟨_, _, _, _, hsc, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hd.1
  obtain ⟨hhwm_st, hge⟩ := sweepHwmOk_of_legacy hd.1 hhwm
  have hcw := coreWitnessInv_of_legacy hd.1 hd.2.1
  have hcl0 : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hd.2.2.2.2.2.1]
  rw [fullMem_carve_arrSet c s sweepClassesArrs sweepClassesArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepClassesArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepKittenHdr_of_legacy hd.1 hge, hcl0, arrLensOk_of_legacy hd.1 sweepClassesArrs,
    hcw.ext_sound, hcw.inconsistent_sound, hcw.arena, hcw.watches,
    sweepValsSound_of_core hcw hcl0, sweepConeOk_of_legacy hd.1 hcone, hrb, hhwm_st,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m'
  dsimp only
  intro hfr hcv' hwl' hte' hpr' hfl hb' hlens' hout_vs hva_eq har_eq hwv_eq hws_eq
    hws1' hhwm' hr hor1 hor2 hinc hm'
  have hsub : sweepClassesArrs ⊆ sweepVarsArrs := fun a ha =>
    sweepVarArrs_sub_sweepVars (sweepClassesArrs_sub_sweepVar ha)
  let s' := (patchSweepVars s vs').withHdr h'
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  have hout : ∀ a ∉ sweepClassesArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    by_cases hs : a ∈ sweepVarsArrs
    · exact (toArrVals_patchSweepVars_in s vs' a hs).trans (hout_vs a ha)
    · exact toArrVals_patchSweepVars_out s vs' a hs
  have h_get : ∀ a : ArrayFieldTag, (toArrVals s') a = vs' a := fun a => by
    by_cases hm_tag : a ∈ sweepClassesArrs
    · exact toArrVals_patchSweepVars_in s vs' a (hsub hm_tag)
    · exact (hout a hm_tag).trans (hout_vs a hm_tag).symm
  have h_vs : ∀ a : ArrayFieldTag, a ∉ sweepClassesArrs → (toArrVals s') a = (toArrVals s) a := hout
  have htr_vs : vs'.trail = (toArrVals s).trail := hout_vs .trail (by decide)
  have hlv_vs : vs'.level = (toArrVals s).level := hout_vs .level (by decide)
  have hrs_vs : vs'.reason = (toArrVals s).reason := hout_vs .reason (by decide)
  have htp_vs : vs'.trail_pos = (toArrVals s).trail_pos := hout_vs .trail_pos (by decide)
  have hft_vs : vs'.frame_trail = (toArrVals s).frame_trail := hout_vs .frame_trail (by decide)
  have hva_vs : vs'.values = (toArrVals s).values := hva_eq
  have har_vs : vs'.arena = (toArrVals s).arena := har_eq
  have hwv_vs : vs'.watch_vec = (toArrVals s).watch_vec := hwv_eq
  have hws_vs : vs'.watch_stk = (toArrVals s).watch_stk := hws_eq
  have hcl' : h'.cur_level.toNat = 0 := by rw [hfr.cur_level_zero]; rfl
  have hcw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hcv'.symm ▸ hcw.ext_sound
      inconsistent_sound := hinc
      arena := by rw [hcv', congrArg BitVec.toNat hfr.arena_len, har_vs]; exact hcw.arena
      watches := by
        rw [hcv', congrArg BitVec.toNat hfr.arena_len, hwl', hfr.dense_mode, har_vs, hwv_vs, hws_vs]
        exact hcw.watches
      cur_level_le := by rw [hcl']; exact Nat.zero_le _
      trail_lits_lt := by rw [hte', hcv', htr_vs]; exact hcw.trail_lits_lt
      trail_vars_nodup := by rw [hte', htr_vs]; exact hcw.trail_vars_nodup
      vals_domain := by rw [hcv', hva_vs]; exact hcw.vals_domain
      vals_true_iff := by rw [hcv', hte', hva_vs, htr_vs]; exact hcw.vals_true_iff
      vals_false_iff := by rw [hcv', hte', hva_vs, htr_vs]; exact hcw.vals_false_iff
      lvl_le := by
        rw [hte', hcl', hlv_vs, htr_vs]
        have := hcw.lvl_le; rwa [hcl0] at this
      dec_earliest := by rw [hte', hlv_vs, hrs_vs, htr_vs]; exact hcw.dec_earliest
      levels_inhabited := by
        have := hcw.levels_inhabited; rw [hcl0] at this
        rw [hcl', hte', hlv_vs, htr_vs]; exact this
      level0_sound := by rw [hte', hlv_vs, htr_vs]; exact hcw.level0_sound
      trail_pos_inv := by rw [hte', htp_vs, htr_vs]; exact hcw.trail_pos_inv
      level0_rsn_none := by rw [hte', hlv_vs, hrs_vs, htr_vs]; exact hcw.level0_rsn_none
      frame_trail_lt := by
        have := hcw.frame_trail_lt; rw [hcl0] at this
        rw [hcl', hte', hft_vs]; exact this
      frame_trail_mono := by
        have := hcw.frame_trail_mono; rw [hcl0] at this
        rw [hcl', hft_vs]; exact this
      frame_trail_before_lt := by
        have := hcw.frame_trail_before_lt; rw [hcl0] at this
        rw [hcl', hft_vs, hlv_vs, htr_vs]; exact this
      reason_inv := by
        rw [hte', htr_vs, hrs_vs, hlv_vs, har_vs, congrArg BitVec.toNat hfr.arena_len, hcv']
        exact hcw.reason_inv
      reason_lit_mem := by
        rw [hte', htr_vs, hrs_vs, har_vs]
        exact hcw.reason_lit_mem
      srch_ok := by
        rw [congrArg BitVec.toNat hfr.arena_len, har_vs]
        exact hcw.srch_ok }
  have hcinv : SweepCoreInvW F0 F_cur h' vs' :=
    { witness := hcw'
      cur_level_zero := hfr.cur_level_zero
      arena_nodup := by
        rw [congrArg BitVec.toNat hfr.arena_len, har_vs, hal]
        exact arenaVarsNodup_of_legacy hd.2.2.2.1
      dense_nz := by rw [hfr.dense_mode]; exact hd.2.2.2.2.2.2 }
  have hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag), (toArrVals s') a = vs' a := fun a _ => h_get a
  have hmv_eq : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hfr.hdr.cfg
  have hmv_nat : h'.max_vars.toNat = c.max_vars := by
    rw [hmv_eq]; exact (hdr_toNat_eqs c s hd.1).1
  have hlm_ok : ∀ l < 2 * h'.max_vars.toNat, (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8 :=
    fun l hl => by
      have hlm_s' : (toArrVals s').lit_mark = (toArrVals s).lit_mark := h_vs .lit_mark (by decide)
      rw [hlm_s']; exact hd.2.2.1.2 l (hmv_nat ▸ hl)
  have hrefs_eq : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
    rw [har_vs, congrArg BitVec.toNat hfr.arena_len]
  obtain ⟨hd_leg', hcv_s', _, hin⟩ :=
    fullDenseInvW_of_sweepCore hd hsub hfr hb'.dense hlens' h_vs hcore hlm_ok hrefs_eq hcinv
  have hfl_s' : s'.core.fuel.toNat ≤ s.core.fuel.toNat := fullFuelLe_of_hdr hhdr.symm hfl
  have hrepr : s'.core.repr = s.core.repr := h_vs .repr (by decide)
  have hws1 : s'.scratch.work_stk1 = s.scratch.work_stk1 := h_get .work_stk1 |>.trans hws1'
  have htmk : s'.scratch.tarjan_mark = s.scratch.tarjan_mark := h_vs .tarjan_mark (by decide)
  have htrc : s'.scratch.tarjan_reach = s.scratch.tarjan_reach := h_vs .tarjan_reach (by decide)
  have hgu : s'.scratch.glue_used = s.scratch.glue_used := h_vs .glue_used (by decide)
  have hsc' : h'.scratch_cap = (toFullHdr c s).scratch_cap :=
    congrArg FullHdrCfg.scratch_cap hfr.hdr.cfg
  have hkL' : toKittenLayout (k6LayoutOfCap c.scratch_cap hge c.hscr) =
      kittenLayoutOfCap h'.scratch_cap.toNat := by
    rw [hsc', hsc]; exact toKittenLayout_k6LayoutOfCap hge c.hscr
  have hhwm_leg : ∃ L : K6Layout, L.scrLen = c.scratch_cap ∧ L.maxV = k6MaxV c.scratch_cap ∧
      K6HwmClean L (s'.scratch.glue_used[33]?.getD 0#32)
        (k6StateOfScratch L s'.scratch.scratch_buf) := by
    refine ⟨k6LayoutOfCap c.scratch_cap hge c.hscr, k6LayoutOfCap_scrLen hge c.hscr, rfl, ?_⟩
    rw [k6HwmClean_iff, toKittenState_ofScratch, hkL']
    have hgu_s' : (toArrVals s').glue_used = vs'.glue_used := h_get .glue_used
    have hscr_s' : (toArrVals s').scratch_buf = vs'.scratch_buf := h_get .scratch_buf
    change KittenHwmClean (kittenLayoutOfCap h'.scratch_cap.toNat)
      ((toArrVals s').glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) (toArrVals s').scratch_buf)
    rw [hgu_s', hscr_s']
    exact hhwm'
  have heqb : r = 1#64 → ∃ L : K6Layout, L.scrLen = c.scratch_cap ∧ L.maxV = k6MaxV c.scratch_cap ∧
      M6EqBufOk F_cur s' (k6StateOfScratch L s'.scratch.scratch_buf).neq.toNat := fun hr1 => by
    let L := k6LayoutOfCap c.scratch_cap hge c.hscr
    have hcv_n : s'.core.cur_vars = h'.cur_vars.toNat := by rw [hcv_s', hcv', hcv]
    refine ⟨L, k6LayoutOfCap_scrLen hge c.hscr, rfl, ?_⟩
    have hscr_s' : (toArrVals s').scratch_buf = vs'.scratch_buf := h_get .scratch_buf
    have hneq_eq : (k6StateOfScratch L s'.scratch.scratch_buf).neq =
        (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).neq := by
      change (toKittenState (k6StateOfScratch L (toArrVals s').scratch_buf)).neq = _
      rw [hscr_s', toKittenState_ofScratch, hkL']
    have hok_eq := (hor1 hr1).2
    have hws2_s' : (toArrVals s').work_stk2 = vs'.work_stk2 := h_get .work_stk2
    change SweepEqBufOk F_cur h'.cur_vars.toNat vs'.work_stk2 _ at hok_eq
    unfold M6EqBufOk
    unfold SweepEqBufOk at hok_eq
    rw [hcv_s', ← hcv, ← congrArg BitVec.toNat hcv', hneq_eq]
    dsimp only [toArrVals] at hws2_s'
    rw [hws2_s']
    exact hok_eq
  exact hQ r s' m' hd_leg' hcv_s' hfl_s' hrepr hws1 htmk htrc hgu hhwm_leg hr
    (fun h20 => (hor2 h20).1) heqb
    (close_fullMem_arrSet sweepClassesArrs_nodup hhdr hfr.hdr.cfg hin hout hm')

/-- `12/20`: `kissat_sweep_substitute_arena` (`21`-array `ArrSet` entailment). -/
theorem sweepElsAr_legacy_le :
    Proof.Sweep.Spec.fullM6ElsArSpec.Le Spec.Sweep.sweepElsArSpec := by
  rintro ⟨hp, cr, rl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hcr, hrl, hcg, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hd.1
  have hcr' : cr.toNat ∈ arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
    dsimp only [toArrVals]; rw [hal, arenaClauseRefs_eq_legacy]; exact hcr
  rw [fullMem_carve_arrSet c s sweepElsArArrs sweepElsArArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepElsArArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepHdrBounds_of_legacy hd.1, sweepDenseInvW_of_legacy hd,
    arrLensOk_of_legacy hd.1 sweepElsArArrs, hcr', hcv.symm ▸ hrl, hcv.symm ▸ hcg,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok h' vs' m' hfr hcv' hfl hb' hd' hlens' hout_vs hrefs_eq hcg' hfalse hm'
  have hsub : sweepElsArArrs ⊆ sweepVarsArrs := fun a ha =>
    sweepVarArrs_sub_sweepVars
      (sweepDenseElsArrs_sub_sweepVar (sweepElsArArrs_sub_sweepDenseEls ha))
  let s' := (patchSweepVars s vs').withHdr h'
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  have hout : ∀ a ∉ sweepElsArArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    by_cases hs : a ∈ sweepVarsArrs
    · exact (toArrVals_patchSweepVars_in s vs' a hs).trans (hout_vs a ha)
    · exact toArrVals_patchSweepVars_out s vs' a hs
  have h_get : ∀ a : ArrayFieldTag, (toArrVals s') a = vs' a := fun a => by
    by_cases hm_tag : a ∈ sweepElsArArrs
    · exact toArrVals_patchSweepVars_in s vs' a (hsub hm_tag)
    · exact (hout a hm_tag).trans (hout_vs a hm_tag).symm
  have hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag), (toArrVals s') a = vs' a := fun a _ => h_get a
  have hlm_ok : ∀ l < 2 * h'.max_vars.toNat, (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8 :=
    fun l hl => by
      have hlm_s' : (toArrVals s').lit_mark = vs'.lit_mark := h_get .lit_mark
      rw [hlm_s']; exact hd'.lit_marks_clear l hl
  obtain ⟨hd_leg', hcv_s', _, hin⟩ :=
    fullDenseInvW_of_sweepCore hd hsub hfr hb'.dense hlens' hout hcore hlm_ok hrefs_eq
      hd'.toCoreInvW
  have hfl_eq : s'.core.fuel = s.core.fuel := by
    have h1 := congrArg FullHdr.fuel hhdr
    dsimp only [toFullHdr] at h1
    rw [hfl] at h1; exact h1
  have hcg_leg : FullCongReprInv F_cur (2 * s.core.cur_vars) s'.core.repr := by
    have hrp_s' : (toArrVals s').repr = vs'.repr := h_get .repr
    change FullCongReprInv F_cur (2 * s.core.cur_vars) (toArrVals s').repr
    rw [← hcv, ← hcv', hrp_s']; exact hcg'
  have hinc_s' : ok = false → F0.Unsat ∧ s'.core.inconsistent ≠ 0#64 := fun hokf => by
    obtain ⟨hu, hi⟩ := hfalse hokf
    have h1 := congrArg FullHdr.inconsistent hhdr
    dsimp only [toFullHdr] at h1
    exact ⟨hu, h1 ▸ hi⟩
  exact hQ ok s' m' hd_leg' hcv_s' hfl_eq hcg_leg
    (hout .tarjan_mark (by decide)) (hout .tarjan_reach (by decide)) (hout .scratch_buf (by decide))
    (hout .work_stk1 (by decide)) (hout .work_stk2 (by decide)) (hout .glue_used (by decide))
    hinc_s' (close_fullMem_arrSet sweepElsArArrs_nodup hhdr hfr.hdr.cfg hin hout hm')

/-- `13/20`: `kissat_sweep_substitute_literal` (`21`-array `ArrSet` entailment). -/
theorem sweepElsLit_legacy_le :
    Proof.Sweep.Spec.fullM6ElsLitSpec.Le Spec.Sweep.sweepElsLitSpec := by
  rintro ⟨hp, l, rl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, hl, hrl, heq, hcg, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hd.1
  rw [fullMem_carve_arrSet c s sweepElsArArrs sweepElsArArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepElsArArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepHdrBounds_of_legacy hd.1, sweepDenseInvW_of_legacy hd,
    arrLensOk_of_legacy hd.1 sweepElsArArrs, hcv.symm ▸ hl, hcv.symm ▸ hrl, heq, hcv.symm ▸ hcg,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok h' vs' m' hfr hcv' hfl hb' hd' hlens' hout_vs hrefs_eq hcg' hfalse hm'
  have hsub : sweepElsArArrs ⊆ sweepVarsArrs := fun a ha =>
    sweepVarArrs_sub_sweepVars
      (sweepDenseElsArrs_sub_sweepVar (sweepElsArArrs_sub_sweepDenseEls ha))
  let s' := (patchSweepVars s vs').withHdr h'
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  have hout : ∀ a ∉ sweepElsArArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    by_cases hs : a ∈ sweepVarsArrs
    · exact (toArrVals_patchSweepVars_in s vs' a hs).trans (hout_vs a ha)
    · exact toArrVals_patchSweepVars_out s vs' a hs
  have h_get : ∀ a : ArrayFieldTag, (toArrVals s') a = vs' a := fun a => by
    by_cases hm_tag : a ∈ sweepElsArArrs
    · exact toArrVals_patchSweepVars_in s vs' a (hsub hm_tag)
    · exact (hout a hm_tag).trans (hout_vs a hm_tag).symm
  have hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag), (toArrVals s') a = vs' a := fun a _ => h_get a
  have hlm_ok : ∀ l < 2 * h'.max_vars.toNat, (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8 :=
    fun l hl => by
      have hlm_s' : (toArrVals s').lit_mark = vs'.lit_mark := h_get .lit_mark
      rw [hlm_s']; exact hd'.lit_marks_clear l hl
  obtain ⟨hd_leg', hcv_s', _, hin⟩ :=
    fullDenseInvW_of_sweepCore hd hsub hfr hb'.dense hlens' hout hcore hlm_ok hrefs_eq
      hd'.toCoreInvW
  have hfl_eq : s'.core.fuel = s.core.fuel := by
    have h1 := congrArg FullHdr.fuel hhdr
    dsimp only [toFullHdr] at h1
    rw [hfl] at h1; exact h1
  have hcg_leg : FullCongReprInv F_cur (2 * s.core.cur_vars) s'.core.repr := by
    have hrp_s' : (toArrVals s').repr = vs'.repr := h_get .repr
    change FullCongReprInv F_cur (2 * s.core.cur_vars) (toArrVals s').repr
    rw [← hcv, ← hcv', hrp_s']; exact hcg'
  have hinc_s' : ok = false → F0.Unsat ∧ s'.core.inconsistent ≠ 0#64 := fun hokf => by
    obtain ⟨hu, hi⟩ := hfalse hokf
    have h1 := congrArg FullHdr.inconsistent hhdr
    dsimp only [toFullHdr] at h1
    exact ⟨hu, h1 ▸ hi⟩
  exact hQ ok s' m' hd_leg' hcv_s' hfl_eq hcg_leg
    (hout .tarjan_mark (by decide)) (hout .tarjan_reach (by decide)) (hout .scratch_buf (by decide))
    (hout .work_stk1 (by decide)) (hout .work_stk2 (by decide)) (hout .glue_used (by decide))
    hinc_s' (close_fullMem_arrSet sweepElsArArrs_nodup hhdr hfr.hdr.cfg hin hout hm')

/-- `14/20`: `kissat_sweep_dense_substitute` (`22`-array `ArrSet` entailment). -/
theorem sweepDenseEls_legacy_le :
    Proof.Sweep.Spec.fullM6DenseElsSpec.Le Spec.Sweep.sweepDenseElsSpec := by
  rintro ⟨hp, neq, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hd, heqb, hcg, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hd.1
  rw [fullMem_carve_arrSet c s sweepDenseElsArrs sweepDenseElsArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepDenseElsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepHdrBounds_of_legacy hd.1, sweepDenseInvW_of_legacy hd,
    arrLensOk_of_legacy hd.1 sweepDenseElsArrs, hcv.symm ▸ heqb, hcv.symm ▸ hcg,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok h' vs' m' hfr hcv' hfl hb' hd' hlens' hout_vs hws2_eq hrefs_eq hcg' hfalse hm'
  have hsub : sweepDenseElsArrs ⊆ sweepVarsArrs := fun a ha =>
    sweepVarArrs_sub_sweepVars (sweepDenseElsArrs_sub_sweepVar ha)
  let s' := (patchSweepVars s vs').withHdr h'
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  have hout : ∀ a ∉ sweepDenseElsArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    by_cases hs : a ∈ sweepVarsArrs
    · exact (toArrVals_patchSweepVars_in s vs' a hs).trans (hout_vs a ha)
    · exact toArrVals_patchSweepVars_out s vs' a hs
  have h_get : ∀ a : ArrayFieldTag, (toArrVals s') a = vs' a := fun a => by
    by_cases hm_tag : a ∈ sweepDenseElsArrs
    · exact toArrVals_patchSweepVars_in s vs' a (hsub hm_tag)
    · exact (hout a hm_tag).trans (hout_vs a hm_tag).symm
  have hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag), (toArrVals s') a = vs' a := fun a _ => h_get a
  have hlm_ok : ∀ l < 2 * h'.max_vars.toNat, (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8 :=
    fun l hl => by
      have hlm_s' : (toArrVals s').lit_mark = vs'.lit_mark := h_get .lit_mark
      rw [hlm_s']; exact hd'.lit_marks_clear l hl
  obtain ⟨hd_leg', hcv_s', _, hin⟩ :=
    fullDenseInvW_of_sweepCore hd hsub hfr hb'.dense hlens' hout hcore hlm_ok hrefs_eq
      hd'.toCoreInvW
  have hfl_eq : s'.core.fuel = s.core.fuel := by
    have h1 := congrArg FullHdr.fuel hhdr
    dsimp only [toFullHdr] at h1
    rw [hfl] at h1; exact h1
  have hcg_leg : FullCongReprInv F_cur (2 * s'.core.cur_vars) s'.core.repr := by
    have hrp_s' : (toArrVals s').repr = vs'.repr := h_get .repr
    change FullCongReprInv F_cur (2 * s'.core.cur_vars) (toArrVals s').repr
    rw [hcv_s', ← hcv, ← hcv', hrp_s']; exact hcg'
  have hinc_s' : ok = false → F0.Unsat ∧ s'.core.inconsistent ≠ 0#64 := fun hokf => by
    obtain ⟨hu, hi⟩ := hfalse hokf
    have h1 := congrArg FullHdr.inconsistent hhdr
    dsimp only [toFullHdr] at h1
    exact ⟨hu, h1 ▸ hi⟩
  have hws2_s' : s'.scratch.work_stk2 = s.scratch.work_stk2 :=
    (hin .work_stk2 (by decide)).trans hws2_eq
  exact hQ ok s' m' hd_leg' hcv_s' hfl_eq hcg_leg
    (hout .tarjan_mark (by decide)) (hout .tarjan_reach (by decide)) (hout .scratch_buf (by decide))
    hws2_s' (hout .glue_used (by decide)) hinc_s'
    (close_fullMem_arrSet sweepDenseElsArrs_nodup hhdr hfr.hdr.cfg hin hout hm')

/-- `15/20`: `kissat_sweep_variable` (`29`-array `ArrSet` entailment). -/
theorem sweepVar_legacy_le :
    Proof.Sweep.Spec.fullM6SweepVarSpec.Le Spec.Sweep.sweepVarSpec := by
  rintro ⟨hp, root_v, _tlim, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hd, hmin, hrv, htmk, hcg, hL0, hm, hQ⟩
  rcases hL0 with ⟨L0, hL0s, hL0m, hhwm0⟩
  obtain ⟨_, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hd.1
  have hLeq0 : L0 = k6LayoutOfCap c.scratch_cap hmin c.hscr :=
    (k6LayoutOfCap_eq hL0s hL0m hmin c.hscr).symm
  have hkL0 : toKittenLayout L0 = kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat := by
    rw [hsc, hLeq0]; exact toKittenLayout_k6LayoutOfCap hmin c.hscr
  have hhwm_st : KittenHwmClean (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
      ((toArrVals s).glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap (toFullHdr c s).scratch_cap.toNat)
        (toArrVals s).scratch_buf) := by
    rw [← hkL0, ← toKittenState_ofScratch]; exact k6HwmClean_iff.mp hhwm0
  rw [fullMem_carve_arrSet c s sweepVarArrs sweepVarArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepVarArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepKittenHdr_of_legacy hd.1 hmin, sweepDenseInvW_of_legacy hd,
    arrLensOk_of_legacy hd.1 sweepVarArrs, hcv.symm ▸ hrv, hcv.symm ▸ htmk, hcv.symm ▸ hcg,
    hhwm_st, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hfr hcv' hfl hk' hd' hlens' hout_vs hrefs_eq htmk' hcg' hgu' hhwm' hr huns hm'
  have hsub : sweepVarArrs ⊆ sweepVarsArrs := sweepVarArrs_sub_sweepVars
  let s' := (patchSweepVars s vs').withHdr h'
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  have hout : ∀ a ∉ sweepVarArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    by_cases hs : a ∈ sweepVarsArrs
    · exact (toArrVals_patchSweepVars_in s vs' a hs).trans (hout_vs a ha)
    · exact toArrVals_patchSweepVars_out s vs' a hs
  have h_get : ∀ a : ArrayFieldTag, (toArrVals s') a = vs' a := fun a => by
    by_cases hm_tag : a ∈ sweepVarArrs
    · exact toArrVals_patchSweepVars_in s vs' a (hsub hm_tag)
    · exact (hout a hm_tag).trans (hout_vs a hm_tag).symm
  have hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag), (toArrVals s') a = vs' a := fun a _ => h_get a
  have hlm_ok : ∀ l < 2 * h'.max_vars.toNat, (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8 :=
    fun l hl => by
      have hlm_s' : (toArrVals s').lit_mark = vs'.lit_mark := h_get .lit_mark
      rw [hlm_s']; exact hd'.lit_marks_clear l hl
  obtain ⟨hd_leg', hcv_s', _, hin⟩ :=
    fullDenseInvW_of_sweepCore hd hsub hfr hk'.toBounds.dense hlens' hout hcore hlm_ok hrefs_eq
      hd'.toCoreInvW
  have hfl_s' : s'.core.fuel.toNat ≤ s.core.fuel.toNat := fullFuelLe_of_hdr hhdr.symm hfl
  have htmk_leg : M6TmkZero s' := fun v hv => by
    have htm_s' : (toArrVals s').tarjan_mark = vs'.tarjan_mark := h_get .tarjan_mark
    change ((toArrVals s').tarjan_mark)[v]?.getD 0#32 = 0#32
    rw [htm_s']; exact htmk' v (by rw [congrArg BitVec.toNat hcv', hcv, ← hcv_s']; exact hv)
  have hcg_leg : FullCongReprInv F_cur (2 * s'.core.cur_vars) s'.core.repr := by
    have hrp_s' : (toArrVals s').repr = vs'.repr := h_get .repr
    change FullCongReprInv F_cur (2 * s'.core.cur_vars) (toArrVals s').repr
    rw [hcv_s', ← hcv, ← hcv', hrp_s']; exact hcg'
  have hgu_s' : (toArrVals s').glue_used = vs'.glue_used := h_get .glue_used
  have hhwm_leg : ∃ L : K6Layout, L.scrLen = c.scratch_cap ∧ L.maxV = k6MaxV c.scratch_cap ∧
      K6HwmClean L (s'.scratch.glue_used[33]?.getD 0#32)
        (k6StateOfScratch L s'.scratch.scratch_buf) := by
    let L := k6LayoutOfCap c.scratch_cap hmin c.hscr
    have hsc' : h'.scratch_cap = (toFullHdr c s).scratch_cap :=
      congrArg FullHdrCfg.scratch_cap hfr.hdr.cfg
    have hkL : toKittenLayout L = kittenLayoutOfCap h'.scratch_cap.toNat := by
      rw [hsc', hsc]; exact toKittenLayout_k6LayoutOfCap hmin c.hscr
    refine ⟨L, k6LayoutOfCap_scrLen hmin c.hscr, rfl, ?_⟩
    rw [k6HwmClean_iff, toKittenState_ofScratch, hkL]
    have hscr_s' : (toArrVals s').scratch_buf = vs'.scratch_buf := h_get .scratch_buf
    change KittenHwmClean (kittenLayoutOfCap h'.scratch_cap.toNat)
      ((toArrVals s').glue_used[swpGuHwm]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) (toArrVals s').scratch_buf)
    rw [hgu_s', hscr_s']; exact hhwm'
  exact hQ r s' m' hd_leg' hcv_s' hfl_s' htmk_leg hcg_leg (hout .tarjan_reach (by decide))
    (fun i hi hne => by
      change (toArrVals s').glue_used[i]? = (toArrVals s).glue_used[i]?
      rw [hgu_s']; exact hgu' i hi hne)
    hhwm_leg hr huns (close_fullMem_arrSet sweepVarArrs_nodup hhdr hfr.hdr.cfg hin hout hm')

/-- `16/20`: `kissat_sweep_candidate_sift` (`2`-array explicit entailment). -/
theorem sweepCandSift_legacy_le :
    Proof.Sweep.Spec.fullM6CandSiftSpec.Le Spec.Sweep.sweepCandSiftSpec := fun _ _ _ _ h => h

/-- `17/20`: `kissat_sweep_collect_candidates` (`7`-array `ArrSet` entailment). -/
theorem sweepCollectCands_legacy_le :
    Proof.Sweep.Spec.fullM6CollectCandsSpec.Le Spec.Sweep.sweepCollectCandsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlay, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s sweepCollectCandsArrs sweepCollectCandsArrs_nodup] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepCollectCandsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen sweepCollectCandsArrs,
    by rw [hcv, hwl]; exact watchStackLayout_of_legacy hlay,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro nc trc' ws2' m'
  dsimp only
  intro htrc' hws2' hnc hbd hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with tarjan_reach := trc', work_stk2 := ws2' } }
  have htrc_len : trc'.length = 2 * c.max_vars := hmv ▸ htrc'
  have hws2_len : ws2'.length = 2 * c.max_vars := hmv ▸ hws2'
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen (fun a => by
      cases a <;> first
        | exact htrc_len.trans hlen.scratch_ok.tarjan_reach_len.symm
        | exact hws2_len.trans hlen.scratch_ok.work_stk2_len.symm
        | rfl)
      (Nat.le_refl _) hlen.core_ok.cur_vars_le hlen.core_ok.arena_len_le hlen.core_ok.wlen_le
      hlen.core_ok.trail_end_le hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le
      hlen.core_ok.min_clr_len_le
  have hin : ∀ a ∈ sweepCollectCandsArrs,
      (toArrVals s') a = ({ toArrVals s with tarjan_reach := trc', work_stk2 := ws2' }) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ sweepCollectCandsArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  exact hQ nc trc' ws2' m' hlen' (hcv ▸ hnc) (fun i hi => hcv ▸ hbd i hi)
    (close_fullMem_arrSet (s := s) (s' := s') sweepCollectCandsArrs_nodup rfl
      (FullHdr.CfgEq.refl _) hin hout hm')

/-- `18/20`: `kissat_sweep_variables` (`30`-array `ArrSet` entailment). -/
theorem sweepVars_legacy_le :
    Proof.Sweep.Spec.fullM6SweepVarsSpec.Le Spec.Sweep.sweepVarsSpec := by
  rintro ⟨hp, _budget, _tlim, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hd0, htmk, hm, hQ⟩
  obtain ⟨F_cur, hlen, hw, hlm, hnd, hext, hcl0, hdm⟩ := hd0.exists_witness
  let hd : FullDenseInvW c F0 F_cur s := ⟨hlen, hw, hlm, hnd, hext, hcl0, hdm⟩
  obtain ⟨_, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s sweepVarsArrs sweepVarsArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepVarsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepHdrGeom_of_legacy hlen, ⟨F_cur, sweepDenseInvW_of_legacy hd⟩,
    arrLensOk_of_legacy hlen sweepVarsArrs, hcv.symm ▸ htmk,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hfr hcv' hfl hg' hsd' hlens' hrefs_eq htmk' hr huns hm'
  rcases hsd' with ⟨F_cur', hd'⟩
  have hsub : sweepVarsArrs ⊆ sweepVarsArrs := fun _ h => h
  let s' := (patchSweepVars s vs').withHdr h'
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  have hout : ∀ a ∉ sweepVarsArrs, (toArrVals s') a = (toArrVals s) a := fun a ha =>
    toArrVals_patchSweepVars_out s vs' a ha
  have hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag), (toArrVals s') a = vs' a := fun a ha =>
    toArrVals_patchSweepVars_in s vs' a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hlm_ok : ∀ l < 2 * h'.max_vars.toNat, (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8 :=
    fun l hl => by
      have hin_lm : (toArrVals s').lit_mark = vs'.lit_mark :=
        toArrVals_patchSweepVars_in s vs' .lit_mark (by decide)
      rw [hin_lm]; exact hd'.lit_marks_clear l hl
  obtain ⟨available, hb_g'⟩ := hg'
  obtain ⟨hd_leg', hcv_s', _, hin⟩ :=
    fullDenseInvW_of_sweepCore hd hsub hfr (sweepHdrBase_toSweepHdrBounds hb_g').dense hlens' hout
      hcore hlm_ok hrefs_eq hd'.toCoreInvW
  have hd_leg_exist : FullDenseInv c F0 s' :=
    ⟨⟨hd_leg'.1, ⟨F_cur', hd_leg'.2.1⟩⟩, hd_leg'.2.2.1, hd_leg'.2.2.2.1, hd_leg'.2.2.2.2.1,
      hd_leg'.2.2.2.2.2.1, hd_leg'.2.2.2.2.2.2⟩
  have hfl_s' : s'.core.fuel.toNat ≤ s.core.fuel.toNat := fullFuelLe_of_hdr hhdr.symm hfl
  have htmk_leg : M6TmkZero s' := fun v hv => by
    have hin_tm : (toArrVals s').tarjan_mark = vs'.tarjan_mark :=
      toArrVals_patchSweepVars_in s vs' .tarjan_mark (by decide)
    change ((toArrVals s').tarjan_mark)[v]?.getD 0#32 = 0#32
    rw [hin_tm]; exact htmk' v (by rw [congrArg BitVec.toNat hcv', hcv, ← hcv_s']; exact hv)
  exact hQ r s' m' hd_leg_exist hcv_s' hfl_s' htmk_leg hr huns
    (close_fullMem_arrSet sweepVarsArrs_nodup hhdr hfr.hdr.cfg hin hout hm')

/-- `19/20`: `kissat_sweep` (`30`-array `ArrSet` entailment). -/
theorem sweepDense_legacy_le :
    Proof.Sweep.Spec.fullSweepDenseM6Spec.Le Spec.Sweep.sweepDenseSpec := by
  rintro ⟨hp, _budget, _tlim, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hd0, hm, hQ⟩
  obtain ⟨F_cur, hlen, hw, hlm, hnd, hext, hcl0, hdm⟩ := hd0.exists_witness
  let hd : FullDenseInvW c F0 F_cur s := ⟨hlen, hw, hlm, hnd, hext, hcl0, hdm⟩
  rw [fullMem_carve_arrSet c s sweepVarsArrs sweepVarsArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sweepVarsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    sweepHdrGeom_of_legacy hlen, ⟨F_cur, sweepDenseInvW_of_legacy hd⟩,
    arrLensOk_of_legacy hlen sweepVarsArrs, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hfr _ hfl hg' hsd' hlens' hrefs_eq hr huns hm'
  rcases hsd' with ⟨F_cur', hd'⟩
  have hsub : sweepVarsArrs ⊆ sweepVarsArrs := fun _ h => h
  let s' := (patchSweepVars s vs').withHdr h'
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hfr.hdr.cfg
  have hout : ∀ a ∉ sweepVarsArrs, (toArrVals s') a = (toArrVals s) a := fun a ha =>
    toArrVals_patchSweepVars_out s vs' a ha
  have hcore : ∀ a ∈ ([.values, .level, .reason, .trail, .trail_pos, .frame_trail, .watch_vec,
      .arena, .watch_stk] : List ArrayFieldTag), (toArrVals s') a = vs' a := fun a ha =>
    toArrVals_patchSweepVars_in s vs' a (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hlm_ok : ∀ l < 2 * h'.max_vars.toNat, (toArrVals s').lit_mark[l]?.getD 0#8 = 0#8 :=
    fun l hl => by
      have hin_lm : (toArrVals s').lit_mark = vs'.lit_mark :=
        toArrVals_patchSweepVars_in s vs' .lit_mark (by decide)
      rw [hin_lm]; exact hd'.lit_marks_clear l hl
  obtain ⟨available, hb_g'⟩ := hg'
  obtain ⟨hd_leg', hcv_s', _, hin⟩ :=
    fullDenseInvW_of_sweepCore hd hsub hfr (sweepHdrBase_toSweepHdrBounds hb_g').dense hlens' hout
      hcore hlm_ok hrefs_eq hd'.toCoreInvW
  have hd_leg_exist : FullDenseInv c F0 s' :=
    ⟨⟨hd_leg'.1, ⟨F_cur', hd_leg'.2.1⟩⟩, hd_leg'.2.2.1, hd_leg'.2.2.2.1, hd_leg'.2.2.2.2.1,
      hd_leg'.2.2.2.2.2.1, hd_leg'.2.2.2.2.2.2⟩
  have hfl_s' : s'.core.fuel.toNat ≤ s.core.fuel.toNat := fullFuelLe_of_hdr hhdr.symm hfl
  exact hQ r s' m' hd_leg_exist hcv_s' hfl_s' hr huns
    (close_fullMem_arrSet sweepVarsArrs_nodup hhdr hfr.hdr.cfg hin hout hm')

/-- Row-wise refinement across all `20` rows of `Proof.Sweep.Spec.specs` vs
`Spec.Sweep.specs`. -/
theorem sweep_specRowsLe :
    SpecRowsLe Proof.Sweep.Spec.specs Spec.Sweep.specs :=
  .cons (SpecEntryLe.of_same sweepCone_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepRefineSig_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepRandPhases_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepSolve_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepFlipRound_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepSim_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepRearm_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepBuildPht_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepExtractPht_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepRefinePart_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepUnits_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepClasses_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepElsAr_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepElsLit_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepDenseEls_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepVar_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepCandSift_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepCollectCands_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepVars_legacy_le) <|
  .cons (SpecEntryLe.of_same sweepDense_legacy_le) .nil

/-! ## 3. Single-Line `#print axioms` (`<= std3`) -/

#print axioms sweep_specs_length
#print axioms sweep_specs_sigs
#print axioms sweepCone_legacy_le
#print axioms sweepRefineSig_legacy_le
#print axioms sweepRandPhases_legacy_le
#print axioms sweepSolve_legacy_le
#print axioms sweepFlipRound_legacy_le
#print axioms sweepSim_legacy_le
#print axioms sweepRearm_legacy_le
#print axioms sweepBuildPht_legacy_le
#print axioms sweepExtractPht_legacy_le
#print axioms sweepRefinePart_legacy_le
#print axioms sweepUnits_legacy_le
#print axioms sweepClasses_legacy_le
#print axioms sweepElsAr_legacy_le
#print axioms sweepElsLit_legacy_le
#print axioms sweepDenseEls_legacy_le
#print axioms sweepVar_legacy_le
#print axioms sweepCandSift_legacy_le
#print axioms sweepCollectCands_legacy_le
#print axioms sweepVars_legacy_le
#print axioms sweepDense_legacy_le
#print axioms sweep_specRowsLe

/-! ## 4. `#assert_std3` on All `20` `Proofs.Sweep` Leaves & Hub `cert` -/

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_add_cone_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_signatures_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_randomize_phases_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_solve_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_flip_round_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_simulate_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_rearm_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_build_partition_table_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_extract_partition_table_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_partition_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_backbone_units_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_equivalence_classes_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_arena_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_literal_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_dense_substitute_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variable_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_candidate_sift_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_collect_candidates_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variables_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Sweep.cert

end LeanQbeTest.T.KissatSweepSpecTest
