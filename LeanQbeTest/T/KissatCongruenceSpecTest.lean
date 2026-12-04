/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Congruence
import LeanQbeTest.T.KissatCongruenceSpecBase
import LeanQbe.T.Examples.Kissat.Spec.Clause
import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Congruence
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_mark_trail
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_unit_fold
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_equiv_fold
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_has_clause_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor4
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_xor_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_try_xor_ite
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_count_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_binary
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find_units_equivs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_and_clause
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_gates
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_and
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_enqueue_var
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_eval_gate
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_worklist
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sort_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_forward_subsume
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sift
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sort
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_bsearch_u64
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_copy_condbin
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_condeq
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge_condeq
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_ites
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity, Legacy Entailment & Std3 Verification for `Congruence` (`KissatCongruenceSpecTest`)

Verifies:
1. `Spec.Congruence.specs` (`32` fns) table length and signature parity with `Src.Congruence.fns`.
2. `LegacyBridge` / `LegacyBridgeArrSet` entailment (`oldSpec.Le newSpec`) across all `32`
   Congruence functions and row-wise `congruence_specRowsLe : SpecRowsLe`.
3. `Proofs.Congruence.cert` and `#assert_std3` + single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatCongruenceSpecTest

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Congruence
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Congruence.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length & Signature Parity -/

theorem congruence_specs_length :
    Spec.Congruence.specs.length = Src.Congruence.fns.length := rfl

theorem congruence_specs_sigs :
    Spec.Congruence.specs.map SpecEntry.sig = Src.Congruence.fns.map Fn.sig := rfl

/-! ## 3. All `32` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_congruence_find`. -/
theorem congFind_legacy_le :
    Proof.Congruence.Spec.fullCongFindSpec.Le Spec.Congruence.congFindSpec := by
  rintro ⟨rp, l, ⟨⟩⟩ m Q X ⟨F_cur, nlits, repr, R, hrepr, hl, hm, hQ⟩
  exact ⟨F_cur, nlits, repr, R, fullCongReprInv_iff.mp hrepr, hl, hm, fun r repr' m' h1 h2 =>
    hQ r repr' m' h1 (fullCongReprInv_iff.mpr h2)⟩

/-- `1`: `kissat_congruence_merge`. -/
theorem congMerge_legacy_le :
    Proof.Congruence.Spec.fullCongMergeSpec.Le Spec.Congruence.congMergeSpec := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hext, hcl0, hdm,
    hrepr, ha, hb, heq, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hmws : ModeWatchesInv F_cur (toFullHdr c s).cur_vars.toNat
      (toFullHdr c s).arena_len.toNat (toFullHdr c s).wlen.toNat (toFullHdr c s).dense_mode
      (toArrVals s).arena (toArrVals s).watch_vec (toArrVals s).watch_stk := by
    simpa only [toArrVals] using hcw.watches
  rw [fullMem_carve_arrSet c s congMergeArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s, (toArrVals s).arena,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congMergeArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen congMergeArrs,
    coreWitnessInv_to_clauseTrailOk hcw,
    hmws, (by dsimp only [toFullHdr]; rw [hcl0]), hdm, hcv.symm ▸ hrepr, hcv.symm ▸ ha,
    hcv.symm ▸ hb, heq, by simpa only [sep_assoc] using hm, ?_⟩
  intro ch h' vs' m' hcfg hb' hlens' hct' hmws' hcl0' hdm' hcv' hfuel' hal' htl' hmc' hext'
    hdel' hd' hft' hrepr' hm'
  let vs_m := arrOverlay congMergeArrs vs' (toArrVals s)
  let s' := (patchAll s vs_m).withHdr h'
  have hin : ∀ x ∈ congMergeArrs, (toArrVals s') x = vs' x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = vs' x
    rw [toArrVals_patchAll]; exact arrOverlay_mem hx
  have hout : ∀ x ∉ congMergeArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = (toArrVals s) x
    rw [toArrVals_patchAll]; exact arrOverlay_not_mem hx
  obtain ⟨hlen', hcvs', hal_s', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet (patchAll s vs_m) hlen hcfg hb' hlens' rfl hcv' rfl rfl rfl rfl rfl htl'
      rfl hmc' hin hout
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hcl_s' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero (patchAll s vs_m) hlen rfl hw0.cur_level_le hcl0'
  have har_s' : (toArrVals s').arena = (toArrVals s).arena := hout .arena (by decide)
  have hcw' : CoreWitnessInv F0 F_cur h' (toArrVals s') := by
    have har_c : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat
        (toArrVals s').arena := by
      rw [congrArg BitVec.toNat hcv', congrArg BitVec.toNat hal', har_s']; exact hcw.arena
    have hwt_c : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode (toArrVals s').arena (toArrVals s').watch_vec (toArrVals s').watch_stk := by
      have hwv_s' : (toArrVals s').watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
      have hws_s' : (toArrVals s').watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
      rw [har_s', hwv_s', hws_s']; exact hmws'
    have hct_c : ClauseTrailOk F0 F_cur h' (toArrVals s') := by
      have hm9 := hct'
      have hf9 : (toArrVals s').values = vs'.values := hin .values (by decide)
      have hl9 : (toArrVals s').level = vs'.level := hin .level (by decide)
      have hr9 : (toArrVals s').reason = vs'.reason := hin .reason (by decide)
      have ht9 : (toArrVals s').trail = vs'.trail := hin .trail (by decide)
      have htp9 : (toArrVals s').trail_pos = vs'.trail_pos := hin .trail_pos (by decide)
      have hft9 : (toArrVals s').frame_trail = vs'.frame_trail :=
        (hout .frame_trail (by decide)).trans hft'.symm
      exact
        { ext_sound := hm9.ext_sound
          inconsistent_sound := hm9.inconsistent_sound
          cur_level_le := hm9.cur_level_le
          trail_lits_lt := ht9.symm ▸ hm9.trail_lits_lt
          trail_vars_nodup := ht9.symm ▸ hm9.trail_vars_nodup
          vals_domain := hf9.symm ▸ hm9.vals_domain
          vals_true_iff := hf9.symm ▸ ht9.symm ▸ hm9.vals_true_iff
          vals_false_iff := hf9.symm ▸ ht9.symm ▸ hm9.vals_false_iff
          lvl_le := hl9.symm ▸ ht9.symm ▸ hm9.lvl_le
          dec_earliest := hl9.symm ▸ hr9.symm ▸ ht9.symm ▸ hm9.dec_earliest
          levels_inhabited := hl9.symm ▸ ht9.symm ▸ hm9.levels_inhabited
          level0_sound := hl9.symm ▸ ht9.symm ▸ hm9.level0_sound
          trail_pos_inv := htp9.symm ▸ ht9.symm ▸ hm9.trail_pos_inv
          level0_rsn_none := hl9.symm ▸ hr9.symm ▸ ht9.symm ▸ hm9.level0_rsn_none
          frame_trail_lt := hft9.symm ▸ hm9.frame_trail_lt
          frame_trail_mono := hft9.symm ▸ hm9.frame_trail_mono
          frame_trail_before_lt := hft9.symm ▸ hl9.symm ▸ ht9.symm ▸ hm9.frame_trail_before_lt }
    exact coreWitnessInv_of_clauseTrailOk_lvl0 hct_c hcl0' har_c hwt_c
      (by rw [congrArg BitVec.toNat hal', har_s']; exact hcw.srch_ok)
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core_level0 hlen' hcl_s'
      (fun h0 => absurd h0 (by rw [hhdr, hdm']; exact hdm)) (hhdr ▸ hcw')
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => ?_, fun l hl => ?_⟩
    · change ((toArrVals s') .mark)[v]?.getD 0#8 = 0#8
      rw [hout .mark (by decide)]; exact hlm.1 v hv
    · change ((toArrVals s') .lit_mark)[l]?.getD 0#8 = 0#8
      rw [hout .lit_mark (by decide)]; exact hlm.2 l hl
  have hnd_leg : FullArenaVarsNodup s' := by
    refine arenaVarsNodup_to_legacy ?_
    have har_core : s'.core.arena = s.core.arena := har_s'
    rw [har_core, hal_s', congrArg BitVec.toNat hal', hal]
    exact arenaVarsNodup_of_legacy hnd
  have hll_leg : FullLastLearnedWf s' :=
    fullLastLearnedWf_of_refs hlen hlen' hext (hout .last_learned (by decide)) (by
      rw [hhdr, har_s', congrArg BitVec.toNat hal', hal])
  have hext_leg : FullExtScratchOk c s' :=
    ⟨hll_leg, (withHdr_extend_len_eq (patchAll s vs_m) hext' hext.2 rfl).symm ▸ hext.2⟩
  have hrepr_leg : FullCongReprInv F_cur (2 * s'.core.cur_vars) s'.core.repr := by
    rw [hcvs', ← hcv]
    change CongReprInv F_cur (2 * (toFullHdr c s).cur_vars.toNat) ((toArrVals s') .repr)
    rw [hin .repr (by decide), ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ ch s' m' hlen' hw_leg hlm_leg hnd_leg hext_leg hcl_s'
    (by dsimp only [s', withHdr_core_dense_mode]; rw [hdm']; exact hdm)
    hcvs' hfuel' har_s' (by rw [hal_s', congrArg BitVec.toNat hal', hal])
    (hout .tmp_lits (by decide)) (hout .scratch_buf (by decide)) hrepr_leg
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `2`: `kissat_congruence_mark_trail`. -/
theorem congMarkTrail_legacy_le :
    Proof.Congruence.Spec.fullCongMarkTrailSpec.Le Spec.Congruence.congMarkTrailSpec := by
  rintro ⟨hp, pte, ep, ⟨⟩⟩ m Q X ⟨c, F_cur, s, R, rfl, hlen, hrepr, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, _, hte, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congMarkTrailArrs (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congMarkTrailArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    by rw [hte, hcv]; exact hlen.core_ok.trail_end_le,
    arrLensOk_of_legacy hlen congMarkTrailArrs, hcv.symm ▸ hrepr,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro repr' tmk' m' vs' hlens' hrepr' hm'
  let s' : FullState :=
    { s with
      core := { s.core with repr := repr' }
      scratch := { s.scratch with tarjan_mark := tmk' } }
  have hin : ∀ x ∈ congMarkTrailArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congMarkTrailArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length :=
      fun st => by cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ congMarkTrailArrs
    · rw [hin a.toTag hm, hlens' a.toTag hm, ← hlens_all a.toTag (ArrayFieldTag.mem_all _)]
    · rw [hout a.toTag hm]
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ repr' tmk' m' hlen' (hcv ▸ hrepr')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `3`: `kissat_congruence_unit_fold`. -/
theorem congUnitFold_legacy_le :
    Proof.Congruence.Spec.fullCongUnitFoldSpec.Le Spec.Congruence.congUnitFoldSpec := by
  rintro ⟨hp, lit, nep, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hext, hcl0, hdm,
    hrepr, hlit, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hdv : FullDenseInvW c F0 F_cur s := ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩
  rw [fullMem_carve_arrSet c s congUnitFoldArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congUnitFoldArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congUnitFoldArrs, congDenseCore_of_legacy hdv, hcv.symm ▸ hrepr,
    hcv.symm ▸ hlit, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm' : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congUnitFoldArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_not_mem (by decide)]
    intro l hl
    obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
    have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hcfg
    rw [hmv', hmv] at hl
    exact hlm.2 l hl
  obtain ⟨hdv', hcvs', hal_s', hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm' hcv' htl' hmc' hext' (by decide)
      (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congUnitFoldArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congUnitFoldArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congUnitFoldArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv'.1 hdv'.2.1 hdv'.2.2.1 hdv'.2.2.2.1 hdv'.2.2.2.2.1 hdv'.2.2.2.2.2.1
    hdv'.2.2.2.2.2.2 hcvs' hfuel' (by rw [hal_s', congrArg BitVec.toNat hal', hal])
    (hout .tmp_lits (by decide)) (hout .scratch_buf (by decide)) hrepr_leg hr
    (fun h2 => ⟨(by change h'.inconsistent ≠ 0#64; exact (huns h2).1), (huns h2).2⟩)
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `4`: `kissat_congruence_equiv_fold`. -/
theorem congEquivFold_legacy_le :
    Proof.Congruence.Spec.fullCongEquivFoldSpec.Le Spec.Congruence.congEquivFoldSpec := by
  rintro ⟨hp, a, b, nep, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hext, hcl0, hdm,
    hrepr, ha, hb, heq, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hdv : FullDenseInvW c F0 F_cur s := ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩
  rw [fullMem_carve_arrSet c s congEquivFoldArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congEquivFoldArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congEquivFoldArrs, congDenseCore_of_legacy hdv, hcv.symm ▸ hrepr,
    hcv.symm ▸ ha, hcv.symm ▸ hb, heq, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm' : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congEquivFoldArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_not_mem (by decide)]
    intro l hl
    obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
    have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hcfg
    rw [hmv', hmv] at hl
    exact hlm.2 l hl
  obtain ⟨hdv', hcvs', hal_s', hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm' hcv' htl' hmc' hext' (by decide)
      (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congEquivFoldArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congEquivFoldArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congEquivFoldArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv'.1 hdv'.2.1 hdv'.2.2.1 hdv'.2.2.2.1 hdv'.2.2.2.2.1 hdv'.2.2.2.2.2.1
    hdv'.2.2.2.2.2.2 hcvs' hfuel' (by rw [hal_s', congrArg BitVec.toNat hal', hal])
    (hout .tmp_lits (by decide)) (hout .scratch_buf (by decide)) hrepr_leg hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `5`: `kissat_congruence_emit_xor`. -/
theorem congEmitXor_legacy_le :
    Proof.Congruence.Spec.fullCongEmitXorSpec.Le Spec.Congruence.congEmitXorSpec := by
  rintro ⟨sp, gl, x0, x1, x2, ⟨⟩⟩ m Q X
    ⟨maxA, F_cur, cv, scr, R, h2, h64, hx0, hx1, hx2, hcv2, hgl, hlen, hxor, hseq, hm, hQ⟩
  exact ⟨maxA, F_cur, cv, scr, R, h2, h64, hx0, hx1, hx2, hcv2, hgl, hlen, hxor,
    congGateSeqOk_of_legacy hseq, hm, fun scr' m' h1 h2' h3' hseq' hm' =>
      hQ scr' m' h1 h2' h3' (congGateSeqOk_to_legacy hseq') hm'⟩

/-- `6`: `kissat_congruence_has_clause_k`. -/
theorem congHasClauseK_legacy_le :
    Proof.Congruence.Spec.fullCongHasClauseKSpec.Le Spec.Congruence.congHasClauseKSpec := by
  rintro ⟨hp, k, hto, hts, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hlm, hnd, hcl0, hk3,
    hk5, hkc, hclht, htl_lt, htl_nd, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  have hvs := cg_congValsSound_of_core hcw hcl_hdr
  rw [fullMem_carve_arrSet c s congHasClauseKArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congHasClauseKArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congHasClauseKArrs, hcw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcw.watches,
    hvs.domain, hvs.false_sound, hcw.ext_sound,
    (by obtain ⟨hmv, _⟩ := hdr_toNat_eqs c s hlen; exact hmv.symm ▸ hlm.2),
    hcl_hdr, hk3, hk5, hcv.symm ▸ hkc,
    congClHtInv_of_legacy hlen hclht, hcv.symm ▸ htl_lt, htl_nd,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok lm' m' vs' hlm_len hlm' hok hm'
  let s' : FullState := { s with core := { s.core with lit_mark := lm' } }
  have hin : ∀ x ∈ congHasClauseKArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congHasClauseKArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    cases a <;> try rfl
    have hlm_eq := hlens_all .lit_mark (ArrayFieldTag.mem_all _)
    dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at hlm_eq ⊢
    obtain ⟨hmv, _⟩ := hdr_toNat_eqs c s hlen
    rw [hmv] at hlm_len hlm_eq; exact hlm_len.trans hlm_eq.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => hlm.1 v hv, fun l hl => ?_⟩
    obtain ⟨hmv, _⟩ := hdr_toNat_eqs c s hlen
    exact hlm' l (hmv ▸ hl)
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ok s' m' hlen' rfl rfl hlm_leg hok
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `7`: `kissat_congruence_emit_xor4`. -/
theorem congEmitXor4_legacy_le :
    Proof.Congruence.Spec.fullCongEmitXor4Spec.Le Spec.Congruence.congEmitXor4Spec := by
  rintro ⟨sp, gl, x0, x1, x2, x3, ⟨⟩⟩ m Q X
    ⟨maxA, F_cur, cv, scr, R, h3, h64, hx0, hx1, hx2, hx3, hcv3, hgl, hlen, hxor, hseq, hm, hQ⟩
  exact ⟨maxA, F_cur, cv, scr, R, h3, h64, hx0, hx1, hx2, hx3, hcv3, hgl, hlen, hxor,
    congGateSeqOk_of_legacy hseq, hm, fun scr' m' h1 h2' h3' hseq' hm' =>
      hQ scr' m' h1 h2' h3' (congGateSeqOk_to_legacy hseq') hm'⟩

/-- `8`: `kissat_congruence_extract_xor_k`. -/
theorem congExtractXorK_legacy_le :
    Proof.Congruence.Spec.fullCongExtractXorKSpec.Le Spec.Congruence.congExtractXorKSpec := by
  rintro ⟨hp, kn, gl, gc, hto, hts, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, R, h4, h64, rfl, hlen,
    hw0, hlm, hnd, hcl0, hk3, hk5, hkc, hgl, hgc, hclht, hseq, hws2, hnp, hent, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  have hvs := cg_congValsSound_of_core hcw hcl_hdr
  rw [fullMem_carve_arrSet c s congExtractXorKArrs (by decide)] at hm
  refine ⟨maxA, F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractXorKArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    h4, h64, denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congExtractXorKArrs, hcw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcw.watches,
    hvs.domain, hvs.false_sound, hcw.ext_sound, hmv.symm ▸ hlm.2,
    hcl_hdr, hk3, hk5, hcv.symm ▸ hkc, hgl, hsc.symm ▸ hgc,
    congClHtInv_of_legacy hlen hclht, hcv.symm ▸ congGateSeqOk_of_legacy hseq, hcv.symm ▸ hws2,
    hnp, hent, by simpa only [sep_assoc] using hm, ?_⟩
  intro ret tmp' lm' scr' m' vs' htl htlm hscrl hlm' hret_ge hret_le hpre hpost hseq' hm'
  let s' : FullState :=
    { core := { s.core with tmp := tmp', lit_mark := lm' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have hin : ∀ x ∈ congExtractXorKArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congExtractXorKArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    cases a <;> try rfl
    · have := hlens_all .lit_mark (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hmv] at htlm this; exact htlm.trans this.symm
    · have := hlens_all .tmp_lits (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hmv] at htl this; exact htl.trans this.symm
    · have := hlens_all .scratch_buf (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hsc] at hscrl this; exact hscrl.trans this.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
  have hlm_leg : FullLitMarksClear c s' := ⟨fun v hv => hlm.1 v hv, fun l hl => hlm' l (hmv ▸ hl)⟩
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ret s' m' hlen' rfl rfl hlm_leg hret_ge hret_le hpre hpost
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `9`: `kissat_congruence_try_xor_ite`. -/
theorem congTryXorIte_legacy_le :
    Proof.Congruence.Spec.fullCongTryXorIteSpec.Le Spec.Congruence.congTryXorIteSpec := by
  rintro ⟨hp, ab, cl, glc, hto, hts, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, R, h2, h64, rfl, hlen,
    hw0, hlm, hnd, hcl0, ha, hb, hcl, hab, hac, hbc, hent, hgl5, hgc, hclht, hseq, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by dsimp only [toFullHdr]; rw [hcl0]
  have hvs := cg_congValsSound_of_core hcw hcl_hdr
  rw [fullMem_carve_arrSet c s congHasClauseKArrs (by decide)] at hm
  refine ⟨maxA, F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congHasClauseKArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    h2, h64, denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congHasClauseKArrs, hcw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcw.watches,
    hvs.domain, hvs.false_sound, hcw.ext_sound, hmv.symm ▸ hlm.2,
    hcl_hdr, hcv.symm ▸ ha, hcv.symm ▸ hb, hcv.symm ▸ hcl,
    hab, hac, hbc, hent, hgl5, hsc.symm ▸ hgc, congClHtInv_of_legacy hlen hclht,
    hcv.symm ▸ congGateSeqOk_of_legacy hseq, by simpa only [sep_assoc] using hm, ?_⟩
  intro ret tmp' lm' scr' m' vs' htl htlm hscrl hlm' hret_ge hret_le hpre hpost hseq' hm'
  let s' : FullState :=
    { core := { s.core with tmp := tmp', lit_mark := lm' }
      scratch := { s.scratch with scratch_buf := scr' } }
  have hin : ∀ x ∈ congHasClauseKArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congHasClauseKArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    cases a <;> try rfl
    · have := hlens_all .lit_mark (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hmv] at htlm this; exact htlm.trans this.symm
    · have := hlens_all .tmp_lits (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hmv] at htl this; exact htl.trans this.symm
    · have := hlens_all .scratch_buf (ArrayFieldTag.mem_all _)
      dsimp only [ArrayField.get, toArrVals, ArrVals.get, expectedArrLen] at this ⊢
      rw [hsc] at hscrl this; exact hscrl.trans this.symm
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrays hlen harr (Nat.le_refl _) hlen.core_ok.cur_vars_le
      hlen.core_ok.arena_len_le hlen.core_ok.wlen_le hlen.core_ok.trail_end_le
      hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le
  have hlm_leg : FullLitMarksClear c s' := ⟨fun v hv => hlm.1 v hv, fun l hl => hlm' l (hmv ▸ hl)⟩
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ret s' m' hlen' rfl rfl hlm_leg hret_ge hret_le hpre hpost
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `10`: `kissat_congruence_count_binaries`. -/
theorem congCountBins_legacy_le :
    Proof.Congruence.Spec.fullCongCountBinsSpec.Le Spec.Congruence.congCountBinsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hbd, hm, hQ⟩
  obtain ⟨hmv, _, hwc, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congCountBinsArrs (by decide)] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congCountBinsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen congCountBinsArrs,
    (by intro l hl; rw [hcv] at hl; rw [hwc]; exact hbd l hl),
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ws1' m' hws1 hm'
  let s' : FullState := { s with scratch := { s.scratch with work_stk1 := ws1' } }
  have hin : ∀ x ∈ congCountBinsArrs, (toArrVals s') x =
      ((toArrVals s).set .work_stk1 ws1') x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congCountBinsArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ws1' m' (hmv ▸ hws1) (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `11`: `kissat_congruence_match_binary`. -/
theorem congMatchBinary_legacy_le :
    Proof.Congruence.Spec.fullCongEbMatchSpec.Le Spec.Congruence.congMatchBinarySpec := by
  rintro ⟨hp, x, l, k, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw0, hx, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congCountBinsArrs (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, (toFullHdr c s).arena_len.toNat, (toArrVals s).arena,
    toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congCountBinsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen congCountBinsArrs,
    hcw.watches, hcv.symm ▸ hx, by simpa only [sep_assoc] using hm, hQ⟩

/-- `12`: `kissat_congruence_extract_binaries`. -/
theorem congExtractBinaries_legacy_le :
    Proof.Congruence.Spec.fullCongExtractBinariesSpec.Le
      Spec.Congruence.congExtractBinariesSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdv, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩ := hdv
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congExtractBinsArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractBinsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congExtractBinsArrs,
    congDenseCore_of_legacy ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' har' hft' hr
    huns hm'
  have hlm' : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congExtractBinsArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_not_mem (by decide)]
    intro l hl
    obtain ⟨hmv, _⟩ := hdr_toNat_eqs c s hlen
    have hmv' : h'.max_vars = (toFullHdr c s).max_vars := congrArg FullHdrCfg.max_vars hcfg
    rw [hmv', hmv] at hl
    exact hlm.2 l hl
  have hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs (toArrVals s).arena (toFullHdr c s).arena_len.toNat := by
    rw [har', hal']
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm' hcv' htl' hmc' hext' (by decide)
      (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inr hft' | exact Or.inl (by decide)) hrefs'
  exact hQ r _ m' hdv' hcvs' hfuel' hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `13`: `kissat_congruence_find_units_equivs`. -/
theorem congFindUnitsEquivs_legacy_le :
    Proof.Congruence.Spec.fullCongFindUnitsEquivsSpec.Le
      Spec.Congruence.congFindUnitsEquivsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdv, hrepr, hm, hQ⟩
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congFindUnitsArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congFindUnitsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congFindUnitsArrs, congDenseCore_of_legacy hdv, hmv.symm ▸ hlm.2,
    hcv.symm ▸ hrepr, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congFindUnitsArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congFindUnitsArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congFindUnitsArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congFindUnitsArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv' hcvs' hfuel' (hout .scratch_buf (by decide)) hrepr_leg hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `14`: `kissat_congruence_extract_and_clause`. -/
theorem congExtractAndClause_legacy_le :
    Proof.Congruence.Spec.fullCongExtractAndClauseFidSpec.Le
      Spec.Congruence.congExtractAndClauseSpec := by
  rintro ⟨hp, usz, gl, gc, tl, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, R, hmaxA, rfl, hdv, husz3,
    husz_m, husz_cv, hgl, hgc, hseq, hws2, hws2_nd, hent, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩ := hdv
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congExtractAndArrs (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, (toFullHdr c s).arena_len.toNat, (toArrVals s).arena,
    toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractAndArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmaxA, watchHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congExtractAndArrs, hcw.watches, hmv.symm ▸ hlm.2, husz3, husz_m,
    hcv.symm ▸ husz_cv, hgl, hsc.symm ▸ hgc, hcv.symm ▸ congGateSeqOk_of_legacy hseq,
    hcv.symm ▸ hws2, hws2_nd, hent, by simpa only [sep_assoc] using hm, ?_⟩
  intro ret rsz' tmp' lm' mclr' wsort' scr' m' h' vs' hlens' hlm' hret_ge hret_le hpre hpost hseq'
    hm'
  let s' : FullState :=
    { s with
      core := { s.core with tmp := tmp', lit_mark := lm', min_clr := mclr' }
      scratch := { s.scratch with wsort := wsort', scratch_buf := scr', res_sz := rsz' } }
  have hin : ∀ x ∈ congExtractAndArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congExtractAndArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = (toFullHdr c s).set_res_sz rsz' := rfl
  have hcfg : (toFullHdr c s).CfgEq ((toFullHdr c s).set_res_sz rsz') := rfl
  have hlens_all := arrLensOk_of_legacy hlen ArrayFieldTag.all
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := fun a => by
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length :=
      fun st => by cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm_a : a.toTag ∈ congExtractAndArrs
    · rw [hin a.toTag hm_a, hlens' a.toTag hm_a, expectedArrLen_congr_hdr hcfg a.toTag,
        ← hlens_all a.toTag (ArrayFieldTag.mem_all _)]
    · rw [hout a.toTag hm_a]
  have hlen' : s'.LengthsOk c := LengthsOk.of_set hlen harr
  have hw_leg : FullWitnessInv c F0 F_cur s'.core := by
    refine fullWitnessInv_of_core_level0 hlen' hcl0
      (fun h0 => absurd h0 (by rw [hhdr]; exact hdm)) ?_
    rw [hhdr]
    have hcw_eq : CoreWitnessInv F0 F_cur ((toFullHdr c s).set_res_sz rsz') (toArrVals s) :=
      { hcw with
        arena := hcw.arena, watches := hcw.watches, ext_sound := hcw.ext_sound
        inconsistent_sound := hcw.inconsistent_sound, cur_level_le := hcw.cur_level_le
        trail_lits_lt := hcw.trail_lits_lt, trail_vars_nodup := hcw.trail_vars_nodup
        vals_domain := hcw.vals_domain, vals_true_iff := hcw.vals_true_iff
        vals_false_iff := hcw.vals_false_iff, lvl_le := hcw.lvl_le
        dec_earliest := hcw.dec_earliest, levels_inhabited := hcw.levels_inhabited
        level0_sound := hcw.level0_sound, trail_pos_inv := hcw.trail_pos_inv
        level0_rsn_none := hcw.level0_rsn_none, frame_trail_lt := hcw.frame_trail_lt
        frame_trail_mono := hcw.frame_trail_mono
        frame_trail_before_lt := hcw.frame_trail_before_lt
        reason_inv := hcw.reason_inv, reason_lit_mem := hcw.reason_lit_mem }
    exact coreWitnessInv_congr_vals (vs₁ := toArrVals s)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcw_eq
  have hlm_leg : FullLitMarksClear c s' :=
    ⟨fun v hv => hlm.1 v hv, fun l hl => hlm' l (by
      change l < 2 * (toFullHdr c s).max_vars.toNat; rwa [hmv])⟩
  have hdv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm_leg, hnd, hext, hcl0, hdm⟩
  exact hQ ret tmp' lm' mclr' wsort' scr' rsz' m' hdv' hret_ge hret_le hpre hpost
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `15`: `kissat_congruence_extract_gates`. -/
theorem congExtractGates_legacy_le :
    Proof.Congruence.Spec.fullCongExtractFromFidSpec.Le
      Spec.Congruence.congExtractGatesSpec := by
  rintro ⟨hp, gs, gc, tl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdv, hgs, hgc, hseq, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩ := hdv
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congExtractGatesArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractGatesArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congExtractGatesArrs, hcw.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd, hcw.watches,
    cg_congValsSound_of_core hcw (by dsimp only [toFullHdr]; rw [hcl0]),
    hcw.ext_sound, hmv.symm ▸ hlm.2,
    (by dsimp only [toFullHdr]; rw [hcl0]), hdm, hgs, hsc.symm ▸ hgc,
    hcv.symm ▸ congGateSeqOk_of_legacy hseq, by simpa only [sep_assoc] using hm, ?_⟩
  intro ret rsz' vs' m' h' hlens' har' hva' hwv' hws' hlm' hret_ge hret_le hseq' hm'
  let vs_m := arrOverlay congExtractGatesArrs vs' (toArrVals s)
  let s' := (patchAll s vs_m).withHdr h'
  have hin : ∀ x ∈ congExtractGatesArrs, (toArrVals s') x = vs' x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = vs' x
    rw [toArrVals_patchAll]; exact arrOverlay_mem hx
  have hout : ∀ x ∉ congExtractGatesArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = (toArrVals s) x
    rw [toArrVals_patchAll]; exact arrOverlay_not_mem hx
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  obtain ⟨hlen', hcvs', hal_s', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet (patchAll s vs_m) hlen hcfg
      (by
        have h0 := denseHdrBounds_of_legacy hlen
        exact
          { max_vars_lt := h0.max_vars_lt, arena_cap_lt := h0.arena_cap_lt
            wcap_lt := h0.wcap_lt, cur_vars_le := h0.cur_vars_le
            arena_len_le := h0.arena_len_le, wlen_le := h0.wlen_le
            trail_end_le := h0.trail_end_le, propagated_le := h0.propagated_le })
      hlens' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hin hout
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hva_s' : (toArrVals s').values = vs'.values := hin .values (by decide)
  have hlv_s' : (toArrVals s').level = (toArrVals s).level := hout .level (by decide)
  have hrs_s' : (toArrVals s').reason = (toArrVals s).reason := hout .reason (by decide)
  have htr_s' : (toArrVals s').trail = (toArrVals s).trail := hout .trail (by decide)
  have htp_s' : (toArrVals s').trail_pos = (toArrVals s).trail_pos := hout .trail_pos (by decide)
  have hft_s' : (toArrVals s').frame_trail = (toArrVals s).frame_trail :=
    hout .frame_trail (by decide)
  have hwv_s' : (toArrVals s').watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
  have har_s' : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
  have hws_s' : (toArrVals s').watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
  have hcw_eq : CoreWitnessInv F0 F_cur h' (toArrVals s) :=
    { hcw with
      arena := hcw.arena, watches := hcw.watches, ext_sound := hcw.ext_sound
      inconsistent_sound := hcw.inconsistent_sound, cur_level_le := hcw.cur_level_le
      trail_lits_lt := hcw.trail_lits_lt, trail_vars_nodup := hcw.trail_vars_nodup
      vals_domain := hcw.vals_domain, vals_true_iff := hcw.vals_true_iff
      vals_false_iff := hcw.vals_false_iff, lvl_le := hcw.lvl_le
      dec_earliest := hcw.dec_earliest, levels_inhabited := hcw.levels_inhabited
      level0_sound := hcw.level0_sound, trail_pos_inv := hcw.trail_pos_inv
      level0_rsn_none := hcw.level0_rsn_none, frame_trail_lt := hcw.frame_trail_lt
      frame_trail_mono := hcw.frame_trail_mono
      frame_trail_before_lt := hcw.frame_trail_before_lt
      reason_inv := hcw.reason_inv, reason_lit_mem := hcw.reason_lit_mem }
  have hcl_s' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero (patchAll s vs_m) hlen rfl hw0.cur_level_le
      (by dsimp only [h', FullHdr.set_res_sz, toFullHdr]; rw [hcl0])
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core_level0 hlen' hcl_s'
      (fun h0 => absurd h0 (by rw [hhdr]; exact hdm)) (by
        rw [hhdr]
        exact coreWitnessInv_congr_vals (hva_s'.trans hva') hlv_s' hrs_s' htr_s' htp_s' hft_s'
          (hwv_s'.trans hwv') (har_s'.trans har') (hws_s'.trans hws') hcw_eq)
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => ?_, fun l hl => ?_⟩
    · change ((toArrVals s') .mark)[v]?.getD 0#8 = 0#8
      rw [hout .mark (by decide)]; exact hlm.1 v hv
    · have h1 := hlm' l (by change l < 2 * (toFullHdr c s).max_vars.toNat; rwa [hmv])
      change ((toArrVals s') .lit_mark)[l]?.getD 0#8 = 0#8
      rw [hin .lit_mark (by decide)]; exact h1
  have hnd_leg : FullArenaVarsNodup s' := by
    have ha_eq : s'.core.arena = s.core.arena := har_s'.trans har'
    have hal_eq : s'.core.arena_len = s.core.arena_len := hal_s'.trans hal
    refine arenaVarsNodup_to_legacy ?_
    rw [hal_eq, ha_eq]; exact arenaVarsNodup_of_legacy hnd
  have hll_leg : FullLastLearnedWf s' :=
    fullLastLearnedWf_of_refs hlen hlen' hext (hout .last_learned (by decide)) (by
      have ha_eq : (toArrVals s').arena = (toArrVals s).arena := har_s'.trans har'
      rw [hhdr, ha_eq]; rfl)
  have hdv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm_leg, hnd_leg,
      ⟨hll_leg, (withHdr_extend_len_eq (patchAll s vs_m) rfl hext.2 rfl).symm ▸ hext.2⟩,
      hcl_s', hdm⟩
  exact hQ ret s' m' hdv' hcvs' rfl (hout .repr (by decide)) rfl hret_ge hret_le
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `16`: `kissat_congruence_match_and`. -/
theorem congMatchAnd_legacy_le :
    Proof.Congruence.Spec.fullCongAndMatchSpec.Le Spec.Congruence.congMatchAndSpec := by
  rintro ⟨hp, ent, ua, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, scr0, glen, R, hmaxA, rfl, hlen, hw0,
    hlm, hcl0, hrepr, hgl, hpre, hgat, htag, hua, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congMatchAndArrs (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, toArrVals s, scr0, glen,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congMatchAndArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmaxA, hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hsc ▸ c.hscr,
    arrLensOk_of_legacy hlen congMatchAndArrs,
    cg_congValsSound_of_core hcw (by dsimp only [toFullHdr]; rw [hcl0]),
    hmv.symm ▸ hlm.2, hcv.symm ▸ hrepr, hsc.symm ▸ hgl, hpre, hcv.symm ▸ hgat, htag,
    hcv.symm ▸ hua, by simpa only [sep_assoc] using hm, ?_⟩
  intro ok repr' lm' m' vs' hrlen hlmlen hlm' hrepr' hok hm'
  let s' : FullState := { s with core := { s.core with repr := repr', lit_mark := lm' } }
  have hin : ∀ x ∈ congMatchAndArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congMatchAndArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hlm_leg : FullLitMarksClear c s' := ⟨fun v hv => hlm.1 v hv, fun l hl => hlm' l (hmv ▸ hl)⟩
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ok repr' lm' m' (hmv ▸ hrlen) (hmv ▸ hlmlen) hlm_leg
    (hcv ▸ hrepr') hok (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `17`: `kissat_congruence_match_xor`. -/
theorem congMatchXor_legacy_le :
    Proof.Congruence.Spec.fullCongXorMatchSpec.Le Spec.Congruence.congMatchXorSpec := by
  rintro ⟨hp, ent, ua, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, scr0, glen, R, hmaxA, rfl, hlen, hw0,
    hcl0, hrepr, hcv2, hgl, hpre, hgat, htag, hua, htl_lt, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  rw [fullMem_carve_arrSet c s congMatchXorArrs (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, toArrVals s, scr0, glen,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congMatchXorArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmaxA, hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hsc ▸ c.hscr,
    arrLensOk_of_legacy hlen congMatchXorArrs,
    cg_congValsSound_of_core hcw (by dsimp only [toFullHdr]; rw [hcl0]),
    hcv.symm ▸ hrepr, hcv.symm ▸ hcv2, hsc.symm ▸ hgl, hpre, hcv.symm ▸ hgat, htag,
    hcv.symm ▸ hua, hcv.symm ▸ htl_lt, by simpa only [sep_assoc] using hm, ?_⟩
  intro ml repr' mclr' m' vs' hrlen hmclen hrepr' hml hm'
  let s' : FullState := { s with core := { s.core with repr := repr', min_clr := mclr' } }
  have hin : ∀ x ∈ congMatchXorArrs, (toArrVals s') x = vs' x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congMatchXorArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ ml repr' mclr' m' (hmv ▸ hrlen) (hmv ▸ hmclen) (hcv ▸ hrepr')
    (fun hne => by
      obtain ⟨h1, h2, h3, h4⟩ := hml hne
      exact ⟨h1, h2, hcv ▸ h3, h4⟩)
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `18`: `kissat_congruence_enqueue_var`. -/
theorem congEnqVar_legacy_le :
    Proof.Congruence.Spec.fullCongEnqVarSpec.Le Spec.Congruence.congEnqVarSpec := by
  rintro ⟨hp, co, v, ⟨⟩⟩ m Q X ⟨c, s, glen, hto, hts, R, rfl, hlen, hctx, hm, hQ⟩
  obtain ⟨_, _, _, _, hsc, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congEnqVarArrs (by decide)] at hm
  refine ⟨toFullHdr c s, toArrVals s, glen, hto, hts,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congEnqVarArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hsc ▸ c.hscr, arrLensOk_of_legacy hlen congEnqVarArrs, congQueueCtx_of_legacy hlen hctx,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro scr' m' hlen_scr hctx' heq hctrl hm'
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hin : ∀ x ∈ congEnqVarArrs, (toArrVals s') x =
      ((toArrVals s).set .scratch_buf scr') x := fun x hx => by
    cases x <;> first | rfl | exact absurd hx (by decide)
  have hout : ∀ x ∉ congEnqVarArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    cases x <;> first | rfl | exact absurd (by decide) hx
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hcfg : (toFullHdr c s).CfgEq (toFullHdr c s) := .refl _
  exact hQ scr' m' (hsc ▸ hlen_scr) (congQueueCtx_to_legacy hlen hctx') (fun hc => heq (hsc ▸ hc))
    (fun ob bo io qo hl => hctrl ob bo io qo (congCtrlLayout_of_legacy hlen hl))
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `19`: `kissat_congruence_eval_gate`. -/
theorem congEvalGate_legacy_le :
    Proof.Congruence.Spec.fullCongEvalGateSpec.Le Spec.Congruence.congEvalGateSpec := by
  rintro ⟨hp, g, hto, hts, nep, co, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, scr0, glen, R, hmaxA, rfl,
    hdv, hrepr, hts_pos, hts_lt, hg_lt, hgl_le, hht_le, hpre, hgat, hseq, hinseq, hhtinv, hctx,
    hm, hQ⟩
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congEvalGateArrs (by decide)] at hm
  refine ⟨maxA, F0, F_cur, toFullHdr c s, toArrVals s, scr0, glen,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congEvalGateArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmaxA, arrLensOk_of_legacy hlen congEvalGateArrs, congDenseCore_of_legacy hdv,
    hmv.symm ▸ hlm.2,
    hcv.symm ▸ hrepr, hts_pos, hts_lt, hg_lt, hgl_le, hsc.symm ▸ hht_le, hpre,
    hcv.symm ▸ hgat, hcv.symm ▸ congGateSeqOk_of_legacy hseq, congGateInSeq_of_legacy hinseq,
    hcv.symm ▸ congHtInv_of_legacy hhtinv, congQueueCtx_of_legacy hlen hctx,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hscr_o hseq' hstr hnon2 hht' hctx' hr0 huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congEvalGateArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', hal_s', hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  let vs_m := arrOverlay congEvalGateArrs vs' (toArrVals s)
  let s' := (patchAll s vs_m).withHdr h'
  have hscr_s' : s'.scratch.scratch_buf = vs'.scratch_buf := hin .scratch_buf (by decide)
  have hrepr_leg : FullCongReprInv F_cur (2 * s'.core.cur_vars) s'.core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq : s'.core.repr = vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  rw [congrArg BitVec.toNat hcv'] at hseq' hht'
  rw [← hhdr] at hctx'
  rw [← hscr_s'] at hctx'
  exact hQ r s' m' hdv' hcvs' hfuel' (by rw [hal_s', congrArg BitVec.toNat hal', hal])
    hrepr_leg (fun idx hi hor => by rw [hscr_s']; exact hscr_o idx hi hor)
    (by rw [hcvs', hscr_s']; exact hcv ▸ congGateSeqOk_to_legacy hseq')
    (by rw [hscr_s']; exact hstr) (fun hne idx hi => by rw [hscr_s']; exact hnon2 hne idx hi)
    (by rw [hcvs', hscr_s']; exact hcv ▸ congHtInv_to_legacy hht')
    (congQueueCtx_to_legacy hdv'.1 hctx')
    (fun h0 idx hi1 hi2 hi3 => by
      obtain ⟨hA, hB⟩ := hr0 h0 idx (hsc ▸ hi1) hi2 hi3
      refine ⟨fun heq => by rw [hscr_s']; exact hA (hsc ▸ heq), fun ob bo io qo hl => ?_⟩
      rw [hscr_s']; exact hB ob bo io qo (congCtrlLayout_of_legacy hlen hl))
    huns (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `20`: `kissat_congruence_worklist`. -/
theorem congWorklist_legacy_le :
    Proof.Congruence.Spec.fullCongWorklistSpec.Le Spec.Congruence.congWorklistSpec := by
  rintro ⟨hp, gl, co, tl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, scr0, ob, bo, io, qo, hto, hts, R, rfl,
    hdv, hrepr, hgl_pos, hht_le, hctrl, hseq, hpre, hhtinv, hm, hQ⟩
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congEvalGateArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s, scr0, ob, bo, io, qo, hto, hts,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congEvalGateArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congEvalGateArrs, congDenseCore_of_legacy hdv,
    hmv.symm ▸ hlm.2,
    hcv.symm ▸ hrepr, hgl_pos, hht_le, congCtrlLayout_of_legacy hlen hctrl,
    hcv.symm ▸ congGateSeqOk_of_legacy hseq, hpre, hcv.symm ▸ congHtInv_of_legacy hhtinv,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congEvalGateArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congEvalGateArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congEvalGateArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congEvalGateArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv' hcvs' hfuel' hrepr_leg hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `21`: `kissat_congruence_sift_pairs`. -/
theorem congSiftPairs_legacy_le :
    Proof.Congruence.Spec.fullCongSiftPairsFidSpec.Le Spec.Congruence.congSiftPairsSpec := by
  rintro ⟨ap, st, n, ⟨⟩⟩ m Q X ⟨P, a, R, h1, h2, h3, hp, hm, hQ⟩
  exact ⟨P, a, R, h1, h2, h3, hp, hm, hQ⟩

/-- `22`: `kissat_congruence_sort_pairs`. -/
theorem congSortPairs_legacy_le :
    Proof.Congruence.Spec.fullCongSortPairsFidSpec.Le Spec.Congruence.congSortPairsSpec := by
  rintro ⟨ap, n, ⟨⟩⟩ m Q X ⟨P, a, R, h1, h2, hp, hm, hQ⟩
  exact ⟨P, a, R, h1, h2, hp, hm, hQ⟩

/-- `23`: `kissat_congruence_forward_subsume`. -/
theorem congFwdSubsume_legacy_le :
    Proof.Congruence.Spec.fullCongFwdSubsumeSpec.Le Spec.Congruence.congFwdSubsumeSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdv, hrepr, hm, hQ⟩
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congFwdSubsumeArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congFwdSubsumeArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congFwdSubsumeArrs, congDenseCore_of_legacy hdv,
    hmv.symm ▸ hlm.2,
    hcv.symm ▸ hrepr, by simpa only [sep_assoc] using hm, ?_⟩
  intro r h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd' hrefs' hrepr'
    hr huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congFwdSubsumeArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  have hrepr_leg : FullCongReprInv F_cur (2 * ((patchAll s (arrOverlay congFwdSubsumeArrs vs'
      (toArrVals s))).withHdr h').core.cur_vars) ((patchAll s (arrOverlay congFwdSubsumeArrs vs'
      (toArrVals s))).withHdr h').core.repr := by
    rw [hcvs', ← hcv]
    have hrep_eq :
        ((patchAll s (arrOverlay congFwdSubsumeArrs vs' (toArrVals s))).withHdr h').core.repr =
          vs'.repr := hin .repr (by decide)
    rw [hrep_eq, ← congrArg BitVec.toNat hcv']; exact hrepr'
  exact hQ r _ m' hdv' hcvs' hfuel' hrepr_leg hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `24`: `kissat_congruence_u64_sift`. -/
theorem congU64Sift_legacy_le :
    Proof.Congruence.Spec.fullCongU64SiftM7Spec.Le Spec.Congruence.congU64SiftSpec := by
  rintro ⟨a, st, n, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, h3, hh, hm, hQ⟩
  exact ⟨xs, R, h1, h2, h3, hh, hm, hQ⟩

/-- `25`: `kissat_congruence_u64_sort`. -/
theorem congU64Sort_legacy_le :
    Proof.Congruence.Spec.fullCongU64SortM7Spec.Le Spec.Congruence.congU64SortSpec := by
  rintro ⟨a, n, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, hm, hQ⟩
  exact ⟨xs, R, h1, h2, hm, hQ⟩

/-- `26`: `kissat_congruence_bsearch_u64`. -/
theorem congBsearchU64_legacy_le :
    Proof.Congruence.Spec.fullCongBsearchU64M7Spec.Le Spec.Congruence.congBsearchU64Spec := by
  rintro ⟨a, lo, hi, key, ⟨⟩⟩ m Q X ⟨xs, R, h1, h2, h3, hs, hm, hQ⟩
  exact ⟨xs, R, h1, h2, h3, hs, hm, hQ⟩

/-- `27`: `kissat_congruence_copy_condbin`. -/
theorem congCopyCondbin_legacy_le :
    Proof.Congruence.Spec.fullCongCopyCondbinM7Spec.Le Spec.Congruence.congCopyCondbinSpec := by
  rintro ⟨hp, lit, out, cap, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, out0, R, rfl, hlen, hw0, hcl0, hdm,
    hlit, hout0, hcap, hm, hQ⟩
  obtain ⟨_, _, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0]
  rw [fullMemNoWks3_eq_arrSet c s,
    ArrSet.carve congCopyCondbinArrs (by decide) noWks3Tags_nodup (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s, out0,
    ArrSet (toFullHdr c s) (noWks3Tags.filter (· ∉ congCopyCondbinArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen congCopyCondbinArrs,
    hcw.arena, hcw.watches,
    cg_congValsSound_of_core hcw hcl_hdr, hcl_hdr, hdm, hcv.symm ▸ hlit, hout0, hcap, ?_, ?_⟩
  · refine sep_cast hm ?_
    rw [arrSet_copyCondbin]; ac_rfl
  · intro cnt out' m' hout' hcnt hsorted hcb hm'
    refine hQ cnt out' m' hout' hcnt hsorted (fun k hk => hcv ▸ hcb k hk) ?_
    rw [fullMemNoWks3_eq_arrSet c s,
      ArrSet.carve congCopyCondbinArrs (by decide) noWks3Tags_nodup (by decide)]
    refine sep_cast hm' ?_
    rw [arrSet_copyCondbin]; ac_rfl

/-- `28`: `kissat_congruence_extract_condeq`. -/
theorem congExtractCondeq_legacy_le :
    Proof.Congruence.Spec.fullCongExtractCondeqM7Spec.Le
      Spec.Congruence.congExtractCondeqSpec := by
  rintro ⟨cb, m0, ceq, cap, ⟨⟩⟩ m Q X
    ⟨F_cur, cv, lit, cbxs, ceq0, R, h1, h2, hs, hcb, h4, h5, hm, hQ⟩
  exact ⟨F_cur, cv, lit, cbxs, ceq0, R, h1, h2, hs, hcb, h4, h5, hm, hQ⟩

/-- `29`: `kissat_congruence_merge_condeq`. -/
theorem congMergeCondeq_legacy_le :
    Proof.Congruence.Spec.fullCongMergeCondeqM7Spec.Le
      Spec.Congruence.congMergeCondeqSpec := by
  rintro ⟨hp, cond, pn, nn, gl, gc, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, wk1, wk2, R, h3, hmaxA,
    rfl, hlen, hw0, hcv3, hcond, hgc, hpn, hnn, hwk1, hwk2, hpos, hneg, hseq, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hscr_len := hlen.scratch_ok.scratch_buf_len
  rw [fullMemNoWks3_eq_arrSet c s,
    ArrSet.carve [.scratch_buf] (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; decide)
      noWks3Tags_nodup (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, s.scratch.scratch_buf, wk1, wk2,
    ArrSet (toFullHdr c s) (noWks3Tags.filter (· ∉ [.scratch_buf])) (toArrVals s) ⋆
      c.pad ⋆ R,
    h3, hmaxA, hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hsc ▸ c.hscr,
    hcv.symm ▸ hcv3, hcv.symm ▸ hcond, hsc.symm ▸ hscr_len, hsc.symm ▸ hgc, hpn, hnn, hwk1, hwk2,
    hcv.symm ▸ hpos, hcv.symm ▸ hneg, hcv.symm ▸ congGateSeqOk_of_legacy hseq, ?_, ?_⟩
  · refine sep_cast hm ?_
    rw [arrSet_scratch_buf]; dsimp only [toArrVals]; ac_rfl
  · intro ret scr' m' hscrl hret hpre hseq' hm'
    let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
    have hno : ArrSet (toFullHdr c s') (noWks3Tags.filter (· ∉ [.scratch_buf])) (toArrVals s') =
        ArrSet (toFullHdr c s) (noWks3Tags.filter (· ∉ [.scratch_buf])) (toArrVals s) :=
      ArrSet.congr_vals fun a ha => by
        have hne : a ≠ .scratch_buf := (List.mem_filter.mp ha).2 |> fun h => by
          simpa using h
        cases a <;> first | exact absurd rfl hne | rfl
    refine hQ ret scr' m' (hsc ▸ hscrl) hret hpre (hcv ▸ congGateSeqOk_to_legacy hseq') ?_
    rw [fullMemNoWks3_eq_arrSet c s',
      ArrSet.carve [.scratch_buf] (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; decide)
        noWks3Tags_nodup (by decide), hno]
    refine sep_cast hm' ?_
    rw [arrSet_scratch_buf]; dsimp only [toArrVals]; ac_rfl

/-- `30`: `kissat_congruence_extract_ites`. -/
theorem congExtractItes_legacy_le :
    Proof.Congruence.Spec.fullCongExtractIteAllM7Spec.Le
      Spec.Congruence.congExtractItesSpec := by
  rintro ⟨hp, gl, gc, tl, ⟨⟩⟩ m Q X ⟨maxA, c, F0, F_cur, s, R, h3, hmaxA, rfl, hdv, hgl, hgc,
    hseq, hm, hQ⟩
  obtain ⟨hlen, hw0, hlm, hnd, hext, hcl0, hdm⟩ := hdv
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hcw := coreWitnessInv_of_legacy hlen hw0
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0]
  rw [fullMem_carve_arrSet c s congExtractItesArrs (by decide)] at hm
  refine ⟨maxA, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congExtractItesArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    h3, hmaxA, denseHdrBounds_of_legacy hlen, congCapBounds_of_legacy hlen,
    arrLensOk_of_legacy hlen congExtractItesArrs, hcw.arena,
    hcw.watches, cg_congValsSound_of_core hcw hcl_hdr, hcl_hdr, hdm, hgl,
    hsc.symm ▸ hgc, hcv.symm ▸ congGateSeqOk_of_legacy hseq, by simpa only [sep_assoc] using hm,
    ?_⟩
  intro ret wlen' wu' oom' vs' m' h' hb' hlens' hmws' hfl' hva' har' hret_ge hret_le hpre hseq' hm'
  let vs_m := arrOverlay congExtractItesArrs vs' (toArrVals s)
  let s' := (patchAll s vs_m).withHdr h'
  have hin : ∀ x ∈ congExtractItesArrs, (toArrVals s') x = vs' x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = vs' x
    rw [toArrVals_patchAll]; exact arrOverlay_mem hx
  have hout : ∀ x ∉ congExtractItesArrs, (toArrVals s') x = (toArrVals s) x := fun x hx => by
    change (toArrVals (patchAll s vs_m)) x = (toArrVals s) x
    rw [toArrVals_patchAll]; exact arrOverlay_not_mem hx
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  obtain ⟨hlen', hcvs', hal_s', _, _, _, _, _⟩ :=
    lengthsOk_of_arrSet (patchAll s vs_m) hlen hcfg hb' hlens' rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl hin hout
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hcl_s' : s'.core.cur_level = 0 :=
    withHdr_cur_level_zero (patchAll s vs_m) hlen rfl hw0.cur_level_le hcl_hdr
  have har_s' : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
  have hwv_eq : (toArrVals s').watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
  have hws_eq : (toArrVals s').watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
  have hva_s' : (toArrVals s').values = vs'.values := hin .values (by decide)
  have har_eq : (toArrVals s').arena = (toArrVals s).arena := har_s'.trans har'
  have hva_eq : (toArrVals s').values = (toArrVals s).values := hva_s'.trans hva'
  have hlv_eq : (toArrVals s').level = (toArrVals s).level := hout .level (by decide)
  have hrs_eq : (toArrVals s').reason = (toArrVals s).reason := hout .reason (by decide)
  have htr_eq : (toArrVals s').trail = (toArrVals s).trail := hout .trail (by decide)
  have htp_eq : (toArrVals s').trail_pos = (toArrVals s).trail_pos := hout .trail_pos (by decide)
  have hft_eq : (toArrVals s').frame_trail = (toArrVals s).frame_trail :=
    hout .frame_trail (by decide)
  have hcw' : CoreWitnessInv F0 F_cur h' (toArrVals s') := by
    have har_c : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat
        (toArrVals s').arena := by
      rw [har_eq]; exact hcw.arena
    have hwt_c : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode (toArrVals s').arena (toArrVals s').watch_vec (toArrVals s').watch_stk := by
      rw [har_s', hwv_eq, hws_eq]; exact hmws'
    have hct_c : ClauseTrailOk F0 F_cur h' (toArrVals s') := by
      have hm9 := coreWitnessInv_to_clauseTrailOk hcw
      exact
        { ext_sound := hm9.ext_sound
          inconsistent_sound := hm9.inconsistent_sound
          cur_level_le := hm9.cur_level_le
          trail_lits_lt := htr_eq.symm ▸ hm9.trail_lits_lt
          trail_vars_nodup := htr_eq.symm ▸ hm9.trail_vars_nodup
          vals_domain := hva_eq.symm ▸ hm9.vals_domain
          vals_true_iff := hva_eq.symm ▸ htr_eq.symm ▸ hm9.vals_true_iff
          vals_false_iff := hva_eq.symm ▸ htr_eq.symm ▸ hm9.vals_false_iff
          lvl_le := hlv_eq.symm ▸ htr_eq.symm ▸ hm9.lvl_le
          dec_earliest := hlv_eq.symm ▸ hrs_eq.symm ▸ htr_eq.symm ▸ hm9.dec_earliest
          levels_inhabited := hlv_eq.symm ▸ htr_eq.symm ▸ hm9.levels_inhabited
          level0_sound := hlv_eq.symm ▸ htr_eq.symm ▸ hm9.level0_sound
          trail_pos_inv := htp_eq.symm ▸ htr_eq.symm ▸ hm9.trail_pos_inv
          level0_rsn_none := hlv_eq.symm ▸ hrs_eq.symm ▸ htr_eq.symm ▸ hm9.level0_rsn_none
          frame_trail_lt := hft_eq.symm ▸ hm9.frame_trail_lt
          frame_trail_mono := hft_eq.symm ▸ hm9.frame_trail_mono
          frame_trail_before_lt :=
            hft_eq.symm ▸ hlv_eq.symm ▸ htr_eq.symm ▸ hm9.frame_trail_before_lt }
    exact coreWitnessInv_of_clauseTrailOk_lvl0 hct_c hcl_hdr har_c hwt_c
      (by rw [har_eq]; exact hcw.srch_ok)
  have hw_leg : FullWitnessInv c F0 F_cur s'.core :=
    fullWitnessInv_of_core_level0 hlen' hcl_s'
      (fun h0 => absurd h0 (by rw [hhdr]; exact hdm)) (hhdr ▸ hcw')
  have hlm_leg : FullLitMarksClear c s' := by
    refine ⟨fun v hv => ?_, fun l hl => ?_⟩
    · change ((toArrVals s') .mark)[v]?.getD 0#8 = 0#8
      rw [hout .mark (by decide)]; exact hlm.1 v hv
    · change ((toArrVals s') .lit_mark)[l]?.getD 0#8 = 0#8
      rw [hout .lit_mark (by decide)]; exact hlm.2 l hl
  have hnd_leg : FullArenaVarsNodup s' := by
    have ha_core : s'.core.arena = s.core.arena := har_eq
    have hal_eq : s'.core.arena_len = s.core.arena_len := hal_s'.trans hal
    refine arenaVarsNodup_to_legacy ?_
    rw [hal_eq, ha_core]; exact arenaVarsNodup_of_legacy hnd
  have hll_leg : FullLastLearnedWf s' :=
    fullLastLearnedWf_of_refs hlen hlen' hext (hout .last_learned (by decide)) (by
      rw [hhdr, har_eq]; rfl)
  have hext_len_eq : s'.scratch.extend_len = s.scratch.extend_len :=
    withHdr_extend_len_eq (patchAll s vs_m) rfl hext.2 rfl
  have hdv' : FullDenseInvW c F0 F_cur s' :=
    ⟨hlen', hw_leg, hlm_leg, hnd_leg, ⟨hll_leg, hext_len_eq.symm ▸ hext.2⟩, hcl_s', hdm⟩
  exact hQ ret s' m' hdv' hcvs' rfl (hout .repr (by decide)) rfl
    (hout .tarjan_mark (by decide)) (hout .extend_stk (by decide)) hext_len_eq
    (hout .last_learned (by decide)) rfl rfl hret_ge hret_le
    (fun idx hi => by
      change ((toArrVals s') .scratch_buf)[idx]? = s.scratch.scratch_buf[idx]?
      rw [hin .scratch_buf (by decide)]; exact hpre idx hi)
    (hcv ▸ congGateSeqOk_to_legacy hseq')
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `31`: `kissat_congruence`. -/
theorem congDense_legacy_le :
    Proof.Congruence.Spec.fullCongruenceDenseSpec.Le Spec.Congruence.congDenseSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hd, hm, hQ⟩
  obtain ⟨F_cur, hdv⟩ := hd.exists_witness
  have hlen := hdv.1; have hlm := hdv.2.2.1; have hext := hdv.2.2.2.2.1
  have hcl0 := hdv.2.2.2.2.2.1
  obtain ⟨hmv, _, _, _, _, _, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s congAllArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ congAllArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    arrLensOk_of_legacy hlen congAllArrs, congDenseCore_of_legacy hdv, hmv.symm ▸ hlm.2,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r F_cur' h' vs' m' hcfg hlens' hc' hlm' hcv' hfuel' hal' htl' hmc' hext' hdel' hd'
    hrefs' hr huns hm'
  have hlm_ov : CongLitMarksClear h'.max_vars.toNat
      ((arrOverlay congAllArrs vs' (toArrVals s)).lit_mark) := by
    rw [arrOverlay_lit_mark_mem (by decide)]
    exact hlm'
  obtain ⟨hdv', hcvs', _, hin, hout, hhdr⟩ :=
    fullDenseInvW_of_arrSet hlen hlm hcl0 hext hcfg hlens' hc' hlm_ov hcv' htl' hmc' hext'
      (by decide) (by decide) (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        exact Or.inl (by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)) hrefs'
  exact hQ r _ m' hdv'.toDense hcvs' hfuel' hr huns
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-! ## 4. Row-Wise `SpecRowsLe` Refinement Table -/

/-- Row-wise refinement across all `32` `Proof.Congruence.Spec.specs` vs
`Spec.Congruence.specs`. -/
theorem congruence_specRowsLe :
    SpecRowsLe Proof.Congruence.Spec.specs Spec.Congruence.specs :=
  .cons (SpecEntryLe.of_same congFind_legacy_le) <|
  .cons (SpecEntryLe.of_same congMerge_legacy_le) <|
  .cons (SpecEntryLe.of_same congMarkTrail_legacy_le) <|
  .cons (SpecEntryLe.of_same congUnitFold_legacy_le) <|
  .cons (SpecEntryLe.of_same congEquivFold_legacy_le) <|
  .cons (SpecEntryLe.of_same congEmitXor_legacy_le) <|
  .cons (SpecEntryLe.of_same congHasClauseK_legacy_le) <|
  .cons (SpecEntryLe.of_same congEmitXor4_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractXorK_legacy_le) <|
  .cons (SpecEntryLe.of_same congTryXorIte_legacy_le) <|
  .cons (SpecEntryLe.of_same congCountBins_legacy_le) <|
  .cons (SpecEntryLe.of_same congMatchBinary_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractBinaries_legacy_le) <|
  .cons (SpecEntryLe.of_same congFindUnitsEquivs_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractAndClause_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractGates_legacy_le) <|
  .cons (SpecEntryLe.of_same congMatchAnd_legacy_le) <|
  .cons (SpecEntryLe.of_same congMatchXor_legacy_le) <|
  .cons (SpecEntryLe.of_same congEnqVar_legacy_le) <|
  .cons (SpecEntryLe.of_same congEvalGate_legacy_le) <|
  .cons (SpecEntryLe.of_same congWorklist_legacy_le) <|
  .cons (SpecEntryLe.of_same congSiftPairs_legacy_le) <|
  .cons (SpecEntryLe.of_same congSortPairs_legacy_le) <|
  .cons (SpecEntryLe.of_same congFwdSubsume_legacy_le) <|
  .cons (SpecEntryLe.of_same congU64Sift_legacy_le) <|
  .cons (SpecEntryLe.of_same congU64Sort_legacy_le) <|
  .cons (SpecEntryLe.of_same congBsearchU64_legacy_le) <|
  .cons (SpecEntryLe.of_same congCopyCondbin_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractCondeq_legacy_le) <|
  .cons (SpecEntryLe.of_same congMergeCondeq_legacy_le) <|
  .cons (SpecEntryLe.of_same congExtractItes_legacy_le) <|
  .cons (SpecEntryLe.of_same congDense_legacy_le) .nil

theorem congruence_cert :
    SegCert Proofs.Congruence.deps Src.Congruence.fns Spec.Congruence.specs :=
  Proofs.Congruence.cert

/-! ## 5. Single-Line `#print axioms` (`<= std3`) -/

#print axioms congruence_specs_length
#print axioms congruence_specs_sigs
#print axioms congFind_legacy_le
#print axioms congMerge_legacy_le
#print axioms congMarkTrail_legacy_le
#print axioms congUnitFold_legacy_le
#print axioms congEquivFold_legacy_le
#print axioms congEmitXor_legacy_le
#print axioms congHasClauseK_legacy_le
#print axioms congEmitXor4_legacy_le
#print axioms congExtractXorK_legacy_le
#print axioms congTryXorIte_legacy_le
#print axioms congCountBins_legacy_le
#print axioms congMatchBinary_legacy_le
#print axioms congExtractBinaries_legacy_le
#print axioms congFindUnitsEquivs_legacy_le
#print axioms congExtractAndClause_legacy_le
#print axioms congExtractGates_legacy_le
#print axioms congMatchAnd_legacy_le
#print axioms congMatchXor_legacy_le
#print axioms congEnqVar_legacy_le
#print axioms congEvalGate_legacy_le
#print axioms congWorklist_legacy_le
#print axioms congSiftPairs_legacy_le
#print axioms congSortPairs_legacy_le
#print axioms congFwdSubsume_legacy_le
#print axioms congU64Sift_legacy_le
#print axioms congU64Sort_legacy_le
#print axioms congBsearchU64_legacy_le
#print axioms congCopyCondbin_legacy_le
#print axioms congExtractCondeq_legacy_le
#print axioms congMergeCondeq_legacy_le
#print axioms congExtractItes_legacy_le
#print axioms congDense_legacy_le
#print axioms congruence_specRowsLe
#print axioms congruence_cert

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_mark_trail_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_unit_fold_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_equiv_fold_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_has_clause_k_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor4_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_xor_k_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_try_xor_ite_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_count_binaries_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_binary_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_binaries_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find_units_equivs_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_and_clause_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_gates_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_and_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_xor_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_enqueue_var_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_eval_gate_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_worklist_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_pairs_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sort_pairs_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_forward_subsume_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sift_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sort_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_bsearch_u64_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_copy_condbin_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_condeq_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge_condeq_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_ites_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Congruence.cert
#assert_std3 LeanQbeTest.T.KissatCongruenceSpecTest.congruence_specRowsLe

end LeanQbeTest.T.KissatCongruenceSpecTest
