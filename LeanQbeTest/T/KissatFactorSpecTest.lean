/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.KissatFactorSpecBase
import LeanQbe.T.Examples.Kissat.Spec.Factor
import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_steps_cap
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_clause_lines
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_heap_up
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_heap_down
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_count_literal_degree
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_connect_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_match_large
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_scan_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_pick_candidate
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_filter_row
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_commit
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_try_literal
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_update_literal
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_has_factor_candidates
import LeanQbe.T.Examples.Kissat.Proof.Factor.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity, Legacy Entailment & Std3 Verification for `Spec.Factor` (`KissatFactorSpecTest`)

Verifies:
1. Full `Spec.Factor.specs` (`15` fns) table length, signature parity with `Src.Factor.fns`,
   uniqueness (`Nodup`), and non-exiting contracts (`noExit`).
2. `LegacyBridge` / `LegacyBridgeArrSet` entailment (`oldSpec.Le newSpec`) across all `15`
   Factor functions and row-wise `factor_specRowsLe : SpecRowsLe Proof.Factor.Spec.specs
   Spec.Factor.specs`.
3. `Proofs.Factor.cert` and `#assert_std3` + single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatFactorSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Table Length, Signature Parity & Structural Checks -/

theorem factor_specs_length_15 : Spec.Factor.specs.length = 15 := rfl

theorem factor_specs_length :
    Spec.Factor.specs.length = Src.Factor.fns.length := rfl

theorem factor_specs_sigs :
    Spec.Factor.specs.map SpecEntry.sig = Src.Factor.fns.map Fn.sig := rfl

theorem factor_specs_nodup :
    (Spec.Factor.specs.map SpecEntry.name).Nodup := by decide

theorem factor_specs_noExit :
    Spec.Factor.specs.all SpecEntry.noExit = true := rfl


/-! ## 3. All `15` Per-Function Legacy Specification Refinements (`oldSpec.Le newSpec`) -/

/-- `[0]`: `kissat_factor_steps_cap`. -/
theorem factorStepsCap_legacy_le :
    Proof.Factor.Spec.fidBvaStepsCapSpec.Le Spec.Factor.factorStepsCapSpec := by
  intro ⟨cap, ⟨⟩⟩ m Q X hQ; exact hQ

/-- `[1]`: `kissat_factor_clause_lines`. -/
theorem factorClauseLines_legacy_le :
    Proof.Factor.Spec.fidBvaClinesSpec.Le Spec.Factor.factorClauseLinesSpec := by
  intro ⟨_n, ⟨⟩⟩ m Q X hQ; exact hQ _

/-- `[2]`: `kissat_factor_heap_up`. -/
theorem factorHeapUp_legacy_le :
    Proof.Factor.Spec.fidFheapUpSpec.Le Spec.Factor.factorHeapUpSpec := by
  rintro ⟨hp_p, ps_p, deg_p, p, ⟨⟩⟩ m Q X
    ⟨nl, hp, ps, deg, R, h1, h2, h3, h4, h5, h6, hm, hQ⟩
  exact ⟨nl, hp, ps, deg, R, h1, h2, h3, h4, h5, h6, hm, hQ⟩

/-- `[3]`: `kissat_factor_heap_down`. -/
theorem factorHeapDown_legacy_le :
    Proof.Factor.Spec.fidFheapDownSpec.Le Spec.Factor.factorHeapDownSpec := by
  rintro ⟨hp_p, ps_p, deg_p, p, n, ⟨⟩⟩ m Q X
    ⟨nl, hp, ps, deg, R, h1, h2, h3, h4, h5, h6, h7, hm, hQ⟩
  exact ⟨nl, hp, ps, deg, R, h1, h2, h3, h4, h5, h6, h7, hm, hQ⟩

/-- `[4]`: `kissat_factor_count_literal_degree`. -/
theorem factorCountLitDeg_legacy_le :
    Proof.Factor.Spec.fidBvaCountLitDegSpec.Le Spec.Factor.factorCountLitDegSpec := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hlit, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s factorCountDegArrs (by decide)] at hm
  refine ⟨toFullHdr c s, toArrVals s, _, hmv ▸ c.hmaxv,
    by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hcv ▸ hlit,
    arrLensOk_of_legacy hlen factorCountDegArrs, by simpa only [sep_assoc] using hm, hQ _⟩

/-- `[5]`: `kissat_factor_connect_clauses`. -/
theorem factorConnectClauses_legacy_le :
    Proof.Factor.Spec.fidBvaConnectClausesSpec.Le Spec.Factor.factorConnectClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hinv, hm, hQ⟩
  have hlen := hinv.1
  have hbase := hinv.2.1
  have hlm_in := hinv.2.2.1
  have hnd_in := hinv.2.2.2.1
  have hext_in := hinv.2.2.2.2.1
  have hcl0_in := hinv.2.2.2.2.2.1
  have hdm_bv : (toFullHdr c s).dense_mode ≠ 0#64 := hinv.2.2.2.2.2.2
  obtain ⟨_, _, _, _, _, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s hlen
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0_in]
  have hw0 : Level0WitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) :=
    level0WitnessInv_of_legacy hlen hcl0_in hbase
  have hwat : Spec.Dense.ModeWatchesInv F_cur (toFullHdr c s).cur_vars.toNat
      (toFullHdr c s).arena_len.toNat (toFullHdr c s).wlen.toNat (toFullHdr c s).dense_mode
      (toArrVals s).arena (toArrVals s).watch_vec (toArrVals s).watch_stk := by
    simpa only [hcv, hal, hwl, toArrVals] using hw0.watches
  have hv_snd : WatchLevel0ValsSound F_cur (toFullHdr c s).cur_vars.toNat (toArrVals s).values :=
    { domain := hw0.vals_domain
      false_sound := fun l hl hf => by
        obtain ⟨i, hi, heq⟩ := (hw0.vals_false_iff l hl).mp hf
        have hce := hw0.level0_sound i hi
        have hxor : ((toArrVals s).trail[i]?.getD 0#32).toNat = l ^^^ 1 := heq
        rwa [hxor] at hce }
  rw [fullMem_carve_arrSet c s factorConnectArrs (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorConnectArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    factorHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen factorConnectArrs, hcl_bv, hdm_bv,
    hw0.arena, hwat, hv_snd, by simpa only [sep_assoc] using hm, ?_⟩
  intro wlen' wu' oom' fl' wvec' rp' wstk' ws' ws1' ws2' tm' m' h' vs' hbd' hlens' hfw' hm'
  let s0 := patchAllArrVals s vs'
  let s' := s0.withHdr h'
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hin : ∀ a ∈ factorConnectArrs, (toArrVals s') a = vs' a := fun _ _ => rfl
  have hout : ∀ a ∉ factorConnectArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    simp only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals]
    cases a <;> first | rfl | exact absurd (by decide : _ ∈ factorConnectArrs) ha
  obtain ⟨hlen', hcv', hal', hwl', hte', _⟩ := lengthsOk_of_factorArrSet s0 hlen hcfg
    (by change s.core.cur_vars ≤ (toFullHdr c s).cur_vars.toNat; rw [hcv]; exact Nat.le_refl _)
    hbd'.cur_vars_le hbd'.arena_len_le hbd'.wlen_le hbd'.trail_end_le hbd'.propagated_le
    rfl rfl hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 := by
    have hte_lt : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le
      have := c.hmaxv; unfold dimacsBound at this; omega
    have hcl_lt : s0.core.cur_level < 2 ^ 64 := by
      change s.core.cur_level < 2 ^ 64; omega
    simp only [s', withHdr_core_cur_level]; rw [keep_nat_eq hcl_lt h'.cur_level]
    change (h'.cur_level).toNat = 0; rw [show h'.cur_level = (toFullHdr c s).cur_level by rfl]
    dsimp only [toFullHdr]; rw [hcl0_in]; rfl
  have hcv_eq' : s'.core.cur_vars = s.core.cur_vars := by rw [hcv']; exact hcv
  have hal_eq' : s'.core.arena_len = s.core.arena_len := by rw [hal']; exact hal
  have har_eq' : s'.core.arena = s.core.arena := hin .arena (by decide)
  have hf_eq' : s'.core.fuel = s.core.fuel := rfl
  have hsb_eq' : s'.scratch.scratch_buf = s.scratch.scratch_buf := hout .scratch_buf (by decide)
  have hval_eq' : s'.core.vals = s.core.vals := hin .values (by decide)
  have htr_eq' : s'.core.trl = s.core.trl := hout .trail (by decide)
  have htp_eq' : s'.core.trail_pos = s.core.trail_pos := hout .trail_pos (by decide)
  have hlv_eq' : s'.core.lvl = s.core.lvl := hout .level (by decide)
  have hrs_eq' : s'.core.rsns = s.core.rsns := hout .reason (by decide)
  have hft_eq' : s'.core.frame_trail = s.core.frame_trail := hout .frame_trail (by decide)
  have hinc_eq' : s'.core.inconsistent = s.core.inconsistent := rfl
  have hwat_s : Proof.Spec.FactorWatchesInv F_cur s'.core := by
    have hw_t : Spec.Watch.FactorWatchesInv F_cur (toFullHdr c s').cur_vars.toNat
        (toFullHdr c s').arena_len.toNat (toFullHdr c s').wlen.toNat
        (toArrVals s').arena (toArrVals s').watch_vec (toArrVals s').watch_stk := by
      have har_a : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
      have hwv_a : (toArrVals s').watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
      have hws_a : (toArrVals s').watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
      rw [hhdr, har_a, hwv_a, hws_a]; exact hfw'
    rw [(hdr_toNat_eqs c s' hlen').2.2.2.2.2.1,
        (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.1,
        (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.2.1] at hw_t
    exact factorWatchesInv_to_legacy hw_t
  have hw_leg : FullWitnessInv c F0 F_cur s'.core.stripWatches :=
    { ext_sound := hcv_eq'.symm ▸ hbase.ext_sound
      inconsistent_sound := hinc_eq'.symm ▸ hbase.inconsistent_sound
      arena := by
        have ha_s := hbase.arena
        refine ⟨by dsimp only [FullCoreState.stripWatches]; rw [hal_eq']; exact ha_s.len_ok,
          ?_, ?_, ?_, ?_⟩
        · intro r hr; dsimp only [FullCoreState.stripWatches] at hr ⊢
          rw [har_eq', hal_eq'] at hr ⊢; exact ha_s.refs_wf r hr
        · intro r hr; dsimp only [FullCoreState.stripWatches] at hr ⊢
          rw [har_eq', hal_eq'] at hr ⊢; exact ha_s.shrk_term r hr
        · intro r hr hng; dsimp only [FullCoreState.stripWatches] at hr hng ⊢
          rw [har_eq', hal_eq', hcv_eq'] at hr hng ⊢; exact ha_s.lits_lt r hr hng
        · intro r hr hng; dsimp only [FullCoreState.stripWatches] at hr hng ⊢
          rw [har_eq', hal_eq'] at hr hng ⊢; exact ha_s.entails r hr hng
      watches := stripWatches_watchesInv F_cur s'.core
      bcp_ok :=
        { srch_ok := fun r hr hng => by
            have hsr := hbase.bcp_ok.srch_ok r
              (by dsimp only [FullCoreState.stripWatches] at hr ⊢
                  rwa [har_eq', hal_eq'] at hr)
              (by simpa only [FullCoreState.stripWatches, fullArenaClauseGarbCore,
                  fullArenaHdrCore, har_eq'] using hng)
            exact ⟨by simpa only [FullCoreState.stripWatches, har_eq'] using hsr.1,
              by simpa only [FullCoreState.stripWatches, fullArenaClauseSizeCore,
                  har_eq'] using hsr.2⟩
          watch_ok := fun _ _ _ =>
            ⟨by simp [fullWatchSizeCore, FullCoreState.stripWatches, watchLargePairs],
             fun pr hmem => by
               simp [fullWatchSizeCore, FullCoreState.stripWatches, watchLargePairs] at hmem⟩ }
      cur_level_le := by
        dsimp only [FullCoreState.stripWatches]; rw [hcl']; exact Nat.zero_le _
      trail_lits_lt := by
        dsimp only [FullCoreState.stripWatches]
        rw [hte', hcv', show h'.trail_end = (toFullHdr c s).trail_end by rfl,
          show h'.cur_vars = (toFullHdr c s).cur_vars by rfl, hte, hcv, htr_eq']
        exact hbase.trail_lits_lt
      trail_vars_nodup := by
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte, htr_eq']
        exact hbase.trail_vars_nodup
      vals_domain := by
        dsimp only [FullCoreState.stripWatches]
        rw [hcv', show h'.cur_vars = (toFullHdr c s).cur_vars by rfl, hcv, hval_eq']
        exact hbase.vals_domain
      vals_true_iff := by
        dsimp only [FullCoreState.stripWatches]
        rw [hcv', hte', show h'.cur_vars = (toFullHdr c s).cur_vars by rfl,
          show h'.trail_end = (toFullHdr c s).trail_end by rfl, hcv, hte, hval_eq', htr_eq']
        exact hbase.vals_true_iff
      vals_false_iff := by
        dsimp only [FullCoreState.stripWatches]
        rw [hcv', hte', show h'.cur_vars = (toFullHdr c s).cur_vars by rfl,
          show h'.trail_end = (toFullHdr c s).trail_end by rfl, hcv, hte, hval_eq', htr_eq']
        exact hbase.vals_false_iff
      lvl_le := by
        have hl := hbase.lvl_le; rw [hcl0_in] at hl
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte, hcl',
          hlv_eq', htr_eq']; exact hl
      dec_earliest := by
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte, hlv_eq', hrs_eq',
          htr_eq']; exact hbase.dec_earliest
      levels_inhabited := by
        have hl := hbase.levels_inhabited; rw [hcl0_in] at hl
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte, hcl',
          hlv_eq', htr_eq']; exact hl
      level0_sound := by
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte, hlv_eq', htr_eq']
        exact hbase.level0_sound
      trail_pos_inv := by
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte, htp_eq', htr_eq']
        exact hbase.trail_pos_inv
      level0_rsn_none := by
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte, hlv_eq', hrs_eq',
          htr_eq']; exact hbase.level0_rsn_none
      frame_trail_lt := by
        have hl := hbase.frame_trail_lt; rw [hcl0_in] at hl
        dsimp only [FullCoreState.stripWatches]
        rw [hcl', hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte,
          hft_eq']; exact hl
      frame_trail_mono := by
        have hl := hbase.frame_trail_mono; rw [hcl0_in] at hl
        dsimp only [FullCoreState.stripWatches]
        rw [hcl', hft_eq']; exact hl
      frame_trail_before_lt := by
        have hl := hbase.frame_trail_before_lt; rw [hcl0_in] at hl
        dsimp only [FullCoreState.stripWatches]
        rw [hcl', hlv_eq', htr_eq', hft_eq']; exact hl
      frame_dec_lt := fun L h1 h2 => by
        dsimp only [FullCoreState.stripWatches] at h2; rw [hcl'] at h2; omega
      reason_inv := by
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte,
          htr_eq', hrs_eq', hlv_eq', hcv_eq', har_eq', hal_eq']
        exact hbase.reason_inv
      reason_lit_mem := by
        dsimp only [FullCoreState.stripWatches]
        rw [hte', show h'.trail_end = (toFullHdr c s).trail_end by rfl, hte,
          htr_eq', hrs_eq', har_eq']
        exact hbase.reason_lit_mem }
  have hfw_leg : Proof.Spec.FullFactorWitnessInv c F0 F_cur s'.core :=
    ⟨hw_leg, hwat_s⟩
  have hlm' : FullLitMarksClear c s' :=
    ⟨fun v hv => by
        have hmr : s'.core.mrk = s.core.mrk := hout .mark (by decide)
        rw [hmr]; exact hlm_in.1 v hv,
     fun l hl => by
        have hlm : s'.core.lit_mark = s.core.lit_mark := hout .lit_mark (by decide)
        rw [hlm]; exact hlm_in.2 l hl⟩
  have hnd' : FullArenaVarsNodup s' := fun r hr hng => by
    change r ∈ fullArenaClauseRefsCore s'.core at hr
    rw [show fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core by
      unfold fullArenaClauseRefsCore; rw [har_eq', hal_eq']] at hr
    simpa [fullArenaClauseLits, fullArenaClauseLitsCore, fullArenaClauseSizeCore, har_eq'] using
      hnd_in r hr (by
        simpa [fullArenaClauseGarb, fullArenaClauseGarbCore, fullArenaHdrCore, har_eq'] using hng)
  have hext' : FullExtScratchOk c s' :=
    fullExtScratchOk_of_refs (hout .last_learned (by decide))
      (fun r hr => by
        change r ∈ fullArenaClauseRefsCore s'.core
        change r ∈ fullArenaClauseRefsCore s.core at hr
        unfold fullArenaClauseRefsCore; rw [har_eq', hal_eq']; exact hr)
      rfl rfl hext_in
  have hinv' : Proof.Factor.Spec.FullFactorInvW c F0 F_cur s' :=
    ⟨hlen', hfw_leg, hlm', hnd', hext', hcl',
      (rfl : s'.core.dense_mode = (toFullHdr c s).dense_mode) ▸ hdm_bv⟩
  exact hQ s' m' hinv' hcv_eq' hf_eq' har_eq' hal_eq' hsb_eq'
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `[6]`: `kissat_factor_match_large`. -/
theorem factorMatchLarge_legacy_le :
    Proof.Factor.Spec.fidBvaMatchLargeBvaSpec.Le Spec.Factor.factorMatchLargeSpec := by
  rintro ⟨hp, cur_cr, next_lit, d_ref, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R_mem, R_set, rfl, hlen, hw, hnod, hcl0, hdm, hcur_mem, hcur_ng,
      hd_mem, hnd_R, hR_lt, hsz_cur, hlm_sub, hm, hQ⟩
  obtain ⟨hmv, hac, _, _, _, hcv, hal, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hw0 := factorWitnessInv_of_legacy hlen hcl0 hw
  rw [fullMem_carve_arrSet c s factorMatchLargeArrs (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s, R_set, _, hmv ▸ c.hmaxv,
    by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le, hac ▸ c.harena,
    by rw [hal, hac]; exact hlen.core_ok.arena_len_le,
    arrLensOk_of_legacy hlen factorMatchLargeArrs, hw0.arena,
    hal.symm ▸ arenaVarsNodup_of_legacy hnod,
    hal.symm ▸ (arenaClauseRefs_eq_legacy s.core).symm ▸ hcur_mem, hcur_ng,
    hal.symm ▸ (arenaClauseRefs_eq_legacy s.core).symm ▸ hd_mem, hnd_R,
    fun x hx => hcv.symm ▸ hR_lt x hx, hsz_cur, fun l hl hm2 => hlm_sub l (hcv ▸ hl) hm2,
    by simpa only [sep_assoc] using hm, fun ok hok => hQ ok fun ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok ht
  exact ⟨h1, h2, h3, h4, h5, List.Perm.symm h6, h7⟩

/-- `[7]`: `kissat_factor_scan_candidates`. -/
theorem factorScanCandidates_legacy_le :
    Proof.Factor.Spec.step13BvaScanCandsSpec.Le Spec.Factor.factorScanCandidatesSpec := by
  rintro ⟨hp, row_off, cur_qn, init_lits, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hnod, hext, hcl0, hdm, _hinit, hlm_fe,
      hro_le, hrow_ok, hm, hQ⟩
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hw0 := factorWitnessInv_of_legacy hlen hcl0 hw
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0]
  have hsc_ok : ∀ i < cur_qn.toNat,
      FactorScanEntryOk (toFullHdr c s).cur_vars.toNat (toFullHdr c s).arena_len.toNat
        (toArrVals s).arena (s.scratch.scratch_buf[row_off.toNat + i]?.getD 0#32) := by
    intro i hi
    have hs := hrow_ok i hi
    unfold FactorScanEntryOk
    dsimp only [toArrVals] at hs ⊢
    split at hs <;> split
    · rw [hcv]; exact hs
    · contradiction
    · contradiction
    · rw [hal, arenaClauseRefs_eq_legacy]; exact hs
  rw [fullMem_carve_arrSet c s factorScanArrs (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorScanArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    factorHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen factorScanArrs, hw0.arena,
    by simpa only [hcv, hal, hwl] using hw0.watches, hcl_bv, hdm,
    fun l hl => hlm_fe l (hmv ▸ hl), hsc.symm ▸ hro_le, hsc_ok,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ncntd ws' ws1' ws2' ant' m' _ _ hlens' hnc_le hws1 hm'
  let s' : FullState :=
    { s with scratch :=
      { s.scratch with wsort := ws', work_stk1 := ws1', work_stk2 := ws2', ant_sz := ant' } }
  let h' := (toFullHdr c s).set_ant_sz ant'
  let vs' := (((toArrVals s).set .wsort ws').set .work_stk1 ws1').set .work_stk2 ws2'
  have hb := factorHdrBounds_of_legacy hlen
  have hhdr : toFullHdr c s' = h' := rfl
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  have hin : ∀ a ∈ factorScanArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ factorScanArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrPatch hlen hcfg hlens' hin hout rfl rfl rfl rfl rfl rfl rfl
  exact hQ ncntd ws' ws1' ws2' ant' m' hlen' (hmv ▸ hnc_le)
    (fun i hi => ⟨(hws1 i hi).1, hcv ▸ (hws1 i hi).2⟩)
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `[8]`: `kissat_factor_pick_candidate`. -/
theorem factorPickCandidate_legacy_le :
    Proof.Factor.Spec.step13BvaPickCandSpec.Le Spec.Factor.factorPickCandidateSpec := by
  rintro ⟨hp, ncntd, f0, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hinv, hf0, hncntd, hws1, hm, hQ⟩
  have hlen := hinv.1
  have hb := factorHdrBounds_of_legacy hlen
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s factorPickCandArrs (by decide)] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorPickCandArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    arrLensOk_of_legacy hlen factorPickCandArrs, hcv ▸ hf0, hmv ▸ hncntd,
    fun i hi => hcv ▸ hws1 i hi, by simpa only [sep_assoc] using hm, ?_⟩
  intro best ws' m' _ hws_len hbest hm'
  let s' : FullState :=
    { core := { s.core with tmp_cnt := s.core.tmp_cnt, tmp_len := s.core.tmp_len,
                            min_clr := s.core.min_clr, repr := s.core.repr }
      scratch := { s.scratch with ant_sz := s.scratch.ant_sz,
                                    shrink_stk := s.scratch.shrink_stk,
                                    wsort := ws', sim_sig := s.scratch.sim_sig } }
  have hin : ∀ a ∈ factorPickCandArrs, (toArrVals s') a = ((toArrVals s).set .wsort ws') a :=
    fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ factorPickCandArrs, (toArrVals s') a = (toArrVals s) a :=
    fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hlens' : ArrLensOk (toFullHdr c s) factorPickCandArrs ((toArrVals s).set .wsort ws') := by
    intro a ha
    have hmem : a = .repr ∨ a = .wsort ∨ a = .work_stk1 := by revert ha; cases a <;> decide
    rcases hmem with rfl | rfl | rfl
    · exact arrLensOk_of_legacy hlen factorPickCandArrs _ ha
    · dsimp only [ArrVals.set, ArrVals.get, expectedArrLen]; exact hmv ▸ hws_len
    · exact arrLensOk_of_legacy hlen factorPickCandArrs _ ha
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrPatch hlen (FullHdr.CfgEq.refl _) hlens' hin hout
      rfl rfl rfl rfl rfl rfl rfl
  have hinv' : Proof.Factor.Spec.FullFactorInvNoLm c F0 F_cur s' :=
    ⟨hlen', hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩
  exact hQ best s.core.repr s.core.min_clr s.core.tmp_cnt s.core.tmp_len ws' s.scratch.ant_sz
    s.scratch.sim_sig s.scratch.shrink_stk m' hinv'
    (by rcases hbest with rfl | hlt; exact .inl rfl; exact .inr (hcv ▸ hlt))
    (close_fullMem_arrSet (by decide) hhdr (FullHdr.CfgEq.refl _) hin hout hm')

/-- `[9]`: `kissat_factor_filter_row`. -/
theorem factorFilterRow_legacy_le :
    Proof.Factor.Spec.fidBvaFilterRowSpec.Le Spec.Factor.factorFilterRowSpec := by
  rintro ⟨hp, row_off, nrow_off, par_off, cur_qn, best_lit, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, step, bump, rfl, hlen, hw, hnod, hext, hcl0, hdm, hsc_pos, h1_s, hstep_sc,
      hro_eq, hqn_eq, hno_eq, hno_le, hpo_le, hbest_lt, hmat, hlm_fe, hlm_1, hm, hQ⟩
  have hb := factorHdrBounds_of_legacy hlen
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, hwl, _, _⟩ := hdr_toNat_eqs c s hlen
  have hw0 := factorWitnessInv_of_legacy hlen hcl0 hw
  have hcl_bv : (toFullHdr c s).cur_level = 0#64 := by
    dsimp only [toFullHdr]; rw [hcl0]
  have hsc_eq : factorStepsCap (toFullHdr c s).scratch_cap.toNat =
      Proof.Factor.Spec.fidStepsCap c.scratch_cap := by
    rw [hsc]; rfl
  have hlm2 : ∀ l < 2 * (toFullHdr c s).max_vars.toNat,
      ((toArrVals s).lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8 := fun l hl => by
    have h0 := hlm_fe l (hmv ▸ hl)
    have hmask : ∀ b : BitVec 8, (b &&& 0xFE#8) = 0#8 → (b &&& 2#8) = 0#8 := by decide
    exact hmask _ h0
  rw [fullMem_carve_arrSet c s factorFilterRowArrs (by decide)] at hm
  refine ⟨F_cur, toFullHdr c s, toArrVals s, step, bump,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorFilterRowArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hb, arrLensOk_of_legacy hlen factorFilterRowArrs, hw0.arena,
    by simpa only [hcv, hal, hwl] using hw0.watches,
    hal.symm ▸ arenaVarsNodup_of_legacy hnod, hcl_bv, hdm, hsc_eq ▸ hsc_pos, h1_s,
    hsc_eq ▸ hstep_sc, by rw [hsc_eq]; exact hro_eq, by rw [hsc_eq]; exact hqn_eq,
    hno_eq, hno_le, hsc.symm ▸ hpo_le, hcv ▸ hbest_lt,
    factorBvaMatrixInv_of_legacy hlen hmat, hlm2, hlm_1,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro new_qn sb' ant' m' _ _ _ hsb_len hnq_le hkeep hrows hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with scratch_buf := sb', ant_sz := ant' } }
  let h' := (toFullHdr c s).set_ant_sz ant'
  let vs' := (toArrVals s).set .scratch_buf sb'
  have hhdr : toFullHdr c s' = h' := rfl
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  have hin : ∀ a ∈ factorFilterRowArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ factorFilterRowArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hlens' : ArrLensOk h' factorFilterRowArrs vs' := by
    intro a ha
    rw [expectedArrLen_congr_hdr hcfg]
    have hmem : a = .lit_mark ∨ a = .watch_vec ∨ a = .repr ∨ a = .arena ∨
        a = .watch_stk ∨ a = .scratch_buf := by revert ha; cases a <;> decide
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      try exact arrLensOk_of_legacy hlen factorFilterRowArrs _ ha
    exact hsb_len
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrPatch hlen hcfg hlens' hin hout rfl rfl rfl rfl rfl rfl rfl
  refine hQ new_qn sb' ant' m' hlen' hnq_le (fun idx hidx => hkeep idx (hsc ▸ hidx)) ?_
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')
  intro nm hnm
  obtain ⟨hpi, res, hres_lt, hres_nd, hpre, hcur, hts, hbest⟩ := hrows nm hnm
  exact ⟨hpi, res, fun x hx => hcv ▸ hres_lt x hx, hres_nd,
    factorRowEntryOk_to_legacy hcv hal hpre, factorRowEntryOk_to_legacy hcv hal hcur,
    hts, hbest⟩

/-- `[10]`: `kissat_factor_commit`. -/
theorem factorCommit_legacy_le :
    Proof.Factor.Spec.step7BvaCommitSpec.Le Spec.Factor.factorCommitSpec := by
  rintro ⟨hp, best_k, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, bump, rfl, hinv, h1bk, hbksc, hmat, hrs,
    hm, hQ⟩
  have hlen := hinv.1
  have hbase := hinv.2.1.base
  have hlm_in := hinv.2.2.1
  have hnd_in := hinv.2.2.2.1
  have hext_in := hinv.2.2.2.2.1
  have hcl0_in := hinv.2.2.2.2.2.1
  have hdm_in := hinv.2.2.2.2.2.2
  obtain ⟨hmv, _, _, _, hsc, hcv, hal, hwl, hte, _⟩ := hdr_toNat_eqs c s hlen
  have hw0 := factorWitnessInv_of_legacy hlen hcl0_in hinv.2.1
  have hsc_eq : factorStepsCap (toFullHdr c s).scratch_cap.toNat =
      Proof.Factor.Spec.fidStepsCap c.scratch_cap := by
    rw [hsc]; rfl
  rw [fullMem_carve_arrSet c s factorCommitArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s, bump,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorCommitArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    factorHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen factorCommitArrs, hw0,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd_in, mrkZero_of_legacy hlen hlm_in, hdm_in, h1bk,
    hsc_eq ▸ hbksc, factorBvaMatrixInv_of_legacy hlen hmat.1, factorBvaLayout_of_legacy hlen hmat.2,
    hrs, by simpa only [sep_assoc] using hm, ?_⟩
  intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' rsz' vs' m' h'
    hbd' hlens' ⟨F_cur', hw'⟩ hnd' hmrk' hdm' hcv_ge hal_ge hrefs hte_ge hok_post hm'
  let s0 := patchAllArrVals s (mergeArrVals factorCommitArrs (toArrVals s) vs')
  let s' := s0.withHdr h'
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hin : ∀ a ∈ factorCommitArrs, (toArrVals s') a = vs' a := fun _ ha => by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals] using mergeArrVals_in ha
  have hout : ∀ a ∉ factorCommitArrs, (toArrVals s') a = (toArrVals s) a := fun _ ha => by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals] using mergeArrVals_out ha
  obtain ⟨hlen', hcv', _, _, hte', _⟩ := lengthsOk_of_factorArrSet s0 hlen hcfg
    (hcv ▸ hcv_ge) hbd'.cur_vars_le hbd'.arena_len_le hbd'.wlen_le hbd'.trail_end_le
    hbd'.propagated_le rfl rfl hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 := by
    have hte_lt : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le
      have := c.hmaxv; unfold dimacsBound at this; omega
    have hcl_lt : s0.core.cur_level < 2 ^ 64 := by
      change s.core.cur_level < 2 ^ 64; omega
    simp only [s', withHdr_core_cur_level]; rw [keep_nat_eq hcl_lt h'.cur_level]
    change (h'.cur_level).toNat = 0; rw [show h'.cur_level = (toFullHdr c s).cur_level by rfl]
    dsimp only [toFullHdr]; rw [hcl0_in]; rfl
  have hf_eq' : s'.core.fuel = s.core.fuel := rfl
  have hft_eq' : s'.core.frame_trail = s.core.frame_trail := hout .frame_trail (by decide)
  have htm_eq' : s'.scratch.tarjan_mark = s.scratch.tarjan_mark := hout .tarjan_mark (by decide)
  have htr_eq' : s'.scratch.tarjan_reach = s.scratch.tarjan_reach :=
    hout .tarjan_reach (by decide)
  have hfw_s' : FactorWitnessInv F0 F_cur' (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact factorWitnessInv_congr (hin .arena (by decide)) (hin .watch_vec (by decide))
      (hin .watch_stk (by decide)) (hin .trail (by decide)) (hin .values (by decide))
      (hin .level (by decide)) (hin .trail_pos (by decide)) (hin .reason (by decide)) hw'
  have hfw_leg : FullFactorWitnessInv c F0 F_cur' s'.core :=
    factorWitnessInv_to_legacy hlen' hcl' (fun L hL => by
      have hft_b := hbase.frame_trail_lt L (by omega)
      dsimp only [FullCoreState.stripWatches] at hft_b
      rw [hft_eq', hte']; have := hte_ge; rw [hte] at this; omega) hfw_s'
  have hlm' : FullLitMarksClear c s' := by
    have hmv' : h'.max_vars.toNat = c.max_vars :=
      (congrArg (fun x : FullHdrCfg => x.max_vars.toNat) hcfg).trans hmv
    exact ⟨fun v hv => by
        have hmr : (toArrVals s').mark = vs'.mark := hin .mark (by decide)
        change ((toArrVals s').mark[v]?.getD 0#8) = 0#8
        rw [hmr]; exact hmrk' v (hmv' ▸ hv),
      fun l hl => by
        have hlm : s'.core.lit_mark = s.core.lit_mark := hout .lit_mark (by decide)
        rw [hlm]; exact hlm_in.2 l hl⟩
  have hnd_s' : FullArenaVarsNodup s' := by
    have hal' := (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.1
    have har' : s'.core.arena = vs'.arena := hin .arena (by decide)
    refine arenaVarsNodup_to_legacy (by
      rw [← hal', hhdr, har']; exact hnd')
  have hext_s' : FullExtScratchOk c s' := by
    have har' : s'.core.arena = vs'.arena := hin .arena (by decide)
    exact fullExtScratchOk_of_refs (hout .last_learned (by decide))
      (fun r hr => by
        change r ∈ fullArenaClauseRefsCore s'.core
        rw [← arenaClauseRefs_eq_legacy, ← (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.1, hhdr, har']
        apply hrefs; rw [hal]
        change r ∈ arenaClauseRefs s.core.arena s.core.arena_len
        rw [arenaClauseRefs_eq_legacy]; exact hr)
      rfl rfl hext_in
  have hinv_s' : Proof.Factor.Spec.FullFactorDenseInv c F0 s' :=
    ⟨⟨hlen', F_cur', hfw_leg⟩, hlm', hnd_s', hext_s', hcl',
      (rfl : s'.core.dense_mode = h'.dense_mode) ▸ hdm'⟩
  have hcom' : ok = true → Proof.Factor.Spec.Step7BvaCommittedOk c s' best_k.toNat := fun hok => by
    have hcb := (hok_post hok).2
    have hcb' : FactorBvaCommittedOk (toFullHdr c s') (toArrVals s') best_k.toNat := by
      rw [hhdr]
      have hsb_a : (toArrVals s').scratch_buf = vs'.scratch_buf := hin .scratch_buf (by decide)
      have har_a : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
      unfold FactorBvaCommittedOk at hcb ⊢; rw [hsb_a, har_a]; exact hcb
    exact step7BvaCommittedOk_of_spec hlen' hfw_s'.arena hcb'
  exact hQ ok s' m' hinv_s' (by rw [hcv', ← hcv]; exact hcv_ge)
    (fun hok => by
      have heq : h'.cur_vars.toNat = (toFullHdr c s).cur_vars.toNat + 1 := (hok_post hok).1
      rw [hcv', ← hcv]; omega)
    hcom' hf_eq' htm_eq' htr_eq' (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `[11]`: `kissat_factor_try_literal`. -/
theorem factorTryLiteral_legacy_le :
    Proof.Factor.Spec.step7BvaTryLitSpec.Le Spec.Factor.factorTryLiteralSpec := by
  rintro ⟨hp, f0, init_cv, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hinv, hf0, hm, hQ⟩
  obtain ⟨F_cur, hinvW⟩ := hinv.exists_witness
  have hlen := hinvW.1
  have hbase := hinvW.2.1.base
  have hlm_in := hinvW.2.2.1
  have hnd_in := hinvW.2.2.2.1
  have hext_in := hinvW.2.2.2.2.1
  have hcl0_in := hinvW.2.2.2.2.2.1
  have hdm_in := hinvW.2.2.2.2.2.2
  obtain ⟨hmv, _, _, _, _, hcv, hal, _, hte, _⟩ := hdr_toNat_eqs c s hlen
  have hw0 := factorWitnessInv_of_legacy hlen hcl0_in hinvW.2.1
  rw [fullMem_carve_arrSet c s factorTryLitArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorTryLitArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    factorHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen factorTryLitArrs, hw0,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd_in, mrkZero_of_legacy hlen hlm_in,
    lmZero_of_legacy hlen hlm_in, hdm_in, hcv ▸ hf0, by simpa only [sep_assoc] using hm, ?_⟩
  intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
    vs' m' h' hbd' hlens' ⟨F_cur', hw'⟩ hnd' hmrk' hlm' hdm' hcv_ge hal_ge hrefs hte_ge hok_post hm'
  let s0 := patchAllArrVals s (mergeArrVals factorTryLitArrs (toArrVals s) vs')
  let s' := s0.withHdr h'
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hin : ∀ a ∈ factorTryLitArrs, (toArrVals s') a = vs' a := fun _ ha => by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals] using mergeArrVals_in ha
  have hout : ∀ a ∉ factorTryLitArrs, (toArrVals s') a = (toArrVals s) a := fun _ ha => by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals] using mergeArrVals_out ha
  obtain ⟨hlen', hcv', _, _, hte', _⟩ := lengthsOk_of_factorArrSet s0 hlen hcfg
    (hcv ▸ hcv_ge) hbd'.cur_vars_le hbd'.arena_len_le hbd'.wlen_le hbd'.trail_end_le
    hbd'.propagated_le rfl rfl hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 := by
    have hte_lt : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le
      have := c.hmaxv; unfold dimacsBound at this; omega
    have hcl_lt : s0.core.cur_level < 2 ^ 64 := by
      change s.core.cur_level < 2 ^ 64; omega
    simp only [s', withHdr_core_cur_level]; rw [keep_nat_eq hcl_lt h'.cur_level]
    change (h'.cur_level).toNat = 0; rw [show h'.cur_level = (toFullHdr c s).cur_level by rfl]
    dsimp only [toFullHdr]; rw [hcl0_in]; rfl
  have hf_eq' : s'.core.fuel = s.core.fuel := rfl
  have hft_eq' : s'.core.frame_trail = s.core.frame_trail := hout .frame_trail (by decide)
  have htm_eq' : s'.scratch.tarjan_mark = s.scratch.tarjan_mark := hout .tarjan_mark (by decide)
  have htr_eq' : s'.scratch.tarjan_reach = s.scratch.tarjan_reach :=
    hout .tarjan_reach (by decide)
  have hfw_s' : FactorWitnessInv F0 F_cur' (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact factorWitnessInv_congr (hin .arena (by decide)) (hin .watch_vec (by decide))
      (hin .watch_stk (by decide)) (hin .trail (by decide)) (hin .values (by decide))
      (hin .level (by decide)) (hin .trail_pos (by decide)) (hin .reason (by decide)) hw'
  have hfw_leg : FullFactorWitnessInv c F0 F_cur' s'.core :=
    factorWitnessInv_to_legacy hlen' hcl' (fun L hL => by
      have hft_b := hbase.frame_trail_lt L (by omega)
      dsimp only [FullCoreState.stripWatches] at hft_b
      rw [hft_eq', hte']; have := hte_ge; rw [hte] at this; omega) hfw_s'
  have hlm_s' : FullLitMarksClear c s' := by
    have hmv' : h'.max_vars.toNat = c.max_vars :=
      (congrArg (fun x : FullHdrCfg => x.max_vars.toNat) hcfg).trans hmv
    exact ⟨fun v hv => by
        have hmr : (toArrVals s').mark = vs'.mark := hin .mark (by decide)
        change ((toArrVals s').mark[v]?.getD 0#8) = 0#8
        rw [hmr]; exact hmrk' v (hmv' ▸ hv),
      fun l hl => by
        have hlm : (toArrVals s').lit_mark = vs'.lit_mark := hin .lit_mark (by decide)
        change ((toArrVals s').lit_mark[l]?.getD 0#8) = 0#8
        rw [hlm]; exact hlm' l (hmv' ▸ hl)⟩
  have hnd_s' : FullArenaVarsNodup s' := by
    have hal' := (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.1
    have har' : s'.core.arena = vs'.arena := hin .arena (by decide)
    refine arenaVarsNodup_to_legacy (by
      rw [← hal', hhdr, har']; exact hnd')
  have hext_s' : FullExtScratchOk c s' := by
    have har' : s'.core.arena = vs'.arena := hin .arena (by decide)
    exact fullExtScratchOk_of_refs (hout .last_learned (by decide))
      (fun r hr => by
        change r ∈ fullArenaClauseRefsCore s'.core
        rw [← arenaClauseRefs_eq_legacy, ← (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.1, hhdr, har']
        apply hrefs; rw [hal]
        change r ∈ arenaClauseRefs s.core.arena s.core.arena_len
        rw [arenaClauseRefs_eq_legacy]; exact hr)
      rfl rfl hext_in
  have hinv_s' : Proof.Factor.Spec.FullFactorDenseInv c F0 s' :=
    ⟨⟨hlen', F_cur', hfw_leg⟩, hlm_s', hnd_s', hext_s', hcl',
      (rfl : s'.core.dense_mode = h'.dense_mode) ▸ hdm'⟩
  have hcom' : ok = true → ∃ bk, Proof.Factor.Spec.Step7BvaCommittedOk c s' bk := fun hok => by
    obtain ⟨bk, hcb⟩ := (hok_post hok).2
    have hcb' : FactorBvaCommittedOk (toFullHdr c s') (toArrVals s') bk := by
      rw [hhdr]
      have hsb_a : (toArrVals s').scratch_buf = vs'.scratch_buf := hin .scratch_buf (by decide)
      have har_a : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
      unfold FactorBvaCommittedOk at hcb ⊢; rw [hsb_a, har_a]; exact hcb
    exact ⟨bk, step7BvaCommittedOk_of_spec hlen' hfw_s'.arena hcb'⟩
  exact hQ ok s' m' hinv_s' (by rw [hcv', ← hcv]; exact hcv_ge)
    (fun hok => by rw [hcv', ← hcv]; exact (hok_post hok).1) hcom'
    hf_eq' htm_eq' htr_eq' (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `[12]`: `kissat_factor_update_literal`. -/
theorem factorUpdateLiteral_legacy_le :
    Proof.Factor.Spec.step9BvaUpdLitSpec.Le Spec.Factor.factorUpdateLiteralSpec := by
  rintro ⟨hp, fheap, fpos, deg, cur_nl, hsz_tl, ⟨⟩⟩ m Q X
    ⟨c, F0, s, R, hsz, tl, rfl, hfhp, hfps, hdeg, hpack, hinv, hnl, htl, hhsz, htm_lt, hm, hQ⟩
  obtain ⟨F_cur, hinvW⟩ := hinv.exists_witness
  have hlen := hinvW.1
  have hb := factorHdrBounds_of_legacy hlen
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  have hsh_eq : (hsz_tl >>> 32#64).setWidth 32 = hsz := by
    rw [hpack]
    change BitVec.setWidth 32
      (((BitVec.setWidth 64 hsz <<< (32 : Nat)) ||| BitVec.setWidth 64 tl) >>> (32 : Nat)) = hsz
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : ¬ (32 + i < 32) := by omega
    have h2 : 32 + i < 64 := by omega
    have h3 : i < 64 := by omega
    simp [hi, h1, h2, h3]
  have hlo_eq : hsz_tl.setWidth 32 = tl := by
    rw [hpack]
    change BitVec.setWidth 32
      ((BitVec.setWidth 64 hsz <<< (32 : Nat)) ||| BitVec.setWidth 64 tl) = tl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [fullMem_carve_arrSet c s factorUpdLitArrs (by decide)] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorUpdLitArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    arrLensOk_of_legacy hlen factorUpdLitArrs, hfhp, hfps, hdeg, hcv ▸ hnl,
    by rw [hlo_eq, hcv]; exact htl, by rw [hsh_eq, hcv]; exact hhsz,
    fun i hi => by rw [hsh_eq] at hi; exact hcv ▸ htm_lt i hi,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro hsz' rp' tm' tr' m' _ hlens' hhsz' htm' hm'
  let s' : FullState :=
    { s with core := { s.core with repr := rp' }
             scratch := { s.scratch with tarjan_mark := tm', tarjan_reach := tr' } }
  let vs' := (((toArrVals s).set .repr rp').set .tarjan_mark tm').set .tarjan_reach tr'
  have hin : ∀ a ∈ factorUpdLitArrs, (toArrVals s') a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hout : ∀ a ∉ factorUpdLitArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = toFullHdr c s := rfl
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_arrPatch hlen (FullHdr.CfgEq.refl _) hlens' hin hout
      rfl rfl rfl rfl rfl rfl rfl
  have hfw_s' : FactorWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') := by
    have hw0 := factorWitnessInv_of_legacy hlen hinvW.2.2.2.2.2.1 hinvW.2.1
    rw [hhdr]
    exact factorWitnessInv_congr (vs1 := toArrVals s) rfl rfl rfl rfl rfl rfl rfl rfl hw0
  have hfw_leg : FullFactorWitnessInv c F0 F_cur s'.core :=
    factorWitnessInv_to_legacy hlen' hinvW.2.2.2.2.2.1 (fun L hL => by
      have hft_b := hinvW.2.1.base.frame_trail_lt L
        (by simpa only [FullCoreState.stripWatches, hinvW.2.2.2.2.2.1] using hL)
      dsimp only [FullCoreState.stripWatches] at hft_b
      exact hft_b) hfw_s'
  have hinv' : Proof.Factor.Spec.FullFactorDenseInv c F0 s' :=
    ⟨⟨hlen', F_cur, hfw_leg⟩, hinvW.2.2.1, hinvW.2.2.2.1, hinvW.2.2.2.2.1,
      hinvW.2.2.2.2.2.1, hinvW.2.2.2.2.2.2⟩
  exact hQ hsz' rp' tm' tr' m' hinv' (hcv ▸ hhsz') (fun i hi => hcv ▸ htm' i hi)
    (close_fullMem_arrSet (by decide) hhdr (FullHdr.CfgEq.refl _) hin hout hm')

/-- `[13]`: `kissat_factor`. -/
theorem factor_legacy_le :
    Proof.Factor.Spec.fullFactorHeapSpec.Le Spec.Factor.factorSpec := by
  rintro ⟨hp, _budget, ⟨⟩⟩ m Q X ⟨c, F0, s, R, rfl, hinv, hm, hQ⟩
  obtain ⟨F_cur, hinvW⟩ := hinv.exists_witness
  have hlen := hinvW.1
  have hbase := hinvW.2.1
  have hlm_in := hinvW.2.2.1
  have hnd_in := hinvW.2.2.2.1
  have hext_in := hinvW.2.2.2.2.1
  have hcl0_in := hinvW.2.2.2.2.2.1
  have hdm_in := hinvW.2.2.2.2.2.2
  obtain ⟨hmv, _, _, _, _, hcv, hal, _, hte, _⟩ := hdr_toNat_eqs c s hlen
  have hw0 := level0WitnessInv_of_legacy hlen hcl0_in hbase
  rw [fullMem_carve_arrSet c s factorAllArrs (by decide)] at hm
  refine ⟨F0, F_cur, toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorAllArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    factorHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen factorAllArrs, hw0,
    hal.symm ▸ arenaVarsNodup_of_legacy hnd_in, mrkZero_of_legacy hlen hlm_in,
    lmZero_of_legacy hlen hlm_in, hdm_in, by simpa only [sep_assoc] using hm, ?_⟩
  intro res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
    qcs' qsi' qss' asz' rsz' vs' m' h'
    hbd' hlens' ⟨F_cur', hw'⟩ hnd' hmrk' hlm' hdm' hcv_ge hal_ge hrefs hte_ge hres_eq hm'
  let s0 := patchAllArrVals s (mergeArrVals factorAllArrs (toArrVals s) vs')
  let s' := s0.withHdr h'
  have hcfg : (toFullHdr c s).CfgEq h' := rfl
  have hhdr : toFullHdr c s' = h' := toFullHdr_withHdr hcfg
  have hin : ∀ a ∈ factorAllArrs, (toArrVals s') a = vs' a := fun _ ha => by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals] using mergeArrVals_in ha
  have hout : ∀ a ∉ factorAllArrs, (toArrVals s') a = (toArrVals s) a := fun _ ha => by
    simpa only [s', toArrVals_withHdr, s0, toArrVals_patchAllArrVals] using mergeArrVals_out ha
  obtain ⟨hlen', hcv', _, _, hte', _⟩ := lengthsOk_of_factorArrSet s0 hlen hcfg
    (hcv ▸ hcv_ge) hbd'.cur_vars_le hbd'.arena_len_le hbd'.wlen_le hbd'.trail_end_le
    hbd'.propagated_le rfl rfl hlens' rfl rfl rfl rfl rfl rfl rfl hin hout
  have hcl' : s'.core.cur_level = 0 := by
    have hte_lt : s.core.trail_end < 2 ^ 64 := by
      have := hlen.core_ok.trail_end_le; have := hlen.core_ok.cur_vars_le
      have := c.hmaxv; unfold dimacsBound at this; omega
    have hcl_lt : s0.core.cur_level < 2 ^ 64 := by
      change s.core.cur_level < 2 ^ 64; omega
    simp only [s', withHdr_core_cur_level]; rw [keep_nat_eq hcl_lt h'.cur_level]
    change (h'.cur_level).toNat = 0; rw [show h'.cur_level = (toFullHdr c s).cur_level by rfl]
    dsimp only [toFullHdr]; rw [hcl0_in]; rfl
  have hf_eq' : s'.core.fuel = s.core.fuel := rfl
  have hft_eq' : s'.core.frame_trail = s.core.frame_trail := hout .frame_trail (by decide)
  have hlw_s' : Level0WitnessInv F0 F_cur' (toFullHdr c s') (toArrVals s') := by
    rw [hhdr]
    exact level0WitnessInv_congr (hin .arena (by decide)) (hin .watch_vec (by decide))
      (hin .watch_stk (by decide)) (hin .trail (by decide)) (hin .values (by decide))
      (hin .level (by decide)) (hin .trail_pos (by decide)) (hin .reason (by decide)) hw'
  have hw_leg : FullWitnessInv c F0 F_cur' s'.core :=
    level0WitnessInv_to_legacy hlen' hcl' (fun L hL => by
      rw [hft_eq', hte']
      have := hbase.frame_trail_lt L (by omega)
      have := hte_ge; rw [hte] at this; omega)
      (fun h0 => absurd h0 (by rw [hhdr]; exact hdm')) hlw_s'
  have hlm_s' : FullLitMarksClear c s' := by
    have hmv' : h'.max_vars.toNat = c.max_vars :=
      (congrArg (fun x : FullHdrCfg => x.max_vars.toNat) hcfg).trans hmv
    exact ⟨fun v hv => by
        have hmr : (toArrVals s').mark = vs'.mark := hin .mark (by decide)
        change ((toArrVals s').mark[v]?.getD 0#8) = 0#8
        rw [hmr]; exact hmrk' v (hmv' ▸ hv),
      fun l hl => by
        have hlm : (toArrVals s').lit_mark = vs'.lit_mark := hin .lit_mark (by decide)
        change ((toArrVals s').lit_mark[l]?.getD 0#8) = 0#8
        rw [hlm]; exact hlm' l (hmv' ▸ hl)⟩
  have hnd_s' : FullArenaVarsNodup s' := by
    have hal' := (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.1
    have har' : s'.core.arena = vs'.arena := hin .arena (by decide)
    refine arenaVarsNodup_to_legacy (by
      rw [← hal', hhdr, har']; exact hnd')
  have hext_s' : FullExtScratchOk c s' := by
    have har' : s'.core.arena = vs'.arena := hin .arena (by decide)
    exact fullExtScratchOk_of_refs (hout .last_learned (by decide))
      (fun r hr => by
        change r ∈ fullArenaClauseRefsCore s'.core
        rw [← arenaClauseRefs_eq_legacy, ← (hdr_toNat_eqs c s' hlen').2.2.2.2.2.2.1, hhdr, har']
        apply hrefs; rw [hal]
        change r ∈ arenaClauseRefs s.core.arena s.core.arena_len
        rw [arenaClauseRefs_eq_legacy]; exact hr)
      rfl rfl hext_in
  have hinv_s' : FullDenseInv c F0 s' :=
    FullDenseInvW.toDense (⟨hlen', hw_leg, hlm_s', hnd_s', hext_s', hcl',
      (rfl : s'.core.dense_mode = h'.dense_mode) ▸ hdm'⟩ :
      FullDenseInvW c F0 F_cur' s')
  exact hQ res s' m' hinv_s' (by rw [hcv', ← hcv]; exact hcv_ge) hf_eq' hres_eq
    (close_fullMem_arrSet (by decide) hhdr hcfg hin hout hm')

/-- `[14]`: `kissat_has_factor_candidates`. -/
theorem hasFactorCandidates_legacy_le :
    Proof.Factor.Spec.step13HasFactorCandsSpec.Le Spec.Factor.hasFactorCandidatesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hQ⟩
  obtain ⟨hmv, _, _, _, _, hcv, _, _, _, _⟩ := hdr_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s factorHasCandsArrs (by decide)] at hm
  refine ⟨toFullHdr c s, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ factorHasCandsArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    hmv ▸ c.hmaxv, by rw [hcv, hmv]; exact hlen.core_ok.cur_vars_le,
    arrLensOk_of_legacy hlen factorHasCandsArrs, by simpa only [sep_assoc] using hm, hQ⟩

/-! ## 4. Row-Wise `SpecRowsLe` Refinement Table -/

/-- Row-wise refinement across all `15` `Proof.Factor.Spec.specs` vs `Spec.Factor.specs`. -/
theorem factor_specRowsLe : SpecRowsLe Proof.Factor.Spec.specs Spec.Factor.specs :=
  .cons (SpecEntryLe.of_same factorStepsCap_legacy_le) <|
  .cons (SpecEntryLe.of_same factorClauseLines_legacy_le) <|
  .cons (SpecEntryLe.of_same factorHeapUp_legacy_le) <|
  .cons (SpecEntryLe.of_same factorHeapDown_legacy_le) <|
  .cons (SpecEntryLe.of_same factorCountLitDeg_legacy_le) <|
  .cons (SpecEntryLe.of_same factorConnectClauses_legacy_le) <|
  .cons (SpecEntryLe.of_same factorMatchLarge_legacy_le) <|
  .cons (SpecEntryLe.of_same factorScanCandidates_legacy_le) <|
  .cons (SpecEntryLe.of_same factorPickCandidate_legacy_le) <|
  .cons (SpecEntryLe.of_same factorFilterRow_legacy_le) <|
  .cons (SpecEntryLe.of_same factorCommit_legacy_le) <|
  .cons (SpecEntryLe.of_same factorTryLiteral_legacy_le) <|
  .cons (SpecEntryLe.of_same factorUpdateLiteral_legacy_le) <|
  .cons (SpecEntryLe.of_same factor_legacy_le) <|
  .cons (SpecEntryLe.of_same hasFactorCandidates_legacy_le) .nil


theorem factor_cert :
    SegCert Proofs.Factor.deps Src.Factor.fns Spec.Factor.specs :=
  Proofs.Factor.cert

/-! ## 5. Single-Line `#print axioms` & `#assert_std3` (`<= std3`) -/

#print axioms factor_specs_length_15
#print axioms factor_specs_length
#print axioms factor_specs_sigs
#print axioms factor_specs_nodup
#print axioms factor_specs_noExit
#print axioms factorStepsCap_legacy_le
#print axioms factorClauseLines_legacy_le
#print axioms factorHeapUp_legacy_le
#print axioms factorHeapDown_legacy_le
#print axioms factorCountLitDeg_legacy_le
#print axioms factorConnectClauses_legacy_le
#print axioms factorMatchLarge_legacy_le
#print axioms factorScanCandidates_legacy_le
#print axioms factorPickCandidate_legacy_le
#print axioms factorFilterRow_legacy_le
#print axioms factorCommit_legacy_le
#print axioms factorTryLiteral_legacy_le
#print axioms factorUpdateLiteral_legacy_le
#print axioms factor_legacy_le
#print axioms hasFactorCandidates_legacy_le
#print axioms factor_specRowsLe
#print axioms factor_cert

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_steps_cap_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_clause_lines_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_heap_up_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_heap_down_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_count_literal_degree_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_connect_clauses_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_match_large_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_scan_candidates_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_pick_candidate_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_filter_row_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_commit_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_try_literal_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_update_literal_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_has_factor_candidates_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Factor.cert
#assert_std3 LeanQbeTest.T.KissatFactorSpecTest.factor_specRowsLe
#assert_std3 LeanQbeTest.T.KissatFactorSpecTest.factor_cert

end LeanQbeTest.T.KissatFactorSpecTest
