/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_core
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_and_minimize_impl
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.CoreDeps
import LeanQbe.T.Examples.Kissat.Proofs.Analyze.AnalyzeCoreSteps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_analyze_core` (`Proofs.Analyze.kissat_analyze_core`)

Proves:
- `kissat_analyze_core_wp_framed`: parametric FrameCalc WP proof parameterized by an extra
  header-dependent frame `F : BitVec 64 → FullHdr → Mem 64 → Prop` invariant under
  `CfgEq ∧ cur_vars_eq`.
- `kissat_analyze_core_wp`: instantiation at `F = analyzeEmpFrame` matching
  `Spec.Analyze.analyzeCoreSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem ac_set_conflicts_otfs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (ho : AnalyzeOtfsInvW F0 F_cur hp h ext vs) (k : BitVec 64) :
    AnalyzeOtfsInvW F0 F_cur hp (h.set_conflicts k) ext vs :=
  ⟨ho.m6, analyzeLengthsOk_congr_hdr (h := h) (h' := h.set_conflicts k) ⟨rfl, rfl, rfl⟩
    ho.lengths.min_clr_len_le ho.lengths,
   ⟨ho.core.ext_sound, ho.core.inconsistent_sound, ho.core.dense_zero,
    arenaClausesInv_congr_hdr (h := h) (h' := h.set_conflicts k) rfl rfl ho.core.arena,
    arenaVarsNodup_congr_hdr (h := h) (h' := h.set_conflicts k) rfl ho.core.arena_nodup,
    sparseWatchesInv_congr_hdr (h := h) (h' := h.set_conflicts k) rfl rfl rfl rfl ho.core.watches,
    ho.core.cur_level_le, ho.core.trail_lits_lt, ho.core.trail_vars_nodup,
    ho.core.vals_domain, ho.core.vals_neg_iff, ho.core.trail_vals_true,
    ho.core.vals_pos_on_trail, ho.core.vals_lvl_le, ho.core.dec_earliest,
    ho.core.levels_inhabited, ho.core.vals_level0_sound, ho.core.trail_pos_inv,
    ho.core.vals_level0_rsn_none, ho.core.frame_trail_lt, ho.core.frame_trail_mono,
    ho.core.frame_trail_before_lt, ho.core.reason_inv_below, ho.core.reason_lit_mem_below⟩,
   ho.last_learned, ho.first_red_ok, ho.frame_dec_ok, ho.mrk_zero, ho.lit_mark_zero⟩

/-- Parametric framed `Func.wp` proof for `Src.Analyze.kissat_analyze_core_body`. -/
public theorem kissat_analyze_core_wp_framed (Γ : Env)
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → h2.cur_vars = h1.cur_vars → F hp h1 = F hp h2)
    (hOneLit : ∀ a m Q X, acOneLitSpecWith F a m Q X →
      Γ "kissat_one_literal_on_conflict_level" [i64] [i64] a m Q X)
    (hFailed : ∀ a m Q X, acFailedLitSpecWith F a m Q X →
      Γ "kissat_analyze_failed_literal" [i64] [i64] a m Q X)
    (hDeduce : ∀ a m Q X, deduce1uipSpecWith F a m Q X →
      Γ "kissat_deduce_first_uip_clause" [i64] [i64] a m Q X)
    (hUpdTier : ∀ a m Q X, acTierLimitsSpecWith F a m Q X →
      Γ "kissat_update_tier_limits" [i64] [] a m Q X)
    (hRestore : ∀ a m Q X, acRestoreBumpSpecWith F a m Q X →
      Γ "kissat_restore_bump_analyzed_mode" [i64, .bool] [] a m Q X)
    (hMinShrink : ∀ a m Q X, Spec.Minimize.kissatShrinkAndMinimizeImplSpec a m Q X →
      Γ "kissat_shrink_and_minimize_impl" [i64] [i64] a m Q X)
    (hReasons : ∀ a m Q X, acReasonsSpecWith F a m Q X →
      Γ "kissat_analyze_reason_side_literals" [i64] [] a m Q X)
    (hTick : ∀ a m Q X, acHdrVoidSpecWith F [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, acHdrVoidSpecWith F [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X)
    (hLearn : ∀ a m Q X, acLearnSpecWith F a m Q X →
      Γ "kissat_learn_clause" [i64, i64] [i64] a m Q X)
    (hBump : ∀ a m Q X, acBumpFalseSpecWith F a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hReset : ∀ a m Q X, acResetSpecWith F a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X) :
    ∀ a m Q X, analyzeCoreCallSpecWith F a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_core_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hpos, hm0, hQ⟩
  have hmv_lt := hpre.sparse_inv.lengths.max_vars_lt
  have hac_lt := hpre.sparse_inv.lengths.arena_cap_lt
  unfold dimacsBound at hmv_lt hac_lt
  have hcv_le := hpre.sparse_inv.lengths.cur_vars_le
  have hdm0 := hpre.sparse_inv.core.dense_zero
  let iter_lim : BitVec 64 := h.cur_vars + 64#64
  have hil_to : iter_lim.toNat = h.cur_vars.toNat + 64 := by
    dsimp only [iter_lim]; have : (64#64 : BitVec 64).toNat = 64 := rfl; bv_omega
  unfold Func.wp Src.Analyze.kissat_analyze_core_body
  dsimp only [AnalyzeMem] at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (iter, ()) m1 => ∃ cut1 h1 ext1 vs1, cut1 ≤ h1.trail_end.toNat ∧
          h.CfgEq h1 ∧ AnalyzeCutInvW F0 F_cur cut1 hp h1 ext1 vs1 ∧
          SparseWatchLargePairs0 h1 vs1 ∧
          LearnConflictOkCut F_cur cut1 h1 vs1 ∧ h1.cur_vars = h.cur_vars ∧
          h1.fuel = h.fuel ∧ h1.cur_level.toNat ≤ h.cur_level.toNat ∧
          vs1.glue_used[23]? = vs.glue_used[23]? ∧ iter.toNat ≤ iter_lim.toNat ∧
          (AnalyzeMem hp h1 ext1 vs1 ⋆ F hp h1 ⋆ R) m1)
        (fun (iter, ()) _ => iter_lim.toNat - iter.toNat)
        (by
          intro _ _
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨h.trail_end.toNat, h, ext, vs, Nat.le_refl _, rfl,
                ac_sparse_to_cut hpre.sparse_inv,
                SparseWatchLargePairs0.of_watches hpre.oom_zero hpre.sparse_inv.core.watches,
                ac_confl_to_cut hpre.sparse_inv.core hpos hpre.conflict_ok,
                rfl, rfl, Nat.le_refl _, rfl, Nat.zero_le _, hm0⟩)
        (by
          rintro _ ⟨iter, ⟨⟩⟩ m1 ⟨cut1, h1, ext1, vs1, hcut1_le, hcfg1, hcut1, hlp1, hcf1, hcv1,
            hfl1, hcl1, hgu1, hil1, hm1⟩ ih
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hit_lt : iter.toNat < iter_lim.toNat := by
                  have h1' : iter.toNat < (h.cur_vars + 64#64).toNat := by assumption
                  exact h1'
                have hit1_to : (iter + 1#64).toNat = iter.toNat + 1 := bv64_add1_toNat_lt hit_lt
                refine wp_call_of_spec _ _ (hOneLit (hp, PUnit.unit) m1 _ _
                  ⟨F0, F_cur, cut1, h1, ext1, vs1, R, hcut1, hlp1, hcf1, hm1, ?_⟩)
                intro ol h2 vs2 m2 hcfg2 hol hcv2 hfl2 hgu2 h20_2 h1_2 h2_2 h0_2 hm2
                rcases hol with rfl | rfl | rfl | rfl
                · rcases h0_2 rfl with ⟨cut2, hcut2_le, hcut2, hlvl2, hlle2, hcf2, hlp_imp⟩
                  dsimp only [AnalyzeMem] at hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change (AnalyzeMem hp h2 ext1 vs2 ⋆ F hp h2 ⋆ R) m2 at hm2
                        refine wp_call_of_spec _ _ (hFailed (hp, PUnit.unit) m2 _ _
                          ⟨F0, F_cur, cut2, h2, ext1, vs2, R, hcut2, hlvl2, hcf2, hm2, ?_⟩)
                        intro r h3 ext3 vs3 m3 hpst hm3
                        exact hQ r h3 ext3 vs3 m3
                          { cfg_eq := FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg1 hcfg2)
                              hpst.cfg_eq
                            ret_cases := hpst.ret_cases
                            cur_vars_eq := hpst.cur_vars_eq.trans (hcv2.trans hcv1)
                            fuel_le := Nat.le_trans hpst.fuel_le
                              (by rw [hfl2, hfl1]; exact Nat.le_refl _)
                            glue_used23_eq := hpst.glue_used23_eq.trans (hgu2.trans hgu1)
                            on_20 := fun eq =>
                              let ⟨hu, ho, hcl, _⟩ := hpst.on_20 eq
                              ⟨hu, ho, Nat.le_trans hcl (Nat.le_trans hlle2 hcl1),
                               ho.core.dense_zero.trans hdm0.symm⟩
                            on_0 := hpst.on_0
                            on_1 := fun eq =>
                              let ⟨hs, hcl⟩ := hpst.on_1 eq
                              ⟨hs, Nat.lt_of_lt_of_le hcl (Nat.le_trans hlle2 hcl1)⟩ } hm3
                    · ftactic =>
                        change (AnalyzeMem hp h2 ext1 vs2 ⋆ F hp h2 ⋆ R) m2 at hm2
                        refine wp_call_of_spec _ _ (hDeduce (hp, PUnit.unit) m2 _ _
                          ⟨F0, F_cur, cut2, h2, ext1, vs2, R, hcut2, hlp_imp hlp1, hlvl2, hcf2,
                            hm2, ?_⟩)
                        intro dst h3 ext3 vs3 m3 hp3 hm3
                        rcases hp3.ret_cases with rfl | rfl | rfl | rfl
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hQ 0#64 h3 ext3 vs3 m3
                                { cfg_eq := FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg1 hcfg2)
                                    hp3.cfg_eq
                                  ret_cases := Or.inl rfl
                                  cur_vars_eq := hp3.cur_vars_eq.trans (hcv2.trans hcv1)
                                  fuel_le := by rw [hp3.fuel_eq, hfl2, hfl1]; exact Nat.le_refl _
                                  glue_used23_eq := hp3.glue_used23_eq.trans (hgu2.trans hgu1)
                                  on_20 := (fun h => by cases h), on_0 := fun _ => hp3.on_0 rfl
                                  on_1 := (fun h => by cases h) } hm3
                        · rcases hp3.on_1 rfl with
                            ⟨ho3, hcl3, htl1, htlle, hnd3, hfals3, htail3, huip3, hent3⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ac_post_deduce1_wp Γ hF hMinShrink hReasons hTick hEma hLearn
                                hBump hReset hdm0
                                (FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg1 hcfg2) hp3.cfg_eq)
                                (hp3.cur_vars_eq.trans (hcv2.trans hcv1))
                                (hp3.fuel_eq.trans (hfl2.trans hfl1))
                                (hcl3.symm ▸ Nat.le_trans hlle2 hcl1)
                                (hp3.glue_used23_eq.trans (hgu2.trans hgu1))
                                (hcl3.symm ▸ hlvl2) ho3 htl1 htlle hnd3 hfals3 htail3 huip3 hent3
                                hm3 hQ
                        · rcases hp3.on_2 rfl with ⟨cut3, hcut3_le, hcut3, hlp3, hcl3, hcf3⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [])
                                (fun () mc => ∃ h3c ext3c vs3c, cut3 ≤ h3c.trail_end.toNat ∧
                                  h.CfgEq h3c ∧ AnalyzeCutInvW F0 F_cur cut3 hp h3c ext3c vs3c ∧
                                  LearnConflictOkCut F_cur cut3 h3c vs3c ∧
                                  h3c.cur_vars = h.cur_vars ∧
                                  h3c.arena_len = h3.arena_len ∧ h3c.dense_mode = h3.dense_mode ∧
                                  vs3c.arena = vs3.arena ∧ vs3c.watch_vec = vs3.watch_vec ∧
                                  vs3c.watch_stk = vs3.watch_stk ∧
                                  h3c.fuel = h.fuel ∧ h3c.cur_level.toNat ≤ h.cur_level.toNat ∧
                                  vs3c.glue_used[23]? = vs.glue_used[23]? ∧
                                  (AnalyzeMem hp h3c ext3c vs3c ⋆ F hp h3c ⋆ R) mc)
                                (fun _ ⟨⟩ mc ⟨h3c, ext3c, vs3c, hcut3c_le, hcfg3c, hcut3c, hcf3c,
                                    hcv3c, hal3c, hdm3c, har3c, hwv3c, hws_c, hfl3c, hcl3c,
                                    hgu3c, hmc⟩ => by
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      have : (iter + 1).toNat = iter.toNat + 1 := hit1_to; omega
                                    ftactic =>
                                      have : (iter + 1).toNat = iter.toNat + 1 := hit1_to
                                      have hlp3c := SparseWatchLargePairs0.congr
                                        (hcv3c.trans (hp3.cur_vars_eq.trans (hcv2.trans hcv1)).symm)
                                        hal3c hdm3c har3c hwv3c hws_c hlp3
                                      exact ⟨cut3, h3c, ext3c, vs3c, hcut3c_le, hcfg3c, hcut3c,
                                        hlp3c, hcf3c, hcv3c, hfl3c, hcl3c, hgu3c, by omega, hmc⟩)
                                (fun Js hJs =>
                                  ac_post_deduce2_wp Γ hF hUpdTier hRestore hac_lt hcut3_le
                                    (FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg1 hcfg2)
                                      hp3.cfg_eq)
                                    hcut3 hcf3 (hp3.cur_vars_eq.trans (hcv2.trans hcv1))
                                    (hp3.fuel_eq.trans (hfl2.trans hfl1))
                                    (hcl3.symm ▸ Nat.le_trans hlle2 hcl1)
                                    (hp3.glue_used23_eq.trans (hgu2.trans hgu1)) hm3
                                    (fun mc hpost => hJs () mc hpost))
                        · obtain ⟨hu3, ho3, hcl3, _⟩ := hp3.on_20 rfl
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [])
                                (fun () mr => ∃ hr, h3.CfgEq hr ∧ hr.cur_vars = h3.cur_vars ∧
                                  hr.fuel = h3.fuel ∧ hr.cur_level = h3.cur_level ∧
                                  AnalyzeOtfsInvW F0 F_cur hp hr ext3 vs3 ∧
                                  (AnalyzeMem hp hr ext3 vs3 ⋆ F hp hr ⋆ R) mr)
                                (fun _ ⟨⟩ mr ⟨hr, hcfgr, hcvr, hflr, hclr, hor, hmr⟩ => by
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact hQ 20#64 hr ext3 vs3 mr
                                        { cfg_eq := FullHdr.CfgEq.trans
                                            (FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg1 hcfg2)
                                              hp3.cfg_eq) hcfgr
                                          ret_cases := Or.inr (Or.inr rfl)
                                          cur_vars_eq := hcvr.trans
                                            (hp3.cur_vars_eq.trans (hcv2.trans hcv1))
                                          fuel_le := by
                                            rw [hflr, hp3.fuel_eq, hfl2, hfl1]; exact Nat.le_refl _
                                          glue_used23_eq := hp3.glue_used23_eq.trans
                                            (hgu2.trans hgu1)
                                          on_20 := fun _ => ⟨hu3, hor,
                                            Nat.le_trans (hclr.symm ▸ hcl3)
                                              (Nat.le_trans hlle2 hcl1),
                                            hor.core.dense_zero.trans hdm0.symm⟩
                                          on_0 := (fun h => by cases h)
                                          on_1 := (fun h => by cases h) } hmr)
                                (fun _ _ => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i m3k hm3k
                                        let h3k := h3.set_conflicts (h3.conflicts + 1#64)
                                        have hm3k' :
                                            (AnalyzeMem hp h3k ext3 vs3 ⋆ F hp h3k ⋆ R) m3k := by
                                          rw [← hF hp h3 h3k rfl rfl]
                                          dsimp only [AnalyzeMem]
                                          rw [ArrSet.congr_hdr (h := h3k) (h' := h3) rfl]
                                          framecalc
                                        exact ⟨h3k, rfl, rfl, rfl, rfl,
                                          ac_set_conflicts_otfs ho3 _, hm3k'⟩
                                    · ftactic => exact ⟨h3, rfl, rfl, rfl, rfl, ho3, hm3⟩)
                · obtain ⟨hsp2, hcl2⟩ := h1_2 rfl
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [])
                        (fun () mr => ∃ hr, h2.CfgEq hr ∧ hr.cur_vars = h2.cur_vars ∧
                          hr.fuel = h2.fuel ∧ hr.cur_level = h2.cur_level ∧
                          AnalyzeSparseInvW F0 F_cur hp hr ext1 vs2 ∧
                          (AnalyzeMem hp hr ext1 vs2 ⋆ F hp hr ⋆ R) mr)
                        (fun _ ⟨⟩ mr ⟨hr, hcfgr, hcvr, hflr, hclr, hspr, hmr⟩ => by
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hQ 1#64 hr ext1 vs2 mr
                                { cfg_eq := FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg1 hcfg2)
                                    hcfgr
                                  ret_cases := Or.inr (Or.inl rfl)
                                  cur_vars_eq := hcvr.trans (hcv2.trans hcv1)
                                  fuel_le := by rw [hflr, hfl2, hfl1]; exact Nat.le_refl _
                                  glue_used23_eq := hgu2.trans hgu1, on_20 := (fun h => by cases h)
                                  on_0 := (fun h => by cases h)
                                  on_1 := fun _ => ⟨hspr,
                                    Nat.lt_of_lt_of_le (hclr.symm ▸ hcl2) hcl1⟩ } hmr)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i m2k hm2k
                                let h2k := h2.set_conflicts (h2.conflicts + 1#64)
                                have hm2k' : (AnalyzeMem hp h2k ext1 vs2 ⋆ F hp h2k ⋆ R) m2k := by
                                  rw [← hF hp h2 h2k rfl rfl]
                                  dsimp only [AnalyzeMem]
                                  rw [ArrSet.congr_hdr (h := h2k) (h' := h2) rfl]
                                  framecalc
                                exact ⟨h2k, rfl, rfl, rfl, rfl,
                                  ac_set_conflicts_sparse hsp2 _, hm2k'⟩
                            · ftactic => exact ⟨h2, rfl, rfl, rfl, rfl, hsp2, hm2⟩)
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hQ 0#64 h2 ext1 vs2 m2
                        { cfg_eq := FullHdr.CfgEq.trans hcfg1 hcfg2, ret_cases := Or.inl rfl
                          cur_vars_eq := hcv2.trans hcv1
                          fuel_le := by rw [hfl2, hfl1]; exact Nat.le_refl _
                          glue_used23_eq := hgu2.trans hgu1, on_20 := (fun h => by cases h)
                          on_0 := fun _ => h2_2 rfl, on_1 := (fun h => by cases h) } hm2
                · obtain ⟨hu2, ho2, hcl2, _⟩ := h20_2 rfl
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [])
                        (fun () mr => ∃ hr, h2.CfgEq hr ∧ hr.cur_vars = h2.cur_vars ∧
                          hr.fuel = h2.fuel ∧ hr.cur_level = h2.cur_level ∧
                          AnalyzeOtfsInvW F0 F_cur hp hr ext1 vs2 ∧
                          (AnalyzeMem hp hr ext1 vs2 ⋆ F hp hr ⋆ R) mr)
                        (fun _ ⟨⟩ mr ⟨hr, hcfgr, hcvr, hflr, hclr, hor, hmr⟩ => by
                          rw [Blocks.get_here]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hQ 20#64 hr ext1 vs2 mr
                                { cfg_eq := FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg1 hcfg2)
                                    hcfgr
                                  ret_cases := Or.inr (Or.inr rfl)
                                  cur_vars_eq := hcvr.trans (hcv2.trans hcv1)
                                  fuel_le := by rw [hflr, hfl2, hfl1]; exact Nat.le_refl _
                                  glue_used23_eq := hgu2.trans hgu1
                                  on_20 := fun _ => ⟨hu2, hor,
                                    Nat.le_trans (hclr.symm ▸ hcl2) hcl1,
                                    hor.core.dense_zero.trans hdm0.symm⟩
                                  on_0 := (fun h => by cases h)
                                  on_1 := (fun h => by cases h) } hmr)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i m2k hm2k
                                let h2k := h2.set_conflicts (h2.conflicts + 1#64)
                                have hm2k' : (AnalyzeMem hp h2k ext1 vs2 ⋆ F hp h2k ⋆ R) m2k := by
                                  rw [← hF hp h2 h2k rfl rfl]
                                  dsimp only [AnalyzeMem]
                                  rw [ArrSet.congr_hdr (h := h2k) (h' := h2) rfl]
                                  framecalc
                                exact ⟨h2k, rfl, rfl, rfl, rfl,
                                  ac_set_conflicts_otfs ho2 _, hm2k'⟩
                            · ftactic => exact ⟨h2, rfl, rfl, rfl, rfl, ho2, hm2⟩)
            · ftactic =>
                exact hQ 0#64 h1 ext1 vs1 m1
                  { cfg_eq := hcfg1, ret_cases := Or.inl rfl, cur_vars_eq := hcv1
                    fuel_le := by rw [hfl1]; exact Nat.le_refl _
                    glue_used23_eq := hgu1, on_20 := (fun h => by cases h)
                    on_0 := fun _ => hcut1.toOtfs, on_1 := (fun h => by cases h) } hm1)

/-- Pure small-footprint `Func.wp` proof for `Src.Analyze.kissat_analyze_core_body` against
`Spec.Analyze.analyzeCoreSpec`. -/
public theorem kissat_analyze_core_wp (Γ : Env)
    (hOneLit : ∀ a m Q X, Spec.Learn.oneLitConflSpec a m Q X →
      Γ "kissat_one_literal_on_conflict_level" [i64] [i64] a m Q X)
    (hFailed : ∀ a m Q X, Spec.Analyze.anaFailedLitSpec a m Q X →
      Γ "kissat_analyze_failed_literal" [i64] [i64] a m Q X)
    (hDeduce : ∀ a m Q X, deduce1uipSpec a m Q X →
      Γ "kissat_deduce_first_uip_clause" [i64] [i64] a m Q X)
    (hUpdTier : ∀ a m Q X, updateTierLimitsSpec a m Q X →
      Γ "kissat_update_tier_limits" [i64] [] a m Q X)
    (hRestore : ∀ a m Q X, Spec.Analyze.restoreBumpAnaModeSpec a m Q X →
      Γ "kissat_restore_bump_analyzed_mode" [i64, .bool] [] a m Q X)
    (hMinShrink : ∀ a m Q X, Spec.Minimize.kissatShrinkAndMinimizeImplSpec a m Q X →
      Γ "kissat_shrink_and_minimize_impl" [i64] [i64] a m Q X)
    (hReasons : ∀ a m Q X, Spec.Analyze.analyzeReasonsSpec a m Q X →
      Γ "kissat_analyze_reason_side_literals" [i64] [] a m Q X)
    (hTick : ∀ a m Q X, hdrScratchVoidSpec [] a m Q X →
      Γ "kissat_tick_reluctant" [i64] [] a m Q X)
    (hEma : ∀ a m Q X, hdrScratchVoidSpec [i64] a m Q X →
      Γ "kissat_update_smooth" [i64, i64] [] a m Q X)
    (hLearn : ∀ a m Q X, Spec.Learn.learnClauseSpec a m Q X →
      Γ "kissat_learn_clause" [i64, i64] [i64] a m Q X)
    (hBump : ∀ a m Q X, bumpAnalyzedSpec a m Q X →
      Γ "kissat_bump_analyzed" [i64, .bool] [] a m Q X)
    (hReset : ∀ a m Q X, resetAnalyzedSpec a m Q X →
      Γ "kissat_reset_analyzed" [i64] [] a m Q X) :
    ∀ a m Q X, Spec.Analyze.analyzeCoreSpec a m Q X →
      Func.wp Γ Src.Analyze.kissat_analyze_core_body a m Q X :=
  fun a m Q X hspec =>
    kissat_analyze_core_wp_framed Γ (F := analyzeEmpFrame) (fun _ _ _ _ _ => rfl)
      (fun a m Q X hs => hOneLit a m Q X
        (acOneLitSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hFailed a m Q X
        (acFailedLitSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      hDeduce
      (fun a m Q X hs => hUpdTier a m Q X
        (acTierLimitsSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hRestore a m Q X
        (acRestoreBumpSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      hMinShrink
      (fun a m Q X hs => hReasons a m Q X
        (acReasonsSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hTick a m Q X
        (acHdrVoidSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hEma a m Q X
        (acHdrVoidSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hLearn a m Q X
        (acLearnSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hBump a m Q X
        (acBumpFalseSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      (fun a m Q X hs => hReset a m Q X
        (acResetSpecWith_of_spec (fun _ _ _ _ _ => rfl) a m Q X hs))
      a m Q X (analyzeCoreSpec_le_framed a m Q X hspec)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
