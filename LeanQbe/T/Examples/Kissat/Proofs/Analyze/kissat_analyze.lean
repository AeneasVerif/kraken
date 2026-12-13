/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_core
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Analyze.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_analyze` (`Proofs.Analyze.kissat_analyze`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Analyze

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Src.Analyze

private theorem analyzeOtfsInvW_set_conf_inc {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hi : AnalyzeOtfsInvW F0 F_cur hp h ext vs) (huns : (cnfOfClauses F_cur).Unsat)
    (conf inc : BitVec 64) :
    AnalyzeOtfsInvW F0 F_cur hp ((h.set_conflicts conf).set_inconsistent inc) ext vs := by
  let h' := (h.set_conflicts conf).set_inconsistent inc
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hte : h'.trail_end = h.trail_end := by cases h; rfl
  have hcl : h'.cur_level = h.cur_level := by cases h; rfl
  have hdm : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hoom : h'.oom = h.oom := by cases h; rfl
  have hfr : h'.first_reducible = h.first_reducible := by cases h; rfl
  have hmv : h'.max_vars = h.max_vars := by cases h; rfl
  have hl := hi.lengths
  have hl' : AnalyzeLengthsOk h' vs := by
    have heq : h'.arena_cap = h.arena_cap ∧ h'.wcap = h.wcap ∧
        h'.delayed_cap = h.delayed_cap ∧ h'.scratch_cap = h.scratch_cap ∧
        h'.propagated = h.propagated ∧ h'.red_cap = h.red_cap ∧
        h'.extend_cap = h.extend_cap ∧ h'.extend_len = h.extend_len ∧
        h'.d.mv = h.d.mv ∧ h'.bva_cap = h.bva_cap ∧ h'.tmp_len = h.tmp_len ∧
        h'.min_clr_len = h.min_clr_len := by
      cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hac, hwc, hdc, hsc, hpr, hrc, hec, hel, hdmv, hbva, htl, hmcl⟩ := heq
    exact
      ⟨⟨⟨⟨hmv.symm ▸ hl.max_vars_lt, hac.symm ▸ hl.arena_cap_lt, hwc.symm ▸ hl.wcap_lt,
          hdc.symm ▸ hl.delayed_cap_lt, hsc.symm ▸ hl.scratch_cap_lt,
          hcv.symm ▸ hmv.symm ▸ hl.cur_vars_le, hal.symm ▸ hac.symm ▸ hl.arena_len_le,
          hwl.symm ▸ hwc.symm ▸ hl.wlen_le, hte.symm ▸ hcv.symm ▸ hl.trail_end_le,
          hpr.symm ▸ hte.symm ▸ hl.propagated_le,
          hmv.symm ▸ hl.values_len, hmv.symm ▸ hl.flags_len, hmv.symm ▸ hl.level_len,
          hmv.symm ▸ hl.reason_len, hmv.symm ▸ hl.trail_len, hmv.symm ▸ hl.trail_pos_len,
          hmv.symm ▸ hl.frame_trail_len, hmv.symm ▸ hl.watch_vec_len,
          hac.symm ▸ hl.arena_len_arr, hwc.symm ▸ hl.watch_stk_len, hmv.symm ▸ hl.phases_len,
          hmv.symm ▸ hl.phases_target_len, hmv.symm ▸ hl.phases_best_len,
          hmv.symm ▸ hl.heap_len_arr, hmv.symm ▸ hl.pos_len, hmv.symm ▸ hl.q_prev_len,
          hmv.symm ▸ hl.q_next_len, hmv.symm ▸ hl.q_stamp_len, hmv.symm ▸ hl.wsort_len,
          hmv.symm ▸ hl.score_len, hl.glue_used_len, hl.last_learned_len,
          hdc.symm ▸ hl.delayed_len_arr, hsc.symm ▸ hl.scratch_buf_len⟩,
         hrc.symm ▸ hl.red_cap_lt, hec.symm ▸ hl.extend_cap_lt,
         hel.symm ▸ hec.symm ▸ hl.extend_len_le, hdmv.symm ▸ hmv.symm ▸ hl.mv_le_max,
         hbva.symm ▸ hmv.symm ▸ hdmv.symm ▸ hl.bva_cap_eq,
         hmv.symm ▸ hl.frame_dec_len, hmv.symm ▸ hl.walk_best_len,
         hmv.symm ▸ hl.work_stk1_len, hmv.symm ▸ hl.work_stk2_len,
         hrc.symm ▸ hl.red_refs_len, hec.symm ▸ hl.extend_stk_len⟩,
        htl.symm ▸ hmv.symm ▸ hl.tmp_len_le, hmv.symm ▸ hl.lit_mark_len,
        hmv.symm ▸ hl.tmp_lits_len⟩,
       hmcl.symm ▸ hmv.symm ▸ hl.min_clr_len_le, hmv.symm ▸ hl.mark_len,
       hmv.symm ▸ hl.min_clr_len_arr, hmv.symm ▸ hl.repr_len, hmv.symm ▸ hl.shrink_stk_len⟩
  have hrefs : Reduce.arenaClauseRefs h' vs.arena = Reduce.arenaClauseRefs h vs.arena := by
    unfold Reduce.arenaClauseRefs; rw [hal]
  have hc := hi.core
  have hcore' : LearnOtfsCoreInvW F0 F_cur h' vs :=
    ⟨hcv.symm ▸ hc.ext_sound, fun _ => huns, hdm.symm ▸ hc.dense_zero,
     arenaClausesInv_congr_hdr hcv hal hc.arena, arenaVarsNodup_congr_hdr hal hc.arena_nodup,
     sparseWatchesInv_congr_hdr hcv hal hwl hoom hc.watches,
     hcl.symm ▸ hte.symm ▸ hc.cur_level_le, hte.symm ▸ hcv.symm ▸ hc.trail_lits_lt,
     hte.symm ▸ hc.trail_vars_nodup, hcv.symm ▸ hc.vals_domain,
     hcv.symm ▸ hc.vals_neg_iff, hte.symm ▸ hc.trail_vals_true,
     hcv.symm ▸ hte.symm ▸ hc.vals_pos_on_trail, hcv.symm ▸ hcl.symm ▸ hc.vals_lvl_le,
     hte.symm ▸ hc.dec_earliest, hcl.symm ▸ hte.symm ▸ hc.levels_inhabited,
     hcv.symm ▸ hc.vals_level0_sound, hte.symm ▸ hc.trail_pos_inv,
     hcv.symm ▸ hc.vals_level0_rsn_none, hcl.symm ▸ hte.symm ▸ hc.frame_trail_lt,
     hcl.symm ▸ hc.frame_trail_mono, hcl.symm ▸ hc.frame_trail_before_lt,
     fun idx hidx hlv hne => by
       rw [hte] at hidx; rw [hcl] at hlv; rw [hcv, hrefs]
       exact hc.reason_inv_below idx hidx hlv hne,
     fun idx hidx hlv hne hlg => hc.reason_lit_mem_below idx (hte ▸ hidx) (hcl ▸ hlv) hne hlg⟩
  exact ⟨hi.m6, hl', hcore', lastLearnedWf_congr_hdr hal hi.last_learned,
    firstReducibleOk_congr_hdr hal hfr hi.first_red_ok,
    fun L h1 hle => hcv.symm ▸ hi.frame_dec_ok L h1 (hcl ▸ hle),
    fun v hv => hi.mrk_zero v (hmv ▸ hv),
    fun l hl' => hi.lit_mark_zero l (hmv ▸ hl')⟩

public theorem kissat_analyze_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', h.CfgEq h' → h'.cur_vars = h.cur_vars → F hp h = F hp h')
    (hDrUpd : Γ.Has "kissat_decision_rate_update" (acDrUpdateSpecWith F))
    (hAnaCore : Γ.Has "kissat_analyze_core" (analyzeCoreCallSpecWith F)) :
    ∀ a m Q X, analyzeCallSpecWith F a m Q X →
      Func.wp Γ kissat_analyze_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hm, hQ⟩
  unfold Func.wp kissat_analyze_body
  dsimp only [AnalyzeMem] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcl0 : h.cur_level = 0#64 := by assumption
        have hcl0_nat : h.cur_level.toNat = 0 := by rw [hcl0]; rfl
        have hc := hpre.sparse_inv.core
        have hcur_unsat : (cnfOfClauses F_cur).Unsat := by
          have hfalse : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
              (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := fun l hl hfl => by
            have ht := (hc.vals_neg_iff l hl).mp hfl
            have hlt := Common.litNeg_lt_two_mul hl
            have hlv := hc.vals_lvl_le _ hlt ht
            exact hc.vals_level0_sound _ hlt ht (by omega)
          refine unsat_of_entails_nil ?_
          rcases hpre.conflict_ok with ⟨_, h0lt, h1lt, hf0, hf1, hent⟩ | ⟨_, href, hng, hfals⟩
          · refine entails_of_mem_or_false hent fun l hl => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact Or.inr (hfalse _ h0lt hf0)
            · exact Or.inr (hfalse _ h1lt hf1)
          · refine entails_of_mem_or_false (hc.arena.entails _ href hng) fun l hl =>
              Or.inr (hfalse _ (hc.arena.lits_lt _ href hng _ hl) (hfals _ hl))
        have hunsat : F0.Unsat := hc.ext_sound.2 hcur_unsat
        let conf1 := if h.probing = 0#64 then h.conflicts + 1#64 else h.conflicts
        let h1 := h.set_conflicts conf1
        let h2 := h1.set_inconsistent 1#64
        have hcfg1 : h.CfgEq h1 := by cases h; rfl
        have hcv1 : h1.cur_vars = h.cur_vars := by cases h; rfl
        have hcfg2 : h.CfgEq h2 := by cases h; rfl
        have hcv2 : h2.cur_vars = h.cur_vars := by cases h; rfl
        refine wp_join_group (ts := [])
          (fun () m2 => (AnalyzeMem hp h1 ext vs ⋆ F hp h1 ⋆ R) m2) ?_ ?_
        · rintro _ ⟨⟩ m2 hm2
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hQ 20#64 h2 ext vs _
                { cfg_eq := hcfg2
                  ret_cases := Or.inr (Or.inr rfl)
                  cur_vars_eq := hcv2
                  fuel_le := by cases h; exact Nat.le_refl _
                  glue_used23_eq := rfl
                  on_20 := fun _ =>
                    ⟨hunsat,
                     analyzeOtfsInvW_set_conf_inc hpre.sparse_inv.toOtfs hcur_unsat conf1 1#64,
                     by cases h; exact Nat.le_refl _, by cases h; rfl⟩
                  on_0 := fun h0 => by cases h0
                  on_1 := fun h1' => by cases h1' } ?_
              have h_arr : ArrSet h2 analyzeArrays vs = ArrSet h1 analyzeArrays vs :=
                ArrSet.congr_hdr (h := h2) (h' := h1) (by cases h; rfl)
              change (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                ArrSet h2 analyzeArrays vs ⋆ F hp h2 ⋆ R) _
              rw [h_arr, ← hF hp h1 h2 (by cases h; rfl) (by cases h; rfl)]
              change (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                ArrSet h1 analyzeArrays vs ⋆ F hp h1 ⋆ R) _
              framecalc
        · intro _ hJp
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp0 : h.probing = 0#64 := by assumption
                have hc_eq : conf1 = h.conflicts + 1#64 := ite_eq_left hp0
                have h1_eq : h1 = h.set_conflicts (h.conflicts + 1#64) := by
                  dsimp only [h1]; rw [hc_eq]
                have h_arr : ArrSet h1 analyzeArrays vs = ArrSet h analyzeArrays vs :=
                  ArrSet.congr_hdr hcfg1.symm
                rw [h_arr, ← hF hp h h1 hcfg1 hcv1, h1_eq]
                framecalc
            · ftactic =>
                have hpnz : h.probing ≠ 0#64 := by assumption
                have hc_eq : conf1 = h.conflicts := ite_eq_right hpnz
                have hh1 : h1 = h := by cases h; simp [h1, hc_eq, FullHdr.set_conflicts]
                rw [hh1]
                framecalc
    · ftactic =>
        have hcl_nz : h.cur_level ≠ 0#64 := by assumption
        have hpos : 0 < h.cur_level.toNat :=
          Nat.pos_of_ne_zero (fun h0 => hcl_nz (BitVec.eq_of_toNat_eq h0))
        refine wp_join_group (ts := [])
          (fun () m2 => ∃ ext2, M6Geom hp ext2 ∧ (AnalyzeMem hp h ext2 vs ⋆ F hp h ⋆ R) m2)
          ?_ ?_
        · rintro _ ⟨⟩ m2 ⟨ext2, hm6_2, hm2⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hAnaCore (hp, ()) m2 _ X ?_)
              have hpre2 : AnalyzePre F0 F_cur hp h ext2 vs :=
                ⟨hpre.oom_zero, { hpre.sparse_inv with m6 := hm6_2 }, hpre.conflict_ok⟩
              exact ⟨F0, F_cur, h, ext2, vs, R, hpre2, hpos, hm2,
                fun r h' ext' vs' m' hpst hm' => hQ r h' ext' vs' m' hpst hm'⟩
        · intro _ hJp
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_call_of_spec _ _ (hDrUpd (hp, ()) m _ X ?_)
                refine ⟨h, ext, vs, R, hpre.sparse_inv.m6, hpre.sparse_inv.lengths,
                  by dsimp only [AnalyzeMem]; framecalc, fun ext2 m2 hm6_2 hm2 => ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨ext2, hm6_2, hm2⟩
            · ftactic =>
                exact ⟨ext, hpre.sparse_inv.m6, by framecalc⟩

public theorem kissat_analyze_wp (Γ : Env)
    (hDrUpd : Γ.Has "kissat_decision_rate_update" drUpdateSpec)
    (hAnaCore : Γ.Has "kissat_analyze_core" Spec.Analyze.analyzeCoreSpec) :
    ∀ a m Q X, Spec.Analyze.analyzeSpec a m Q X →
      Func.wp Γ kissat_analyze_body a m Q X :=
  fun a m Q X hs =>
    kissat_analyze_wp_framed Γ analyzeEmpFrame (fun _ _ _ _ _ => rfl)
      (hDrUpd.of_le acDrUpdateSpecWith_of_spec)
      (hAnaCore.of_le (acAnalyzeCoreSpecWith_of_spec fun _ _ _ _ _ => rfl))
      a m Q X (analyzeSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Analyze
