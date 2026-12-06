/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_eagerly_subsume_last_learned
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_learn_clause
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce_purge
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClauseCtx
import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClausePhases
import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClausePost
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_learn_clause` (`Proofs.Learn.kissat_learn_clause`)

Certifies `Src.Learn.kissat_learn_clause_body` against `Spec.Learn.learnClauseSpec` with
`framecalc.check = true` and small-footprint `ArrSet` framing (`31` arrays + `M6HdrExt`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, zero hub imports.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Src.Learn
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem lc_zext64_lshr1_mul4_div4 (y : BitVec 32) :
    ((y.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4 = y.toNat / 2 := by
  have hy := y.isLt
  have h1 : (1#32 : BitVec 32).signExtend 64 = 1#64 := by decide
  rw [h1]
  have hsh := bv32_zext64_lshr_1 y
  have h4 : ((y.setWidth 64 >>> 1#64) * 4#64).toNat = 4 * (y.toNat / 2) := by
    rw [BitVec.toNat_mul, hsh]; simp only [BitVec.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h4]; omega

/-- Framed FrameCalc WP proof of `Src.Learn.kissat_learn_clause_body` parameterized by an extra
heap frame `F : LearnExtraFrame`. -/
public theorem kissat_learn_clause_wp_framed (Γ : Env) (F : LearnExtraFrame)
    (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    (hBt : ∀ a m Q X, learnBtSpecWith F a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAsgn : ∀ a m Q X, learnAsgnSpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hDnl : ∀ a m Q X, learnDnlSpecWith F a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hDefrag : ∀ a m Q X, learnDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hRed : ∀ a m Q X, learnRedSpecWith F a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X)
    (hRedPurge : ∀ a m Q X, learnRedPurgeSpecWith F a m Q X →
      Γ "kissat_reduce_purge" [i64] [i64] a m Q X)
    (hAddCl : ∀ a m Q X, learnNewClauseSpecWith F a m Q X →
      Γ "kissat_new_clause" [i64, i32, i32, .bool] [i64] a m Q X)
    (hEsub : ∀ a m Q X, learnEsubSpecWith F a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X) :
    ∀ args m Q X, learnClauseSpecWith F args m Q X →
      Func.wp Γ kissat_learn_clause_body args m Q X := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hm, hQ⟩
  have hinv := hpre.otfs_inv
  have hlen := hinv.lengths
  have hw := hinv.core
  have hmv := hlen.max_vars_lt; unfold dimacsBound at hmv
  have har_cap := hlen.arena_cap_lt; unfold dimacsBound at har_cap
  have hcv_le := hlen.cur_vars_le
  have hte_le := hlen.trail_end_le
  have hcur_le := hw.cur_level_le
  have htmp_len_arr := hlen.tmp_lits_len
  have hll := hlen.level_len
  have ⟨htl1, htl_cv⟩ := hpre.tmp_len_bounds
  have huip_in : 0 < vs.tmp_lits.length := by omega
  let uip := vs.tmp_lits[0]'huip_in
  have huip_0 : vs.tmp_lits[0]? = some uip := List.getElem?_eq_getElem huip_in
  have huip_lt : uip.toNat < 2 * h.cur_vars.toNat := by
    have := (hpre.lits_falsified 0 htl1).1; rwa [huip_0, Option.getD_some] at this
  have hvs_self : vs.set .tmp_lits vs.tmp_lits = vs := by cases vs; rfl
  unfold Func.wp kissat_learn_clause_body
  dsimp only
  replace hm := learnMem_extract_tmp_level hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        have htl_is1 : h.tmp_len.toNat = 1 := by
          have h1 : h.tmp_len = 1#64 := by assumption
          rw [h1]; rfl
        have hm0 : (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m := by
          rw [← hvs_self]; exact learnMem_repack_tmp_level hm
        exact learn_unit_wp hF hDnl hBt hAsgn hEsub hinv hpre.level_pos htl_is1 huip_0 huip_lt
          hpre.entails hm0 hQ
    · ftactic =>
        have htl_ne1 : h.tmp_len ≠ 1#64 := by assumption
        have htl_ge2 : 2 ≤ h.tmp_len.toNat := by
          have hne : h.tmp_len.toNat ≠ 1 := fun h1 =>
            htl_ne1 (BitVec.eq_of_toNat_eq (by simpa using h1))
          omega
        refine wp_while_state (ts := [i64])
          (fun st : BitVec 64 × List (BitVec 32) => (st.1, ()))
          (fun st => h.tmp_len.toNat - st.1.toNat)
          (fun (i, t2) m2 =>
            2 ≤ i.toNat ∧ i.toNat ≤ h.tmp_len.toNat ∧
            LcTpi vs.tmp_lits t2 h.tmp_len.toNat ∧
            (∀ k, 1 ≤ k → k < i.toNat →
              lcLv vs.level (t2[k]?.getD 0#32) ≤ lcLv vs.level (t2[1]?.getD 0#32)) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t2 ⋆
              array (t := i32) h.level vs.level ⋆
              (ArrSet h ((learnClauseArrays.erase .tmp_lits).erase .level) vs ⋆
                (array64 (hp - 2304#64) ext ⋆ (F hp h ⋆ R)))) m2) ?_ ?_
        · intro _ hL
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hL (2#64, vs.tmp_lits) m ⟨by decide, htl_ge2, lcTpi_refl _ _,
                fun k hk1 hk2 => ?_, hm⟩
              have hk : k = 1 := by simp only [BitVec.reduceToNat] at hk2; omega
              subst hk; exact Nat.le_refl _
        · intro _ ⟨i, t2⟩ m2 ⟨hi2, hin, ht2, hmax2, hm2⟩ ih
          dsimp only at ih; rw [Blocks.get_here]
          have ht2l := ht2.1
          sym =>
            fstep
            fstep
            · ftactic =>
                have hi_lt : i.toNat < h.tmp_len.toNat := by assumption
                exact learn_ins_body_wp _ hi_lt hi2 ht2 hmax2 hm2 htl_cv hcv_le htmp_len_arr hll
                  hlen.max_vars_lt (fun k hk => (hpre.lits_falsified k hk).1)
                  (fun i' m' hdec ⟨t2', h1, h2, h3, h4, h5⟩ =>
                    ih (i', t2') m' (by dsimp only; exact hdec) ⟨h1, h2, h3, h4, h5⟩)
            · ftactic =>
                have hi_eq : i.toNat = h.tmp_len.toNat := by
                  have hnot : ¬ i.toNat < h.tmp_len.toNat := by assumption
                  omega
                obtain ⟨hsw_iff, hsw_mem, hsw_nd, hsw_0, ⟨jw, hjw1, hjwn, hjw_eq⟩, hle_all⟩ :=
                  lc_final_props (lvl := vs.level) ht2 htl_ge2 (by omega) huip_0 hpre.vars_nodup
                    (fun k hk1 hk2 => hmax2 k hk1 (by omega))
                have h1_t : 1 < t2.length := by omega
                let wm := t2[1]'h1_t
                have hsw_1 : t2[1]? = some wm := List.getElem?_eq_getElem h1_t
                have hwm_getD : t2[1]?.getD 0#32 = wm := by rw [hsw_1, Option.getD_some]
                rw [hwm_getD] at hjw_eq
                have hmi_post := hpre.tail_levels jw hjw1 hjwn
                have hwm_vals := hpre.lits_falsified jw hjwn
                rw [hjw_eq] at hmi_post hwm_vals
                have hwm_lt : wm.toNat < 2 * h.cur_vars.toNat := hwm_vals.1
                have hwm_v_lt : wm.toNat / 2 < vs.level.length := by rw [hll]; omega
                have hml_lidx := lc_zext64_lshr1_mul4_div4 wm
                have hml_lbd : ((wm.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) *
                    4#64).toNat / 4 < vs.level.length := by rwa [hml_lidx]
                have hml_raw : (vs.level[((wm.setWidth 64 >>> (1#32 : BitVec 32).signExtend 64) *
                    4#64).toNat / 4]'hml_lbd).toNat =
                    (vs.level[wm.toNat / 2]?.getD 0#32).toNat := by
                  rw [getElem_congr_idx (hj := hwm_v_lt) hml_lidx,
                    List.getElem?_eq_getElem hwm_v_lt, Option.getD_some]
                have hml_pos : 0 < (vs.level[wm.toNat / 2]?.getD 0#32).toNat := hmi_post.1
                have hml_lt : (vs.level[wm.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat :=
                  hmi_post.2
                have hwm_get : ∀ j, 1 ≤ j → j < h.tmp_len.toNat →
                    (vs.level[(vs.tmp_lits[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                      (vs.level[wm.toNat / 2]?.getD 0#32).toNat := fun j hj1 hj2 => by
                  have := hle_all j hj1 hj2; unfold lcLv at this; rwa [hwm_getD] at this
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let ml_bv : BitVec 64 := (vs.level[((wm.setWidth 64 >>>
                      (1#32 : BitVec 32).signExtend 64) * 4#64).toNat / 4]'hml_lbd).setWidth 64
                    have hml_bv_toNat :
                        ml_bv.toNat = (vs.level[wm.toNat / 2]?.getD 0#32).toNat := by
                      dsimp only [ml_bv]
                      rw [BitVec.toNat_setWidth, hml_raw, Nat.mod_eq_of_lt (by
                        have := (vs.level[wm.toNat / 2]?.getD 0#32).isLt; omega)]
                    refine wp_join_state1 (t := i64) (fun x : BitVec 64 => x)
                      (fun ml_v m_ml => m_ml = m2 ∧ ml_v = ml_bv) ?_ ?_
                    · intro _ ml_v m_ml ⟨hm_ml, hml_eq⟩
                      rcases hm_ml.symm with rfl; rcases hml_eq with rfl; rw [Blocks.get_here]
                      let tmp_sw := t2
                      let vs_sw := vs.set .tmp_lits tmp_sw
                      have hm_sw : (LearnClauseMem hp h ext vs_sw ⋆ (F hp h ⋆ R)) m2 :=
                        learnMem_repack_tmp_level hm2
                      have hsw_inv := learnOtfs_with_tmp hinv (ht2l.trans htmp_len_arr)
                      have hent_sw := lc_entails_of_iff hpre.entails hsw_iff
                      have hsw_lits_lt : ∀ l ∈ (tmp_sw.take h.tmp_len.toNat).map BitVec.toNat,
                          l < 2 * h.cur_vars.toNat := fun l hl => by
                        rcases hsw_mem l hl with rfl | ⟨j, _, hj2, hjeq⟩
                        · exact huip_lt
                        · rw [← hjeq]; exact (hpre.lits_falsified j hj2).1
                      have htmp_sw_lt : ∀ k < h.tmp_len.toNat,
                          (tmp_sw[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat := fun k hk => by
                        have hlen_sw : k < tmp_sw.length := by dsimp only [tmp_sw]; omega
                        have hmem : (tmp_sw[k]?.getD 0#32).toNat ∈
                            (tmp_sw.take h.tmp_len.toNat).map BitVec.toNat := by
                          rw [List.mem_map]
                          refine ⟨tmp_sw[k]'hlen_sw, List.mem_iff_getElem.mpr ⟨k, by
                            rw [List.length_take]; omega, by rw [List.getElem_take]⟩, ?_⟩
                          rw [List.getElem?_eq_getElem hlen_sw, Option.getD_some]
                        have := hsw_lits_lt _ hmem; omega
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [vals, Arg.val]
                      refine hDnl _ _ _ _ ⟨h, ext, vs_sw, R, hsw_inv.lengths, hm_sw,
                        fun nlvl m2' _ hnlvl_bds hm_sw' => ?_⟩
                      have ⟨hnlvl_ge, hnlvl_lt⟩ := hnlvl_bds hpre.level_pos
                        (by rw [hml_bv_toNat]; exact hml_lt)
                      have hnlvl_pos : 0 < nlvl.toNat := by omega
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [vals, Arg.val]
                      refine hBt _ _ _ _ ⟨F0, F_cur, h, ext, vs_sw, R, hsw_inv,
                        fun _ => by omega, hm_sw', ?_⟩
                      intro te_bt prop_bt cl_bt unass_bt ta_bt ba_bt hl_bt qsi_bt qss_bt
                        vs_bt m_bt _ hbt hm_bt
                      let h_bt := backtrackHdr h te_bt prop_bt cl_bt unass_bt ta_bt ba_bt
                        hl_bt qsi_bt qss_bt
                      have hcl_bt_nat : h_bt.cur_level.toNat = nlvl.toNat := by
                        rw [hbt.cur_level_eq]; exact Nat.min_eq_right (Nat.le_of_lt hnlvl_lt)
                      have hcl_bt : h_bt.cur_level = nlvl := BitVec.eq_of_toNat_eq hcl_bt_nat
                      have hbt_sp := learnSparse_of_backtrack hsw_inv hbt hnlvl_lt
                      have hlow_on_bt : ∀ j, 1 ≤ j → j < h.tmp_len.toNat →
                          ∃ idx < h_bt.trail_end.toNat,
                            (vs_bt.trail[idx]?.getD 0#32).toNat =
                              (vs.tmp_lits[j]?.getD 0#32).toNat ^^^ 1 ∧
                            (vs_bt.level[(vs.tmp_lits[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                              ml_bv.toNat := by
                        intro j hj1 hj2
                        have hjv := hpre.lits_falsified j hj2
                        have hle_ml : (vs.level[(vs.tmp_lits[j]?.getD 0#32).toNat / 2]?.getD
                            0#32).toNat ≤ ml_bv.toNat := by
                          rw [hml_bv_toNat]; exact hwm_get j hj1 hj2
                        have hle_nl : (vs_sw.level[(vs.tmp_lits[j]?.getD 0#32).toNat / 2]?.getD
                            0#32).toNat ≤ nlvl.toNat := Nat.le_trans hle_ml hnlvl_ge
                        have hv_bt : vs_bt.values[(vs.tmp_lits[j]?.getD 0#32).toNat]?.getD 0#8 =
                            0xFF#8 := by
                          rw [hbt.vals_eq _ hjv.1, ite_eq_left hle_nl]; exact hjv.2
                        have hl_bt : (vs_bt.level[(vs.tmp_lits[j]?.getD 0#32).toNat / 2]?.getD
                            0#32).toNat ≤ ml_bv.toNat := by
                          have hlv := hbt.lvl_keep ((vs.tmp_lits[j]?.getD 0#32).toNat / 2)
                            (Nat.div_lt_of_lt_mul hjv.1) hle_nl
                          rw [hlv]; exact hle_ml
                        have hlv_pos_bt : 0 < (vs_bt.level[((vs.tmp_lits[j]?.getD 0#32).toNat ^^^
                            1) / 2]?.getD 0#32).toNat := by
                          rw [nat_xor1_div2, hbt.lvl_keep _ (Nat.div_lt_of_lt_mul hjv.1) hle_nl]
                          exact (hpre.tail_levels j hj1 hj2).1
                        obtain ⟨idx, hidx, heq⟩ := hbt_sp.core.vals_pos_on_trail _
                          (nat_xor1_lt hjv.1) ((hbt_sp.core.vals_neg_iff _ hjv.1).mp hv_bt)
                          hlv_pos_bt
                        exact ⟨idx, hidx, heq, hl_bt⟩
                      have hwm_on_bt : ∃ idx < h_bt.trail_end.toNat,
                          (vs_bt.trail[idx]?.getD 0#32).toNat = wm.toNat ^^^ 1 ∧
                          (vs_bt.level[wm.toNat / 2]?.getD 0#32).toNat ≤ ml_bv.toNat := by
                        simpa only [hjw_eq] using hlow_on_bt jw hjw1 hjwn
                      have hlow_bt : ∀ q ∈ (tmp_sw.take h.tmp_len.toNat).map BitVec.toNat,
                          q = uip.toNat ∨ ∃ idx < h_bt.trail_end.toNat,
                            (vs_bt.trail[idx]?.getD 0#32).toNat = q ^^^ 1 ∧
                            (vs_bt.level[q / 2]?.getD 0#32).toNat ≤ ml_bv.toNat := fun q hq => by
                        rcases hsw_mem q hq with rfl | ⟨j, hj1, hj2, hjeq⟩
                        · exact Or.inl rfl
                        · right; rw [← hjeq]; exact hlow_on_bt j hj1 hj2
                      have hm_bt' : (LearnClauseMem hp h_bt ext vs_bt ⋆ (F hp h ⋆ R)) m_bt := by
                        rwa [← hF hp h h_bt ⟨rfl, rfl, rfl⟩] at hm_bt
                      clear hm_bt
                      have hbt_pre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vs_bt.values
                          vs_bt.level vs_bt.trail h_bt.trail_end h_bt ext vs_bt :=
                        ⟨rfl, hbt_sp, hcl_bt, rfl, Nat.le_refl _,
                          hbt.unowned_eq .tmp_lits (by decide), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                          hbt.unowned_eq .work_stk1 (by decide),
                          hbt.unowned_eq .work_stk2 (by decide),
                          congrArg (·[23]?) (hbt.unowned_eq .glue_used (by decide))⟩
                      refine learn_pre_gc_wp hF hDefrag hRed hbt_pre huip_lt hnlvl_pos hnlvl_lt
                        hm_bt' hQ fun h_gc ext_gc vs_gc m_gc hgc_pre hm_gc => ?_
                      replace hm_gc := learnMem_focus_hdr hm_gc
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine learn_add_call_wp hF hAddCl htl_ge2 htl_cv hsw_0 hsw_1 hsw_lits_lt
                            hsw_nd hent_sw hgc_pre (learnMem_unfocus_hdr hm_gc)
                            fun new_ref0 h_ac0 vs_ac0 m_ac0 h0_pre h0_nr hm_ac0 => ?_
                          refine wp_while_state (ts := [i64, i64])
                            (fun st : BitVec 64 × BitVec 64 × FullHdr × List (BitVec 64) ×
                              ArrVals => (st.1, st.2.1, ()))
                            (fun st => 3 - st.2.1.toNat)
                            (fun (nr_v, step_v, h_lp, ext_lp, vs_lp) mL =>
                              step_v.toNat ≤ 3 ∧
                              LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vs_bt.values vs_bt.level
                                vs_bt.trail h_bt.trail_end h_lp ext_lp vs_lp ∧
                              LcNrSpec F_cur h uip wm tmp_sw h_lp vs_lp nr_v ∧
                              (LearnClauseMem hp h_lp ext_lp vs_lp ⋆ (F hp h ⋆ R)) mL) ?_ ?_
                          · intro _ hL_r
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hL_r (new_ref0, 0#64, h_ac0, ext_gc, vs_ac0) m_ac0
                                  ⟨Nat.zero_le _, h0_pre, h0_nr, hm_ac0⟩
                          · intro _ ⟨nr_v, step_v, h_lp, ext_lp, vs_lp⟩ mL
                              ⟨hstep_le, hlp_pre, hlp_nr, hmL⟩ ih_r
                            dsimp only at ih_r; rw [Blocks.get_here]
                            refine wp_join_state0 (fun _ : Unit => fun m_ex => m_ex = mL) ?_ ?_
                            · intro _ _ m_ex hmex
                              rcases hmex.symm with rfl; rw [Blocks.get_here]
                              refine (congrArg (fun e => wp Γ Q X e mL) ?_).mpr
                                (learn_post_ac_wp hF hAsgn hEsub hlp_pre.cfg_eq hlp_pre.sparse
                                  (by rw [hlp_pre.cur_level_eq]; exact hnlvl_lt)
                                  (by rw [hml_bv_toNat]; exact hml_pos)
                                  (by rw [hlp_pre.cur_level_eq]; exact hnlvl_ge)
                                  hlp_pre.cur_vars_eq hlp_pre.fuel_le hlp_pre.probing_eq
                                  hlp_pre.min_clr_len_eq hlp_pre.work_stk1_eq hlp_pre.work_stk2_eq
                                  hlp_pre.glue_used23_eq
                                  hlp_pre.tmp_eq hlp_pre.tmp_len_eq hsw_1 htl_ge2 htl_cv huip_lt
                                  hwm_lt htmp_sw_lt
                                  (by rw [hlp_pre.trl_eq, hlp_pre.lvl_eq, hlp_pre.te_eq]
                                      exact hwm_on_bt)
                                  (by rw [hlp_pre.trl_eq, hlp_pre.lvl_eq, hlp_pre.te_eq]
                                      exact hlow_bt)
                                  hlp_nr hmL hQ)
                              unfold learnPostAcAst; rfl
                            · intro J_post hJ_post
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hstep_lt : step_v.toNat < 3 := by assumption
                                    have hstep1 : (step_v + 1#64).toNat = step_v.toNat + 1 :=
                                      bv64_add1_toNat (by omega)
                                    refine wp_join_state0
                                      (fun st : FullHdr × List (BitVec 64) × ArrVals => fun m_p =>
                                        LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vs_bt.values
                                          vs_bt.level vs_bt.trail h_bt.trail_end st.1 st.2.1 st.2.2
                                          ∧ (LearnClauseMem hp st.1 st.2.1 st.2.2 ⋆
                                              (F hp h ⋆ R)) m_p) ?_ ?_
                                    · intro _ ⟨h_p, ext_p, vs_p⟩ m_p ⟨hp_pre, hm_p⟩
                                      dsimp only at hp_pre hm_p; rw [Blocks.get_here]
                                      replace hm_p := learnMem_focus_hdr hm_p
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine learn_add_call_wp hF hAddCl htl_ge2 htl_cv hsw_0
                                            hsw_1 hsw_lits_lt hsw_nd hent_sw hp_pre
                                            (learnMem_unfocus_hdr hm_p)
                                            fun nr' h_ac' vs_ac' m_ac' hac_pre hac_nr hm_ac' => ?_
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              exact ih_r (nr', step_v + 1#64, h_ac', ext_p, vs_ac')
                                                m_ac' (by dsimp only; omega)
                                                ⟨by dsimp only; omega, hac_pre, hac_nr, hm_ac'⟩
                                    · intro J1 hJ1
                                      exact learn_retry_step_wp hF hDefrag hRed hRedPurge hlp_pre
                                        huip_lt hnlvl_pos hnlvl_lt hmL hQ J1
                                        (fun h_p ext_p vs_p m_p hp_pre hm_p =>
                                          hJ1 (h_p, ext_p, vs_p) m_p ⟨hp_pre, hm_p⟩)
                                · ftactic => exact hJ_post () mL rfl
                                · ftactic => exact hJ_post () mL rfl
                    · intro Jml hJml
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨rfl, ?_⟩
                          dsimp only [ml_bv, wm]
                          congr 1

/-- Pure small-footprint FrameCalc WP proof of `Src.Learn.kissat_learn_clause_body` against
`Spec.Learn.learnClauseSpec`. -/
public theorem kissat_learn_clause_wp (Γ : Env)
    (hBt : ∀ a m Q X, backtrackAfterConflictSpec a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAsgn : ∀ a m Q X, assignAtLevelSpec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hDnl : ∀ a m Q X, detNewLevelSpec a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hDefrag : ∀ a m Q X, defragVectorsSpec a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hRed : ∀ a m Q X, reduceSpec a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X)
    (hRedPurge : ∀ a m Q X, reducePurgeSpec a m Q X →
      Γ "kissat_reduce_purge" [i64] [i64] a m Q X)
    (hAddCl : ∀ a m Q X, newClauseSpec a m Q X →
      Γ "kissat_new_clause" [i64, i32, i32, .bool] [i64] a m Q X)
    (hEsub : ∀ a m Q X, eagerSubsumeSpec a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X) :
    ∀ args m Q X, learnClauseSpec args m Q X →
      Func.wp Γ kissat_learn_clause_body args m Q X := by
  rintro ⟨hp, glue, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hpre, hm, hQ⟩
  refine kissat_learn_clause_wp_framed Γ learnEmpFrame learnEmpFrame_inv
    (learnBt_of_small hBt) (learnAsgn_of_small hAsgn) (learnDnl_of_small hDnl)
    (learnDefrag_of_small hDefrag) (learnRed_of_small hRed) (learnRedPurge_of_small hRedPurge)
    (learnNewClause_of_small hAddCl) (learnEsub_of_small hEsub) (hp, glue, ()) m Q X
    ⟨F0, F_cur, h, ext, vs, R, hpre, ?_, fun r h' ext' vs' m' hpst hm' => ?_⟩
  · simpa only [learnEmpFrame, emp_sep] using hm
  · exact hQ r h' ext' vs' m' hpst (by simpa only [learnEmpFrame, emp_sep] using hm')

end LeanQbe.T.Examples.Kissat.Proofs.Learn
