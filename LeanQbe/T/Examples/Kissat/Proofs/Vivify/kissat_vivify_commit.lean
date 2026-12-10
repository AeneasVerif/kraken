/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_commit
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_unreason
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_watch_slice
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.CommitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.CommitHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness of `kissat_vivify_commit` (`Proofs.Vivify.kissat_vivify_commit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

public theorem kissat_vivify_commit_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec)
    (hBestWatchSlice : Γ.Has "kissat_vivify_best_watch_slice" vivBestWatchSliceSpec)
    (hUnwatch : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    (hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec) :
    ∀ a m Q X, vivCommitSpec a m Q X → Func.wp Γ kissat_vivify_commit_body a m Q X := by
  rintro ⟨hp, cref, olen, implied, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext0, h0, vs0, R, hm6, hb0, hcap0, hlen0, hcw0, hnd0, hdw0, hdm0, hoom0,
      href0, hgarb0, holen_mv, hpre, hm0, hQ⟩
  unfold Func.wp kissat_vivify_commit_body
  dsimp only
  let R_ext := array64 (hp - 2304#64) ext0 ⋆ R
  have hQ_noext : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R_ext Q r h' vs' m' :=
    fun r h' vs' m' hcfg hb' hlen' hcw' hfd' hnd' hdm' hcv' hal' hfr' hpr' hfl' hcl' htl' hmcl'
      hext' hdw' hrefs' hun' hgu' hr' h20' hm' =>
      hQ r ext0 h' vs' m' hcfg hm6 (fun h => ⟨h, fun _ _ _ => rfl⟩) hb' hlen' hcw' hfd' hnd' hdm'
        hcv' hal' hfr' hpr' hfl' hcl' htl' hmcl' hext' hdw' hrefs' hun' hgu' hr' h20'
        (by dsimp only [R_ext] at hm'; framecalc using hm')
  have hm0_e : (Eq (h0.At hp) ⋆ ArrSet h0 vivCommitArrs vs0 ⋆ R_ext) m := by
    dsimp only [R_ext]; framecalc using hm0
  clear hm0
  have hm0c : (Eq (h0.At hp) ⋆ (array (t := i32) h0.arena vs0.arena ⋆
      (ArrSet h0 vivCommitArenaRem vs0 ⋆ R_ext))) m := by
    simpa only [sep_assoc] using viv_commit_carve_arena hm0_e
  clear hm0_e
  have har0_cap : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hal_len0 : h0.arena_len.toNat ≤ vs0.arena.length := by
    have := hb0.arena_len_le; omega
  have hal_2bd0 : h0.arena_len.toNat < 2 * dimacsBound := by
    have := hb0.arena_len_le; have := hb0.arena_cap_lt; unfold dimacsBound at *; omega
  have hcv_2bd0 : h0.cur_vars.toNat < 2 * dimacsBound := by
    have := hb0.cur_vars_le; have := hb0.max_vars_lt; unfold dimacsBound at *; omega
  have hcb0 := viv_arena_clause_bounds hcw0.arena hal_len0 hal_2bd0 hcv_2bd0 href0 hgarb0
  have hcref_lt0 : cref.toNat < vs0.arena.length := by
    have := hcb0.1; have := hcb0.2.1; omega
  have hcref2_lt0 : cref.toNat + 2 < vs0.arena.length := by
    have := hcb0.1; have := hcb0.2.1; omega
  have hidx_hdr : (BitVec.setWidth 64 cref * 4#64).toNat / 4 = cref.toNat := by
    have := hcb0.1; have := hal_2bd0
    simpa using viv_commit_word_off cref 0 (by unfold dimacsBound at *; omega)
  have hidx_sz : ((BitVec.setWidth 64 cref + 2#64) * 4#64).toNat / 4 = cref.toNat + 2 := by
    have := hcb0.1; have := hal_2bd0
    exact viv_commit_word_off cref 2 (by unfold dimacsBound at *; omega)
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hm1_m : (Eq (h0.At hp) ⋆ ArrSet h0 vivCommitArrs vs0 ⋆ R_ext) m := by
          simpa only [sep_assoc] using viv_commit_merge_arena (h := h0) (vs := vs0)
            (by simpa only [sep_assoc] using hm0c)
        exact hQ_noext 1#64 h0 vs0 m (by rfl) hb0 hlen0 hcw0 id hnd0 hdm0
          rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl id rfl (fun _ _ => rfl) rfl
          (Or.inl rfl) (fun h20 => False.elim (by cases h20)) hm1_m
    · ftactic =>
        rename_i hc_ge m1 hm1
        let h1 := h0.set_viv_cnt (h0.viv_cnt + 1#64)
        have hcfg01 : h0.CfgEq h1 := by rfl
        have hb1 : DenseHdrBounds h1 :=
          viv_denseHdrBounds_of_same hb0 rfl rfl rfl rfl rfl rfl rfl rfl
        have hlen1 : ArrLensOk h1 vivCommitArrs vs0 := viv_arrLensOk_set_meta hlen0 hcfg01
        have hcw1 : CoreWitnessInv F0 F_cur h1 vs0 :=
          viv_commit_cw_with_watches hcw0 rfl rfl rfl rfl
            (fun hinc => hcw0.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hcw0.watches
        rw [ArrSet.congr_hdr (h := h0) (h' := h1) rfl] at hm1
        change (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena vs0.arena ⋆
            (ArrSet h1 vivCommitArenaRem vs0 ⋆ R_ext))) m1 at hm1
        have hm1_m : (Eq (h1.At hp) ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R_ext) m1 := by
          simpa only [sep_assoc] using viv_commit_merge_arena (h := h1) (vs := vs0)
            (by simpa only [sep_assoc] using hm1)
        have ho0 : olen.toNat = 0 := by rw [hc]; rfl
        have hlt_sz : olen.toNat < arenaClauseSize vs0.arena cref.toNat := by
          rw [ho0]; have := hcb0.2.1; omega
        have ⟨_, _, hent⟩ := hpre hlt_sz
        rw [ho0] at hent
        have hcur_u : (cnfOfClauses F_cur).Unsat ∧ F0.Unsat :=
          viv_unsat_of_entails_nil hcw0 (by simpa only [List.take_zero, List.map_nil] using hent)
        exact viv_commit_nsz0_wp hBt hb1 hlen1 hcw1 hnd0 hcfg01 hdm0
          rfl rfl rfl rfl rfl rfl rfl rfl
          (fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho)
            rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩))
          hcur_u hQ_noext hm1_m
    · ftactic =>
        rename_i hc_ge m1 hm1 hnz
        let h1 := h0.set_viv_cnt (h0.viv_cnt + 1#64)
        have hcfg01 : h0.CfgEq h1 := by rfl
        have hb1 : DenseHdrBounds h1 :=
          viv_denseHdrBounds_of_same hb0 rfl rfl rfl rfl rfl rfl rfl rfl
        have hcap1 : VivCapBounds h1 := viv_commit_capBounds_of_cfgEq hcfg01 hcap0
        have hlen1 : ArrLensOk h1 vivCommitArrs vs0 := viv_arrLensOk_set_meta hlen0 hcfg01
        have hcw1 : CoreWitnessInv F0 F_cur h1 vs0 :=
          viv_commit_cw_with_watches hcw0 rfl rfl rfl rfl
            (fun hinc => hcw0.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hcw0.watches
        rw [ArrSet.congr_hdr (h := h0) (h' := h1) rfl] at hm1
        change (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena vs0.arena ⋆
            (ArrSet h1 vivCommitArenaRem vs0 ⋆ R_ext))) m1 at hm1
        have hm1_m : (Eq (h1.At hp) ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R_ext) m1 := by
          simpa only [sep_assoc] using viv_commit_merge_arena (h := h1) (vs := vs0)
            (by simpa only [sep_assoc] using hm1)
        have hm1_ext : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
            ArrSet h1 vivCommitArrs vs0 ⋆ R) m1 := by
          dsimp only [R_ext] at hm1_m; framecalc using hm1_m
        have hlt_sz : olen.toNat < arenaClauseSize vs0.arena cref.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem hcref2_lt0, Option.getD_some]
          exact Nat.lt_of_not_le hc_ge
        have ⟨hlits_lt, _, hent⟩ := hpre hlt_sz
        have holen_pos : 0 < olen.toNat := Nat.pos_of_ne_zero fun h0n =>
          hnz (BitVec.eq_of_toNat_eq (by rw [h0n]; rfl))
        have holen_le2 : olen.toNat ≤ 2 := by
          have h2n : (2 : BitVec 32).toNat = 2 := rfl
          rw [h2n] at hc; exact hc
        let old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt0
        have hszo : old_sz_bv.toNat = arenaClauseSize vs0.arena cref.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem hcref2_lt0, Option.getD_some]
        exact viv_commit_nsz12_wp (X := X) (ar_ptr := h0.arena) (ws2_ptr := h0.work_stk2)
          (hdr0 := vs0.arena[cref.toNat]'hcref_lt0)
          (old_sz_bv := old_sz_bv)
          hBt hUnit hBin hPropIgn hm6 hb1 hcap1 hlen1 hcw1 hnd0 hcfg01 hdm0
          rfl rfl rfl rfl rfl rfl rfl rfl hoom0 hdw0
          (fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho)
            rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩))
          hgarb0 rfl rfl href0 hcref_lt0 rfl hszo
          (by rw [hszo]; have := hcb0.1; omega)
          (by rw [hszo]; have := hcb0.1; have := hal_2bd0; unfold dimacsBound at *; omega)
          holen_pos holen_le2 hlits_lt hent
          (fun r ext' h' vs' m' => hQ r ext' h' vs' m') hm1_ext
    · ftactic =>
        rename_i hc_ge m1 hm1 hnz
        let h1 := h0.set_viv_cnt (h0.viv_cnt + 1#64)
        have hcfg01 : h0.CfgEq h1 := by rfl
        have hb1 : DenseHdrBounds h1 :=
          viv_denseHdrBounds_of_same hb0 rfl rfl rfl rfl rfl rfl rfl rfl
        have hlen1 : ArrLensOk h1 vivCommitArrs vs0 := viv_arrLensOk_set_meta hlen0 hcfg01
        have hcw1 : CoreWitnessInv F0 F_cur h1 vs0 :=
          viv_commit_cw_with_watches hcw0 rfl rfl rfl rfl
            (fun hinc => hcw0.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hcw0.watches
        rw [ArrSet.congr_hdr (h := h0) (h' := h1) rfl] at hm1
        change (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena vs0.arena ⋆
            (ArrSet h1 vivCommitArenaRem vs0 ⋆ R_ext))) m1 at hm1
        have hm1_m : (Eq (h1.At hp) ⋆ ArrSet h1 vivCommitArrs vs0 ⋆ R_ext) m1 := by
          simpa only [sep_assoc] using viv_commit_merge_arena (h := h1) (vs := vs0)
            (by simpa only [sep_assoc] using hm1)
        have hlt_sz : olen.toNat < arenaClauseSize vs0.arena cref.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem hcref2_lt0, Option.getD_some]
          exact Nat.lt_of_not_le hc_ge
        have ⟨hlits_lt0, hlits_nd0, hent0⟩ := hpre hlt_sz
        have holen3 : 3 ≤ olen.toNat := by
          have h2n : (2 : BitVec 32).toNat = 2 := rfl
          have : ¬ olen.toNat ≤ 2 := by rw [← h2n]; exact hc
          omega
        let hdr0 := vs0.arena[cref.toNat]'hcref_lt0
        let old_sz_bv := vs0.arena[cref.toNat + 2]'hcref2_lt0
        have hszo : old_sz_bv.toNat = arenaClauseSize vs0.arena cref.toNat := by
          unfold arenaClauseSize
          rw [List.getElem?_eq_getElem hcref2_lt0, Option.getD_some]
        refine wp_join0 (fun m2 =>
          ∃ h2 vs2,
            h0.CfgEq h2 ∧ DenseHdrBounds h2 ∧ ArrLensOk h2 vivCommitArrs vs2 ∧
            CoreWitnessInv F0 F_cur h2 vs2 ∧
            (VivFrameDecOk h0 vs0 → VivFrameDecOk h2 vs2) ∧
            h2.cur_level.toNat ≤ h0.cur_level.toNat ∧
            h2.dense_mode = h0.dense_mode ∧ h2.cur_vars = h0.cur_vars ∧
            h2.arena_len = h0.arena_len ∧ h2.first_reducible = h0.first_reducible ∧
            h2.probing = h0.probing ∧
            h2.fuel = h0.fuel ∧ h2.tmp_len = h0.tmp_len ∧
            h2.min_clr_len = h0.min_clr_len ∧ h2.extend_len = h0.extend_len ∧
            h2.oom = h0.oom ∧
            (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2) ∧
            vs2.arena = vs0.arena ∧
            vs2.work_stk2 = vs0.work_stk2 ∧ vs2.glue_used = vs0.glue_used ∧
            (∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a) ∧
            (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R_ext) m2) ?_ ?_
        · intro _ m2 ⟨h2, vs2, hcfg02, hb2, hlen2, hcw2, hfd02, hcl02, hdm2, hcv2, hal2, hfr2,
            hpr2, hfl2, htl2, hmcl2, hext2, hoom2, hdw2, har2, hws2, hgu2, hun2, hm2⟩
          rw [Blocks.get_here]
          refine viv_commit_unreason_call_wp hUnreason hb2 hlen2 hcw2 hm2 ?_
          intro h3 vs3 m3 hcfg23 hb3 hlen3 hcw3 hfd23 hna3 hcl23 hdm3 hcv3 hal3 hfr3 hpr3 hfl3
            htl3 hmcl3 hext3 hoom3 hdw23 _ har3 hws3 hgu3 hun3 hm3
          have hcfg03 : h0.CfgEq h3 := FullHdr.CfgEq.trans hcfg02 hcfg23
          have hcl03 : h3.cur_level.toNat ≤ h0.cur_level.toNat := Nat.le_trans hcl23 hcl02
          have hmv3 : h3.max_vars = h0.max_vars := congrArg (·.max_vars) hcfg03
          have hws3_ptr : h3.work_stk2 = h0.work_stk2 := congrArg (·.work_stk2) hcfg03
          have hlits_lt3 : ∀ i < olen.toNat,
              (vs3.work_stk2[i]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat := by
            rw [hws3, hws2, hcv3, hcv2]; exact hlits_lt0
          refine viv_commit_best_watch_slice_call_wp hBestWatchSlice (start := 0#32)
            hb3 hlen3 hws3_ptr (by simp; omega) (by rw [hmv3]; exact holen_mv) hlits_lt3 hm3 ?_
          intro ws2_1 m4a hws2_1_len hperm1 hlen4a hm4a
          let vs4a := { vs3 with work_stk2 := ws2_1 }
          have hnd_eq0 : (List.map (fun x => x.toNat / 2)
              (vs3.work_stk2.take olen.toNat)).Nodup := by
            rw [hws3, hws2]; exact hlits_nd0
          have hent_eq0 : (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((vs3.work_stk2.take olen.toNat).map BitVec.toNat)) := by
            rw [hws3, hws2]; exact hent0
          have hperm_p1 := viv_commit_perm_props hperm1 hws2_1_len
            (by rw [hmv3]; exact holen_mv) hlits_lt3 hnd_eq0 hent_eq0
          refine viv_commit_best_watch_slice_call_wp hBestWatchSlice (start := 1#32)
            hb3 hlen4a hws3_ptr (by simp; omega) (by rw [hmv3]; exact holen_mv) hperm_p1.1 hm4a ?_
          intro ws2' m4 hws2'_len hperm2 hlen4b hm4
          let vs4 := { vs3 with work_stk2 := ws2' }
          have hvs4_eq : { vs4a with work_stk2 := ws2' } = vs4 := by cases vs3; rfl
          rw [hvs4_eq] at hlen4b hm4
          have hperm : (ws2'.take olen.toNat).Perm (vs3.work_stk2.take olen.toNat) :=
            hperm2.trans hperm1
          have hperm_p := viv_commit_perm_props hperm hws2'_len
            (by rw [hmv3]; exact holen_mv) hlits_lt3 hnd_eq0 hent_eq0
          have har4 : vs4.arena = vs0.arena := har3.trans har2
          have hmw4 : ModeWatchesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat h3.wlen.toNat
              h3.dense_mode vs4.arena vs4.watch_vec vs4.watch_stk := hcw3.watches
          have hcref3_lt : cref.toNat + 3 < vs4.arena.length := by
            rw [har4]; have := hcb0.1; have := hcb0.2.1; omega
          have hcref4_lt : cref.toNat + 4 < vs4.arena.length := by
            rw [har4]; have := hcb0.1; have := hcb0.2.1; omega
          have hcref_bd4 : cref.toNat + 4 < 2 * dimacsBound := by
            have := hcb0.1; have := hcb0.2.1; have := hal_2bd0; unfold dimacsBound at *; omega
          have hoom3' : h3.oom = 0#64 := hoom3.trans (hoom2.trans hoom0)
          have hdm3' : h3.dense_mode = 0#64 := hdm3.trans (hdm2.trans hdm0)
          have hdw4 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs4 := fun hdw =>
            viv_denseWatchLargeOk_of_arenaKeep (hdw23 (hdw2 hdw)) rfl rfl rfl (fun ho => ho)
              rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
          refine viv_commit_unwatch_two_wp hUnwatch hb3 hlen4b hcw3.arena hmw4 hdm3' hoom3'
            (by change cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat
                rw [har3, har2, hal3, hal2]; exact href0)
            (by unfold arenaClauseGarb arenaHdr; change _ = false
                rw [har3, har2]; exact hgarb0)
            (congrArg (·.arena) hcfg03) hcref3_lt hcref4_lt hcref_bd4 hm4 ?_
          intro wus' wv' ws' m5 hcfg35 hb5 hlen5 hmw5 hdw_u hm5
          let h5 := h3.set_wusable wus'
          let vs5 := { vs4 with watch_vec := wv', watch_stk := ws' }
          have hcw5 : CoreWitnessInv F0 F_cur h5 vs5 :=
            viv_commit_cw_with_watches hcw3 rfl rfl rfl rfl
              (fun hinc => hcw3.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hmw5
          have hna5 : NonActiveReason h5 vs5 cref.toNat := hna3
          have hcfg05 : h0.CfgEq h5 := FullHdr.CfgEq.trans hcfg03 hcfg35
          have hmv5 : h5.max_vars = h0.max_vars := congrArg (·.max_vars) hcfg05
          have hal5 : h5.arena_len = h0.arena_len := hal3.trans hal2
          have hfr5 : h5.first_reducible = h0.first_reducible := hfr3.trans hfr2
          have har30 : vs3.arena = vs0.arena := har3.trans har2
          have har5 : vs5.arena = vs0.arena := har4
          have hnd5 : ArenaVarsNodup h5.arena_len.toNat vs5.arena := by
            rw [hal5, har5]; exact hnd0
          have hrefs5 : arenaClauseRefs vs5.arena h5.arena_len.toNat =
              arenaClauseRefs vs0.arena h0.arena_len.toNat := by
            rw [hal5, har5]
          have hun5 : ∀ a, a ∉ vivCommitArrs → vs5 a = vs0 a := fun a ha => by
            have h53 : vs5 a = vs3 a := by
              cases a <;> first | rfl | exact absurd (by decide) ha
            exact (h53.trans (hun3 a ha)).trans (hun2 a ha)
          have htl5 : h5.tmp_len = h0.tmp_len := htl3.trans htl2
          have hmcl5 : h5.min_clr_len = h0.min_clr_len := hmcl3.trans hmcl2
          have hext5 : h5.extend_len = h0.extend_len := hext3.trans hext2
          have hoom5 : h5.oom = 0#64 := hoom3'
          have hdw5 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs5 := fun hdw =>
            (hdw_u (hdw4 hdw)).1
          have habs5 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h5.cur_vars.toNat,
              ∀ pr ∈ arenaWatchLargePairs vs5.watch_stk (watchOff vs5.watch_vec l)
                (watchSize vs5.watch_vec l), pr.2 ≠ cref := fun hdw =>
            (hdw_u (hdw4 hdw)).2
          exact viv_commit_shrink_wp hBt hPush hMarkAdded hb5 hlen5 hcw5
            (fun hfd => viv_frameDecOk_congr (hfd23 (hfd02 hfd)) (Nat.le_refl _) rfl rfl rfl rfl
              rfl)
            hnd5 hna5
            hcfg05 (hdm3.trans (hdm2.trans hdm0))
            (hcv3.trans hcv2) hal5 hfr5 (hpr3.trans hpr2) (hfl3.trans hfl2) hcl03
            htl5 hmcl5 hext5 hoom5 hdw5 habs5
            (congrArg (·.arena) hcfg05) (congrArg (·.work_stk2) hcfg05)
            hrefs5 hun5 (by show vs3.glue_used[23]? = _; rw [hgu3, hgu2])
            (by rw [har5]; exact hcref_lt0)
            (by rw [hszo]; have := hcb0.1; have := hal_2bd0; unfold dimacsBound at *; omega)
            (by rw [hal5, har5]; exact href0) (by rw [har5]; exact hgarb0)
            (by
              apply Option.some.inj
              dsimp only [hdr0]
              rw [← List.getElem?_eq_getElem hcref_lt0,
                ← List.getElem?_eq_getElem (by rw [har30]; exact hcref_lt0), har30])
            (by rw [har5]; exact hszo) holen3
            (by rw [har5]; exact hlt_sz) (by rw [hmv5]; exact holen_mv)
            (by rw [show h5.cur_vars = h3.cur_vars from rfl]; exact hperm_p.1)
            hperm_p.2.1 hperm_p.2.2 hQ_noext hm5
        · intro Js hJs
          refine viv_commit_opt_backtrack_wp hBt hb1 hlen1 hcw1 holen3 holen_mv hm1_m ?_
          intro h2 vs2 m2 hcfg12 hb2 hlen2 hcw2 hfd12 hcl12 hdm2 hcv2 hal2 hfr2 hpr2 hfl2
            htl2 hmcl2 hext2 hoom2 hdw2 _ har2 hws2 hgu2 hun2 hm2
          have hdw02 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2 := fun hdw =>
            hdw2 (viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho)
              rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩))
          exact hJs m2 ⟨h2, vs2, FullHdr.CfgEq.trans hcfg01 hcfg12, hb2, hlen2, hcw2,
            fun hfd => hfd12 (viv_frameDecOk_congr hfd (Nat.le_refl _) rfl rfl rfl rfl rfl),
            hcl12, hdm2, hcv2, hal2, hfr2, hpr2, hfl2, htl2, hmcl2, hext2, hoom2, hdw02, har2,
            hws2, hgu2, hun2, hm2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
