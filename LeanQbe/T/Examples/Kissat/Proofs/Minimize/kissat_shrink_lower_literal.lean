/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_shrink_lower_literal
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_literal
public import LeanQbe.T.Examples.Kissat.Spec.Minimize.kissat_minimize_mark
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.MinDfsHelpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `kissat_shrink_lower_literal` FrameCalc WP Soundness (`Proofs.Minimize`)

Proves `Func.wp Γ kissat_shrink_lower_literal_body args m Q X` against
`Spec.Minimize.kissatShrinkLowerLiteralSpec`, consuming `kissatMinimizeMarkSpec` and
`kissatMinimizeLiteralSpec`.
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Src.Minimize

private theorem shrink_lower_mark_post {h : FullHdr}
    {mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {vals : List (BitVec 8)} {sstk : List (BitVec 32)}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns sstk wsort0 ar trl vals)
    (hsi : d.Inv h mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    {ov : Nat} (hov_lt : ov < h.cur_vars.toNat) (tag : BitVec 8)
    (htag : tag = 2#8 ∨ tag = 4#8)
    (hno8_d : (d.mrk[ov]?.getD 0#8 &&& 8#8) = 0#8)
    (hmin_f :
      let h1 := d.hdr h
      let h' := minMarkHdr h1 d.mrk ov tag
      let mrk' := minMarkMrk h1 d.mrk ov tag
      let mclr' := minMarkMclr h1 d.mrk d.min_clr ov tag
      MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
        h'.min_clr_len.toNat h'.min_clr_full mrk' mclr' trl lvl rsns ar keepSet) :
    let h1 := d.hdr h
    let h' := minMarkHdr h1 d.mrk ov tag
    let mrk' := minMarkMrk h1 d.mrk ov tag
    let mclr' := minMarkMclr h1 d.mrk d.min_clr ov tag
    MinMarkPost h mrk0 mrk' mclr0 mclr' wsort0 d.wsort trl lvl rsns ar
      h'.min_clr_len h'.min_clr_full keepSet := by
  intro h1 h' mrk' mclr'
  have hmrk_len : h1.cur_vars.toNat ≤ d.mrk.length := by
    change h.cur_vars.toNat ≤ d.mrk.length
    rw [hsi.mrk_len]; exact Nat.le_trans hb.cv_le hb.mrk_len
  have hstep := minMarkStep_bit8_mono2 (h := h1) hmrk_len hov_lt htag hno8_d
  have hmrk_f : mrk'.length = mrk0.length := by
    rw [minMarkMrk_length, hsi.mrk_len]
  have hmclr_f : mclr'.length = mclr0.length := by
    rw [minMarkMclr_length, hsi.mclr_len]
  have hmcl_f : h'.min_clr_len.toNat ≤ h.max_vars.toNat :=
    minMarkHdr_min_clr_len_le (h := h1) hsi.mcl_le hb.cv_le d.mrk ov tag
  refine ⟨hmrk_f, hmclr_f, hsi.wsort_len, hmcl_f, fun w hw => ?_, fun w hw h2w => ?_,
    fun w hw => ?_, hmin_f⟩
  · exact (minMarkStep_mrk_above (h := h1) hov_lt tag w hw).trans (hsi.mrk_hi_pres w hw)
  · exact hstep.2 w hw (hsi.bit2_mono w hw h2w)
  · exact (hstep.1 w hw).trans (hsi.bit8_pres w hw)

public theorem kissat_shrink_lower_literal_wp (Γ : Env)
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec) :
    ∀ args m Q X, kissatShrinkLowerLiteralSpec args m Q X →
      Func.wp Γ kissat_shrink_lower_literal_body args m Q X := by
  rintro ⟨hp, ot, ov, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vals, mrk, mclr, lvl, rsns, sstk, wsort, ar, trl, keepSet, R,
      hov_eq, hpre, hm, hQ⟩
  have hb := hpre.bounds
  have htr := hpre.trail_inv
  have hmv := hb.mv_lt
  have hcv := hb.cv_le
  have hov_lt : ov.toNat < h.cur_vars.toNat := by
    have := hpre.lit_lt; omega
  have hov_mrk : (ov.setWidth 64).toNat < mrk.length := by
    have := hb.mrk_len; bv_omega
  have hno8_ov : (mrk[ov.toNat]?.getD 0#8 &&& 8#8) = 0#8 :=
    hpre.no_bit8 ov.toNat hov_lt (by rw [hov_eq]; exact Nat.le_refl _)
  have hsi_init : (DfsScratch.ofHdr h mrk wsort mclr).Inv h mrk mclr wsort trl lvl rsns ar
      keepSet :=
    dfsScratch_inv_init hb.mcl_le hpre.min_inv
  unfold Func.wp kissat_shrink_lower_literal_body
  dsimp only [kissat_shrink_lower_literal_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h2_nz : (mrk[ov.toNat]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
          rw [List.getElem?_eq_getElem (by have := hb.mrk_len; omega), Option.getD_some]
          intro heq
          have hz := (bv8_and_zext32_zero_iff mrk[(ov.setWidth 64).toNat] 2#8).mpr (by
            have hidx : (ov.setWidth 64).toNat = ov.toNat := by bv_omega
            simpa only [hidx] using heq)
          have hnz : (mrk[(ov.setWidth 64).toNat].setWidth 32 &&&
              (BitVec.setWidth 8 2#32).setWidth 32) ≠
              (BitVec.setWidth 8 0#32).setWidth 32 := by assumption
          exact hnz hz
        exact hQ true mrk mclr wsort h.min_clr_len h.min_clr_full h.search_ticks m
          (by simpa only [DfsScratch.ofHdr] using hsi_init) (fun _ => h2_nz) hm
    · ftactic =>
        let FailPost : Tup Val [] → Mem 64 → Prop := fun () m_d =>
          ∃ d : DfsScratch,
            d.Inv h mrk mclr wsort trl lvl rsns ar keepSet ∧
            DfsMem hp h d rsns lvl ar sstk R m_d
        refine wp_join_group (ts := []) FailPost ?_ ?_
        · rintro _ ⟨⟩ m_d ⟨d, hsi_d, hm_d⟩
          rw [Blocks.get_here]
          have hno8_d : (d.mrk[ov.toNat]?.getD 0#8 &&& 8#8) = 0#8 := by
            rwa [hsi_d.bit8_pres ov.toNat hov_lt]
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; apply hMm
              refine dfs_minMarkSpec_zero_inv hb hsi_d hm_d ((4 : BitVec 32).setWidth 8)
                fun m_f hm_f => ?_
              have h4 : ((4 : BitVec 32).setWidth 8 : BitVec 8) = 4#8 := rfl
              rw [h4] at hm_f
              let h' := minMarkHdr (d.hdr h) d.mrk ov.toNat 4#8
              let d' : DfsScratch :=
                { d with
                  mrk := minMarkMrk (d.hdr h) d.mrk ov.toNat 4#8
                  min_clr := minMarkMclr (d.hdr h) d.mrk d.min_clr ov.toNat 4#8
                  mcl := h'.min_clr_len
                  mcf := h'.min_clr_full }
              have hcv32 : (d.hdr h).cur_vars.toNat < 2 ^ 32 := by
                change h.cur_vars.toNat < 2 ^ 32; have := hb.cv_le; have := hb.mv_lt; omega
              have hmrk_len : (d.hdr h).cur_vars.toNat ≤ d.mrk.length := by
                change h.cur_vars.toNat ≤ d.mrk.length
                rw [hsi_d.mrk_len]; exact Nat.le_trans hb.cv_le hb.mrk_len
              have hmclr_len : (d.hdr h).cur_vars.toNat ≤ d.min_clr.length := by
                change h.cur_vars.toNat ≤ d.min_clr.length
                rw [hsi_d.mclr_len]; exact Nat.le_trans hb.cv_le hb.mclr_len
              have htr_u : MinTrailInv F_cur (d.hdr h) vals lvl rsns trl ar :=
                ⟨htr.arena, htr.cur_level_le, htr.trail_lits_lt, htr.trail_vars_nodup,
                 htr.vals_false_iff, htr.lvl_le, htr.level0_sound, htr.reason_inv_below⟩
              have hmin_f := minMarkInv_step_poison hcv32 hmrk_len hmclr_len
                htr_u hsi_d.min_inv hov_lt hno8_d
              have hpost_f := shrink_lower_mark_post hb hsi_d hov_lt 4#8 (Or.inr rfl) hno8_d
                hmin_f
              sym =>
                fsteps
                ftactic =>
                  refine hQ false d'.mrk d'.min_clr d'.wsort d'.mcl d'.mcf d'.ticks m_f
                    hpost_f (fun hc => by cases hc) ?_
                  dsimp only [DfsMem, DfsScratch.hdr, minDfsHdrUpd, Arg.val] at hm_f
                  exact hm_f
        · rintro Jfail hJfail
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact ⟨DfsScratch.ofHdr h mrk wsort mclr, hsi_init, hm⟩
            · ftactic =>
                apply wp_call_of_spec; apply hDfs
                refine ⟨F_cur, h, vals, mrk, mclr, lvl, rsns, sstk, wsort, ar, trl, keepSet, R,
                  hpre, hm, fun ok_d mrk_d mclr_d wsort_d mcl_d mcf_d ticks_d m_d
                    hpost_d hok_d hm_d => ?_⟩
                let d : DfsScratch := ⟨mrk_d, wsort_d, mclr_d, mcl_d, mcf_d, ticks_d⟩
                have hsi_d : d.Inv h mrk mclr wsort trl lvl rsns ar keepSet := hpost_d
                have hm_d' : DfsMem hp h d rsns lvl ar sstk R m_d := hm_d
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hok_true : ok_d = true := by assumption
                      have hno8_d : (d.mrk[ov.toNat]?.getD 0#8 &&& 8#8) = 0#8 := by
                        rwa [hsi_d.bit8_pres ov.toNat hov_lt]
                      apply wp_call_of_spec; apply hMm
                      refine dfs_minMarkSpec_zero_inv hb hsi_d hm_d'
                        ((2 : BitVec 32).setWidth 8) fun m_f hm_f => ?_
                      have h2 : ((2 : BitVec 32).setWidth 8 : BitVec 8) = 2#8 := rfl
                      rw [h2] at hm_f
                      let h' := minMarkHdr (d.hdr h) d.mrk ov.toNat 2#8
                      let d' : DfsScratch :=
                        { d with
                          mrk := minMarkMrk (d.hdr h) d.mrk ov.toNat 2#8
                          min_clr := minMarkMclr (d.hdr h) d.mrk d.min_clr ov.toNat 2#8
                          mcl := h'.min_clr_len
                          mcf := h'.min_clr_full }
                      have hmin_f :
                          MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat
                            h.arena_len.toNat h'.min_clr_len.toNat h'.min_clr_full
                            d'.mrk d'.min_clr trl lvl rsns ar keepSet := by
                        dsimp only [Arg.val] at hok_d
                        rw [← hov_eq] at hok_d
                        exact (hok_d hok_true).2
                      have hpost_f := shrink_lower_mark_post hb hsi_d hov_lt 2#8 (Or.inl rfl)
                        hno8_d hmin_f
                      have h2_ov : (d'.mrk[ov.toNat]?.getD 0#8 &&& 2#8) ≠ 0#8 := by
                        dsimp only [d', minMarkMrk]; split
                        · rename_i hc; exact hc.resolve_left (Nat.not_le.mpr hov_lt)
                        · rw [List.getElem?_set_self (by
                            rw [hsi_d.mrk_len]; have := hb.mrk_len; omega), Option.getD_some]
                          exact bv8_and2_of_or2 _
                      sym =>
                        fsteps
                        ftactic =>
                          refine hQ true d'.mrk d'.min_clr d'.wsort d'.mcl d'.mcf d'.ticks m_f
                            hpost_f (fun _ => h2_ov) ?_
                          dsimp only [DfsMem, DfsScratch.hdr, minDfsHdrUpd, Arg.val] at hm_f
                          exact hm_f
                  · ftactic =>
                      exact ⟨d, hsi_d, hm_d'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
