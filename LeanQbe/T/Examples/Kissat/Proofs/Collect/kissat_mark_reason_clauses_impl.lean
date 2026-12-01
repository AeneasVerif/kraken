/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_mark_reason_clauses_impl`
(`Proofs.Collect.kissat_mark_reason_clauses_impl`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

private theorem mark_loop_step_ar {set_flag : Bool} {cv alen : Nat}
    {trl lvl rsns ar0 : List (BitVec 32)} {i0 i : Nat} (hi0 : i0 ≤ i)
    (hi_trl : i < trl.length) :
    let arL := markReasonsLoop set_flag cv alen trl lvl rsns (i - i0) i0 ar0
    let v := (trl[i] >>> 1#32).toNat
    let r := rsns[v]?.getD 0xFFFFFFFF#32
    markReasonsLoop set_flag cv alen trl lvl rsns ((i + 1) - i0) i0 ar0 =
      if v < cv ∧ 0 < (lvl[v]?.getD 0#32).toNat then
        if r.toNat < 0x80000000 ∧ r.toNat + 3 ≤ alen then
          let w := arL[r.toNat]?.getD 0#32
          arL.set r.toNat (if set_flag then w ||| 0x00200000#32 else w &&& ~~~0x00200000#32)
        else arL
      else arL := by
  intro arL v r
  have hdiff : i + 1 - i0 = (i - i0) + 1 := by omega
  rw [hdiff, markReasonsLoop_snoc]
  have hidx : i0 + (i - i0) = i := by omega
  rw [hidx, List.getElem?_eq_getElem hi_trl, Option.getD_some]
  unfold markReasonOne
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

public theorem kissat_mark_reason_clauses_impl_wp (Γ : Env) :
    ∀ xs m Q X, markReasonsSpec xs m Q X →
      Func.wp Γ kissat_mark_reason_clauses_impl_body xs m Q X := by
  rintro ⟨hp, set_flag, ⟨⟩⟩ m Q X ⟨h, trl, lvl, rsns, ftrl, ar, R, hpre, hm, hQ⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcl0 : h.cur_level = 0#64 := by assumption
        have heff : markReasonsEff set_flag h trl lvl rsns ftrl ar = ar := by
          simp [markReasonsEff, hcl0]
        rw [heff]
        exact hm
    · ftactic =>
        have hcl_ne : h.cur_level ≠ 0#64 := by assumption
        obtain ⟨hf1_lt, hf_bd, hi0_le, hte_trl, htrl_bd, hcv_lvl, hlvl_bd,
          hcv_rsn, hrsn_bd, hal_ar, har_bd⟩ := hpre hcl_ne
        let i0 := (ftrl[1]?.getD 0#32).toNat
        have hte_bd : h.trail_end.toNat < 2 ^ 29 := by
          unfold dimacsBound at htrl_bd; omega
        have hal_bd : h.arena_len.toNat < 2 ^ 29 := by
          unfold dimacsBound at har_bd; omega
        have hftrl1 : ftrl[1] = ftrl[1]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem hf1_lt, Option.getD_some]
        sym =>
          fsteps_nogrp
          ftactic =>
            let Inv : Nat → Mem 64 → Prop := fun i mL =>
              i0 ≤ i ∧ i ≤ h.trail_end.toNat ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆ array (t := i32) h.level lvl ⋆
                array (t := i32) h.reason rsns ⋆ array (t := i32) h.frame_trail ftrl ⋆
                array (t := i32) h.arena
                  (markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat trl lvl rsns
                    (i - i0) i0 ar) ⋆ R) mL
            refine wp_while_state1 (fun i => BitVec.ofNat 64 i)
              (fun i => h.trail_end.toNat - i) Inv ?_ ?_
            · intro J hJ
              sym =>
                fsteps
                ftactic =>
                  have hstart : BitVec.setWidth 64 ftrl[1] = BitVec.ofNat 64 i0 := by grind
                  rw [hstart]
                  refine hJ i0 m ⟨Nat.le_refl _, hi0_le, ?_⟩
                  simpa [Nat.sub_self, markReasonsLoop] using hm
            · intro J i mL ⟨hi0_i, hi_le, hmL⟩ ih
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_lt : i < h.trail_end.toNat := by grind
                    have hi_trl : i < trl.length := by omega
                    let arL := markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                      trl lvl rsns (i - i0) i0 ar
                    have harL_len : arL.length = ar.length :=
                      markReasonsLoop_length _ _ _ _ _ _ _ _ _
                    have hmL_ar : (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆
                        array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                        array (t := i32) h.frame_trail ftrl ⋆
                        array (t := i32) h.arena arL ⋆ R) mL := hmL
                    clear hmL
                    let v32 := trl[i] >>> 1#32
                    have hv_ush : (trl[i] >>> 1#32).toNat = v32.toNat := rfl
                    have hstep := mark_loop_step_ar (set_flag := set_flag)
                      (cv := h.cur_vars.toNat) (alen := h.arena_len.toNat)
                      (trl := trl) (lvl := lvl) (rsns := rsns) (ar0 := ar) hi0_i hi_trl
                    refine wp_join0
                      (fun mJ =>
                        (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆
                          array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
                          array (t := i32) h.frame_trail ftrl ⋆
                          array (t := i32) h.arena
                            (markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                              trl lvl rsns (i + 1 - i0) i0 ar) ⋆ R) mJ)
                      ?_ ?_
                    · intro J2 mJ hmJ
                      have hinc : (BitVec.ofNat 64 i).toNat + (1 : BitVec 64).toNat = i + 1 := by
                        grind
                      sym =>
                        fsteps
                        · ftactic => bv_omega
                        · ftactic =>
                            rw [hinc]
                            exact ⟨by omega, by omega, hmJ⟩
                    · intro J2 hJ2
                      sym =>
                        fsteps
                        · ftactic =>
                            have hv_lt : v32.toNat < h.cur_vars.toNat := by grind
                            have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat := by grind
                            have hr_lt : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 :=
                              by grind
                            have hr3 : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤
                                h.arena_len.toNat := by grind
                            have hsf : set_flag = true := by assumption
                            have hv_rs : v32.toNat < rsns.length := by omega
                            have hr_a : rsns[v32.toNat].toNat < arL.length := by
                              rw [List.getElem?_eq_getElem hv_rs, Option.getD_some] at hr3
                              rw [markReasonsLoop_length]; omega
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar =
                                arL.set (rsns[v32.toNat]).toNat
                                  (arL[(rsns[v32.toNat]).toNat] ||| 0x00200000#32) := by
                              rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩, ite_eq_left ⟨hr_lt, hr3⟩]
                              simp only [hv_ush, List.getElem?_eq_getElem hv_rs, Option.getD_some]
                              rw [ite_eq_left hsf, List.getElem?_eq_getElem hr_a, Option.getD_some]
                            rename_i pk hpk _ hmem
                            have hpk' : pk = markReasonsLoop set_flag h.cur_vars.toNat
                                h.arena_len.toNat trl lvl rsns (i + 1 - i0) i0 ar := by
                              rw [hpk, har'_eq]; grind
                            rw [hpk'] at hmem
                            framecalc
                        · ftactic =>
                            have hv_lt : v32.toNat < h.cur_vars.toNat := by grind
                            have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat := by grind
                            have hr_lt : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 :=
                              by grind
                            have hr3 : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤
                                h.arena_len.toNat := by grind
                            have hsf : set_flag = false := by assumption
                            have hv_rs : v32.toNat < rsns.length := by omega
                            have hr_a : rsns[v32.toNat].toNat < arL.length := by
                              rw [List.getElem?_eq_getElem hv_rs, Option.getD_some] at hr3
                              rw [markReasonsLoop_length]; omega
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar =
                                arL.set (rsns[v32.toNat]).toNat
                                  (arL[(rsns[v32.toNat]).toNat] &&& ~~~0x00200000#32) := by
                              rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩, ite_eq_left ⟨hr_lt, hr3⟩]
                              simp only [hv_ush, List.getElem?_eq_getElem hv_rs, Option.getD_some]
                              rw [ite_eq_right (by rw [hsf]; decide),
                                List.getElem?_eq_getElem hr_a, Option.getD_some]
                            rename_i pk hpk _ hmem
                            have hpk' : pk = markReasonsLoop set_flag h.cur_vars.toNat
                                h.arena_len.toNat trl lvl rsns (i + 1 - i0) i0 ar := by
                              rw [hpk, har'_eq]; grind
                            rw [hpk'] at hmem
                            framecalc
                        · ftactic =>
                            have hv_lt : v32.toNat < h.cur_vars.toNat := by grind
                            have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat := by grind
                            have hr_lt : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 :=
                              by grind
                            have hnr3 : ¬ ((rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤
                                h.arena_len.toNat) := by grind
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar = arL := by
                              rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩,
                                ite_eq_right (fun hcnd => hnr3 hcnd.2)]
                            rw [har'_eq]; framecalc
                        · ftactic =>
                            have hv_lt : v32.toNat < h.cur_vars.toNat := by grind
                            have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat := by grind
                            have hnr :
                                ¬ ((rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000) := by
                              grind
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar = arL := by
                              rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩,
                                ite_eq_right (fun hcnd => hnr hcnd.1)]
                            rw [har'_eq]; framecalc
                        · ftactic =>
                            have hnl : ¬ (0 < (lvl[v32.toNat]?.getD 0#32).toNat) := by grind
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar = arL := by
                              rw [hstep, ite_eq_right (fun hcnd => hnl hcnd.2)]
                            rw [har'_eq]; framecalc
                        · ftactic =>
                            have hnv : ¬ (v32.toNat < h.cur_vars.toNat) := by grind
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar = arL := by
                              rw [hstep, ite_eq_right (fun hcnd => hnv hcnd.1)]
                            rw [har'_eq]; framecalc
                · ftactic =>
                    have hi_eq : i = h.trail_end.toNat := by grind
                    have heff :
                        markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                          trl lvl rsns (i - i0) i0 ar =
                        markReasonsEff set_flag h trl lvl rsns ftrl ar := by
                      simp only [markReasonsEff, beq_iff_eq, hcl_ne, ↓reduceIte, hi_eq, i0]
                    sym =>
                      fsteps
                      ftactic =>
                        rw [← heff]
                        exact hmL

end LeanQbe.T.Examples.Kissat.Proofs.Collect
