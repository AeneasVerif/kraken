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
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

private theorem trl_shr1_eq {trl : List (BitVec 32)} {i j : Nat}
    {hi : i < trl.length} {hj : j < trl.length} (hij : j = i) :
    (trl[j]'hj >>> 1).toNat = (trl[i]'hi >>> 1#32).toNat := by
  subst hij; rfl

private theorem list_getElem_bv32_eq {l : List (BitVec 32)} {a b : Nat}
    {ha : a < l.length} {hb : b < l.length} (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

private theorem set_op_congr {arL : List (BitVec 32)} (f : BitVec 32 → BitVec 32)
    {r1 r2 : Nat} {hr1 : r1 < arL.length} {hr2 : r2 < arL.length} (h : r1 = r2) :
    arL.set r1 (f (arL[r1]'hr1)) = arL.set r2 (f (arL[r2]'hr2)) := by
  subst h; rfl

private theorem mk_hv {v : Nat} (hv_mod : v % 2 ^ 64 = v) {cv idx : Nat}
    (h1 : idx % 2 ^ 64 < cv) (hidx : idx = v) : v < cv := by
  subst hidx; exact hv_mod ▸ h1

private theorem mk_hnv {v : Nat} (hv_mod : v % 2 ^ 64 = v) {cv idx : Nat}
    (h1 : ¬ (idx % 2 ^ 64 < cv)) (hidx : idx = v) : ¬ (v < cv) := by
  subst hidx; exact hv_mod ▸ h1

private theorem mk_hl {v : Nat} {lvl : List (BitVec 32)} {idx : Nat} {hlt : idx < lvl.length}
    (h1 : BitVec.toNat (0#32) < (lvl[idx]'hlt).toNat) (hidx : idx = v) :
    0 < (lvl[v]?.getD 0#32).toNat := by
  subst hidx; rw [List.getElem?_eq_getElem hlt, Option.getD_some]; exact h1

private theorem mk_hnl {v : Nat} {lvl : List (BitVec 32)} {idx : Nat} {hlt : idx < lvl.length}
    (h1 : ¬ (BitVec.toNat (0#32) < (lvl[idx]'hlt).toNat)) (hidx : idx = v) :
    ¬ (0 < (lvl[v]?.getD 0#32).toNat) := by
  subst hidx; rw [List.getElem?_eq_getElem hlt, Option.getD_some]; exact h1

private theorem mk_hr {v : Nat} {rsns : List (BitVec 32)} {idx : Nat} {hlt : idx < rsns.length}
    (h1 : (rsns[idx]'hlt) < 2147483648#32) (hidx : idx = v) :
    (rsns[v]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 := by
  subst hidx; rw [List.getElem?_eq_getElem hlt, Option.getD_some]; bv_omega

private theorem mk_hnr {v : Nat} {rsns : List (BitVec 32)} {idx : Nat} {hlt : idx < rsns.length}
    (h1 : ¬ ((rsns[idx]'hlt) < 2147483648#32)) (hidx : idx = v) :
    ¬ ((rsns[v]?.getD 0xFFFFFFFF#32).toNat < 0x80000000) := by
  subst hidx; rw [List.getElem?_eq_getElem hlt, Option.getD_some]; bv_omega

private theorem mk_hr3 {v alen : Nat} {rsns : List (BitVec 32)} {idx : Nat}
    {hlt : idx < rsns.length}
    (hal_bd : alen < 2 ^ 29)
    (h1 : ((rsns[idx]'hlt).toNat + BitVec.toNat (3#64)) % 2 ^ 64 ≤ alen)
    (hr_lt : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < 0x80000000) (hidx : idx = v) :
    (rsns[v]?.getD 0xFFFFFFFF#32).toNat + 3 ≤ alen := by
  subst hidx; rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hr_lt ⊢
  have h1' : ((rsns[idx]'hlt).toNat + 3) % 2 ^ 64 ≤ alen := h1
  bv_omega

private theorem mk_hnr3 {v alen : Nat} {rsns : List (BitVec 32)} {idx : Nat}
    {hlt : idx < rsns.length}
    (h1 : ¬ (((rsns[idx]'hlt).toNat + BitVec.toNat (3#64)) % 2 ^ 64 ≤ alen))
    (hr_lt : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < 0x80000000) (hidx : idx = v) :
    ¬ ((rsns[v]?.getD 0xFFFFFFFF#32).toNat + 3 ≤ alen) := by
  subst hidx; rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hr_lt ⊢
  have h1' : ¬ (((rsns[idx]'hlt).toNat + 3) % 2 ^ 64 ≤ alen) := h1
  bv_omega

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
                  have hstart : BitVec.setWidth 64 ftrl[1] = BitVec.ofNat 64 i0 := by
                    rw [hftrl1]
                    bv_omega
                  rw [hstart]
                  refine hJ i0 m ⟨Nat.le_refl _, hi0_le, ?_⟩
                  simpa [Nat.sub_self, markReasonsLoop] using hm
            · intro J i mL ⟨hi0_i, hi_le, hmL⟩ ih
              dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_lt : i < h.trail_end.toNat := by
                      have hlt : BitVec.ofNat 64 i < h.trail_end := by assumption
                      bv_omega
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
                        bv_omega
                      sym =>
                        fsteps
                        · ftactic => bv_omega
                        · ftactic =>
                            rw [hinc]
                            exact ⟨by omega, by omega, hmJ⟩
                    · intro J2 hJ2
                      have hv_mod : v32.toNat % 2 ^ 64 = v32.toNat :=
                        Nat.mod_eq_of_lt (Nat.lt_trans v32.isLt (by decide))
                      sym =>
                        fsteps
                        · ftactic =>
                            have hv_lt : v32.toNat < h.cur_vars.toNat :=
                              mk_hv hv_mod (by assumption) (trl_shr1_eq (by omega))
                            have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat :=
                              mk_hl (by assumption) (trl_shr1_eq (by omega))
                            have hr_lt : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 :=
                              mk_hr (by assumption) (trl_shr1_eq (by omega))
                            have hr3 : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤
                                h.arena_len.toNat :=
                              mk_hr3 hal_bd (by assumption) hr_lt (trl_shr1_eq (by omega))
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
                              rw [hpk, har'_eq]
                              exact set_op_congr (· ||| 0x00200000#32)
                                (congrArg BitVec.toNat
                                  (list_getElem_bv32_eq (l := rsns) (b := v32.toNat)
                                    (trl_shr1_eq (by bv_omega))))
                            rw [hpk'] at hmem
                            framecalc
                        · ftactic =>
                            have hv_lt : v32.toNat < h.cur_vars.toNat :=
                              mk_hv hv_mod (by assumption) (trl_shr1_eq (by omega))
                            have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat :=
                              mk_hl (by assumption) (trl_shr1_eq (by omega))
                            have hr_lt : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 :=
                              mk_hr (by assumption) (trl_shr1_eq (by omega))
                            have hr3 : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤
                                h.arena_len.toNat :=
                              mk_hr3 hal_bd (by assumption) hr_lt (trl_shr1_eq (by omega))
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
                              rw [hpk, har'_eq]
                              exact set_op_congr (· &&& ~~~0x00200000#32)
                                (congrArg BitVec.toNat
                                  (list_getElem_bv32_eq (l := rsns) (b := v32.toNat)
                                    (trl_shr1_eq (by bv_omega))))
                            rw [hpk'] at hmem
                            framecalc
                        · ftactic =>
                            have hv_lt : v32.toNat < h.cur_vars.toNat :=
                              mk_hv hv_mod (by assumption) (trl_shr1_eq (by omega))
                            have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat :=
                              mk_hl (by assumption) (trl_shr1_eq (by omega))
                            have hr_lt : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 :=
                              mk_hr (by assumption) (trl_shr1_eq (by omega))
                            have hnr3 : ¬ ((rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤
                                h.arena_len.toNat) :=
                              mk_hnr3 (by assumption) hr_lt (trl_shr1_eq (by omega))
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar = arL := by
                              rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩,
                                ite_eq_right (fun hcnd => hnr3 hcnd.2)]
                            rw [har'_eq]; framecalc
                        · ftactic =>
                            have hv_lt : v32.toNat < h.cur_vars.toNat :=
                              mk_hv hv_mod (by assumption) (trl_shr1_eq (by omega))
                            have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat :=
                              mk_hl (by assumption) (trl_shr1_eq (by omega))
                            have hnr :
                                ¬ ((rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000) :=
                              mk_hnr (by assumption) (trl_shr1_eq (by omega))
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar = arL := by
                              rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩,
                                ite_eq_right (fun hcnd => hnr hcnd.1)]
                            rw [har'_eq]; framecalc
                        · ftactic =>
                            have hnl : ¬ (0 < (lvl[v32.toNat]?.getD 0#32).toNat) :=
                              mk_hnl (by assumption) (trl_shr1_eq (by omega))
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar = arL := by
                              rw [hstep, ite_eq_right (fun hcnd => hnl hcnd.2)]
                            rw [har'_eq]; framecalc
                        · ftactic =>
                            have hnv : ¬ (v32.toNat < h.cur_vars.toNat) :=
                              mk_hnv hv_mod (by assumption) (trl_shr1_eq (by omega))
                            have har'_eq :
                                markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                                  trl lvl rsns (i + 1 - i0) i0 ar = arL := by
                              rw [hstep, ite_eq_right (fun hcnd => hnv hcnd.1)]
                            rw [har'_eq]; framecalc
                · ftactic =>
                    have hi_eq : i = h.trail_end.toNat := by
                      have hnl : ¬ (BitVec.ofNat 64 i < h.trail_end) := by assumption
                      bv_omega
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
