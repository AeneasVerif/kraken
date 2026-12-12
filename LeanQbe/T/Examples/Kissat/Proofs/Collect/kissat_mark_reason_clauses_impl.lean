/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_mark_reason_clauses_impl`
(`Proofs.Collect.kissat_mark_reason_clauses_impl`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

private def MarkRsnFrame (h : FullHdr) (hp : BitVec 64) (trl ftrl : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆ array (t := i32) h.frame_trail ftrl ⋆ R

private theorem markRsn_box {h : FullHdr} {hp : BitVec 64}
    {trl lvl rsns ftrl arL : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.frame_trail ftrl ⋆
      array (t := i32) h.arena arL ⋆ R) m) :
    (array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.arena arL ⋆ MarkRsnFrame h hp trl ftrl R) m := by
  unfold MarkRsnFrame; framecalc using hm

private theorem markRsn_unbox {h : FullHdr} {hp : BitVec 64}
    {trl lvl rsns ftrl arL : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.arena arL ⋆ MarkRsnFrame h hp trl ftrl R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.trail trl ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.frame_trail ftrl ⋆
      array (t := i32) h.arena arL ⋆ R) m := by
  unfold MarkRsnFrame at hm; framecalc using hm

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

private c0_subexpr! markRsnStepSub from kissat_mark_reason_clauses_impl_body at
  [to_jnz, jnzF, to_group, body 0, to_jnz, jnzT, to_group]

private theorem mark_v32_m4 (x : BitVec 32) :
    (BitVec.setWidth 64 x * 4#64).toNat / 4 = x.toNat := by
  rw [bv64_mul4_div4 (by rw [bv32_zext64_toNat]; have := x.isLt; pruned_omega), bv32_zext64_toNat]

private theorem mark_v32_mod64 (x : BitVec 32) :
    x.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x.toNat := by
  have := x.isLt; pruned_omega

private theorem mark_rsn_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {set_flag : Bool} {h : FullHdr} {trl lvl rsns ar : List (BitVec 32)}
    {R_f : Mem 64 → Prop} {J : Cont [i64]} {i0 i : Nat} {v32 : BitVec 32} {mL : Mem 64}
    (hte_trl : h.trail_end.toNat ≤ trl.length)
    (hcv_lvl : h.cur_vars.toNat ≤ lvl.length)
    (hcv_rsn : h.cur_vars.toNat ≤ rsns.length)
    (hal_ar : h.arena_len.toNat ≤ ar.length)
    (hi0_i : i0 ≤ i) (hi_lt : i < h.trail_end.toNat)
    (hv_eq : v32 = (trl[i]'(Nat.lt_of_lt_of_le hi_lt hte_trl)) >>> 1#32)
    (hm_box : (array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.arena
        (markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat trl lvl rsns (i - i0) i0 ar) ⋆
      R_f) mL)
    (hNext : ∀ mJ,
      (array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
        array (t := i32) h.arena
          (markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
            trl lvl rsns (i + 1 - i0) i0 ar) ⋆ R_f) mJ →
      J (BitVec.ofNat 64 (i + 1), ()) mJ) :
    wp Γ Q X (markRsnStepSub set_flag h.level h.reason h.arena
      h.cur_vars h.arena_len (J, ()) (BitVec.ofNat 64 i) v32) mL := by
  have hi_trl : i < trl.length := Nat.lt_of_lt_of_le hi_lt hte_trl
  let arL := markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
    trl lvl rsns (i - i0) i0 ar
  have harL_len : arL.length = ar.length := markReasonsLoop_length _ _ _ _ _ _ _ _ _
  change (array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
    array (t := i32) h.arena arL ⋆ R_f) mL at hm_box
  have hv_ush : (trl[i] >>> 1#32).toNat = v32.toNat := by rw [hv_eq]
  have hstep := mark_loop_step_ar (set_flag := set_flag)
    (cv := h.cur_vars.toNat) (alen := h.arena_len.toNat)
    (trl := trl) (lvl := lvl) (rsns := rsns) (ar0 := ar) hi0_i hi_trl
  dsimp only at hstep
  simp only [hv_ush] at hstep
  refine wp_join0
    (fun mJ =>
      (array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
        array (t := i32) h.arena
          (markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
            trl lvl rsns (i + 1 - i0) i0 ar) ⋆ R_f) mJ)
    ?_ ?_
  · intro J2 mJ hmJ
    have hinc : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) :=
      (BitVec.ofNat_add (n := 64) i 1).symm
    sym =>
      fsteps
      ftactic =>
        change J (BitVec.ofNat 64 i + 1, ()) mJ
        rw [hinc]; exact hNext mJ hmJ
  · intro J2 hJ2
    have hv_m4 := mark_v32_m4 v32
    have hv_mod := mark_v32_mod64 v32
    sym =>
      fsteps
      · ftactic =>
          have hv_lt : v32.toNat < h.cur_vars.toNat := by bv_arith
          have hv_lv : v32.toNat < lvl.length := Nat.lt_of_lt_of_le hv_lt hcv_lvl
          have hv_rs : v32.toNat < rsns.length := Nat.lt_of_lt_of_le hv_lt hcv_rsn
          simp only [hv_m4, hv_mod] at *
          have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat := by
            rw [List.getElem?_eq_getElem hv_lv, Option.getD_some]; bv_arith
          have hr_lt : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 := by
            rw [List.getElem?_eq_getElem hv_rs, Option.getD_some]; bv_arith
          have hr3 : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤ h.arena_len.toNat := by
            rw [List.getElem?_eq_getElem hv_rs, Option.getD_some]
            have := (rsns[v32.toNat]'hv_rs).isLt; pruned_omega
          have hsf : set_flag = true := by assumption
          have hr_a : (rsns[v32.toNat]'hv_rs).toNat < arL.length := by
            rw [List.getElem?_eq_getElem hv_rs, Option.getD_some] at hr3
            rw [harL_len]; omega
          have hr_m4 := mark_v32_m4 (rsns[v32.toNat]'hv_rs)
          have hr_mod := mark_v32_mod64 (rsns[v32.toNat]'hv_rs)
          try simp only [hr_m4, hr_mod] at *
          have har'_eq :
              markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                trl lvl rsns (i + 1 - i0) i0 ar =
              arL.set (rsns[v32.toNat]'hv_rs).toNat
                (arL[(rsns[v32.toNat]'hv_rs).toNat]'hr_a ||| 0x00200000#32) := by
            rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩, ite_eq_left ⟨hr_lt, hr3⟩]
            simp only [List.getElem?_eq_getElem hv_rs, Option.getD_some]
            rw [ite_eq_left hsf, List.getElem?_eq_getElem hr_a, Option.getD_some]
          rw [har'_eq]; framecalc
      · ftactic =>
          have hv_lt : v32.toNat < h.cur_vars.toNat := by bv_arith
          have hv_lv : v32.toNat < lvl.length := Nat.lt_of_lt_of_le hv_lt hcv_lvl
          have hv_rs : v32.toNat < rsns.length := Nat.lt_of_lt_of_le hv_lt hcv_rsn
          simp only [hv_m4, hv_mod] at *
          have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat := by
            rw [List.getElem?_eq_getElem hv_lv, Option.getD_some]; bv_arith
          have hr_lt : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000 := by
            rw [List.getElem?_eq_getElem hv_rs, Option.getD_some]; bv_arith
          have hr3 : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤ h.arena_len.toNat := by
            rw [List.getElem?_eq_getElem hv_rs, Option.getD_some]
            have := (rsns[v32.toNat]'hv_rs).isLt; pruned_omega
          have hsf : set_flag = false := by assumption
          have hr_a : (rsns[v32.toNat]'hv_rs).toNat < arL.length := by
            rw [List.getElem?_eq_getElem hv_rs, Option.getD_some] at hr3
            rw [harL_len]; omega
          have hr_m4 := mark_v32_m4 (rsns[v32.toNat]'hv_rs)
          have hr_mod := mark_v32_mod64 (rsns[v32.toNat]'hv_rs)
          try simp only [hr_m4, hr_mod] at *
          have har'_eq :
              markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                trl lvl rsns (i + 1 - i0) i0 ar =
              arL.set (rsns[v32.toNat]'hv_rs).toNat
                (arL[(rsns[v32.toNat]'hv_rs).toNat]'hr_a &&& ~~~0x00200000#32) := by
            rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩, ite_eq_left ⟨hr_lt, hr3⟩]
            simp only [List.getElem?_eq_getElem hv_rs, Option.getD_some]
            rw [ite_eq_right (by rw [hsf]; decide),
              List.getElem?_eq_getElem hr_a, Option.getD_some]
          rw [har'_eq]; framecalc
      · ftactic =>
          have hv_lt : v32.toNat < h.cur_vars.toNat := by bv_arith
          have hv_lv : v32.toNat < lvl.length := Nat.lt_of_lt_of_le hv_lt hcv_lvl
          have hv_rs : v32.toNat < rsns.length := Nat.lt_of_lt_of_le hv_lt hcv_rsn
          simp only [hv_m4, hv_mod] at *
          have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat := by
            rw [List.getElem?_eq_getElem hv_lv, Option.getD_some]; bv_arith
          have hnr3 : ¬ ((rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat + 3 ≤
              h.arena_len.toNat) := by
            rw [List.getElem?_eq_getElem hv_rs, Option.getD_some]
            have := (rsns[v32.toNat]'hv_rs).isLt; pruned_omega
          have har'_eq :
              markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                trl lvl rsns (i + 1 - i0) i0 ar = arL := by
            rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩,
              ite_eq_right (fun hcnd => hnr3 hcnd.2)]
          rw [har'_eq]; framecalc
      · ftactic =>
          have hv_lt : v32.toNat < h.cur_vars.toNat := by bv_arith
          have hv_lv : v32.toNat < lvl.length := Nat.lt_of_lt_of_le hv_lt hcv_lvl
          have hv_rs : v32.toNat < rsns.length := Nat.lt_of_lt_of_le hv_lt hcv_rsn
          simp only [hv_m4, hv_mod] at *
          have hl_pos : 0 < (lvl[v32.toNat]?.getD 0#32).toNat := by
            rw [List.getElem?_eq_getElem hv_lv, Option.getD_some]; bv_arith
          have hnr : ¬ ((rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat < 0x80000000) := by
            rw [List.getElem?_eq_getElem hv_rs, Option.getD_some]; bv_arith
          have har'_eq :
              markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                trl lvl rsns (i + 1 - i0) i0 ar = arL := by
            rw [hstep, ite_eq_left ⟨hv_lt, hl_pos⟩,
              ite_eq_right (fun hcnd => hnr hcnd.1)]
          rw [har'_eq]; framecalc
      · ftactic =>
          have hv_lt : v32.toNat < h.cur_vars.toNat := by bv_arith
          have hv_lv : v32.toNat < lvl.length := Nat.lt_of_lt_of_le hv_lt hcv_lvl
          simp only [hv_m4, hv_mod] at *
          have hnl : ¬ (0 < (lvl[v32.toNat]?.getD 0#32).toNat) := by
            rw [List.getElem?_eq_getElem hv_lv, Option.getD_some]; bv_arith
          have har'_eq :
              markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                trl lvl rsns (i + 1 - i0) i0 ar = arL := by
            rw [hstep, ite_eq_right (fun hcnd => hnl hcnd.2)]
          rw [har'_eq]; framecalc
      · ftactic =>
          have hnv : ¬ (v32.toNat < h.cur_vars.toNat) := by bv_arith
          have har'_eq :
              markReasonsLoop set_flag h.cur_vars.toNat h.arena_len.toNat
                trl lvl rsns (i + 1 - i0) i0 ar = arL := by
            rw [hstep, ite_eq_right (fun hcnd => hnv hcnd.1)]
          rw [har'_eq]; framecalc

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
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (Nat.lt_trans ftrl[1].isLt (by decide)),
                      hftrl1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  rw [hstart]
                  refine hJ i0 m ⟨Nat.le_refl _, hi0_le, ?_⟩
                  simpa [Nat.sub_self, markReasonsLoop] using hm
            · intro J i mL ⟨hi0_i, hi_le, hmL⟩ ih
              dsimp only
              have hi64 : (BitVec.ofNat 64 i).toNat = i := by
                rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by pruned_omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_lt : i < h.trail_end.toNat := by bv_arith
                    have hi_m4 : (BitVec.ofNat 64 i * 4#64).toNat / 4 = i := by
                      rw [bv64_mul4_div4 (by rw [hi64]; pruned_omega), hi64]
                    exact mark_rsn_step_wp hte_trl hcv_lvl hcv_rsn hal_ar hi0_i hi_lt
                      (by
                        dsimp only
                        change trl[(BitVec.ofNat 64 i * 4#64).toNat / 4] >>> 1#32 = trl[i] >>> 1#32
                        congr 1; congr 1)
                      (markRsn_box hmL) (fun mJ hmJ => ih (i + 1) mJ (by pruned_omega)
                        ⟨by pruned_omega, by pruned_omega, markRsn_unbox hmJ⟩)
                · ftactic =>
                    have hi_ge : h.trail_end.toNat ≤ i := by bv_arith
                    have hi_eq : i = h.trail_end.toNat := by pruned_omega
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
