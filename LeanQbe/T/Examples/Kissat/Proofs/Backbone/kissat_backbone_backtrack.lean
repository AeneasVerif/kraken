/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_backtrack
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_backbone_backtrack`
(`Proofs.Backbone.kissat_backbone_backtrack`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone

private theorem bb_unwind_valsEq_step {saved te0 : Nat} {trl : List (BitVec 32)}
    {vals vals' : List (BitVec 8)} {te : BitVec 64}
    (hte_gt : saved < te.toNat) (hte_le : te.toNat ≤ te0)
    (hstep : BbUnwindValsEq te.toNat te0 trl vals vals')
    {ul_idx : Nat}
    (hul_eq : ul_idx = (trl[te.toNat - 1]?.getD 0#32).toNat)
    (hul_lt : ul_idx < vals'.length) (hulx_lt : ul_idx ^^^ 1 < vals'.length) :
    let vals'' := (vals'.set ul_idx 0#8).set (ul_idx ^^^ 1) 0#8
    BbUnwindValsEq (te.toNat - 1) te0 trl vals vals'' := by
  intro vals''
  rcases hstep with ⟨hlen, hclr, hpres⟩
  have hne : ul_idx ≠ ul_idx ^^^ 1 := fun heq => by
    have ht := congrArg (fun k => k.testBit 0) heq
    rw [Nat.testBit_xor, show (1 : Nat).testBit 0 = true from rfl] at ht
    cases h0 : ul_idx.testBit 0 <;> simp [h0] at ht
  refine ⟨by simp [vals'', hlen], ?_, ?_⟩
  · intro i hi1 hi2
    by_cases hie : i = te.toNat - 1
    · subst hie
      have h1 : vals''[ul_idx]?.getD 0#8 = 0#8 := by
        simp only [vals'']
        rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_self hul_lt, Option.getD_some]
      have h2 : vals''[ul_idx ^^^ 1]?.getD 0#8 = 0#8 := by
        simp only [vals'']
        rw [List.getElem?_set_self (by simp [hulx_lt]), Option.getD_some]
      rw [← hul_eq]; exact ⟨h1, h2⟩
    · have hc := hclr i (by omega) hi2
      constructor
      · by_cases hA : (trl[i]?.getD 0#32).toNat = ul_idx ^^^ 1
        · simp only [vals'', hA]
          rw [List.getElem?_set_self (by simp [hulx_lt]), Option.getD_some]
        · by_cases hB : (trl[i]?.getD 0#32).toNat = ul_idx
          · simp only [vals'', hB]
            rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_self hul_lt,
              Option.getD_some]
          · simp only [vals'']
            rw [List.getElem?_set_ne (Ne.symm hA), List.getElem?_set_ne (Ne.symm hB)]
            exact hc.1
      · by_cases hA : (trl[i]?.getD 0#32).toNat ^^^ 1 = ul_idx ^^^ 1
        · simp only [vals'', hA]
          rw [List.getElem?_set_self (by simp [hulx_lt]), Option.getD_some]
        · by_cases hB : (trl[i]?.getD 0#32).toNat ^^^ 1 = ul_idx
          · simp only [vals'', hB]
            rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_self hul_lt,
              Option.getD_some]
          · simp only [vals'']
            rw [List.getElem?_set_ne (Ne.symm hA), List.getElem?_set_ne (Ne.symm hB)]
            exact hc.2
  · intro l hl
    have hneq := hl (te.toNat - 1) (Nat.le_refl _) (by omega)
    rw [← hul_eq] at hneq
    simp only [vals'']
    rw [List.getElem?_set_ne (Ne.symm hneq.2), List.getElem?_set_ne (Ne.symm hneq.1)]
    exact hpres l fun i hi1 hi2 => hl i (by omega) hi2

/-- FrameCalc WP soundness proof for `kissat_backbone_backtrack`. -/
public theorem kissat_backbone_backtrack_wp (Γ : Env) :
    ∀ a m Q X, backboneBacktrackSpec a m Q X →
      Func.wp Γ kissat_backbone_backtrack_body a m Q X := by
  rintro ⟨hp, saved, target_lvl, ⟨⟩⟩ m0 Q X ⟨h, vals, trl, R, hok, hm0, hQ⟩
  have hsaved_le : saved.toNat ≤ h.trail_end.toNat := hok.saved_le
  have hte_le : h.trail_end.toNat ≤ trl.length := hok.te_le
  have htrl_lt : trl.length < 2 ^ 62 := hok.trl_lt
  have hvals_lt : vals.length < 2 ^ 62 := hok.vals_lt
  have hlits_in := hok.lits_in
  let St := BitVec 64 × List (BitVec 8)
  let Inv : St → Mem 64 → Prop := fun (te_cur, vals') m1 =>
    saved.toNat ≤ te_cur.toNat ∧ te_cur.toNat ≤ h.trail_end.toNat ∧
    BbUnwindValsEq te_cur.toNat h.trail_end.toNat trl vals vals' ∧
    (Eq ((h.set_trail_end te_cur).At hp) ⋆ array (t := i8) h.values vals' ⋆
      array (t := i32) h.trail trl ⋆ R) m1
  unfold Func.wp kissat_backbone_backtrack_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state0 (α := St) (fun st => st.1.toNat) Inv ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            have hse : h.set_trail_end h.trail_end = h := by cases h; rfl
            exact hLoop (h.trail_end, vals) m0
              ⟨hsaved_le, Nat.le_refl _,
               ⟨rfl, fun i hi1 hi2 => by omega, fun _ _ => rfl⟩,
               by rw [hse]; exact hm0⟩
      · rintro _ ⟨te_cur, vals'⟩ m1 ⟨hs_le, hte_cur_le, hveq, hm1⟩ hLoop
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hgt : saved.toNat < te_cur.toNat := by assumption
              have hte1_nat : (te_cur - 1#64).toNat = te_cur.toNat - 1 := by
                rw [BitVec.toNat_sub_of_le
                  (BitVec.le_def.mpr (by change 1 ≤ te_cur.toNat; omega))]; rfl
              have hte1_idx : (te_cur - 1#64).toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                  te_cur.toNat - 1 := by
                rw [hte1_nat]
                change (te_cur.toNat - 1) * 4 % 2 ^ 64 / 4 = te_cur.toNat - 1
                rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega),
                  Nat.mul_div_right _ (by decide : 0 < 4)]
              have hul_in := hlits_in (te_cur.toNat - 1) (by omega) (by omega)
              have hul_l := hul_in.1
              have hulx_l := hul_in.2
              have hv_len : vals'.length = vals.length := hveq.1
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hte1_mul : ((te_cur - 1#64) * 4#64).toNat / 4 = te_cur.toNat - 1 := by
                    rw [BitVec.toNat_mul]; exact hte1_idx
                  let ul := trl[((te_cur - 1#64) * 4#64).toNat / 4]'(by rw [hte1_mul]; omega)
                  have hul_zext : (BitVec.setWidth 64 ul).toNat / 1 = ul.toNat := by
                    rw [Nat.div_one, bv32_setWidth64_toNat]
                  have hulx_zext :
                      (BitVec.setWidth 64 (ul ^^^ 1#32)).toNat / 1 = ul.toNat ^^^ 1 := by
                    rw [Nat.div_one, bv32_setWidth64_toNat, BitVec.toNat_xor]; rfl
                  have hul_eq : ul.toNat = (trl[te_cur.toNat - 1]?.getD 0#32).toNat := by
                    simp only [ul, hte1_mul]
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  have hul_v : (BitVec.setWidth 64 ul).toNat / 1 < vals'.length := by
                    rw [hul_zext, hul_eq, hv_len]; exact hul_l
                  have hulx_v : (BitVec.setWidth 64 (ul ^^^ 1#32)).toNat / 1 < vals'.length := by
                    rw [hulx_zext, hul_eq, hv_len]; exact hulx_l
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hLoop (te_cur - 1#64,
                          (vals'.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8) _
                          (by dsimp only; rw [hte1_nat]; omega)
                        ⟨by rw [hte1_nat]; omega, by rw [hte1_nat]; omega,
                         by
                           rw [hte1_nat]
                           exact bb_unwind_valsEq_step hgt hte_cur_le hveq hul_eq
                             (by rw [hul_eq, hv_len]; exact hul_l)
                             (by rw [hul_eq, hv_len]; exact hulx_l),
                         by
                           have hste : (h.set_trail_end te_cur).set_trail_end (te_cur - 1#64) =
                               h.set_trail_end (te_cur - 1#64) := by cases h; rfl
                           rw [← hste]
                           have hne_pk :
                               (vals'.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8 =
                                 (vals'.set ul.toNat 0#8).set (ul ^^^ 1#32).toNat 0#8 := by
                             have hx : (ul ^^^ 1#32).toNat = ul.toNat ^^^ 1 := by
                               rw [BitVec.toNat_xor]; rfl
                             rw [hx]
                           rw [hne_pk]
                           framecalc⟩
          · ftactic =>
              have hte_eq : te_cur = saved := BitVec.eq_of_toNat_eq (by
                have h1 : ¬ saved.toNat < te_cur.toNat := by assumption
                omega)
              subst hte_eq
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hcl : ((h.set_trail_end te_cur).set_cur_level target_lvl) =
                      (h.set_trail_end te_cur).set_cur_level target_lvl := rfl
                  exact hQ vals' _ hveq (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
