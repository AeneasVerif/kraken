/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_clear_marks
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `vg_clear_marks` (`Vibesat.Proofs.XorGaussWasm.vg_clear_marks`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-- WP soundness proof for `vg_clear_marks` against `vgClearMarksSpec`. -/
public theorem vg_clear_marks_wp (Γ : Env) :
    ∀ a m Q X, vgClearMarksSpec a m Q X → Func.wp Γ Part1.vg_clear_marks_body a m Q X := by
  rintro ⟨mrkPtr, tqPtr, cnt, ⟨⟩⟩ m Q X ⟨mrk, tq, R, hcnt, htq, hmrk, hlt, hm, hQ⟩
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    ∃ mrkCur : List (BitVec 8),
      i.toNat ≤ cnt.toNat ∧ mrkCur.length = mrk.length ∧
      (∀ j < i.toNat, mrkCur[(tq[j]?.getD 0#32).toNat]? = some 0#8) ∧
      (∀ v < mrk.length, (∀ j < i.toNat, (tq[j]?.getD 0#32).toNat ≠ v) →
        mrkCur[v]? = mrk[v]?) ∧
      (array (t := i8) mrkPtr mrkCur ⋆ array (t := i32) tqPtr tq ⋆ R) ml
  unfold Func.wp Part1.vg_clear_marks_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv Inv (fun (i, ()) _ => cnt.toNat - i.toNat) ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨mrk, Nat.zero_le _, rfl, (fun _ h => by cases h), (fun _ _ _ => rfl), hm⟩
      · rintro _ ⟨i, ⟨⟩⟩ ml ⟨mrkCur, hi, hlen, hclr, hpres, hmL⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < cnt.toNat := by assumption
              have htq_i : i.toNat < tq.length := by omega
              have hidx4 : (i * 4#64).toNat / 4 = i.toNat := by
                rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
                omega
              have hv_lt : (tq[i.toNat]'htq_i).toNat < mrkCur.length := by
                have h0 := hlt i.toNat hi_lt
                rw [List.getElem?_eq_getElem htq_i, Option.getD_some] at h0
                omega
              have hidx_mrk : ((tq[i.toNat]'htq_i).setWidth 64).toNat =
                  (tq[i.toNat]'htq_i).toNat := by
                rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans (tq[i.toNat]'htq_i).isLt (by decide))]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_inc : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hi_inc]; omega
                · ftactic =>
                    rename_i m' pk hpk_eq hpk_len hm'
                    have hi_inc : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    refine ⟨mrkCur.set (tq[i.toNat]'htq_i).toNat 0#8,
                      by rw [hi_inc]; omega, by simp [hlen], ?_, ?_, ?_⟩
                    · intro j hj
                      rw [hi_inc] at hj
                      by_cases hji : j = i.toNat
                      · subst hji
                        rw [List.getElem?_eq_getElem htq_i, Option.getD_some]
                        simp [List.getElem?_set_self hv_lt]
                      · have hj' : j < i.toNat := by omega
                        by_cases hveq : (tq[j]?.getD 0#32).toNat = (tq[i.toNat]'htq_i).toNat
                        · rw [hveq]; simp [List.getElem?_set_self hv_lt]
                        · rw [List.getElem?_set_ne (Ne.symm hveq)]; exact hclr j hj'
                    · intro v hv hne
                      have hne' : (tq[i.toNat]'htq_i).toNat ≠ v := by
                        have h1 := hne i.toNat (by rw [hi_inc]; omega)
                        rwa [List.getElem?_eq_getElem htq_i, Option.getD_some] at h1
                      rw [List.getElem?_set_ne hne']
                      exact hpres v hv fun j hj => hne j (by rw [hi_inc]; omega)
                    · have h_tq_eq : tq[(i * 4#64).toNat / 4] = tq[i.toNat]'htq_i := by
                        simp only [hidx4]
                      rw [hpk_eq, h_tq_eq] at hm'
                      framecalc
          · ftactic =>
              have hi_ge : ¬ i.toNat < cnt.toNat := by assumption
              have hi_eq : i.toNat = cnt.toNat := by omega
              rw [← hi_eq] at hQ
              exact hQ mrkCur ml hlen hclr hpres hmL

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
