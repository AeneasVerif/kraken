/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_clear_marks
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `vg_clear_marks` (`Vibesat.Proofs.XorGaussWasm.vg_clear_marks`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-- WP soundness proof for `vg_clear_marks` against `vgClearMarksSpec`. -/
public theorem vg_clear_marks_wp (Γ : Env) :
    ∀ a m Q X, vgClearMarksSpec a m Q X → Func.wp Γ Part1.vg_clear_marks_body a m Q X := by
  rintro ⟨mrkPtr, tqPtr, cnt, ⟨⟩⟩ m Q X ⟨mrk, tq, R, hcnt, htq, hmrk, hlt, hm, hQ⟩
  let Inv : BitVec 64 × List (BitVec 8) → Prop := fun (i, mrkCur) =>
    i.toNat ≤ cnt.toNat ∧ mrkCur.length = mrk.length ∧
    (∀ j < i.toNat, mrkCur[(tq[j]?.getD 0#32).toNat]? = some 0#8) ∧
    (∀ v < mrk.length, (∀ j < i.toNat, (tq[j]?.getD 0#32).toNat ≠ v) → mrkCur[v]? = mrk[v]?)
  unfold Func.wp Part1.vg_clear_marks_body
  sym =>
    fsteps_nogrp
    fwhile (proj := fun st : BitVec 64 × List (BitVec 8) => (st.1, ()))
      (μ := fun st => cnt.toNat - st.1.toNat)
      (inv := Inv)
      (mem := fun st => array (t := i8) mrkPtr st.2 ⋆ array (t := i32) tqPtr tq)
      (R := R)
    · fsteps_nogrp
      fjump (st := (0#64, mrk))
      · ftactic => exact ⟨Nat.zero_le _, rfl, (fun _ h => by cases h), fun _ _ _ => rfl⟩
      · ftactic => exact hm
    · tactic =>
        rename BitVec 64 × List (BitVec 8) => st
        rename Mem 64 => ml
        have hi : st.1.toNat ≤ cnt.toNat := by assumption
        have hlen : st.2.length = mrk.length := by assumption
        have hclr : ∀ j < st.1.toNat, st.2[(tq[j]?.getD 0#32).toNat]? = some 0#8 := by assumption
        have hpres : ∀ v < mrk.length,
            (∀ j < st.1.toNat, (tq[j]?.getD 0#32).toNat ≠ v) → st.2[v]? = mrk[v]? := by
          assumption
        rcases st with ⟨i, mrkCur⟩
        dsimp only at hi hlen hclr hpres ⊢
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < cnt.toNat := by assumption
              have htq_i : i.toNat < tq.length := by omega
              have hidx4 : (i * 4#64).toNat / 4 = i.toNat := by wnf_omega
              have hv_lt : (tq[i.toNat]'htq_i).toNat < mrkCur.length := by
                have h0 := hlt i.toNat hi_lt; flist at h0; omega
              have hidx_mrk : ((tq[i.toNat]'htq_i).setWidth 64).toNat =
                  (tq[i.toNat]'htq_i).toNat := by wnf_omega
              sym =>
                fsteps_nogrp
                fjump (st := (i + 1#64, mrkCur.set (tq[i.toNat]'htq_i).toNat 0#8))
                · ftactic => wnf_omega
                · ftactic =>
                    refine ⟨by wnf_omega, by simp [hlen], ?_, ?_⟩
                    · intro j hj
                      have hi_inc : (i + 1#64).toNat = i.toNat + 1 := by wnf_omega
                      have hltj : j < i.toNat ∨ j = i.toNat := by omega
                      rcases hltj with hj' | rfl <;> flist <;> grind
                    · intro v hv hne
                      have hi_inc : (i + 1#64).toNat = i.toNat + 1 := by wnf_omega
                      have hne_cur : (tq[i.toNat]'htq_i).toNat ≠ v := by
                        have h1 := hne i.toNat (by omega); flist at h1; exact h1
                      flist; grind
                · ftactic =>
                    rename_i m' pk hpk_eq _ hm'
                    have h_tq_eq : tq[(i * 4#64).toNat / 4] = tq[i.toNat]'htq_i := by
                      simp only [hidx4]
                    rw [hpk_eq, h_tq_eq] at hm'
                    framecalc
          · ftactic =>
              have hi_ge : ¬ i.toNat < cnt.toNat := by assumption
              have hi_eq : i.toNat = cnt.toNat := by omega
              rw [← hi_eq] at hQ
              exact hQ mrkCur ml hlen hclr hpres (by assumption)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
