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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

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
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    ∃ mrkCur, i.toNat ≤ cnt.toNat ∧ mrkCur.length = mrk.length ∧
      (∀ j < i.toNat, mrkCur[(tq[j]?.getD 0#32).toNat]? = some 0#8) ∧
      (∀ v < mrk.length, (∀ j < i.toNat, (tq[j]?.getD 0#32).toNat ≠ v) → mrkCur[v]? = mrk[v]?) ∧
      (array (t := i8) mrkPtr mrkCur ⋆ array (t := i32) tqPtr tq ⋆ R) ml
  unfold Func.wp Part1.vg_clear_marks_body
  refine wp_loop_inv Inv (fun (i, ()) _ => cnt.toNat - i.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨mrk, Nat.zero_le _, rfl, (fun _ h => by cases h), (fun _ _ _ => rfl), hm⟩
  · rintro Js ⟨i, ⟨⟩⟩ ml hInv ih
    rcases hInv with ⟨mrkCur, hi, hlen, hclr, hpres, hml⟩
    peel_blocks
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < cnt.toNat := ‹_›
          have htq_i : i.toNat < tq.length := Nat.lt_of_lt_of_le hi_lt hcnt
          have hv_lt : (tq[i.toNat]'htq_i).toNat < mrkCur.length := by
            have h0 := hlt i.toNat hi_lt; flist at h0; omega
          have hv64_lt : (BitVec.setWidth 64 (tq[i.toNat]'htq_i)).toNat < mrkCur.length := by
            wnf_omega
          sym =>
            fsteps_nogrp
            · ftactic => wnf_omega
            · ftactic =>
                rename_i mNext pk hpk _ hmNext
                have hi_inc : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by wnf_omega
                have hpk_eq : pk = mrkCur.set (tq[i.toNat]'htq_i).toNat 0#8 := by
                  rw [hpk]
                rw [hpk_eq] at hmNext
                refine ⟨mrkCur.set (tq[i.toNat]'htq_i).toNat 0#8, by omega, by simp [hlen],
                  ?_, ?_, by fperm hmNext⟩
                · intro j hj
                  have hltj : j < i.toNat ∨ j = i.toNat := by omega
                  rcases hltj with hj' | rfl <;> flist <;> grind
                · intro v hv hne
                  have hne_cur : (tq[i.toNat]'htq_i).toNat ≠ v := by
                    have h1 := hne i.toNat (by omega); flist at h1; exact h1
                  flist; grind
      · ftactic =>
          have hi_eq : i.toNat = cnt.toNat := by omega
          rw [← hi_eq] at hQ
          exact hQ mrkCur ml hlen hclr hpres hml

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
