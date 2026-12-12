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
set_option framecalc.foldPk true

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
    t_wp_unfold
    exact hJ (0#64, ()) m ⟨mrk, Nat.zero_le _, rfl, (fun _ h => by cases h),
      (fun _ _ _ => rfl), hm⟩
  · rintro Js ⟨i, ⟨⟩⟩ ml ⟨mrkCur, hi, hlen, hclr, hpres, hml⟩ ih
    peel_blocks
    t_wp_unfold
    refine ⟨fun hlt_i => ?_, fun hge_i => ?_⟩
    · have hi_lt : i.toNat < cnt.toNat := by
        simpa only [BitVec.ult, decide_eq_true_eq] using hlt_i
      have htq_i : i.toNat < tq.length := by omega
      have hv_lt : (tq[i.toNat]'htq_i).toNat < mrkCur.length := by
        have h0 := hlt i.toNat hi_lt; flist at h0; omega
      have hidx4 : (i * (4 : BitVec 64)).toNat = 4 * i.toNat := by wnf_omega
      have hml_tq : (array (t := i32) tqPtr tq ⋆ (array (t := i8) mrkPtr mrkCur ⋆ R)) ml :=
        sep_cast hml (by ac_rfl)
      have hld_tq : loadVal ml i32 (tqPtr + i * 4) = some (tq[i.toNat]'htq_i) := by
        rw [show i * (4 : BitVec 64) = BitVec.ofNat 64 (i32.bytes * i.toNat) from by
          apply BitVec.eq_of_toNat_eq; dsimp only [Ty.bytes, Ty.size]; rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 4 * i.toNat < 2 ^ 64), hidx4]]
        exact loadVal_array (by decide) htq_i hml_tq
      refine ⟨tq[i.toNat]'htq_i, hld_tq, ?_⟩
      have hidx_mrk : ((tq[i.toNat]'htq_i).setWidth 64).toNat =
          (tq[i.toNat]'htq_i).toNat := by wnf_omega
      refine store_array_step (t := i8) mrkPtr (tq[i.toNat]'htq_i).toNat 0#8 (by decide) hv_lt
        (sep_cast hml (by ac_rfl) :
          (array (t := i8) mrkPtr mrkCur ⋆ (array (t := i32) tqPtr tq ⋆ R)) ml)
        (by congr 1; apply BitVec.eq_of_toNat_eq; dsimp only [Ty.bytes]; wnf_omega)
        fun mNext hmNext => ?_
      have hi_inc : (i + 1#64).toNat = i.toNat + 1 := by wnf_omega
      refine ih (i + 1#64, ()) mNext (by dsimp only; omega)
        ⟨mrkCur.set (tq[i.toNat]'htq_i).toNat 0#8, by omega, by simp [hlen], ?_, ?_, ?_⟩
      · intro j hj
        have hltj : j < i.toNat ∨ j = i.toNat := by omega
        rcases hltj with hj' | rfl <;> flist <;> grind
      · intro v hv hne
        have hne_cur : (tq[i.toNat]'htq_i).toNat ≠ v := by
          have h1 := hne i.toNat (by omega); flist at h1; exact h1
        flist; grind
      · exact sep_cast hmNext (by ac_rfl)
    · have hi_ge : ¬ i.toNat < cnt.toNat := by
        simpa only [BitVec.ult, decide_eq_false_iff_not] using hge_i
      have hi_eq : i.toNat = cnt.toNat := by omega
      rw [← hi_eq] at hQ
      exact hQ mrkCur ml hlen hclr hpres hml

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
