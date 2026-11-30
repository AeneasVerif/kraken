/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reducible_less
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_reducible_less` (`Proofs.Reduce.kissat_reducible_less`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Src.Reduce

/-- FrameCalc WP soundness proof for `kissat_reducible_less` against `reducibleLessSpec`. -/
public theorem kissat_reducible_less_wp (Γ : Env) :
    ∀ xs m Q X, reducibleLessSpec xs m Q X →
      Func.wp Γ kissat_reducible_less_body xs m Q X := by
  rintro ⟨arp, a, b, ⟨⟩⟩ m Q X ⟨ar, R, ha, hb, hm, hQ⟩
  have ha_lt : a.toNat < 2 ^ 32 := a.isLt
  have hb_lt : b.toNat < 2 ^ 32 := b.isLt
  have ha0 : a.toNat < ar.length := by omega
  have hb0 : b.toNat < ar.length := by omega
  have ha2_lt : (a + 2#32).toNat < ar.length := by
    have : (a + 2#32).toNat ≤ a.toNat + 2 := by bv_omega
    omega
  have hb2_lt : (b + 2#32).toNat < ar.length := by
    have : (b + 2#32).toNat ≤ b.toNat + 2 := by bv_omega
    omega
  unfold Func.wp kissat_reducible_less_body
  sym =>
    fsteps
    · ftactic =>
        unfold reducibleLess at hQ
        rw [List.getElem?_eq_getElem ha0, List.getElem?_eq_getElem hb0,
          Option.getD_some, Option.getD_some] at hQ
        have hne : (ar[a.toNat] &&& phGlueMask) ≠ (ar[b.toNat] &&& phGlueMask) := by assumption
        have hbne : ((ar[a.toNat] &&& phGlueMask) != (ar[b.toNat] &&& phGlueMask)) = true :=
          bne_iff_ne.mpr hne
        simp only [hbne, ↓reduceIte] at hQ
        simpa [BitVec.ult, phGlueMask] using hQ
    · ftactic =>
        unfold reducibleLess at hQ
        rw [List.getElem?_eq_getElem ha0, List.getElem?_eq_getElem hb0,
          List.getElem?_eq_getElem ha2_lt, List.getElem?_eq_getElem hb2_lt,
          Option.getD_some, Option.getD_some, Option.getD_some, Option.getD_some] at hQ
        have heq : (ar[a.toNat] &&& phGlueMask) = (ar[b.toNat] &&& phGlueMask) := by assumption
        have hbeq : ((ar[a.toNat] &&& phGlueMask) != (ar[b.toNat] &&& phGlueMask)) = false := by
          simp [heq]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hQ
        simpa [BitVec.ult, BitVec.toNat_add] using hQ

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
