/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_fill_miter_olit
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.Basic
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `bv_fill_miter_olit` (`Proofs.ArtSolver.bv_fill_miter_olit`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_fill_miter_olit` against
`bvFillMiterOlitSpec` (`set_option framecalc.check true`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver

private def fillOlitInv (olitPtr litsPtr : BitVec 64) (lhsOff rhsOff ew : BitVec 32)
    (olitBuf litsPool : List (BitVec 32)) (R : Mem 64 → Prop) :
    (BitVec 32 × List (BitVec 32)) → Mem 64 → Prop :=
  fun (j, ob) ml =>
    j.toNat ≤ ew.toNat ∧
    ob.length = olitBuf.length ∧
    (∀ p, 2 * ew.toNat ≤ p → ob.getD p 0#32 = olitBuf.getD p 0#32) ∧
    (∀ k < j.toNat,
      ob.getD k 0#32 = litsPool.getD (lhsOff.toNat + k) 0#32 ∧
      ob.getD (ew.toNat + k) 0#32 = litsPool.getD (rhsOff.toNat + k) 0#32) ∧
    (array (t := i32) olitPtr ob ⋆ array (t := i32) litsPtr litsPool ⋆ R) ml

private theorem getD_eq_getElem_i32 (xs : List (BitVec 32)) {i : Nat} (hi : i < xs.length) :
    xs.getD i 0#32 = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- FrameCalc WP soundness proof for `bv_fill_miter_olit` against `bvFillMiterOlitSpec`. -/
public theorem bv_fill_miter_olit_wp (Γ : Env) :
    bvFillMiterOlitSpec.Le (Func.wp Γ bv_fill_miter_olit_body) := by
  rintro ⟨olitPtr, litsPtr, lhsOff, rhsOff, ew, ⟨⟩⟩ m Q X
    ⟨olitBuf, litsPool, R, hol_32, hlp_32, hew_ol, hlhs_lp, hrhs_lp, hm, hQ⟩
  unfold Func.wp bv_fill_miter_olit_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := BitVec 32 × List (BitVec 32))
        (fun (j, _) => (j, ())) (fun (j, _) => ew.toNat - j.toNat)
        (fillOlitInv olitPtr litsPtr lhsOff rhsOff ew olitBuf litsPool R) ?_ ?_
      · intro J hJ
        exact hJ (0#32, olitBuf) m
          ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
      · intro J ⟨j, ob⟩ ml ⟨hj_le, hob_len, hout, hin, hml⟩ ih
        have hnw_l : lhsOff.toNat + j.toNat < 2 ^ 32 := by omega
        have hnw_r : rhsOff.toNat + j.toNat < 2 ^ 32 := by omega
        have hnw_e : ew.toNat + j.toNat < 2 ^ 32 := by omega
        sym =>
          fsteps
          · ftactic =>
              have hj_lt : j.toNat < ew.toNat := by bv_omega
              have hlhs_lt : (lhsOff + j).toNat < litsPool.length := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_l]; omega
              have hdst1_lt : j.toNat < ob.length := by omega
              have hrhs_lt : (rhsOff + j).toNat < litsPool.length := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_r]; omega
              have hdst2_lt : (ew + j).toNat <
                  (ob.set j.toNat (litsPool[(lhsOff + j).toNat]'hlhs_lt)).length := by
                rw [List.length_set, BitVec.toNat_add, Nat.mod_eq_of_lt hnw_e]; omega
              sym =>
                fsteps
                ftactic =>
                  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                    have := ew.isLt; bv_omega
                  have hlhs_idx : (lhsOff + j).toNat = lhsOff.toNat + j.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_l]
                  have hrhs_idx : (rhsOff + j).toNat = rhsOff.toNat + j.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_r]
                  have hew_idx : (ew + j).toNat = ew.toNat + j.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_e]
                  let vL := litsPool[(lhsOff + j).toNat]'hlhs_lt
                  let vR := litsPool[(rhsOff + j).toNat]'hrhs_lt
                  let ob1 := ob.set j.toNat vL
                  let ob2 := ob1.set (ew + j).toNat vR
                  have hvL_eq : vL = litsPool.getD (lhsOff.toNat + j.toNat) 0#32 := by
                    dsimp only [vL]; rw [← getD_eq_getElem_i32 litsPool hlhs_lt, hlhs_idx]
                  have hvR_eq : vR = litsPool.getD (rhsOff.toNat + j.toNat) 0#32 := by
                    dsimp only [vR]; rw [← getD_eq_getElem_i32 litsPool hrhs_lt, hrhs_idx]
                  refine ih (j + 1#32, ob2) _ (by dsimp only; omega)
                    ⟨by omega, by simp [ob2, ob1, hob_len], ?_, ?_, ?_⟩
                  · intro p hp
                    have hne2 : (ew + j).toNat ≠ p := by rw [hew_idx]; omega
                    have hne1 : j.toNat ≠ p := by omega
                    dsimp only [ob2, ob1]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne2,
                      List.getElem?_set_ne hne1, ← List.getD_eq_getElem?_getD]
                    exact hout p hp
                  · intro k hk
                    by_cases hkj : k = j.toNat
                    · subst hkj
                      have hne12 : (ew + j).toNat ≠ j.toNat := by rw [hew_idx]; omega
                      constructor
                      · dsimp only [ob2, ob1]
                        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne12,
                          List.getElem?_set_self hdst1_lt, Option.getD_some, hvL_eq]
                      · dsimp only [ob2, ob1]
                        rw [← hew_idx, List.getD_eq_getElem?_getD,
                          List.getElem?_set_self hdst2_lt, Option.getD_some, hvR_eq]
                    · have hne1a : j.toNat ≠ k := by omega
                      have hne2a : (ew + j).toNat ≠ k := by rw [hew_idx]; omega
                      have hne1b : j.toNat ≠ ew.toNat + k := by omega
                      have hne2b : (ew + j).toNat ≠ ew.toNat + k := by rw [hew_idx]; omega
                      have hprev := hin k (by omega)
                      constructor
                      · dsimp only [ob2, ob1]
                        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne2a,
                          List.getElem?_set_ne hne1a, ← List.getD_eq_getElem?_getD]
                        exact hprev.1
                      · dsimp only [ob2, ob1]
                        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne2b,
                          List.getElem?_set_ne hne1b, ← List.getD_eq_getElem?_getD]
                        exact hprev.2
                  · framecalc
          · ftactic =>
              have hj_eq : j.toNat = ew.toNat := by bv_omega
              exact hQ ob ml hob_len hout (hj_eq ▸ hin) hml

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
