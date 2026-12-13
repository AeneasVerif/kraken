/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_fill_miter_olit
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_fill_miter_olit` (`Proofs.ArtSolver.bv_fill_miter_olit`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_fill_miter_olit` against
`bvFillMiterOlitSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver

open scoped LeanQbe.T.C0Grind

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

private theorem getD_set_ne (xs : List (BitVec 32)) {i p : Nat} (v : BitVec 32) (h : i ≠ p) :
    (xs.set i v).getD p 0#32 = xs.getD p 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

private theorem getD_set_self (xs : List (BitVec 32)) {i : Nat} (v : BitVec 32)
    (hi : i < xs.length) : (xs.set i v).getD i 0#32 = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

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
        have hnw_l : lhsOff.toNat + j.toNat < 2 ^ 32 := by c0_grind
        have hnw_r : rhsOff.toNat + j.toNat < 2 ^ 32 := by c0_grind
        have hnw_e : ew.toNat + j.toNat < 2 ^ 32 := by c0_grind
        sym =>
          fsteps
          · ftactic =>
              have hj_lt : j.toNat < ew.toNat := by c0_grind
              have hlhs_idx : (lhsOff + j).toNat = lhsOff.toNat + j.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_l]
              have hrhs_idx : (rhsOff + j).toNat = rhsOff.toNat + j.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_r]
              have hew_idx : (ew + j).toNat = ew.toNat + j.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hnw_e]
              have hlhs_lt : (lhsOff + j).toNat < litsPool.length := by c0_grind
              have hdst1_lt : j.toNat < ob.length := by c0_grind
              have hrhs_lt : (rhsOff + j).toNat < litsPool.length := by c0_grind
              have hdst2_lt : (ew + j).toNat <
                  (ob.set j.toNat (litsPool[(lhsOff + j).toNat]'hlhs_lt)).length := by
                rw [List.length_set]; c0_grind
              sym =>
                fsteps
                ftactic =>
                  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                    have := ew.isLt; c0_grind
                  let vL := litsPool[(lhsOff + j).toNat]'hlhs_lt
                  let vR := litsPool[(rhsOff + j).toNat]'hrhs_lt
                  let ob1 := ob.set j.toNat vL
                  let ob2 := ob1.set (ew + j).toNat vR
                  have hvL_eq : vL = litsPool.getD (lhsOff.toNat + j.toNat) 0#32 := by
                    dsimp only [vL]; rw [← getD_eq_getElem_i32 litsPool hlhs_lt, hlhs_idx]
                  have hvR_eq : vR = litsPool.getD (rhsOff.toNat + j.toNat) 0#32 := by
                    dsimp only [vR]; rw [← getD_eq_getElem_i32 litsPool hrhs_lt, hrhs_idx]
                  refine ih (j + 1#32, ob2) _ (by dsimp only; c0_grind)
                    ⟨by c0_grind, by simp [ob2, ob1, hob_len], ?_, ?_, by framecalc⟩
                  · intro p hp
                    dsimp only [ob2, ob1]
                    rw [getD_set_ne _ _ (by c0_grind), getD_set_ne _ _ (by c0_grind)]
                    exact hout p hp
                  · intro k hk
                    by_cases hkj : k = j.toNat
                    · subst hkj; dsimp only [ob2, ob1]
                      exact ⟨by rw [getD_set_ne _ _ (by omega), getD_set_self _ _ hdst1_lt, hvL_eq],
                        by rw [← hew_idx, getD_set_self _ _ hdst2_lt, hvR_eq]⟩
                    · have hprev := hin k (by c0_grind); dsimp only [ob2, ob1]
                      exact ⟨by rw [getD_set_ne _ _ (by c0_grind), getD_set_ne _ _ (by c0_grind)];
                                exact hprev.1,
                        by rw [getD_set_ne _ _ (by c0_grind), getD_set_ne _ _ (by c0_grind)];
                           exact hprev.2⟩
          · ftactic =>
              have hj_eq : j.toNat = ew.toNat := by c0_grind
              exact hQ ob ml hob_len hout (hj_eq ▸ hin) hml

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
