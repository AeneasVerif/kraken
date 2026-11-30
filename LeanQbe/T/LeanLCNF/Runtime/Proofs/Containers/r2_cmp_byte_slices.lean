/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_cmp_byte_slices
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `r2_cmp_byte_slices` (`Runtime.Proofs.Containers.r2_cmp_byte_slices`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem cmpByteSlices_cons (a b : UInt8) (as bs : List UInt8) :
    cmpByteSlices (a :: as) (b :: bs) =
      if a.toNat < b.toNat then 0#64
      else if a.toNat > b.toNat then 2#64
      else cmpByteSlices as bs := rfl

/-- `Γ`-parametric WP soundness proof for `r2_cmp_byte_slices` against `r2CmpByteSlicesSpec`. -/
public theorem r2_cmp_byte_slices_wp (Γ : Env) :
    ∀ xs m Q X, r2CmpByteSlicesSpec xs m Q X →
      Func.wp Γ r2_cmp_byte_slices_body xs m Q X := by
  intro ⟨ap, la, bp, lb, ⟨⟩⟩ m Q X ⟨bsA, bsB, RA, RB, hla, hlb, hma, hmb, hq⟩
  dsimp only [Func.wp, r2_cmp_byte_slices_body]
  let minLen := min bsA.length bsB.length
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group
        (fun (xs : Tup Val [i64]) m' => xs.1 = BitVec.ofNat 64 minLen ∧ m' = m) ?_ ?_
      · intro J_m ⟨mVal, ⟨⟩⟩ m' ⟨hmVal, hmEq⟩
        dsimp only at hmVal; subst hmVal; subst m'
        refine wp_loop_inv
          (fun (xs : Tup Val [i64]) mL =>
            ∃ (iNat : Nat), iNat ≤ minLen ∧ xs.1 = BitVec.ofNat 64 iNat ∧ mL = m ∧
              cmpByteSlices bsA bsB = cmpByteSlices (bsA.drop iNat) (bsB.drop iNat))
          (fun (xs : Tup Val [i64]) _ => minLen - xs.1.toNat) ?_ ?_
        · intro Js hJs
          sym =>
            fsteps
            tactic => exact ⟨0, Nat.zero_le _, rfl, rfl, rfl⟩
        · intro Js ⟨i, ⟨⟩⟩ mL ⟨iNat, hiLe, hiEq, hmL, hcmp⟩ hRec
          dsimp only at hiEq; subst hiEq; subst mL
          have hminLt : minLen < 2 ^ 64 := by dsimp [minLen]; omega
          have hiLt64 : iNat < 2 ^ 64 := by omega
          by_cases hlt : iNat < minLen
          · have hiA : iNat < bsA.length := by dsimp [minLen] at hlt; omega
            have hiB : iNat < bsB.length := by dsimp [minLen] at hlt; omega
            have hdropA := List.drop_eq_getElem_cons hiA
            have hdropB := List.drop_eq_getElem_cons hiB
            sym =>
              fsteps
              · tactic =>
                  have hc := ‹(BitVec.ofInt 8
                      (Int.ofBytes (List.take 1 (List.drop iNat bsA)))).toNat % 2 ^ 64 <
                    (BitVec.ofInt 8
                      (Int.ofBytes (List.take 1 (List.drop iNat bsB)))).toNat % 2 ^ 64›
                  rw [FC.ofInt_ofBytes_take1 bsA iNat hiA,
                    FC.ofInt_ofBytes_take1 bsB iNat hiB] at hc
                  simp only [UInt8.toNat_toBitVec, Nat.mod_eq_of_lt
                    (Nat.lt_trans (UInt8.toNat_lt _) (by decide : 2 ^ 8 < 2 ^ 64))] at hc
                  rw [hdropA, hdropB, cmpByteSlices_cons] at hcmp
                  simp only [hc, ↓reduceIte] at hcmp
                  rw [hcmp] at hq; exact hq
              · tactic =>
                  have hc := ‹(BitVec.ofInt 8
                      (Int.ofBytes (List.take 1 (List.drop iNat bsB)))).toNat % 2 ^ 64 <
                    (BitVec.ofInt 8
                      (Int.ofBytes (List.take 1 (List.drop iNat bsA)))).toNat % 2 ^ 64›
                  rw [FC.ofInt_ofBytes_take1 bsA iNat hiA,
                    FC.ofInt_ofBytes_take1 bsB iNat hiB] at hc
                  simp only [UInt8.toNat_toBitVec, Nat.mod_eq_of_lt
                    (Nat.lt_trans (UInt8.toNat_lt _) (by decide : 2 ^ 8 < 2 ^ 64))] at hc
                  rw [hdropA, hdropB, cmpByteSlices_cons] at hcmp
                  simp only [show ¬ bsA[iNat].toNat < bsB[iNat].toNat by omega, ↓reduceIte,
                    gt_iff_lt, hc] at hcmp
                  rw [hcmp] at hq; exact hq
              · tactic =>
                  simp [BitVec.toNat_add, Nat.mod_eq_of_lt hiLt64,
                    Nat.mod_eq_of_lt (by omega : iNat + 1 < 2 ^ 64)]
                  omega
              · tactic =>
                  have hnotLt := ‹¬ (BitVec.ofInt 8
                      (Int.ofBytes (List.take 1 (List.drop iNat bsA)))).toNat % 2 ^ 64 <
                    (BitVec.ofInt 8
                      (Int.ofBytes (List.take 1 (List.drop iNat bsB)))).toNat % 2 ^ 64›
                  have hnotGt := ‹¬ (BitVec.ofInt 8
                      (Int.ofBytes (List.take 1 (List.drop iNat bsB)))).toNat % 2 ^ 64 <
                    (BitVec.ofInt 8
                      (Int.ofBytes (List.take 1 (List.drop iNat bsA)))).toNat % 2 ^ 64›
                  rw [FC.ofInt_ofBytes_take1 bsA iNat hiA,
                    FC.ofInt_ofBytes_take1 bsB iNat hiB] at hnotLt hnotGt
                  simp only [UInt8.toNat_toBitVec, Nat.mod_eq_of_lt
                    (Nat.lt_trans (UInt8.toNat_lt _) (by decide : 2 ^ 8 < 2 ^ 64))] at hnotLt hnotGt
                  rw [hdropA, hdropB, cmpByteSlices_cons] at hcmp
                  simp only [hnotLt, ↓reduceIte, gt_iff_lt, hnotGt] at hcmp
                  exact ⟨iNat + 1, by omega, by apply BitVec.eq_of_toNat_eq; simp, rfl, hcmp⟩
          · have heq : iNat = minLen := by omega
            subst heq
            sym =>
              fsteps
              · tactic =>
                  have hdA : bsA.drop minLen = [] :=
                    List.drop_of_length_le (by dsimp [minLen]; omega)
                  have hdB := List.drop_eq_getElem_cons
                    (show minLen < bsB.length by dsimp [minLen]; omega)
                  rw [hdA, hdB] at hcmp; simp only [cmpByteSlices] at hcmp
                  rw [hcmp] at hq; exact hq
              · tactic =>
                  have hdB : bsB.drop minLen = [] :=
                    List.drop_of_length_le (by dsimp [minLen]; omega)
                  have hdA := List.drop_eq_getElem_cons
                    (show minLen < bsA.length by dsimp [minLen]; omega)
                  rw [hdA, hdB] at hcmp; simp only [cmpByteSlices] at hcmp
                  rw [hcmp] at hq; exact hq
              · tactic =>
                  have heqAB : bsA.length = bsB.length := by omega
                  have hdA : bsA.drop minLen = [] :=
                    List.drop_of_length_le (by dsimp [minLen]; omega)
                  have hdB : bsB.drop minLen = [] :=
                    List.drop_of_length_le (by dsimp [minLen]; omega)
                  rw [hdA, hdB] at hcmp; simp only [cmpByteSlices] at hcmp
                  rw [hcmp] at hq; exact hq
      · intro J_m hJm
        sym =>
          fsteps
          · tactic =>
              have hlt : bsB.length < bsA.length := by omega
              have heq : lb = BitVec.ofNat 64 minLen := by
                apply BitVec.eq_of_toNat_eq
                simp [minLen, Nat.min_eq_right (Nat.le_of_lt hlt), hlb]
              exact ⟨heq, rfl⟩
          · tactic =>
              have hge : bsA.length ≤ bsB.length := by omega
              have heq : la = BitVec.ofNat 64 minLen := by
                apply BitVec.eq_of_toNat_eq
                simp [minLen, Nat.min_eq_left hge, hla]
              exact ⟨heq, rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers
