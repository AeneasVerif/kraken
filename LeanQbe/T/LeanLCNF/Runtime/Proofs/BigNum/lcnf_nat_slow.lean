/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_slow
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_pow
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_gcd
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_arith
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_bits
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_nat_slow` (`Runtime.Proofs.BigNum.lcnf_nat_slow`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_slow` against `lcnfNatSlowSpec`. -/
public theorem lcnf_nat_slow_wp (Γ : Env)
    (hNatPow : Γ.Has "bn_nat_pow" bnNatPowSpec)
    (hNatGcd : Γ.Has "bn_nat_gcd" bnNatGcdSpec)
    (hNatArith : Γ.Has "lcnf_nat_arith" lcnfNatArithSpec)
    (hNatBits : Γ.Has "lcnf_nat_bits" lcnfNatBitsSpec) :
    ∀ xs m Q X, lcnfNatSlowSpec xs m Q X → Func.wp Γ lcnf_nat_slow.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, objs, R, hWf, hm, hOp⟩
  dsimp only [Func.wp, lcnf_nat_slow, lcnf_nat_slow_body]
  refine wp_join_group
    (fun _ m' => m' = m ∧ op.toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17]) ?_ ?_
  · rintro J_arith ⟨⟩ _ ⟨rfl, hop⟩
    simp only [hop, ↓reduceIte] at hOp
    rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
    simp only [Blocks.get]
    sym =>
      fcall hNatArith
      fstep
      ftactic =>
        exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› (by framecalc)
  · intro J_arith hJ_arith
    refine wp_join_group
      (fun _ m' => m' = m ∧ op.toNat ∉ [1, 2, 3, 4, 5, 6, 7, 8]) ?_ ?_
    · intro J_17 ⟨⟩ m1 ⟨hm1, hop18⟩
      rw [hm1]
      simp only [Blocks.get]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hop17 : op.toNat = 17 := by c0_bv_omega
            exact ⟨rfl, by simp [hop17]⟩
        · ftactic =>
            have hne17 : op.toNat ≠ 17 := by c0_bv_omega
            have hnotArith : op.toNat ∉ [1, 2, 3, 4, 5, 6, 7, 8, 17] := by
              intro hmem
              rcases List.mem_cons.mp hmem with h | h
              · exact hop18 (by simp [h])
              · simp at h; simp_all
            simp only [hnotArith, ↓reduceIte] at hOp
            refine wp_join_group
              (fun _ m' => m' = m ∧ op.toNat ∈ [9, 10, 11, 12, 13, 14, 15, 19]) ?_ ?_
            · intro J_bits ⟨⟩ m2 ⟨hm2, hopB⟩
              rw [hm2]
              simp only [hopB, ↓reduceIte] at hOp
              rcases hOp with ⟨aVal, ha, hOk, hPost⟩
              simp only [Blocks.get]
              sym =>
                fcall hNatBits
                fstep
                ftactic =>
                  exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› (by framecalc)
            · intro J_bits hJ_bits
              refine wp_join_group
                (fun _ m' => m' = m ∧ op.toNat ∉ [9, 10, 11, 12, 13, 14, 15]) ?_ ?_
              · intro J_pow ⟨⟩ m2 ⟨hm2, hopB⟩
                rw [hm2]
                simp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hop19 : op.toNat = 19 := by c0_bv_omega
                      exact ⟨rfl, by simp [hop19]⟩
                  · ftactic =>
                      have hop16 : op.toNat = 16 := by c0_bv_omega
                      simp only [hop16] at hOp
                      rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
                      sym =>
                        fcall hNatPow
                        fstep
                        ftactic =>
                          exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (by framecalc)
                  · ftactic =>
                      have hop18' : op.toNat = 18 := by c0_bv_omega
                      simp only [hop18'] at hOp
                      rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
                      sym =>
                        fcall hNatGcd
                        fstep
                        ftactic =>
                          exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (by framecalc)
                  · ftactic =>
                      have hne19 : op.toNat ≠ 19 := by c0_bv_omega
                      have hne16 : op.toNat ≠ 16 := by c0_bv_omega
                      have hne18 : op.toNat ≠ 18 := by c0_bv_omega
                      have : False := by simp_all
                      contradiction
              · intro J_pow hJ_pow
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h9 : 9 ≤ op.toNat := by c0_bv_omega
                      have h15 : op.toNat ≤ 15 := by c0_bv_omega
                      exact ⟨rfl, by simp; omega⟩
                  · ftactic =>
                      have hgt15 : ¬ op.toNat ≤ 15 := by c0_bv_omega
                      exact ⟨rfl, by simp; omega⟩
                  · ftactic =>
                      have hlt9 : ¬ 9 ≤ op.toNat := by c0_bv_omega
                      exact ⟨rfl, by simp; omega⟩
    · intro J_17 hJ_17
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h1 : 1 ≤ op.toNat := by c0_bv_omega
            have h8 : op.toNat ≤ 8 := by c0_bv_omega
            exact ⟨rfl, by simp; omega⟩
        · ftactic =>
            have hgt8 : ¬ op.toNat ≤ 8 := by c0_bv_omega
            exact ⟨rfl, by simp; omega⟩
        · ftactic =>
            have hlt1 : ¬ 1 ≤ op.toNat := by c0_bv_omega
            exact ⟨rfl, by simp; omega⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
