/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2dHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# WP Soundness Proof for `lcnf_nat_slow` (`Runtime.Proofs.BigNum.lcnf_nat_slow`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

private theorem bv_toNat_eq_of_eq {op : BitVec 64} {k : Nat} (hk : k < 2 ^ 64 := by decide)
    (h : op = BitVec.ofNat 64 k) : op.toNat = k := by
  subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem bv_toNat_ne_of_ne {op : BitVec 64} {k : Nat}
    (h : op ≠ BitVec.ofNat 64 k) : op.toNat ≠ k :=
  fun e => h (by rw [← e]; simp)

private theorem mem_1_8 {n : Nat} (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17] := by simp; omega

private theorem not_mem_1_8 {n : Nat} (h : ¬ n ≤ 8 ∨ ¬ 1 ≤ n) :
    n ∉ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega

private theorem not_mem_arith {n : Nat} (h18 : n ∉ [1, 2, 3, 4, 5, 6, 7, 8]) (h17 : n ≠ 17) :
    n ∉ [1, 2, 3, 4, 5, 6, 7, 8, 17] := by simp [List.mem_cons] at h18 ⊢; grind

private theorem mem_9_15 {n : Nat} (h9 : 9 ≤ n) (h15 : n ≤ 15) :
    n ∈ [9, 10, 11, 12, 13, 14, 15, 19] := by simp; omega

private theorem not_mem_9_15 {n : Nat} (h : ¬ n ≤ 15 ∨ ¬ 9 ≤ n) :
    n ∉ [9, 10, 11, 12, 13, 14, 15] := by simp; omega

/-- `Γ`-parametric WP soundness proof for `lcnf_nat_slow` against `lcnfNatSlowSpec`. -/
public theorem lcnf_nat_slow_wp (Γ : Env)
    (hNatPow : Γ.Has "bn_nat_pow" bnNatPowSpec)
    (hNatGcd : Γ.Has "bn_nat_gcd" bnNatGcdSpec)
    (hNatArith : Γ.Has "lcnf_nat_arith" lcnfNatArithSpec)
    (hNatBits : Γ.Has "lcnf_nat_bits" lcnfNatBitsSpec) :
    ∀ xs m Q X, lcnfNatSlowSpec xs m Q X → Func.wp Γ lcnf_nat_slow.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X ⟨st, scr, scrLimbs, objs, R, hWf, hm, hOp⟩
  dsimp only [Func.wp, lcnf_nat_slow, lcnf_nat_slow_body]
  fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17])
  · rename_i m' hmEq hop; subst m'
    simp only [hop, ↓reduceIte] at hOp
    rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
    sym =>
      fcall hNatArith
      fstep
      ftactic => exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› (by framecalc)
  · fjoin0 (fun (m' : Mem 64) => m' = m ∧ op.toNat ∉ [1, 2, 3, 4, 5, 6, 7, 8])
    · rename_i m1 hmEq hop18; subst m1
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, by simp [bv_toNat_eq_of_eq (h := ‹_›) (k := 17)]⟩
        · ftactic =>
            have hnotArith := not_mem_arith hop18 (bv_toNat_ne_of_ne (k := 17) ‹_›)
            simp only [hnotArith, ↓reduceIte] at hOp
            fjoin0 (fun (m' : Mem 64) =>
                m' = m ∧ op.toNat ∈ [9, 10, 11, 12, 13, 14, 15, 19])
            · rename_i m2 hmEq hopB; subst m2
              simp only [hopB, ↓reduceIte] at hOp
              rcases hOp with ⟨aVal, ha, hOk, hPost⟩
              sym =>
                fcall hNatBits
                fstep
                ftactic => exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› (by framecalc)
            · fjoin0 (fun (m' : Mem 64) =>
                  m' = m ∧ op.toNat ∉ [9, 10, 11, 12, 13, 14, 15])
              · rename_i m2 hmEq hnotB; subst m2
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, by simp [bv_toNat_eq_of_eq (h := ‹_›) (k := 19)]⟩
                  · ftactic =>
                      simp only [bv_toNat_eq_of_eq (h := ‹_›) (k := 16)] at hOp
                      rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
                      sym =>
                        fcall hNatPow
                        fstep
                        ftactic => exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (by framecalc)
                  · ftactic =>
                      simp only [bv_toNat_eq_of_eq (h := ‹_›) (k := 18)] at hOp
                      rcases hOp with ⟨aVal, bVal, ha, hb, hOk, hPost⟩
                      sym =>
                        fcall hNatGcd
                        fstep
                        ftactic => exact hPost _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (by framecalc)
                  · ftactic =>
                      have hne19 := bv_toNat_ne_of_ne (k := 19) ‹_›
                      have hne16 := bv_toNat_ne_of_ne (k := 16) ‹_›
                      have hne18 := bv_toNat_ne_of_ne (k := 18) ‹_›
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnotB
                      simp only [List.mem_cons, List.not_mem_nil, or_false, hne19, hne16, hne18,
                        hnotB, ↓reduceIte] at hOp
              · sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, mem_9_15 ‹_› ‹_›⟩
                  · ftactic => exact ⟨rfl, not_mem_9_15 (Or.inl ‹_›)⟩
                  · ftactic => exact ⟨rfl, not_mem_9_15 (Or.inr ‹_›)⟩
    · sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, mem_1_8 ‹_› ‹_›⟩
        · ftactic => exact ⟨rfl, not_mem_1_8 (Or.inl ‹_›)⟩
        · ftactic => exact ⟨rfl, not_mem_1_8 (Or.inr ‹_›)⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
