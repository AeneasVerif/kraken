/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Wire
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import Init.Data.Rat.Lemmas
import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Rational Arithmetic & Separation-Logic Helpers (`GrindCheckers.Field.Proofs.Helpers`)

Pure Lean 4 core rational algebra bridging `ratOfSigned` with GCD reduction, cross-multiplication,
addition, multiplication, inversion, and exponentiation, plus `array64` slice-splitting helpers
for stack slots, `bnScrMem`, and byte-to-word conversions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 1. Pure `Rat` & `ratOfSigned` Bridge Lemmas -/

public theorem ratOfSigned_eq_divInt (isNeg : Bool) (n d : Nat) :
    ratOfSigned isNeg n d = Rat.divInt (if isNeg then -(n : Int) else (n : Int)) (d : Int) := by
  unfold ratOfSigned
  by_cases hd : d = 0
  · subst hd; simp [Rat.divInt_zero]
  · simp only [hd, ↓reduceIte]
    rw [Rat.divInt_eq_div]
    cases isNeg <;> rfl

public theorem ratOfSigned_zero_num (isNeg : Bool) (d : Nat) :
    ratOfSigned isNeg 0 d = 0 := by
  rw [ratOfSigned_eq_divInt]
  cases isNeg <;> simp

public theorem ratOfSigned_zero_inv : ratOfSigned false 0 1 = 0 := by
  rw [ratOfSigned_zero_num]

public theorem ratOfSigned_one : ratOfSigned false 1 1 = 1 := by
  rw [ratOfSigned_eq_divInt]
  exact Rat.divInt_self' (by omega)

public theorem ratOfSigned_neg (isNeg : Bool) (n d : Nat) :
    ratOfSigned (!isNeg) n d = -ratOfSigned isNeg n d := by
  rw [ratOfSigned_eq_divInt, ratOfSigned_eq_divInt, Rat.neg_divInt]
  cases isNeg <;> simp

public theorem ratOfSigned_eq_iff_cross {isNeg1 isNeg2 : Bool} {n1 d1 n2 d2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    ratOfSigned isNeg1 n1 d1 = ratOfSigned isNeg2 n2 d2 ↔
      (n1 = 0 ∧ n2 = 0) ∨ (0 < n1 ∧ 0 < n2 ∧ isNeg1 = isNeg2 ∧ n1 * d2 = n2 * d1) := by
  rw [ratOfSigned_eq_divInt, ratOfSigned_eq_divInt]
  have hd1z : (d1 : Int) ≠ 0 := by omega
  have hd2z : (d2 : Int) ≠ 0 := by omega
  rw [Rat.divInt_eq_divInt_iff hd1z hd2z]
  cases isNeg1 <;> cases isNeg2 <;> simp only [↓reduceIte, Bool.false_eq_true]
  · constructor
    · intro h
      rw [← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_inj] at h
      by_cases h0 : n1 = 0
      · subst h0
        simp only [Nat.zero_mul] at h
        exact Or.inl ⟨rfl, (Nat.mul_eq_zero.mp h.symm).resolve_right (by omega)⟩
      · have hn2 : 0 < n2 := by
          by_cases h2 : n2 = 0
          · subst h2; rw [Nat.zero_mul] at h
            exact absurd ((Nat.mul_eq_zero.mp h).resolve_right (by omega)) h0
          · exact Nat.pos_of_ne_zero h2
        exact Or.inr ⟨Nat.pos_of_ne_zero h0, hn2, trivial, h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨_, _, _, heq⟩)
      · simp
      · rw [← Int.natCast_mul, ← Int.natCast_mul, heq]
  · constructor
    · intro h
      rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul] at h
      have h1 : n1 * d2 = 0 := by omega
      have h2 : n2 * d1 = 0 := by omega
      exact Or.inl ⟨(Nat.mul_eq_zero.mp h1).resolve_right (by omega),
        (Nat.mul_eq_zero.mp h2).resolve_right (by omega)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨_, _, hne, _⟩)
      · simp
      · cases hne
  · constructor
    · intro h
      rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul] at h
      have h1 : n1 * d2 = 0 := by omega
      have h2 : n2 * d1 = 0 := by omega
      exact Or.inl ⟨(Nat.mul_eq_zero.mp h1).resolve_right (by omega),
        (Nat.mul_eq_zero.mp h2).resolve_right (by omega)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨_, _, hne, _⟩)
      · simp
      · cases hne
  · constructor
    · intro h
      rw [Int.neg_mul, Int.neg_mul, Int.neg_inj,
        ← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_inj] at h
      by_cases h0 : n1 = 0
      · subst h0
        simp only [Nat.zero_mul] at h
        exact Or.inl ⟨rfl, (Nat.mul_eq_zero.mp h.symm).resolve_right (by omega)⟩
      · have hn2 : 0 < n2 := by
          by_cases h2 : n2 = 0
          · subst h2; rw [Nat.zero_mul] at h
            exact absurd ((Nat.mul_eq_zero.mp h).resolve_right (by omega)) h0
          · exact Nat.pos_of_ne_zero h2
        exact Or.inr ⟨Nat.pos_of_ne_zero h0, hn2, trivial, h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨_, _, _, heq⟩)
      · simp
      · rw [Int.neg_mul, Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul, heq]

public theorem ratOfSigned_div_gcd (isNeg : Bool) {n d g : Nat}
    (hd : 0 < d) (hg : 0 < g) (hn_dvd : g ∣ n) (hd_dvd : g ∣ d) :
    ratOfSigned isNeg (n / g) (d / g) = ratOfSigned isNeg n d := by
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hd_dvd) hg
  rw [ratOfSigned_eq_iff_cross hdg_pos hd]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · refine Or.inr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hn_dvd) hg,
      Nat.pos_of_ne_zero hn0, rfl, ?_⟩
    calc
      (n / g) * d = (n / g) * (g * (d / g)) := by rw [Nat.mul_div_cancel' hd_dvd]
      _ = (g * (n / g)) * (d / g) := by rw [← Nat.mul_assoc, Nat.mul_comm (n / g) g, Nat.mul_assoc]
      _ = n * (d / g) := by rw [Nat.mul_div_cancel' hn_dvd]

public theorem ratOfSigned_inv (isNeg : Bool) {n d : Nat} (_hn : 0 < n) (_hd : 0 < d) :
    (ratOfSigned isNeg n d)⁻¹ = ratOfSigned isNeg d n := by
  rw [ratOfSigned_eq_divInt, ratOfSigned_eq_divInt, Rat.inv_divInt]
  cases isNeg
  · rfl
  · simp [Rat.divInt_neg']

public theorem ratOfSigned_add {isNeg1 isNeg2 : Bool} {n1 d1 n2 d2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    ratOfSigned isNeg1 n1 d1 + ratOfSigned isNeg2 n2 d2 =
      if isNeg1 == isNeg2 then
        ratOfSigned isNeg1 (n1 * d2 + n2 * d1) (d1 * d2)
      else if n2 * d1 ≤ n1 * d2 then
        ratOfSigned (if n1 * d2 == n2 * d1 then false else isNeg1)
          (n1 * d2 - n2 * d1) (d1 * d2)
      else
        ratOfSigned isNeg2 (n2 * d1 - n1 * d2) (d1 * d2) := by
  rw [ratOfSigned_eq_divInt, ratOfSigned_eq_divInt]
  have hd1z : (d1 : Int) ≠ 0 := by omega
  have hd2z : (d2 : Int) ≠ 0 := by omega
  rw [Rat.divInt_add_divInt _ _ hd1z hd2z]
  cases isNeg1 <;> cases isNeg2 <;>
    simp only [beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · rw [ratOfSigned_eq_divInt]
    simp [Int.natCast_add, Int.natCast_mul]
  · split
    · rename_i hle
      by_cases heq : n1 * d2 = n2 * d1
      · simp only [heq, ↓reduceIte, ratOfSigned_eq_divInt, Int.natCast_mul]
        have hzero : (n1 : Int) * d2 + -(n2 : Int) * d1 = 0 := by
          rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul, heq]; omega
        rw [hzero]; simp [Nat.sub_self]
      · simp only [heq, ↓reduceIte, ratOfSigned_eq_divInt]
        have hnum : ((n1 * d2 - n2 * d1 : Nat) : Int) = (n1 : Int) * d2 + -(n2 : Int) * d1 := by
          rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul]; omega
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hnum, Int.natCast_mul]
    · rename_i hnle
      rw [ratOfSigned_eq_divInt]
      have hnum : -((n2 * d1 - n1 * d2 : Nat) : Int) = (n1 : Int) * d2 + -(n2 : Int) * d1 := by
        rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul]; omega
      simp only [↓reduceIte]
      rw [hnum, Int.natCast_mul]
  · split
    · rename_i hle
      by_cases heq : n1 * d2 = n2 * d1
      · simp only [heq, ↓reduceIte, ratOfSigned_eq_divInt, Int.natCast_mul]
        have hzero : -(n1 : Int) * d2 + (n2 : Int) * d1 = 0 := by
          rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul, heq]; omega
        rw [hzero]; simp [Nat.sub_self]
      · simp only [heq, ↓reduceIte, ratOfSigned_eq_divInt]
        have hnum : -((n1 * d2 - n2 * d1 : Nat) : Int) = -(n1 : Int) * d2 + (n2 : Int) * d1 := by
          rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul]; omega
        rw [hnum, Int.natCast_mul]
    · rename_i hnle
      rw [ratOfSigned_eq_divInt]
      have hnum : ((n2 * d1 - n1 * d2 : Nat) : Int) = -(n1 : Int) * d2 + (n2 : Int) * d1 := by
        rw [Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul]; omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hnum, Int.natCast_mul]
  · rw [ratOfSigned_eq_divInt]
    simp [Int.natCast_add, Int.natCast_mul, Int.neg_mul, Int.neg_add]

public theorem ratOfSigned_add_gcd {isNeg1 isNeg2 : Bool} {n1 d1 n2 d2 g : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hg : g = Nat.gcd d1 d2) :
    let d1p := d1 / g
    let d2p := d2 / g
    let p1 := n1 * d2p
    let p2 := n2 * d1p
    let d := d1p * d2
    ratOfSigned isNeg1 n1 d1 + ratOfSigned isNeg2 n2 d2 =
      if isNeg1 == isNeg2 then
        ratOfSigned isNeg1 (p1 + p2) d
      else if p2 ≤ p1 then
        ratOfSigned (if p1 == p2 then false else isNeg1) (p1 - p2) d
      else
        ratOfSigned isNeg2 (p2 - p1) d := by
  dsimp only
  have hg_pos : 0 < g := by subst hg; exact Nat.gcd_pos_of_pos_left d2 hd1
  have hgd1 : g ∣ d1 := by subst hg; exact Nat.gcd_dvd_left d1 d2
  have hgd2 : g ∣ d2 := by subst hg; exact Nat.gcd_dvd_right d1 d2
  have hd1p : 0 < d1 / g := Nat.div_pos (Nat.le_of_dvd hd1 hgd1) hg_pos
  have hd12 : 0 < d1 * d2 := Nat.mul_pos hd1 hd2
  rw [ratOfSigned_add hd1 hd2]
  have hp1 : n1 * (d2 / g) * g = n1 * d2 := by
    rw [Nat.mul_assoc, Nat.div_mul_cancel hgd2]
  have hp2 : n2 * (d1 / g) * g = n2 * d1 := by
    rw [Nat.mul_assoc, Nat.div_mul_cancel hgd1]
  have hd_eq : (d1 / g) * d2 * g = d1 * d2 := by
    rw [Nat.mul_assoc, Nat.mul_comm d2 g, ← Nat.mul_assoc, Nat.div_mul_cancel hgd1]
  have hle_iff : n2 * (d1 / g) ≤ n1 * (d2 / g) ↔ n2 * d1 ≤ n1 * d2 := by
    rw [← Nat.mul_le_mul_right_iff hg_pos, hp1, hp2]
  have heq_iff : n1 * (d2 / g) = n2 * (d1 / g) ↔ n1 * d2 = n2 * d1 := by
    constructor
    · intro h; rw [← hp1, ← hp2, h]
    · intro h; apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hp1, hp2, h]
  have hsub1 : (n1 * (d2 / g) - n2 * (d1 / g)) * g = n1 * d2 - n2 * d1 := by
    rw [Nat.mul_sub_right_distrib, hp1, hp2]
  have hsub2 : (n2 * (d1 / g) - n1 * (d2 / g)) * g = n2 * d1 - n1 * d2 := by
    rw [Nat.mul_sub_right_distrib, hp1, hp2]
  split
  · have hm1 : g * (n1 * (d2 / g) + n2 * (d1 / g)) = n1 * d2 + n2 * d1 := by
      rw [Nat.mul_add, Nat.mul_comm g, Nat.mul_comm g, hp1, hp2]
    have hm2 : g * ((d1 / g) * d2) = d1 * d2 := by rw [Nat.mul_comm g, hd_eq]
    rw [← ratOfSigned_div_gcd isNeg1 hd12 hg_pos ⟨_, hm1.symm⟩ ⟨_, hm2.symm⟩,
      ← hm1, ← hm2, Nat.mul_div_cancel_left _ hg_pos, Nat.mul_div_cancel_left _ hg_pos]
  · split <;> rename_i hcmp
    · have hcmp' : n2 * (d1 / g) ≤ n1 * (d2 / g) := hle_iff.mpr hcmp
      simp only [hcmp', ↓reduceIte, beq_iff_eq, heq_iff]
      split <;> rename_i heq
      · simp only [heq, Nat.sub_self, ratOfSigned_zero_num]
        have heq' : n1 * (d2 / g) = n2 * (d1 / g) := heq_iff.mpr heq
        simp [heq', ratOfSigned_zero_num]
      · have hm1 : g * (n1 * (d2 / g) - n2 * (d1 / g)) = n1 * d2 - n2 * d1 := by
          rw [Nat.mul_comm g, hsub1]
        have hm2 : g * ((d1 / g) * d2) = d1 * d2 := by rw [Nat.mul_comm g, hd_eq]
        rw [← ratOfSigned_div_gcd isNeg1 hd12 hg_pos ⟨_, hm1.symm⟩ ⟨_, hm2.symm⟩,
          ← hm1, ← hm2, Nat.mul_div_cancel_left _ hg_pos, Nat.mul_div_cancel_left _ hg_pos]
    · have hncmp' : ¬ n2 * (d1 / g) ≤ n1 * (d2 / g) := fun h => hcmp (hle_iff.mp h)
      simp only [hncmp', ↓reduceIte]
      have hm1 : g * (n2 * (d1 / g) - n1 * (d2 / g)) = n2 * d1 - n1 * d2 := by
        rw [Nat.mul_comm g, hsub2]
      have hm2 : g * ((d1 / g) * d2) = d1 * d2 := by rw [Nat.mul_comm g, hd_eq]
      rw [← ratOfSigned_div_gcd isNeg2 hd12 hg_pos ⟨_, hm1.symm⟩ ⟨_, hm2.symm⟩,
        ← hm1, ← hm2, Nat.mul_div_cancel_left _ hg_pos, Nat.mul_div_cancel_left _ hg_pos]

public theorem ratOfSigned_mul {isNeg1 isNeg2 : Bool} {n1 d1 n2 d2 : Nat}
    (_hd1 : 0 < d1) (_hd2 : 0 < d2) :
    ratOfSigned isNeg1 n1 d1 * ratOfSigned isNeg2 n2 d2 =
      ratOfSigned (isNeg1 != isNeg2) (n1 * n2) (d1 * d2) := by
  rw [ratOfSigned_eq_divInt, ratOfSigned_eq_divInt, ratOfSigned_eq_divInt, Rat.divInt_mul_divInt]
  cases isNeg1 <;> cases isNeg2 <;>
    simp [Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem ratOfSigned_mul_cross_gcd {isNeg1 isNeg2 : Bool} {n1 d1 n2 d2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    let g1 := Nat.gcd n1 d2
    let g2 := Nat.gcd n2 d1
    ratOfSigned isNeg1 n1 d1 * ratOfSigned isNeg2 n2 d2 =
      ratOfSigned (isNeg1 != isNeg2) ((n1 / g1) * (n2 / g2)) ((d1 / g2) * (d2 / g1)) := by
  dsimp only
  rw [ratOfSigned_mul hd1 hd2]
  have hg1_pos : 0 < Nat.gcd n1 d2 := Nat.gcd_pos_of_pos_right n1 hd2
  have hg2_pos : 0 < Nat.gcd n2 d1 := Nat.gcd_pos_of_pos_right n2 hd1
  have h1n : Nat.gcd n1 d2 ∣ n1 := Nat.gcd_dvd_left n1 d2
  have h1d : Nat.gcd n1 d2 ∣ d2 := Nat.gcd_dvd_right n1 d2
  have h2n : Nat.gcd n2 d1 ∣ n2 := Nat.gcd_dvd_left n2 d1
  have h2d : Nat.gcd n2 d1 ∣ d1 := Nat.gcd_dvd_right n2 d1
  have hd1' : 0 < d1 / Nat.gcd n2 d1 := Nat.div_pos (Nat.le_of_dvd hd1 h2d) hg2_pos
  have hd2' : 0 < d2 / Nat.gcd n1 d2 := Nat.div_pos (Nat.le_of_dvd hd2 h1d) hg1_pos
  symm
  rw [ratOfSigned_eq_iff_cross (Nat.mul_pos hd1' hd2') (Nat.mul_pos hd1 hd2)]
  by_cases hn12 : n1 * n2 = 0
  · obtain rfl | rfl := Nat.mul_eq_zero.mp hn12
    · exact Or.inl ⟨by simp [Nat.zero_div], by simp⟩
    · exact Or.inl ⟨by simp [Nat.zero_div], by simp⟩
  · have hn1 : 0 < n1 := Nat.pos_of_ne_zero (fun h => hn12 (by simp [h]))
    have hn2 : 0 < n2 := Nat.pos_of_ne_zero (fun h => hn12 (by simp [h]))
    have hn1' : 0 < n1 / Nat.gcd n1 d2 := Nat.div_pos (Nat.le_of_dvd hn1 h1n) hg1_pos
    have hn2' : 0 < n2 / Nat.gcd n2 d1 := Nat.div_pos (Nat.le_of_dvd hn2 h2n) hg2_pos
    refine Or.inr ⟨Nat.mul_pos hn1' hn2', Nat.mul_pos hn1 hn2, rfl, ?_⟩
    have hn1_eq : Nat.gcd n1 d2 * (n1 / Nat.gcd n1 d2) = n1 := Nat.mul_div_cancel' h1n
    have hn2_eq : Nat.gcd n2 d1 * (n2 / Nat.gcd n2 d1) = n2 := Nat.mul_div_cancel' h2n
    have hd1_eq : Nat.gcd n2 d1 * (d1 / Nat.gcd n2 d1) = d1 := Nat.mul_div_cancel' h2d
    have hd2_eq : Nat.gcd n1 d2 * (d2 / Nat.gcd n1 d2) = d2 := Nat.mul_div_cancel' h1d
    calc
      (n1 / Nat.gcd n1 d2 * (n2 / Nat.gcd n2 d1)) * (d1 * d2)
        = (n1 / Nat.gcd n1 d2 * (n2 / Nat.gcd n2 d1)) *
            ((Nat.gcd n2 d1 * (d1 / Nat.gcd n2 d1)) * (Nat.gcd n1 d2 * (d2 / Nat.gcd n1 d2))) := by
          rw [hd1_eq, hd2_eq]
      _ = ((Nat.gcd n1 d2 * (n1 / Nat.gcd n1 d2)) * (Nat.gcd n2 d1 * (n2 / Nat.gcd n2 d1))) *
            (d1 / Nat.gcd n2 d1 * (d2 / Nat.gcd n1 d2)) := by ac_rfl
      _ = n1 * n2 * (d1 / Nat.gcd n2 d1 * (d2 / Nat.gcd n1 d2)) := by
          rw [hn1_eq, hn2_eq]

public theorem ratOfSigned_pow (isNeg : Bool) {n d : Nat} (hd : 0 < d) : ∀ k : Nat,
    (ratOfSigned isNeg n d) ^ k =
      if k = 0 then 1
      else ratOfSigned (if decide (k % 2 = 1) then isNeg else false) (n ^ k) (d ^ k)
  | 0 => by simp
  | k + 1 => by
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [Rat.pow_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [ratOfSigned_eq_divInt]
    · have ih := ratOfSigned_pow isNeg (n := n) (d := d) hd k
      have hkne : k ≠ 0 := Nat.ne_of_gt hkpos
      simp only [hkne, ↓reduceIte] at ih
      rw [ih, ratOfSigned_mul (Nat.pow_pos hd) hd]
      simp only [hk, ↓reduceIte, Nat.pow_succ]
      congr 1
      by_cases hm : k % 2 = 1
      · have hm1 : (k + 1) % 2 ≠ 1 := by omega
        simp only [hm, hm1, decide_true, decide_false, ↓reduceIte]
        cases isNeg <;> simp
      · have hm1 : (k + 1) % 2 = 1 := by omega
        simp only [hm, hm1, decide_false, decide_true, ↓reduceIte]
        cases isNeg <;> simp

/-! ## 2. Pure Word, Byte, and `array64` Splitting Helpers -/

private theorem littleEndian_eq_bytesToNatLE : ∀ bs : List UInt8,
    littleEndian bs = bytesToNatLE bs
  | [] => rfl
  | _ :: bs => by
    simp only [littleEndian, bytesToNatLE, littleEndian_eq_bytesToNatLE bs]

public theorem bytes_to_array64_field {a : BitVec 64} {bs : List UInt8} {k : Nat}
    (hlen : bs.length = 8 * k) (hfit : 8 * k ≤ 2 ^ 64) :
    ∃ words : List (BitVec 64),
      words.length = k ∧
      limbsVal words = littleEndian bs ∧
      bytes a bs = array64 a words := by
  have h := bytes_eq_array64_of_len_mul8 (a := a) hlen hfit
  rw [← littleEndian_eq_bytesToNatLE] at h
  exact ⟨_, h.1, h.2.2.1, h.2.2.2⟩

private theorem region_to_array64_pad {a : BitVec 64} {len : Nat}
    (hlen : len < 2 ^ 64) {m : Mem 64} (hm : region a len m) :
    ∃ (xs : List (BitVec 64)) (tailLen : Nat),
      xs.length = len / 8 ∧ len = 8 * (len / 8) + tailLen ∧
      (array64 a xs ⋆ region (a + BitVec.ofNat 64 (8 * (len / 8))) tailLen) m := by
  let k := len / 8
  let rem := len % 8
  have hsum : len = 8 * k + rem := by omega
  have hsplit : region a len = (region a (8 * k) ⋆ region (a + BitVec.ofNat 64 (8 * k)) rem) := by
    conv => lhs; rw [hsum]
    exact region_split (by omega)
  rw [hsplit] at hm
  obtain ⟨xs, hres⟩ := sep_ex_l.mp (sep_mono (fun _ => region_to_array64 k (by omega)) hm)
  obtain ⟨hxl, ha⟩ := sep_pure_l.mp hres
  exact ⟨xs, rem, hxl, hsum, ha⟩

public theorem array64_extract_range (a : BitVec 64) (xs : List (BitVec 64)) (off len : Nat)
    (hoff : off + len ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take off) ⋆
        array64 (a + BitVec.ofNat 64 (8 * off)) (xs.extract off (off + len)) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len))) := by
  have hsplit := array64_split3 a xs off len hoff
  have hex : (xs.drop off).take len = xs.extract off (off + len) := by
    simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  rwa [hex] at hsplit

public theorem array64_join_range (a : BitVec 64) (xs pre mid post : List (BitVec 64))
    (off len : Nat) (_hpre : pre = xs.take off) (hpost : post = xs.drop (off + len))
    (hpreL : pre.length = off) (hmidL : mid.length = len)
    (hm_len : off + len ≤ xs.length) :
    let xs' := pre ++ mid ++ post
    xs'.length = xs.length ∧
    xs'.extract off (off + len) = mid ∧
    (array64 a pre ⋆ array64 (a + BitVec.ofNat 64 (8 * off)) mid ⋆
      array64 (a + BitVec.ofNat 64 (8 * (off + len))) post) =
      array64 a xs' := by
  dsimp only
  have hdropL : post.length = xs.length - (off + len) := by rw [hpost, List.length_drop]
  have hlen' : (pre ++ mid ++ post).length = xs.length := by
    simp [hpreL, hmidL, hdropL]; omega
  have hex' : (pre ++ mid ++ post).extract off (off + len) = mid := by
    simp only [List.extract_eq_take_drop, List.append_assoc]
    rw [List.drop_append, List.drop_of_length_le (by omega),
      show off - pre.length = 0 by omega, List.nil_append, List.drop_zero,
      List.take_append_of_le_length (by omega), Nat.add_sub_cancel_left,
      List.take_of_length_le (by omega)]
  refine ⟨hlen', hex', ?_⟩
  rw [array64_append, array64_append, List.length_append, hpreL, hmidL, Nat.mul_add]

public theorem bnScrMem_intro_any {scrBase : BitVec 64}
    {p1 p2 t1 t2 ga gb q r g : List (BitVec 64)} {m : Mem 64}
    (hwf : BnScrWf p1 p2 t1 t2 ga gb q r g)
    (hm : bnScrMem scrBase p1 p2 t1 t2 ga gb q r g m) :
    bnScrAny scrBase m :=
  ⟨p1, p2, t1, t2, ga, gb, q, r, g, hwf, hm⟩

private theorem array64_split2' (a : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k)) :=
  array64_split2 a xs k hk

private theorem bn_work_split {workPtr : BitVec 64} {wXs : List (BitVec 64)}
    (hlen : 7335 ≤ wXs.length) {m : Mem 64} (hm : array64 workPtr wXs m) :
    ∃ (lhsSave p1 p2 t1 t2 ga gb q r g stkXs tail : List (BitVec 64)),
      lhsSave.length = 99 ∧ BnScrWf p1 p2 t1 t2 ga gb q r g ∧
      stkXs.length = 6336 ∧ tail.length = wXs.length - 7335 ∧
      wXs = lhsSave ++ p1 ++ p2 ++ t1 ++ t2 ++ ga ++ gb ++ q ++ r ++ g ++ stkXs ++ tail ∧
      (array64 workPtr lhsSave ⋆
        bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆
        array64 (workPtr + 7992#64) stkXs ⋆
        array64 (workPtr + 58680#64) tail) m := by
  have h1 : 99 ≤ wXs.length := by omega
  let lhsSave := wXs.take 99
  let r1 := wXs.drop 99
  have hr1 : r1.length = wXs.length - 99 := List.length_drop
  let p1 := r1.take 100; let r2 := r1.drop 100
  let p2 := r2.take 100; let r3 := r2.drop 100
  let t1 := r3.take 100; let r4 := r3.drop 100
  let t2 := r4.take 100; let r5 := r4.drop 100
  let ga := r5.take 100; let r6 := r5.drop 100
  let gb := r6.take 100; let r7 := r6.drop 100
  let q := r7.take 100; let r8 := r7.drop 100
  let r := r8.take 100; let r9 := r8.drop 100
  let g := r9.take 100; let r10 := r9.drop 100
  let stkXs := r10.take 6336; let tail := r10.drop 6336
  have hr2 : r2.length = wXs.length - 199 := by simp [r2, hr1]; omega
  have hr3 : r3.length = wXs.length - 299 := by simp [r3, hr2]; omega
  have hr4 : r4.length = wXs.length - 399 := by simp [r4, hr3]; omega
  have hr5 : r5.length = wXs.length - 499 := by simp [r5, hr4]; omega
  have hr6 : r6.length = wXs.length - 599 := by simp [r6, hr5]; omega
  have hr7 : r7.length = wXs.length - 699 := by simp [r7, hr6]; omega
  have hr8 : r8.length = wXs.length - 799 := by simp [r8, hr7]; omega
  have hr9 : r9.length = wXs.length - 899 := by simp [r9, hr8]; omega
  have hr10 : r10.length = wXs.length - 999 := by simp [r10, hr9]; omega
  rw [array64_split2' workPtr wXs 99 h1] at hm
  rw [array64_split2' _ r1 100 (by omega)] at hm
  rw [array64_split2' _ r2 100 (by omega)] at hm
  rw [array64_split2' _ r3 100 (by omega)] at hm
  rw [array64_split2' _ r4 100 (by omega)] at hm
  rw [array64_split2' _ r5 100 (by omega)] at hm
  rw [array64_split2' _ r6 100 (by omega)] at hm
  rw [array64_split2' _ r7 100 (by omega)] at hm
  rw [array64_split2' _ r8 100 (by omega)] at hm
  rw [array64_split2' _ r9 100 (by omega)] at hm
  rw [array64_split2' _ r10 6336 (by omega)] at hm
  refine ⟨lhsSave, p1, p2, t1, t2, ga, gb, q, r, g, stkXs, tail,
    List.length_take_of_le (by omega),
    ⟨List.length_take_of_le (by omega), List.length_take_of_le (by omega),
     List.length_take_of_le (by omega), List.length_take_of_le (by omega),
     List.length_take_of_le (by omega), List.length_take_of_le (by omega),
     List.length_take_of_le (by omega), List.length_take_of_le (by omega),
     List.length_take_of_le (by omega)⟩,
    List.length_take_of_le (by omega), by simp [tail, hr10]; omega, ?_, ?_⟩
  · simp only [List.append_assoc, stkXs, tail, g, r, q, gb, ga, t2, t1, p2, p1, lhsSave,
      List.take_append_drop, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
  · unfold bnScrMem
    simpa only [ptr_add_nat_bn, sep_assoc] using hm

private theorem bn_work_join {workPtr : BitVec 64} {n : Nat}
    {lhsSave p1 p2 t1 t2 ga gb q r g stkXs tail : List (BitVec 64)} {m : Mem 64}
    (hl : lhsSave.length = 99) (hwf : BnScrWf p1 p2 t1 t2 ga gb q r g)
    (hs : stkXs.length = 6336) (ht : tail.length = n - 7335) (hn : 7335 ≤ n)
    (hm : (array64 workPtr lhsSave ⋆
      bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆
      array64 (workPtr + 7992#64) stkXs ⋆
      array64 (workPtr + 58680#64) tail) m) :
    ∃ wXs' : List (BitVec 64), wXs'.length = n ∧ array64 workPtr wXs' m := by
  rcases hwf with ⟨hp1, hp2, ht1, ht2, hga, hgb, hq, hr, hg⟩
  refine ⟨lhsSave ++ p1 ++ p2 ++ t1 ++ t2 ++ ga ++ gb ++ q ++ r ++ g ++ stkXs ++ tail,
    by simp [hl, hp1, hp2, ht1, ht2, hga, hgb, hq, hr, hg, hs, ht]; omega, ?_⟩
  unfold bnScrMem at hm
  simp only [List.append_assoc, array64_append, hl, hp1, hp2, ht1, ht2, hga, hgb, hq, hr, hg, hs,
    ptr_add_nat_bn]
  simpa only [ptr_add_nat_bn, sep_assoc] using hm

/-! ## 3. Stream, Stack, and PolyQ Helpers -/

private theorem limbsVal_drop (xs : List (BitVec 64)) (k : Nat) :
    limbsVal (xs.drop k) = limbsVal xs >>> (64 * k) := by
  conv => rhs; rw [← List.take_append_drop k xs, limbsVal_append]
  rw [Nat.shiftRight_eq_div_pow]
  by_cases hk : k ≤ xs.length
  · have hl : (xs.take k).length = k := List.length_take_of_le hk
    have hlt := limbsVal_lt_pow (xs.take k)
    rw [hl] at hlt ⊢
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, Nat.zero_add]
  · have hnil : xs.drop k = [] := List.drop_of_length_le (Nat.le_of_not_le hk)
    have ht : xs.take k = xs := List.take_of_length_le (Nat.le_of_not_le hk)
    have hlt := Nat.lt_of_lt_of_le (limbsVal_lt_pow xs)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 (Nat.le_of_not_le hk)))
    rw [hnil, ht, limbsVal_nil, Nat.mul_zero, Nat.add_zero, Nat.div_eq_of_lt hlt]

private theorem limbsVal_take (xs : List (BitVec 64)) (k : Nat) :
    limbsVal (xs.take k) = limbsVal xs % 2 ^ (64 * k) := by
  conv => rhs; rw [← List.take_append_drop k xs, limbsVal_append]
  by_cases hk : k ≤ xs.length
  · have hl : (xs.take k).length = k := List.length_take_of_le hk
    have hlt := limbsVal_lt_pow (xs.take k)
    rw [hl] at hlt ⊢
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · have hnil : xs.drop k = [] := List.drop_of_length_le (Nat.le_of_not_le hk)
    have ht : xs.take k = xs := List.take_of_length_le (Nat.le_of_not_le hk)
    have hlt := Nat.lt_of_lt_of_le (limbsVal_lt_pow xs)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 (Nat.le_of_not_le hk)))
    rw [hnil, ht, limbsVal_nil, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hlt]

public theorem limbsVal_extract (xs : List (BitVec 64)) (i k : Nat) :
    limbsVal (xs.extract i (i + k)) = (limbsVal xs >>> (64 * i)) % 2 ^ (64 * k) := by
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, limbsVal_take, limbsVal_drop]

public theorem limbsVal_elem_toNat {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    xs[i]!.toNat = (limbsVal xs >>> (64 * i)) &&& mask64 := by
  have hex : xs.extract i (i + 1) = [xs[i]] := by
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left,
      List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
  have h1 := limbsVal_extract xs i 1
  rw [hex, limbsVal_singleton, Nat.mul_one] at h1
  rw [getElem!_pos xs i hi, show mask64 = 2 ^ 64 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact h1

public theorem limbsVal_slice_eq_getElem {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    (limbsVal xs >>> (64 * i)) &&& mask64 = xs[i]!.toNat :=
  (limbsVal_elem_toNat hi).symm

private theorem limbsVal_bytes_of_mul8 {a : BitVec 64} {bs : List UInt8} {k : Nat}
    (hlen : bs.length = 8 * k) (hfit : 8 * k ≤ 2 ^ 64) :
    ∃ wXs : List (BitVec 64),
      wXs.length = k ∧ limbsVal wXs = littleEndian bs ∧ bytes a bs = array64 a wXs :=
  bytes_to_array64_field hlen hfit

public theorem i64StackInv_get {xs : List (BitVec 64)} {sp : Nat} {rstk : List Rat}
    (hinv : I64StackInv xs sp rstk) {idx : Nat} (hi : idx < sp) :
    I64SlotInv xs[3 * idx]! xs[3 * idx + 1]! xs[3 * idx + 2]! rstk[sp - 1 - idx]! :=
  hinv.2.2 idx hi

public theorem i64StackInv_top {xs : List (BitVec 64)} {sp : Nat} {a : Rat} {rest : List Rat}
    (hsp : 1 ≤ sp) (hinv : I64StackInv xs sp (a :: rest)) :
    I64SlotInv xs[3 * (sp - 1)]! xs[3 * (sp - 1) + 1]! xs[3 * (sp - 1) + 2]! a := by
  have h := hinv.2.2 (sp - 1) (by omega)
  have hidx : sp - 1 - (sp - 1) = 0 := by omega
  simpa [hidx] using h

public theorem i64StackInv_write_range {xs xs' : List (BitVec 64)} {sp : Nat}
    {r0 : Rat} {rest : List Rat} {q' : Rat}
    (hsp : 1 ≤ sp) (hinv : I64StackInv xs sp (r0 :: rest))
    (hlen : xs'.length = xs.length)
    (hpres : ∀ j, j < 3 * (sp - 1) → xs'[j]! = xs[j]!)
    (htop : I64SlotInv xs'[3 * (sp - 1)]! xs'[3 * (sp - 1) + 1]! xs'[3 * (sp - 1) + 2]! q') :
    I64StackInv xs' sp (q' :: rest) := by
  have hlen0 := hinv.1
  refine ⟨by omega, by simpa using hinv.2.1, ?_⟩
  intro i hi
  by_cases heq : i = sp - 1
  · subst heq
    have hidx : sp - 1 - (sp - 1) = 0 := by omega
    simpa [hidx] using htop
  · have hlt : i < sp - 1 := by omega
    have hj0 : 3 * i < 3 * (sp - 1) := by omega
    have hj1 : 3 * i + 1 < 3 * (sp - 1) := by omega
    have hj2 : 3 * i + 2 < 3 * (sp - 1) := by omega
    rw [hpres _ hj0, hpres _ hj1, hpres _ hj2]
    have h := hinv.2.2 i (by omega)
    have hge : 1 ≤ sp - 1 - i := by omega
    have hp : (r0 :: rest)[sp - 1 - i]! = (q' :: rest)[sp - 1 - i]! := by
      cases hd : sp - 1 - i with
      | zero => omega
      | succ d => rfl
    rwa [← hp]

public theorem i64StackInv_push {xs xs' : List (BitVec 64)} {sp : Nat}
    {rstk : List Rat} {q' : Rat}
    (hfit : 3 * (sp + 1) ≤ xs'.length) (hinv : I64StackInv xs sp rstk)
    (hpres : ∀ j, j < 3 * sp → xs'[j]! = xs[j]!)
    (htop : I64SlotInv xs'[3 * sp]! xs'[3 * sp + 1]! xs'[3 * sp + 2]! q') :
    I64StackInv xs' (sp + 1) (q' :: rstk) := by
  refine ⟨hfit, by simp [hinv.2.1], ?_⟩
  intro i hi
  by_cases heq : i = sp
  · subst heq
    have hidx : i + 1 - 1 - i = 0 := by omega
    rw [hidx]
    exact htop
  · have hlt : i < sp := by omega
    have hj0 : 3 * i < 3 * sp := by omega
    have hj1 : 3 * i + 1 < 3 * sp := by omega
    have hj2 : 3 * i + 2 < 3 * sp := by omega
    rw [hpres _ hj0, hpres _ hj1, hpres _ hj2]
    have h := hinv.2.2 i hlt
    have hidx : sp + 1 - 1 - i = (sp - 1 - i) + 1 := by omega
    rw [hidx]
    exact h

public theorem bnStackInv_push {xs xs' : List (BitVec 64)} {sp : Nat}
    {rstk : List Rat} {q' : Rat}
    (hsp : sp < 64) (hinv : BnStackInv xs sp rstk) (hlen : xs'.length = 6336)
    (hpres : ∀ i, i < sp → xs'.extract (99 * i) (99 * i + 99) = xs.extract (99 * i) (99 * i + 99))
    (htop : BnSlotInv (xs'.extract (99 * sp) (99 * sp + 99)) q') :
    BnStackInv xs' (sp + 1) (q' :: rstk) := by
  refine ⟨hlen, by omega, by simp [hinv.2.2.1], ?_⟩
  intro i hi
  by_cases heq : i = sp
  · subst heq
    have hidx : i + 1 - 1 - i = 0 := by omega
    rw [hidx]
    exact htop
  · have hlt : i < sp := by omega
    rw [hpres i hlt]
    have h := hinv.2.2.2 i hlt
    have hidx : sp + 1 - 1 - i = (sp - 1 - i) + 1 := by omega
    rw [hidx]
    exact h

public theorem bnStackInv_replace_top {xs xs' : List (BitVec 64)} {sp : Nat}
    {r0 : Rat} {rest : List Rat} {q' : Rat}
    (hsp : 1 ≤ sp) (hinv : BnStackInv xs sp (r0 :: rest)) (hlen : xs'.length = 6336)
    (hpres : ∀ i, i < sp - 1 →
      xs'.extract (99 * i) (99 * i + 99) = xs.extract (99 * i) (99 * i + 99))
    (htop : BnSlotInv (xs'.extract (99 * (sp - 1)) (99 * (sp - 1) + 99)) q') :
    BnStackInv xs' sp (q' :: rest) := by
  refine ⟨hlen, hinv.2.1, by simpa using hinv.2.2.1, ?_⟩
  intro i hi
  by_cases heq : i = sp - 1
  · subst heq
    have hidx : sp - 1 - (sp - 1) = 0 := by omega
    simpa [hidx] using htop
  · have hlt : i < sp - 1 := by omega
    rw [hpres i hlt]
    have h := hinv.2.2.2 i (by omega)
    have hge : 1 ≤ sp - 1 - i := by omega
    have hp : (r0 :: rest)[sp - 1 - i]! = (q' :: rest)[sp - 1 - i]! := by
      cases hd : sp - 1 - i with
      | zero => omega
      | succ d => rfl
    rwa [← hp]

public theorem bnStackInv_pop2_replace {xs xs' : List (BitVec 64)} {sp : Nat}
    {b a : Rat} {rest : List Rat} {q' : Rat}
    (hsp : 2 ≤ sp) (hinv : BnStackInv xs sp (b :: a :: rest)) (hlen : xs'.length = 6336)
    (hpres : ∀ i, i < sp - 2 →
      xs'.extract (99 * i) (99 * i + 99) = xs.extract (99 * i) (99 * i + 99))
    (htop : BnSlotInv (xs'.extract (99 * (sp - 2)) (99 * (sp - 2) + 99)) q') :
    BnStackInv xs' (sp - 1) (q' :: rest) := by
  have hsp64 := hinv.2.1
  refine ⟨hlen, by omega, by have := hinv.2.2.1; simp at this; simp; omega, ?_⟩
  intro i hi
  by_cases heq : i = sp - 2
  · subst heq
    have hidx : sp - 1 - 1 - (sp - 2) = 0 := by omega
    simpa [hidx] using htop
  · have hlt : i < sp - 2 := by omega
    rw [hpres i hlt]
    have h := hinv.2.2.2 i (by omega)
    have hge : 2 ≤ sp - 1 - i := by omega
    have hidx1 : sp - 1 - 1 - i = (sp - 1 - i) - 1 := by omega
    have hp : (b :: a :: rest)[sp - 1 - i]! = (q' :: rest)[sp - 1 - 1 - i]! := by
      rw [hidx1]
      cases hd : sp - 1 - i with
      | zero => omega
      | succ d =>
        cases d with
        | zero => omega
        | succ d2 => rfl
    rwa [← hp]

public theorem bnStackInv_get {xs : List (BitVec 64)} {sp : Nat} {rstk : List Rat}
    (hinv : BnStackInv xs sp rstk) {idx : Nat} (hi : idx < sp) :
    BnSlotInv (xs.extract (99 * idx) (99 * idx + 99)) rstk[sp - 1 - idx]! :=
  hinv.2.2.2 idx hi

private theorem signed128Val_neg (s lo hi : BitVec 64)
    (hs : s = 0#64 ∨ s = 1#64) :
    signed128Val (if lo = 0#64 && hi = 0#64 then 0#64 else 1#64 - s) lo hi =
      -signed128Val s lo hi := by
  unfold signed128Val
  by_cases hz : (lo = 0#64 && hi = 0#64) = true
  · simp [hz]
  · simp only [hz, ↓reduceIte, Bool.false_eq_true]
    rcases hs with rfl | rfl <;> simp

public theorem pqTermsOfWords_take_eq {N : Nat} {xs : List (BitVec 64)}
    (hN : 4 * N ≤ xs.length) :
    ∀ {xs' : List (BitVec 64)}, xs'.length = xs.length →
    (∀ k, k < 4 * N → xs'[k]! = xs[k]!) →
    pqTermsOfWords N xs' = pqTermsOfWords N xs := by
  induction N generalizing xs with
  | zero => intro _ _ _; rfl
  | succ N ih =>
    intro xs' hlen hpres
    cases xs with
    | nil => simp at hN
    | cons m r1 => cases r1 with
      | nil => simp at hN; omega
      | cons s r2 => cases r2 with
        | nil => simp at hN; omega
        | cons lo r3 => cases r3 with
          | nil => simp at hN; omega
          | cons hi rest =>
            cases xs' with
            | nil => simp at hlen
            | cons m' r1' => cases r1' with
              | nil => simp at hlen
              | cons s' r2' => cases r2' with
                | nil => simp at hlen
                | cons lo' r3' => cases r3' with
                  | nil => simp at hlen
                  | cons hi' rest' =>
                    have hm : m' = m := by simpa using hpres 0 (by omega)
                    have hs : s' = s := by simpa using hpres 1 (by omega)
                    have hlo : lo' = lo := by simpa using hpres 2 (by omega)
                    have hhi : hi' = hi := by simpa using hpres 3 (by omega)
                    subst hm; subst hs; subst hlo; subst hhi
                    simp only [pqTermsOfWords]
                    congr 1
                    refine ih (by simp at hN; omega) (by simp at hlen; exact hlen) ?_
                    intro k hk
                    simpa using hpres (k + 4) (by omega)

/-! ## 4. Shared `stepRpnRat` & BitVec Index Helpers (`I64TopProofs` / `BnEvalTopProofs`) -/

private theorem rat_add_neg_eq_sub (a b : Rat) : a + -b = a - b := by
  simp only [Rat.add_def, Rat.sub_def, Rat.neg_num, Rat.neg_den, Int.neg_mul, Int.sub_eq_add_neg]

public theorem bv64_toInt_nonneg_of_msb0 (ew : BitVec 64) (h : ew >>> 63#64 = 0#64) :
    0 ≤ ew.toInt := by
  have ht := congrArg BitVec.toNat h
  change (ew >>> (63#64 : BitVec 64).toNat).toNat = 0 at ht
  rw [BitVec.toNat_ushiftRight, show (63#64 : BitVec 64).toNat = 63 from rfl,
    Nat.shiftRight_eq_div_pow] at ht
  have hlt : ew.toNat < 2 ^ 63 := (Nat.div_eq_zero_iff.mp ht).resolve_left (by decide)
  rw [BitVec.toInt_eq_toNat_cond]
  simp [show 2 * ew.toNat < 2 ^ 64 by omega]

public theorem bv64_add1_toNat_of_lt {a : BitVec 64} {n : Nat}
    (hlt : a.toNat < n) (hn : n < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt hn)]

public theorem bv64_sub1_toNat_of_pos {a : BitVec 64} (h : 1 ≤ a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ a.toNat from h)),
    show (1#64 : BitVec 64).toNat = 1 from rfl]

public theorem stepRpnRat_lt1 {rem s : Nat} {stk : List Rat} (h : rem < 1) :
    stepRpnRat rem s stk = none := by
  unfold stepRpnRat; exact ite_eq_left h

public theorem stepRpnRat_tag_default {rem s : Nat} {stk : List Rat}
    (h1 : 1 ≤ rem) (htag : 12 ≤ (s &&& mask64) &&& 255) :
    stepRpnRat rem s stk = none := by
  unfold stepRpnRat
  rw [ite_eq_right (Nat.not_lt.mpr h1)]
  dsimp only
  match (s &&& mask64) &&& 255, htag with
  | n + 12, _ => rfl

public theorem bv64_word_tag_eq {wXs : List (BitVec 64)} {pos ld tag : BitVec 64} {k : Nat}
    (hposLt : pos.toNat < wXs.length) (hld : ld = wXs[pos.toNat]!)
    (htag : tag = ld &&& 255#64) (heq : tag = BitVec.ofNat 64 k) (hk : k < 256) :
    (limbsVal wXs >>> (64 * pos.toNat) &&& mask64) &&& 255 = k := by
  rw [limbsVal_slice_eq_getElem hposLt, ← hld]
  have ht := congrArg BitVec.toNat (htag.symm.trans heq)
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 255 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))] at ht
  exact ht

private theorem shift_drop_one_pos (n pos : Nat) :
    (n >>> (64 * pos)) >>> 64 = n >>> (64 * (pos + 1)) := by
  rw [← Nat.shiftRight_add, show 64 * pos + 64 = 64 * (pos + 1) by omega]

public theorem stepRpnRat_at_pos_tag01 {wXs : List (BitVec 64)} {pos pos1 ld tag : BitVec 64}
    {b a : Rat} {restR : List Rat}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (htag01 : tag = 0#64 ∨ tag = 1#64) :
    stepRpnRat (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) (b :: a :: restR) =
      some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
        (a + (if tag = 1#64 then -b else b)) :: restR) := by
  have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
  have hrem : ¬ wXs.length - pos.toNat < 1 := by omega
  have hsub : wXs.length - pos.toNat - 1 = wXs.length - pos1.toNat := by omega
  rcases htag01 with heq0 | heq1
  · have htw := bv64_word_tag_eq hposLt hld htag heq0 (by decide)
    rw [ite_eq_right (by rw [heq0]; decide)]
    unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only
    rw [htw, hsub, hpos1N, shift_drop_one_pos]; rfl
  · have htw := bv64_word_tag_eq hposLt hld htag heq1 (by decide)
    rw [ite_eq_left heq1, rat_add_neg_eq_sub]
    unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only
    rw [htw, hsub, hpos1N, shift_drop_one_pos]; rfl

public theorem stepRpnRat_at_pos_tag23 {wXs : List (BitVec 64)} {pos pos1 ld tag : BitVec 64}
    {b a : Rat} {restR : List Rat}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64) (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (htag23 : tag = 2#64 ∨ tag = 3#64) (hbnz : tag = 3#64 → b ≠ 0) :
    stepRpnRat (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) (b :: a :: restR) =
      some (wXs.length - pos1.toNat, limbsVal wXs >>> (64 * pos1.toNat),
        (a * (if tag = 3#64 then b⁻¹ else b)) :: restR) := by
  have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
  have hrem : ¬ wXs.length - pos.toNat < 1 := by omega
  have hsub : wXs.length - pos.toNat - 1 = wXs.length - pos1.toNat := by omega
  rcases htag23 with heq2 | heq3
  · have htw := bv64_word_tag_eq hposLt hld htag heq2 (by decide)
    rw [ite_eq_right (by rw [heq2]; decide)]
    unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only
    rw [htw, hsub, hpos1N, shift_drop_one_pos]; rfl
  · have htw := bv64_word_tag_eq hposLt hld htag heq3 (by decide)
    rw [ite_eq_left heq3, ← Rat.div_def]
    unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only
    rw [htw]
    change (if (b == 0) = true then none
      else some (wXs.length - pos.toNat - 1, (limbsVal wXs >>> (64 * pos.toNat)) >>> 64,
        (a / b) :: restR)) = _
    rw [beq_false_of_ne (hbnz heq3), ite_eq_right (by decide), hsub, hpos1N, shift_drop_one_pos]

public theorem stepRpnRat_at_pos_tag67 {wXs : List (BitVec 64)}
    {pos pos1 ld tag expAbs : BitVec 64} {a baseQ : Rat} {restR : List Rat}
    (hposLt : pos.toNat < wXs.length) (hwLen : wXs.length < 2 ^ 64)
    (hpos1 : pos1 = pos + 1#64) (hpos1Lt : pos1.toNat < wXs.length)
    (hld : ld = wXs[pos.toNat]!) (htag : tag = ld &&& 255#64)
    (htag67 : tag = 6#64 ∨ tag = 7#64)
    (hcase6 : tag = 6#64 → expAbs = wXs[pos1.toNat]! ∧ baseQ = a)
    (hcase7 : tag = 7#64 →
      ¬ ((wXs[pos1.toNat]!).toInt < 0 ∧ a = 0) ∧
      baseQ ^ expAbs.toNat = a ^ (wXs[pos1.toNat]!).toInt) :
    stepRpnRat (wXs.length - pos.toNat) (limbsVal wXs >>> (64 * pos.toNat)) (a :: restR) =
      some (wXs.length - (pos1 + 1#64).toNat, limbsVal wXs >>> (64 * (pos1 + 1#64).toNat),
        (baseQ ^ expAbs.toNat) :: restR) := by
  have hpos1N : pos1.toNat = pos.toNat + 1 := hpos1 ▸ bv64_add1_toNat_of_lt hposLt hwLen
  have hpos2N : (pos1 + 1#64).toNat = pos.toNat + 2 := by
    rw [bv64_add1_toNat_of_lt hpos1Lt hwLen, hpos1N]
  have hewW : ((limbsVal wXs >>> (64 * pos.toNat) >>> 64) &&& mask64) =
      (wXs[pos1.toNat]!).toNat := by
    rw [shift_drop_one_pos, ← hpos1N, limbsVal_slice_eq_getElem hpos1Lt]
  have hrem1 : ¬ wXs.length - pos.toNat < 1 := by omega
  have hrem2 : ¬ wXs.length - pos.toNat - 1 < 1 := by omega
  have hsub2 : wXs.length - pos.toNat - 1 - 1 = wXs.length - (pos1 + 1#64).toNat := by omega
  have hsh2 : (limbsVal wXs >>> (64 * pos.toNat)) >>> 64 >>> 64 =
      limbsVal wXs >>> (64 * (pos1 + 1#64).toNat) := by
    rw [shift_drop_one_pos, shift_drop_one_pos, hpos2N]
  unfold stepRpnRat; rw [ite_eq_right hrem1]; dsimp only
  rcases htag67 with heq6 | heq7
  · have htw := bv64_word_tag_eq hposLt hld htag heq6 (by decide)
    have ⟨hexp, hbase⟩ := hcase6 heq6
    rw [htw]
    change (if wXs.length - pos.toNat - 1 < 1 then none else
      some (wXs.length - pos.toNat - 1 - 1,
        (limbsVal wXs >>> (64 * pos.toNat)) >>> 64 >>> 64,
        (a ^ (((limbsVal wXs >>> (64 * pos.toNat)) >>> 64) &&& mask64)) :: restR)) = _
    rw [ite_eq_right hrem2, hsub2, hsh2, hewW, hexp, hbase]
  · have htw := bv64_word_tag_eq hposLt hld htag heq7 (by decide)
    have ⟨hdiv, hpow⟩ := hcase7 heq7
    have hewBV : BitVec.ofNat 64 (((limbsVal wXs >>> (64 * pos.toNat)) >>> 64) &&& mask64) =
        wXs[pos1.toNat]! := by
      apply BitVec.eq_of_toNat_eq
      rw [hewW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wXs[pos1.toNat]!).isLt]
    rw [htw]
    change (if wXs.length - pos.toNat - 1 < 1 then none else
      if (decide ((BitVec.ofNat 64 (((limbsVal wXs >>> (64 * pos.toNat)) >>> 64) &&&
          mask64)).toInt < 0) && (a == 0)) = true then none
      else some (wXs.length - pos.toNat - 1 - 1,
        (limbsVal wXs >>> (64 * pos.toNat)) >>> 64 >>> 64,
        (a ^ (BitVec.ofNat 64 (((limbsVal wXs >>> (64 * pos.toNat)) >>> 64) &&&
          mask64)).toInt) :: restR)) = _
    rw [ite_eq_right hrem2, hewBV]
    have hcond : (decide ((wXs[pos1.toNat]!).toInt < 0) && (a == 0)) = false := by
      cases hlt : decide ((wXs[pos1.toNat]!).toInt < 0)
      · rfl
      · simp only [Bool.true_and]
        exact beq_false_of_ne (fun ha0 => hdiv ⟨of_decide_eq_true hlt, ha0⟩)
    rw [hcond, ite_eq_right (by decide), hsub2, hsh2, hpow]

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
