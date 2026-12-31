/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact Univariate `ℤ[x]` Algebra, Square-Free, Cauchy Bound, Sturm, & `VkAlgReal` Bridges
  (`BRep/Proofs/VKernelAlgPolyMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `100%` `#assert_std3`) mathematical bridge theorems backing
Tier-1 functional `byteSem` proofs across all Layer-2 functions:
1. Pointwise `ℤ[x]` equality (`vkAlgPoly1Eq ↔ ∀ x : CReal, eval p x = eval q x`), ring laws,
   and exact quotient cancellation.
2. Content & primitive part (`vkAlgPoly1Content`, `vkAlgPoly1PrimPart`).
3. Positive-multiplier pseudo-remainder, exact division, and PRS GCD (`vkAlgPoly1IsGcdQ`).
4. Exact root multiplicity & square-free decomposition (`vkAlgPoly1IsSquarefreeOf`).
5. Tight Cauchy root bound & Sturm chain validity + exact root counting (`vkAlgRealRootsIn`,
   `vkAlgRealRootsAll`).
6. Isolating bracket bisection & `VkAlgReal` comparison bridges.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup -/

private noncomputable def vkPmPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkPmPowNC x n

private noncomputable def vkPmZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkPmPowNC x n
  | .negSucc n => (vkPmPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkPmPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkPmZPowNC⟩

private theorem vkPm_zpow_neg (a : CReal) (n : Int) :
    vkPmZPowNC a (-n) = (vkPmZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkPmPowNC a (j + 1))).symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkPmPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkPmPowNC a n)
  zpow_neg := vkPm_zpow_neg

private local instance : Lean.Grind.IsCharP CReal 0 :=
  Lean.Grind.IsCharP.mk' 0 CReal fun x => by
    change CReal.ofRat (x : Rat) = CReal.ofRat 0 ↔ x % 0 = 0
    rw [CReal.ofRat_inj, Nat.mod_zero]
    refine ⟨fun h => Classical.byContradiction fun hne => ?_, fun h => by subst h; rfl⟩
    have hpos : (0 : Rat) < (x : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [h] at hpos; exact absurd hpos (by decide)

private local instance : Lean.Grind.NoNatZeroDivisors CReal :=
  Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where
  lt_iff := vkAlg_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private local instance : Lean.Grind.OrderedRing CReal where
  zero_lt_one := vkAlg_zero_lt_one
  mul_lt_mul_of_pos_left := vkAlg_mul_lt_of_pos_left
  mul_lt_mul_of_pos_right := vkAlg_mul_lt_of_pos_right

/-! ## 1. Normalization & Pointwise `ℤ[x]` Equality -/

private theorem vk_dropWhile_zero_getLast_ne (l : List Int)
    (hne : (l.dropWhile (· == 0)).reverse ≠ []) :
    (l.dropWhile (· == 0)).reverse.getLast hne ≠ 0 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    by_cases hz : (c == 0) = true
    · simp only [List.dropWhile_cons, hz, ↓reduceIte] at hne ⊢; exact ih hne
    · have hne0 : c ≠ 0 := fun hc0 => hz (by rw [hc0]; decide)
      have hdw : List.dropWhile (fun x => x == 0) (c :: cs) = c :: cs := by simp [hz]
      have hrev : (List.dropWhile (fun x => x == 0) (c :: cs)).reverse = cs.reverse ++ [c] := by
        rw [hdw, List.reverse_cons]
      have hgl : (List.dropWhile (fun x => x == 0) (c :: cs)).reverse.getLast hne = c := by
        rw [List.getLast_eq_getElem]
        have h1 : (List.dropWhile (fun x => x == 0) (c :: cs)).reverse.length =
            cs.reverse.length + 1 := by rw [hrev]; simp
        have h2 := congrArg (fun xs => xs.getD cs.reverse.length 0) hrev
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [h1]; omega : cs.reverse.length < _),
          Option.getD_some, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at h2
        simpa [h1] using h2
      rwa [hgl]

public theorem vkAlgPoly1Norm_last_ne {p : List Int} (hne : vkAlgPoly1Norm p ≠ []) :
    (vkAlgPoly1Norm p).getLast hne ≠ 0 :=
  vk_dropWhile_zero_getLast_ne p.reverse hne

public theorem vkAlgPoly1Norm_lc_ne {p : List Int} (hne : vkAlgPoly1Norm p ≠ []) :
    vkAlgPoly1Lc (vkAlgPoly1Norm p) ≠ 0 := by
  unfold vkAlgPoly1Lc
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact vkAlgPoly1Norm_last_ne hne

public theorem vkAlgPoly1Norm_getD (p : List Int) (k : Nat) :
    (vkAlgPoly1Norm p).getD k 0 = p.getD k 0 := by
  have haux : ∀ l : List Int, (l.dropWhile (· == 0)).reverse.getD k 0 = l.reverse.getD k 0 := by
    intro l; induction l with
    | nil => rfl
    | cons c cs ih =>
      by_cases hz : (c == 0) = true
      · have hc : c = 0 := beq_iff_eq.mp hz
        subst hc
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons]
        rw [ih]
        by_cases hlt : k < cs.reverse.length
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hlt]
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega), List.getElem?_append_right (by omega)]
          cases hsub : k - cs.reverse.length with
          | zero => simp
          | succ m => simp
      · simp [hz]
  simpa [vkAlgPoly1Norm, List.reverse_reverse] using haux p.reverse

public theorem vkAlgPoly1Norm_eq_self_of_last_ne {p : List Int}
    (h : p = [] ∨ p.getLastD 0 ≠ 0) :
    vkAlgPoly1Norm p = p := by
  rcases h with rfl | hne
  · rfl
  · cases hr : p.reverse with
    | nil =>
      have hp : p = [] := List.reverse_eq_nil_iff.mp hr
      subst hp; rfl
    | cons c cs =>
      have hlast : p.getLastD 0 = c := by
        have h1 : p = cs.reverse ++ [c] := by
          rw [← List.reverse_reverse p, hr, List.reverse_cons]
        have hgl : ∀ xs : List Int, (xs ++ [c]).getLastD 0 = c := by
          intro xs; induction xs with
          | nil => rfl
          | cons y ys ih =>
            cases ys with
            | nil => rfl
            | cons z zs => simpa using ih
        rw [h1, hgl]
      have hcne : (c == 0) = false := by
        rw [hlast] at hne; exact beq_false_of_ne hne
      unfold vkAlgPoly1Norm
      rw [hr, List.dropWhile_cons, hcne]; simp [← hr]

public theorem vkAlgPoly1Norm_idemp (p : List Int) :
    vkAlgPoly1Norm (vkAlgPoly1Norm p) = vkAlgPoly1Norm p := by
  by_cases h : vkAlgPoly1Norm p = []
  · rw [h]; rfl
  · exact vkAlgPoly1Norm_eq_self_of_last_ne (Or.inr (vkAlgPoly1Norm_lc_ne h))

public theorem vkAlgPoly1Norm_length_le (p : List Int) :
    (vkAlgPoly1Norm p).length ≤ p.length := by
  unfold vkAlgPoly1Norm
  rw [List.length_reverse]
  have h1 : ∀ l : List Int, (l.dropWhile (· == 0)).length ≤ l.length := by
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons c cs ih =>
      simp only [List.dropWhile_cons]
      split
      · exact Nat.le_trans ih (Nat.le_succ _)
      · exact Nat.le_refl _
  exact Nat.le_trans (h1 p.reverse) (by simp)

private theorem vk_norm_ext {a b : List Int} (ha : vkAlgPoly1Norm a = a)
    (hb : vkAlgPoly1Norm b = b) (hkg : ∀ k, a.getD k 0 = b.getD k 0) : a = b := by
  have hlen : a.length = b.length := by
    rcases Nat.lt_trichotomy a.length b.length with hlt | heq | hgt
    · exfalso
      have hbne : b ≠ [] := by intro h0; subst h0; simp at hlt
      have hbl : b.getLastD 0 ≠ 0 := by
        rw [← hb]; exact vkAlgPoly1Norm_lc_ne (by rw [hb]; exact hbne)
      have hgetB : b.getD (b.length - 1) 0 = b.getLastD 0 := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hbne, Option.getD_some,
          List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hgetA : a.getD (b.length - 1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hkg (b.length - 1), hgetB] at hgetA; exact hbl hgetA
    · exact heq
    · exfalso
      have hane : a ≠ [] := by intro h0; subst h0; simp at hgt
      have hal : a.getLastD 0 ≠ 0 := by
        rw [← ha]; exact vkAlgPoly1Norm_lc_ne (by rw [ha]; exact hane)
      have hgetA : a.getD (a.length - 1) 0 = a.getLastD 0 := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hane, Option.getD_some,
          List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hgetB : b.getD (a.length - 1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [← hkg (a.length - 1), hgetA] at hgetB; exact hal hgetB
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h1 := hkg i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at h1
  exact h1

public theorem vkAlgPoly1Norm_take_trailing {p : List Int} {dlen : Nat}
    (hdle : dlen ≤ p.length)
    (htop : dlen = 0 ∨ p.getD (dlen - 1) 0 ≠ 0)
    (hzeros : ∀ i, dlen ≤ i → i < p.length → p.getD i 0 = 0) :
    p.take dlen = vkAlgPoly1Norm p := by
  have hget : ∀ k, (p.take dlen).getD k 0 = (vkAlgPoly1Norm p).getD k 0 := by
    intro k; rw [vkAlgPoly1Norm_getD]
    by_cases hk : k < dlen
    · rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, ← List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
      by_cases hkp : k < p.length
      · exact (hzeros k (by omega) hkp).symm
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have hnorm : vkAlgPoly1Norm (p.take dlen) = p.take dlen := by
    apply vkAlgPoly1Norm_eq_self_of_last_ne
    rcases htop with rfl | hne
    · left; simp
    · right
      have hlen : (p.take dlen).length = dlen := List.length_take_of_le hdle
      have hpos : 0 < dlen := by
        cases dlen with
        | zero =>
          exfalso; apply hne
          by_cases h0 : 0 < p.length
          · exact hzeros 0 (Nat.zero_le _) h0
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        | succ m => exact Nat.zero_lt_succ m
      have hneL : p.take dlen ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
      have hgl : (p.take dlen).getLastD 0 = (p.take dlen).getD (dlen - 1) 0 := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hneL, Option.getD_some,
          List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp [hlen]
      rw [hgl, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
        ← List.getD_eq_getElem?_getD]
      exact hne
  exact vk_norm_ext hnorm (vkAlgPoly1Norm_idemp p) hget

public theorem vkAlgPoly1Eq_iff_getD (p q : List Int) :
    vkAlgPoly1Eq p q ↔ ∀ k, p.getD k 0 = q.getD k 0 := by
  constructor
  · intro h k; rw [← vkAlgPoly1Norm_getD p k, ← vkAlgPoly1Norm_getD q k, h]
  · intro h
    exact vk_norm_ext (vkAlgPoly1Norm_idemp p) (vkAlgPoly1Norm_idemp q)
      (fun k => by rw [vkAlgPoly1Norm_getD, vkAlgPoly1Norm_getD]; exact h k)

public theorem vkAlgPoly1Eq_refl (p : List Int) : vkAlgPoly1Eq p p := rfl
public theorem vkAlgPoly1Eq_symm {p q : List Int} (h : vkAlgPoly1Eq p q) : vkAlgPoly1Eq q p :=
  h.symm
public theorem vkAlgPoly1Eq_trans {p q r : List Int} (h1 : vkAlgPoly1Eq p q)
    (h2 : vkAlgPoly1Eq q r) : vkAlgPoly1Eq p r := h1.trans h2

public theorem vkAlgPoly1Add_getD (a b : List Int) (k : Nat) :
    (vkAlgPoly1Add a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
  induction a generalizing b k with
  | nil => simp [vkAlgPoly1Add]
  | cons a0 as ih =>
    cases b with
    | nil => simp [vkAlgPoly1Add]
    | cons b0 bs =>
      cases k with
      | zero => simp [vkAlgPoly1Add]
      | succ j =>
        simp only [vkAlgPoly1Add, List.getD_cons_succ]; exact ih bs j

public theorem vkAlgPoly1Neg_getD (p : List Int) (k : Nat) :
    (vkAlgPoly1Neg p).getD k 0 = -(p.getD k 0) := by
  induction p generalizing k with
  | nil => simp [vkAlgPoly1Neg]
  | cons c cs ih =>
    cases k with
    | zero => simp [vkAlgPoly1Neg]
    | succ j =>
      change ((-c) :: vkAlgPoly1Neg cs).getD (j + 1) 0 = -((c :: cs).getD (j + 1) 0)
      simp only [List.getD_cons_succ]; exact ih j

public theorem vkAlgPoly1Sub_getD (a b : List Int) (k : Nat) :
    (vkAlgPoly1Sub a b).getD k 0 = a.getD k 0 - b.getD k 0 := by
  induction a generalizing b k with
  | nil =>
    change (vkAlgPoly1Neg b).getD k 0 = 0 - b.getD k 0
    rw [vkAlgPoly1Neg_getD]; omega
  | cons a0 as ih =>
    cases b with
    | nil => simp [vkAlgPoly1Sub]
    | cons b0 bs =>
      cases k with
      | zero => simp [vkAlgPoly1Sub]
      | succ j =>
        simp only [vkAlgPoly1Sub, List.getD_cons_succ]; exact ih bs j

public theorem vkAlgPoly1Scale_getD (s : Int) (p : List Int) (k : Nat) :
    (vkAlgPoly1Scale s p).getD k 0 = s * p.getD k 0 := by
  induction p generalizing k with
  | nil => simp [vkAlgPoly1Scale]
  | cons c cs ih =>
    cases k with
    | zero => simp [vkAlgPoly1Scale]
    | succ j =>
      change ((s * c) :: vkAlgPoly1Scale s cs).getD (j + 1) 0 = s * ((c :: cs).getD (j + 1) 0)
      simp only [List.getD_cons_succ]; exact ih j

public theorem vkAlgPoly1Shift_getD (sh : Nat) (p : List Int) (k : Nat) :
    (vkAlgPoly1Shift sh p).getD k 0 = if k < sh then 0 else p.getD (k - sh) 0 := by
  induction sh generalizing k with
  | zero => simp [vkAlgPoly1Shift]
  | succ s ih =>
    cases k with
    | zero => simp [vkAlgPoly1Shift]
    | succ j =>
      simp only [vkAlgPoly1Shift, List.getD_cons_succ, ih j]
      by_cases h : j < s
      · simp [h, show j + 1 < s + 1 by omega]
      · simp [h, show ¬ (j + 1 < s + 1) by omega, show j + 1 - (s + 1) = j - s by omega]

public theorem vkAlgEvalPoly1Real_ofInt (p : List Int) (z : Int) :
    vkAlgEvalPoly1Real p (CReal.ofRat (z : Rat)) = CReal.ofRat (vkAlgEvalPoly1Int p z : Rat) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [vkAlgEvalPoly1Real, vkAlgEvalPoly1Int, ih, vkAlg_ofInt_mul, vkAlg_ofInt_add]

public theorem vkAlgPoly1Eq_evalReal {p q : List Int} (h : vkAlgPoly1Eq p q) (x : CReal) :
    vkAlgEvalPoly1Real p x = vkAlgEvalPoly1Real q x := by
  rw [← vkAlgEvalPoly1Real_norm p x, ← vkAlgEvalPoly1Real_norm q x, h]

public theorem vkAlgPoly1Eq_evalInt {p q : List Int} (h : vkAlgPoly1Eq p q) (z : Int) :
    vkAlgEvalPoly1Int p z = vkAlgEvalPoly1Int q z := by
  have h1 := vkAlgPoly1Eq_evalReal h (CReal.ofRat (z : Rat))
  rw [vkAlgEvalPoly1Real_ofInt, vkAlgEvalPoly1Real_ofInt] at h1
  exact Rat.intCast_inj.mp (CReal.ofRat_inj.mp h1)

private theorem vk_pairwiseNe_nat_range (n start : Nat) :
    PairwiseNe ((List.range n).map fun i => CReal.ofRat (((start + i : Nat) : Int) : Rat)) := by
  induction n generalizing start with
  | zero => simp [PairwiseNe]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨fun y hy heq => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      have h1 : (((start + 0 : Nat) : Int) : Rat) = (((start + (i + 1) : Nat) : Int) : Rat) :=
        CReal.ofRat_inj.mp heq
      have h2 : ((start + 0 : Nat) : Int) = ((start + (i + 1) : Nat) : Int) := Rat.intCast_inj.mp h1
      have h3 : start + 0 = start + (i + 1) := Int.ofNat.inj h2
      omega
    · have hEq : (fun x => CReal.ofRat (((start + x : Nat) : Int) : Rat)) ∘ Nat.succ =
          fun i => CReal.ofRat ((((start + 1) + i : Nat) : Int) : Rat) := by
        funext i; dsimp only [Function.comp]
        congr 1; exact_mod_cast (show start + (i + 1) = (start + 1) + i by omega)
      rw [hEq]; exact ih (start + 1)

public theorem vkAlgPoly1Norm_eq_nil_of_evalReal_zero {p : List Int}
    (h0 : ∀ x : CReal, vkAlgEvalPoly1Real p x = (0 : CReal)) :
    vkAlgPoly1Norm p = [] := by
  by_cases hne : vkAlgPoly1Norm p = []
  · exact hne
  · exfalso
    let pn := vkAlgPoly1Norm p
    let rp : List CReal := pn.map fun (c : Int) => CReal.ofRat (c : Rat)
    let rs : List CReal := (List.range pn.length).map fun (i : Nat) => CReal.ofRat ((i : Int) : Rat)
    have hpw : PairwiseNe rs := by
      have h := vk_pairwiseNe_nat_range pn.length 0
      simpa [rs] using h
    have hall0 := vkEvalRealPoly_eq_zero_of_too_many_roots rp rs hpw (by simp [rp, rs])
      (fun r _ => by rw [← vkAlg_eval_eq_evalRealPoly, vkAlgEvalPoly1Real_norm]; exact h0 r)
    have hlast : pn.getLast hne ≠ 0 := vkAlgPoly1Norm_last_ne hne
    have hmem : CReal.ofRat (pn.getLast hne : Rat) ∈ rp :=
      List.mem_map.mpr ⟨pn.getLast hne, List.getLast_mem hne, rfl⟩
    exact vkAlg_ofInt_ne_zero hlast (hall0 _ hmem)

public theorem vkAlgPoly1Eq_iff_evalReal (p q : List Int) :
    vkAlgPoly1Eq p q ↔ ∀ x : CReal, vkAlgEvalPoly1Real p x = vkAlgEvalPoly1Real q x := by
  constructor
  · exact vkAlgPoly1Eq_evalReal
  · intro hev
    have h0 : vkAlgPoly1Norm (vkAlgPoly1Sub p q) = [] := by
      apply vkAlgPoly1Norm_eq_nil_of_evalReal_zero; intro x
      rw [vkAlgEvalPoly1Real_sub, hev x, CReal.sub_self]
    rw [vkAlgPoly1Eq_iff_getD]; intro k
    have hk := congrArg (fun l => l.getD k 0) h0
    rw [vkAlgPoly1Norm_getD, vkAlgPoly1Sub_getD, List.getD_nil] at hk
    omega

public theorem vkAlgPoly1Eq_of_evalInt_points {p q : List Int} {d x0 : Nat}
    (hp : (vkAlgPoly1Norm p).length ≤ d + 1) (hq : (vkAlgPoly1Norm q).length ≤ d + 1)
    (heq : ∀ m, m ≤ d →
      vkAlgEvalPoly1Int p ((x0 + m : Nat) : Int) = vkAlgEvalPoly1Int q ((x0 + m : Nat) : Int)) :
    vkAlgPoly1Eq p q := by
  let diff := vkAlgPoly1Norm (vkAlgPoly1Sub p q)
  have hdiffLen : diff.length ≤ d + 1 := by
    have hsubLen : ∀ k, d + 1 ≤ k → (vkAlgPoly1Sub p q).getD k 0 = 0 := by
      intro k hk
      rw [vkAlgPoly1Sub_getD, ← vkAlgPoly1Norm_getD p k, ← vkAlgPoly1Norm_getD q k,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    by_cases hne : diff = []
    · simp [hne]
    · apply Classical.byContradiction; intro hgt
      have hlast := vkAlgPoly1Norm_last_ne hne
      have hget : diff.getD (diff.length - 1) 0 = diff.getLast hne := by
        rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [← hget] at hlast
      have h1 : diff.getD (diff.length - 1) 0 = (vkAlgPoly1Sub p q).getD (diff.length - 1) 0 :=
        vkAlgPoly1Norm_getD _ _
      rw [h1, hsubLen (diff.length - 1) (by omega)] at hlast
      exact hlast rfl
  have hdiffNil : diff = [] := by
    by_cases hne : diff = []
    · exact hne
    · exfalso
      let rp : List CReal := diff.map fun (c : Int) => CReal.ofRat (c : Rat)
      let rs : List CReal :=
        (List.range (d + 1)).map fun m => CReal.ofRat (((x0 + m : Nat) : Int) : Rat)
      have hall0 := vkEvalRealPoly_eq_zero_of_too_many_roots rp rs
        (vk_pairwiseNe_nat_range (d + 1) x0) (by simp [rp, rs]; omega)
        (fun r hr => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
          rw [List.mem_range] at hm
          rw [← vkAlg_eval_eq_evalRealPoly, vkAlgEvalPoly1Real_norm, vkAlgEvalPoly1Real_sub,
            vkAlgEvalPoly1Real_ofInt, vkAlgEvalPoly1Real_ofInt, heq m (by omega), CReal.sub_self])
      have hlast : diff.getLast hne ≠ 0 := vkAlgPoly1Norm_last_ne hne
      have hmem : CReal.ofRat (diff.getLast hne : Rat) ∈ rp :=
        List.mem_map.mpr ⟨diff.getLast hne, List.getLast_mem hne, rfl⟩
      exact vkAlg_ofInt_ne_zero hlast (hall0 _ hmem)
  rw [vkAlgPoly1Eq_iff_getD]; intro k
  have hk := congrArg (fun l => l.getD k 0) hdiffNil
  rw [vkAlgPoly1Norm_getD, vkAlgPoly1Sub_getD, List.getD_nil] at hk
  omega

public theorem vkAlgPoly1Eq_cancel_mul_right {q1 q2 d : List Int}
    (hd : vkAlgPoly1Norm d ≠ [])
    (heq : vkAlgPoly1Eq (vkAlgPoly1Mul q1 d) (vkAlgPoly1Mul q2 d)) :
    vkAlgPoly1Eq q1 q2 := by
  let diff := vkAlgPoly1Norm (vkAlgPoly1Sub q1 q2)
  have hdiffNil : diff = [] := by
    by_cases hne : diff = []
    · exact hne
    · exfalso
      let dn := vkAlgPoly1Norm d
      have hprod0 : ∀ x : CReal, vkAlgEvalPoly1Real diff x * vkAlgEvalPoly1Real dn x = 0 := by
        intro x
        rw [vkAlgEvalPoly1Real_norm, vkAlgEvalPoly1Real_norm, vkAlgEvalPoly1Real_sub]
        have h1 := vkAlgPoly1Eq_evalReal heq x
        rw [vkAlgEvalPoly1Real_mul, vkAlgEvalPoly1Real_mul] at h1; grind
      have hsplit : ∀ m, ∃ rs1 rs2 : List CReal,
          PairwiseNe rs1 ∧ PairwiseNe rs2 ∧ rs1.length + rs2.length = m ∧
          (∀ r ∈ rs1, ∃ j < m, r = CReal.ofRat ((j : Int) : Rat)) ∧
          (∀ r ∈ rs2, ∃ j < m, r = CReal.ofRat ((j : Int) : Rat)) ∧
          (∀ r ∈ rs1, vkAlgEvalPoly1Real diff r = 0) ∧
          (∀ r ∈ rs2, vkAlgEvalPoly1Real dn r = 0) := by
        intro m; induction m with
        | zero =>
          exact ⟨[], [], trivial, trivial, rfl, fun _ h => by simp at h, fun _ h => by simp at h,
            fun _ h => by simp at h, fun _ h => by simp at h⟩
        | succ k ih =>
          obtain ⟨rs1, rs2, hp1, hp2, hlen, hb1, hb2, hr1, hr2⟩ := ih
          let xk : CReal := CReal.ofRat ((k : Int) : Rat)
          have hfresh : ∀ (rs : List CReal),
              (∀ r ∈ rs, ∃ j < k, r = CReal.ofRat ((j : Int) : Rat)) →
              ∀ y ∈ rs, xk ≠ y := by
            intro rs hb y hy heqk
            obtain ⟨j, hj, rfl⟩ := hb y hy
            have h1 := Rat.intCast_inj.mp (CReal.ofRat_inj.mp heqk); omega
          rcases CReal.mul_eq_zero_iff.mp (hprod0 xk) with hz1 | hz2
          · refine ⟨xk :: rs1, rs2, ⟨hfresh rs1 hb1, hp1⟩, hp2, by simp; omega,
              fun r hr => by
                rcases List.mem_cons.mp hr with rfl | h'
                · exact ⟨k, Nat.lt_succ_self _, rfl⟩
                · obtain ⟨j, hj, rfl⟩ := hb1 r h'; exact ⟨j, by omega, rfl⟩,
              fun r hr => by obtain ⟨j, hj, rfl⟩ := hb2 r hr; exact ⟨j, by omega, rfl⟩,
              fun r hr => by
                rcases List.mem_cons.mp hr with rfl | h'
                · exact hz1
                · exact hr1 r h',
              hr2⟩
          · refine ⟨rs1, xk :: rs2, hp1, ⟨hfresh rs2 hb2, hp2⟩, by simp; omega,
              fun r hr => by obtain ⟨j, hj, rfl⟩ := hb1 r hr; exact ⟨j, by omega, rfl⟩,
              fun r hr => by
                rcases List.mem_cons.mp hr with rfl | h'
                · exact ⟨k, Nat.lt_succ_self _, rfl⟩
                · obtain ⟨j, hj, rfl⟩ := hb2 r h'; exact ⟨j, by omega, rfl⟩,
              hr1,
              fun r hr => by
                rcases List.mem_cons.mp hr with rfl | h'
                · exact hz2
                · exact hr2 r h'⟩
      obtain ⟨rs1, rs2, hp1, hp2, hlen, _, _, hr1, hr2⟩ := hsplit (diff.length + dn.length)
      by_cases h1 : diff.length ≤ rs1.length
      · let rp : List CReal := diff.map fun (c : Int) => CReal.ofRat (c : Rat)
        have hall0 := vkEvalRealPoly_eq_zero_of_too_many_roots rp rs1 hp1 (by simp [rp]; omega)
          (fun r hr => by rw [← vkAlg_eval_eq_evalRealPoly]; exact hr1 r hr)
        have hlast := vkAlgPoly1Norm_last_ne hne
        exact vkAlg_ofInt_ne_zero hlast
          (hall0 _ (List.mem_map.mpr ⟨diff.getLast hne, List.getLast_mem hne, rfl⟩))
      · have h2 : dn.length ≤ rs2.length := by omega
        let rp : List CReal := dn.map fun (c : Int) => CReal.ofRat (c : Rat)
        have hall0 := vkEvalRealPoly_eq_zero_of_too_many_roots rp rs2 hp2 (by simp [rp]; omega)
          (fun r hr => by rw [← vkAlg_eval_eq_evalRealPoly]; exact hr2 r hr)
        have hlast := vkAlgPoly1Norm_last_ne hd
        exact vkAlg_ofInt_ne_zero hlast
          (hall0 _ (List.mem_map.mpr ⟨dn.getLast hd, List.getLast_mem hd, rfl⟩))
  rw [vkAlgPoly1Eq_iff_getD]; intro k
  have hk := congrArg (fun l => l.getD k 0) hdiffNil
  rw [vkAlgPoly1Norm_getD, vkAlgPoly1Sub_getD, List.getD_nil] at hk
  omega

public theorem vkAlgPoly1Eq_cancel_scale {c : Int} {p q : List Int} (hc : c ≠ 0)
    (heq : vkAlgPoly1Eq (vkAlgPoly1Scale c p) (vkAlgPoly1Scale c q)) :
    vkAlgPoly1Eq p q := by
  rw [vkAlgPoly1Eq_iff_getD] at heq ⊢; intro k
  have hk := heq k
  rw [vkAlgPoly1Scale_getD, vkAlgPoly1Scale_getD] at hk
  exact Int.eq_of_mul_eq_mul_left hc hk

/-! ## 2. Content & Primitive Part (`prim_part`) -/

private theorem vk_foldl_gcd_assoc (xs : List Int) (g : Nat) :
    xs.foldl (fun a c => Nat.gcd a c.natAbs) g =
      Nat.gcd g (xs.foldl (fun a c => Nat.gcd a c.natAbs) 0) := by
  induction xs generalizing g with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.gcd_zero_left]
    rw [ih (Nat.gcd g x.natAbs), ih x.natAbs, Nat.gcd_assoc]

public theorem vkAlgPoly1Content_one_break (xs : List Int) :
    xs.foldl (fun a c => Nat.gcd a c.natAbs) 1 = 1 := by
  rw [vk_foldl_gcd_assoc, Nat.gcd_one_left]

public theorem vkAlgPoly1Content_dvd (cs : List Int) {c : Int} (hc : c ∈ cs) :
    ((vkAlgPoly1Content cs : Int) ∣ c) := by
  have hnat : ∀ (xs : List Int) (g : Nat),
      xs.foldl (fun a x => Nat.gcd a x.natAbs) g ∣ g ∧
      ∀ x ∈ xs, xs.foldl (fun a y => Nat.gcd a y.natAbs) g ∣ x.natAbs := by
    intro xs; induction xs with
    | nil => intro g; exact ⟨Nat.dvd_refl g, fun _ h => by simp at h⟩
    | cons y ys ih =>
      intro g
      simp only [List.foldl_cons]
      obtain ⟨hd1, hd2⟩ := ih (Nat.gcd g y.natAbs)
      refine ⟨Nat.dvd_trans hd1 (Nat.gcd_dvd_left g y.natAbs), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hys
      · exact Nat.dvd_trans hd1 (Nat.gcd_dvd_right g x.natAbs)
      · exact hd2 x hys
  have hdv := (hnat cs 0).2 c hc
  have hdvI : ((vkAlgPoly1Content cs : Int) ∣ (c.natAbs : Int)) := Int.ofNat_dvd.mpr hdv
  exact Int.dvd_trans hdvI (by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩)

public theorem vkAlgPoly1Content_eq_zero_iff (cs : List Int) :
    vkAlgPoly1Content cs = 0 ↔ ∀ c ∈ cs, c = 0 := by
  constructor
  · intro h0 c hc
    have hdv := vkAlgPoly1Content_dvd cs hc
    rw [h0] at hdv; exact Int.zero_dvd.mp hdv
  · intro hall
    unfold vkAlgPoly1Content
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      have hc0 : c = 0 := hall c (List.mem_cons_self ..)
      subst hc0
      simp only [List.foldl_cons, Int.natAbs_zero, Nat.gcd_zero_right]
      exact ih fun x hx => hall x (List.mem_cons_of_mem _ hx)

public theorem vkAlgPoly1Content_eq_zero_iff_norm (cs : List Int) :
    vkAlgPoly1Content cs = 0 ↔ vkAlgPoly1Norm cs = [] := by
  rw [vkAlgPoly1Content_eq_zero_iff]
  constructor
  · intro hall
    have hget : ∀ k, cs.getD k 0 = 0 := by
      intro k
      by_cases hk : k < cs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact hall _ (List.getElem_mem hk)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    exact (vkAlgPoly1Eq_iff_getD cs []).mpr hget
  · intro h0 c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have h1 := ((vkAlgPoly1Eq_iff_getD cs []).mp h0) k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h1
    exact h1

public theorem vkAlgPoly1PrimPart_scale (cs : List Int) :
    ∃ c : Int, 0 < c ∧ vkAlgPoly1Eq (vkAlgPoly1Scale c (vkAlgPoly1PrimPart cs)) cs := by
  unfold vkAlgPoly1PrimPart
  by_cases hg : vkAlgPoly1Content cs = 0
  · simp only [hg, ↓reduceIte]
    have h0 : vkAlgPoly1Norm cs = [] := (vkAlgPoly1Content_eq_zero_iff_norm cs).mp hg
    exact ⟨1, by omega, by rw [vkAlgPoly1Eq, h0]; rfl⟩
  · simp only [hg, ↓reduceIte]
    refine ⟨(vkAlgPoly1Content cs : Int), by omega, ?_⟩
    rw [vkAlgPoly1Eq_iff_getD]; intro k
    rw [vkAlgPoly1Scale_getD, vkAlgPoly1Norm_getD]
    by_cases hk : k < cs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
        List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      have hdv := vkAlgPoly1Content_dvd cs (List.getElem_mem hk)
      obtain ⟨q, hq⟩ := hdv
      rw [hq, Int.mul_ediv_cancel_left q (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        Int.mul_zero]

public theorem vkAlgPoly1PrimPart_evalReal (cs : List Int) :
    ∃ c : Int, 0 < c ∧ ∀ x : CReal,
      vkAlgEvalPoly1Real cs x =
        CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real (vkAlgPoly1PrimPart cs) x := by
  obtain ⟨c, hc, heq⟩ := vkAlgPoly1PrimPart_scale cs
  exact ⟨c, hc, fun x => by rw [← vkAlgPoly1Eq_evalReal heq x, vkAlgEvalPoly1Real_scale]⟩

public theorem vkAlgPoly1PrimPart_content_one {cs : List Int} (hne : vkAlgPoly1PrimPart cs ≠ []) :
    vkAlgPoly1Content (vkAlgPoly1PrimPart cs) = 1 := by
  have hg0 : vkAlgPoly1Content cs ≠ 0 := by
    intro h0; unfold vkAlgPoly1PrimPart at hne; simp [h0] at hne
  let g := vkAlgPoly1Content cs
  let pp := vkAlgPoly1PrimPart cs
  let d := vkAlgPoly1Content pp
  have hd_pos : 0 < d := by
    by_cases hd0 : d = 0
    · exfalso
      have hpp0 : vkAlgPoly1Norm pp = [] := (vkAlgPoly1Content_eq_zero_iff_norm pp).mp hd0
      have hppId : vkAlgPoly1Norm pp = pp := by
        unfold pp vkAlgPoly1PrimPart; simp only [hg0, ↓reduceIte]; exact vkAlgPoly1Norm_idemp _
      rw [hppId] at hpp0; exact hne hpp0
    · omega
  have hgd_dvd : ∀ c ∈ cs, g * d ∣ c.natAbs := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hdv1 := vkAlgPoly1Content_dvd cs (List.getElem_mem hk)
    obtain ⟨q, hq⟩ := hdv1
    have hppk : pp.getD k 0 = q := by
      dsimp only [pp, vkAlgPoly1PrimPart]; simp only [hg0, ↓reduceIte]
      rw [vkAlgPoly1Norm_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hk]), Option.getD_some, List.getElem_map]
      rw [hq, Int.mul_ediv_cancel_left q (by omega)]
    have hdv2 : (d : Int) ∣ q := by
      by_cases hkp : k < pp.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkp, Option.getD_some] at hppk
        rw [← hppk]; exact vkAlgPoly1Content_dvd pp (List.getElem_mem hkp)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at hppk
        rw [← hppk]; exact Int.dvd_zero _
    obtain ⟨r, hr⟩ := hdv2
    have hmul : cs[k] = ((g * d : Nat) : Int) * r := by
      rw [hq, hr]; dsimp only [g, d]; push_cast; rw [Int.mul_assoc]
    have habs : cs[k].natAbs = (g * d) * r.natAbs := by
      rw [hmul, Int.natAbs_mul, Int.natAbs_natCast]
    exact ⟨r.natAbs, habs⟩
  have hdvd_g : g * d ∣ g := by
    have haux : ∀ (xs : List Int) (acc : Nat),
        (g * d ∣ acc) → (∀ x ∈ xs, g * d ∣ x.natAbs) →
        g * d ∣ xs.foldl (fun a x => Nat.gcd a x.natAbs) acc := by
      intro xs; induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons x rest ih =>
        intro acc hacc hall
        simp only [List.foldl_cons]
        exact ih _ (Nat.dvd_gcd hacc (hall x (List.mem_cons_self ..)))
          (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    exact haux cs 0 (Nat.dvd_zero _) hgd_dvd
  have hgPos : 0 < g := by dsimp only [g]; omega
  have hle : g * d ≤ g := Nat.le_of_dvd hgPos hdvd_g
  have h1 : d ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_one] using hle) hgPos
  exact Nat.le_antisymm h1 hd_pos

public theorem vkAlgPoly1PrimPart_of_div_exact {cs done : List Int} {g dlen : Nat}
    (hg : g = vkAlgPoly1Content cs) (hlen : done.length = cs.length)
    (hdiv : ∀ (k : Nat) (hk : k < cs.length),
      ((g = 1 ∨ cs[k]'hk = 0) → done.getD k 0 = cs[k]'hk) ∧
      ((g ≠ 1 ∧ cs[k]'hk ≠ 0) → done.getD k 0 * (g : Int) = cs[k]'hk))
    (hdle : dlen ≤ done.length)
    (htop : dlen = 0 ∨ done.getD (dlen - 1) 0 ≠ 0)
    (hzeros : ∀ i, dlen ≤ i → i < done.length → done.getD i 0 = 0) :
    done.take dlen = vkAlgPoly1PrimPart cs := by
  rw [vkAlgPoly1Norm_take_trailing hdle htop hzeros]
  unfold vkAlgPoly1PrimPart
  by_cases hg0 : vkAlgPoly1Content cs = 0
  · simp only [hg0, ↓reduceIte]
    have hall0 := (vkAlgPoly1Content_eq_zero_iff cs).mp hg0
    apply (vkAlgPoly1Eq_iff_getD done []).mpr; intro k
    by_cases hk : k < cs.length
    · have hc0 := hall0 _ (List.getElem_mem hk)
      rw [(hdiv k hk).1 (Or.inr hc0), hc0]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · simp only [hg0, ↓reduceIte]
    rw [← vkAlgPoly1Eq]
    rw [vkAlgPoly1Eq_iff_getD]; intro k
    by_cases hk : k < cs.length
    · have hrhs : (cs.map fun c => c / (vkAlgPoly1Content cs : Int)).getD k 0 =
          cs[k]'hk / (vkAlgPoly1Content cs : Int) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
          List.getElem_map]
      rw [hrhs]
      by_cases hg1 : g = 1
      · rw [(hdiv k hk).1 (Or.inl hg1), ← hg, hg1]; exact (Int.ediv_one _).symm
      · by_cases hck : cs[k]'hk = 0
        · rw [(hdiv k hk).1 (Or.inr hck), hck, Int.zero_ediv]
        · have hmul := (hdiv k hk).2 ⟨hg1, hck⟩
          rw [← hmul, ← hg, Int.mul_ediv_cancel _ (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-! ## 3. Pseudo-Remainder, Exact Division, & PRS GCD (`vkAlgPoly1IsGcdQ`) -/

public theorem vkAlg_pseudo_rem_step_poly1Eq {a b q rem rem' : List Int} {c : Int}
    {rlen blen : Nat} (hc : 0 < c) (hge : blen ≤ rlen) (hblen : 0 < blen)
    (hblc : b.getD (blen - 1) 0 ≠ 0) (hbHi : ∀ i, blen ≤ i → b.getD i 0 = 0)
    (hrHi : ∀ i, rlen ≤ i → rem.getD i 0 = 0)
    (hid : vkAlgPoly1Eq (vkAlgPoly1Scale c a) (vkAlgPoly1Add (vkAlgPoly1Mul q b) rem))
    (hstep : ∀ j, j < rlen - 1 →
      rem'.getD j 0 =
        ((b.getD (blen - 1) 0).natAbs : Int) * rem.getD j 0 -
        (if rlen - blen ≤ j then
          (vkAlgIntSign (b.getD (blen - 1) 0) * rem.getD (rlen - 1) 0) *
            b.getD (j - (rlen - blen)) 0
         else 0))
    (hr'Hi : ∀ j, rlen - 1 ≤ j → rem'.getD j 0 = 0) :
    ∃ (c' : Int) (q' : List Int), 0 < c' ∧
      vkAlgPoly1Eq (vkAlgPoly1Scale c' a) (vkAlgPoly1Add (vkAlgPoly1Mul q' b) rem') := by
  let blc := b.getD (blen - 1) 0
  let lcAbs : Int := (blc.natAbs : Int)
  let rtop := rem.getD (rlen - 1) 0
  let qcoef : Int := vkAlgIntSign blc * rtop
  let sh := rlen - blen
  have hlcPos : 0 < lcAbs := by dsimp [lcAbs, blc]; omega
  have hlcId : vkAlgIntSign blc * blc = lcAbs := by
    dsimp [vkAlgIntSign, lcAbs, blc]
    split
    · omega
    · split <;> omega
  have hr'Eq : vkAlgPoly1Eq rem'
      (vkAlgPoly1Sub (vkAlgPoly1Scale lcAbs rem)
        (vkAlgPoly1Scale qcoef (vkAlgPoly1Shift sh b))) := by
    rw [vkAlgPoly1Eq_iff_getD]; intro j
    rw [vkAlgPoly1Sub_getD, vkAlgPoly1Scale_getD, vkAlgPoly1Scale_getD, vkAlgPoly1Shift_getD]
    by_cases hlt : j < rlen - 1
    · rw [hstep j hlt]
      by_cases hsh : sh ≤ j
      · simp [show ¬ (j < sh) by omega, hsh, lcAbs, qcoef, sh, blc, rtop]
      · have hns : ¬ (rlen - blen ≤ j) := by dsimp [sh] at hsh; exact hsh
        simp [show j < sh by omega, hns, lcAbs, blc]
    · rw [hr'Hi j (by omega)]
      by_cases heq : j = rlen - 1
      · subst heq
        have hns : ¬ (rlen - 1 < sh) := by omega
        have hsub : rlen - 1 - sh = blen - 1 := by omega
        simp only [hns, ↓reduceIte, hsub]
        have hmul : qcoef * blc = lcAbs * rtop := by
          dsimp only [qcoef]; rw [Int.mul_right_comm, hlcId, Int.mul_comm]
        dsimp only [rtop, blc] at hmul ⊢; omega
      · have hgt : rlen ≤ j := by omega
        rw [hrHi j hgt, Int.mul_zero]
        by_cases hjs : j < sh
        · simp [hjs]
        · simp only [hjs, ↓reduceIte, hbHi (j - sh) (by omega), Int.mul_zero, Int.sub_zero]
  refine ⟨lcAbs * c,
    vkAlgPoly1Add (vkAlgPoly1Scale lcAbs q) (vkAlgPoly1Scale qcoef (vkAlgPoly1Shift sh [1])),
    Int.mul_pos hlcPos hc, ?_⟩
  rw [vkAlgPoly1Eq_iff_evalReal]; intro x
  have h1 := vkAlgPoly1Eq_evalReal hid x
  have h2 := vkAlgPoly1Eq_evalReal hr'Eq x
  rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul] at h1
  rw [vkAlgEvalPoly1Real_sub, vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_scale,
    vkAlgEvalPoly1Real_shift] at h2
  rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul,
    vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_scale,
    vkAlgEvalPoly1Real_shift, h2, vkAlg_ofInt_mul]
  simp only [vkAlgEvalPoly1Real]
  have h1c : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  rw [h1c, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
  grind

public theorem vkAlg_div_exact_step_poly1Eq {a b rem rem' q q' : List Int} {k blen : Nat}
    {qk : Int} (_hblen : 0 < blen) (hbHi : ∀ i, blen ≤ i → b.getD i 0 = 0)
    (hid : vkAlgPoly1Eq a (vkAlgPoly1Add (vkAlgPoly1Mul q b) rem))
    (hq' : ∀ i, q'.getD i 0 = if i = k then qk else q.getD i 0) (hqk0 : q.getD k 0 = 0)
    (hr' : ∀ j, rem'.getD j 0 =
      rem.getD j 0 - (if k ≤ j ∧ j < k + blen then qk * b.getD (j - k) 0 else 0)) :
    vkAlgPoly1Eq a (vkAlgPoly1Add (vkAlgPoly1Mul q' b) rem') := by
  have hqEq : vkAlgPoly1Eq q' (vkAlgPoly1Add q (vkAlgPoly1Scale qk (vkAlgPoly1Shift k [1]))) := by
    rw [vkAlgPoly1Eq_iff_getD]; intro i
    rw [hq' i, vkAlgPoly1Add_getD, vkAlgPoly1Scale_getD, vkAlgPoly1Shift_getD]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, show ¬ (i < i) by omega, Nat.sub_self, List.getD_cons_zero, hqk0,
        Int.mul_one, Int.zero_add]
    · by_cases hlt : i < k
      · simp only [hik, hlt, ↓reduceIte, Int.mul_zero, Int.add_zero]
      · have hpos : i - k ≠ 0 := by omega
        have hget0 : ([1] : List Int).getD (i - k) 0 = 0 := by
          cases h : i - k with | zero => omega | succ _ => rfl
        simp only [hik, hlt, ↓reduceIte, hget0, Int.mul_zero, Int.add_zero]
  have hrEq : vkAlgPoly1Eq rem' (vkAlgPoly1Sub rem (vkAlgPoly1Scale qk (vkAlgPoly1Shift k b))) := by
    rw [vkAlgPoly1Eq_iff_getD]; intro j
    rw [hr' j, vkAlgPoly1Sub_getD, vkAlgPoly1Scale_getD, vkAlgPoly1Shift_getD]
    by_cases hlt : j < k
    · simp [hlt, show ¬ (k ≤ j ∧ j < k + blen) by omega]
    · by_cases hhi : j < k + blen
      · simp [hlt, show k ≤ j ∧ j < k + blen by omega]
      · simp only [hlt, show ¬ (k ≤ j ∧ j < k + blen) by omega, ↓reduceIte,
          hbHi (j - k) (by omega), Int.mul_zero, Int.sub_zero]
  rw [vkAlgPoly1Eq_iff_evalReal]; intro x
  have h1 := vkAlgPoly1Eq_evalReal hid x
  have h2 := vkAlgPoly1Eq_evalReal hqEq x
  have h3 := vkAlgPoly1Eq_evalReal hrEq x
  rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul] at h1 ⊢
  rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_shift] at h2
  rw [vkAlgEvalPoly1Real_sub, vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_shift] at h3
  simp only [vkAlgEvalPoly1Real] at h2
  have h1c : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  rw [h1c, CReal.mul_zero, CReal.add_zero, CReal.mul_one] at h2
  rw [h1, h2, h3]; grind

/-- Ideal-equivalence invariant for PRS GCD iterations `(pa, pb)` from inputs `(a, b)`. -/
public def VkAlgPrsIdealInv (a b pa pb : List Int) : Prop :=
  (∃ (c : Int) (u v : List Int), c ≠ 0 ∧
    vkAlgPoly1Eq (vkAlgPoly1Scale c a) (vkAlgPoly1Add (vkAlgPoly1Mul u pa) (vkAlgPoly1Mul v pb))) ∧
  (∃ (c : Int) (u v : List Int), c ≠ 0 ∧
    vkAlgPoly1Eq (vkAlgPoly1Scale c b) (vkAlgPoly1Add (vkAlgPoly1Mul u pa) (vkAlgPoly1Mul v pb))) ∧
  (∃ (c : Int) (u v : List Int), c ≠ 0 ∧
    vkAlgPoly1Eq (vkAlgPoly1Scale c pa) (vkAlgPoly1Add (vkAlgPoly1Mul u a) (vkAlgPoly1Mul v b))) ∧
  (∃ (c : Int) (u v : List Int), c ≠ 0 ∧
    vkAlgPoly1Eq (vkAlgPoly1Scale c pb) (vkAlgPoly1Add (vkAlgPoly1Mul u a) (vkAlgPoly1Mul v b)))

public theorem vkAlgPrsIdealInv_init (a b : List Int) :
    VkAlgPrsIdealInv a b (vkAlgPoly1PrimPart a) (vkAlgPoly1PrimPart b) := by
  obtain ⟨ca, hca, haEq⟩ := vkAlgPoly1PrimPart_scale a
  obtain ⟨cb, hcb, hbEq⟩ := vkAlgPoly1PrimPart_scale b
  have h1c : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  refine ⟨⟨1, [ca], [], by omega, ?_⟩, ⟨1, [], [cb], by omega, ?_⟩,
    ⟨ca, [1], [], by omega, ?_⟩, ⟨cb, [], [1], by omega, ?_⟩⟩
  · rw [vkAlgPoly1Eq_iff_evalReal]; intro x
    have h := vkAlgPoly1Eq_evalReal haEq x
    rw [vkAlgEvalPoly1Real_scale] at h ⊢
    rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul, vkAlgEvalPoly1Real_mul]
    simp only [vkAlgEvalPoly1Real, h1c]; grind
  · rw [vkAlgPoly1Eq_iff_evalReal]; intro x
    have h := vkAlgPoly1Eq_evalReal hbEq x
    rw [vkAlgEvalPoly1Real_scale] at h ⊢
    rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul, vkAlgEvalPoly1Real_mul]
    simp only [vkAlgEvalPoly1Real, h1c]; grind
  · rw [vkAlgPoly1Eq_iff_evalReal]; intro x
    have h := vkAlgPoly1Eq_evalReal haEq x
    rw [vkAlgEvalPoly1Real_scale] at h ⊢
    rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul, vkAlgEvalPoly1Real_mul]
    simp only [vkAlgEvalPoly1Real, h1c]; grind
  · rw [vkAlgPoly1Eq_iff_evalReal]; intro x
    have h := vkAlgPoly1Eq_evalReal hbEq x
    rw [vkAlgEvalPoly1Real_scale] at h ⊢
    rw [vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul, vkAlgEvalPoly1Real_mul]
    simp only [vkAlgEvalPoly1Real, h1c]; grind

public theorem vkAlgPrsIdealInv_step {a b pa pb pr q : List Int} {c : Int}
    (hinv : VkAlgPrsIdealInv a b pa pb) (hc : 0 < c)
    (hrem : vkAlgPoly1Eq (vkAlgPoly1Scale c pa) (vkAlgPoly1Add (vkAlgPoly1Mul q pb) pr)) :
    VkAlgPrsIdealInv a b pb (vkAlgPoly1PrimPart pr) := by
  obtain ⟨⟨c1, u1, v1, hc1, h1⟩, ⟨c2, u2, v2, hc2, h2⟩,
    ⟨c3, u3, v3, hc3, h3⟩, ⟨c4, u4, v4, hc4, h4⟩⟩ := hinv
  obtain ⟨d, hd, hpr⟩ := vkAlgPoly1PrimPart_scale pr
  let pb' := vkAlgPoly1PrimPart pr
  have hcomb : ∀ (t : List Int) (ct : Int) (ut vt : List Int), ct ≠ 0 →
      vkAlgPoly1Eq (vkAlgPoly1Scale ct t)
        (vkAlgPoly1Add (vkAlgPoly1Mul ut pa) (vkAlgPoly1Mul vt pb)) →
      ∃ (ct' : Int) (ut' vt' : List Int), ct' ≠ 0 ∧
        vkAlgPoly1Eq (vkAlgPoly1Scale ct' t)
          (vkAlgPoly1Add (vkAlgPoly1Mul ut' pb) (vkAlgPoly1Mul vt' pb')) := by
    intro t ct ut vt hct ht
    refine ⟨c * ct, vkAlgPoly1Add (vkAlgPoly1Mul ut q) (vkAlgPoly1Scale c vt),
      vkAlgPoly1Scale d ut, Int.mul_ne_zero (by omega) hct, ?_⟩
    rw [vkAlgPoly1Eq_iff_evalReal]; intro x
    have htx := vkAlgPoly1Eq_evalReal ht x
    have hrx := vkAlgPoly1Eq_evalReal hrem x
    have hpx := vkAlgPoly1Eq_evalReal hpr x
    simp only [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul]
      at htx hrx hpx ⊢
    rw [vkAlg_ofInt_mul]; grind
  refine ⟨hcomb a c1 u1 v1 hc1 h1, hcomb b c2 u2 v2 hc2 h2, ⟨c4, u4, v4, hc4, h4⟩, ?_⟩
  refine ⟨c3 * c4 * d,
    vkAlgPoly1Sub (vkAlgPoly1Scale (c * c4) u3) (vkAlgPoly1Scale c3 (vkAlgPoly1Mul q u4)),
    vkAlgPoly1Sub (vkAlgPoly1Scale (c * c4) v3) (vkAlgPoly1Scale c3 (vkAlgPoly1Mul q v4)),
    Int.mul_ne_zero (Int.mul_ne_zero hc3 hc4) (by omega), ?_⟩
  rw [vkAlgPoly1Eq_iff_evalReal]; intro x
  have h3x := vkAlgPoly1Eq_evalReal h3 x
  have h4x := vkAlgPoly1Eq_evalReal h4 x
  have hrx := vkAlgPoly1Eq_evalReal hrem x
  have hpx := vkAlgPoly1Eq_evalReal hpr x
  simp only [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_sub,
    vkAlgEvalPoly1Real_mul] at h3x h4x hrx hpx ⊢
  rw [vkAlg_ofInt_mul, vkAlg_ofInt_mul, vkAlg_ofInt_mul]; grind

public theorem vkAlgPrsIdealInv_finish {a b pa g : List Int} {flip : Int}
    (hinv : VkAlgPrsIdealInv a b pa []) (hflip : flip = 1 ∨ flip = -1)
    (hg : vkAlgPoly1Eq g (vkAlgPoly1Scale flip pa)) :
    vkAlgPoly1IsGcdQ a b g := by
  obtain ⟨⟨c1, u1, v1, hc1, h1⟩, ⟨c2, u2, v2, hc2, h2⟩, ⟨c3, u3, v3, hc3, h3⟩, _⟩ := hinv
  have hff : flip * flip = 1 := by rcases hflip with rfl | rfl <;> rfl
  have hdiv : ∀ (t : List Int) (ct : Int) (ut vt : List Int), ct ≠ 0 →
      vkAlgPoly1Eq (vkAlgPoly1Scale ct t)
        (vkAlgPoly1Add (vkAlgPoly1Mul ut pa) (vkAlgPoly1Mul vt [])) →
      vkAlgPoly1DividesQ g t := by
    intro t ct ut vt hct ht
    refine ⟨ct, vkAlgPoly1Scale flip ut, hct, ?_⟩
    rw [vkAlgPoly1Eq_iff_evalReal]; intro x
    have htx := vkAlgPoly1Eq_evalReal ht x
    have hgx := vkAlgPoly1Eq_evalReal hg x
    simp only [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul,
      vkAlgEvalPoly1Real] at htx hgx ⊢
    have hffr : CReal.ofRat (flip : Rat) * CReal.ofRat (flip : Rat) = (1 : CReal) := by
      rw [← vkAlg_ofInt_mul, hff]; rfl
    grind
  refine ⟨hdiv a c1 u1 v1 hc1 h1, hdiv b c2 u2 v2 hc2 h2,
    c3, vkAlgPoly1Scale flip u3, vkAlgPoly1Scale flip v3, hc3, ?_⟩
  rw [vkAlgPoly1Eq_iff_evalReal]; intro x
  have h3x := vkAlgPoly1Eq_evalReal h3 x
  have hgx := vkAlgPoly1Eq_evalReal hg x
  simp only [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul] at h3x hgx ⊢
  grind

public theorem vkAlgPoly1IsGcdQ_common_roots {a b g : List Int} (hg : vkAlgPoly1IsGcdQ a b g) :
    vkAlgPoly1DividesReal g a ∧ vkAlgPoly1DividesReal g b ∧
    ∀ r : CReal, vkAlgEvalPoly1Real g r = (0 : CReal) ↔
      vkAlgEvalPoly1Real a r = (0 : CReal) ∧ vkAlgEvalPoly1Real b r = (0 : CReal) := by
  obtain ⟨⟨ca, qa, hca, haEq⟩, ⟨cb, qb, hcb, hbEq⟩, ⟨cg, u, v, hcg, hbez⟩⟩ := hg
  have hdA : vkAlgPoly1DividesReal g a :=
    ⟨ca, qa, hca, fun x => by
      have h := vkAlgPoly1Eq_evalReal haEq x
      rwa [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul] at h⟩
  have hdB : vkAlgPoly1DividesReal g b :=
    ⟨cb, qb, hcb, fun x => by
      have h := vkAlgPoly1Eq_evalReal hbEq x
      rwa [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul] at h⟩
  refine ⟨hdA, hdB, fun r => ?_⟩
  constructor
  · intro hg0
    have h1 := vkAlgPoly1Eq_evalReal haEq r
    have h2 := vkAlgPoly1Eq_evalReal hbEq r
    rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul, hg0, CReal.mul_zero] at h1 h2
    exact ⟨(CReal.mul_eq_zero_iff.mp h1).resolve_left (vkAlg_ofInt_ne_zero hca),
      (CReal.mul_eq_zero_iff.mp h2).resolve_left (vkAlg_ofInt_ne_zero hcb)⟩
  · rintro ⟨ha0, hb0⟩
    have h3 := vkAlgPoly1Eq_evalReal hbez r
    rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul,
      vkAlgEvalPoly1Real_mul, ha0, hb0, CReal.mul_zero, CReal.mul_zero, CReal.add_zero] at h3
    exact (CReal.mul_eq_zero_iff.mp h3).resolve_left (vkAlg_ofInt_ne_zero hcg)

/-! ## 4. Exact Root Multiplicity & Square-Free Decomposition (`squarefree`) -/

private noncomputable def vkRPolyAdd : List CReal → List CReal → List CReal
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: vkRPolyAdd as bs

private noncomputable def vkRPolyScale (s : CReal) (p : List CReal) : List CReal :=
  p.map (fun c => s * c)

private noncomputable def vkRPolyMul : List CReal → List CReal → List CReal
  | [], _ => []
  | a :: as, bs => vkRPolyAdd (vkRPolyScale a bs) ((0 : CReal) :: vkRPolyMul as bs)

private noncomputable def vkRPolyDerivAux (idx : Nat) : List CReal → List CReal
  | [] => []
  | c :: rest => (CReal.ofRat ((idx : Int) : Rat) * c) :: vkRPolyDerivAux (idx + 1) rest

private noncomputable def vkRPolyDeriv : List CReal → List CReal
  | [] => []
  | _ :: rest => vkRPolyDerivAux 1 rest

private theorem vkRPolyAdd_eval (a b : List CReal) (x : CReal) :
    vkEvalRealPoly (vkRPolyAdd a b) x = vkEvalRealPoly a x + vkEvalRealPoly b x := by
  induction a generalizing b with
  | nil => simp [vkRPolyAdd, vkEvalRealPoly, CReal.zero_add]
  | cons a0 as ih =>
    cases b with
    | nil => simp [vkRPolyAdd, vkEvalRealPoly, CReal.add_zero]
    | cons b0 bs => simp [vkRPolyAdd, vkEvalRealPoly, ih bs]; grind

private theorem vkRPolyScale_eval (s : CReal) (p : List CReal) (x : CReal) :
    vkEvalRealPoly (vkRPolyScale s p) x = s * vkEvalRealPoly p x := by
  induction p with
  | nil => simp [vkRPolyScale, vkEvalRealPoly, CReal.mul_zero]
  | cons c cs ih =>
    change vkEvalRealPoly ((s * c) :: vkRPolyScale s cs) x = s * vkEvalRealPoly (c :: cs) x
    simp [vkEvalRealPoly, ih]; grind

private theorem vkRPolyMul_eval (a b : List CReal) (x : CReal) :
    vkEvalRealPoly (vkRPolyMul a b) x = vkEvalRealPoly a x * vkEvalRealPoly b x := by
  induction a with
  | nil => simp [vkRPolyMul, vkEvalRealPoly, CReal.zero_mul]
  | cons a0 as ih =>
    simp [vkRPolyMul, vkRPolyAdd_eval, vkRPolyScale_eval, vkEvalRealPoly, ih]; grind

private theorem vkRPolyDerivAux_shift (idx : Nat) (p : List CReal) (x : CReal) :
    vkEvalRealPoly (vkRPolyDerivAux (idx + 1) p) x =
      vkEvalRealPoly (vkRPolyDerivAux idx p) x + vkEvalRealPoly p x := by
  induction p generalizing idx with
  | nil => simp [vkRPolyDerivAux, vkEvalRealPoly, CReal.add_zero]
  | cons c cs ih =>
    simp only [vkRPolyDerivAux, vkEvalRealPoly, ih (idx + 1)]
    have h1 : CReal.ofRat (((idx + 1 : Nat) : Int) : Rat) =
        CReal.ofRat ((idx : Int) : Rat) + (1 : CReal) := by
      have hi : ((idx + 1 : Nat) : Int) = (idx : Int) + 1 := by omega
      rw [hi, vkAlg_ofInt_add]; rfl
    rw [h1]; grind

private theorem vkRPolyDeriv_add (a b : List CReal) (x : CReal) :
    vkEvalRealPoly (vkRPolyDeriv (vkRPolyAdd a b)) x =
      vkEvalRealPoly (vkRPolyDeriv a) x + vkEvalRealPoly (vkRPolyDeriv b) x := by
  have haux : ∀ idx a b, vkEvalRealPoly (vkRPolyDerivAux idx (vkRPolyAdd a b)) x =
      vkEvalRealPoly (vkRPolyDerivAux idx a) x + vkEvalRealPoly (vkRPolyDerivAux idx b) x := by
    intro idx a; induction a generalizing idx with
    | nil => intro b; simp [vkRPolyAdd, vkRPolyDerivAux, vkEvalRealPoly, CReal.zero_add]
    | cons a0 as ih =>
      intro b; cases b with
      | nil => simp [vkRPolyAdd, vkRPolyDerivAux, vkEvalRealPoly, CReal.add_zero]
      | cons b0 bs => simp [vkRPolyAdd, vkRPolyDerivAux, vkEvalRealPoly, ih (idx + 1) bs]; grind
  cases a with
  | nil => simp [vkRPolyAdd, vkRPolyDeriv, vkEvalRealPoly, CReal.zero_add]
  | cons a0 as =>
    cases b with
    | nil => simp [vkRPolyAdd, vkRPolyDeriv, vkEvalRealPoly, CReal.add_zero]
    | cons b0 bs => exact haux 1 as bs

private theorem vkRPolyDeriv_scale (s : CReal) (p : List CReal) (x : CReal) :
    vkEvalRealPoly (vkRPolyDeriv (vkRPolyScale s p)) x = s * vkEvalRealPoly (vkRPolyDeriv p) x := by
  have haux : ∀ idx p, vkEvalRealPoly (vkRPolyDerivAux idx (vkRPolyScale s p)) x =
      s * vkEvalRealPoly (vkRPolyDerivAux idx p) x := by
    intro idx p; induction p generalizing idx with
    | nil => simp [vkRPolyScale, vkRPolyDerivAux, vkEvalRealPoly, CReal.mul_zero]
    | cons c cs ih =>
      change vkEvalRealPoly (vkRPolyDerivAux idx ((s * c) :: vkRPolyScale s cs)) x = _
      simp [vkRPolyDerivAux, vkEvalRealPoly, ih (idx + 1)]; grind
  cases p with
  | nil => simp [vkRPolyScale, vkRPolyDeriv, vkEvalRealPoly, CReal.mul_zero]
  | cons c cs => exact haux 1 cs

private theorem vkRPolyDeriv_lin_mul (r : CReal) (q : List CReal) (x : CReal) :
    vkEvalRealPoly (vkRPolyDeriv (vkRPolyMul [-r, (1 : CReal)] q)) x =
      vkEvalRealPoly q x + (x - r) * vkEvalRealPoly (vkRPolyDeriv q) x := by
  have h1 : vkRPolyMul [-r, (1 : CReal)] q =
      vkRPolyAdd (vkRPolyScale (-r) q) ((0 : CReal) :: vkRPolyAdd (vkRPolyScale (1 : CReal) q)
        ((0 : CReal) :: [])) := rfl
  have hmul : ∀ p : List CReal,
      vkEvalRealPoly (vkRPolyDeriv ((0 : CReal) :: p)) x =
        vkEvalRealPoly p x + x * vkEvalRealPoly (vkRPolyDeriv p) x := by
    intro p; cases p with
    | nil => simp [vkRPolyDeriv, vkRPolyDerivAux, vkEvalRealPoly]; grind
    | cons c cs =>
      simp only [vkRPolyDeriv, vkRPolyDerivAux, vkEvalRealPoly, vkRPolyDerivAux_shift 1 cs x]
      have h1c : CReal.ofRat (((1 : Nat) : Int) : Rat) = (1 : CReal) := rfl
      rw [h1c]; grind
  have h2 : vkEvalRealPoly
      (vkRPolyDeriv (vkRPolyAdd (vkRPolyScale (1 : CReal) q) [(0 : CReal)])) x =
      vkEvalRealPoly (vkRPolyDeriv q) x := by
    rw [vkRPolyDeriv_add, vkRPolyDeriv_scale]
    simp only [vkRPolyDeriv, vkRPolyDerivAux, vkEvalRealPoly, CReal.one_mul, CReal.add_zero]
  have h3 : vkEvalRealPoly (vkRPolyAdd (vkRPolyScale (1 : CReal) q) [(0 : CReal)]) x =
      vkEvalRealPoly q x := by
    rw [vkRPolyAdd_eval, vkRPolyScale_eval]
    simp only [vkEvalRealPoly, CReal.mul_zero, CReal.add_zero, CReal.one_mul]
  rw [h1, vkRPolyDeriv_add, vkRPolyDeriv_scale, hmul, h2, h3]; grind

private theorem vkRPolyDeriv_ofInt (p : List Int) (x : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly1Deriv p) x =
      vkEvalRealPoly (vkRPolyDeriv (p.map fun (c : Int) => CReal.ofRat (c : Rat))) x := by
  have haux : ∀ idx l,
      vkAlgEvalPoly1Real (vkAlgPoly1DerivAux idx l) x =
        vkEvalRealPoly (vkRPolyDerivAux idx (l.map fun (c : Int) => CReal.ofRat (c : Rat))) x := by
    intro idx l; induction l generalizing idx with
    | nil => rfl
    | cons c cs ih =>
      simp only [vkAlgPoly1DerivAux, vkAlgEvalPoly1Real, List.map_cons, vkRPolyDerivAux,
        vkEvalRealPoly, vkAlg_ofInt_mul, ih (idx + 1)]
  cases p with
  | nil => rfl
  | cons c cs =>
    unfold vkAlgPoly1Deriv
    rw [vkAlgEvalPoly1Real_norm]; exact haux 1 cs

private theorem vkRPoly_eq_deriv_of_eval_eq (a b : List CReal)
    (heq : ∀ x : CReal, vkEvalRealPoly a x = vkEvalRealPoly b x) (x : CReal) :
    vkEvalRealPoly (vkRPolyDeriv a) x = vkEvalRealPoly (vkRPolyDeriv b) x := by
  let diff := vkRPolyAdd a (vkRPolyScale (-1 : CReal) b)
  have hdiff0 : ∀ z, vkEvalRealPoly diff z = 0 := by
    intro z; dsimp [diff]; rw [vkRPolyAdd_eval, vkRPolyScale_eval, heq z]; grind
  let rs := (List.range diff.length).map fun (i : Nat) => CReal.ofRat ((i : Int) : Rat)
  have hpw : PairwiseNe rs := by simpa [rs] using vk_pairwiseNe_nat_range diff.length 0
  have hall0 := vkEvalRealPoly_eq_zero_of_too_many_roots diff rs hpw (by simp [rs])
    (fun r _ => hdiff0 r)
  have hderiv0 : ∀ idx l, (∀ c ∈ l, c = (0 : CReal)) →
      vkEvalRealPoly (vkRPolyDerivAux idx l) x = 0 := by
    intro idx l; induction l generalizing idx with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro h; simp only [vkRPolyDerivAux, vkEvalRealPoly, h c (List.mem_cons_self ..),
        ih (idx + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy))]; grind
  have hd0 : vkEvalRealPoly (vkRPolyDeriv diff) x = 0 := by
    cases hd : diff with
    | nil => rfl
    | cons c cs =>
      exact hderiv0 1 cs (fun y hy => hall0 y (hd ▸ List.mem_cons_of_mem _ hy))
  dsimp [diff] at hd0
  rw [vkRPolyDeriv_add, vkRPolyDeriv_scale] at hd0; grind

private theorem vkRPoly_div_lin (p : List CReal) (r : CReal) (hne : p ≠ [])
    (h0 : vkEvalRealPoly p r = 0) :
    ∃ q : List CReal, q.length < p.length ∧
      ∀ x : CReal, vkEvalRealPoly p x = (x - r) * vkEvalRealPoly q x := by
  have haux : ∀ l : List CReal,
      ∃ q : List CReal, q.length + 1 ≤ l.length + 1 ∧ (l ≠ [] → q.length < l.length) ∧
        ∀ x : CReal, vkEvalRealPoly l x - vkEvalRealPoly l r = (x - r) * vkEvalRealPoly q x := by
    intro l; induction l with
    | nil =>
      refine ⟨[], by simp, fun h => absurd rfl h, fun x => ?_⟩
      simp [vkEvalRealPoly]; grind
    | cons a rest ih =>
      obtain ⟨q, hqle, hqlt, hq⟩ := ih
      cases rest with
      | nil =>
        refine ⟨[], by simp, fun _ => by simp, fun x => ?_⟩
        simp [vkEvalRealPoly]; grind
      | cons b tail =>
        refine ⟨vkEvalRealPoly (b :: tail) r :: q, by simp at hqle ⊢; omega,
          fun _ => by have := hqlt (List.cons_ne_nil b tail); simp at this ⊢; omega,
          fun x => ?_⟩
        have hx := hq x
        simp only [vkEvalRealPoly] at hx ⊢; grind
  obtain ⟨q, _, hqlt, hq⟩ := haux p
  exact ⟨q, hqlt hne, fun x => by have := hq x; rw [h0, CReal.sub_zero] at this; exact this⟩

private noncomputable def vkRPolyPowLin (r : CReal) : Nat → List CReal
  | 0 => [(1 : CReal)]
  | k + 1 => vkRPolyMul [-r, (1 : CReal)] (vkRPolyPowLin r k)

private theorem vkRPolyPowLin_eval (r : CReal) (k : Nat) (x : CReal) :
    vkEvalRealPoly (vkRPolyPowLin r k) x = vkAlgRealPow (x - r) k := by
  induction k with
  | zero => simp [vkRPolyPowLin, vkAlgRealPow, vkEvalRealPoly]; grind
  | succ m ih =>
    simp only [vkRPolyPowLin, vkAlgRealPow, vkRPolyMul_eval, ih, vkEvalRealPoly]; grind

private theorem vkRPoly_factor_mult (p : List CReal) (r : CReal)
    (hnz : ∃ x : CReal, vkEvalRealPoly p x ≠ 0) :
    ∃ (m : Nat) (h : List CReal),
      vkEvalRealPoly h r ≠ 0 ∧
      ∀ x : CReal, vkEvalRealPoly p x = vkAlgRealPow (x - r) m * vkEvalRealPoly h x := by
  suffices ∀ n, ∀ p : List CReal, p.length ≤ n → (∃ x : CReal, vkEvalRealPoly p x ≠ 0) →
      ∃ (m : Nat) (h : List CReal),
        vkEvalRealPoly h r ≠ 0 ∧
        ∀ x : CReal, vkEvalRealPoly p x = vkAlgRealPow (x - r) m * vkEvalRealPoly h x from
    this p.length p (Nat.le_refl _) hnz
  intro n; induction n with
  | zero =>
    intro p hlen ⟨x, hx⟩
    cases p with
    | nil => simp [vkEvalRealPoly] at hx
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro p hlen hnz'
    by_cases hr0 : vkEvalRealPoly p r = 0
    · have hpne : p ≠ [] := by
        intro h0; subst h0; obtain ⟨x, hx⟩ := hnz'; simp [vkEvalRealPoly] at hx
      obtain ⟨q, hqlt, hq⟩ := vkRPoly_div_lin p r hpne hr0
      have hqnz : ∃ x : CReal, vkEvalRealPoly q x ≠ 0 := by
        obtain ⟨x, hx⟩ := hnz'
        exact ⟨x, fun h0 => hx (by rw [hq x, h0, CReal.mul_zero])⟩
      obtain ⟨m, h, hhr, hqm⟩ := ih q (by omega) hqnz
      refine ⟨m + 1, h, hhr, fun x => ?_⟩
      rw [hq x, hqm x]; simp only [vkAlgRealPow]; grind
    · exact ⟨0, p, hr0, fun x => by simp [vkAlgRealPow, CReal.one_mul]⟩

private theorem vkRPoly_deriv_powLin_mul (r : CReal) (m : Nat) (h : List CReal) (x : CReal) :
    vkEvalRealPoly (vkRPolyDeriv (vkRPolyMul (vkRPolyPowLin r m) h)) x =
      if m = 0 then vkEvalRealPoly (vkRPolyDeriv h) x
      else vkAlgRealPow (x - r) (m - 1) *
        (CReal.ofRat ((m : Int) : Rat) * vkEvalRealPoly h x +
         (x - r) * vkEvalRealPoly (vkRPolyDeriv h) x) := by
  induction m with
  | zero =>
    simp only [↓reduceIte]
    apply vkRPoly_eq_deriv_of_eval_eq; intro z
    rw [vkRPolyMul_eval, vkRPolyPowLin_eval]; simp [vkAlgRealPow, CReal.one_mul]
  | succ k ih =>
    have hne : k + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have hmulEq : ∀ z : CReal,
        vkEvalRealPoly (vkRPolyMul (vkRPolyPowLin r (k + 1)) h) z =
        vkEvalRealPoly (vkRPolyMul [-r, (1 : CReal)] (vkRPolyMul (vkRPolyPowLin r k) h)) z := by
      intro z
      rw [vkRPolyMul_eval, vkRPolyPowLin_eval, vkRPolyMul_eval, vkRPolyMul_eval,
        vkRPolyPowLin_eval]
      simp only [vkAlgRealPow, vkEvalRealPoly]; grind
    rw [vkRPoly_eq_deriv_of_eval_eq _ _ hmulEq x, vkRPolyDeriv_lin_mul, ih,
      vkRPolyMul_eval, vkRPolyPowLin_eval]
    cases k with
    | zero =>
      simp only [↓reduceIte, vkAlgRealPow]
      have h1c : CReal.ofRat (((1 : Nat) : Int) : Rat) = (1 : CReal) := rfl
      rw [h1c]; grind
    | succ j =>
      have hjne : j + 1 ≠ 0 := by omega
      simp only [hjne, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : vkAlgRealPow (x - r) (j + 1) = (x - r) * vkAlgRealPow (x - r) j := rfl
      have hcast : CReal.ofRat (((j + 2 : Nat) : Int) : Rat) =
          CReal.ofRat (((j + 1 : Nat) : Int) : Rat) + (1 : CReal) := by
        have hi : ((j + 2 : Nat) : Int) = ((j + 1 : Nat) : Int) + 1 := by omega
        rw [hi, vkAlg_ofInt_add]; rfl
      rw [hpow, hcast]; grind

private theorem vk_powLin_le_of_eq {r : CReal} {a b : Nat} {f g : List CReal}
    (hf : vkEvalRealPoly f r ≠ 0)
    (heq : ∀ x : CReal, vkAlgRealPow (x - r) a * vkEvalRealPoly f x =
      vkAlgRealPow (x - r) b * vkEvalRealPoly g x) :
    b ≤ a := by
  apply Classical.byContradiction; intro hgt
  have hlt : a < b := by omega
  have hdiff : ∀ x : CReal, x ≠ r →
      vkEvalRealPoly f x = vkAlgRealPow (x - r) (b - a) * vkEvalRealPoly g x := by
    intro x hxr
    have hpow : vkAlgRealPow (x - r) b = vkAlgRealPow (x - r) a * vkAlgRealPow (x - r) (b - a) := by
      have hsum : ∀ p q, vkAlgRealPow (x - r) (p + q) =
          vkAlgRealPow (x - r) p * vkAlgRealPow (x - r) q := by
        intro p q; induction p with
        | zero => simp [vkAlgRealPow, CReal.one_mul]
        | succ k ih => simp [Nat.succ_add, vkAlgRealPow, ih, CReal.mul_assoc]
      rw [← hsum a (b - a), Nat.add_sub_cancel' (by omega)]
    have hx := heq x; rw [hpow] at hx
    have hpowNe : vkAlgRealPow (x - r) a ≠ 0 := by
      have haux : ∀ t, vkAlgRealPow (x - r) t ≠ 0 := by
        intro t; induction t with
        | zero => exact CReal.one_ne_zero
        | succ k ih =>
          intro h0; rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
          · exact hxr (by grind)
          · exact ih h2
      exact haux a
    have hfac : vkAlgRealPow (x - r) a *
        (vkEvalRealPoly f x - vkAlgRealPow (x - r) (b - a) * vkEvalRealPoly g x) = 0 := by grind
    exact by have := (CReal.mul_eq_zero_iff.mp hfac).resolve_left hpowNe; grind
  have hzeroAll : ∀ x : CReal,
      vkEvalRealPoly f x = vkEvalRealPoly (vkRPolyMul (vkRPolyPowLin r (b - a)) g) x := by
    intro x
    by_cases hxr : x = r
    · rw [hxr]
      let d := vkRPolyAdd f (vkRPolyScale (-1 : CReal) (vkRPolyMul (vkRPolyPowLin r (b - a)) g))
      have hdnz : ∀ t, t ≠ r → vkEvalRealPoly d t = 0 := by
        intro t htr; dsimp [d]; rw [vkRPolyAdd_eval, vkRPolyScale_eval, vkRPolyMul_eval,
          vkRPolyPowLin_eval, hdiff t htr]; grind
      have hdr0 : vkEvalRealPoly d r = 0 := by
        apply Classical.byContradiction; intro hne0
        haveI := Classical.propDecidable
        let eps : CReal := if (0 : CReal) < vkEvalRealPoly d r then vkEvalRealPoly d r
          else -vkEvalRealPoly d r
        have hepsPos : (0 : CReal) < eps := by
          dsimp [eps]; split; assumption
          rename_i hnp
          rcases CReal.le_total 0 (vkEvalRealPoly d r) with h | h
          · exact absurd ⟨h, Ne.symm hne0⟩ hnp
          · exact (vkAlg_lt_iff _ _).mpr ⟨by grind, fun h0 => hne0 (by grind)⟩
        obtain ⟨δ, hδp, hδ⟩ := vkAlg_evalRealPoly_cont d r eps hepsPos
        have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
        let t := r + δ / (2 : CReal)
        have htd : (0 : CReal) < δ / (2 : CReal) := vkAlg_div_pos hδp vkAlg_zero_lt_two
        have htlt : δ / (2 : CReal) < δ := by
          have := vkAlg_mul_lt_of_pos_left (by grind : (1 : CReal) < (2 : CReal)) htd
          grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
        have htr : t ≠ r := by dsimp [t]; grind
        have hdt := hδ t (by dsimp [t]; grind) (by dsimp [t]; grind)
        rw [hdnz t htr] at hdt
        dsimp [eps] at hdt; split at hdt <;> grind
      dsimp [d] at hdr0
      rw [vkRPolyAdd_eval, vkRPolyScale_eval, CReal.neg_mul, CReal.one_mul] at hdr0
      have h0 := congrArg (· + vkEvalRealPoly (vkRPolyMul (vkRPolyPowLin r (b - a)) g) r) hdr0
      rwa [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero, CReal.zero_add] at h0
    · rw [vkRPolyMul_eval, vkRPolyPowLin_eval]; exact hdiff x hxr
  have hfr0 := hzeroAll r
  rw [vkRPolyMul_eval, vkRPolyPowLin_eval, show b - a = (b - a - 1) + 1 by omega] at hfr0
  simp only [vkAlgRealPow, CReal.sub_self, CReal.zero_mul] at hfr0
  exact hf hfr0

private theorem vkAlgPoly1_nonzero_exists_eval {p : List Int} (hne : vkAlgPoly1Norm p ≠ []) :
    ∃ x : CReal, vkAlgEvalPoly1Real p x ≠ 0 := by
  apply Classical.byContradiction; intro hall
  exact hne (vkAlgPoly1Norm_eq_nil_of_evalReal_zero fun x =>
    Classical.byContradiction fun hx => hall ⟨x, hx⟩)

public theorem vkAlg_squarefree_of_gcd_div {p pp g sf : List Int}
    (hpp : pp = vkAlgPoly1PrimPart p) (hppNe : pp ≠ [])
    (hg : vkAlgPoly1IsGcdQ pp (vkAlgPoly1Deriv pp) g)
    (hdiv : vkAlgPoly1Eq (vkAlgPoly1Mul g sf) pp)
    (hsfNorm : vkAlgPoly1Norm sf = sf) :
    vkAlgPoly1IsSquarefreeOf p sf := by
  have hpNormNe : vkAlgPoly1Norm p ≠ [] := by
    intro h0
    have hc0 : vkAlgPoly1Content p = 0 := (vkAlgPoly1Content_eq_zero_iff_norm p).mpr h0
    unfold vkAlgPoly1PrimPart at hpp; simp [hc0] at hpp; exact hppNe hpp
  have hppNorm : vkAlgPoly1Norm pp = pp := by
    rw [hpp]; unfold vkAlgPoly1PrimPart
    have hcne : vkAlgPoly1Content p ≠ 0 := fun h0 =>
      hpNormNe ((vkAlgPoly1Content_eq_zero_iff_norm p).mp h0)
    simp only [hcne, ↓reduceIte]; exact vkAlgPoly1Norm_idemp _
  have hsfNe : sf ≠ [] := by
    intro h0; subst h0
    have hmul0 : vkAlgPoly1Eq (vkAlgPoly1Mul g []) [] := by
      rw [vkAlgPoly1Eq_iff_evalReal]; intro x
      rw [vkAlgEvalPoly1Real_mul]; simp only [vkAlgEvalPoly1Real, CReal.mul_zero]
    have hpp0 : vkAlgPoly1Norm pp = [] := by
      rw [← hdiv]; exact hmul0
    rw [hppNorm] at hpp0; exact hppNe hpp0
  have hgNormNe : vkAlgPoly1Norm g ≠ [] := by
    intro h0
    have hmul0 : vkAlgPoly1Eq (vkAlgPoly1Mul g sf) [] := by
      rw [vkAlgPoly1Eq_iff_evalReal]; intro x
      rw [vkAlgEvalPoly1Real_mul, ← vkAlgEvalPoly1Real_norm g x, h0]
      simp only [vkAlgEvalPoly1Real, CReal.zero_mul]
    have hpp0 : vkAlgPoly1Norm pp = [] := by rw [← hdiv]; exact hmul0
    rw [hppNorm] at hpp0; exact hppNe hpp0
  have hsfCont1 : vkAlgPoly1Content sf = 1 := by
    let d := vkAlgPoly1Content sf
    have hd_pos : 0 < d := by
      by_cases hd0 : d = 0
      · exfalso
        have h0 := (vkAlgPoly1Content_eq_zero_iff_norm sf).mp hd0
        rw [hsfNorm] at h0; exact hsfNe h0
      · omega
    have hsfD : ∃ sf1, vkAlgPoly1Eq (vkAlgPoly1Scale (d : Int) sf1) sf := by
      refine ⟨sf.map fun c => c / (d : Int), ?_⟩
      rw [vkAlgPoly1Eq_iff_getD]; intro k
      rw [vkAlgPoly1Scale_getD]
      by_cases hk : k < sf.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
          List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          Option.getD_some]
        obtain ⟨q, hq⟩ := vkAlgPoly1Content_dvd sf (List.getElem_mem hk)
        rw [hq, Int.mul_ediv_cancel_left q (by omega)]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          Int.mul_zero]
    obtain ⟨sf1, hsf1⟩ := hsfD
    have hppD : vkAlgPoly1Eq (vkAlgPoly1Scale (d : Int) (vkAlgPoly1Mul g sf1)) pp := by
      rw [vkAlgPoly1Eq_iff_evalReal]; intro x
      have h1 := vkAlgPoly1Eq_evalReal hdiv x
      have h2 := vkAlgPoly1Eq_evalReal hsf1 x
      rw [vkAlgEvalPoly1Real_mul] at h1
      rw [vkAlgEvalPoly1Real_scale] at h2 ⊢
      rw [vkAlgEvalPoly1Real_mul, ← h1, ← h2]; grind
    have hd_dvd_pp : ∀ c ∈ pp, d ∣ c.natAbs := by
      intro c hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have hget := ((vkAlgPoly1Eq_iff_getD _ _).mp hppD) k
      rw [vkAlgPoly1Scale_getD] at hget
      have hppk : pp.getD k 0 = pp[k]'hk := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      rw [hppk] at hget
      have habs : pp[k].natAbs = d * ((vkAlgPoly1Mul g sf1).getD k 0).natAbs := by
        rw [← hget, Int.natAbs_mul, Int.natAbs_natCast]
      exact ⟨_, habs⟩
    have hd_dvd_1 : d ∣ vkAlgPoly1Content pp := by
      have haux : ∀ (xs : List Int) (acc : Nat), (d ∣ acc) → (∀ x ∈ xs, d ∣ x.natAbs) →
          d ∣ xs.foldl (fun a x => Nat.gcd a x.natAbs) acc := by
        intro xs; induction xs with
        | nil => intro acc hacc _; exact hacc
        | cons x rest ih =>
          intro acc hacc hall
          exact ih _ (Nat.dvd_gcd hacc (hall x (List.mem_cons_self ..)))
            (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      exact haux pp 0 (Nat.dvd_zero _) hd_dvd_pp
    have hppC1 : vkAlgPoly1Content pp = 1 := by
      rw [hpp]; exact vkAlgPoly1PrimPart_content_one (hpp ▸ hppNe)
    rw [hppC1] at hd_dvd_1; exact Nat.eq_one_of_dvd_one hd_dvd_1
  obtain ⟨cp, hcp, hpScale⟩ := vkAlgPoly1PrimPart_evalReal p
  have hppSameP : ∀ r : CReal, vkAlgEvalPoly1Real pp r = 0 ↔ vkAlgEvalPoly1Real p r = 0 := by
    intro r; rw [hpScale r, ← hpp]
    constructor
    · intro h0; rw [h0, CReal.mul_zero]
    · intro h0; exact (CReal.mul_eq_zero_iff.mp h0).resolve_left (vkAlg_ofInt_ne_zero (by omega))
  have hroot_core : ∀ r : CReal, vkAlgEvalPoly1Real pp r = 0 →
      vkAlgEvalPoly1Real sf r = 0 ∧ vkAlgEvalPoly1Real (vkAlgPoly1Deriv sf) r ≠ 0 := by
    intro r hppr0
    let ppR := pp.map fun (c : Int) => CReal.ofRat (c : Rat)
    let gR := g.map fun (c : Int) => CReal.ofRat (c : Rat)
    let sfR := sf.map fun (c : Int) => CReal.ofRat (c : Rat)
    have hppNz : ∃ x, vkEvalRealPoly ppR x ≠ 0 := by
      obtain ⟨x, hx⟩ := vkAlgPoly1_nonzero_exists_eval (hppNorm.symm ▸ hppNe)
      exact ⟨x, by rwa [← vkAlg_eval_eq_evalRealPoly]⟩
    have hgNz : ∃ x, vkEvalRealPoly gR x ≠ 0 := by
      obtain ⟨x, hx⟩ := vkAlgPoly1_nonzero_exists_eval hgNormNe
      exact ⟨x, by rwa [← vkAlg_eval_eq_evalRealPoly]⟩
    have hsfNz : ∃ x, vkEvalRealPoly sfR x ≠ 0 := by
      obtain ⟨x, hx⟩ := vkAlgPoly1_nonzero_exists_eval (hsfNorm.symm ▸ hsfNe)
      exact ⟨x, by rwa [← vkAlg_eval_eq_evalRealPoly]⟩
    obtain ⟨m, h, hhr, hppFac⟩ := vkRPoly_factor_mult ppR r hppNz
    obtain ⟨k, g1, hg1r, hgFac⟩ := vkRPoly_factor_mult gR r hgNz
    obtain ⟨j, s1, hs1r, hsfFac⟩ := vkRPoly_factor_mult sfR r hsfNz
    have hmPos : 1 ≤ m := by
      cases m with
      | zero =>
        have h0 := hppFac r
        rw [← vkAlg_eval_eq_evalRealPoly, hppr0] at h0
        simp [vkAlgRealPow, CReal.one_mul] at h0; exact absurd h0.symm hhr
      | succ _ => omega
    have hkj : k + j = m := by
      have heq1 : ∀ x : CReal, vkAlgRealPow (x - r) m * vkEvalRealPoly h x =
          vkAlgRealPow (x - r) (k + j) * vkEvalRealPoly (vkRPolyMul g1 s1) x := by
        intro x
        have hd := vkAlgPoly1Eq_evalReal hdiv x
        rw [vkAlgEvalPoly1Real_mul, vkAlg_eval_eq_evalRealPoly, vkAlg_eval_eq_evalRealPoly,
          vkAlg_eval_eq_evalRealPoly] at hd
        rw [← hppFac x, ← hd, hgFac x, hsfFac x, vkRPolyMul_eval]
        have hpowAdd : ∀ a b, vkAlgRealPow (x - r) (a + b) =
            vkAlgRealPow (x - r) a * vkAlgRealPow (x - r) b := by
          intro a b; induction a with
          | zero => simp [vkAlgRealPow, CReal.one_mul]
          | succ u ih => simp [Nat.succ_add, vkAlgRealPow, ih, CReal.mul_assoc]
        rw [hpowAdd k j]; grind
      have hle1 : k + j ≤ m := vk_powLin_le_of_eq hhr heq1
      have hle2 : m ≤ k + j :=
        vk_powLin_le_of_eq (by
          rw [vkRPolyMul_eval]; intro h0
          rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
          · exact hg1r h1
          · exact hs1r h2)
          (fun x => (heq1 x).symm)
      omega
    have hppDerivFac : ∀ x : CReal,
        vkAlgEvalPoly1Real (vkAlgPoly1Deriv pp) x =
          vkAlgRealPow (x - r) (m - 1) *
            vkEvalRealPoly (vkRPolyAdd (vkRPolyScale (CReal.ofRat ((m : Int) : Rat)) h)
              (vkRPolyMul [-r, (1 : CReal)] (vkRPolyDeriv h))) x := by
      intro x
      rw [vkRPolyDeriv_ofInt]
      have hEqP : ∀ z, vkEvalRealPoly ppR z =
          vkEvalRealPoly (vkRPolyMul (vkRPolyPowLin r m) h) z := by
        intro z; rw [hppFac z, vkRPolyMul_eval, vkRPolyPowLin_eval]
      rw [vkRPoly_eq_deriv_of_eval_eq _ _ hEqP x, vkRPoly_deriv_powLin_mul]
      have hmne : m ≠ 0 := by omega
      simp only [hmne, ↓reduceIte]
      rw [vkRPolyAdd_eval, vkRPolyScale_eval, vkRPolyMul_eval]; simp [vkEvalRealPoly]; grind
    obtain ⟨_, ⟨cd, qd, hcd, hdEq⟩, ⟨cb, ub, vb, hcb, hbez⟩⟩ := hg
    have hkLe : k ≤ m - 1 := by
      let fD := vkRPolyScale (CReal.ofRat (cd : Rat))
        (vkRPolyAdd (vkRPolyScale (CReal.ofRat ((m : Int) : Rat)) h)
          (vkRPolyMul [-r, (1 : CReal)] (vkRPolyDeriv h)))
      have hfDr : vkEvalRealPoly fD r ≠ 0 := by
        dsimp [fD]; rw [vkRPolyScale_eval, vkRPolyAdd_eval, vkRPolyScale_eval, vkRPolyMul_eval]
        simp only [vkEvalRealPoly]
        have h1 : (-r + r * ((1 : CReal) + r * 0)) * vkEvalRealPoly (vkRPolyDeriv h) r = 0 := by
          grind
        rw [h1, CReal.add_zero]
        intro h0
        rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | h2
        · exact vkAlg_ofInt_ne_zero hcd hc0
        · rcases CReal.mul_eq_zero_iff.mp h2 with hm0 | hh0
          · exact vkAlg_ofInt_ne_zero (by omega) hm0
          · exact hhr hh0
      apply vk_powLin_le_of_eq (f := fD)
        (g := vkRPolyMul (qd.map fun (c : Int) => CReal.ofRat (c : Rat)) g1) hfDr
      intro x
      have hx := vkAlgPoly1Eq_evalReal hdEq x
      rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul, hppDerivFac x,
        vkAlg_eval_eq_evalRealPoly qd, vkAlg_eval_eq_evalRealPoly g, hgFac x] at hx
      dsimp [fD]
      rw [vkRPolyScale_eval, vkRPolyMul_eval]
      have h1 : vkAlgRealPow (x - r) (m - 1) *
          (CReal.ofRat (cd : Rat) *
            vkEvalRealPoly (vkRPolyAdd (vkRPolyScale (CReal.ofRat ((m : Int) : Rat)) h)
              (vkRPolyMul [-r, (1 : CReal)] (vkRPolyDeriv h))) x) =
          CReal.ofRat (cd : Rat) * (vkAlgRealPow (x - r) (m - 1) *
            vkEvalRealPoly (vkRPolyAdd (vkRPolyScale (CReal.ofRat ((m : Int) : Rat)) h)
              (vkRPolyMul [-r, (1 : CReal)] (vkRPolyDeriv h))) x) := by grind
      rw [h1, hx]; grind
    have hkGe : m - 1 ≤ k := by
      let uR := ub.map fun (c : Int) => CReal.ofRat (c : Rat)
      let vR := vb.map fun (c : Int) => CReal.ofRat (c : Rat)
      let rhs := vkRPolyAdd
        (vkRPolyMul uR (vkRPolyMul [-r, (1 : CReal)] h))
        (vkRPolyMul vR (vkRPolyAdd (vkRPolyScale (CReal.ofRat ((m : Int) : Rat)) h)
          (vkRPolyMul [-r, (1 : CReal)] (vkRPolyDeriv h))))
      have hg1Ne : vkEvalRealPoly (vkRPolyScale (CReal.ofRat (cb : Rat)) g1) r ≠ 0 := by
        rw [vkRPolyScale_eval]; intro h0
        rcases CReal.mul_eq_zero_iff.mp h0 with hc0 | h1
        · exact vkAlg_ofInt_ne_zero hcb hc0
        · exact hg1r h1
      apply vk_powLin_le_of_eq (f := vkRPolyScale (CReal.ofRat (cb : Rat)) g1) (g := rhs) hg1Ne
      intro x
      have hx := vkAlgPoly1Eq_evalReal hbez x
      rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul,
        vkAlgEvalPoly1Real_mul, vkAlg_eval_eq_evalRealPoly g, hgFac x,
        vkAlg_eval_eq_evalRealPoly ub, vkAlg_eval_eq_evalRealPoly vb,
        vkAlg_eval_eq_evalRealPoly pp, hppFac x, hppDerivFac x] at hx
      have hpowM : vkAlgRealPow (x - r) m = vkAlgRealPow (x - r) (m - 1) * (x - r) := by
        have h1 : ∀ t, vkAlgRealPow (x - r) (t + 1) = vkAlgRealPow (x - r) t * (x - r) := by
          intro t; induction t with
          | zero => simp only [vkAlgRealPow, CReal.one_mul, CReal.mul_one]
          | succ u ih =>
            change (x - r) * vkAlgRealPow (x - r) (u + 1) =
              ((x - r) * vkAlgRealPow (x - r) u) * (x - r)
            rw [ih, CReal.mul_assoc]
        rw [← h1 (m - 1), Nat.sub_add_cancel hmPos]
      rw [vkRPolyScale_eval]; dsimp [rhs, uR, vR]
      rw [vkRPolyAdd_eval, vkRPolyMul_eval, vkRPolyMul_eval, vkRPolyMul_eval]
      have hlin : vkEvalRealPoly [-r, (1 : CReal)] x = x - r := by
        simp only [vkEvalRealPoly, CReal.mul_zero, CReal.add_zero, CReal.mul_one]; grind
      rw [hlin]
      have hL : vkAlgRealPow (x - r) k * (CReal.ofRat (cb : Rat) * vkEvalRealPoly g1 x) =
          CReal.ofRat (cb : Rat) * (vkAlgRealPow (x - r) k * vkEvalRealPoly g1 x) := by grind
      rw [hL, hx, hpowM]; grind
    have hj1 : j = 1 := by omega
    subst hj1
    refine ⟨?_, ?_⟩
    · rw [vkAlg_eval_eq_evalRealPoly, hsfFac r]
      simp only [vkAlgRealPow, CReal.sub_self, CReal.zero_mul]
    · rw [vkRPolyDeriv_ofInt]
      have hEqS : ∀ z, vkEvalRealPoly sfR z =
          vkEvalRealPoly (vkRPolyMul (vkRPolyPowLin r 1) s1) z := by
        intro z; rw [hsfFac z, vkRPolyMul_eval, vkRPolyPowLin_eval]
      rw [vkRPoly_eq_deriv_of_eval_eq _ _ hEqS r, vkRPoly_deriv_powLin_mul]
      simp only [show (1 = 0) = False by decide, ↓reduceIte, Nat.sub_self, vkAlgRealPow,
        CReal.sub_self, CReal.zero_mul, CReal.add_zero, CReal.one_mul]
      have h1c : CReal.ofRat (((1 : Nat) : Int) : Rat) = (1 : CReal) := rfl
      rw [h1c, CReal.one_mul]; exact hs1r
  refine ⟨⟨fun h0 => absurd h0 hpNormNe, fun h0 => absurd h0 hsfNe⟩,
    fun _ => hsfCont1, ⟨g, hpp ▸ hdiv⟩, fun r => ?_, fun _ r hsr => ?_⟩
  · rw [← hppSameP r]
    constructor
    · intro hsf0
      have hd := vkAlgPoly1Eq_evalReal hdiv r
      rw [vkAlgEvalPoly1Real_mul, hsf0, CReal.mul_zero] at hd; exact hd.symm
    · intro hpp0; exact (hroot_core r hpp0).1
  · have hpp0 : vkAlgEvalPoly1Real pp r = 0 := by
      have hd := vkAlgPoly1Eq_evalReal hdiv r
      rw [vkAlgEvalPoly1Real_mul, hsr, CReal.mul_zero] at hd; exact hd.symm
    exact (hroot_core r hpp0).2

public theorem vkAlg_squarefree_of_len_le_two {p pp : List Int}
    (hpp : pp = vkAlgPoly1PrimPart p) (hlen : pp.length ≤ 2) :
    vkAlgPoly1IsSquarefreeOf p pp := by
  by_cases hne : pp = []
  · subst hne
    have hp0 : vkAlgPoly1Norm p = [] := by
      by_cases hc : vkAlgPoly1Content p = 0
      · exact (vkAlgPoly1Content_eq_zero_iff_norm p).mp hc
      · exfalso
        obtain ⟨_, _, hsc⟩ := vkAlgPoly1PrimPart_scale p
        rw [← hpp] at hsc
        have h0 : vkAlgPoly1Norm p = [] := by rw [← hsc]; rfl
        exact hc ((vkAlgPoly1Content_eq_zero_iff_norm p).mpr h0)
    refine ⟨⟨fun _ => rfl, fun _ => hp0⟩, fun h => absurd rfl h,
      ⟨[1], by rw [← hpp]; rfl⟩, fun r => ?_, fun h => absurd rfl h⟩
    rw [← vkAlgEvalPoly1Real_norm p r, hp0]
  · have hpNormNe : vkAlgPoly1Norm p ≠ [] := by
      intro h0
      have hc0 := (vkAlgPoly1Content_eq_zero_iff_norm p).mpr h0
      unfold vkAlgPoly1PrimPart at hpp; simp [hc0] at hpp; exact hne hpp
    have hppNorm : vkAlgPoly1Norm pp = pp := by
      rw [hpp]; unfold vkAlgPoly1PrimPart
      have hcne : vkAlgPoly1Content p ≠ 0 := fun h0 =>
        hpNormNe ((vkAlgPoly1Content_eq_zero_iff_norm p).mp h0)
      simp only [hcne, ↓reduceIte]; exact vkAlgPoly1Norm_idemp _
    obtain ⟨cp, hcp, hpScale⟩ := vkAlgPoly1PrimPart_evalReal p
    have hmul1 : vkAlgPoly1Eq (vkAlgPoly1Mul [1] pp) pp := by
      rw [vkAlgPoly1Eq_iff_evalReal]; intro x
      rw [vkAlgEvalPoly1Real_mul]
      simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero]
      exact CReal.one_mul _
    refine ⟨⟨fun h0 => absurd h0 hpNormNe, fun h0 => absurd h0 hne⟩,
      fun _ => hpp ▸ vkAlgPoly1PrimPart_content_one (hpp ▸ hne),
      ⟨[1], hpp ▸ hmul1⟩, fun r => ?_, fun _ r hr0 => ?_⟩
    · rw [hpScale r, ← hpp]
      constructor
      · intro h0; rw [h0, CReal.mul_zero]
      · intro h0; exact (CReal.mul_eq_zero_iff.mp h0).resolve_left (vkAlg_ofInt_ne_zero (by omega))
    · have hlastNe : pp.getLast hne ≠ 0 := by
        have h1 := vkAlgPoly1Norm_last_ne (p := pp) (by rw [hppNorm]; exact hne)
        simpa [hppNorm] using h1
      match pp, hlen, hne, hlastNe, hr0 with
      | [c0], _, _, hc0, h0 =>
        simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero] at h0
        exact absurd h0 (vkAlg_ofInt_ne_zero hc0)
      | [c0, c1], _, _, hc1, _ =>
        simp only [vkAlgPoly1Deriv, vkAlgPoly1DerivAux, vkAlgEvalPoly1Real_norm]
        simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero]
        have hc1' : c1 ≠ 0 := by simpa using hc1
        exact vkAlg_ofInt_ne_zero (by omega)

public theorem vkAlg_squarefree_of_gcd_len_le_one {p pp g : List Int}
    (hpp : pp = vkAlgPoly1PrimPart p) (hppNe : pp ≠ [])
    (hg : vkAlgPoly1IsGcdQ pp (vkAlgPoly1Deriv pp) g)
    (hgNorm : vkAlgPoly1Norm g = g) (hglen : g.length ≤ 1) :
    vkAlgPoly1IsSquarefreeOf p pp := by
  have hpNormNe : vkAlgPoly1Norm p ≠ [] := by
    intro h0
    have hc0 := (vkAlgPoly1Content_eq_zero_iff_norm p).mpr h0
    unfold vkAlgPoly1PrimPart at hpp; simp [hc0] at hpp; exact hppNe hpp
  have hppNorm : vkAlgPoly1Norm pp = pp := by
    rw [hpp]; unfold vkAlgPoly1PrimPart
    have hcne : vkAlgPoly1Content p ≠ 0 := fun h0 =>
      hpNormNe ((vkAlgPoly1Content_eq_zero_iff_norm p).mp h0)
    simp only [hcne, ↓reduceIte]; exact vkAlgPoly1Norm_idemp _
  have hgNe : g ≠ [] := by
    intro h0; subst h0
    obtain ⟨⟨ca, qa, hca, haEq⟩, _, _⟩ := hg
    have hpp0 : vkAlgPoly1Norm pp = [] := by
      apply vkAlgPoly1Norm_eq_nil_of_evalReal_zero; intro x
      have hx := vkAlgPoly1Eq_evalReal haEq x
      rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul] at hx
      simp only [vkAlgEvalPoly1Real, CReal.mul_zero] at hx
      exact (CReal.mul_eq_zero_iff.mp hx).resolve_left (vkAlg_ofInt_ne_zero hca)
    rw [hppNorm] at hpp0; exact hppNe hpp0
  have hgConstNe : ∀ r : CReal, vkAlgEvalPoly1Real g r ≠ 0 := by
    intro r
    have hlastNe : g.getLast hgNe ≠ 0 := by
      have h1 := vkAlgPoly1Norm_last_ne (p := g) (by rw [hgNorm]; exact hgNe)
      simpa [hgNorm] using h1
    match g, hglen, hgNe, hlastNe with
    | [g0], _, _, hg0 =>
      simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero]
      exact vkAlg_ofInt_ne_zero hg0
  obtain ⟨cp, hcp, hpScale⟩ := vkAlgPoly1PrimPart_evalReal p
  have hmul1 : vkAlgPoly1Eq (vkAlgPoly1Mul [1] pp) pp := by
    rw [vkAlgPoly1Eq_iff_evalReal]; intro x
    rw [vkAlgEvalPoly1Real_mul]
    simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero]
    exact CReal.one_mul _
  refine ⟨⟨fun h0 => absurd h0 hpNormNe, fun h0 => absurd h0 hppNe⟩,
    fun _ => hpp ▸ vkAlgPoly1PrimPart_content_one (hpp ▸ hppNe),
    ⟨[1], hpp ▸ hmul1⟩, fun r => ?_, fun _ r hr0 hdr0 => ?_⟩
  · rw [hpScale r, ← hpp]
    constructor
    · intro h0; rw [h0, CReal.mul_zero]
    · intro h0; exact (CReal.mul_eq_zero_iff.mp h0).resolve_left (vkAlg_ofInt_ne_zero (by omega))
  · exact hgConstNe r (((vkAlgPoly1IsGcdQ_common_roots hg).2.2 r).mpr ⟨hr0, hdr0⟩)

/-! ## 5. Tight Cauchy Root Bound & Exact Sturm Root Counting -/

private theorem vk_eval_abs_bound (pre : List Int) (M : Nat)
    (hM : ∀ c ∈ pre, c.natAbs ≤ M) (x ax : CReal)
    (hax : ax = x ∨ ax = -x)
    (hB : CReal.ofRat (((M + 1 : Nat) : Int) : Rat) ≤ ax) :
    -(vkAlgRealPow ax pre.length - (1 : CReal)) ≤ vkAlgEvalPoly1Real pre x ∧
    vkAlgEvalPoly1Real pre x ≤ vkAlgRealPow ax pre.length - (1 : CReal) := by
  have hax1 : (1 : CReal) ≤ ax := by
    have h1 : (1 : CReal) ≤ CReal.ofRat (((M + 1 : Nat) : Int) : Rat) :=
      (CReal.ofRat_le_iff 1 _).mpr (by exact_mod_cast (show (1 : Int) ≤ (M + 1 : Nat) by omega))
    exact CReal.le_trans h1 hB
  have hax0 : (0 : CReal) ≤ ax := CReal.le_trans vkAlg_zero_lt_one.1 hax1
  induction pre with
  | nil =>
    simp only [List.length_nil, vkAlgRealPow, vkAlgEvalPoly1Real]
    exact ⟨by grind, by grind⟩
  | cons c rest ih =>
    have ⟨ihL, ihR⟩ := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
    have hcM : c.natAbs ≤ M := hM c (List.mem_cons_self ..)
    have hcLe : CReal.ofRat (c : Rat) ≤ ax - (1 : CReal) := by
      have h1 : CReal.ofRat (c : Rat) ≤ CReal.ofRat ((M : Int) : Rat) :=
        (CReal.ofRat_le_iff _ _).mpr (by exact_mod_cast (show c ≤ (M : Int) by omega))
      have h2 : CReal.ofRat (((M + 1 : Nat) : Int) : Rat) =
          CReal.ofRat ((M : Int) : Rat) + (1 : CReal) := by
        have hi : ((M + 1 : Nat) : Int) = (M : Int) + 1 := by omega
        rw [hi, vkAlg_ofInt_add]; rfl
      rw [h2] at hB; grind
    have hcGe : -(ax - (1 : CReal)) ≤ CReal.ofRat (c : Rat) := by
      have h1 : CReal.ofRat ((-(M : Int) : Int) : Rat) ≤ CReal.ofRat (c : Rat) :=
        (CReal.ofRat_le_iff _ _).mpr (by exact_mod_cast (show -(M : Int) ≤ c by omega))
      rw [vkAlg_ofInt_neg] at h1
      have h2 : CReal.ofRat (((M + 1 : Nat) : Int) : Rat) =
          CReal.ofRat ((M : Int) : Rat) + (1 : CReal) := by
        have hi : ((M + 1 : Nat) : Int) = (M : Int) + 1 := by omega
        rw [hi, vkAlg_ofInt_add]; rfl
      rw [h2] at hB; grind
    have hmul : -(ax * (vkAlgRealPow ax rest.length - (1 : CReal))) ≤
        x * vkAlgEvalPoly1Real rest x ∧
        x * vkAlgEvalPoly1Real rest x ≤ ax * (vkAlgRealPow ax rest.length - (1 : CReal)) := by
      rcases hax with rfl | hneg
      · have h1 := CReal.mul_le_mul_of_nonneg_left ihL hax0
        have h2 := CReal.mul_le_mul_of_nonneg_left ihR hax0
        rw [CReal.mul_neg] at h1; exact ⟨h1, h2⟩
      · have hxEq : x = -ax := by grind
        rw [hxEq, CReal.neg_mul]
        have h1 := CReal.mul_le_mul_of_nonneg_left ihL hax0
        have h2 := CReal.mul_le_mul_of_nonneg_left ihR hax0
        rw [CReal.mul_neg] at h1; exact ⟨by grind, by grind⟩
    simp only [List.length_cons, vkAlgEvalPoly1Real]
    have hpow : vkAlgRealPow ax (rest.length + 1) = ax * vkAlgRealPow ax rest.length := rfl
    rw [hpow]; exact ⟨by grind, by grind⟩

private theorem vk_eval_snoc (pre : List Int) (lc : Int) (x : CReal) :
    vkAlgEvalPoly1Real (pre ++ [lc]) x =
      vkAlgEvalPoly1Real pre x + CReal.ofRat (lc : Rat) * vkAlgRealPow x pre.length := by
  induction pre with
  | nil => simp [vkAlgEvalPoly1Real, vkAlgRealPow]; grind
  | cons c rest ih =>
    simp only [List.cons_append, List.length_cons, vkAlgEvalPoly1Real, vkAlgRealPow, ih]; grind

private theorem vk_realPow_neg (ax : CReal) (d : Nat) :
    vkAlgRealPow (-ax) d = (if d % 2 = 1 then -(1 : CReal) else (1 : CReal)) *
      vkAlgRealPow ax d := by
  induction d with
  | zero => simp [vkAlgRealPow]; grind
  | succ k ih =>
    simp only [vkAlgRealPow, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hkm | hkm
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hkm, hk1]; grind
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hkm, hk1]; grind

private theorem vk_realSign_of_pos {x : CReal} (h : (0 : CReal) < x) : vkAlgRealSign x = 1 := by
  unfold vkAlgRealSign; simp [h]

private theorem vk_realSign_of_neg {x : CReal} (h : x < (0 : CReal)) : vkAlgRealSign x = -1 := by
  have hnp : ¬ (0 : CReal) < x := fun hp => (vkAlg_lt_iff _ _).mp h |>.2 hp.1
  unfold vkAlgRealSign; simp [hnp, h]

/-- **Tight Cauchy Root Bound & Exact Asymptotic Sign Theorem**:
for any nonzero polynomial `p` with `∀ c ∈ p, |c| ≤ M`, at `x ≥ M + 1` (resp. `x ≤ -(M + 1)`),
`p(x)` is strictly nonzero with exact asymptotic sign `sgn(lc(norm p))` (resp.
`(-1)^deg * sgn(lc(norm p))`), and every real root `r` of `p` lies in `(-(M + 1), M + 1)`! -/
public theorem vkAlg_cauchy_root_bound {p : List Int} (hne : vkAlgPoly1Norm p ≠ [])
    {M : Nat} (hM : ∀ c ∈ p, c.natAbs ≤ M) :
    let pn := vkAlgPoly1Norm p
    let B : CReal := CReal.ofRat (((M + 1 : Nat) : Int) : Rat)
    let lcs : Int := vkAlgIntSign (vkAlgPoly1Lc pn)
    (∀ x : CReal, B ≤ x → vkAlgRealSign (vkAlgEvalPoly1Real p x) = lcs ∧
      vkAlgEvalPoly1Real p x ≠ (0 : CReal)) ∧
    (∀ x : CReal, x ≤ -B →
      vkAlgRealSign (vkAlgEvalPoly1Real p x) =
        (if (pn.length - 1) % 2 = 1 then -lcs else lcs) ∧
      vkAlgEvalPoly1Real p x ≠ (0 : CReal)) ∧
    (∀ r : CReal, vkAlgEvalPoly1Real p r = (0 : CReal) → -B < r ∧ r < B) := by
  intro pn B lcs
  have hpnSub : ∀ c ∈ pn, c ∈ p := by
    have hdwSub : ∀ (l : List Int) (x : Int), x ∈ l.dropWhile (· == 0) → x ∈ l := by
      intro l; induction l with
      | nil => intro x hx; exact hx
      | cons a as ih =>
        intro x hx; simp only [List.dropWhile_cons] at hx
        split at hx
        · exact List.mem_cons_of_mem _ (ih x hx)
        · exact hx
    intro c hc
    have h1 : c ∈ p.reverse.dropWhile (· == 0) := by
      rw [← List.mem_reverse]; exact hc
    exact List.mem_reverse.mp (hdwSub p.reverse c h1)
  have hlast : pn.getLast hne ≠ 0 := vkAlgPoly1Norm_last_ne hne
  let pre := pn.dropLast
  let lc := pn.getLast hne
  have hsnoc : pre ++ [lc] = pn := by
    have haux : ∀ (l : List Int) (hl : l ≠ []), l.dropLast ++ [l.getLast hl] = l := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a as ih =>
        intro _
        cases as with
        | nil => rfl
        | cons b bs =>
          change a :: ((b :: bs).dropLast ++ [(b :: bs).getLast (List.cons_ne_nil _ _)]) =
            a :: b :: bs
          rw [ih (List.cons_ne_nil _ _)]
    exact haux pn hne
  have hpreLen : pre.length = pn.length - 1 := by
    have h := congrArg List.length hsnoc; simp at h; omega
  have hlcEq : vkAlgPoly1Lc pn = lc := by
    unfold vkAlgPoly1Lc
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
  have hpreM : ∀ c ∈ pre, c.natAbs ≤ M := fun c hc => by
    apply hM c (hpnSub c _); rw [← hsnoc]; exact List.mem_append_left _ hc
  have hBpos : (0 : CReal) < B := vkAlg_ofInt_pos (by omega)
  have hcore : ∀ (x ax : CReal), (ax = x ∨ ax = -x) → B ≤ ax →
      let term : CReal := CReal.ofRat (lc : Rat) * vkAlgRealPow x pre.length
      (0 < term → (0 : CReal) < vkAlgEvalPoly1Real p x) ∧
      (term < 0 → vkAlgEvalPoly1Real p x < (0 : CReal)) := by
    intro x ax hax hBx term
    have ⟨hbL, hbR⟩ := vk_eval_abs_bound pre M hpreM x ax hax hBx
    have haxPos : (0 : CReal) < ax := (vkAlg_lt_iff _ _).mpr
      ⟨CReal.le_trans hBpos.1 hBx, fun h => (vkAlg_lt_iff _ _).mp hBpos |>.2 (CReal.le_trans hBx h)⟩
    have hpowPos : (0 : CReal) < vkAlgRealPow ax pre.length := vkAlg_realPow_pos haxPos _
    have hpowAbs : vkAlgRealPow x pre.length = vkAlgRealPow ax pre.length ∨
        vkAlgRealPow x pre.length = -vkAlgRealPow ax pre.length := by
      rcases hax with rfl | hneg
      · exact Or.inl rfl
      · have hx : x = -ax := by grind
        rw [hx, vk_realPow_neg]
        split
        · exact Or.inr (by grind)
        · exact Or.inl (by grind)
    have hlcGe1 : (1 : CReal) ≤ CReal.ofRat (lc : Rat) ∨ CReal.ofRat (lc : Rat) ≤ -(1 : CReal) := by
      by_cases hpos : 0 < lc
      · left; exact (CReal.ofRat_le_iff 1 _).mpr (by exact_mod_cast (show (1 : Int) ≤ lc by omega))
      · right
        have hneg : lc ≤ -1 := by omega
        have h1 : CReal.ofRat (lc : Rat) ≤ CReal.ofRat ((-1 : Int) : Rat) :=
          (CReal.ofRat_le_iff _ _).mpr (by exact_mod_cast hneg)
        rwa [vkAlg_ofInt_neg] at h1
    have hpe : vkAlgEvalPoly1Real p x = vkAlgEvalPoly1Real pre x + term := by
      rw [← vkAlgEvalPoly1Real_norm p x]; change vkAlgEvalPoly1Real pn x = _
      rw [← hsnoc, vk_eval_snoc]
    refine ⟨fun htPos => ?_, fun htNeg => ?_⟩
    · have hge : vkAlgRealPow ax pre.length ≤ term := by
        dsimp only [term] at htPos ⊢
        rcases hlcGe1 with h1 | h1 <;> rcases hpowAbs with hp | hp <;> rw [hp] at htPos ⊢
        · have := CReal.mul_le_mul_of_nonneg_right h1 hpowPos.1; rwa [CReal.one_mul] at this
        · exfalso
          have := CReal.mul_le_mul_of_nonneg_right h1 hpowPos.1; rw [CReal.one_mul] at this
          rw [CReal.mul_neg] at htPos; grind
        · exfalso
          have := CReal.mul_le_mul_of_nonneg_right
            (by grind : (1 : CReal) ≤ -CReal.ofRat (lc : Rat)) hpowPos.1
          rw [CReal.one_mul, CReal.neg_mul] at this; grind
        · have := CReal.mul_le_mul_of_nonneg_right
            (by grind : (1 : CReal) ≤ -CReal.ofRat (lc : Rat)) hpowPos.1
          rw [CReal.one_mul] at this; grind
      rw [hpe]; grind
    · have hle : term ≤ -vkAlgRealPow ax pre.length := by
        dsimp only [term] at htNeg ⊢
        rcases hlcGe1 with h1 | h1 <;> rcases hpowAbs with hp | hp <;> rw [hp] at htNeg ⊢
        · exfalso
          have := CReal.mul_le_mul_of_nonneg_right h1 hpowPos.1; rw [CReal.one_mul] at this; grind
        · have := CReal.mul_le_mul_of_nonneg_right h1 hpowPos.1; rw [CReal.one_mul] at this
          rw [CReal.mul_neg]; grind
        · have := CReal.mul_le_mul_of_nonneg_right
            (by grind : (1 : CReal) ≤ -CReal.ofRat (lc : Rat)) hpowPos.1
          rw [CReal.one_mul, CReal.neg_mul] at this; grind
        · exfalso
          have := CReal.mul_le_mul_of_nonneg_right
            (by grind : (1 : CReal) ≤ -CReal.ofRat (lc : Rat)) hpowPos.1
          rw [CReal.one_mul] at this; grind
      rw [hpe]; grind
  have hPosCase : ∀ x : CReal, B ≤ x → vkAlgRealSign (vkAlgEvalPoly1Real p x) = lcs ∧
      vkAlgEvalPoly1Real p x ≠ (0 : CReal) := by
    intro x hBx
    have hxPos : (0 : CReal) < x := (vkAlg_lt_iff _ _).mpr
      ⟨CReal.le_trans hBpos.1 hBx, fun h => (vkAlg_lt_iff _ _).mp hBpos |>.2 (CReal.le_trans hBx h)⟩
    have hpowPos := vkAlg_realPow_pos hxPos pre.length
    have ⟨hcP, hcN⟩ := hcore x x (Or.inl rfl) hBx
    by_cases hlcP : 0 < lc
    · have hlcs : lcs = 1 := by
        dsimp [lcs]; rw [hlcEq]; unfold vkAlgIntSign; simp [show ¬ lc < 0 by omega, hlcP]
      have htP : (0 : CReal) < CReal.ofRat (lc : Rat) * vkAlgRealPow x pre.length := by
        have := vkAlg_mul_lt_of_pos_right (vkAlg_ofInt_pos hlcP) hpowPos
        rwa [CReal.zero_mul] at this
      have hpP := hcP htP
      exact ⟨by rw [hlcs, vk_realSign_of_pos hpP], hpP.2.symm⟩
    · have hlcN : lc < 0 := by omega
      have hlcs : lcs = -1 := by dsimp [lcs]; rw [hlcEq]; unfold vkAlgIntSign; simp [hlcN]
      have htN : CReal.ofRat (lc : Rat) * vkAlgRealPow x pre.length < (0 : CReal) := by
        have hlcR : CReal.ofRat (lc : Rat) < (0 : CReal) :=
          (vkAlg_ofRat_lt_iff _ 0).mpr (by exact_mod_cast hlcN)
        have := vkAlg_mul_lt_of_pos_right hlcR hpowPos; rwa [CReal.zero_mul] at this
      have hpN := hcN htN
      exact ⟨by rw [hlcs, vk_realSign_of_neg hpN], hpN.2⟩
  have hNegCase : ∀ x : CReal, x ≤ -B →
      vkAlgRealSign (vkAlgEvalPoly1Real p x) =
        (if (pn.length - 1) % 2 = 1 then -lcs else lcs) ∧
      vkAlgEvalPoly1Real p x ≠ (0 : CReal) := by
    intro x hxB
    have hBx : B ≤ -x := by grind
    have haxPos : (0 : CReal) < -x := (vkAlg_lt_iff _ _).mpr
      ⟨CReal.le_trans hBpos.1 hBx, fun h => (vkAlg_lt_iff _ _).mp hBpos |>.2 (CReal.le_trans hBx h)⟩
    have hpowPos := vkAlg_realPow_pos haxPos pre.length
    have ⟨hcP, hcN⟩ := hcore x (-x) (Or.inr rfl) hBx
    have hpowEq : vkAlgRealPow x pre.length =
        (if pre.length % 2 = 1 then -(1 : CReal) else (1 : CReal)) *
          vkAlgRealPow (-x) pre.length := by
      have hx : x = -(-x) := by grind
      conv => lhs; rw [hx]
      exact vk_realPow_neg (-x) pre.length
    rw [← hpreLen]
    by_cases hlcP : 0 < lc
    · have hlcs : lcs = 1 := by
        dsimp [lcs]; rw [hlcEq]; unfold vkAlgIntSign; simp [show ¬ lc < 0 by omega, hlcP]
      have hlcR := vkAlg_ofInt_pos hlcP
      by_cases hodd : pre.length % 2 = 1
      · simp only [hodd, ↓reduceIte] at hpowEq ⊢
        have htN : CReal.ofRat (lc : Rat) * vkAlgRealPow x pre.length < (0 : CReal) := by
          rw [hpowEq]
          have := vkAlg_mul_lt_of_pos_right hlcR hpowPos; rw [CReal.zero_mul] at this; grind
        have hpN := hcN htN
        exact ⟨by rw [hlcs, vk_realSign_of_neg hpN], hpN.2⟩
      · simp only [hodd, ↓reduceIte] at hpowEq ⊢
        have htP : (0 : CReal) < CReal.ofRat (lc : Rat) * vkAlgRealPow x pre.length := by
          rw [hpowEq, CReal.one_mul]
          have := vkAlg_mul_lt_of_pos_right hlcR hpowPos; rwa [CReal.zero_mul] at this
        have hpP := hcP htP
        exact ⟨by rw [hlcs, vk_realSign_of_pos hpP], hpP.2.symm⟩
    · have hlcN : lc < 0 := by omega
      have hlcs : lcs = -1 := by dsimp [lcs]; rw [hlcEq]; unfold vkAlgIntSign; simp [hlcN]
      have hlcR : CReal.ofRat (lc : Rat) < (0 : CReal) :=
        (vkAlg_ofRat_lt_iff _ 0).mpr (by exact_mod_cast hlcN)
      by_cases hodd : pre.length % 2 = 1
      · simp only [hodd, ↓reduceIte] at hpowEq ⊢
        have htP : (0 : CReal) < CReal.ofRat (lc : Rat) * vkAlgRealPow x pre.length := by
          rw [hpowEq]
          have := vkAlg_mul_lt_of_pos_right hlcR hpowPos; rw [CReal.zero_mul] at this; grind
        have hpP := hcP htP
        exact ⟨by rw [hlcs, vk_realSign_of_pos hpP]; rfl, hpP.2.symm⟩
      · simp only [hodd, ↓reduceIte] at hpowEq ⊢
        have htN : CReal.ofRat (lc : Rat) * vkAlgRealPow x pre.length < (0 : CReal) := by
          rw [hpowEq, CReal.one_mul]
          have := vkAlg_mul_lt_of_pos_right hlcR hpowPos; rwa [CReal.zero_mul] at this
        have hpN := hcN htN
        exact ⟨by rw [hlcs, vk_realSign_of_neg hpN], hpN.2⟩
  refine ⟨hPosCase, hNegCase, fun r hr0 => ?_⟩
  refine ⟨?_, ?_⟩
  · rcases CReal.le_total (-B) r with hle | hge
    · refine ⟨hle, fun heq => (hNegCase r (heq ▸ CReal.le_refl _)).2 hr0⟩
    · exact absurd hr0 (hNegCase r hge).2
  · rcases CReal.le_total B r with hge | hle
    · exact absurd hr0 (hPosCase r hge).2
    · refine ⟨hle, fun heq => (hPosCase r (heq ▸ CReal.le_refl _)).2 hr0⟩

/-- **Sturm Chain Validity from C0 PRS Loop**:
any chain `[S_0, S_1, ..., S_m]` built by `brep_vkalg_poly1_sturm_count` (square-free `S_0`,
`S_1 = prim(S_0')`, positive-multiplier negated pseudo-remainders, ending at a nonzero constant
or a divisor of `S_{m-1}`) satisfies `vkAlgSturmChainValidOn chain a b` for ALL `a b : CReal`! -/
public theorem vkAlg_sturm_chain_valid_of_loop {p : List Int} {chain : List (List Int)}
    (hlen2 : chain.length ≥ 2)
    (hsf : vkAlgPoly1IsSquarefreeOf p (chain.getD 0 []))
    (hs0Ne : chain.getD 0 [] ≠ [])
    (hs1 : chain.getD 1 [] = vkAlgPoly1PrimPart (vkAlgPoly1Deriv (chain.getD 0 [])))
    (hstep : ∀ k, k + 2 < chain.length →
      ∃ (c d : Int) (q : List Int), 0 < c ∧ 0 < d ∧
        vkAlgPoly1Eq (vkAlgPoly1Scale c (chain.getD k []))
          (vkAlgPoly1Sub (vkAlgPoly1Mul q (chain.getD (k + 1) []))
            (vkAlgPoly1Scale d (chain.getD (k + 2) []))))
    (hterm : ((chain.getLastD []).length = 1 ∧ (chain.getLastD []).getLastD 0 ≠ 0) ∨
      vkAlgPoly1DividesQ (chain.getLastD []) (chain.getD (chain.length - 2) []))
    (a b : CReal) :
    vkAlgSturmChainValidOn chain a b := by
  have hnoCommon : ∀ k, k + 1 < chain.length → ∀ x : CReal,
      ¬ (vkAlgEvalPoly1Real (chain.getD k []) x = 0 ∧
         vkAlgEvalPoly1Real (chain.getD (k + 1) []) x = 0) := by
    intro k; induction k with
    | zero =>
      intro _ x ⟨h0, h1⟩
      obtain ⟨c1, hc1, hs1Ev⟩ := vkAlgPoly1PrimPart_evalReal (vkAlgPoly1Deriv (chain.getD 0 []))
      rw [← hs1] at hs1Ev
      have hd0 : vkAlgEvalPoly1Real (vkAlgPoly1Deriv (chain.getD 0 [])) x = 0 := by
        rw [hs1Ev x, h1, CReal.mul_zero]
      exact hsf.2.2.2.2 hs0Ne x h0 hd0
    | succ j ih =>
      intro hj x ⟨h1, h2⟩
      obtain ⟨c, d, q, hc, hd, heq⟩ := hstep j (by omega)
      have hx := vkAlgPoly1Eq_evalReal heq x
      rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_sub, vkAlgEvalPoly1Real_mul,
        vkAlgEvalPoly1Real_scale, h1, h2] at hx
      have h0 : vkAlgEvalPoly1Real (chain.getD j []) x = 0 := by
        have hz : CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real (chain.getD j []) x = 0 := by grind
        exact (CReal.mul_eq_zero_iff.mp hz).resolve_left (vkAlg_ofInt_ne_zero (by omega))
      exact ih (by omega) x ⟨h0, h1⟩
  have hlastGet : chain.getLastD [] = chain.getD (chain.length - 1) [] := by
    have hne : chain ≠ [] := by intro h0; subst h0; simp at hlen2
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine ⟨hlen2, fun x _ _ hx0 => ?_, fun k hk x _ _ hk1 => ?_, fun x _ _ hs0x => ?_⟩
  · rcases hterm with ⟨h1, hne⟩ | ⟨c, q, hc, hdiv⟩
    · cases hlast : chain.getLastD [] with
      | nil => rw [hlast] at h1; simp at h1
      | cons c0 rest =>
        cases rest with
        | nil =>
          rw [hlast] at hne hx0
          simp only [List.getLastD_cons, List.getLastD_nil] at hne
          simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero] at hx0
          exact vkAlg_ofInt_ne_zero hne hx0
        | cons _ _ => rw [hlast] at h1; simp at h1
    · have hdv := vkAlgPoly1Eq_evalReal hdiv x
      rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul, hx0, CReal.mul_zero] at hdv
      have hprev0 : vkAlgEvalPoly1Real (chain.getD (chain.length - 2) []) x = 0 :=
        (CReal.mul_eq_zero_iff.mp hdv).resolve_left (vkAlg_ofInt_ne_zero hc)
      rw [hlastGet] at hx0
      have heqIdx : (chain.length - 2) + 1 = chain.length - 1 := by omega
      exact hnoCommon (chain.length - 2) (by omega) x ⟨hprev0, heqIdx ▸ hx0⟩
  · obtain ⟨c, d, q, hc, hd, heq⟩ := hstep k hk
    have hx := vkAlgPoly1Eq_evalReal heq x
    rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_sub, vkAlgEvalPoly1Real_mul,
      vkAlgEvalPoly1Real_scale, hk1, CReal.mul_zero, CReal.zero_sub] at hx
    have hskNe : vkAlgEvalPoly1Real (chain.getD k []) x ≠ 0 := fun h0 =>
      hnoCommon k (by omega) x ⟨h0, hk1⟩
    have hcdPos : (0 : CReal) < CReal.ofRat (c : Rat) * CReal.ofRat (d : Rat) := by
      have := vkAlg_mul_lt_of_pos_right (vkAlg_ofInt_pos hc) (vkAlg_ofInt_pos hd)
      rwa [CReal.zero_mul] at this
    have hsqPos : (0 : CReal) < (CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real (chain.getD k []) x) *
        (CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real (chain.getD k []) x) := by
      let u := CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real (chain.getD k []) x
      have huNe : u ≠ 0 := fun h0 =>
        (CReal.mul_eq_zero_iff.mp h0).elim (vkAlg_ofInt_ne_zero (by omega)) hskNe
      rcases CReal.le_total 0 u with hu | hu
      · have hup : (0 : CReal) < u := ⟨hu, huNe.symm⟩
        have := vkAlg_mul_lt_of_pos_right hup hup; rwa [CReal.zero_mul] at this
      · have hun : (0 : CReal) < -u := by
          have : u < (0 : CReal) := ⟨hu, huNe⟩; grind
        have := vkAlg_mul_lt_of_pos_right hun hun; rw [CReal.zero_mul] at this
        have h1 : (-u) * (-u) = u * u := by grind
        rwa [h1] at this
    have hmulNeg : (CReal.ofRat (c : Rat) * CReal.ofRat (d : Rat)) *
        (vkAlgEvalPoly1Real (chain.getD k []) x *
         vkAlgEvalPoly1Real (chain.getD (k + 2) []) x) < (0 : CReal) := by
      have h1 : (CReal.ofRat (c : Rat) * CReal.ofRat (d : Rat)) *
          (vkAlgEvalPoly1Real (chain.getD k []) x *
           vkAlgEvalPoly1Real (chain.getD (k + 2) []) x) =
          -((CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real (chain.getD k []) x) *
            (CReal.ofRat (c : Rat) * vkAlgEvalPoly1Real (chain.getD k []) x)) := by grind
      rw [h1]; grind
    have hinv := vkAlg_mul_lt_of_pos_left hmulNeg (vkAlg_inv_pos hcdPos)
    rw [CReal.mul_zero] at hinv
    have hne : CReal.ofRat (c : Rat) * CReal.ofRat (d : Rat) ≠ 0 := hcdPos.2.symm
    grind [CReal.inv_mul_cancel hne]
  · obtain ⟨c1, hc1, hs1Ev⟩ := vkAlgPoly1PrimPart_evalReal (vkAlgPoly1Deriv (chain.getD 0 []))
    rw [← hs1] at hs1Ev
    have hdNe : vkAlgEvalPoly1Real (vkAlgPoly1Deriv (chain.getD 0 [])) x ≠ 0 :=
      hsf.2.2.2.2 hs0Ne x hs0x
    have hs1Ne : vkAlgEvalPoly1Real (chain.getD 1 []) x ≠ 0 := fun h0 =>
      hdNe (by rw [hs1Ev x, h0, CReal.mul_zero])
    have ⟨_, hcross⟩ := vkAlg_squarefree_same_roots (p := chain.getD 0 []) (g := [1])
      (sf := chain.getD 0 []) (c := 1) (by omega)
      (fun z => by simp [vkAlgEvalPoly1Real]; grind) (fun _ h _ => h)
    obtain ⟨δ, hδp, hL, hR⟩ := hcross x hs0x hdNe
    have hc1Pos : (0 : CReal) < CReal.ofRat (c1 : Rat) := vkAlg_ofInt_pos hc1
    have hc1Ne : CReal.ofRat (c1 : Rat) ≠ 0 := hc1Pos.2.symm
    refine ⟨hs1Ne, δ, hδp, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
    · have h1 := hL t ht1 ht2; rw [hs1Ev x] at h1
      have h2 := vkAlg_mul_lt_of_pos_left h1 (vkAlg_inv_pos hc1Pos)
      rw [CReal.mul_zero] at h2; grind [CReal.inv_mul_cancel hc1Ne]
    · have h1 := hR t ht1 ht2; rw [hs1Ev x] at h1
      have h2 := vkAlg_mul_lt_of_pos_left h1 (vkAlg_inv_pos hc1Pos)
      rw [CReal.mul_zero] at h2; grind [CReal.inv_mul_cancel hc1Ne]

/-- **Exact Unbounded Sturm Root-Counting Theorem (`(-∞, +∞)`)**:
evaluating the Sturm chain at `(-∞, +∞)` via leading-coefficient signs equals the exact number of
ALL distinct real roots of `p` in `CReal`! -/
public theorem vkAlg_sturm_all_reals_exact {p : List Int} {chain : List (List Int)}
    (hlen2 : chain.length ≥ 2)
    (hsf : vkAlgPoly1IsSquarefreeOf p (chain.getD 0 []))
    (hs0Ne : chain.getD 0 [] ≠ [])
    (hAllNorm : ∀ q ∈ chain, q ≠ [] ∧ vkAlgPoly1Norm q = q)
    (hvalid : ∀ a b : CReal, vkAlgSturmChainValidOn chain a b) :
    let saList := chain.map fun q =>
      let lcs := vkAlgIntSign (vkAlgPoly1Lc q)
      if (q.length - 1) % 2 = 1 then -lcs else lcs
    let sbList := chain.map fun q => vkAlgIntSign (vkAlgPoly1Lc q)
    vkAlgSignVar sbList ≤ vkAlgSignVar saList ∧
    vkAlgRealRootsAll p (vkAlgSignVar saList - vkAlgSignVar sbList) := by
  intro saList sbList
  let M : Nat := chain.foldl (fun acc q => q.foldl (fun a c => max a c.natAbs) acc) 0
  have hM : ∀ q ∈ chain, ∀ c ∈ q, c.natAbs ≤ M := by
    have hinner : ∀ (qs : List (List Int)) (init : Nat),
        init ≤ qs.foldl (fun acc q => q.foldl (fun a c => max a c.natAbs) acc) init ∧
        ∀ q ∈ qs, ∀ c ∈ q,
          c.natAbs ≤ qs.foldl (fun acc q => q.foldl (fun a c => max a c.natAbs) acc) init := by
      have hrow : ∀ (xs : List Int) (init : Nat),
          init ≤ xs.foldl (fun a c => max a c.natAbs) init ∧
          ∀ c ∈ xs, c.natAbs ≤ xs.foldl (fun a c => max a c.natAbs) init := by
        intro xs; induction xs with
        | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by simp at h⟩
        | cons x rest ih =>
          intro init; simp only [List.foldl_cons]
          have ⟨h1, h2⟩ := ih (max init x.natAbs)
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun c hc => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hrest
          · exact Nat.le_trans (Nat.le_max_right _ _) h1
          · exact h2 c hrest
      intro qs; induction qs with
      | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by simp at h⟩
      | cons q rest ih =>
        intro init; simp only [List.foldl_cons]
        have ⟨h1, h2⟩ := hrow q init
        have ⟨h3, h4⟩ := ih (q.foldl (fun a c => max a c.natAbs) init)
        refine ⟨Nat.le_trans h1 h3, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hrest
        · intro c hc; exact Nat.le_trans (h2 c hc) h3
        · exact h4 r hrest
    exact (hinner chain 0).2
  let B : CReal := CReal.ofRat (((M + 1 : Nat) : Int) : Rat)
  have hBpos : (0 : CReal) < B := vkAlg_ofInt_pos (by omega)
  have hlt : -B < B := by grind
  have ⟨hle, hrootsIn⟩ := vkAlg_sturm_exact_count hlt (hvalid (-B) B)
  have hSaEq : chain.map (fun q => vkAlgRealSign (vkAlgEvalPoly1Real q (-B))) = saList := by
    apply List.map_congr_left; intro q hq
    have ⟨hqne, hqnorm⟩ := hAllNorm q hq
    have hcauchy := vkAlg_cauchy_root_bound (p := q) (hqnorm.symm ▸ hqne) (hM q hq)
    have h1 := (hcauchy.2.1 (-B) (CReal.le_refl _)).1
    simpa [B, hqnorm] using h1
  have hSbEq : chain.map (fun q => vkAlgRealSign (vkAlgEvalPoly1Real q B)) = sbList := by
    apply List.map_congr_left; intro q hq
    have ⟨hqne, hqnorm⟩ := hAllNorm q hq
    have hcauchy := vkAlg_cauchy_root_bound (p := q) (hqnorm.symm ▸ hqne) (hM q hq)
    have h1 := (hcauchy.1 B (CReal.le_refl _)).1
    simpa [B, hqnorm] using h1
  have hVaEq : vkAlgChainVarReal chain (-B) = vkAlgSignVar saList := by
    unfold vkAlgChainVarReal; rw [hSaEq]
  have hVbEq : vkAlgChainVarReal chain B = vkAlgSignVar sbList := by
    unfold vkAlgChainVarReal; rw [hSbEq]
  rw [hVaEq, hVbEq] at hle hrootsIn
  have hs0Mem : chain.getD 0 [] ∈ chain := by
    cases hc : chain with
    | nil => simp [hc] at hlen2
    | cons s0 _ => simp
  have ⟨_, hs0Norm⟩ := hAllNorm (chain.getD 0 []) hs0Mem
  have hpNe : vkAlgPoly1Norm p ≠ [] := fun h0 => hs0Ne (hsf.1.mp h0)
  obtain ⟨rs, hpw, hlen, hiff⟩ := hrootsIn.2 (by rw [hs0Norm]; exact hs0Ne)
  refine ⟨hle, fun h0 => absurd h0 hpNe, fun _ => ⟨rs, hpw, hlen, fun r => ?_⟩⟩
  rw [hiff r, hsf.2.2.2.1 r]
  constructor
  · exact fun ⟨_, _, hp0⟩ => hp0
  · intro hp0
    have hs0r : vkAlgEvalPoly1Real (chain.getD 0 []) r = 0 := (hsf.2.2.2.1 r).mpr hp0
    have hcauchy := vkAlg_cauchy_root_bound (p := chain.getD 0 []) (hs0Norm.symm ▸ hs0Ne)
      (hM _ hs0Mem)
    have ⟨hlo, hhi⟩ := hcauchy.2.2 r hs0r
    exact ⟨hlo, hhi.1, hp0⟩

/-! ## 6. Isolating Bracket Bisection & `VkAlgReal` Comparison Bridges -/

public theorem vkAlg_bisectStepVal_preserves_iso {p : List Int} {lo hi lo' hi' : VkAlgRat}
    {slo : Int} {α : CReal}
    (hloV : lo.Valid) (hhiV : hi.Valid) (hlo'V : lo'.Valid) (hhi'V : hi'.Valid)
    (hiso : vkAlgIsoBracket p lo hi α)
    (hslo : slo = vkAlgRealSign (vkAlgEvalPoly1Real p (vkAlgRatToReal lo)))
    (hstep : vkAlgBisectStepVal p lo hi slo lo' hi') :
    vkAlgIsoBracket p lo' hi' α ∧
    vkAlgRatToReal lo ≤ vkAlgRatToReal lo' ∧
    vkAlgRatToReal hi' ≤ vkAlgRatToReal hi ∧
    vkAlgRatToReal hi' - vkAlgRatToReal lo' ≤
      (vkAlgRatToReal hi - vkAlgRatToReal lo) / (2 : CReal) := by
  have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  have hloLeHi : vkAlgRatToReal lo ≤ vkAlgRatToReal hi := CReal.le_trans hiso.2.2.1 hiso.2.2.2.1
  let loR := vkAlgRatToReal lo
  let hiR := vkAlgRatToReal hi
  let midR := (loR + hiR) / (2 : CReal)
  have hloLeMid : loR ≤ midR := by
    have h1 : loR * (2 : CReal) ≤ loR + hiR := by grind
    have h2 := CReal.mul_le_mul_of_nonneg_right h1 (vkAlg_inv_pos vkAlg_zero_lt_two).1
    dsimp [midR]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  have hmidLeHi : midR ≤ hiR := by
    have h1 : loR + hiR ≤ hiR * (2 : CReal) := by grind
    have h2 := CReal.mul_le_mul_of_nonneg_right h1 (vkAlg_inv_pos vkAlg_zero_lt_two).1
    dsimp [midR]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  have hhalf : hiR - midR = (hiR - loR) / (2 : CReal) ∧ midR - loR = (hiR - loR) / (2 : CReal) := by
    dsimp [midR]; constructor <;> grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  have hstep' := hstep
  dsimp only [vkAlgBisectStepVal] at hstep'
  by_cases heqLH : loR = hiR
  · have hmidEq : (vkAlgRatToReal lo + vkAlgRatToReal hi) / (2 : CReal) = loR := by
      change (loR + hiR) / (2 : CReal) = loR
      rw [heqLH]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    have hlo'Eq : vkAlgRatToReal lo' = loR := by
      by_cases hsm0 : vkAlgRealSign (vkAlgEvalPoly1Real p midR) = 0
      · rw [(hstep'.1 hsm0).1, hmidEq]
      · by_cases hsmS : vkAlgRealSign (vkAlgEvalPoly1Real p midR) = slo
        · rw [(hstep'.2.1 hsm0 hsmS).1, hmidEq]
        · exact (hstep'.2.2 hsm0 hsmS).1
    have hhi'Eq : vkAlgRatToReal hi' = loR := by
      by_cases hsm0 : vkAlgRealSign (vkAlgEvalPoly1Real p midR) = 0
      · rw [(hstep'.1 hsm0).2, hmidEq]
      · by_cases hsmS : vkAlgRealSign (vkAlgEvalPoly1Real p midR) = slo
        · rw [(hstep'.2.1 hsm0 hsmS).2]; exact heqLH.symm
        · rw [(hstep'.2.2 hsm0 hsmS).2, hmidEq]
    have hαEq : α = loR := CReal.le_antisymm (heqLH ▸ hiso.2.2.2.1) hiso.2.2.1
    refine ⟨⟨hlo'V, hhi'V, by rw [hlo'Eq, hαEq]; exact CReal.le_refl _,
      by rw [hhi'Eq, hαEq]; exact CReal.le_refl _, hiso.2.2.2.2.1,
      fun r h1 h2 _ => by
        rw [hlo'Eq] at h1; rw [hhi'Eq] at h2; rw [hαEq]; exact CReal.le_antisymm h2 h1,
      Or.inl (by rw [hlo'Eq, hhi'Eq])⟩,
      by rw [hlo'Eq]; exact CReal.le_refl _,
      by rw [hhi'Eq]; exact heqLH ▸ CReal.le_refl _,
      by rw [hlo'Eq, hhi'Eq]; change loR - loR ≤ (hiR - loR) / (2 : CReal)
         rw [← heqLH, CReal.sub_self, CReal.div_eq_mul_inv, CReal.zero_mul]; exact CReal.le_refl _⟩
  · have href := vkAlg_algreal_refine_preserves_unique_root hiso
    have hcmpNe : vkAlgRatCmp lo hi ≠ 0 := by
      intro h0
      unfold vkAlgRatCmp vkAlgIntSign at h0
      have hz : lo.num * hi.den - hi.num * lo.den = 0 := by
        split at h0; · omega
        · split at h0; · omega
          · omega
      apply heqLH; unfold loR hiR vkAlgRatToReal
      have hd1 := vkAlg_ofInt_ne_zero (z := lo.den)
        (by have := hloV; unfold VkAlgRat.Valid at this; omega)
      have hd2 := vkAlg_ofInt_ne_zero (z := hi.den)
        (by have := hhiV; unfold VkAlgRat.Valid at this; omega)
      have hcr : CReal.ofRat (lo.num : Rat) * CReal.ofRat (hi.den : Rat) =
          CReal.ofRat (hi.num : Rat) * CReal.ofRat (lo.den : Rat) := by
        have h1 : lo.num * hi.den = hi.num * lo.den := by omega
        have h2 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) h1
        rwa [vkAlg_ofInt_mul, vkAlg_ofInt_mul] at h2
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hd1, CReal.mul_inv_cancel hd2]
    let mid := vkAlgRatMid lo hi
    have hmidV : mid.Valid := by
      dsimp [mid, vkAlgRatMid, VkAlgRat.Valid]
      have h1 : 0 < lo.den := hloV; have h2 : 0 < hi.den := hhiV
      split
      · dsimp only; omega
      · dsimp only; exact Int.mul_pos (Int.mul_pos (by omega) h1) h2
    have hmidEq : vkAlgRatToReal mid = midR := by
      dsimp [mid, vkAlgRatMid, midR, loR, hiR, vkAlgRatToReal]
      have hd1 := vkAlg_ofInt_ne_zero (z := lo.den)
        (by have := hloV; unfold VkAlgRat.Valid at this; omega)
      have hd2 := vkAlg_ofInt_ne_zero (z := hi.den)
        (by have := hhiV; unfold VkAlgRat.Valid at this; omega)
      have h2c : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
      split
      · rename_i hdeq
        rw [hdeq, vkAlg_ofInt_add, vkAlg_ofInt_mul, h2c]
        grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hd2, CReal.mul_inv_cancel h2ne]
      · rw [vkAlg_ofInt_add, vkAlg_ofInt_mul, vkAlg_ofInt_mul, vkAlg_ofInt_mul, vkAlg_ofInt_mul,
          h2c]
        grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hd1, CReal.mul_inv_cancel hd2,
          CReal.mul_inv_cancel h2ne]
    have hsignEq : ∀ (q : VkAlgRat), q.Valid →
        vkAlgIntSign (vkAlgEvalPoly1Hom p q.num q.den) =
          vkAlgRealSign (vkAlgEvalPoly1Real p (vkAlgRatToReal q)) := by
      intro q hq
      rcases vkAlg_poly1_eval_rat_sgn_exact p q hq with ⟨hs, hp⟩ | ⟨hs, hn⟩ | ⟨hs, hz⟩
      · rw [hs, vk_realSign_of_pos hp]
      · rw [hs, vk_realSign_of_neg hn]
      · rw [hs]; unfold vkAlgRealSign; rw [hz]
        simp [show ¬ ((0 : CReal) < 0) by intro h; exact h.2 rfl]
    have hsmEq : vkAlgIntSign (vkAlgEvalPoly1Hom p mid.num mid.den) =
        vkAlgRealSign (vkAlgEvalPoly1Real p midR) := by
      rw [hsignEq mid hmidV, hmidEq]
    have hsloEq : vkAlgIntSign (vkAlgEvalPoly1Hom p lo.num lo.den) = slo := by
      rw [hsignEq lo hloV, hslo]
    have htran : ∀ (a b : VkAlgRat), vkAlgIsoBracket p a b α →
        vkAlgRatToReal lo' = vkAlgRatToReal a → vkAlgRatToReal hi' = vkAlgRatToReal b →
        vkAlgIsoBracket p lo' hi' α := by
      intro a b hab h1 h2
      refine ⟨hlo'V, hhi'V, h1 ▸ hab.2.2.1, h2 ▸ hab.2.2.2.1, hab.2.2.2.2.1,
        fun r hr1 hr2 hr0 => hab.2.2.2.2.2.1 r (h1 ▸ hr1) (h2 ▸ hr2) hr0, ?_⟩
      rw [h1, h2]; exact hab.2.2.2.2.2.2
    unfold vkAlgRefineStep at href
    simp only [hcmpNe, ↓reduceIte] at href
    by_cases hsm0 : vkAlgRealSign (vkAlgEvalPoly1Real p midR) = 0
    · have hsm0' : vkAlgIntSign (vkAlgEvalPoly1Hom p mid.num mid.den) = 0 := hsmEq.trans hsm0
      simp only [show vkAlgRatMid lo hi = mid from rfl, hsm0', ↓reduceIte] at href
      obtain ⟨h1, h2⟩ := hstep'.1 hsm0
      refine ⟨htran mid mid href (h1.trans hmidEq.symm) (h2.trans hmidEq.symm),
        h1 ▸ hloLeMid, h2 ▸ hmidLeHi, ?_⟩
      rw [h1, h2, CReal.sub_self]
      have := CReal.mul_le_mul_of_nonneg_right (by grind : (0 : CReal) ≤ hiR - loR)
        (vkAlg_inv_pos vkAlg_zero_lt_two).1
      rw [CReal.zero_mul] at this; rwa [CReal.div_eq_mul_inv]
    · have hsm0' : vkAlgIntSign (vkAlgEvalPoly1Hom p mid.num mid.den) ≠ 0 := by
        rw [hsmEq]; exact hsm0
      simp only [show vkAlgRatMid lo hi = mid from rfl, hsm0', ↓reduceIte] at href
      by_cases hsame : vkAlgRealSign (vkAlgEvalPoly1Real p midR) = slo
      · have hsame' : vkAlgIntSign (vkAlgEvalPoly1Hom p mid.num mid.den) =
            vkAlgIntSign (vkAlgEvalPoly1Hom p lo.num lo.den) := by
          rw [hsmEq, hsloEq]; exact hsame
        simp only [hsame', ↓reduceIte] at href
        obtain ⟨h1, h2⟩ := hstep'.2.1 hsm0 hsame
        exact ⟨htran mid hi href (h1.trans hmidEq.symm) h2,
          h1 ▸ hloLeMid, h2 ▸ CReal.le_refl _, by rw [h1, h2, hhalf.1]; exact CReal.le_refl _⟩
      · have hsame' : vkAlgIntSign (vkAlgEvalPoly1Hom p mid.num mid.den) ≠
            vkAlgIntSign (vkAlgEvalPoly1Hom p lo.num lo.den) := by
          rw [hsmEq, hsloEq]; exact hsame
        simp only [hsame', ↓reduceIte] at href
        obtain ⟨h1, h2⟩ := hstep'.2.2 hsm0 hsame
        exact ⟨htran lo mid href h1 (h2.trans hmidEq.symm),
          h1 ▸ CReal.le_refl _, h2 ▸ hmidLeHi, by rw [h1, h2, hhalf.2]; exact CReal.le_refl _⟩

#assert_std3 vkAlgPoly1Norm_last_ne
#assert_std3 vkAlgPoly1Norm_lc_ne
#assert_std3 vkAlgPoly1Norm_getD
#assert_std3 vkAlgPoly1Norm_eq_self_of_last_ne
#assert_std3 vkAlgPoly1Norm_idemp
#assert_std3 vkAlgPoly1Norm_length_le
#assert_std3 vkAlgPoly1Norm_take_trailing
#assert_std3 vkAlgPoly1Eq_iff_getD
#assert_std3 vkAlgPoly1Eq_refl
#assert_std3 vkAlgPoly1Eq_symm
#assert_std3 vkAlgPoly1Eq_trans
#assert_std3 vkAlgPoly1Add_getD
#assert_std3 vkAlgPoly1Neg_getD
#assert_std3 vkAlgPoly1Sub_getD
#assert_std3 vkAlgPoly1Scale_getD
#assert_std3 vkAlgPoly1Shift_getD
#assert_std3 vkAlgEvalPoly1Real_ofInt
#assert_std3 vkAlgPoly1Eq_evalReal
#assert_std3 vkAlgPoly1Eq_evalInt
#assert_std3 vkAlgPoly1Norm_eq_nil_of_evalReal_zero
#assert_std3 vkAlgPoly1Eq_iff_evalReal
#assert_std3 vkAlgPoly1Eq_of_evalInt_points
#assert_std3 vkAlgPoly1Eq_cancel_mul_right
#assert_std3 vkAlgPoly1Eq_cancel_scale
#assert_std3 vkAlgPoly1Content_one_break
#assert_std3 vkAlgPoly1Content_dvd
#assert_std3 vkAlgPoly1Content_eq_zero_iff
#assert_std3 vkAlgPoly1Content_eq_zero_iff_norm
#assert_std3 vkAlgPoly1PrimPart_scale
#assert_std3 vkAlgPoly1PrimPart_evalReal
#assert_std3 vkAlgPoly1PrimPart_content_one
#assert_std3 vkAlgPoly1PrimPart_of_div_exact
#assert_std3 vkAlg_pseudo_rem_step_poly1Eq
#assert_std3 vkAlg_div_exact_step_poly1Eq
#assert_std3 VkAlgPrsIdealInv
#assert_std3 vkAlgPrsIdealInv_init
#assert_std3 vkAlgPrsIdealInv_step
#assert_std3 vkAlgPrsIdealInv_finish
#assert_std3 vkAlgPoly1IsGcdQ_common_roots
#assert_std3 vkAlg_squarefree_of_gcd_div
#assert_std3 vkAlg_squarefree_of_len_le_two
#assert_std3 vkAlg_squarefree_of_gcd_len_le_one
#assert_std3 vkAlg_cauchy_root_bound
#assert_std3 vkAlg_sturm_chain_valid_of_loop
#assert_std3 vkAlg_sturm_all_reals_exact
#assert_std3 vkAlg_bisectStepVal_preserves_iso

end LeanQbe.T.Examples.BRep.Proofs
