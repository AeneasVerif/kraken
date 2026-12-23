/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact Bivariate `ℤ[u, v]`, Bareiss, Newton, Resultant, & Curve Certification Bridges
  (`BRep/Proofs/VKernelAlgBivMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `100%` `#assert_std3`) mathematical bridge theorems backing
Tier-1 functional `byteSem` proofs across all 15 Layer-3 functions:
1. Flat grid decoding `vkAlgGridToPoly2`, `vkAlgPoly2Eq`, partial derivatives, and exact
   homogeneous `u = p/q` fiber specialization.
2. Exact Bareiss fraction-free determinant telescoping invariant (`vkAlgDetReal`).
3. Exact Newton forward-difference integer interpolation & polynomial uniqueness.
4. Exact Sylvester resultant polynomiality, degree bound `du1 * dv2 + du2 * dv1`, and exact
   interpolation identity `vkAlgEvalPoly1Real out u = vkAlgResultantReal f g dv1 dv2 u`.
5. Exact fiber-side root exclusion, curve-in-halfspace (`B = 0` & `B ≠ 0`), and curve
   disjointness `CReal` soundness bridges.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref

/-! ## 0. Local `noncomputable` `Lean.Grind` Ordered-Field Setup -/

private noncomputable def vkBmPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkBmPowNC x n

private noncomputable def vkBmZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkBmPowNC x n
  | .negSucc n => (vkBmPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkBmPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkBmZPowNC⟩

private theorem vkBm_zpow_neg (a : CReal) (n : Int) :
    vkBmZPowNC a (-n) = (vkBmZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkBmPowNC a (j + 1))).symm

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
  pow_succ a n := CReal.mul_comm a (vkBmPowNC a n)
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
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkBmPowNC a n)
  zpow_neg := vkBm_zpow_neg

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

/-! ## 1. Flat Grid Decoding, `vkAlgPoly2Eq`, Derivatives, & Fiber Specialization -/

public theorem vkAlgGridToPoly2_length (limbs : List Nat) (lu lv su : Nat)
    (grid : List VkAlgNumModel) :
    (vkAlgGridToPoly2 limbs lu lv su grid).length = lv := by
  simp [vkAlgGridToPoly2]

public theorem vkAlgGridToPoly2_getD (limbs : List Nat) (lu lv su : Nat)
    (grid : List VkAlgNumModel) (j i : Nat) :
    ((vkAlgGridToPoly2 limbs lu lv su grid).getD j []).getD i 0 =
      if j < lv ∧ i < lu then vkAlgNumVal limbs (grid.getD (j * su + i) default) else 0 := by
  unfold vkAlgGridToPoly2
  by_cases hj : j < lv
  · have hrow : ((List.range lv).map fun r =>
        (List.range lu).map fun c => vkAlgNumVal limbs (grid.getD (r * su + c) default)).getD j [] =
        (List.range lu).map fun c => vkAlgNumVal limbs (grid.getD (j * su + c) default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
        List.getElem_map, List.getElem_range]
    rw [hrow]
    by_cases hi : i < lu
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
        List.getElem_map, List.getElem_range]
      simp [hj, hi]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
      simp [hj, hi]
  · have hrow : ((List.range lv).map fun r =>
        (List.range lu).map fun c => vkAlgNumVal limbs (grid.getD (r * su + c) default)).getD j [] =
        [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [hrow]; simp [hj]

public theorem vkAlgGridToPoly2_extends {s1 s2 : VkAlgArenaState} {lu lv su : Nat}
    {grid : List VkAlgNumModel} (hWf1 : s1.Wf) (hWf2 : s2.Wf) (hExt : s1.Extends s2)
    (hlu : lu ≤ su) (hLen : grid.length = lv * su)
    (hIn : ∀ j i, j < lv → i < lu → ∀ h : j * su + i < grid.length,
      (grid[j * su + i]'h).off + (grid[j * su + i]'h).len ≤ s1.len ∧
      VkAlgNumWf s1.limbs (grid[j * su + i]'h)) :
    vkAlgGridToPoly2 s2.limbs lu lv su grid = vkAlgGridToPoly2 s1.limbs lu lv su grid := by
  unfold vkAlgGridToPoly2
  apply List.map_congr_left; intro j hj
  rw [List.mem_range] at hj
  apply List.map_congr_left; intro i hi
  rw [List.mem_range] at hi
  have hIdx : j * su + i < grid.length := by
    rw [hLen]; have h1 : (j + 1) * su ≤ lv * su := Nat.mul_le_mul_right su (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some]
  exact (vkAlgNumVal_extends hWf1 hWf2 hExt (hIn j i hj hi hIdx).1 (hIn j i hj hi hIdx).2).2.2

public theorem vkAlgPoly2Eq_refl (f : VkAlgPoly2) : vkAlgPoly2Eq f f := fun _ _ => rfl
public theorem vkAlgPoly2Eq_symm {f g : VkAlgPoly2} (h : vkAlgPoly2Eq f g) : vkAlgPoly2Eq g f :=
  fun j i => (h j i).symm
public theorem vkAlgPoly2Eq_trans {f g h : VkAlgPoly2} (h1 : vkAlgPoly2Eq f g)
    (h2 : vkAlgPoly2Eq g h) : vkAlgPoly2Eq f h := fun j i => (h1 j i).trans (h2 j i)

public theorem vkAlgPoly2Eq_evalReal {f g : VkAlgPoly2} (h : vkAlgPoly2Eq f g) (u v : CReal) :
    vkAlgEvalPoly2Real f u v = vkAlgEvalPoly2Real g u v := by
  have haux : ∀ n (a b : VkAlgPoly2), a.length ≤ n → b.length ≤ n →
      (∀ j i, (a.getD j []).getD i 0 = (b.getD j []).getD i 0) →
      vkAlgEvalPoly2Real a u v = vkAlgEvalPoly2Real b u v := by
    intro n; induction n with
    | zero =>
      intro a b ha hb _
      cases a with
      | nil => cases b with | nil => rfl | cons _ _ => simp at hb
      | cons _ _ => simp at ha
    | succ k ih =>
      intro a b ha hb hab
      cases a with
      | nil =>
        cases b with
        | nil => rfl
        | cons b0 bs =>
          have hb0 : vkAlgEvalPoly1Real b0 u = 0 := by
            have h0 : vkAlgPoly1Eq [] b0 := (vkAlgPoly1Eq_iff_getD [] b0).mpr fun i => by
              simpa using hab 0 i
            exact (vkAlgPoly1Eq_evalReal h0 u).symm
          have hbs : vkAlgEvalPoly2Real [] u v = vkAlgEvalPoly2Real bs u v :=
            ih [] bs (Nat.zero_le _) (by simp at hb; omega) fun j i => by
              simpa using hab (j + 1) i
          simp only [vkAlgEvalPoly2Real, hb0, ← hbs, CReal.mul_zero, CReal.add_zero]
      | cons a0 as =>
        cases b with
        | nil =>
          have ha0 : vkAlgEvalPoly1Real a0 u = 0 := by
            have h0 : vkAlgPoly1Eq a0 [] := (vkAlgPoly1Eq_iff_getD a0 []).mpr fun i => by
              simpa using hab 0 i
            exact vkAlgPoly1Eq_evalReal h0 u
          have has : vkAlgEvalPoly2Real as u v = vkAlgEvalPoly2Real [] u v :=
            ih as [] (by simp at ha; omega) (Nat.zero_le _) fun j i => by
              simpa using hab (j + 1) i
          simp only [vkAlgEvalPoly2Real, ha0, has, CReal.mul_zero, CReal.add_zero]
        | cons b0 bs =>
          have h0 : vkAlgEvalPoly1Real a0 u = vkAlgEvalPoly1Real b0 u :=
            vkAlgPoly1Eq_evalReal ((vkAlgPoly1Eq_iff_getD a0 b0).mpr fun i => by
              simpa using hab 0 i) u
          have hs : vkAlgEvalPoly2Real as u v = vkAlgEvalPoly2Real bs u v :=
            ih as bs (by simp at ha; omega) (by simp at hb; omega) fun j i => by
              simpa using hab (j + 1) i
          simp only [vkAlgEvalPoly2Real, h0, hs]
  exact haux (max f.length g.length) f g (Nat.le_max_left _ _) (Nat.le_max_right _ _) h

public theorem vkAlgPoly2Eq_resultant {f1 f2 g1 g2 : VkAlgPoly2}
    (hf : vkAlgPoly2Eq f1 f2) (hg : vkAlgPoly2Eq g1 g2) (dv1 dv2 : Nat) (u : CReal) :
    vkAlgResultantReal f1 g1 dv1 dv2 u = vkAlgResultantReal f2 g2 dv1 dv2 u := by
  unfold vkAlgResultantReal
  apply vkAlg_detReal_congr; intro r c _ _
  unfold vkAlgSylvesterEntry
  by_cases hr : r < dv2
  · simp only [hr, ↓reduceIte]
    split
    · exact vkAlgPoly1Eq_evalReal ((vkAlgPoly1Eq_iff_getD _ _).mpr fun i => hf (r + dv1 - c) i) u
    · rfl
  · simp only [hr, ↓reduceIte]
    split
    · exact vkAlgPoly1Eq_evalReal
        ((vkAlgPoly1Eq_iff_getD _ _).mpr fun i => hg (r - dv2 + dv2 - c) i) u
    · rfl

public theorem vkAlgPoly2DerivU_getD (f : VkAlgPoly2) (j i : Nat) :
    ((vkAlgPoly2DerivU f).getD j []).getD i 0 =
      ((i + 1 : Nat) : Int) * (f.getD j []).getD (i + 1) 0 := by
  have hderiv1 : ∀ (row : List Int) (i : Nat),
      (vkAlgPoly1Deriv row).getD i 0 = ((i + 1 : Nat) : Int) * row.getD (i + 1) 0 := by
    have haux : ∀ (idx : Nat) (l : List Int) (k : Nat),
        (vkAlgPoly1DerivAux idx l).getD k 0 = ((idx + k : Nat) : Int) * l.getD k 0 := by
      intro idx l; induction l generalizing idx with
      | nil => intro k; simp [vkAlgPoly1DerivAux]
      | cons c rest ih =>
        intro k; cases k with
        | zero => simp [vkAlgPoly1DerivAux]
        | succ m =>
          simp only [vkAlgPoly1DerivAux, List.getD_cons_succ, ih (idx + 1) m,
            show idx + 1 + m = idx + (m + 1) by omega]
    intro row k; cases row with
    | nil => simp [vkAlgPoly1Deriv]
    | cons _ rest =>
      unfold vkAlgPoly1Deriv; rw [vkAlgPoly1Norm_getD, haux 1 rest k]
      simp [show 1 + k = k + 1 by omega]
  unfold vkAlgPoly2DerivU
  by_cases hj : j < f.length
  · have h1 : (f.map vkAlgPoly1Deriv).getD j [] = vkAlgPoly1Deriv (f[j]'hj) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
        List.getElem_map]
    have h2 : f.getD j [] = f[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [h1, h2]; exact hderiv1 (f[j]'hj) i
  · have h1 : (f.map vkAlgPoly1Deriv).getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    have h2 : f.getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]; simp

public theorem vkAlgPoly2DerivV_getD (f : VkAlgPoly2) (j i : Nat) :
    ((vkAlgPoly2DerivV f).getD j []).getD i 0 =
      ((j + 1 : Nat) : Int) * (f.getD (j + 1) []).getD i 0 := by
  have haux : ∀ (idx : Nat) (l : VkAlgPoly2) (k : Nat),
      ((vkAlgPoly2DerivVAux idx l).getD k []).getD i 0 =
        ((idx + k : Nat) : Int) * (l.getD k []).getD i 0 := by
    intro idx l; induction l generalizing idx with
    | nil => intro k; simp [vkAlgPoly2DerivVAux]
    | cons row rest ih =>
      intro k; cases k with
      | zero =>
        simp only [vkAlgPoly2DerivVAux, List.getD_cons_zero, Nat.add_zero]
        exact vkAlgPoly1Scale_getD (idx : Int) row i
      | succ m =>
        simp only [vkAlgPoly2DerivVAux, List.getD_cons_succ, ih (idx + 1) m,
          show idx + 1 + m = idx + (m + 1) by omega]
  cases f with
  | nil => simp [vkAlgPoly2DerivV]
  | cons _ rest =>
    unfold vkAlgPoly2DerivV; rw [haux 1 rest j]; simp [show 1 + j = j + 1 by omega]

public theorem vkAlgPoly2TrimV_length_eq {f : VkAlgPoly2} {maxV : Nat}
    (hUpper : ∀ j i, maxV ≤ j → (f.getD j []).getD i 0 = 0)
    (hTop : maxV = 0 ∨ ∃ i, (f.getD (maxV - 1) []).getD i 0 ≠ 0) :
    (vkAlgPoly2TrimV f).length = maxV := by
  have hrowEmpty : ∀ row : List Int,
      (vkAlgPoly1Norm row).isEmpty = true ↔ ∀ i, row.getD i 0 = 0 := by
    intro row; rw [List.isEmpty_iff]
    constructor
    · intro h0 i; rw [← vkAlgPoly1Norm_getD, h0]; rfl
    · intro hall; exact (vkAlgPoly1Eq_iff_getD row []).mpr hall
  have hdw : ∀ (r : VkAlgPoly2) (k : Nat),
      (∀ idx, k ≤ idx → idx < r.length → ∀ i, (r.reverse.getD idx []).getD i 0 = 0) →
      (k = 0 ∨ (k ≤ r.length ∧ ∃ i, (r.reverse.getD (k - 1) []).getD i 0 ≠ 0)) →
      (r.dropWhile fun row => (vkAlgPoly1Norm row).isEmpty).length = k := by
    intro r; induction r with
    | nil =>
      intro k _ htop
      rcases htop with rfl | ⟨hle, _⟩
      · rfl
      · simp at hle; subst hle; rfl
    | cons last rest ih =>
      intro k hup htop
      have hrev : (last :: rest).reverse = rest.reverse ++ [last] := List.reverse_cons
      have hlenR : rest.reverse.length = rest.length := List.length_reverse
      have hgetLast : (rest.reverse ++ [last]).getD rest.length [] = last := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenR,
          Nat.sub_self]; rfl
      by_cases hk : k = rest.length + 1
      · subst hk
        rcases htop with h0 | ⟨_, i, hne⟩
        · omega
        · rw [hrev, Nat.add_sub_cancel, hgetLast] at hne
          have hfalse : (vkAlgPoly1Norm last).isEmpty = false := by
            cases hb : (vkAlgPoly1Norm last).isEmpty with
            | false => rfl
            | true => exact absurd ((hrowEmpty last).mp hb i) hne
          simp [hfalse]
      · have hkLe : k ≤ rest.length := by
          rcases htop with rfl | ⟨hle, _⟩
          · exact Nat.zero_le _
          · simp at hle; omega
        have hlast0 : ∀ i, last.getD i 0 = 0 := fun i => by
          have h1 := hup rest.length hkLe (by simp) i
          rwa [hrev, hgetLast] at h1
        have htrue : (vkAlgPoly1Norm last).isEmpty = true := (hrowEmpty last).mpr hlast0
        simp only [List.dropWhile_cons, htrue, ↓reduceIte]
        apply ih k
        · intro idx hi1 hi2 i
          have h1 := hup idx hi1 (by simp; omega) i
          have hget : (rest.reverse ++ [last]).getD idx [] = rest.reverse.getD idx [] := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega)]
          rwa [hrev, hget] at h1
        · rcases htop with rfl | ⟨_, i, hne⟩
          · exact Or.inl rfl
          · right; refine ⟨hkLe, i, ?_⟩
            by_cases hk0 : k = 0
            · exfalso; subst hk0
              have h1 := hup 0 (Nat.zero_le _) (by simp) i
              exact hne h1
            · have hlt : k - 1 < rest.reverse.length := by omega
              have hget : (rest.reverse ++ [last]).getD (k - 1) [] =
                  rest.reverse.getD (k - 1) [] := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hlt]
              rwa [hrev, hget] at hne
  unfold vkAlgPoly2TrimV
  rw [List.length_reverse]
  have hmaxLe : maxV ≤ f.length := by
    rcases hTop with rfl | ⟨i, hne⟩
    · exact Nat.zero_le _
    · apply Classical.byContradiction; intro hgt
      have h0 : f.getD (maxV - 1) [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [h0] at hne; exact hne rfl
  exact hdw f.reverse maxV
    (fun r hr1 _ i => by rw [List.reverse_reverse]; exact hUpper r i hr1)
    (match hTop with
     | Or.inl h => Or.inl h
     | Or.inr h => Or.inr ⟨by simp [hmaxLe], by rw [List.reverse_reverse]; exact h⟩)

public theorem vkAlgPoly2EvalURat_exact (f : VkAlgPoly2) (du : Nat) (uq : VkAlgRat)
    (hValid : uq.Valid) (hRowLen : ∀ row ∈ f, row.length ≤ du + 1) (v : CReal) :
    vkAlgEvalPoly1Real (vkAlgPoly2EvalURat f du uq.num uq.den) v =
      vkAlgRealPow (CReal.ofRat (uq.den : Rat)) du *
        vkAlgEvalPoly2Real f (vkAlgRatToReal uq) v := by
  induction f with
  | nil => simp [vkAlgPoly2EvalURat, vkAlgEvalPoly1Real, vkAlgEvalPoly2Real, CReal.mul_zero]
  | cons row rest ih =>
    have hrow : row.length ≤ du + 1 := hRowLen row (List.mem_cons_self ..)
    have hrest := ih (fun r hr => hRowLen r (List.mem_cons_of_mem _ hr))
    let padRow := row ++ List.replicate (du + 1 - row.length) 0
    have hpadLen : padRow.length = du + 1 := by simp [padRow]; omega
    have hpadEv : vkAlgEvalPoly1Real padRow (vkAlgRatToReal uq) =
        vkAlgEvalPoly1Real row (vkAlgRatToReal uq) := by
      apply vkAlgPoly1Eq_evalReal
      rw [vkAlgPoly1Eq_iff_getD]; intro k
      by_cases hk : k < row.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
      · have hr0 : row.getD k 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hr0, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        by_cases hk2 : k - row.length < du + 1 - row.length
        · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hk2),
            Option.getD_some, List.getElem_replicate]
        · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
    have hhom : CReal.ofRat (vkAlgEvalPoly1Hom padRow uq.num uq.den : Rat) =
        vkAlgEvalPoly1Real row (vkAlgRatToReal uq) *
          vkAlgRealPow (CReal.ofRat (uq.den : Rat)) du := by
      have haux : ∀ l : List Int, l ≠ [] →
          CReal.ofRat (vkAlgEvalPoly1Hom l uq.num uq.den : Rat) =
            vkAlgEvalPoly1Real l (vkAlgRatToReal uq) *
              vkAlgRealPow (CReal.ofRat (uq.den : Rat)) (l.length - 1) := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons c cs ihc =>
          intro _
          cases cs with
          | nil =>
            simp only [vkAlgEvalPoly1Hom, vkAlgEvalPoly1HomAux, vkAlgEvalPoly1Real, vkAlgRealPow,
              List.length_singleton, Nat.sub_self, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
          | cons c1 tail =>
            have hne1 : c1 :: tail ≠ [] := List.cons_ne_nil _ _
            have h1 := ihc hne1
            have hq2 : (vkAlgEvalPoly1HomAux uq.num uq.den (c1 :: tail)).2 =
                uq.den ^ ((c1 :: tail).length - 1) := by
              clear h1 ihc
              have hqpow : ∀ xs : List Int, xs ≠ [] →
                  (vkAlgEvalPoly1HomAux uq.num uq.den xs).2 = uq.den ^ (xs.length - 1) := by
                intro xs; induction xs with
                | nil => intro h; exact absurd rfl h
                | cons a as iha =>
                  intro _; cases as with
                  | nil => simp [vkAlgEvalPoly1HomAux]
                  | cons b bs =>
                    simp only [vkAlgEvalPoly1HomAux, List.length_cons, Nat.add_sub_cancel]
                    rw [iha (List.cons_ne_nil _ _)]; simp [Int.pow_succ]
              exact hqpow (c1 :: tail) hne1
            have hpowCast : ∀ k, CReal.ofRat ((uq.den ^ k : Int) : Rat) =
                vkAlgRealPow (CReal.ofRat (uq.den : Rat)) k := by
              intro k; induction k with
              | zero => simp [Int.pow_zero, vkAlgRealPow]; rfl
              | succ m ihm =>
                rw [Int.pow_succ, vkAlg_ofInt_mul, ihm]
                simp only [vkAlgRealPow, CReal.mul_comm]
            simp only [vkAlgEvalPoly1Hom, vkAlgEvalPoly1HomAux, List.length_cons,
              Nat.add_sub_cancel] at h1 ⊢
            rw [vkAlg_ofInt_add, vkAlg_ofInt_mul, vkAlg_ofInt_mul, h1, hq2,
              vkAlg_ofInt_mul, hpowCast]
            simp only [vkAlgEvalPoly1Real, vkAlgRealPow, vkAlgRatToReal]
            have hdne : CReal.ofRat (uq.den : Rat) ≠ 0 :=
              vkAlg_ofInt_ne_zero (by have := hValid; unfold VkAlgRat.Valid at this; omega)
            have hdiv : CReal.ofRat (uq.num : Rat) / CReal.ofRat (uq.den : Rat) *
                CReal.ofRat (uq.den : Rat) = CReal.ofRat (uq.num : Rat) := by
              rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hdne, CReal.mul_one]
            let pR := vkAlgEvalPoly1Real (c1 :: tail)
              (CReal.ofRat (uq.num : Rat) / CReal.ofRat (uq.den : Rat))
            let qP := vkAlgRealPow (CReal.ofRat (uq.den : Rat)) tail.length
            change pR * qP * CReal.ofRat (uq.num : Rat) +
                CReal.ofRat (c : Rat) * (qP * CReal.ofRat (uq.den : Rat)) =
                (CReal.ofRat (c : Rat) +
                  CReal.ofRat (uq.num : Rat) / CReal.ofRat (uq.den : Rat) * pR) *
                (CReal.ofRat (uq.den : Rat) * qP)
            rw [CReal.add_mul, CReal.add_comm (CReal.ofRat (c : Rat) * _),
              CReal.mul_comm (CReal.ofRat (uq.den : Rat)) qP]
            congr 1
            have hstep1 : (CReal.ofRat (uq.num : Rat) / CReal.ofRat (uq.den : Rat) * pR) *
                (qP * CReal.ofRat (uq.den : Rat)) =
                (CReal.ofRat (uq.num : Rat) / CReal.ofRat (uq.den : Rat) *
                  CReal.ofRat (uq.den : Rat)) * (pR * qP) := by grind
            rw [hstep1, hdiv]; grind
      have hneP : padRow ≠ [] := by intro h0; rw [h0] at hpadLen; simp at hpadLen
      have h := haux padRow hneP
      rw [hpadLen, Nat.add_sub_cancel, hpadEv] at h; exact h
    change CReal.ofRat (vkAlgEvalPoly1Hom padRow uq.num uq.den : Rat) +
      v * vkAlgEvalPoly1Real (vkAlgPoly2EvalURat rest du uq.num uq.den) v =
      vkAlgRealPow (CReal.ofRat (uq.den : Rat)) du *
        (vkAlgEvalPoly1Real row (vkAlgRatToReal uq) +
          v * vkAlgEvalPoly2Real rest (vkAlgRatToReal uq) v)
    rw [hhom, hrest, CReal.mul_add, CReal.mul_comm (vkAlgEvalPoly1Real row _) _]
    congr 1; rw [← CReal.mul_assoc, CReal.mul_comm v _, CReal.mul_assoc]

public theorem vkAlgPoly2EvalURat_den_one (f : VkAlgPoly2) (du : Nat) (m : Int)
    (_hRowLen : ∀ row ∈ f, row.length ≤ du + 1) (j : Nat) :
    (vkAlgPoly2EvalURat f du m 1).getD j 0 = vkAlgEvalPoly1Int (f.getD j []) m := by
  have hhom1 : ∀ l : List Int, vkAlgEvalPoly1Hom l m 1 = vkAlgEvalPoly1Int l m := by
    intro l; induction l with
    | nil => rfl
    | cons c cs ih =>
      cases cs with
      | nil => simp [vkAlgEvalPoly1Hom, vkAlgEvalPoly1HomAux, vkAlgEvalPoly1Int]
      | cons c1 tail =>
        have hq1 : ∀ xs : List Int, (vkAlgEvalPoly1HomAux m 1 xs).2 = 1 := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as iha => cases as with
            | nil => rfl
            | cons b bs => simp [vkAlgEvalPoly1HomAux, iha]
        simp only [vkAlgEvalPoly1Hom, vkAlgEvalPoly1HomAux, vkAlgEvalPoly1Int] at ih ⊢
        rw [ih, hq1 (c1 :: tail), Int.mul_one, Int.mul_one, Int.mul_comm, Int.add_comm]
  have hevPad : ∀ (row : List Int) (k : Nat),
      vkAlgEvalPoly1Int (row ++ List.replicate k 0) m = vkAlgEvalPoly1Int row m := by
    intro row k
    apply vkAlgPoly1Eq_evalInt
    rw [vkAlgPoly1Eq_iff_getD]; intro i
    by_cases hi : i < row.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
    · have hr0 : row.getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hr0, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      by_cases hk2 : i - row.length < k
      · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hk2),
          Option.getD_some, List.getElem_replicate]
      · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
  unfold vkAlgPoly2EvalURat
  by_cases hj : j < f.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
      List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      hhom1, hevPad]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; rfl

/-! ## 2. Bareiss Telescoping Invariant Helpers (`mat_det_bareiss`) -/

/-- Exact Bareiss outer-loop invariant at step `k ≤ n` (`p_k` nonzero, trailing `(n-k)×(n-k)`
submatrix satisfies `(-1)^s * det(M_k) = p_k^(n-k-1) * det(A)`). -/
public def VkAlgBareissInv (n k : Nat) (A : Nat → Nat → CReal)
    (matVals : List Int) (prevPiv : Int) (signNeg : Nat) : Prop :=
  k ≤ n ∧ matVals.length = n * n ∧ prevPiv ≠ 0 ∧ signNeg ≤ 1 ∧
  (k < n →
    let s : CReal := if signNeg = 1 then -(1 : CReal) else (1 : CReal)
    let Mk : Nat → Nat → CReal := fun r c =>
      CReal.ofRat (matVals.getD ((k + r) * n + (k + c)) 0 : Rat)
    s * vkAlgDetReal (n - k) Mk =
      vkAlgRealPow (CReal.ofRat (prevPiv : Rat)) (n - k - 1) * vkAlgDetReal n A)

public theorem vkAlgBareissInv_init (n : Nat) (matVals : List Int) (hlen : matVals.length = n * n) :
    VkAlgBareissInv n 0 (fun r c => CReal.ofRat (matVals.getD (r * n + c) 0 : Rat))
      matVals 1 0 := by
  refine ⟨Nat.zero_le _, hlen, by omega, by omega, fun _ => ?_⟩
  have hpow1 : ∀ d, vkAlgRealPow (CReal.ofRat ((1 : Int) : Rat)) d = (1 : CReal) := by
    intro d; induction d with
    | zero => rfl
    | succ m ih => simp only [vkAlgRealPow, ih, CReal.mul_one]; rfl
  simp only [show (0 = 1) = False by decide, ↓reduceIte, Nat.sub_zero, Nat.zero_add, hpow1,
    CReal.one_mul]

public theorem vkAlgBareissInv_zero_col {n k : Nat} {A : Nat → Nat → CReal}
    {matVals : List Int} {prevPiv : Int} {signNeg : Nat}
    (hinv : VkAlgBareissInv n k A matVals prevPiv signNeg) (hk : k < n)
    (hcol0 : ∀ r, k ≤ r → r < n → matVals.getD (r * n + k) 0 = 0) :
    vkAlgDetReal n A = (0 : CReal) := by
  obtain ⟨_, _, hpne, _, hdet⟩ := hinv
  have hd := hdet hk
  dsimp only at hd
  have hMk0 : vkAlgDetReal (n - k)
      (fun r c => CReal.ofRat (matVals.getD ((k + r) * n + (k + c)) 0 : Rat)) = 0 := by
    apply vkAlg_detReal_zero_col (n - k) _ 0 (by omega)
    intro r hr; rw [Nat.add_zero, hcol0 (k + r) (by omega) (by omega)]; rfl
  rw [hMk0, CReal.mul_zero] at hd
  have hpowNe : vkAlgRealPow (CReal.ofRat (prevPiv : Rat)) (n - k - 1) ≠ 0 := by
    have hpR : CReal.ofRat (prevPiv : Rat) ≠ 0 := vkAlg_ofInt_ne_zero hpne
    induction (n - k - 1) with
    | zero => exact CReal.one_ne_zero
    | succ m ih =>
      intro h0; exact (CReal.mul_eq_zero_iff.mp h0).elim hpR ih
  exact (CReal.mul_eq_zero_iff.mp hd.symm).resolve_left hpowNe

public theorem vkAlgBareissInv_swap {n k piv : Nat} {A : Nat → Nat → CReal}
    {matVals matVals' : List Int} {prevPiv : Int} {signNeg : Nat}
    (hinv : VkAlgBareissInv n k A matVals prevPiv signNeg)
    (hk : k < n) (hpiv1 : k < piv) (hpiv2 : piv < n)
    (hlen' : matVals'.length = n * n)
    (hswap : ∀ r c, k ≤ r → r < n → k ≤ c → c < n →
      matVals'.getD (r * n + c) 0 =
        if r = k then matVals.getD (piv * n + c) 0
        else if r = piv then matVals.getD (k * n + c) 0
        else matVals.getD (r * n + c) 0) :
    VkAlgBareissInv n k A matVals' prevPiv (if signNeg = 0 then 1 else 0) := by
  obtain ⟨hle, _, hpne, hsn, hdet⟩ := hinv
  refine ⟨hle, hlen', hpne, by split <;> omega, fun _ => ?_⟩
  have hd := hdet hk
  dsimp only at hd ⊢
  let Mk : Nat → Nat → CReal := fun r c =>
    CReal.ofRat (matVals.getD ((k + r) * n + (k + c)) 0 : Rat)
  let Mk' : Nat → Nat → CReal := fun r c =>
    CReal.ofRat (matVals'.getD ((k + r) * n + (k + c)) 0 : Rat)
  have hMk'Eq : vkAlgDetReal (n - k) Mk' =
      vkAlgDetReal (n - k)
        (fun r c => if r = 0 then Mk (piv - k) c else if r = piv - k then Mk 0 c else Mk r c) := by
    apply vkAlg_detReal_congr; intro r c hr hc
    dsimp only [Mk', Mk]
    rw [hswap (k + r) (k + c) (by omega) (by omega) (by omega) (by omega)]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.add_zero, ↓reduceIte, show k + (piv - k) = piv by omega]
    · by_cases hrp : r = piv - k
      · subst hrp
        simp [show k + (piv - k) = piv by omega, show piv ≠ k by omega, show piv - k ≠ 0 by omega]
      · simp [show k + r ≠ piv by omega, hr0, hrp]
  have hsw := vkAlg_detReal_swap_rows (n - k) Mk 0 (piv - k) (by omega) (by omega) (by omega)
  change (if (if signNeg = 0 then 1 else 0) = 1 then -(1 : CReal) else (1 : CReal)) *
    vkAlgDetReal (n - k) Mk' = _
  rw [hMk'Eq, hsw]
  change (if signNeg = 1 then -(1 : CReal) else (1 : CReal)) * vkAlgDetReal (n - k) Mk = _ at hd
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsn with rfl | rfl
  · simp only [↓reduceIte, show (0 = 1) = False by decide] at hd ⊢; grind
  · simp only [show (1 = 0) = False by decide, ↓reduceIte, show (0 = 1) = False by decide] at hd ⊢
    grind

public theorem vkAlgBareissInv_step {n k : Nat} {A : Nat → Nat → CReal}
    {matVals matVals' : List Int} {prevPiv : Int} {signNeg : Nat}
    (hinv : VkAlgBareissInv n k A matVals prevPiv signNeg)
    (hk : k < n) (hpivNe : matVals.getD (k * n + k) 0 ≠ 0)
    (hlen' : matVals'.length = n * n)
    (helim : ∀ i j, k < i → i < n → k < j → j < n →
      matVals'.getD (i * n + j) 0 * prevPiv =
        matVals.getD (k * n + k) 0 * matVals.getD (i * n + j) 0 -
        matVals.getD (i * n + k) 0 * matVals.getD (k * n + j) 0) :
    VkAlgBareissInv n (k + 1) A matVals' (matVals.getD (k * n + k) 0) signNeg := by
  obtain ⟨_, _, hpne, hsn, hdet⟩ := hinv
  refine ⟨by omega, hlen', hpivNe, hsn, fun hk1 => ?_⟩
  have hd := hdet hk
  dsimp only at hd ⊢
  let m := n - (k + 1)
  have hm1 : 1 ≤ m := by omega
  have hnk : n - k = m + 1 := by omega
  let Mk : Nat → Nat → CReal := fun r c =>
    CReal.ofRat (matVals.getD ((k + r) * n + (k + c)) 0 : Rat)
  let Mk' : Nat → Nat → CReal := fun r c =>
    CReal.ofRat (matVals'.getD ((k + 1 + r) * n + (k + 1 + c)) 0 : Rat)
  have haNe : Mk 0 0 ≠ (0 : CReal) := by
    simp only [Mk, Nat.add_zero]; exact vkAlg_ofInt_ne_zero hpivNe
  have hstep := vkAlg_detReal_bareiss_step m hm1 Mk Mk' (CReal.ofRat (prevPiv : Rat)) haNe
    (fun i j hi hj => by
      dsimp only [Mk, Mk']
      have h1 := helim (k + 1 + i) (k + 1 + j) (by omega) (by omega) (by omega) (by omega)
      have h2 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) h1
      rw [vkAlg_ofInt_mul, vkAlg_ofInt_sub, vkAlg_ofInt_mul, vkAlg_ofInt_mul] at h2
      rw [Nat.add_zero, show k + (i + 1) = k + 1 + i by omega,
        show k + (j + 1) = k + 1 + j by omega]
      grind)
  have hd' : (if signNeg = 1 then -(1 : CReal) else (1 : CReal)) * vkAlgDetReal (m + 1) Mk =
      vkAlgRealPow (CReal.ofRat (prevPiv : Rat)) m * vkAlgDetReal n A := by
    rw [show n - k - 1 = m by omega, hnk] at hd; exact hd
  have hpowNe : vkAlgRealPow (CReal.ofRat (prevPiv : Rat)) m ≠ 0 := by
    have hpR := vkAlg_ofInt_ne_zero hpne
    induction m with
    | zero => exact CReal.one_ne_zero
    | succ u ih => intro h0; exact (CReal.mul_eq_zero_iff.mp h0).elim hpR ih
  have hmk00 : Mk 0 0 = CReal.ofRat (matVals.getD (k * n + k) 0 : Rat) := by
    simp [Mk]
  rw [hmk00] at hstep
  have hEq : vkAlgRealPow (CReal.ofRat (prevPiv : Rat)) m *
      ((if signNeg = 1 then -(1 : CReal) else (1 : CReal)) * vkAlgDetReal m Mk' -
       vkAlgRealPow (CReal.ofRat (matVals.getD (k * n + k) 0 : Rat)) (m - 1) *
         vkAlgDetReal n A) = 0 := by
    have hmul := congrArg (fun x => (if signNeg = 1 then -(1 : CReal) else (1 : CReal)) * x) hstep
    grind
  have hz := (CReal.mul_eq_zero_iff.mp hEq).resolve_left hpowNe
  change (if signNeg = 1 then -(1 : CReal) else (1 : CReal)) * vkAlgDetReal m Mk' =
    vkAlgRealPow (CReal.ofRat (matVals.getD (k * n + k) 0 : Rat)) (m - 1) * vkAlgDetReal n A
  grind

public theorem vkAlgBareissInv_finish {n : Nat} {A : Nat → Nat → CReal}
    {matVals : List Int} {prevPiv : Int} {signNeg : Nat}
    (hn : 0 < n) (hinv : VkAlgBareissInv n (n - 1) A matVals prevPiv signNeg) :
    CReal.ofRat ((if signNeg = 1 then -(matVals.getD ((n - 1) * n + (n - 1)) 0)
                  else matVals.getD ((n - 1) * n + (n - 1)) 0) : Rat) =
      vkAlgDetReal n A := by
  have hd := hinv.2.2.2.2 (by omega)
  dsimp only at hd
  have h1 : n - (n - 1) = 1 := by omega
  rw [h1, vkAlg_detReal_one] at hd
  simp only [Nat.sub_self, vkAlgRealPow, Nat.add_zero, CReal.one_mul] at hd
  split at hd
  · rename_i hs; simp only [hs, ↓reduceIte]; rw [CReal.ofRat_neg]; grind
  · rename_i hs; simp only [hs, ↓reduceIte]; grind

/-! ## 3. Newton Forward-Difference Integer Interpolation (`newton_interp`) -/

/-- Exact factorial `k!` (zero-Mathlib local definition). -/
@[expose] public def vkAlgFact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * vkAlgFact k

/-- Exact `k`-th forward difference `Δ^k y(j)` of an integer sequence `y`. -/
@[expose] public def vkAlgFwdDiff (y : Nat → Int) : Nat → Nat → Int
  | 0, j => y j
  | k + 1, j => vkAlgFwdDiff y k (j + 1) - vkAlgFwdDiff y k j

private def vkFalling (m : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => vkFalling m k * ((m : Int) - (k : Int))

private def vkBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => vkBinom n k + vkBinom n (k + 1)

private theorem vkFalling_eq_choose_fact (m k : Nat) :
    vkFalling m k = (vkBinom m k : Int) * (vkAlgFact k : Int) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ j =>
      have h0 : ∀ t, vkFalling 0 (t + 1) = 0 := by
        intro t; induction t with
        | zero => simp [vkFalling]
        | succ u ih =>
          change vkFalling 0 (u + 1) * ((0 : Int) - ((u + 1 : Nat) : Int)) = 0
          rw [ih, Int.zero_mul]
      rw [h0 j]; simp [vkBinom]
  | succ n ih =>
    cases k with
    | zero => simp [vkFalling, vkBinom, vkAlgFact]
    | succ j =>
      have hshift : ∀ a b, vkFalling (a + 1) (b + 1) = ((a + 1 : Nat) : Int) * vkFalling a b := by
        intro a b; induction b with
        | zero => simp [vkFalling]
        | succ u ihu =>
          change vkFalling (a + 1) (u + 1) * (((a + 1 : Nat) : Int) - ((u + 1 : Nat) : Int)) =
            ((a + 1 : Nat) : Int) * (vkFalling a u * ((a : Int) - (u : Int)))
          rw [ihu]
          have hsub : ((a + 1 : Nat) : Int) - ((u + 1 : Nat) : Int) = (a : Int) - (u : Int) := by
            omega
          rw [hsub, Int.mul_assoc]
      have hpascal : (vkBinom (n + 1) (j + 1) : Int) * (vkAlgFact (j + 1) : Int) =
          ((n + 1 : Nat) : Int) * ((vkBinom n j : Int) * (vkAlgFact j : Int)) := by
        have hbin1 : ∀ a, vkBinom a 1 = a := by
          intro a; induction a with
          | zero => rfl
          | succ m ihm => simp [vkBinom, ihm]; omega
        have hstep : ∀ a b, (vkBinom (a + 1) (b + 1) : Nat) * (b + 1) = (a + 1) * vkBinom a b := by
          intro a; induction a with
          | zero =>
            intro b; cases b with
            | zero => rfl
            | succ u => simp [vkBinom]
          | succ u ihu =>
            intro b; cases b with
            | zero =>
              change vkBinom (u + 2) 1 * 1 = (u + 2) * vkBinom (u + 1) 0
              rw [hbin1 (u + 2)]; rfl
            | succ v =>
              have h1 := ihu v
              have h2 := ihu (v + 1)
              have h3 : (vkBinom (u + 1) (v + 1) + vkBinom (u + 1) (v + 2)) * (v + 2) =
                  vkBinom (u + 1) (v + 1) * (v + 1) + vkBinom (u + 1) (v + 1) +
                  vkBinom (u + 1) (v + 2) * (v + 2) := by
                rw [Nat.add_mul, Nat.mul_succ, Nat.add_right_comm]
              change (vkBinom (u + 1) (v + 1) + vkBinom (u + 1) (v + 2)) * (v + 2) =
                (u + 2) * vkBinom (u + 1) (v + 1)
              rw [h3, h1, h2]
              have h4 : vkBinom (u + 1) (v + 1) = vkBinom u v + vkBinom u (v + 1) := rfl
              rw [h4]; grind
        have hnat : vkBinom (n + 1) (j + 1) * vkAlgFact (j + 1) =
            (n + 1) * (vkBinom n j * vkAlgFact j) := by
          simp only [vkAlgFact]
          rw [← Nat.mul_assoc, Nat.mul_comm (vkBinom (n + 1) (j + 1)) (j + 1),
            Nat.mul_comm (j + 1) (vkBinom (n + 1) (j + 1)), hstep n j, Nat.mul_assoc]
        exact_mod_cast hnat
      rw [hshift n j, ih j, hpascal]

private def vkNewtonSum (y : Nat → Int) (j m : Nat) : Nat → Int
  | 0 => 0
  | t + 1 => vkNewtonSum y j m t + (vkBinom m t : Int) * vkAlgFwdDiff y t j

private theorem vkBinom_gt_zero (x y : Nat) (h : x < y) : vkBinom x y = 0 := by
  induction x generalizing y with
  | zero => cases y with | zero => omega | succ _ => rfl
  | succ a ih =>
    cases y with
    | zero => omega
    | succ b => simp [vkBinom, ih b (by omega), ih (b + 1) (by omega)]

private theorem vkBinom_self (a : Nat) : vkBinom a a = 1 := by
  induction a with
  | zero => rfl
  | succ u ih => simp [vkBinom, ih, vkBinom_gt_zero u (u + 1) (Nat.lt_succ_self _)]

private theorem vkFwdDiff_shift (y : Nat → Int) (u j : Nat) :
    vkAlgFwdDiff (fun r => vkAlgFwdDiff y 1 r) u j = vkAlgFwdDiff y (u + 1) j := by
  induction u generalizing j with
  | zero => rfl
  | succ w ih =>
    change vkAlgFwdDiff (fun r => vkAlgFwdDiff y 1 r) w (j + 1) -
      vkAlgFwdDiff (fun r => vkAlgFwdDiff y 1 r) w j =
      vkAlgFwdDiff y (w + 1) (j + 1) - vkAlgFwdDiff y (w + 1) j
    rw [ih (j + 1), ih j]

private theorem vkNewton_binom_inv (m : Nat) :
    ∀ (y : Nat → Int) (j : Nat), vkNewtonSum y j m (m + 1) = y (j + m) := by
  induction m with
  | zero => intro y j; simp [vkNewtonSum, vkBinom, vkAlgFwdDiff]
  | succ k ih =>
    intro y j
    have hstep : ∀ t, t ≤ k →
        vkNewtonSum y j (k + 1) (t + 1) =
          vkNewtonSum y j k (t + 1) +
          (if t = 0 then 0 else vkNewtonSum (fun r => vkAlgFwdDiff y 1 r) j k t) := by
      intro t; induction t with
      | zero => intro _; simp [vkNewtonSum, vkBinom]
      | succ u ihu =>
        intro hu
        change vkNewtonSum y j (k + 1) (u + 1) +
            (vkBinom (k + 1) (u + 1) : Int) * vkAlgFwdDiff y (u + 1) j =
          vkNewtonSum y j k (u + 1) + (vkBinom k (u + 1) : Int) * vkAlgFwdDiff y (u + 1) j +
          (vkNewtonSum (fun r => vkAlgFwdDiff y 1 r) j k u +
            (vkBinom k u : Int) * vkAlgFwdDiff (fun r => vkAlgFwdDiff y 1 r) u j)
        rw [ihu (by omega), vkFwdDiff_shift]
        have hbin : (vkBinom (k + 1) (u + 1) : Int) =
            (vkBinom k u : Int) + (vkBinom k (u + 1) : Int) := by
          change ((vkBinom k u + vkBinom k (u + 1) : Nat) : Int) = _; push_cast; rfl
        rw [hbin]
        cases u with
        | zero => simp [vkNewtonSum]; grind
        | succ w => simp only [show w + 1 ≠ 0 by omega, ↓reduceIte]; grind
    have htop := hstep k (Nat.le_refl _)
    have hlast : vkNewtonSum y j (k + 1) (k + 2) =
        vkNewtonSum y j (k + 1) (k + 1) + vkAlgFwdDiff y (k + 1) j := by
      simp [vkNewtonSum, vkBinom_self (k + 1)]
    rw [hlast, htop, ih y j]
    cases k with
    | zero =>
      simp only [↓reduceIte, Int.add_zero, Nat.add_zero, vkAlgFwdDiff]
      rw [show j + (0 + 1) = j + 1 by omega]; omega
    | succ w =>
      simp only [show w + 1 ≠ 0 by omega, ↓reduceIte]
      have hsum2 : vkNewtonSum (fun r => vkAlgFwdDiff y 1 r) j (w + 1) (w + 1) +
          vkAlgFwdDiff y (w + 2) j =
          vkNewtonSum (fun r => vkAlgFwdDiff y 1 r) j (w + 1) (w + 2) := by
        simp [vkNewtonSum, vkBinom_self (w + 1), vkFwdDiff_shift]
      rw [Int.add_assoc, hsum2, ih (fun r => vkAlgFwdDiff y 1 r) j]
      simp only [vkAlgFwdDiff]
      rw [show j + (w + 1) + 1 = j + (w + 2) by omega,
        show j + (w + 1 + 1) = j + (w + 2) by omega]; omega

/-- Exact Newton Horner polynomial built from coefficients `c[0..deg]` at nodes `x0..x0+deg-1`. -/
@[expose] public def vkAlgNewtonHorner (c : Nat → Int) (x0 : Nat) : Nat → List Int → List Int
  | 0, acc => acc
  | k + 1, acc =>
    let node : Int := ((x0 + k : Nat) : Int)
    let mulX := vkAlgPoly1Sub (0 :: acc) (vkAlgPoly1Scale node acc)
    let nxt := vkAlgPoly1Add mulX [c k]
    vkAlgNewtonHorner c x0 k nxt

private def vkNewtonBasisSum (c : Nat → Int) (m : Nat) : Nat → Int
  | 0 => 0
  | t + 1 => vkNewtonBasisSum c m t + c t * vkFalling m t

private theorem vkEvalPoly1Int_add (a b : List Int) (z : Int) :
    vkAlgEvalPoly1Int (vkAlgPoly1Add a b) z = vkAlgEvalPoly1Int a z + vkAlgEvalPoly1Int b z := by
  have h := vkAlgEvalPoly1Real_add a b (CReal.ofRat (z : Rat))
  rw [vkAlgEvalPoly1Real_ofInt, vkAlgEvalPoly1Real_ofInt, vkAlgEvalPoly1Real_ofInt,
    ← vkAlg_ofInt_add] at h
  exact Rat.intCast_inj.mp (CReal.ofRat_inj.mp h)

private theorem vkEvalPoly1Int_sub (a b : List Int) (z : Int) :
    vkAlgEvalPoly1Int (vkAlgPoly1Sub a b) z = vkAlgEvalPoly1Int a z - vkAlgEvalPoly1Int b z := by
  have h := vkAlgEvalPoly1Real_sub a b (CReal.ofRat (z : Rat))
  rw [vkAlgEvalPoly1Real_ofInt, vkAlgEvalPoly1Real_ofInt, vkAlgEvalPoly1Real_ofInt,
    ← vkAlg_ofInt_sub] at h
  exact Rat.intCast_inj.mp (CReal.ofRat_inj.mp h)

private theorem vkEvalPoly1Int_scale (s : Int) (p : List Int) (z : Int) :
    vkAlgEvalPoly1Int (vkAlgPoly1Scale s p) z = s * vkAlgEvalPoly1Int p z := by
  have h := vkAlgEvalPoly1Real_scale s p (CReal.ofRat (z : Rat))
  rw [vkAlgEvalPoly1Real_ofInt, vkAlgEvalPoly1Real_ofInt, ← vkAlg_ofInt_mul] at h
  exact Rat.intCast_inj.mp (CReal.ofRat_inj.mp h)

public theorem vkAlg_newton_horner_len (c : Nat → Int) (x0 k : Nat) (acc : List Int) :
    (vkAlgPoly1Norm (vkAlgNewtonHorner c x0 k acc)).length ≤ acc.length + k := by
  have hget : ∀ (k : Nat) (acc : List Int) (i : Nat), acc.length + k ≤ i →
      (vkAlgNewtonHorner c x0 k acc).getD i 0 = 0 := by
    intro k; induction k with
    | zero =>
      intro acc i hi
      rw [vkAlgNewtonHorner, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    | succ u ih =>
      intro acc i hi
      simp only [vkAlgNewtonHorner]
      let node : Int := ((x0 + u : Nat) : Int)
      let nxt := vkAlgPoly1Add (vkAlgPoly1Sub (0 :: acc) (vkAlgPoly1Scale node acc)) [c u]
      have hnxtHi : ∀ j, acc.length + 1 ≤ j → nxt.getD j 0 = 0 := by
        intro j hj
        dsimp only [nxt]
        rw [vkAlgPoly1Add_getD, vkAlgPoly1Sub_getD, vkAlgPoly1Scale_getD]
        have h1 : (0 :: acc).getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
        have h2 : acc.getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        have h3 : ([c u] : List Int).getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
        rw [h1, h2, h3]; omega
      have hnxtLen : (vkAlgPoly1Norm nxt).length ≤ acc.length + 1 := by
        by_cases hne : vkAlgPoly1Norm nxt = []
        · simp [hne]
        · apply Classical.byContradiction; intro hgt
          have hlast := vkAlgPoly1Norm_last_ne hne
          have hg : (vkAlgPoly1Norm nxt).getD ((vkAlgPoly1Norm nxt).length - 1) 0 =
              (vkAlgPoly1Norm nxt).getLast hne := by
            rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [vkAlgPoly1Norm_getD] at hg
          rw [← hg, hnxtHi _ (by omega)] at hlast; exact hlast rfl
      have hnormStep : ∀ (t : Nat) (a b : List Int), vkAlgPoly1Eq a b →
          vkAlgPoly1Eq (vkAlgNewtonHorner c x0 t a) (vkAlgNewtonHorner c x0 t b) := by
        intro t; induction t with
        | zero => intro a b h; exact h
        | succ v ihv =>
          intro a b hab; simp only [vkAlgNewtonHorner]
          apply ihv
          rw [vkAlgPoly1Eq_iff_getD] at hab ⊢; intro r
          rw [vkAlgPoly1Add_getD, vkAlgPoly1Add_getD, vkAlgPoly1Sub_getD, vkAlgPoly1Sub_getD,
            vkAlgPoly1Scale_getD, vkAlgPoly1Scale_getD, hab r]
          cases r with
          | zero => simp
          | succ r' => simp only [List.getD_cons_succ, hab r']
      have heq := hnormStep u nxt (vkAlgPoly1Norm nxt) (vkAlgPoly1Norm_idemp nxt).symm
      rw [(vkAlgPoly1Eq_iff_getD _ _).mp heq i]
      exact ih (vkAlgPoly1Norm nxt) i (by omega)
  by_cases hne : vkAlgPoly1Norm (vkAlgNewtonHorner c x0 k acc) = []
  · simp [hne]
  · apply Classical.byContradiction; intro hgt
    have hlast := vkAlgPoly1Norm_last_ne hne
    have h1 : (vkAlgPoly1Norm (vkAlgNewtonHorner c x0 k acc)).getD
        ((vkAlgPoly1Norm (vkAlgNewtonHorner c x0 k acc)).length - 1) 0 =
        (vkAlgPoly1Norm (vkAlgNewtonHorner c x0 k acc)).getLast hne := by
      rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [vkAlgPoly1Norm_getD] at h1
    rw [← h1, hget k acc _ (by omega)] at hlast; exact hlast rfl

public theorem vkAlg_newton_horner_eval (c : Nat → Int) (x0 deg m : Nat) (hm : m ≤ deg)
    (y : Nat → Int)
    (hdiv : ∀ k, k ≤ deg → c k * (vkAlgFact k : Int) = vkAlgFwdDiff y k 0) :
    vkAlgEvalPoly1Int (vkAlgNewtonHorner c x0 deg [c deg]) ((x0 + m : Nat) : Int) = y m := by
  let z : Int := ((x0 + m : Nat) : Int)
  have hstep : ∀ k (acc : List Int),
      vkAlgEvalPoly1Int (vkAlgNewtonHorner c x0 k acc) z =
        vkNewtonBasisSum c m k + vkFalling m k * vkAlgEvalPoly1Int acc z := by
    intro k; induction k with
    | zero => intro acc; simp [vkAlgNewtonHorner, vkNewtonBasisSum, vkFalling]
    | succ u ih =>
      intro acc
      simp only [vkAlgNewtonHorner]
      rw [ih]
      rw [vkEvalPoly1Int_add, vkEvalPoly1Int_sub, vkEvalPoly1Int_scale]
      simp only [vkAlgEvalPoly1Int, Int.mul_zero, Int.add_zero, Int.zero_add, vkNewtonBasisSum,
        vkFalling]
      have hzm : z - ((x0 + u : Nat) : Int) = (m : Int) - (u : Int) := by dsimp [z]; omega
      grind
  rw [hstep deg [c deg]]
  simp only [vkAlgEvalPoly1Int, Int.mul_zero, Int.add_zero]
  have hfull : vkNewtonBasisSum c m deg + vkFalling m deg * c deg =
      vkNewtonBasisSum c m (deg + 1) := by
    simp only [vkNewtonBasisSum]; grind
  rw [hfull]
  have htrunc : ∀ t, m + 1 ≤ t → t ≤ deg + 1 →
      vkNewtonBasisSum c m t = vkNewtonBasisSum c m (m + 1) := by
    intro t; induction t with
    | zero => intro h; omega
    | succ u ih =>
      intro h1 h2
      by_cases hu : u = m
      · subst hu; rfl
      · simp only [vkNewtonBasisSum, ih (by omega) (by omega), vkFalling_eq_choose_fact,
          vkBinom_gt_zero m u (by omega)]
        simp
  rw [htrunc (deg + 1) (by omega) (Nat.le_refl _)]
  have hmatch : ∀ t, t ≤ m + 1 → vkNewtonBasisSum c m t = vkNewtonSum y 0 m t := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ u ih =>
      intro hu
      simp only [vkNewtonBasisSum, vkNewtonSum, ih (by omega), vkFalling_eq_choose_fact]
      have hdu := hdiv u (by omega)
      have hcomm : c u * ((vkBinom m u : Int) * (vkAlgFact u : Int)) =
          (vkBinom m u : Int) * (c u * (vkAlgFact u : Int)) := by grind
      rw [hcomm, hdu]
  rw [hmatch (m + 1) (Nat.le_refl _), vkNewton_binom_inv m y 0, Nat.zero_add]

/-! ## 4. Sylvester Resultant Polynomiality & Degree Bound (`poly2_resultant_v`) -/

/-- Exact `ℤ[u]` polynomial Laplace determinant helper (mirrors `vkAlgDetRealCols`). -/
@[expose] public def vkAlgDetPoly1Cols (n : Nat) (recDet : (Nat → Nat → List Int) → List Int)
    (M : Nat → Nat → List Int) : Nat → List Int
  | 0 => []
  | j + 1 =>
    let sign : Int := if j % 2 = 0 then 1 else -1
    let subM : Nat → Nat → List Int := fun r c => M (r + 1) (if c < j then c else c + 1)
    vkAlgPoly1Add (vkAlgDetPoly1Cols n recDet M j)
      (vkAlgPoly1Scale sign (vkAlgPoly1Mul (M 0 j) (recDet subM)))

/-- Exact `ℤ[u]` polynomial determinant of an `n × n` matrix of polynomials in `ℤ[u]`. -/
@[expose] public def vkAlgDetPoly1 : (n : Nat) → (Nat → Nat → List Int) → List Int
  | 0, _ => [1]
  | n + 1, M => vkAlgDetPoly1Cols n (vkAlgDetPoly1 n) M (n + 1)

public theorem vkAlgDetPoly1_evalReal (n : Nat) (M : Nat → Nat → List Int) (u : CReal) :
    vkAlgEvalPoly1Real (vkAlgDetPoly1 n M) u =
      vkAlgDetReal n (fun r c => vkAlgEvalPoly1Real (M r c) u) := by
  induction n generalizing M with
  | zero =>
    simp only [vkAlgDetPoly1, vkAlgDetReal, vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero]; rfl
  | succ k ih =>
    simp only [vkAlgDetPoly1, vkAlgDetReal]
    suffices ∀ m, vkAlgEvalPoly1Real (vkAlgDetPoly1Cols k (vkAlgDetPoly1 k) M m) u =
        vkAlgDetRealCols k (vkAlgDetReal k) (fun r c => vkAlgEvalPoly1Real (M r c) u) m from
      this (k + 1)
    intro m; induction m with
    | zero => rfl
    | succ j ihj =>
      simp only [vkAlgDetPoly1Cols, vkAlgDetRealCols, vkAlgEvalPoly1Real_add,
        vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul, ihj, ih]
      congr 1; rw [← CReal.mul_assoc]; congr 1; congr 1
      by_cases hj : j % 2 = 0
      · simp only [hj, ↓reduceIte]; rfl
      · simp only [hj, ↓reduceIte]; exact vkAlg_ofInt_neg 1

/-- Exact polynomial Sylvester resultant `Res_v(F, G) ∈ ℤ[u]` matching `vkAlgResultantReal`. -/
@[expose] public def vkAlgSylvesterPoly1 (f g : VkAlgPoly2) (dv1 dv2 : Nat) : List Int :=
  vkAlgDetPoly1 (dv1 + dv2) fun r c =>
    if r < dv2 then
      if r ≤ c ∧ c ≤ r + dv1 then f.getD (r + dv1 - c) [] else []
    else
      let k := r - dv2
      if k ≤ c ∧ c ≤ k + dv2 then g.getD (k + dv2 - c) [] else []

public theorem vkAlgSylvesterPoly1_evalReal (f g : VkAlgPoly2) (dv1 dv2 : Nat) (u : CReal) :
    vkAlgEvalPoly1Real (vkAlgSylvesterPoly1 f g dv1 dv2) u =
      vkAlgResultantReal f g dv1 dv2 u := by
  unfold vkAlgSylvesterPoly1 vkAlgResultantReal
  rw [vkAlgDetPoly1_evalReal]
  apply vkAlg_detReal_congr; intro r c _ _
  unfold vkAlgSylvesterEntry
  by_cases hr : r < dv2
  · simp only [hr, ↓reduceIte]; split <;> rfl
  · simp only [hr, ↓reduceIte]; split <;> rfl

public theorem vkAlgSylvesterPoly1_deg_bound (f g : VkAlgPoly2) (du1 du2 dv1 dv2 : Nat)
    (hf : ∀ row ∈ f, row.length ≤ du1 + 1) (hg : ∀ row ∈ g, row.length ≤ du2 + 1) :
    (vkAlgPoly1Norm (vkAlgSylvesterPoly1 f g dv1 dv2)).length ≤ du1 * dv2 + du2 * dv1 + 1 := by
  have hadd : ∀ (a b : List Int) (d : Nat),
      (∀ k, d < k → a.getD k 0 = 0) → (∀ k, d < k → b.getD k 0 = 0) →
      ∀ k, d < k → (vkAlgPoly1Add a b).getD k 0 = 0 := by
    intro a b d ha hb k hk; rw [vkAlgPoly1Add_getD, ha k hk, hb k hk]; rfl
  have hscale : ∀ (s : Int) (a : List Int) (d : Nat),
      (∀ k, d < k → a.getD k 0 = 0) →
      ∀ k, d < k → (vkAlgPoly1Scale s a).getD k 0 = 0 := by
    intro s a d ha k hk; rw [vkAlgPoly1Scale_getD, ha k hk, Int.mul_zero]
  have hmul : ∀ (a b : List Int) (da db : Nat),
      (∀ k, da < k → a.getD k 0 = 0) → (∀ k, db < k → b.getD k 0 = 0) →
      ∀ k, da + db < k → (vkAlgPoly1Mul a b).getD k 0 = 0 := by
    intro a; induction a with
    | nil => intro _ _ _ _ _ k _; rfl
    | cons a0 as ih =>
      intro b da db ha hb k hk
      simp only [vkAlgPoly1Mul, vkAlgPoly1Add_getD, vkAlgPoly1Scale_getD]
      have h1 : b.getD k 0 = 0 := hb k (by omega)
      cases k with
      | zero => omega
      | succ j =>
        simp only [List.getD_cons_succ, h1, Int.mul_zero, Int.zero_add]
        cases da with
        | zero =>
          have has0 : ∀ m, as.getD m 0 = 0 := fun m => by
            have := ha (m + 1) (by omega); simpa using this
          have hmul0 : vkAlgPoly1Eq (vkAlgPoly1Mul as b) [] := by
            rw [vkAlgPoly1Eq_iff_evalReal]; intro x
            have h0 : vkAlgPoly1Eq as [] := (vkAlgPoly1Eq_iff_getD as []).mpr has0
            rw [vkAlgEvalPoly1Real_mul, vkAlgPoly1Eq_evalReal h0 x]
            simp only [vkAlgEvalPoly1Real, CReal.zero_mul]
          exact ((vkAlgPoly1Eq_iff_getD _ []).mp hmul0) j
        | succ da' =>
          exact ih b da' db (fun m hm => by have := ha (m + 1) (by omega); simpa using this) hb
            j (by omega)
  have hdet : ∀ (n : Nat) (M : Nat → Nat → List Int) (rd : Nat → Nat),
      (∀ r c, r < n → c < n → ∀ k, rd r < k → (M r c).getD k 0 = 0) →
      ∀ k, ((List.range n).foldl (fun acc r => acc + rd r) 0) < k →
        (vkAlgDetPoly1 n M).getD k 0 = 0 := by
    intro n; induction n with
    | zero =>
      intro _ _ _ k hk; cases k with | zero => simp at hk | succ _ => rfl
    | succ m ih =>
      intro M rd hM k hk
      have hsumSplit : (List.range (m + 1)).foldl (fun acc r => acc + rd r) 0 =
          rd 0 + (List.range m).foldl (fun acc r => acc + rd (r + 1)) 0 := by
        rw [List.range_succ_eq_map, List.foldl_cons, Nat.zero_add, List.foldl_map]
        have hshift : ∀ (l : List Nat) (init : Nat),
            l.foldl (fun acc r => acc + rd (r + 1)) init =
              init + l.foldl (fun acc r => acc + rd (r + 1)) 0 := by
          intro l; induction l with
          | nil => intro init; simp
          | cons x xs ihl =>
            intro init; simp only [List.foldl_cons, Nat.zero_add]
            rw [ihl (init + rd (x + 1)), ihl (rd (x + 1))]; omega
        exact hshift (List.range m) (rd 0)
      rw [hsumSplit] at hk
      simp only [vkAlgDetPoly1]
      suffices ∀ t, t ≤ m + 1 → ∀ k',
          rd 0 + (List.range m).foldl (fun acc r => acc + rd (r + 1)) 0 < k' →
          (vkAlgDetPoly1Cols m (vkAlgDetPoly1 m) M t).getD k' 0 = 0 from
        this (m + 1) (Nat.le_refl _) k hk
      intro t; induction t with
      | zero => intro _ _ _; rfl
      | succ j ihj =>
        intro hjt k' hk'
        simp only [vkAlgDetPoly1Cols]
        apply hadd _ _ (rd 0 + (List.range m).foldl (fun acc r => acc + rd (r + 1)) 0)
        · exact fun k'' hk'' => ihj (by omega) k'' hk''
        · apply hscale _ _ (rd 0 + (List.range m).foldl (fun acc r => acc + rd (r + 1)) 0)
          apply hmul _ _ (rd 0) ((List.range m).foldl (fun acc r => acc + rd (r + 1)) 0)
          · exact hM 0 j (Nat.zero_lt_succ _) (by omega)
          · exact ih (fun r c => M (r + 1) (if c < j then c else c + 1)) (fun r => rd (r + 1))
              (fun r c hr hc => hM (r + 1) (if c < j then c else c + 1) (by omega)
                (by split <;> omega))
        · exact hk'
  let rd : Nat → Nat := fun r => if r < dv2 then du1 else du2
  let M : Nat → Nat → List Int := fun r c =>
    if r < dv2 then
      if r ≤ c ∧ c ≤ r + dv1 then f.getD (r + dv1 - c) [] else []
    else
      let k := r - dv2
      if k ≤ c ∧ c ≤ k + dv2 then g.getD (k + dv2 - c) [] else []
  have hM : ∀ r c, r < dv1 + dv2 → c < dv1 + dv2 → ∀ k, rd r < k → (M r c).getD k 0 = 0 := by
    intro r c _ _ k hk
    dsimp only [M, rd] at hk ⊢
    by_cases hr : r < dv2
    · simp only [hr, ↓reduceIte] at hk ⊢
      split
      · by_cases hlen : r + dv1 - c < f.length
        · have hrow : f.getD (r + dv1 - c) [] = f[r + dv1 - c]'hlen := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
          have hrl := hf _ (List.getElem_mem hlen)
          rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        · have hrow : f.getD (r + dv1 - c) [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hrow]; rfl
      · rfl
    · simp only [hr, ↓reduceIte] at hk ⊢
      split
      · by_cases hlen : r - dv2 + dv2 - c < g.length
        · have hrow : g.getD (r - dv2 + dv2 - c) [] = g[r - dv2 + dv2 - c]'hlen := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
          have hrl := hg _ (List.getElem_mem hlen)
          rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        · have hrow : g.getD (r - dv2 + dv2 - c) [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hrow]; rfl
      · rfl
  have hsum : (List.range (dv1 + dv2)).foldl (fun acc r => acc + rd r) 0 =
      du1 * dv2 + du2 * dv1 := by
    have hsplit : ∀ a b,
        (List.range (a + b)).foldl (fun acc r => acc + rd r) 0 =
        (List.range a).foldl (fun acc r => acc + rd r) 0 +
        (List.range b).foldl (fun acc r => acc + rd (a + r)) 0 := by
      intro a b; induction b with
      | zero => simp
      | succ k ih =>
        rw [show a + (k + 1) = (a + k) + 1 by omega, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil, ih]; omega
    have hconst : ∀ (k v : Nat) (fn : Nat → Nat), (∀ i, i < k → fn i = v) →
        (List.range k).foldl (fun acc r => acc + fn r) 0 = v * k := by
      intro k v fn hfn; induction k with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (fun i hi => hfn i (by omega)), hfn m (Nat.lt_succ_self _), Nat.mul_succ]
    rw [show dv1 + dv2 = dv2 + dv1 by omega, hsplit dv2 dv1,
      hconst dv2 du1 rd (fun i hi => by simp [rd, hi]),
      hconst dv1 du2 (fun r => rd (dv2 + r))
        (fun i _ => by simp [rd, show ¬ (dv2 + i < dv2) by omega])]
  have hzeroHi : ∀ k, du1 * dv2 + du2 * dv1 < k →
      (vkAlgSylvesterPoly1 f g dv1 dv2).getD k 0 = 0 := fun k hk =>
    hdet (dv1 + dv2) M rd hM k (by rw [hsum]; exact hk)
  by_cases hne : vkAlgPoly1Norm (vkAlgSylvesterPoly1 f g dv1 dv2) = []
  · simp [hne]
  · apply Classical.byContradiction; intro hgt
    have hlast := vkAlgPoly1Norm_last_ne hne
    have h1 : (vkAlgPoly1Norm (vkAlgSylvesterPoly1 f g dv1 dv2)).getD
        ((vkAlgPoly1Norm (vkAlgSylvesterPoly1 f g dv1 dv2)).length - 1) 0 =
        (vkAlgPoly1Norm (vkAlgSylvesterPoly1 f g dv1 dv2)).getLast hne := by
      rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [vkAlgPoly1Norm_getD] at h1
    rw [← h1, hzeroHi _ (by omega)] at hlast; exact hlast rfl

public theorem vkAlg_resultant_of_samples {f g : VkAlgPoly2} {du1 du2 dv1 dv2 : Nat}
    {outVals : List Int}
    (hf : ∀ row ∈ f, row.length ≤ du1 + 1) (hg : ∀ row ∈ g, row.length ≤ du2 + 1)
    (houtLen : (vkAlgPoly1Norm outVals).length ≤ du1 * dv2 + du2 * dv1 + 1)
    (hsamp : ∀ m, m ≤ du1 * dv2 + du2 * dv1 →
      CReal.ofRat (vkAlgEvalPoly1Int outVals (m : Int) : Rat) =
        vkAlgResultantReal f g dv1 dv2 (CReal.ofRat ((m : Int) : Rat))) :
    ∀ u : CReal, vkAlgEvalPoly1Real outVals u = vkAlgResultantReal f g dv1 dv2 u := by
  have heqInt : ∀ m, m ≤ du1 * dv2 + du2 * dv1 →
      vkAlgEvalPoly1Int outVals ((0 + m : Nat) : Int) =
        vkAlgEvalPoly1Int (vkAlgSylvesterPoly1 f g dv1 dv2) ((0 + m : Nat) : Int) := by
    intro m hm
    have h1 := hsamp m hm
    rw [← vkAlgSylvesterPoly1_evalReal, vkAlgEvalPoly1Real_ofInt] at h1
    simpa using Rat.intCast_inj.mp (CReal.ofRat_inj.mp h1)
  have hpEq := vkAlgPoly1Eq_of_evalInt_points houtLen
    (vkAlgSylvesterPoly1_deg_bound f g du1 du2 dv1 dv2 hf hg) heqInt
  intro u; rw [vkAlgPoly1Eq_evalReal hpEq u, vkAlgSylvesterPoly1_evalReal]

/-! ## 5. Fiber Side, Curve-in-Halfspace, & Disjointness Bridges -/

public theorem vkAlg_check_fiber_side_exact {pv : List Int} {vCut : VkAlgRat} {sideMode M cnt : Nat}
    (hpvNe : vkAlgPoly1Norm pv ≠ []) (hvcV : vCut.Valid)
    (hM : ∀ c ∈ pv, c.natAbs ≤ M)
    (hBnd : let B : CReal := CReal.ofRat (((M + vCut.num.natAbs + 2 : Nat) : Int) : Rat)
      (sideMode = 0 → vkAlgRealRootsIn pv (-B) (vkAlgRatToReal vCut) cnt) ∧
      (sideMode = 1 →
        ∃ cnt0, vkAlgRealRootsIn pv (-B) (vkAlgRatToReal vCut) cnt0 ∧
          (vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) = 0 → cnt = cnt0 - 1) ∧
          (vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) ≠ 0 → cnt = cnt0)) ∧
      (sideMode = 2 →
        ∃ cnt0, vkAlgRealRootsIn pv (vkAlgRatToReal vCut) B cnt0 ∧
          (vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) = 0 → cnt = cnt0 + 1) ∧
          (vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) ≠ 0 → cnt = cnt0)) ∧
      (3 ≤ sideMode → vkAlgRealRootsIn pv (vkAlgRatToReal vCut) B cnt)) :
    (cnt = 0 ↔ vkAlgFiberSideOk pv (vkAlgRatToReal vCut) sideMode) := by
  let B : CReal := CReal.ofRat (((M + vCut.num.natAbs + 2 : Nat) : Int) : Rat)
  have hcauchy := vkAlg_cauchy_root_bound hpvNe hM
  have hBge : CReal.ofRat (((M + 1 : Nat) : Int) : Rat) < B :=
    (vkAlg_ofRat_lt_iff _ _).mpr
      (by exact_mod_cast (show (M + 1 : Int) < (M + vCut.num.natAbs + 2 : Nat) by omega))
  have hrootsInB : ∀ r : CReal, vkAlgEvalPoly1Real pv r = 0 → -B < r ∧ r < B := by
    intro r hr0
    have ⟨h1, h2⟩ := hcauchy.2.2 r hr0
    exact ⟨by grind, by grind⟩
  have hvcLtB : -B < vkAlgRatToReal vCut ∧ vkAlgRatToReal vCut < B := by
    unfold vkAlgRatToReal
    have hdGe1 : (1 : CReal) ≤ CReal.ofRat (vCut.den : Rat) :=
      (CReal.ofRat_le_iff 1 _).mpr (by
        have := hvcV; unfold VkAlgRat.Valid at this
        exact_mod_cast (show (1 : Int) ≤ vCut.den by omega))
    have hdPos : (0 : CReal) < CReal.ofRat (vCut.den : Rat) := vkAlg_ofInt_pos hvcV
    have hdNe : CReal.ofRat (vCut.den : Rat) ≠ 0 := hdPos.2.symm
    have hnumB : -B < CReal.ofRat (vCut.num : Rat) ∧ CReal.ofRat (vCut.num : Rat) < B := by
      constructor
      · have h1 : -(((M + vCut.num.natAbs + 2 : Nat) : Int)) < vCut.num := by omega
        have h2 : CReal.ofRat ((-((M + vCut.num.natAbs + 2 : Nat) : Int) : Int) : Rat) <
            CReal.ofRat (vCut.num : Rat) := (vkAlg_ofRat_lt_iff _ _).mpr (by exact_mod_cast h1)
        rwa [vkAlg_ofInt_neg] at h2
      · exact (vkAlg_ofRat_lt_iff _ _).mpr
          (by exact_mod_cast (show vCut.num < (M + vCut.num.natAbs + 2 : Nat) by omega))
    have hBpos : (0 : CReal) < B := vkAlg_ofInt_pos (by omega)
    have hBd : B ≤ B * CReal.ofRat (vCut.den : Rat) := by
      have := CReal.mul_le_mul_of_nonneg_left hdGe1 hBpos.1; rwa [CReal.mul_one] at this
    have h1 := vkAlg_mul_lt_of_pos_right
      (by grind : -B * CReal.ofRat (vCut.den : Rat) < CReal.ofRat (vCut.num : Rat))
      (vkAlg_inv_pos hdPos)
    have h2 := vkAlg_mul_lt_of_pos_right
      (by grind : CReal.ofRat (vCut.num : Rat) < B * CReal.ofRat (vCut.den : Rat))
      (vkAlg_inv_pos hdPos)
    exact ⟨by grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hdNe],
      by grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hdNe]⟩
  unfold vkAlgFiberSideOk
  by_cases h0 : sideMode = 0
  · subst h0; simp only [↓reduceIte]
    obtain ⟨rs, _, hlen, hiff⟩ := (hBnd.1 rfl).2 hpvNe
    constructor
    · intro hc0 v hv0
      have ⟨hvL, _⟩ := hrootsInB v hv0
      rcases CReal.le_total v (vkAlgRatToReal vCut) with hle | hge
      · exfalso
        have hmem : v ∈ rs := (hiff v).mpr ⟨hvL, hle, hv0⟩
        have hnil : rs = [] := List.eq_nil_of_length_eq_zero (hlen.trans hc0)
        rw [hnil] at hmem; simp at hmem
      · refine ⟨hge, fun heq => ?_⟩
        have hmem : v ∈ rs := (hiff v).mpr ⟨hvL, heq ▸ CReal.le_refl _, hv0⟩
        have hnil : rs = [] := List.eq_nil_of_length_eq_zero (hlen.trans hc0)
        rw [hnil] at hmem; simp at hmem
    · intro hall
      rw [← hlen]
      cases hrs : rs with
      | nil => rfl
      | cons r _ =>
        have ⟨_, hle, hr0⟩ := (hiff r).mp (hrs ▸ List.mem_cons_self ..)
        exact absurd (hall r hr0) (fun hlt => (vkAlg_lt_iff _ _).mp hlt |>.2 hle)
  · simp only [h0, ↓reduceIte]
    by_cases h1 : sideMode = 1
    · subst h1; simp only [↓reduceIte]
      obtain ⟨cnt0, hR0, hcntEq, hcntNe⟩ := hBnd.2.1 rfl
      obtain ⟨rs, hpw, hlen, hiff⟩ := hR0.2 hpvNe
      by_cases hvc0 : vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) = 0
      · have hcnt := hcntEq hvc0
        have hvcMem : vkAlgRatToReal vCut ∈ rs :=
          (hiff _).mpr ⟨hvcLtB.1, CReal.le_refl _, hvc0⟩
        have hge1 : 1 ≤ rs.length := by
          cases rs with | nil => simp at hvcMem | cons _ _ => simp
        constructor
        · intro hc0 v hv0
          have ⟨hvL, _⟩ := hrootsInB v hv0
          rcases CReal.le_total (vkAlgRatToReal vCut) v with hle | hlt
          · exact hle
          · by_cases heq : v = vkAlgRatToReal vCut
            · exact heq ▸ CReal.le_refl _
            · exfalso
              have hvMem : v ∈ rs := (hiff v).mpr ⟨hvL, hlt, hv0⟩
              have hlen1 : rs.length = 1 := by omega
              cases rs with
              | nil => simp at hlen1
              | cons r0 tail =>
                cases tail with
                | nil =>
                  simp only [List.mem_singleton] at hvMem hvcMem
                  exact heq (hvMem.trans hvcMem.symm)
                | cons _ _ => simp at hlen1
        · intro hall
          have hlen1 : rs.length = 1 := by
            cases hrs : rs with
            | nil => rw [hrs] at hvcMem; simp at hvcMem
            | cons r0 tail =>
              cases tail with
              | nil => rfl
              | cons r1 tail2 =>
                exfalso
                have ⟨h01, _⟩ := List.pairwise_cons.mp (hrs ▸ hpw)
                have hlt01 : r0 < r1 := h01 r1 (List.mem_cons_self ..)
                have ⟨_, hle0, hr0⟩ := (hiff r0).mp (hrs ▸ List.mem_cons_self ..)
                have ⟨_, hle1, hr1⟩ :=
                  (hiff r1).mp (hrs ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hge0 := hall r0 hr0
                have hge1' := hall r1 hr1
                have heq0 : r0 = vkAlgRatToReal vCut := CReal.le_antisymm hle0 hge0
                have heq1 : r1 = vkAlgRatToReal vCut := CReal.le_antisymm hle1 hge1'
                rw [heq0, heq1] at hlt01; exact hlt01.2 rfl
          omega
      · have hcnt := hcntNe hvc0
        constructor
        · intro hc0 v hv0
          have ⟨hvL, _⟩ := hrootsInB v hv0
          rcases CReal.le_total (vkAlgRatToReal vCut) v with hle | hlt
          · exact hle
          · exfalso
            have hmem : v ∈ rs := (hiff v).mpr ⟨hvL, hlt, hv0⟩
            have hnil : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hnil] at hmem; simp at hmem
        · intro hall
          have hlen0 : rs.length = 0 := by
            cases hrs : rs with
            | nil => rfl
            | cons r0 _ =>
              exfalso
              have ⟨_, hle0, hr0⟩ := (hiff r0).mp (hrs ▸ List.mem_cons_self ..)
              have hge0 := hall r0 hr0
              exact hvc0 (CReal.le_antisymm hle0 hge0 ▸ hr0)
          omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : sideMode = 2
      · subst h2; simp only [↓reduceIte]
        obtain ⟨cnt0, hR0, hcntEq, hcntNe⟩ := hBnd.2.2.1 rfl
        obtain ⟨rs, _, hlen, hiff⟩ := hR0.2 hpvNe
        by_cases hvc0 : vkAlgEvalPoly1Real pv (vkAlgRatToReal vCut) = 0
        · have hcnt := hcntEq hvc0
          constructor
          · intro hc0; omega
          · intro hall; exact absurd (hall _ hvc0) (fun h => h.2 rfl)
        · have hcnt := hcntNe hvc0
          constructor
          · intro hc0 v hv0
            have ⟨_, hvR⟩ := hrootsInB v hv0
            rcases CReal.le_total v (vkAlgRatToReal vCut) with hle | hge
            · refine ⟨hle, fun heq => hvc0 (heq ▸ hv0)⟩
            · exfalso
              have hgt : vkAlgRatToReal vCut < v := ⟨hge, fun heq => hvc0 (heq.symm ▸ hv0)⟩
              have hmem : v ∈ rs := (hiff v).mpr ⟨hgt, hvR.1, hv0⟩
              have hnil : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
              rw [hnil] at hmem; simp at hmem
          · intro hall
            have hlen0 : rs.length = 0 := by
              cases hrs : rs with
              | nil => rfl
              | cons r0 _ =>
                exfalso
                have ⟨hgt0, _, hr0⟩ := (hiff r0).mp (hrs ▸ List.mem_cons_self ..)
                exact (vkAlg_lt_iff _ _).mp (hall r0 hr0) |>.2 hgt0.1
            omega
      · simp only [h2, ↓reduceIte]
        obtain ⟨rs, _, hlen, hiff⟩ := (hBnd.2.2.2 (by omega)).2 hpvNe
        constructor
        · intro hc0 v hv0
          have ⟨_, hvR⟩ := hrootsInB v hv0
          rcases CReal.le_total v (vkAlgRatToReal vCut) with hle | hge
          · exact hle
          · by_cases heq : v = vkAlgRatToReal vCut
            · exact heq ▸ CReal.le_refl _
            · exfalso
              have hmem : v ∈ rs := (hiff v).mpr ⟨⟨hge, Ne.symm heq⟩, hvR.1, hv0⟩
              have hnil : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
              rw [hnil] at hmem; simp at hmem
        · intro hall
          rw [← hlen]
          cases hrs : rs with
          | nil => rfl
          | cons r0 _ =>
            exfalso
            have ⟨hgt0, _, hr0⟩ := (hiff r0).mp (hrs ▸ List.mem_cons_self ..)
            exact (vkAlg_lt_iff _ _).mp hgt0 |>.2 (hall r0 hr0)

public theorem vkAlg_cert_curve_in_halfspace_b_zero {f : VkAlgPoly2} {a c : Int}
    {u0 u1 : CReal} (_hu : u0 < u1) (ha : a ≠ 0)
    (h0 : (0 : CReal) ≤ CReal.ofRat (a : Rat) * u0 + CReal.ofRat (c : Rat))
    (h1 : (0 : CReal) ≤ CReal.ofRat (a : Rat) * u1 + CReal.ofRat (c : Rat)) :
    vkAlgCurveInHalfspaceSound f a 0 c u0 u1 := by
  intro v _ _
  have hzero : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
  simp only [hzero, CReal.zero_mul, CReal.add_zero]
  by_cases hap : 0 < a
  · have haPos : (0 : CReal) < CReal.ofRat (a : Rat) := vkAlg_ofInt_pos hap
    refine ⟨fun u hu0 _ => ?_, fun u hu0 _ => ?_⟩
    · have hlt := vkAlg_mul_lt_of_pos_left hu0 haPos; grind
    · have hle := CReal.mul_le_mul_of_nonneg_left hu0 haPos.1; grind
  · have haNeg : a < 0 := by omega
    have haN : (0 : CReal) < -CReal.ofRat (a : Rat) := by
      rw [← vkAlg_ofInt_neg]; exact vkAlg_ofInt_pos (by omega)
    refine ⟨fun u _ hu1 => ?_, fun u _ hu1 => ?_⟩
    · have hlt := vkAlg_mul_lt_of_pos_left hu1 haN; grind
    · have hle := CReal.mul_le_mul_of_nonneg_left hu1 haN.1; grind

public theorem vkAlg_cert_curve_in_halfspace_b_ne_zero {f : VkAlgPoly2} {a b c : Int}
    {dv : Nat} {u0 u1 : CReal}
    (hu : u0 < u1) (hfLen : f.length ≤ dv + 1)
    (hresNe : ∀ u : CReal, u0 < u → u < u1 →
      vkAlgResultantReal f (vkAlgLinPoly2 a b c) dv 1 u ≠ (0 : CReal))
    (hmid : ∀ v : CReal, vkAlgEvalPoly2Real f ((u0 + u1) / (2 : CReal)) v = 0 →
      (0 : CReal) < CReal.ofRat (a : Rat) * ((u0 + u1) / (2 : CReal)) +
        CReal.ofRat (b : Rat) * v + CReal.ofRat (c : Rat))
    (hep0 : ∀ v : CReal, vkAlgEvalPoly2Real f u0 v = 0 →
      (0 : CReal) ≤ CReal.ofRat (a : Rat) * u0 + CReal.ofRat (b : Rat) * v + CReal.ofRat (c : Rat))
    (hep1 : ∀ v : CReal, vkAlgEvalPoly2Real f u1 v = 0 →
      (0 : CReal) ≤ CReal.ofRat (a : Rat) * u1 + CReal.ofRat (b : Rat) * v +
        CReal.ofRat (c : Rat)) :
    vkAlgCurveInHalfspaceSound f a b c u0 u1 := by
  intro v hbranch hlinIvt
  have h2ne : (2 : CReal) ≠ 0 := vkAlg_zero_lt_two.2.symm
  let uMid := (u0 + u1) / (2 : CReal)
  have hmidIn : u0 < uMid ∧ uMid < u1 := by
    refine ⟨?_, ?_⟩
    · have := vkAlg_mul_lt_of_pos_right (by grind : u0 * (2 : CReal) < u0 + u1)
        (vkAlg_inv_pos vkAlg_zero_lt_two)
      dsimp [uMid]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
    · have := vkAlg_mul_lt_of_pos_right (by grind : u0 + u1 < u1 * (2 : CReal))
        (vkAlg_inv_pos vkAlg_zero_lt_two)
      dsimp [uMid]; grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel h2ne]
  exact vkAlg_cert_curve_in_halfspace_sound hfLen hbranch hlinIvt hmidIn
    (hmid (v uMid) (hbranch uMid hmidIn.1.1 hmidIn.2.1))
    hresNe
    (hep0 (v u0) (hbranch u0 (CReal.le_refl _) hu.1))
    (hep1 (v u1) (hbranch u1 hu.1 (CReal.le_refl _)))

public theorem vkAlg_curves_disjoint_of_res_sturm {f g : VkAlgPoly2} {dv1 dv2 : Nat}
    {resP : List Int} {uL uR : CReal} {cnt0 : Nat}
    (hn : 0 < dv1 + dv2) (hfLen : f.length ≤ dv1 + 1) (hgLen : g.length ≤ dv2 + 1)
    (hresEq : ∀ u : CReal, vkAlgEvalPoly1Real resP u = vkAlgResultantReal f g dv1 dv2 u)
    (hresNe : vkAlgPoly1Norm resP ≠ [])
    (hsturm : vkAlgRealRootsIn resP uL uR cnt0)
    (hcnt0Eq : vkAlgEvalPoly1Real resP uR = 0 → cnt0 - 1 = 0)
    (hcnt0Ne : vkAlgEvalPoly1Real resP uR ≠ 0 → cnt0 = 0) :
    vkAlgCurvesDisjointOn f g uL uR := by
  obtain ⟨rs, hpw, hlen, hiff⟩ := hsturm.2 hresNe
  have hnoOpen : ∀ u : CReal, uL < u → u < uR → vkAlgResultantReal f g dv1 dv2 u ≠ 0 := by
    intro u huL huR hru0
    have hpu0 : vkAlgEvalPoly1Real resP u = 0 := by rw [hresEq u]; exact hru0
    have huMem : u ∈ rs := (hiff u).mpr ⟨huL, huR.1, hpu0⟩
    by_cases hR0 : vkAlgEvalPoly1Real resP uR = 0
    · have hsub0 := hcnt0Eq hR0
      have huRMem : uR ∈ rs := (hiff uR).mpr ⟨by grind, CReal.le_refl _, hR0⟩
      have hlenLe1 : rs.length ≤ 1 := by omega
      cases rs with
      | nil => simp at huMem
      | cons r0 tail =>
        cases tail with
        | nil =>
          simp only [List.mem_singleton] at huMem huRMem
          exact huR.2 (huMem.trans huRMem.symm)
        | cons _ _ => simp at hlenLe1
    · have hc0 := hcnt0Ne hR0
      have hnil : rs = [] := List.eq_nil_of_length_eq_zero (hlen.trans hc0)
      rw [hnil] at huMem; simp at huMem
  exact vkAlg_alg_curves_disjoint_sound hn hfLen hgLen hnoOpen

#assert_std3 vkAlgGridToPoly2_length
#assert_std3 vkAlgGridToPoly2_getD
#assert_std3 vkAlgGridToPoly2_extends
#assert_std3 vkAlgPoly2Eq_refl
#assert_std3 vkAlgPoly2Eq_symm
#assert_std3 vkAlgPoly2Eq_trans
#assert_std3 vkAlgPoly2Eq_evalReal
#assert_std3 vkAlgPoly2Eq_resultant
#assert_std3 vkAlgPoly2DerivU_getD
#assert_std3 vkAlgPoly2DerivV_getD
#assert_std3 vkAlgPoly2TrimV_length_eq
#assert_std3 vkAlgPoly2EvalURat_exact
#assert_std3 vkAlgPoly2EvalURat_den_one
#assert_std3 VkAlgBareissInv
#assert_std3 vkAlgBareissInv_init
#assert_std3 vkAlgBareissInv_zero_col
#assert_std3 vkAlgBareissInv_swap
#assert_std3 vkAlgBareissInv_step
#assert_std3 vkAlgBareissInv_finish
#assert_std3 vkAlgFact
#assert_std3 vkAlgFwdDiff
#assert_std3 vkAlgNewtonHorner
#assert_std3 vkAlg_newton_horner_len
#assert_std3 vkAlg_newton_horner_eval
#assert_std3 vkAlgDetPoly1Cols
#assert_std3 vkAlgDetPoly1
#assert_std3 vkAlgDetPoly1_evalReal
#assert_std3 vkAlgSylvesterPoly1
#assert_std3 vkAlgSylvesterPoly1_evalReal
#assert_std3 vkAlgSylvesterPoly1_deg_bound
#assert_std3 vkAlg_resultant_of_samples
#assert_std3 vkAlg_check_fiber_side_exact
#assert_std3 vkAlg_cert_curve_in_halfspace_b_zero
#assert_std3 vkAlg_cert_curve_in_halfspace_b_ne_zero
#assert_std3 vkAlg_curves_disjoint_of_res_sturm

end LeanQbe.T.Examples.BRep.Proofs
