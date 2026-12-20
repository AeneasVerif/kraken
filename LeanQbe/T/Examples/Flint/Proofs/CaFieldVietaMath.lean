/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath

/-!
# Complex Vieta & Multivariate Leading-Term Algebra (`Flint/Proofs/CaFieldVietaMath.lean`)

Pure algebra lemmas (Parts 1 & 2) factored out of `CaFieldVieta.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 0. Private Pure-Kernel `CComplex`, `Nat`, & `List` Micro-Kit -/

private theorem cc_add_zero (a : CComplex) : a + (0, 0) = a := CComplex.cAdd_zero a
private theorem cc_zero_add (a : CComplex) : (0, 0) + a = a := CComplex.zero_cAdd a
private theorem cc_mul_zero (a : CComplex) : a * (0, 0) = (0, 0) := CComplex.cMul_zero a
private theorem cc_zero_mul (a : CComplex) : (0, 0) * a = (0, 0) := CComplex.zero_cMul a
private theorem cc_mul_one (a : CComplex) : a * (1, 0) = a := CComplex.cMul_one a
private theorem cc_one_mul (a : CComplex) : (1, 0) * a = a := CComplex.one_cMul a
private theorem cc_add_comm (a b : CComplex) : a + b = b + a := CComplex.cAdd_comm a b
private theorem cc_add_assoc (a b c : CComplex) : a + b + c = a + (b + c) :=
  CComplex.cAdd_assoc a b c
private theorem cc_mul_comm (a b : CComplex) : a * b = b * a := CComplex.cMul_comm a b
private theorem cc_mul_assoc (a b c : CComplex) : a * b * c = a * (b * c) :=
  CComplex.cMul_assoc a b c
private theorem cc_mul_add (a b c : CComplex) : a * (b + c) = a * b + a * c :=
  CComplex.cMul_cAdd a b c
private theorem cc_add_mul (a b c : CComplex) : (a + b) * c = a * c + b * c :=
  CComplex.cAdd_cMul a b c
private theorem cc_mul_sub (a b c : CComplex) : a * (b - c) = a * b - a * c :=
  CComplex.cMul_cSub a b c
private theorem cc_sub_mul (a b c : CComplex) : (a - b) * c = a * c - b * c :=
  CComplex.cSub_cMul a b c
private theorem cc_sub_eq (a b : CComplex) : a - b = a + -b := CComplex.cSub_eq_cAdd_cNeg a b
private theorem cc_add_neg (a : CComplex) : a + -a = (0, 0) := CComplex.cAdd_cNeg a
private theorem cc_neg_zero : -((0, 0) : CComplex) = (0, 0) :=
  CComplex.ext CReal.neg_zero CReal.neg_zero
private theorem cc_neg_add (a b : CComplex) : -(a + b) = -a + -b :=
  CComplex.ext (CReal.neg_add a.1 b.1) (CReal.neg_add a.2 b.2)
private theorem cc_sub_zero (a : CComplex) : a - (0, 0) = a := by
  rw [cc_sub_eq, cc_neg_zero, cc_add_zero]
private theorem cc_sub_self (a : CComplex) : a - a = (0, 0) := by
  rw [cc_sub_eq, cc_add_neg]
private theorem cc_add_sub_cancel (a b : CComplex) : a + b - b = a := by
  rw [cc_sub_eq, cc_add_assoc, cc_add_neg, cc_add_zero]
private theorem cc_sub_add_cancel (a b : CComplex) : a - b + b = a := by
  rw [cc_sub_eq, cc_add_assoc, cc_add_comm (-b), cc_add_neg, cc_add_zero]
private theorem cc_zero_sub_of_add_zero {a b : CComplex} (h : (0, 0) = a + b) : a = (0, 0) - b := by
  have h1 := congrArg (· + -b) h
  rw [cc_zero_add, cc_add_assoc, cc_add_neg, cc_add_zero] at h1
  exact h1.symm.trans (by rw [cc_sub_eq, cc_zero_add])
private theorem cc_eq_of_sub_eq_zero {a b : CComplex} (h : a - b = (0, 0)) : a = b := by
  have h1 := congrArg (· + b) h
  rw [cc_sub_add_cancel, cc_zero_add] at h1
  exact h1
private theorem cc_mul_left_comm (a b c : CComplex) : a * (b * c) = b * (a * c) := by
  rw [← cc_mul_assoc, cc_mul_comm a b, cc_mul_assoc]
private theorem cc_mul_mul_mul_comm (a b c d : CComplex) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [cc_mul_assoc, cc_mul_left_comm b c d, ← cc_mul_assoc]
private theorem cc_mul4_swap (a b c d : CComplex) : a * b * (c * d) = c * a * (b * d) := by
  rw [cc_mul_mul_mul_comm, cc_mul_comm a c]
private theorem cc_mul_swap_tail (a b c : CComplex) : a * (b * c) = a * c * b := by
  rw [cc_mul_comm b c, ← cc_mul_assoc]
private theorem cc_sub_add_sub (a b c d : CComplex) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [cc_sub_eq, cc_sub_eq, cc_sub_eq, cc_neg_add, cc_add_assoc, cc_add_comm (-b),
    cc_add_assoc, cc_add_comm (-d), ← cc_add_assoc]
private theorem cc_divLin_step (c0 r z h qz : CComplex) :
    c0 + z * ((z - r) * qz + h) = (z - r) * (h + z * qz) + (c0 + r * h) := by
  have hz : z * h = (z - r) * h + r * h := by rw [← cc_add_mul, cc_sub_add_cancel]
  rw [cc_mul_add, cc_mul_add, cc_mul_left_comm z (z - r) qz, hz,
    cc_add_comm c0, cc_add_assoc ((z - r) * (z * qz)), cc_add_assoc ((z - r) * h),
    ← cc_add_assoc ((z - r) * (z * qz)), cc_add_comm ((z - r) * (z * qz)), cc_add_comm (r * h)]
private theorem cc_cAdd_zero_mul_one (x : CComplex) :
    CComplex.cAdd (0, 0) (CComplex.cMul x (1, 0)) = x := by
  rw [zero_cAdd_pair, cMul_one_pair]

private theorem evalQPolyC_cons_eq (c : Rat) (cs : FmpqPoly) (z : CComplex) :
    evalQPolyC (c :: cs) z = CComplex.ofRat c + z * evalQPolyC cs z := rfl
private theorem caComplexPow_zero_eq (z : CComplex) : caComplexPow z 0 = (1, 0) := rfl
private theorem caComplexPow_succ_eq (z : CComplex) (n : Nat) :
    caComplexPow z (n + 1) = caComplexPow z n * z := rfl
private theorem cSum_zero_eq (f : Nat → CComplex) : cSum f 0 = (0, 0) := rfl
private theorem cSum_succ_eq (f : Nat → CComplex) (n : Nat) :
    cSum f (n + 1) = cSum f n + f n := rfl
private theorem prodLinCoeff_zero_zero (y : Nat → CComplex) : prodLinCoeff y 0 0 = (1, 0) := rfl
private theorem prodLinCoeff_zero_succ (y : Nat → CComplex) (d : Nat) :
    prodLinCoeff y 0 (d + 1) = (0, 0) := rfl
private theorem prodLinCoeff_succ_zero (y : Nat → CComplex) (k : Nat) :
    prodLinCoeff y (k + 1) 0 = (1, 0) := rfl
private theorem prodLinCoeff_succ_succ (y : Nat → CComplex) (k d : Nat) :
    prodLinCoeff y (k + 1) (d + 1) = prodLinCoeff y k (d + 1) - y k * prodLinCoeff y k d := rfl
private theorem mpolyExpCmp_cons_cons (a : Nat) (as : List Nat) (b : Nat) (bs : List Nat) :
    mpolyExpCmp (a :: as) (b :: bs) =
      if a < b then .lt else if b < a then .gt else mpolyExpCmp as bs := rfl
private theorem evalMonomialCAux_nil_eq (v : Nat → CComplex) (i : Nat) :
    evalMonomialCAux v i [] = (1, 0) := rfl
private theorem evalMonomialCAux_cons_mul (v : Nat → CComplex) (i e : Nat) (es : List Nat) :
    evalMonomialCAux v i (e :: es) = caComplexPow (v i) e * evalMonomialCAux v (i + 1) es := rfl
private theorem polyLastD_cons2 {α : Type} (a b : α) (bs : List α) (d : α) :
    polyLastD (a :: b :: bs) d = polyLastD (b :: bs) d := rfl

private theorem caComplexPow_one (k : Nat) : caComplexPow (1, 0) k = (1, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [caComplexPow_succ_eq, ih, cc_mul_one]
private theorem caComplexPow_zero_succ (k : Nat) : caComplexPow (0, 0) (k + 1) = (0, 0) :=
  CComplex.cMul_zero _
private theorem caComplexPow_add_mul (z : CComplex) (m n : Nat) :
    caComplexPow z (m + n) = caComplexPow z m * caComplexPow z n := caComplexPow_add z m n
private theorem caComplexPow_mul_base' (z w : CComplex) (n : Nat) :
    caComplexPow (z * w) n = caComplexPow z n * caComplexPow w n := caComplexPow_mul_base z w n

private theorem cSum_shift (f : Nat → CComplex) (k : Nat) :
    cSum f (k + 1) = f 0 + cSum (fun j => f (j + 1)) k := by
  induction k with
  | zero => rw [cSum_succ_eq, cSum_zero_eq, cSum_zero_eq, cc_zero_add, cc_add_zero]
  | succ t ih => rw [cSum_succ_eq, ih, cSum_succ_eq, cc_add_assoc]
private theorem cSum_sub (f1 f2 : Nat → CComplex) (m : Nat) :
    cSum (fun i => f1 i - f2 i) m = cSum f1 m - cSum f2 m := by
  induction m with
  | zero => exact (cc_sub_self (0, 0)).symm
  | succ m ih => rw [cSum_succ_eq, cSum_succ_eq, cSum_succ_eq, ih, cc_sub_add_sub]
private theorem cSum_cut_zero (f : Nat → CComplex) (c M : Nat)
    (h0 : ∀ j, c ≤ j → j < M → f j = (0, 0)) :
    ∀ m, c ≤ m → m ≤ M → cSum f m = cSum f c := by
  intro m; induction m with
  | zero => intro hm _; exact congrArg (cSum f) (Nat.eq_zero_of_le_zero hm).symm
  | succ m' ih =>
    intro hm hmM
    by_cases hEq : m' + 1 = c
    · rw [hEq]
    · have hm' : c ≤ m' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm (Ne.symm hEq))
      have hm'M : m' < M := Nat.lt_of_succ_le hmM
      rw [cSum_succ_eq, ih hm' (Nat.le_of_lt hm'M), h0 m' hm' hm'M, cc_add_zero]

private theorem foldl_cAdd_shift {α : Type} (f : α → CComplex) (xs : List α) :
    ∀ init : CComplex,
      xs.foldl (fun acc a => CComplex.cAdd acc (f a)) init =
      CComplex.cAdd init (xs.foldl (fun acc a => CComplex.cAdd acc (f a)) (0, 0)) := by
  induction xs with
  | nil => intro init; exact (cAdd_zero_pair init).symm
  | cons a rest ih =>
    intro init
    rw [List.foldl_cons, List.foldl_cons, ih, ih (CComplex.cAdd (0, 0) (f a)),
      zero_cAdd_pair, CComplex.cAdd_assoc]
private theorem foldl_cAdd_cons {α : Type} (f : α → CComplex) (a : α) (xs : List α) :
    (a :: xs).foldl (fun acc x => CComplex.cAdd acc (f x)) (0, 0) =
    CComplex.cAdd (f a) (xs.foldl (fun acc x => CComplex.cAdd acc (f x)) (0, 0)) := by
  rw [List.foldl_cons, zero_cAdd_pair]
  exact foldl_cAdd_shift f xs (f a)

private theorem foldl_max_succ_aux {α : Type} (f : α → Nat) (xs : List α) :
    ∀ acc : Nat,
      acc ≤ xs.foldl (fun a x => max a (f x + 1)) acc ∧
      ∀ x ∈ xs, f x < xs.foldl (fun a x => max a (f x + 1)) acc := by
  induction xs with
  | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons u us ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨hle, hmem⟩ := ih (max acc (f u + 1))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hle, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | hm
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) hle)
    · exact hmem t hm
private theorem foldl_max_succ_lt {α : Type} (f : α → Nat) (xs : List α) :
    ∀ x ∈ xs, f x < xs.foldl (fun a x => max a (f x + 1)) 0 :=
  (foldl_max_succ_aux f xs 0).2

private theorem foldl_nat_add_shift (es : List Nat) :
    ∀ acc : Nat, es.foldl (· + ·) acc = acc + es.foldl (· + ·) 0 := by
  induction es with
  | nil => intro acc; exact (Nat.add_zero acc).symm
  | cons e rest ih =>
    intro acc
    rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, ih (acc + e), ih e, Nat.add_assoc]
private theorem list_getD_le_foldl_add (e : List Nat) :
    ∀ idx : Nat, idx < e.length → e.getD idx 0 ≤ e.foldl (· + ·) 0 := by
  induction e with
  | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons a as ih =>
    intro idx hi
    rw [List.foldl_cons, Nat.zero_add, foldl_nat_add_shift as a]
    cases idx with
    | zero => exact Nat.le_add_right a _
    | succ idx' =>
      exact Nat.le_trans (ih idx' (Nat.lt_of_succ_lt_succ hi)) (Nat.le_add_left _ a)
private theorem list_getD_pair_le_foldl_add (xs : List Nat) :
    ∀ i j : Nat, i < xs.length → j < xs.length → i ≠ j →
      xs.getD i 0 + xs.getD j 0 ≤ xs.foldl (· + ·) 0 := by
  induction xs with
  | nil => intro _ _ hi _ _; exact absurd hi (Nat.not_lt_zero _)
  | cons a as ih =>
    intro i j hi hj hne
    rw [List.foldl_cons, Nat.zero_add, foldl_nat_add_shift as a]
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        exact Nat.add_le_add_left (list_getD_le_foldl_add as j' (Nat.lt_of_succ_lt_succ hj)) a
    | succ i' =>
      cases j with
      | zero =>
        rw [Nat.add_comm]
        exact Nat.add_le_add_left (list_getD_le_foldl_add as i' (Nat.lt_of_succ_lt_succ hi)) a
      | succ j' =>
        exact Nat.le_trans
          (ih i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (fun h => hne (congrArg Nat.succ h)))
          (Nat.le_add_left _ a)

private theorem getD_map_range {α : Type} (f : Nat → α) (n i : Nat) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
private theorem length_map_range {α : Type} (f : Nat → α) (n : Nat) :
    ((List.range n).map f).length = n := by
  rw [List.length_map, List.length_range]
private theorem nat_sub_eq_succ {i k : Nat} (h : i + 1 ≤ k) : k - i = (k - (i + 1)) + 1 :=
  (Nat.succ_sub_succ k i).symm.trans (Nat.sub_add_comm (m := 1) h)
private theorem ite_true_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›
private theorem int_eq_of_cComplex_ofRat {a b : Int}
    (h : CComplex.ofRat (a : Rat) = CComplex.ofRat (b : Rat)) : a = b := by
  have h1 : (a : Rat) = (b : Rat) := CReal.ofRat_inj.mp (congrArg Prod.fst h)
  have h2 := congrArg Rat.num h1
  rwa [Rat.num_intCast, Rat.num_intCast] at h2

private theorem evalMonomialCAux_split_idx (w : Nat → CComplex) (idx : Nat) (x : CComplex)
    (es : List Nat) :
    ∀ i : Nat,
      evalMonomialCAux (fun j => if j = idx then x else w j) i es =
      evalMonomialCAux (fun j => if j = idx then (1, 0) else w j) i es *
        (if i ≤ idx ∧ idx < i + es.length
         then caComplexPow x (es.getD (idx - i) 0) else (1, 0)) := by
  induction es with
  | nil =>
    intro i
    rw [evalMonomialCAux_nil_eq, evalMonomialCAux_nil_eq, List.length_nil, Nat.add_zero]
    have hnot : ¬(i ≤ idx ∧ idx < i) := fun ⟨h1, h2⟩ => Nat.not_lt_of_ge h1 h2
    simp only [hnot, ↓reduceIte]; exact (cc_mul_one _).symm
  | cons e0 rest ih =>
    intro i
    rw [evalMonomialCAux_cons_mul, evalMonomialCAux_cons_mul, List.length_cons, ih (i + 1)]
    by_cases hie : i = idx
    · subst hie
      have hc1 : i ≤ i ∧ i < i + (rest.length + 1) :=
        ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      have hc2 : ¬(i + 1 ≤ i ∧ i < i + 1 + rest.length) :=
        fun ⟨h1, _⟩ => Nat.not_lt_of_ge h1 (Nat.lt_succ_self i)
      simp only [hc1, hc2, and_self, ↓reduceIte, Nat.sub_self, List.getD_cons_zero,
        caComplexPow_one]
      rw [cc_mul_one, cc_one_mul, cc_mul_comm]
    · simp only [hie, ↓reduceIte]
      by_cases hlt' : i + 1 ≤ idx ∧ idx < i + 1 + rest.length
      · have hc1 : i ≤ idx ∧ idx < i + (rest.length + 1) :=
          ⟨Nat.le_of_succ_le hlt'.1,
            by have h := hlt'.2; rwa [Nat.add_assoc, Nat.add_comm 1] at h⟩
        have hsub : idx - i = (idx - (i + 1)) + 1 := nat_sub_eq_succ hlt'.1
        simp only [hlt', hc1, hsub, List.getD_cons_succ, and_self, ↓reduceIte]
        exact (cc_mul_assoc _ _ _).symm
      · have hc1 : ¬(i ≤ idx ∧ idx < i + (rest.length + 1)) := fun ⟨h1, h2⟩ =>
          hlt' ⟨Nat.lt_of_le_of_ne h1 hie, by rwa [Nat.add_assoc, Nat.add_comm 1]⟩
        simp only [hlt', hc1, ↓reduceIte]
        exact (cc_mul_assoc _ _ _).symm

private theorem evalMonomialCAux_single_zero (k : Nat) (x : CComplex) (es : List Nat) :
    ∀ i : Nat,
      evalMonomialCAux (fun l => if l = k then x else (0, 0)) i es =
      (if ∀ j, j < es.length → i + j ≠ k → es.getD j 0 = 0 then (1, 0) else (0, 0)) *
        (if i ≤ k ∧ k < i + es.length
         then caComplexPow x (es.getD (k - i) 0) else (1, 0)) := by
  induction es with
  | nil =>
    intro i
    rw [evalMonomialCAux_nil_eq, List.length_nil, Nat.add_zero]
    have h2 : ¬(i ≤ k ∧ k < i) := fun ⟨h1, h2⟩ => Nat.not_lt_of_ge h1 h2
    have h1 : ∀ j, j < 0 → i + j ≠ k → [].getD j 0 = 0 :=
      fun _ h => absurd h (Nat.not_lt_zero _)
    simp only [h2, ↓reduceIte]
    rw [ite_true_of h1]; exact (cc_mul_one _).symm
  | cons e0 rest ih =>
    intro i
    rw [evalMonomialCAux_cons_mul, List.length_cons, ih (i + 1)]
    by_cases hik : i = k
    · subst hik
      have hc1 : i ≤ i ∧ i < i + (rest.length + 1) :=
        ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      have hc2 : ¬(i + 1 ≤ i ∧ i < i + 1 + rest.length) :=
        fun ⟨h1, _⟩ => Nat.not_lt_of_ge h1 (Nat.lt_succ_self i)
      simp only [hc1, hc2, and_self, ↓reduceIte, Nat.sub_self, List.getD_cons_zero]
      have hiff : (∀ j, j < rest.length + 1 → i + j ≠ i → (e0 :: rest).getD j 0 = 0) ↔
          (∀ j, j < rest.length → i + 1 + j ≠ i → rest.getD j 0 = 0) := by
        constructor
        · intro h j hj _
          exact h (j + 1) (Nat.succ_lt_succ hj)
            (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos j)))
        · intro h j hj hne
          cases j with
          | zero => exact absurd (Nat.add_zero i) hne
          | succ j' =>
            exact h j' (Nat.lt_of_succ_lt_succ hj) (by rwa [Nat.add_assoc, Nat.add_comm 1])
      simp only [hiff, cc_mul_one]; exact cc_mul_comm _ _
    · simp only [hik, ↓reduceIte]
      cases e0 with
      | zero =>
        rw [caComplexPow_zero_eq]
        have hiff : (∀ j, j < rest.length + 1 → i + j ≠ k → (0 :: rest).getD j 0 = 0) ↔
            (∀ j, j < rest.length → i + 1 + j ≠ k → rest.getD j 0 = 0) := by
          constructor
          · intro h j hj hne
            exact h (j + 1) (Nat.succ_lt_succ hj)
              (by rwa [Nat.add_assoc, Nat.add_comm 1] at hne)
          · intro h j hj hne
            cases j with
            | zero => rfl
            | succ j' =>
              exact h j' (Nat.lt_of_succ_lt_succ hj) (by rwa [Nat.add_assoc, Nat.add_comm 1])
        by_cases hlt' : i + 1 ≤ k ∧ k < i + 1 + rest.length
        · have hc1 : i ≤ k ∧ k < i + (rest.length + 1) :=
            ⟨Nat.le_of_succ_le hlt'.1,
              by have h := hlt'.2; rwa [Nat.add_assoc, Nat.add_comm 1] at h⟩
          have hsub : k - i = (k - (i + 1)) + 1 := nat_sub_eq_succ hlt'.1
          simp only [hlt', hc1, hsub, List.getD_cons_succ, and_self, ↓reduceIte, hiff]
          exact cc_one_mul _
        · have hc1 : ¬(i ≤ k ∧ k < i + (rest.length + 1)) := fun ⟨h1, h2⟩ =>
            hlt' ⟨Nat.lt_of_le_of_ne h1 hik, by rwa [Nat.add_assoc, Nat.add_comm 1]⟩
          simp only [hlt', hc1, ↓reduceIte, hiff]
          exact cc_one_mul _
      | succ e0' =>
        have hnot :
          ¬(∀ j, j < rest.length + 1 → i + j ≠ k → ((e0' + 1) :: rest).getD j 0 = 0) := by
          intro h; have := h 0 (Nat.succ_pos _) (by rwa [Nat.add_zero]); cases this
        simp only [caComplexPow_zero_succ, hnot, ↓reduceIte, cc_zero_mul]

private theorem exp_eq_unitK_aux (n k : Nat) (hk : k < n) (e : List Nat) (he : e.length = n)
    (hsum : e.foldl (· + ·) 0 ≤ k + 1) (hek : e.getD k 0 = k + 1) :
    e = (List.range n).map (fun i => if i = k then k + 1 else 0) := by
  apply List.ext_getElem (he.trans (length_map_range _ n).symm)
  intro i hi1 hi2
  have hgi : e[i]'hi1 = e.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
  have hgu : ((List.range n).map (fun i => if i = k then k + 1 else 0))[i]'hi2 =
      ((List.range n).map (fun i => if i = k then k + 1 else 0)).getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [hgi, hgu, getD_map_range _ n i 0 (he ▸ hi1)]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]; exact hek
  · simp only [hik, ↓reduceIte]
    have hp := list_getD_pair_le_foldl_add e i k hi1 (he ▸ hk) hik
    rw [hek] at hp
    have hle : e.getD i 0 + (k + 1) ≤ 0 + (k + 1) := by
      rw [Nat.zero_add]; exact Nat.le_trans hp hsum
    exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right hle)

public section

/-! ## 1. Complex Vieta & Multivariate Leading-Term Identity Lemmas -/

/-- Horner evaluation of a complex polynomial `cs` (low-to-high degree). -/
def evalCPolyV : List CComplex → CComplex → CComplex
  | [], _ => (0, 0)
  | c :: cs, z => c + z * evalCPolyV cs z

theorem evalCPolyV_ofQPoly (P : FmpqPoly) (z : CComplex) :
    evalCPolyV (P.map CComplex.ofRat) z = evalQPolyC P z := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, evalQPolyC_cons_eq]
    change CComplex.ofRat c + z * evalCPolyV (cs.map CComplex.ofRat) z = _
    rw [ih]

/-- Synthetic division of `cs` by `(X - r)`. -/
def divLinC : List CComplex → CComplex → List CComplex
  | [], _ => []
  | [_], _ => []
  | _ :: c1 :: cs, r =>
    let q := divLinC (c1 :: cs) r
    (c1 + r * q.headD (0, 0)) :: q

end

private theorem evalCPolyV_nil_eq (z : CComplex) : evalCPolyV [] z = (0, 0) := rfl
private theorem evalCPolyV_cons_eq (c : CComplex) (cs : List CComplex) (z : CComplex) :
    evalCPolyV (c :: cs) z = c + z * evalCPolyV cs z := rfl
private theorem divLinC_nil_eq (r : CComplex) : divLinC [] r = [] := rfl
private theorem divLinC_single_eq (c r : CComplex) : divLinC [c] r = [] := rfl
private theorem divLinC_cons2_eq (c0 c1 : CComplex) (cs : List CComplex) (r : CComplex) :
    divLinC (c0 :: c1 :: cs) r =
      (c1 + r * (divLinC (c1 :: cs) r).headD (0, 0)) :: divLinC (c1 :: cs) r := rfl

public section

theorem divLinC_length (cs : List CComplex) (r : CComplex) :
    (divLinC cs r).length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons c0 tail ih =>
    cases tail with
    | nil => rfl
    | cons c1 rest =>
      rw [divLinC_cons2_eq, List.length_cons, ih, List.length_cons, List.length_cons,
        Nat.add_sub_cancel, List.length_cons, Nat.add_sub_cancel]

theorem divLinC_last (cs : List CComplex) (r : CComplex) (h : 2 ≤ cs.length) :
    (divLinC cs r).getD (cs.length - 2) (0, 0) = cs.getD (cs.length - 1) (0, 0) := by
  induction cs with
  | nil => exact absurd h (by decide)
  | cons c0 tail ih =>
    cases tail with
    | nil => rw [List.length_singleton] at h; exact absurd h (by decide)
    | cons c1 tail2 =>
      cases tail2 with
      | nil =>
        rw [divLinC_cons2_eq, divLinC_single_eq, List.headD_nil, cc_mul_zero, cc_add_zero]; rfl
      | cons c2 rest =>
        have hih := ih (Nat.le_add_left 2 rest.length)
        simp only [List.length_cons] at hih ⊢
        rw [Nat.add_sub_cancel rest.length 2, Nat.add_sub_cancel (rest.length + 1) 1] at hih
        rw [Nat.add_sub_cancel (rest.length + 1) 2,
          Nat.add_sub_cancel (rest.length + 2) 1, divLinC_cons2_eq]
        exact hih

theorem divLinC_head_rem (cs : List CComplex) (r : CComplex) :
    ∀ (c0 : CComplex),
      evalCPolyV (c0 :: cs) r = c0 + r * (divLinC (c0 :: cs) r).headD (0, 0) := by
  induction cs with
  | nil => intro c0; rfl
  | cons c1 rest ih =>
    intro c0
    rw [evalCPolyV_cons_eq, ih c1, divLinC_cons2_eq, List.headD_cons]

theorem divLinC_eval (cs : List CComplex) (r z : CComplex) :
    evalCPolyV cs z = (z - r) * evalCPolyV (divLinC cs r) z + evalCPolyV cs r := by
  induction cs with
  | nil =>
    rw [evalCPolyV_nil_eq, divLinC_nil_eq, evalCPolyV_nil_eq, evalCPolyV_nil_eq,
      cc_mul_zero, cc_add_zero]
  | cons c0 tail ih =>
    cases tail with
    | nil =>
      rw [evalCPolyV_cons_eq, evalCPolyV_nil_eq, divLinC_single_eq, evalCPolyV_nil_eq,
        evalCPolyV_cons_eq, evalCPolyV_nil_eq, cc_mul_zero, cc_mul_zero, cc_mul_zero,
        cc_add_zero]
      exact (cc_zero_add c0).symm
    | cons c1 rest =>
      have hhd := divLinC_head_rem rest r c1
      rw [evalCPolyV_cons_eq c0 (c1 :: rest) z, ih, evalCPolyV_cons_eq c0 (c1 :: rest) r, hhd,
        divLinC_cons2_eq, evalCPolyV_cons_eq]
      exact cc_divLin_step c0 r z _ _

/-- Reconstruct `cs` from `q = divLinC cs r` when `evalCPolyV cs r = 0`:
`cs[i] = q[i - 1] - r * q[i]` (with out-of-range = 0). -/
theorem divLinC_coeff (cs : List CComplex) (r : CComplex) (h0 : evalCPolyV cs r = (0, 0)) :
    ∀ i, i < cs.length →
      cs.getD i (0, 0) =
        (if i = 0 then (0, 0) else (divLinC cs r).getD (i - 1) (0, 0)) -
        r * (divLinC cs r).getD i (0, 0) := by
  cases cs with
  | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons c0 tail =>
    cases tail with
    | nil =>
      intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst hi0
      rw [evalCPolyV_cons_eq, evalCPolyV_nil_eq, cc_mul_zero, cc_add_zero] at h0
      rw [divLinC_single_eq, List.getD_cons_zero, List.getD_nil, ite_true_of rfl,
        cc_mul_zero, cc_sub_zero]
      exact h0
    | cons c1 rest =>
      intro i hi
      cases i with
      | zero =>
        have hhd := divLinC_head_rem (c1 :: rest) r c0
        rw [h0, divLinC_cons2_eq, List.headD_cons] at hhd
        rw [divLinC_cons2_eq, List.getD_cons_zero, List.getD_cons_zero, ite_true_of rfl]
        exact cc_zero_sub_of_add_zero hhd
      | succ i' =>
        cases i' with
        | zero =>
          rw [divLinC_cons2_eq, List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_succ,
            Nat.add_sub_cancel]
          simp only [Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_zero]
          cases divLinC (c1 :: rest) r with
          | nil => exact (cc_add_sub_cancel _ _).symm
          | cons q0 qs => exact (cc_add_sub_cancel _ _).symm
        | succ i'' =>
          have hrec := divLinC_coeff_tail (c1 :: rest) r (i'' + 1)
            (Nat.succ_le_succ (Nat.zero_le _)) (Nat.lt_of_succ_lt_succ hi)
          rw [divLinC_cons2_eq, List.getD_cons_succ, List.getD_cons_succ]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ]
          exact hrec
where
  divLinC_coeff_tail : ∀ (xs : List CComplex) (r : CComplex) (k : Nat),
      1 ≤ k → k < xs.length →
      xs.getD k (0, 0) = (divLinC xs r).getD (k - 1) (0, 0) - r * (divLinC xs r).getD k (0, 0) := by
    intro xs r
    induction xs with
    | nil => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
    | cons c0 tail ih =>
      cases tail with
      | nil => intro _ h1 hk; exact absurd hk (Nat.not_lt_of_ge h1)
      | cons c1 rest =>
        intro k h1 hk
        cases k with
        | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
        | succ k' =>
          cases k' with
          | zero =>
            rw [divLinC_cons2_eq, List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_succ]
            cases divLinC (c1 :: rest) r with
            | nil => exact (cc_add_sub_cancel _ _).symm
            | cons q0 qs => exact (cc_add_sub_cancel _ _).symm
          | succ k'' =>
            have hih := ih (k'' + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.lt_of_succ_lt_succ hk)
            rw [divLinC_cons2_eq, List.getD_cons_succ, List.getD_cons_succ, Nat.add_sub_cancel,
              List.getD_cons_succ]
            exact hih

/-- A complex polynomial of length `≤ n` vanishing at `n` consecutive integers `s, s+1, ..., s+n-1`
has all coefficients equal to `0`. -/
theorem evalCPolyV_zero_of_consec :
    ∀ (n s : Nat) (cs : List CComplex), cs.length ≤ n →
      (∀ k, k < n → evalCPolyV cs (CComplex.ofRat ((s + k : Nat) : Rat)) = (0, 0)) →
      ∀ i, i < cs.length → cs.getD i (0, 0) = (0, 0) := by
  intro n
  induction n with
  | zero => intro _ cs hle _ i hi; exact absurd (Nat.lt_of_lt_of_le hi hle) (Nat.not_lt_zero _)
  | succ n ih =>
    intro s cs hle hall
    have h0 : evalCPolyV cs (CComplex.ofRat (s : Rat)) = (0, 0) := by
      have h := hall 0 (Nat.succ_pos n)
      rwa [Nat.add_zero] at h
    have hq0 : ∀ i, i < (divLinC cs (CComplex.ofRat (s : Rat))).length →
        (divLinC cs (CComplex.ofRat (s : Rat))).getD i (0, 0) = (0, 0) := by
      apply ih (s + 1) _ (by rw [divLinC_length]; exact Nat.sub_le_of_le_add hle)
      intro k hk
      have hk1 := hall (k + 1) (Nat.succ_lt_succ hk)
      have hev := divLinC_eval cs (CComplex.ofRat (s : Rat))
        (CComplex.ofRat ((s + (k + 1) : Nat) : Rat))
      rw [h0, hk1, cc_add_zero] at hev
      have hne : CComplex.ofRat ((s + (k + 1) : Nat) : Rat) - CComplex.ofRat (s : Rat) ≠ (0, 0) :=
        by
        intro heq
        have h1 : CComplex.ofRat ((s + (k + 1) : Nat) : Rat) = CComplex.ofRat (s : Rat) :=
          cc_eq_of_sub_eq_zero heq
        have h2 : ((s + (k + 1) : Nat) : Rat) = (s : Rat) :=
          CReal.ofRat_inj.mp (congrArg Prod.fst h1)
        have h3 : s + (k + 1) = s := by
          have := congrArg Rat.num h2
          rw [Rat.num_natCast, Rat.num_natCast] at this
          exact Int.ofNat.inj this
        exact Nat.succ_ne_zero k (Nat.add_left_cancel (h3.trans (Nat.add_zero s).symm))
      rcases CComplex.cMul_eq_zero_iff.mp hev.symm with hz | hz
      · exact absurd hz hne
      · rwa [show s + 1 + k = s + (k + 1) by rw [Nat.add_assoc, Nat.add_comm 1 k]]
    intro i hi
    rw [divLinC_coeff cs (CComplex.ofRat (s : Rat)) h0 i hi]
    have hq_all : ∀ j, (divLinC cs (CComplex.ofRat (s : Rat))).getD j (0, 0) = (0, 0) := fun j => by
      by_cases hj : j < (divLinC cs (CComplex.ofRat (s : Rat))).length
      · exact hq0 j hj
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hj)]; rfl
    rw [hq_all i, cc_mul_zero, cc_sub_zero]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
    · simp only [hi0, ↓reduceIte, hq_all (i - 1)]

theorem evalCPolyV_eq_zero_of_forall (cs : List CComplex)
    (hall : ∀ z : CComplex, evalCPolyV cs z = (0, 0)) :
    ∀ i, i < cs.length → cs.getD i (0, 0) = (0, 0) :=
  evalCPolyV_zero_of_consec cs.length 0 cs (Nat.le_refl _) (fun _ _ => hall _)

theorem evalCPolyV_eq_cSum (cs : List CComplex) (z : CComplex) :
    evalCPolyV cs z = cSum (fun i => cs.getD i (0, 0) * caComplexPow z i) cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [evalCPolyV_cons_eq, List.length_cons, ih, cSum_shift, List.getD_cons_zero,
      caComplexPow_zero_eq, cSum_mul_left, cc_mul_one]
    congr 1
    apply cSum_congr; intro j _
    rw [List.getD_cons_succ, caComplexPow_succ_eq, cc_mul_comm z, cc_mul_assoc]

/-- **Complex Vieta Theorem**: for any monic complex polynomial `cs` of degree `n` (`cs.length = n +
1`,
`cs[n] = 1`) vanishing at `n` distinct complex roots `rs[0..n-1]`,
`cs[n - d] = prodLinCoeff (fun i => rs.getD i (0, 0)) n d` for all `d ≤ n`. -/
theorem vieta_prodLinCoeffC :
    ∀ (n : Nat) (rs : List CComplex) (cs : List CComplex),
      rs.length = n → cs.length = n + 1 → cs.getD n (0, 0) = (1, 0) →
      (∀ i, i < n → evalCPolyV cs (rs.getD i (0, 0)) = (0, 0)) →
      (∀ i j, i < j → j < n → rs.getD i (0, 0) ≠ rs.getD j (0, 0)) →
      ∀ d, d ≤ n → cs.getD (n - d) (0, 0) = prodLinCoeff (fun i => rs.getD i (0, 0)) n d := by
  intro n
  induction n with
  | zero =>
    intro rs cs _ _ hmon _ _ d hd
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0; exact hmon
  | succ n ih =>
    intro rs cs hrs hcs hmon hroots hdist d hd
    have hrn : evalCPolyV cs (rs.getD n (0, 0)) = (0, 0) := hroots n (Nat.lt_succ_self n)
    let q := divLinC cs (rs.getD n (0, 0))
    have hqLen : q.length = n + 1 := by
      rw [divLinC_length, hcs, Nat.add_sub_cancel]
    have hqMon : q.getD n (0, 0) = (1, 0) := by
      have h := divLinC_last cs (rs.getD n (0, 0)) (hcs ▸ Nat.le_add_left 2 n)
      rw [hcs, Nat.add_sub_cancel n 2, Nat.add_sub_cancel (n + 1) 1] at h
      exact h.trans hmon
    have hqRoots : ∀ i, i < n → evalCPolyV q (rs.getD i (0, 0)) = (0, 0) := by
      intro i hi
      have hev := divLinC_eval cs (rs.getD n (0, 0)) (rs.getD i (0, 0))
      rw [hroots i (Nat.lt_succ_of_lt hi), hrn, cc_add_zero] at hev
      have hne : rs.getD i (0, 0) - rs.getD n (0, 0) ≠ (0, 0) := fun heq =>
        hdist i n hi (Nat.lt_succ_self n) (cc_eq_of_sub_eq_zero heq)
      rcases CComplex.cMul_eq_zero_iff.mp hev.symm with hz | hz
      · exact absurd hz hne
      · exact hz
    have htakeGetD : ∀ i, i < n → (rs.take n).getD i (0, 0) = rs.getD i (0, 0) := fun i hi => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    have hqEq : ∀ d', d' ≤ n → q.getD (n - d') (0, 0) =
        prodLinCoeff (fun i => (rs.take n).getD i (0, 0)) n d' :=
      ih (rs.take n) q (by rw [List.length_take, hrs]; exact Nat.min_eq_left (Nat.le_succ n))
        hqLen hqMon
        (fun i hi => by rw [htakeGetD i hi]; exact hqRoots i hi)
        (fun i j hij hj => by
          rw [htakeGetD i (Nat.lt_trans hij hj), htakeGetD j hj]
          exact hdist i j hij (Nat.lt_succ_of_lt hj))
    have hprodTake : ∀ k d', k ≤ n →
        prodLinCoeff (fun i => (rs.take n).getD i (0, 0)) k d' =
        prodLinCoeff (fun i => rs.getD i (0, 0)) k d' := by
      intro k
      induction k with
      | zero => intro d' _; cases d' <;> rfl
      | succ k' ihk =>
        intro d' hk
        cases d' with
        | zero => rfl
        | succ d'' =>
          rw [prodLinCoeff_succ_succ, prodLinCoeff_succ_succ,
            ihk (d'' + 1) (Nat.le_of_succ_le hk), ihk d'' (Nat.le_of_succ_le hk),
            htakeGetD k' (Nat.lt_of_succ_le hk)]
    have hcoeff := divLinC_coeff cs (rs.getD n (0, 0)) hrn (n + 1 - d)
      (hcs ▸ Nat.lt_succ_of_le (Nat.sub_le (n + 1) d))
    cases d with
    | zero =>
      rw [Nat.sub_zero, prodLinCoeff_succ_zero]; exact hmon
    | succ d' =>
      rw [prodLinCoeff_succ_succ]
      have h1 : n + 1 - (d' + 1) = n - d' := Nat.succ_sub_succ n d'
      rw [h1] at hcoeff ⊢
      rw [hcoeff]
      have hd' : d' ≤ n := Nat.le_of_succ_le_succ hd
      by_cases hdn : d' = n
      · subst hdn
        rw [Nat.sub_self, ite_true_of rfl]
        have hq0 := hqEq d' (Nat.le_refl d')
        rw [Nat.sub_self, hprodTake d' d' (Nat.le_refl d')] at hq0
        have hgt :=
          prodLinCoeff_eq_zero_of_gt (fun i => rs.getD i (0, 0)) d' (d' + 1) (Nat.lt_succ_self d')
        rw [hq0, hgt]
      · have hdlt : d' < n := Nat.lt_of_le_of_ne hd' hdn
        have hne0 : n - d' ≠ 0 := Nat.sub_ne_zero_of_lt hdlt
        simp only [hne0, ↓reduceIte, Nat.sub_sub]
        have hq1 := hqEq (d' + 1) hdlt
        have hq2 := hqEq d' hd'
        rw [hprodTake n (d' + 1) (Nat.le_refl n)] at hq1
        rw [hprodTake n d' (Nat.le_refl n)] at hq2
        rw [hq1, hq2]

/-- Scaling `prodLinCoeff` by a constant `c : CComplex`:
`prodLinCoeff (fun i => c * y i) k d = caComplexPow c d * prodLinCoeff y k d`. -/
theorem prodLinCoeff_scale (c : CComplex) (y : Nat → CComplex) :
    ∀ k d, prodLinCoeff (fun i => c * y i) k d = caComplexPow c d * prodLinCoeff y k d := by
  intro k
  induction k with
  | zero =>
    intro d; cases d with
    | zero => exact (cc_mul_one _).symm
    | succ d' => exact (cc_mul_zero _).symm
  | succ k' ih =>
    intro d; cases d with
    | zero => exact (cc_mul_one _).symm
    | succ d' =>
      rw [prodLinCoeff_succ_succ, prodLinCoeff_succ_succ, ih (d' + 1), ih d',
        caComplexPow_succ_eq, cc_mul_sub]
      congr 1
      exact cc_mul4_swap c (y k') (caComplexPow c d') (prodLinCoeff y k' d')

/-- Complex scaled Vieta corollary matching `ca_field_build_ideal_vieta` verbatim. -/
theorem prodLinCoeff_eq_scaled_vietaC (P : FmpqPoly) (rs : List CComplex) (D : Int)
    (hdist : ∀ i j, i < j → j < rs.length → rs.getD i (0, 0) ≠ rs.getD j (0, 0))
    (hlen : P.length = rs.length + 1) (hmon : qPolyIsMonic P)
    (hroots : ∀ i, i < rs.length → evalQPolyC P (rs.getD i (0, 0)) = (0, 0))
    (d : Nat) (hd : d ≤ rs.length) :
    let y : Nat → CComplex := fun i => CComplex.ofRat (D : Rat) * rs.getD i (0, 0)
    CComplex.ofRat (((D ^ d : Int) : Rat) * P.getD (rs.length - d) 0) =
      prodLinCoeff y rs.length d := by
  intro y
  have hmapGetD : ∀ i, i < P.length →
      (P.map CComplex.ofRat).getD i (0, 0) = CComplex.ofRat (P.getD i 0) := fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
  have hv := vieta_prodLinCoeffC rs.length rs (P.map CComplex.ofRat) rfl
    (by rw [List.length_map, hlen])
    (by
      have hld : P.getD rs.length 0 = 1 := by
        have hq := hmon.2.2
        unfold qPolyLead at hq
        rw [← hmon.1] at hq
        have hlast : ∀ (xs : List Rat), polyLastD xs 0 = xs.getD (xs.length - 1) 0 := fun xs => by
          induction xs with
          | nil => rfl
          | cons a as ih =>
            cases as with
            | nil => rfl
            | cons b bs =>
              rw [polyLastD_cons2, ih, List.length_cons, Nat.add_sub_cancel]; rfl
        rw [hlast, hlen, Nat.add_sub_cancel] at hq; exact hq
      rw [hmapGetD rs.length (hlen ▸ Nat.lt_succ_self rs.length), hld]; rfl)
    (fun i hi => by rw [evalCPolyV_ofQPoly]; exact hroots i hi) hdist d hd
  have hpow : caComplexPow (CComplex.ofRat (D : Rat)) d = CComplex.ofRat ((D ^ d : Int) : Rat) := by
    clear hv hd
    induction d with
    | zero =>
      rw [caComplexPow_zero_eq, Int.pow_zero, Rat.intCast_one]
      exact CComplex.ext CReal.ofRat_one.symm rfl
    | succ d' ih =>
      rw [caComplexPow_succ_eq, Int.pow_succ, Rat.intCast_mul, ih]
      exact (CComplex.ofRat_mul ((D ^ d' : Int) : Rat) (D : Rat)).symm
  rw [show y = fun i => CComplex.ofRat (D : Rat) * rs.getD i (0, 0) from rfl,
      prodLinCoeff_scale, hpow, ← hv,
      hmapGetD (rs.length - d) (hlen ▸ Nat.lt_succ_of_le (Nat.sub_le rs.length d))]
  exact CComplex.ofRat_mul ((D ^ d : Int) : Rat) (P.getD (rs.length - d) 0)

/-! ## 2. Multivariate Evaluation Identity & Vieta Generator Monicity -/

theorem mpolyExpCmp_trans : ∀ {a b c : MpolyExp},
    mpolyExpCmp a b = .gt → mpolyExpCmp b c = .gt → mpolyExpCmp a c = .gt := by
  intro a
  induction a with
  | nil => intro b _ h1 _; cases b <;> cases h1
  | cons a as ih =>
    intro b c h1 h2
    cases b with
    | nil => cases c <;> cases h2
    | cons b bs =>
      cases c with
      | nil => rfl
      | cons c cs =>
        rw [mpolyExpCmp_cons_cons] at h1 h2 ⊢
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte] at h1; cases h1
        · simp only [hab, ↓reduceIte] at h1
          by_cases hbc : b < c
          · simp only [hbc, ↓reduceIte] at h2; cases h2
          · simp only [hbc, ↓reduceIte] at h2
            by_cases hba : b < a
            · have hca : c < a := Nat.lt_of_le_of_lt (Nat.le_of_not_lt hbc) hba
              have hac : ¬(a < c) := Nat.not_lt_of_ge (Nat.le_of_lt hca)
              simp only [hac, hca, ↓reduceIte]
            · simp only [hba, ↓reduceIte] at h1
              have habEq : a = b :=
                Nat.le_antisymm (Nat.le_of_not_lt hba) (Nat.le_of_not_lt hab)
              subst habEq
              by_cases hcb : c < a
              · have hac : ¬(a < c) := Nat.not_lt_of_ge (Nat.le_of_lt hcb)
                simp only [hac, hcb, ↓reduceIte]
              · simp only [hcb, ↓reduceIte] at h2
                simp only [hbc, hcb, ↓reduceIte]
                exact ih h1 h2

theorem mpolyExpCmp_irrefl : ∀ (a : MpolyExp), mpolyExpCmp a a ≠ .gt := by
  intro a
  induction a with
  | nil => intro h; cases h
  | cons a as ih =>
    rw [mpolyExpCmp_cons_cons]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact ih

theorem mpolyTermsSorted_head_gtC : ∀ {t : MpolyTerm} {rest : List MpolyTerm},
    mpolyTermsSorted (t :: rest) → ∀ u ∈ rest, mpolyExpCmp t.exp u.exp = .gt := by
  intro t rest
  induction rest generalizing t with
  | nil => intro _ _ hu; cases hu
  | cons u0 rest ih =>
    intro hs u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hs.1
    · exact mpolyExpCmp_trans hs.1 (ih hs.2 u hmem)

theorem mpolyTermsSorted_filter (f : MpolyTerm → Bool) :
    ∀ {ts : List MpolyTerm}, mpolyTermsSorted ts → mpolyTermsSorted (ts.filter f) := by
  intro ts
  induction ts with
  | nil => intro _; trivial
  | cons t rest ih =>
    intro hs
    have hst : mpolyTermsSorted rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hs.2
    have hih := ih hst
    rw [List.filter_cons]
    cases f t with
    | false => exact hih
    | true =>
      cases hrf : rest.filter f with
      | nil => trivial
      | cons u us =>
        rw [hrf] at hih
        refine ⟨mpolyTermsSorted_head_gtC hs u ?_, hih⟩
        exact (List.mem_filter.mp (hrf ▸ List.mem_cons_self)).1

theorem evalMpolyCTerms_append (ts1 ts2 : List MpolyTerm) (v : Nat → CComplex) :
    (ts1 ++ ts2).foldl
      (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (evalMonomialCAux v 0 t.exp))) (0, 0) =
    CComplex.cAdd
      (ts1.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (evalMonomialCAux v 0 t.exp))) (0, 0))
      (ts2.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (evalMonomialCAux v 0 t.exp))) (0, 0)) := by
  rw [List.foldl_append, foldl_cAdd_shift]

theorem evalMpolyC_cons (nv : Nat) (t : MpolyTerm) (ts : List MpolyTerm) (v : Nat → CComplex) :
    evalMpolyC ⟨nv, t :: ts⟩ v =
      CComplex.cAdd (CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux v 0 t.exp))
        (evalMpolyC ⟨nv, ts⟩ v) :=
  foldl_cAdd_cons _ t ts

theorem evalMonomialCAux_cons (v : Nat → CComplex) (i : Nat) (e0 : Nat) (es : List Nat) :
    evalMonomialCAux v i (e0 :: es) =
      CComplex.cMul (caComplexPow (v i) e0) (evalMonomialCAux v (i + 1) es) := rfl

theorem evalMonomialCAux_shift (v : Nat → CComplex) :
    ∀ (i : Nat) (es : List Nat),
      evalMonomialCAux v (i + 1) es = evalMonomialCAux (fun j => v (j + 1)) i es := by
  intro i es
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    rw [evalMonomialCAux_cons, evalMonomialCAux_cons, ih (i + 1)]

theorem evalMonomialCAux_scale (t : CComplex) (w : Nat → CComplex) :
    ∀ (i : Nat) (es : List Nat),
      evalMonomialCAux (fun j => t * w j) i es =
        caComplexPow t (es.foldl (· + ·) 0) * evalMonomialCAux w i es := by
  intro i es
  induction es generalizing i with
  | nil => exact (cc_mul_one _).symm
  | cons e rest ih =>
    rw [evalMonomialCAux_cons_mul, evalMonomialCAux_cons_mul, List.foldl_cons, Nat.zero_add,
      foldl_nat_add_shift rest e, caComplexPow_mul_base', caComplexPow_add_mul, ih (i + 1)]
    exact cc_mul_mul_mul_comm _ _ _ _

theorem evalMpolyC_group_key (nv : Nat) (ts : List MpolyTerm) (key : MpolyTerm → Nat)
    (v : Nat → CComplex) (x : CComplex) (w : MpolyTerm → CComplex) (M : Nat)
    (hBnd : ∀ t ∈ ts, key t < M)
    (hFactor : ∀ t ∈ ts,
      CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux v 0 t.exp) =
      w t * caComplexPow x (key t)) :
    evalMpolyC ⟨nv, ts⟩ v =
      evalCPolyV ((List.range M).map (fun d =>
        (ts.filter (fun t => key t == d)).foldl (fun acc t => CComplex.cAdd acc (w t)) (0, 0))) x :=
          by
  rw [evalCPolyV_eq_cSum, length_map_range]
  have hcSum_eq :
      cSum (fun i => ((List.range M).map (fun d =>
          (ts.filter (fun t => key t == d)).foldl (fun acc t => CComplex.cAdd acc (w t))
            (0, 0))).getD i (0, 0) *
          caComplexPow x i) M =
      cSum
        (fun d =>
          (ts.filter (fun t => key t == d)).foldl (fun acc t => CComplex.cAdd acc (w t)) (0, 0) *
          caComplexPow x d) M := by
    apply cSum_congr; intro d hd
    rw [getD_map_range _ M d (0, 0) hd]
  rw [hcSum_eq]; clear hcSum_eq
  induction ts with
  | nil =>
    have h0 : cSum (fun d => ([].filter (fun t => key t == d)).foldl
        (fun acc t => CComplex.cAdd acc (w t)) (0, 0) * caComplexPow x d) M =
        cSum (fun _ => (0 : CComplex)) M := by
      apply cSum_congr; intro d _
      exact cc_zero_mul _
    rw [h0, cSum_zero M]; rfl
  | cons t rest ih =>
    rw [evalMpolyC_cons, hFactor t List.mem_cons_self,
        ih (fun u hu => hBnd u (List.mem_cons_of_mem _ hu))
           (fun u hu => hFactor u (List.mem_cons_of_mem _ hu))]
    have hsingle := cSum_single (fun d => if key t == d then w t * caComplexPow x d else (0, 0))
      (idx := key t) (hBnd t List.mem_cons_self)
      (fun j _ hne => by
        have hbf : (key t == j) = false := beq_false_of_ne (Ne.symm hne)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rfl)
    simp only [beq_self_eq_true, ↓reduceIte] at hsingle
    change w t * caComplexPow x (key t) + _ = _
    rw [← hsingle, ← cSum_add]
    apply cSum_congr; intro d _
    rw [List.filter_cons]
    cases hkd : (key t == d) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact cc_zero_add _
    | true =>
      simp only [↓reduceIte]
      rw [foldl_cAdd_cons w t]
      exact (CComplex.cAdd_cMul _ _ _).symm

end

private theorem mpolyTermsSorted_map_tail (d nv' : Nat) (ts : List MpolyTerm) :
    mpolyTermsSorted ts →
    (∀ t ∈ ts, t.exp.headD 0 = d ∧ t.exp.length = nv' + 1) →
    mpolyTermsSorted (ts.map (fun t => ⟨t.coeff, t.exp.tail⟩)) := by
  induction ts with
  | nil => intro _ _; trivial
  | cons a rest ih =>
    intro hs hall
    cases rest with
    | nil => trivial
    | cons b bs =>
      refine ⟨?_, ih hs.2 (fun t ht => hall t (List.mem_cons_of_mem _ ht))⟩
      obtain ⟨ha0, hal⟩ := hall a List.mem_cons_self
      obtain ⟨hb0, hbl⟩ := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
      cases hae : a.exp with
      | nil => rw [hae] at hal; cases hal
      | cons a0 as =>
        cases hbe : b.exp with
        | nil => rw [hbe] at hbl; cases hbl
        | cons b0 bs' =>
          rw [hae] at ha0; rw [hbe] at hb0
          have hgt := hs.1; rw [hae, hbe, mpolyExpCmp_cons_cons] at hgt
          simp only [List.headD_cons] at ha0 hb0
          rw [ha0, hb0] at hgt
          simp only [Nat.lt_irrefl, ↓reduceIte] at hgt
          show mpolyExpCmp a.exp.tail b.exp.tail = .gt
          rw [hae, hbe]; exact hgt

public section

/-- **Multivariate Polynomial Identity Theorem**: a canonical `FmpzMpoly` vanishing on all
`v : Nat → CComplex` has `terms = []`. -/
theorem mpoly_eval_zero_imp_nil :
    ∀ (nv : Nat) (P : FmpzMpoly), P.nvars = nv → mpolyIsCanonical P →
      (∀ v : Nat → CComplex, evalMpolyC P v = (0, 0)) → P.terms = [] := by
  intro nv
  induction nv with
  | zero =>
    intro P hnv hcan hall
    cases hts : P.terms with
    | nil => rfl
    | cons t rest =>
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons t2 _ =>
          have h1 : t.exp = [] := List.eq_nil_of_length_eq_zero
            ((hcan.1 t (hts ▸ List.mem_cons_self)).2.trans hnv)
          have h2 : t2.exp = [] := List.eq_nil_of_length_eq_zero
            ((hcan.1 t2 (hts ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2.trans hnv)
          have hgt := hcan.2; rw [hts] at hgt
          have hcmp := hgt.1; rw [h1, h2] at hcmp; cases hcmp
      subst hrest
      have h0 := hall (fun _ => (0, 0))
      have he : t.exp = [] := List.eq_nil_of_length_eq_zero
        ((hcan.1 t (hts ▸ List.mem_cons_self)).2.trans hnv)
      unfold evalMpolyC at h0
      rw [hts, List.foldl_cons, List.foldl_nil, he, evalMonomialCAux_nil_eq,
        cc_cAdd_zero_mul_one] at h0
      exact absurd (int_eq_of_cComplex_ofRat (b := 0) h0)
        (hcan.1 t (hts ▸ List.mem_cons_self)).1
  | succ nv' ih =>
    intro P hnv hcan hall
    let M := P.terms.foldl (fun acc t => max acc (t.exp.headD 0 + 1)) 0
    have hM : ∀ t ∈ P.terms, t.exp.headD 0 < M :=
      foldl_max_succ_lt (fun t => t.exp.headD 0) P.terms
    have hslice_nil : ∀ d, d < M → (P.terms.filter (fun t => t.exp.headD 0 == d)) = [] := by
      intro d hd
      let Pd : FmpzMpoly := ⟨nv', (P.terms.filter (fun t => t.exp.headD 0 == d)).map
        (fun t => ⟨t.coeff, t.exp.tail⟩)⟩
      have hPd_can : mpolyIsCanonical Pd := by
        refine ⟨fun u hu => ?_, ?_⟩
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hc, hl⟩ := hcan.1 t (List.mem_filter.mp ht).1
          exact ⟨hc, by rw [List.length_tail, hl, hnv, Nat.add_sub_cancel]⟩
        · exact mpolyTermsSorted_map_tail d nv' _
            (mpolyTermsSorted_filter (fun t => t.exp.headD 0 == d) hcan.2)
            (fun t ht =>
              ⟨beq_iff_eq.mp (List.mem_filter.mp ht).2,
                (hcan.1 t (List.mem_filter.mp ht).1).2.trans hnv⟩)
      have hPd_zero : ∀ w : Nat → CComplex, evalMpolyC Pd w = (0, 0) := by
        intro w
        have hpoly0 : ∀ x : CComplex, evalCPolyV ((List.range M).map (fun d' =>
            (P.terms.filter (fun t => t.exp.headD 0 == d')).foldl
              (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
                (evalMonomialCAux w 0 t.exp.tail))) (0, 0))) x = (0, 0) := by
          intro x
          let v : Nat → CComplex := fun j => if j = 0 then x else w (j - 1)
          have hgrp := evalMpolyC_group_key P.nvars P.terms (fun t => t.exp.headD 0) v x
            (fun t =>
              CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux w 0 t.exp.tail))
            M hM (fun t ht => by
              have hl : t.exp.length = nv' + 1 := (hcan.1 t ht).2.trans hnv
              cases he : t.exp with
              | nil => rw [he] at hl; cases hl
              | cons e0 es =>
                rw [List.headD_cons, List.tail_cons, evalMonomialCAux_cons,
                  evalMonomialCAux_shift]
                have hvs : (fun j => v (j + 1)) = w := rfl
                rw [hvs]
                exact cc_mul_swap_tail _ _ _)
          rw [← hgrp]; exact hall v
        have hd0 := evalCPolyV_eq_zero_of_forall _ hpoly0 d (by rw [length_map_range]; exact hd)
        rw [getD_map_range _ M d (0, 0) hd] at hd0
        unfold evalMpolyC Pd; rw [List.foldl_map]; exact hd0
      have hnil := ih Pd rfl hPd_can hPd_zero
      exact List.map_eq_nil_iff.mp hnil
    cases hts : P.terms with
    | nil => rfl
    | cons t rest =>
      have htM := hM t (hts ▸ List.mem_cons_self)
      have hfil := hslice_nil (t.exp.headD 0) htM
      have hmem : t ∈ P.terms.filter (fun u => u.exp.headD 0 == t.exp.headD 0) :=
        List.mem_filter.mpr ⟨hts ▸ List.mem_cons_self, beq_self_eq_true _⟩
      rw [hfil] at hmem; cases hmem

theorem completeHomogEval_scale (t : CComplex) (w : Nat → CComplex) (n : Nat) :
    ∀ m j, completeHomogEval (fun i => t * w i) n m j =
      caComplexPow t j * completeHomogEval w n m j := by
  intro m
  induction m with
  | zero =>
    intro j; cases j with
    | zero => simp only [completeHomogEval]; exact (cc_mul_one _).symm
    | succ j' => simp only [completeHomogEval]; exact (cc_mul_zero _).symm
  | succ m' ihm =>
    intro j
    induction j with
    | zero => simp only [completeHomogEval]; exact (cc_mul_one _).symm
    | succ j' ihj =>
      simp only [completeHomogEval]
      rw [ihm (j' + 1), ihj, caComplexPow_succ_eq, cc_mul_add]
      congr 1
      exact cc_mul4_swap t (w (n - 1 - m')) (caComplexPow t j') (completeHomogEval w n (m' + 1) j')

theorem completeHomogEval_indep_lt (v1 v2 : Nat → CComplex) (n : Nat) :
    ∀ m j, m ≤ n → (∀ i, n - m ≤ i → i < n → v1 i = v2 i) →
      completeHomogEval v1 n m j = completeHomogEval v2 n m j := by
  intro m
  induction m with
  | zero => intro j _ _; cases j <;> simp only [completeHomogEval]
  | succ m' ihm =>
    intro j hm h
    induction j with
    | zero => simp only [completeHomogEval]
    | succ j' ihj =>
      simp only [completeHomogEval]
      have hsub : n - 1 - m' = n - (m' + 1) := by rw [Nat.sub_sub, Nat.add_comm 1 m']
      have hnPos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos m') hm
      rw [ihm (j' + 1) (Nat.le_of_succ_le hm)
            (fun i h1 h2 => h i (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_succ m') n) h1) h2),
          ihj,
          h (n - 1 - m') (Nat.le_of_eq hsub.symm)
            (hsub.symm ▸ Nat.sub_lt hnPos (Nat.succ_pos m'))]

theorem completeHomogEval_single (x : CComplex) (n k : Nat) (hk : k < n) :
    ∀ m j, m ≤ n - k →
      completeHomogEval (fun i => if i = k then x else (0, 0)) n m j =
        if m = n - k then caComplexPow x j else (if j = 0 then (1, 0) else (0, 0)) := by
  intro m
  induction m with
  | zero =>
    intro j _
    have hne : ¬(0 = n - k) := Nat.ne_of_lt (Nat.sub_pos_of_lt hk)
    simp only [hne, ↓reduceIte]
    cases j <;> simp only [completeHomogEval, Nat.succ_ne_zero, ↓reduceIte]
  | succ m' ihm =>
    intro j hm
    induction j with
    | zero =>
      simp only [completeHomogEval, ↓reduceIte]; split <;> rfl
    | succ j' ihj =>
      simp only [completeHomogEval]
      have hlt : ¬(m' = n - k) := Nat.ne_of_lt hm
      have h1 := ihm (j' + 1) (Nat.le_of_succ_le hm)
      simp only [hlt, ↓reduceIte, Nat.succ_ne_zero] at h1
      rw [h1, ihj]
      by_cases htop : m' + 1 = n - k
      · have hidx : n - 1 - m' = k := by
          rw [Nat.sub_sub, Nat.add_comm 1 m', htop, Nat.sub_sub_self (Nat.le_of_lt hk)]
        simp only [htop, hidx, ↓reduceIte]
        rw [caComplexPow_succ_eq, cc_zero_add, cc_mul_comm]
      · have hidx : ¬(n - 1 - m' = k) := by
          intro heq
          apply htop
          rw [Nat.sub_sub, Nat.add_comm 1 m'] at heq
          have hle : m' + 1 ≤ n := Nat.le_trans hm (Nat.sub_le n k)
          have hadd : n = k + (m' + 1) := by rw [← heq, Nat.sub_add_cancel hle]
          rw [hadd, Nat.add_sub_cancel_left]
        simp only [htop, hidx, ↓reduceIte, Nat.succ_ne_zero]
        rw [cc_zero_mul, cc_add_zero]


theorem cComplex_sub_self_zero (a : CComplex) : a - a = (0, 0) :=
  cc_sub_self a

theorem cComplex_eq_of_sub_zero {a b : CComplex} (h : a - b = (0, 0)) : a = b :=
  cc_eq_of_sub_eq_zero h

theorem evalCPolyV_sub_range (lhsC rhsC : List CComplex) (M : Nat) (z : CComplex)
    (hL : lhsC.length = M) (hR : rhsC.length = M) :
    evalCPolyV ((List.range M).map (fun j => lhsC.getD j (0, 0) - rhsC.getD j (0, 0))) z =
      evalCPolyV lhsC z - evalCPolyV rhsC z := by
  rw [evalCPolyV_eq_cSum, evalCPolyV_eq_cSum, evalCPolyV_eq_cSum, length_map_range, hL, hR]
  rw [← cSum_sub]; apply cSum_congr; intro j hj
  rw [getD_map_range _ M j (0, 0) hj]
  exact cc_sub_mul _ _ _

end

private theorem evalCPolyV_coeff_eq_of_eval_eq (lhsC rhsC : List CComplex) (M : Nat)
    (hL : lhsC.length = M) (hR : rhsC.length = M)
    (heq : ∀ z : CComplex, evalCPolyV lhsC z = evalCPolyV rhsC z)
    (d : Nat) (hd : d < M) : lhsC.getD d (0, 0) = rhsC.getD d (0, 0) := by
  let diffC := (List.range M).map (fun j => lhsC.getD j (0, 0) - rhsC.getD j (0, 0))
  have hdiff0 : ∀ z, evalCPolyV diffC z = (0, 0) := fun z => by
    rw [evalCPolyV_sub_range lhsC rhsC M z hL hR, heq z]; exact cc_sub_self _
  have hd0 := evalCPolyV_eq_zero_of_forall diffC hdiff0 d (by rw [length_map_range]; exact hd)
  rw [getD_map_range _ M d (0, 0) hd] at hd0
  exact cc_eq_of_sub_eq_zero hd0

private theorem evalCPolyV_const_zero_tail (lhsC : List CComplex) (M : Nat) (hL : lhsC.length = M)
    (hconst : ∀ x, evalCPolyV lhsC x = evalCPolyV lhsC (0, 0))
    (d : Nat) (hdM : d < M) (hdNe : d ≠ 0) : lhsC.getD d (0, 0) = (0, 0) := by
  let rhsC := (List.range M).map (fun j => if j = 0 then lhsC.getD 0 (0, 0) else (0, 0))
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hdM
  have h0 : evalCPolyV lhsC (0, 0) = lhsC.getD 0 (0, 0) := by
    cases lhsC with
    | nil => rfl
    | cons c0 cs => rw [evalCPolyV_cons_eq, List.getD_cons_zero, cc_zero_mul, cc_add_zero]
  have heq : ∀ x, evalCPolyV lhsC x = evalCPolyV rhsC x := fun x => by
    rw [hconst x, h0, evalCPolyV_eq_cSum, length_map_range]
    rw [cSum_single _ (idx := 0) hMpos (fun j hj hne => by
      rw [getD_map_range _ M j (0, 0) hj]; simp only [hne, ↓reduceIte]; exact cc_zero_mul _)]
    rw [getD_map_range _ M 0 (0, 0) hMpos, ite_true_of rfl, caComplexPow_zero_eq, cc_mul_one]
  have hget := evalCPolyV_coeff_eq_of_eval_eq lhsC rhsC M hL (length_map_range _ M) heq d hdM
  rw [hget, getD_map_range _ M d (0, 0) hdM]; simp only [hdNe, ↓reduceIte]

private theorem evalMpolyC_foldl_mul_right (n idx d : Nat) (hidx : idx < n) (w : Nat → CComplex)
    (ts : List MpolyTerm) :
    (∀ t ∈ ts, t.exp.getD idx 0 = d ∧ t.exp.length = n) →
    evalMpolyC ⟨n, ts⟩ w =
      ts.foldl (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))) (0, 0) *
      caComplexPow (w idx) d := by
  induction ts with
  | nil => intro _; exact (cc_zero_mul _).symm
  | cons a as ih =>
    intro ha
    rw [evalMpolyC_cons, ih (fun t ht => ha t (List.mem_cons_of_mem _ ht))]
    obtain ⟨had, hal⟩ := ha a List.mem_cons_self
    have hwa : (fun l => if l = idx then w idx else w l) = w := by
      funext l; by_cases h : l = idx
      · rw [ite_true_of h, h]
      · simp only [h, ↓reduceIte]
    have hsp := evalMonomialCAux_split_idx w idx (w idx) a.exp 0
    have hc0 : 0 ≤ idx ∧ idx < 0 + a.exp.length :=
      ⟨Nat.zero_le _, by rw [Nat.zero_add, hal]; exact hidx⟩
    simp only [hc0, and_self, ↓reduceIte, Nat.sub_zero, hwa, had] at hsp
    rw [hsp, foldl_cAdd_cons (fun t => CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
      (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp)) a as]
    rw [cComplex_cAdd_eq, cComplex_cAdd_eq, cComplex_cMul_eq, cComplex_cMul_eq,
      ← cc_mul_assoc, ← cc_add_mul]

private theorem mpolyExpCmp_not_gt_of_le_at (k : Nat) (a : List Nat) :
    ∀ (b : List Nat) (i : Nat), a.length = b.length →
      (∀ j, j < a.length → i + j < k → a.getD j 0 = 0 ∧ b.getD j 0 = 0) →
      (i ≤ k → k < i + a.length → a.getD (k - i) 0 ≤ b.getD (k - i) 0 ∧
        (a.getD (k - i) 0 = b.getD (k - i) 0 → a = b)) →
      (k < i → False) → mpolyExpCmp a b ≠ .gt := by
  induction a with
  | nil =>
    intro b _ hlen _ _ _
    cases b with
    | nil => intro h; cases h
    | cons _ _ => cases hlen
  | cons a0 as ih =>
    intro b i hlen hlt hge hkn
    cases b with
    | nil => cases hlen
    | cons b0 bs =>
      by_cases hik : i < k
      · obtain ⟨ha0, hb0⟩ := hlt 0 (Nat.succ_pos _) (by rwa [Nat.add_zero])
        rw [List.getD_cons_zero] at ha0 hb0
        rw [mpolyExpCmp_cons_cons, ha0, hb0]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact ih bs (i + 1) (Nat.succ.inj hlen)
          (fun j hj hlt' => hlt (j + 1) (Nat.succ_lt_succ hj)
            (by rwa [Nat.add_assoc, Nat.add_comm 1] at hlt'))
          (fun _ h2 => by
            have hsub : k - i = (k - (i + 1)) + 1 := nat_sub_eq_succ hik
            obtain ⟨hle, heq⟩ := hge (Nat.le_of_lt hik)
              (by rwa [Nat.add_assoc, Nat.add_comm 1] at h2)
            rw [hsub, List.getD_cons_succ, List.getD_cons_succ] at hle heq
            exact ⟨hle, fun h => by cases heq h; rfl⟩)
          (fun h => Nat.not_lt_of_ge hik h)
      · have hieq : i = k :=
          Nat.le_antisymm (Nat.le_of_not_lt hkn) (Nat.le_of_not_lt hik)
        subst hieq
        obtain ⟨hle, heq⟩ := hge (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos _))
        rw [Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero] at hle heq
        rw [mpolyExpCmp_cons_cons]
        by_cases hlt' : a0 < b0
        · simp only [hlt', ↓reduceIte]; intro h; cases h
        · have hab : a0 = b0 := Nat.le_antisymm hle (Nat.le_of_not_lt hlt')
          cases heq hab
          simp only [Nat.lt_irrefl, ↓reduceIte]
          exact mpolyExpCmp_irrefl as

public section

theorem mpoly_vieta_deg_le (g : FmpzMpoly) (q : Nat → CComplex) (n k : Nat)
    (hnv : g.nvars = n) (hcan : mpolyIsCanonical g)
    (heval : ∀ v : Nat → CComplex, evalMpolyC g v =
      cSum (fun j => q (n - (k + 1) + j) * completeHomogEval v n (n - k) j) (k + 2)) :
    ∀ u ∈ g.terms, u.exp.foldl (· + ·) 0 ≤ k + 1 := by
  intro u hu
  let M := max (k + 2) (g.terms.foldl (fun a t => max a (t.exp.foldl (· + ·) 0 + 1)) 0)
  have hM : ∀ t ∈ g.terms, t.exp.foldl (· + ·) 0 < M := fun t ht =>
    Nat.lt_of_lt_of_le (foldl_max_succ_lt (fun t => t.exp.foldl (· + ·) 0) g.terms t ht)
      (Nat.le_max_right _ _)
  by_cases hgt : k + 1 < u.exp.foldl (· + ·) 0
  · exfalso
    let d := u.exp.foldl (· + ·) 0
    let Pd : FmpzMpoly := ⟨n, g.terms.filter (fun t => t.exp.foldl (· + ·) 0 == d)⟩
    have hPd_can : mpolyIsCanonical Pd :=
      ⟨fun t ht => let h1 := hcan.1 t (List.mem_filter.mp ht).1; ⟨h1.1, h1.2.trans hnv⟩,
       mpolyTermsSorted_filter _ hcan.2⟩
    have hPd_zero : ∀ w : Nat → CComplex, evalMpolyC Pd w = (0, 0) := by
      intro w
      let rhsC : List CComplex := (List.range M).map (fun j =>
        if j < k + 2 then q (n - (k + 1) + j) * completeHomogEval w n (n - k) j else (0, 0))
      let lhsC : List CComplex := (List.range M).map (fun j =>
        (g.terms.filter (fun t => t.exp.foldl (· + ·) 0 == j)).foldl
          (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
            (evalMonomialCAux w 0 t.exp))) (0, 0))
      have heq : ∀ z : CComplex, evalCPolyV lhsC z = evalCPolyV rhsC z := fun z => by
        have hL := evalMpolyC_group_key g.nvars g.terms (fun t => t.exp.foldl (· + ·) 0)
          (fun i => z * w i) z
          (fun t => CComplex.cMul (CComplex.ofRat (t.coeff : Rat)) (evalMonomialCAux w 0 t.exp))
          M hM (fun t _ => by rw [evalMonomialCAux_scale]; exact cc_mul_swap_tail _ _ _)
        rw [← hL, heval (fun i => z * w i), evalCPolyV_eq_cSum, length_map_range]
        have hMge : k + 2 ≤ M := Nat.le_max_left _ _
        rw [cSum_cut_zero _ (k + 2) M (fun j hj hjM => by
          have hnot : ¬(j < k + 2) := Nat.not_lt_of_ge hj
          rw [getD_map_range _ M j (0, 0) hjM]; simp only [hnot, ↓reduceIte]; exact cc_zero_mul _)
          M hMge (Nat.le_refl M)]
        apply cSum_congr; intro j hj
        rw [getD_map_range _ M j (0, 0) (Nat.lt_of_lt_of_le hj hMge), ite_true_of hj,
          completeHomogEval_scale]
        exact cc_mul_swap_tail _ _ _
      have hdM : d < M := hM u hu
      have hget := evalCPolyV_coeff_eq_of_eval_eq lhsC rhsC M
        (length_map_range _ M) (length_map_range _ M) heq d hdM
      have hnot : ¬(d < k + 2) := Nat.not_lt_of_ge hgt
      rw [getD_map_range _ M d (0, 0) hdM, getD_map_range _ M d (0, 0) hdM] at hget
      simp only [hnot, ↓reduceIte] at hget
      exact hget
    have hnil := mpoly_eval_zero_imp_nil n Pd rfl hPd_can hPd_zero
    have hmem : u ∈ Pd.terms := List.mem_filter.mpr ⟨hu, beq_self_eq_true _⟩
    rw [hnil] at hmem; cases hmem
  · exact Nat.le_of_not_lt hgt

theorem mpoly_vieta_lt_zero (g : FmpzMpoly) (q : Nat → CComplex) (n k : Nat)
    (hk : k < n) (hnv : g.nvars = n) (hcan : mpolyIsCanonical g)
    (heval : ∀ v : Nat → CComplex, evalMpolyC g v =
      cSum (fun j => q (n - (k + 1) + j) * completeHomogEval v n (n - k) j) (k + 2)) :
    ∀ u ∈ g.terms, ∀ idx, idx < k → u.exp.getD idx 0 = 0 := by
  intro u hu idx hidx
  by_cases hpos : 0 < u.exp.getD idx 0
  · exfalso
    let d := u.exp.getD idx 0
    let M := g.terms.foldl (fun a t => max a (t.exp.getD idx 0 + 1)) 0
    have hM : ∀ t ∈ g.terms, t.exp.getD idx 0 < M :=
      foldl_max_succ_lt (fun t => t.exp.getD idx 0) g.terms
    let Pd : FmpzMpoly := ⟨n, g.terms.filter (fun t => t.exp.getD idx 0 == d)⟩
    have hPd_can : mpolyIsCanonical Pd :=
      ⟨fun t ht => let h1 := hcan.1 t (List.mem_filter.mp ht).1; ⟨h1.1, h1.2.trans hnv⟩,
       mpolyTermsSorted_filter _ hcan.2⟩
    have hPd_zero : ∀ w : Nat → CComplex, evalMpolyC Pd w = (0, 0) := by
      intro w
      let lhsC : List CComplex := (List.range M).map (fun j =>
        (g.terms.filter (fun t => t.exp.getD idx 0 == j)).foldl
          (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
            (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))) (0, 0))
      have hconst : ∀ x : CComplex, evalCPolyV lhsC x = evalCPolyV lhsC (0, 0) := fun x => by
        have hL : ∀ y : CComplex,
          evalMpolyC g (fun l => if l = idx then y else w l) = evalCPolyV lhsC y :=
          fun y => evalMpolyC_group_key g.nvars g.terms (fun t => t.exp.getD idx 0)
            (fun l => if l = idx then y else w l) y
            (fun t => CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
              (evalMonomialCAux (fun l => if l = idx then (1, 0) else w l) 0 t.exp))
            M hM (fun t ht => by
              have hsp := evalMonomialCAux_split_idx w idx y t.exp 0
              have hc0 : 0 ≤ idx ∧ idx < 0 + t.exp.length :=
                ⟨Nat.zero_le _, by
                  rw [Nat.zero_add, (hcan.1 t ht).2, hnv]; exact Nat.lt_trans hidx hk⟩
              simp only [hc0, and_self, ↓reduceIte, Nat.sub_zero] at hsp
              rw [hsp]; exact (CComplex.cMul_assoc _ _ _).symm)
        rw [← hL x, ← hL (0, 0), heval, heval]
        apply cSum_congr; intro j _
        rw [completeHomogEval_indep_lt (fun l => if l = idx then x else w l)
              (fun l => if l = idx then (0, 0) else w l) n (n - k) j (Nat.sub_le n k)
              (fun l h1 _ => by
                rw [Nat.sub_sub_self (Nat.le_of_lt hk)] at h1
                have hne : ¬(l = idx) := Nat.ne_of_gt (Nat.lt_of_lt_of_le hidx h1)
                simp only [hne, ↓reduceIte])]
      have hdM : d < M := hM u hu
      have hd0 := evalCPolyV_const_zero_tail lhsC M (length_map_range _ M) hconst d hdM
        (Nat.ne_of_gt hpos)
      rw [getD_map_range _ M d (0, 0) hdM] at hd0
      rw [evalMpolyC_foldl_mul_right n idx d (Nat.lt_trans hidx hk) w _ (fun t ht =>
        ⟨beq_iff_eq.mp (List.mem_filter.mp ht).2,
          (hcan.1 t (List.mem_filter.mp ht).1).2.trans hnv⟩), hd0]
      exact cc_zero_mul _
    have hnil := mpoly_eval_zero_imp_nil n Pd rfl hPd_can hPd_zero
    have hmem : u ∈ Pd.terms := List.mem_filter.mpr ⟨hu, beq_self_eq_true _⟩
    rw [hnil] at hmem; cases hmem
  · exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hpos)

/-- **Vieta Generator Monicity Theorem**: any canonical `g : FmpzMpoly` with `g.nvars = n`
whose complex evaluation equals `∑_{j=0}^{k+1} q_{n-k-1+j} h_j(v_k, ..., v_{n-1})` (with `q n = 1`)
is monic (`∀ t, g.terms.head? = some t → t.coeff = 1`). -/
theorem mpoly_vieta_lead_one (g : FmpzMpoly) (q : Nat → CComplex) (n k : Nat)
    (hk : k < n) (hqn : q n = (1, 0)) (hnv : g.nvars = n) (hcan : mpolyIsCanonical g)
    (heval : ∀ v : Nat → CComplex, evalMpolyC g v =
      cSum (fun j => q (n - (k + 1) + j) * completeHomogEval v n (n - k) j) (k + 2)) :
    ∀ t, g.terms.head? = some t → t.coeff = 1 := by
  have hdegLe := mpoly_vieta_deg_le g q n k hnv hcan heval
  have hltZero := mpoly_vieta_lt_zero g q n k hk hnv hcan heval
  let unitK : MpolyExp := (List.range n).map (fun i => if i = k then k + 1 else 0)
  have hekLt : ∀ t ∈ g.terms, t.exp.getD k 0 < k + 2 := fun t ht =>
    Nat.lt_succ_of_le (Nat.le_trans
      (list_getD_le_foldl_add t.exp k (((hcan.1 t ht).2.trans hnv).symm ▸ hk))
      (hdegLe t ht))
  let lhsC : List CComplex := (List.range (k + 2)).map (fun d =>
    (g.terms.filter (fun t => t.exp.getD k 0 == d)).foldl
      (fun acc t => CComplex.cAdd acc (CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (if ∀ j, j < n → j ≠ k → t.exp.getD j 0 = 0 then (1, 0) else (0, 0)))) (0, 0))
  let rhsC : List CComplex := (List.range (k + 2)).map (fun j => q (n - (k + 1) + j))
  have heq : ∀ x : CComplex, evalCPolyV lhsC x = evalCPolyV rhsC x := fun x => by
    have hL := evalMpolyC_group_key g.nvars g.terms (fun t => t.exp.getD k 0)
      (fun i => if i = k then x else (0, 0)) x
      (fun t => CComplex.cMul (CComplex.ofRat (t.coeff : Rat))
        (if ∀ j, j < n → j ≠ k → t.exp.getD j 0 = 0 then (1, 0) else (0, 0)))
      (k + 2) hekLt (fun t ht => by
        have h0 := evalMonomialCAux_single_zero k x t.exp 0
        have hc0 : 0 ≤ k ∧ k < n := ⟨Nat.zero_le _, hk⟩
        simp only [(hcan.1 t ht).2.trans hnv, Nat.zero_add, Nat.sub_zero, hc0, and_self,
          ↓reduceIte] at h0
        rw [h0]; exact (CComplex.cMul_assoc _ _ _).symm)
    rw [← hL, heval, evalCPolyV_eq_cSum, length_map_range]
    apply cSum_congr; intro j hj
    rw [completeHomogEval_single x n k hk (n - k) j (Nat.le_refl _), ite_true_of rfl,
      getD_map_range _ (k + 2) j (0, 0) hj]
  have hgetL := evalCPolyV_coeff_eq_of_eval_eq lhsC rhsC (k + 2)
    (length_map_range _ (k + 2)) (length_map_range _ (k + 2)) heq (k + 1) (Nat.lt_succ_self _)
  rw [getD_map_range _ (k + 2) (k + 1) (0, 0) (Nat.lt_succ_self _),
    getD_map_range _ (k + 2) (k + 1) (0, 0) (Nat.lt_succ_self _),
    Nat.sub_add_cancel hk, hqn] at hgetL
  have hfil_mem : ∀ u ∈ g.terms.filter (fun t => t.exp.getD k 0 == k + 1), u.exp = unitK :=
    fun u hu =>
    let hup := (List.mem_filter.mp hu).1
    exp_eq_unitK_aux n k hk u.exp ((hcan.1 u hup).2.trans hnv) (hdegLe u hup)
      (beq_iff_eq.mp (List.mem_filter.mp hu).2)
  cases hfil : g.terms.filter (fun t => t.exp.getD k 0 == k + 1) with
  | nil =>
    rw [hfil, List.foldl_nil] at hgetL
    exact absurd (int_eq_of_cComplex_ofRat (a := 0) (b := 1) hgetL) (by decide)
  | cons tTop restTop =>
    have hrestNil : restTop = [] := by
      cases restTop with
      | nil => rfl
      | cons t2 _ =>
        have hs := mpolyTermsSorted_filter (fun t => t.exp.getD k 0 == k + 1) hcan.2
        rw [hfil] at hs
        have h1 := hfil_mem tTop (hfil ▸ List.mem_cons_self)
        have h2 := hfil_mem t2 (hfil ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hcmp := hs.1; rw [h1, h2] at hcmp
        exact absurd hcmp (mpolyExpCmp_irrefl unitK)
    subst hrestNil
    have htTop_exp : tTop.exp = unitK := hfil_mem tTop (hfil ▸ List.mem_cons_self)
    have htTop_coeff : tTop.coeff = 1 := by
      rw [hfil, List.foldl_cons, List.foldl_nil] at hgetL
      have hall0 : ∀ j, j < n → j ≠ k → tTop.exp.getD j 0 = 0 := fun j hj hne => by
        rw [htTop_exp, getD_map_range _ n j 0 hj]; simp only [hne, ↓reduceIte]
      rw [ite_true_of hall0, cc_cAdd_zero_mul_one] at hgetL
      exact int_eq_of_cComplex_ofRat (b := 1) hgetL
    have htTop_mem : tTop ∈ g.terms := (List.mem_filter.mp (hfil ▸ List.mem_cons_self)).1
    intro t hd
    cases hts : g.terms with
    | nil => rw [hts] at htTop_mem; cases htTop_mem
    | cons t0 rest =>
      rw [hts, List.head?_cons] at hd; cases hd
      rw [hts] at htTop_mem
      rcases List.mem_cons.mp htTop_mem with rfl | hmem
      · exact htTop_coeff
      · exfalso
        have hgt := mpolyTermsSorted_head_gtC (hts ▸ hcan.2) tTop hmem
        rw [htTop_exp] at hgt
        have ht0_mem : t ∈ g.terms := hts ▸ List.mem_cons_self
        have ht0_len : t.exp.length = n := (hcan.1 t ht0_mem).2.trans hnv
        exact mpolyExpCmp_not_gt_of_le_at k t.exp unitK 0
          (ht0_len.trans (length_map_range _ n).symm)
          (fun j hj hjk => by
            rw [Nat.zero_add] at hjk
            have hne : j ≠ k := Nat.ne_of_lt hjk
            exact ⟨hltZero t ht0_mem j hjk, by
              rw [getD_map_range _ n j 0 (ht0_len ▸ hj)]; simp only [hne, ↓reduceIte]⟩)
          (fun _ _ => by
            rw [Nat.sub_zero, getD_map_range _ n k 0 hk, ite_true_of rfl]
            exact ⟨Nat.le_of_lt_succ (hekLt t ht0_mem),
              fun heq => exp_eq_unitK_aux n k hk t.exp ht0_len (hdegLe t ht0_mem) heq⟩)
          (Nat.not_lt_zero k) hgt


end

end LeanQbe.T.Examples.Flint.Proofs
