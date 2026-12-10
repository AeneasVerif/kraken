/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.QqbarMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Mathlib Determinant, Faddeev–LeVerrier, & Newton's Identities (`MatrixCharpolyMath.lean`)

Pure `<= std3`, `0`-`sorry` linear algebra over `CComplex` and `FmpqPoly`:
* Complex Laplace determinant `detC` with multilinearity, alternating, row elimination,
  singularity (`detC_eq_zero_of_mulVec_eq_zero`), and Cramer/adjugate (`mul_adjC`).
* Polynomial determinant `detPoly`, formal Jacobi derivative formula (`detPoly_deriv`),
  exact Faddeev–LeVerrier correctness (`charpoly_eq_charPolyDet`, `charpoly_isCharpoly`,
  `charpoly_root_of_eigen`), and Newton's Identities (`newtonGirard_eq_charpoly`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 4. Determinant, Adjugate, Faddeev–LeVerrier = `det(xI - M)`, & Newton's Identities -/

/-- Matrix minor deleting row `r` and column `c` (generic over `α`, matching `qMatMinorFn`). -/
@[expose] public def matMinor {α : Type} (A : Nat → Nat → α) (r c i j : Nat) : α :=
  A (if i < r then i else i + 1) (if j < c then j else j + 1)

/-- Sign `(-1)^k` in `CComplex`. -/
@[expose] public def cSign (k : Nat) : CComplex := if k % 2 = 0 then 1 else -1

/-- Exact Laplace cofactor determinant over `CComplex`. -/
@[expose] public def detC : Nat → (Nat → Nat → CComplex) → CComplex
  | 0, _ => 1
  | n + 1, A => cSum (fun j => cSign j * A 0 j * detC n (matMinor A 0 j)) (n + 1)

public theorem cSign_succ (k : Nat) : cSign (k + 1) = -cSign k := by
  unfold cSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte]; grind

public theorem cSign_add (a b : Nat) : cSign (a + b) = cSign a * cSign b := by
  induction b with
  | zero => unfold cSign; simp; grind
  | succ k ih => rw [Nat.add_succ, cSign_succ, cSign_succ, ih]; grind

public theorem detC_congr {n : Nat} {A B : Nat → Nat → CComplex}
    (h : ∀ i j, i < n → j < n → A i j = B i j) : detC n A = detC n B := by
  induction n generalizing A B with
  | zero => rfl
  | succ m ih =>
    simp only [detC]
    apply cSum_congr; intro j hj
    rw [h 0 j (by omega) hj]
    congr 1
    apply ih; intro i j' hi hj'
    unfold matMinor
    simp only [Nat.not_lt_zero, ↓reduceIte]
    apply h (i + 1) _ (by omega)
    split <;> omega

public theorem detC_zero_col0 {n : Nat} (hn : 1 ≤ n) {A : Nat → Nat → CComplex}
    (hcol : ∀ i, i < n → A i 0 = 0) : detC n A = 0 := by
  induction n generalizing A with
  | zero => omega
  | succ m ih =>
    simp only [detC]
    rw [cSum_congr (g := fun _ => (0 : CComplex)), cSum_zero]
    intro j hj
    cases j with
    | zero => rw [hcol 0 (by omega)]; grind
    | succ j' =>
      cases m with
      | zero => omega
      | succ m' =>
        have hsub : detC (m' + 1) (matMinor A 0 (j' + 1)) = 0 := by
          apply ih (by omega)
          intro i hi
          unfold matMinor
          have hlt : 0 < j' + 1 := by omega
          simp only [Nat.not_lt_zero, ↓reduceIte, hlt]
          exact hcol (i + 1) (by omega)
        rw [hsub]; grind

/-- Replace row `r` of matrix `A` with row vector `v`. -/
@[expose] public def replaceRow {α : Type} (A : Nat → Nat → α) (r : Nat) (v : Nat → α)
    (i j : Nat) : α :=
  if i = r then v j else A i j

public theorem detC_row_add {n r : Nat} (hr : r < n) (A : Nat → Nat → CComplex)
    (u v : Nat → CComplex) :
    detC n (replaceRow A r (fun j => u j + v j)) =
      detC n (replaceRow A r u) + detC n (replaceRow A r v) := by
  induction n generalizing r A u v with
  | zero => omega
  | succ m ih =>
    cases r with
    | zero =>
      simp only [detC, ← cSum_add]
      apply cSum_congr; intro j hj
      have h0 : replaceRow A 0 (fun j => u j + v j) 0 j = u j + v j := by simp [replaceRow]
      have h1 : replaceRow A 0 u 0 j = u j := by simp [replaceRow]
      have h2 : replaceRow A 0 v 0 j = v j := by simp [replaceRow]
      have hm1 : detC m (matMinor (replaceRow A 0 (fun j => u j + v j)) 0 j) =
          detC m (matMinor A 0 j) := detC_congr fun i j' _ _ => by simp [matMinor, replaceRow]
      have hm2 : detC m (matMinor (replaceRow A 0 u) 0 j) = detC m (matMinor A 0 j) :=
        detC_congr fun i j' _ _ => by simp [matMinor, replaceRow]
      have hm3 : detC m (matMinor (replaceRow A 0 v) 0 j) = detC m (matMinor A 0 j) :=
        detC_congr fun i j' _ _ => by simp [matMinor, replaceRow]
      rw [h0, h1, h2, hm1, hm2, hm3]; grind
    | succ r' =>
      simp only [detC, ← cSum_add]
      apply cSum_congr; intro j hj
      have h0 : replaceRow A (r' + 1) (fun j => u j + v j) 0 j = A 0 j := by simp [replaceRow]
      have h1 : replaceRow A (r' + 1) u 0 j = A 0 j := by simp [replaceRow]
      have h2 : replaceRow A (r' + 1) v 0 j = A 0 j := by simp [replaceRow]
      let uj := fun j' => u (if j' < j then j' else j' + 1)
      let vj := fun j' => v (if j' < j then j' else j' + 1)
      have hm0 : detC m (matMinor (replaceRow A (r' + 1) (fun k => u k + v k)) 0 j) =
          detC m (replaceRow (matMinor A 0 j) r' (fun k => uj k + vj k)) :=
        detC_congr fun i j' _ _ => by simp [matMinor, replaceRow, uj, vj]
      have hm1 : detC m (matMinor (replaceRow A (r' + 1) u) 0 j) =
          detC m (replaceRow (matMinor A 0 j) r' uj) :=
        detC_congr fun i j' _ _ => by simp [matMinor, replaceRow, uj]
      have hm2 : detC m (matMinor (replaceRow A (r' + 1) v) 0 j) =
          detC m (replaceRow (matMinor A 0 j) r' vj) :=
        detC_congr fun i j' _ _ => by simp [matMinor, replaceRow, vj]
      rw [h0, h1, h2, hm0, hm1, hm2, ih (by omega)]; grind

public theorem detC_row_scale {n r : Nat} (hr : r < n) (A : Nat → Nat → CComplex)
    (c : CComplex) (u : Nat → CComplex) :
    detC n (replaceRow A r (fun j => c * u j)) = c * detC n (replaceRow A r u) := by
  induction n generalizing r A u with
  | zero => omega
  | succ m ih =>
    cases r with
    | zero =>
      simp only [detC, cSum_mul_left]
      apply cSum_congr; intro j hj
      have h0 : replaceRow A 0 (fun j => c * u j) 0 j = c * u j := by simp [replaceRow]
      have h1 : replaceRow A 0 u 0 j = u j := by simp [replaceRow]
      have hm1 : detC m (matMinor (replaceRow A 0 (fun j => c * u j)) 0 j) =
          detC m (matMinor A 0 j) := detC_congr fun i j' _ _ => by simp [matMinor, replaceRow]
      have hm2 : detC m (matMinor (replaceRow A 0 u) 0 j) = detC m (matMinor A 0 j) :=
        detC_congr fun i j' _ _ => by simp [matMinor, replaceRow]
      rw [h0, h1, hm1, hm2]; grind
    | succ r' =>
      simp only [detC, cSum_mul_left]
      apply cSum_congr; intro j hj
      have h0 : replaceRow A (r' + 1) (fun j => c * u j) 0 j = A 0 j := by simp [replaceRow]
      have h1 : replaceRow A (r' + 1) u 0 j = A 0 j := by simp [replaceRow]
      let uj := fun j' => u (if j' < j then j' else j' + 1)
      have hm0 : detC m (matMinor (replaceRow A (r' + 1) (fun k => c * u k)) 0 j) =
          detC m (replaceRow (matMinor A 0 j) r' (fun k => c * uj k)) :=
        detC_congr fun i j' _ _ => by simp [matMinor, replaceRow, uj]
      have hm1 : detC m (matMinor (replaceRow A (r' + 1) u) 0 j) =
          detC m (replaceRow (matMinor A 0 j) r' uj) :=
        detC_congr fun i j' _ _ => by simp [matMinor, replaceRow, uj]
      rw [h0, h1, hm0, hm1, ih (by omega)]; grind

private theorem cSum_antisym_pairs (n : Nat) (F : Nat → Nat → CComplex)
    (_hdiag : ∀ i, i < n → F i i = 0)
    (hanti : ∀ i j, i < n → j < n → F i j + F j i = 0) :
    cSum (fun i => cSum (fun j => F i j) n) n = 0 := by
  have h1 : cSum (fun i => cSum (fun j => F i j) n) n +
      cSum (fun i => cSum (fun j => F i j) n) n = 0 := by
    conv => lhs; arg 2; rw [cSum_swap]
    rw [← cSum_add]
    rw [cSum_congr (g := fun _ => (0 : CComplex)), cSum_zero]
    intro i hi
    rw [← cSum_add]
    rw [cSum_congr (g := fun _ => (0 : CComplex)), cSum_zero]
    intro j hj
    exact hanti i j hi hj
  grind

private theorem matMinor_double_comm (A : Nat → Nat → CComplex) {j k : Nat} (hjk : j < k) :
    matMinor (matMinor A 0 k) 0 j = matMinor (matMinor A 0 j) 0 (k - 1) := by
  funext i c
  unfold matMinor
  simp only [Nat.not_lt_zero, ↓reduceIte]
  congr 1
  by_cases h1 : c < j
  · have h2 : c < k := by omega
    have h3 : c < k - 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
  · by_cases h2 : c + 1 < k
    · have h3 : c < k - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    · have h3 : ¬ c < k - 1 := by omega
      have h4 : ¬ c + 1 < j := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]

public theorem detC_eq_zero_of_adj_rows_eq {n r : Nat} (hr : r + 1 < n)
    {A : Nat → Nat → CComplex} (heq : ∀ j, j < n → A r j = A (r + 1) j) :
    detC n A = 0 := by
  induction n generalizing r A with
  | zero => omega
  | succ m ih =>
    cases r with
    | zero =>
      cases m with
      | zero => omega
      | succ p =>
        let F : Nat → Nat → CComplex := fun j k =>
          if j = k then 0
          else if j < k then
            cSign j * A 0 j * (cSign (k - 1) * A 1 k *
              detC p (matMinor (matMinor A 0 j) 0 (k - 1)))
          else
            cSign j * A 0 j * (cSign k * A 1 k *
              detC p (matMinor (matMinor A 0 j) 0 k))
        have hdet : detC (p + 2) A = cSum (fun j => cSum (fun k => F j k) (p + 2)) (p + 2) := by
          simp only [detC]
          apply cSum_congr; intro j hj
          rw [cSum_mul_left]
          have hsplit : ∀ M : Nat, M ≤ p + 1 →
              cSum (fun c => cSign j * A 0 j *
                (cSign c * matMinor A 0 j 0 c * detC p (matMinor (matMinor A 0 j) 0 c))) M =
              cSum (fun k => F j k) (if M ≤ j then M else M + 1) := by
            intro M
            induction M with
            | zero => intro _; simp only [Nat.zero_le, ↓reduceIte, cSum]
            | succ t iht =>
              intro ht
              by_cases hle : t + 1 ≤ j
              · have hlt : t ≤ j := by omega
                simp only [hle, hlt, ↓reduceIte, cSum] at iht ⊢
                rw [iht (by omega)]
                congr 1
                have hne : j ≠ t := by omega
                have hnotlt : ¬ j < t := by omega
                have htlt : t < j := by omega
                simp only [F, hne, hnotlt, ↓reduceIte, matMinor, Nat.not_lt_zero, htlt]
              · by_cases htj : t = j
                · subst htj
                  have h1 : ¬ t + 1 ≤ t := by omega
                  have h2 : t ≤ t := Nat.le_refl t
                  simp only [h1, h2, ↓reduceIte, cSum] at iht ⊢
                  rw [iht (by omega)]
                  have hdiag : F t t = 0 := by simp [F]
                  have hne : t ≠ t + 1 := by omega
                  have hlt : t < t + 1 := by omega
                  have hnot : ¬ t < t := by omega
                  rw [hdiag]
                  simp only [F, hne, hlt, ↓reduceIte, Nat.add_sub_cancel, matMinor,
                    Nat.not_lt_zero, hnot]
                  grind
                · have h1 : ¬ t + 1 ≤ j := hle
                  have h2 : ¬ t ≤ j := by omega
                  simp only [h1, h2, ↓reduceIte, cSum] at iht ⊢
                  rw [iht (by omega)]
                  congr 1
                  have hne : j ≠ t + 1 := by omega
                  have hlt : j < t + 1 := by omega
                  have hnot : ¬ t < j := by omega
                  simp only [F, hne, hlt, ↓reduceIte, Nat.add_sub_cancel, matMinor,
                    Nat.not_lt_zero, hnot]
          have htop := hsplit (p + 1) (Nat.le_refl _)
          by_cases hjp : p + 1 ≤ j
          · have hjeq : j = p + 1 := by omega
            subst hjeq
            simp only [Nat.le_refl, ↓reduceIte] at htop
            rw [htop]
            change cSum (fun k => F (p + 1) k) (p + 1) =
              cSum (fun k => F (p + 1) k) (p + 1) + F (p + 1) (p + 1)
            have hd0 : F (p + 1) (p + 1) = 0 := by simp [F]
            rw [hd0]; grind
          · simp only [hjp, ↓reduceIte] at htop
            exact htop
        rw [hdet]
        apply cSum_antisym_pairs (p + 2) F (fun i _ => by simp [F])
        intro j k hj hk
        by_cases hjk : j = k
        · subst hjk; simp [F]; grind
        · by_cases hlt : j < k
          · have hne1 : j ≠ k := hjk
            have hne2 : k ≠ j := Ne.symm hjk
            have hnot : ¬ k < j := by omega
            simp only [F, hne1, hne2, hlt, hnot, ↓reduceIte]
            rw [← matMinor_double_comm A hlt, heq j hj, heq k hk]
            have hkm : k = (k - 1) + 1 := by omega
            have hs : cSign k = -cSign (k - 1) := by
              rw [hkm]; exact cSign_succ (k - 1)
            rw [hs]; grind
          · have hlt' : k < j := by omega
            have hne1 : j ≠ k := hjk
            have hne2 : k ≠ j := Ne.symm hjk
            simp only [F, hne1, hne2, hlt, hlt', ↓reduceIte]
            rw [← matMinor_double_comm A hlt', heq j hj, heq k hk]
            have hjm : j = (j - 1) + 1 := by omega
            have hs : cSign j = -cSign (j - 1) := by
              rw [hjm]; exact cSign_succ (j - 1)
            rw [hs]; grind
    | succ r' =>
      simp only [detC]
      rw [cSum_congr (g := fun _ => (0 : CComplex)), cSum_zero]
      intro j hj
      have hsub : detC m (matMinor A 0 j) = 0 := by
        apply ih (r := r') (by omega)
        intro j' hj'
        unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
        apply heq; split <;> omega
      rw [hsub]; grind

/-- Swap rows `r` and `s` of matrix `A`. -/
@[expose] public def swapRows {α : Type} (A : Nat → Nat → α) (r s i j : Nat) : α :=
  if i = r then A s j else if i = s then A r j else A i j

public theorem detC_swap_adj_rows {n r : Nat} (hr : r + 1 < n) (A : Nat → Nat → CComplex) :
    detC n (swapRows A r (r + 1)) = -detC n A := by
  let u := fun j => A r j
  let v := fun j => A (r + 1) j
  let B := replaceRow (replaceRow A r (fun j => u j + v j)) (r + 1) (fun j => u j + v j)
  have hB0 : detC n B = 0 := detC_eq_zero_of_adj_rows_eq hr (fun j _ => by
    simp [B, replaceRow])
  have hB1 : detC n B =
      detC n (replaceRow (replaceRow A r u) (r + 1) (fun j => u j + v j)) +
      detC n (replaceRow (replaceRow A r v) (r + 1) (fun j => u j + v j)) := by
    have hcomm : B =
        replaceRow (replaceRow A (r + 1) (fun j => u j + v j)) r (fun j => u j + v j) := by
      funext i j; simp only [B, replaceRow]
      by_cases h1 : i = r + 1 <;> by_cases h2 : i = r <;> (simp [h1, h2]; try omega)
    rw [hcomm, detC_row_add (by omega)]
    congr 1 <;> apply detC_congr <;> intro i j _ _ <;>
      (simp only [replaceRow]
       by_cases h1 : i = r <;> by_cases h2 : i = r + 1 <;> (simp [h1, h2]; try omega))
  rw [hB1, detC_row_add hr, detC_row_add hr] at hB0
  have huu : detC n (replaceRow (replaceRow A r u) (r + 1) u) = 0 :=
    detC_eq_zero_of_adj_rows_eq hr (fun j _ => by
      simp [replaceRow])
  have hvv : detC n (replaceRow (replaceRow A r v) (r + 1) v) = 0 :=
    detC_eq_zero_of_adj_rows_eq hr (fun j _ => by
      simp [replaceRow])
  have huv : detC n (replaceRow (replaceRow A r u) (r + 1) v) = detC n A :=
    detC_congr fun i j _ _ => by
      simp only [replaceRow, u, v]
      by_cases h1 : i = r + 1
      · subst h1; simp
      · by_cases h2 : i = r <;> simp [h1, h2]
  have hvu : detC n (replaceRow (replaceRow A r v) (r + 1) u) = detC n (swapRows A r (r + 1)) :=
    detC_congr fun i j _ _ => by
      simp only [replaceRow, swapRows, u, v]
      by_cases h1 : i = r
      · subst i; simp
      · by_cases h2 : i = r + 1 <;> simp [h1, h2]
  rw [huu, hvv, huv, hvu] at hB0; grind

/-- Cyclic row rotation moving row `r` to row `0` (preserving order of rows `0..r-1`). -/
@[expose] public def moveRowTo0 {α : Type} (A : Nat → Nat → α) (r i j : Nat) : α :=
  if i = 0 then A r j else if i ≤ r then A (i - 1) j else A i j

public theorem detC_moveRowTo0 {n r : Nat} (hr : r < n) (A : Nat → Nat → CComplex) :
    detC n (moveRowTo0 A r) = cSign r * detC n A := by
  induction r generalizing A with
  | zero =>
    have heq : detC n (moveRowTo0 A 0) = detC n A := detC_congr fun i j _ _ => by
      cases i <;> simp [moveRowTo0]
    rw [heq]; unfold cSign; simp; grind
  | succ k ih =>
    have hstep : moveRowTo0 A (k + 1) = moveRowTo0 (swapRows A k (k + 1)) k := by
      funext i j
      simp only [moveRowTo0, swapRows]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hik : i ≤ k
        · have hik1 : i ≤ k + 1 := by omega
          have hne1 : i - 1 ≠ k := by omega
          have hne2 : i - 1 ≠ k + 1 := by omega
          simp [hi0, hik, hik1, hne1, hne2]
        · by_cases hik1 : i = k + 1
          · subst i
            have hne : k + 1 ≠ k := by omega
            have hle : k + 1 ≤ k + 1 := Nat.le_refl _
            simp only [hi0, hik, hne, hle, ↓reduceIte, Nat.add_sub_cancel]
          · have hnot : ¬ i ≤ k + 1 := by omega
            have hne1 : i ≠ k := by omega
            simp [hi0, hik, hnot, hne1, hik1]
    rw [hstep, ih (by omega), detC_swap_adj_rows hr, cSign_succ]; grind

public theorem detC_swap_rows {n r s : Nat} (hr : r < n) (hs : s < n) (hne : r ≠ s)
    (A : Nat → Nat → CComplex) :
    detC n (swapRows A r s) = -detC n A := by
  suffices ∀ d r s, r < n → s < n → r < s → s - r = d →
      detC n (swapRows A r s) = -detC n A by
    by_cases hlt : r < s
    · exact this (s - r) r s hr hs hlt rfl
    · have hgt : s < r := by omega
      have hcomm : swapRows A r s = swapRows A s r := by
        funext i j; simp only [swapRows]
        by_cases h1 : i = r <;> by_cases h2 : i = s <;> (simp [h1, h2]; try omega)
      rw [hcomm]; exact this (r - s) s r hs hr hgt rfl
  intro d
  induction d generalizing A with
  | zero => intro _ _ _ _ hlt hd; omega
  | succ d' ih =>
    intro r s hr hs hlt hd
    cases d' with
    | zero =>
      have heq : s = r + 1 := by omega
      subst heq; exact detC_swap_adj_rows hs A
    | succ d'' =>
      have hcomp : swapRows A r s =
          swapRows (swapRows (swapRows A r (r + 1)) (r + 1) s) r (r + 1) := by
        funext i j; simp only [swapRows]
        by_cases h1 : i = r
        · subst i
          have hne2 : s ≠ r := by omega
          have hne3 : s ≠ r + 1 := by omega
          simp [hne2, hne3]
        · by_cases h2 : i = r + 1
          · subst i
            have hne3 : r + 1 ≠ s := by omega
            have hne4 : r ≠ s := by omega
            simp [hne3, hne4]
          · by_cases h3 : i = s
            · subst i; simp [h1, h2]
            · simp [h1, h2, h3]
      rw [hcomp, detC_swap_adj_rows (by omega),
        ih (swapRows A r (r + 1)) (r + 1) s (by omega) hs (by omega) (by omega),
        detC_swap_adj_rows (by omega)]
      grind

public theorem detC_eq_zero_of_eq_rows {n r s : Nat} (hr : r < n) (hs : s < n) (hne : r ≠ s)
    {A : Nat → Nat → CComplex} (heq : ∀ j, j < n → A r j = A s j) :
    detC n A = 0 := by
  have h1 := detC_swap_rows hr hs hne A
  have h2 : detC n (swapRows A r s) = detC n A := detC_congr fun i j hi hj => by
    simp only [swapRows]
    by_cases h1 : i = r
    · subst h1; simp [heq j hj]
    · by_cases h2 : i = s
      · subst h2; simp [heq j hj]
      · simp [h1, h2]
  rw [h2] at h1; grind

public theorem detC_add_row_mul {n r s : Nat} (hr : r < n) (hs : s < n) (hne : r ≠ s)
    (c : CComplex) (A : Nat → Nat → CComplex) :
    detC n (replaceRow A s (fun j => A s j + c * A r j)) = detC n A := by
  rw [detC_row_add hs, detC_row_scale hs]
  have h1 : detC n (replaceRow A s (fun j => A s j)) = detC n A :=
    detC_congr fun i j _ _ => by simp only [replaceRow]; split <;> simp [*]
  have h2 : detC n (replaceRow A s (fun j => A r j)) = 0 :=
    detC_eq_zero_of_eq_rows hr hs hne (fun j _ => by simp [replaceRow, hne])
  rw [h1, h2]; grind

/-- **Zero-Mathlib Singularity Theorem (`detC_eq_zero_of_mulVec_eq_zero`):**
if `A v = 0` for a nonzero vector `v ∈ ℂ^n`, then `det(A) = 0`. -/
public theorem detC_eq_zero_of_mulVec_eq_zero {n : Nat} {A : Nat → Nat → CComplex}
    {v : Nat → CComplex}
    (hAv : ∀ i, i < n → cSum (fun j => A i j * v j) n = 0)
    (hv : ∃ j, j < n ∧ v j ≠ 0) :
    detC n A = 0 := by
  induction n generalizing A v with
  | zero => obtain ⟨j, hj, _⟩ := hv; omega
  | succ m ih =>
    by_cases hall0 : ∀ i, i < m + 1 → A i 0 = 0
    · exact detC_zero_col0 (by omega) hall0
    · have hex : ∃ r, r < m + 1 ∧ A r 0 ≠ 0 := by
        apply Classical.byContradiction; intro hnot
        apply hall0; intro i hi
        apply Classical.byContradiction; intro hne
        exact hnot ⟨i, hi, hne⟩
      obtain ⟨r, hr, hr0⟩ := hex
      -- Swap pivot row r to row 0 (preserves A v = 0 and negates or keeps det)
      let B : Nat → Nat → CComplex := if r = 0 then A else swapRows A 0 r
      have hdetB : detC (m + 1) B = (if r = 0 then 1 else -1) * detC (m + 1) A := by
        dsimp only [B]; split
        · grind
        · rename_i hne; rw [detC_swap_rows (by omega) hr (Ne.symm hne)]; grind
      have hB0 : B 0 0 ≠ 0 := by
        dsimp only [B]; split
        · rename_i h0; subst h0; exact hr0
        · simp [swapRows, hr0]
      have hBv : ∀ i, i < m + 1 → cSum (fun j => B i j * v j) (m + 1) = 0 := by
        intro i hi; dsimp only [B]; split
        · exact hAv i hi
        · simp only [swapRows]
          by_cases h1 : i = 0
          · subst h1; simp; exact hAv r hr
          · by_cases h2 : i = r
            · subst h2; simp [h1]; exact hAv 0 (by omega)
            · simp [h1, h2]; exact hAv i hi
      -- Eliminate column 0 in rows 1..m via sequential row additions
      let elimStep : Nat → (Nat → Nat → CComplex) := fun k i j =>
        if 1 ≤ i ∧ i ≤ k then B i j - (B i 0 / B 0 0) * B 0 j else B i j
      have helimDet : ∀ k, k ≤ m → detC (m + 1) (elimStep k) = detC (m + 1) B := by
        intro k
        induction k with
        | zero =>
          intro _; apply detC_congr; intro i j _ _
          dsimp only [elimStep]
          split
          · omega
          · rfl
        | succ t iht =>
          intro ht
          have hrep : elimStep (t + 1) =
              replaceRow (elimStep t) (t + 1)
                (fun j => elimStep t (t + 1) j + (-(B (t + 1) 0 / B 0 0)) * elimStep t 0 j) := by
            funext i j; simp only [elimStep, replaceRow]
            by_cases hit : i = t + 1
            · subst hit
              have h1 : 1 ≤ t + 1 ∧ t + 1 ≤ t + 1 := by omega
              have h3 : ¬ (1 ≤ 0 ∧ 0 ≤ t) := by omega
              simp only [h1, h3, ↓reduceIte]; grind
            · by_cases hle : 1 ≤ i ∧ i ≤ t
              · have hle1 : 1 ≤ i ∧ i ≤ t + 1 := by omega
                simp only [hit, hle, hle1, ↓reduceIte]
              · have hle1 : ¬ (1 ≤ i ∧ i ≤ t + 1) := by omega
                simp only [hit, hle, hle1, ↓reduceIte]
          rw [hrep, detC_add_row_mul (by omega) (by omega) (by omega), iht (by omega)]
      let C := elimStep m
      have hC0 : ∀ i, 1 ≤ i → i < m + 1 → C i 0 = 0 := by
        intro i hi1 him
        dsimp only [C, elimStep]
        have h : 1 ≤ i ∧ i ≤ m := by omega
        simp only [h]; grind
      have hCv : ∀ i, i < m + 1 → cSum (fun j => C i j * v j) (m + 1) = 0 := by
        intro i hi
        dsimp only [C, elimStep]
        by_cases h : 1 ≤ i ∧ i ≤ m
        · simp only [h, and_self, ↓reduceIte]
          have hsplit : cSum (fun j => (B i j - (B i 0 / B 0 0) * B 0 j) * v j) (m + 1) =
              cSum (fun j => B i j * v j) (m + 1) +
              (-(B i 0 / B 0 0)) * cSum (fun j => B 0 j * v j) (m + 1) := by
            rw [cSum_mul_left, ← cSum_add]
            apply cSum_congr; intro j _; grind
          rw [hsplit, hBv i hi, hBv 0 (by omega)]; grind
        · simp only [h, ↓reduceIte]; exact hBv i hi
      -- Now C has C i 0 = 0 for all i ≥ 1; expand detC (m + 1) C along row 0
      have hdetC_eq : detC (m + 1) C = B 0 0 * detC m (matMinor C 0 0) := by
        simp only [detC]
        rw [cSum_single _ (idx := 0) (by omega)]
        · have hC00 : C 0 0 = B 0 0 := by simp [C, elimStep]
          have hs0 : cSign 0 = 1 := rfl
          rw [hC00, hs0]; grind
        · intro j hj hne
          cases m with
          | zero => omega
          | succ m' =>
            have hcol : detC (m' + 1) (matMinor C 0 j) = 0 := by
              apply detC_zero_col0 (by omega)
              intro i hi
              unfold matMinor
              have hjpos : 0 < j := by omega
              simp only [Nat.not_lt_zero, ↓reduceIte, hjpos]
              exact hC0 (i + 1) (by omega) (by omega)
            rw [hcol]; grind
      have htail_v : ∃ j, j < m ∧ v (j + 1) ≠ 0 := by
        obtain ⟨j0, hj0, hv0⟩ := hv
        cases j0 with
        | zero =>
          apply Classical.byContradiction; intro hnot
          have hall : ∀ j, j < m → v (j + 1) = 0 := fun j hj =>
            Classical.byContradiction fun hne => hnot ⟨j, hj, hne⟩
          have hrow0 := hBv 0 (by omega)
          rw [cSum_single _ (idx := 0) (by omega)] at hrow0
          · rcases CComplex.cMul_eq_zero_iff.mp hrow0 with h1 | h2
            · exact hB0 h1
            · exact hv0 h2
          · intro j hj hne
            cases j with
            | zero => exact absurd rfl hne
            | succ j' => rw [hall j' (by omega)]; grind
        | succ j' => exact ⟨j', by omega, hv0⟩
      have hsub_zero : detC m (matMinor C 0 0) = 0 := by
        apply ih (v := fun j => v (j + 1)) _ htail_v
        intro i hi
        have hrow := hCv (i + 1) (by omega)
        have hsplit : ∀ k, cSum (fun j => C (i + 1) j * v j) (k + 1) =
            C (i + 1) 0 * v 0 + cSum (fun j => matMinor C 0 0 i j * v (j + 1)) k := by
          intro k
          induction k with
          | zero => simp only [cSum]; grind
          | succ t iht =>
            change cSum (fun j => C (i + 1) j * v j) (t + 1) + C (i + 1) (t + 1) * v (t + 1) =
              C (i + 1) 0 * v 0 + (cSum (fun j => matMinor C 0 0 i j * v (j + 1)) t +
                matMinor C 0 0 i t * v (t + 1))
            rw [iht]
            have hm : matMinor C 0 0 i t = C (i + 1) (t + 1) := by
              unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
            rw [hm]; grind
        rw [hsplit m, hC0 (i + 1) (by omega) (by omega)] at hrow
        grind
      have hCzero : detC (m + 1) C = 0 := by rw [hdetC_eq, hsub_zero]; grind
      rw [helimDet m (Nat.le_refl m)] at hCzero
      rw [hdetB] at hCzero
      split at hCzero <;> grind

/-- Adjugate matrix over `CComplex`: `(adjC n A)_{i, j} = (-1)^{i+j} det(minor j i A)`. -/
@[expose] public def adjC (n : Nat) (A : Nat → Nat → CComplex) (i j : Nat) : CComplex :=
  match n with
  | 0 => 0
  | m + 1 => cSign (i + j) * detC m (matMinor A j i)

/-- **Exact Cramer / Adjugate Identity over `CComplex`:**
`(A * adjC n A)_{i, j} = δ_{i, j} * detC n A`. -/
public theorem mul_adjC {n : Nat} (A : Nat → Nat → CComplex) {i j : Nat} (hi : i < n) (hj : j < n) :
    cSum (fun k => A i k * adjC n A k j) n = if i = j then detC n A else 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hexpand : cSum (fun k => A i k * adjC (m + 1) A k j) (m + 1) =
        detC (m + 1) (replaceRow A j (fun k => A i k)) := by
      have hmov := detC_moveRowTo0 hj (replaceRow A j (fun k => A i k))
      have hdet0 : detC (m + 1) (moveRowTo0 (replaceRow A j (fun k => A i k)) j) =
          cSum (fun k => cSign k * A i k * detC m (matMinor A j k)) (m + 1) := by
        simp only [detC]
        apply cSum_congr; intro k hk
        have hrow0 : moveRowTo0 (replaceRow A j (fun c => A i c)) j 0 k = A i k := by
          simp [moveRowTo0, replaceRow]
        have hmin : detC m (matMinor (moveRowTo0 (replaceRow A j (fun c => A i c)) j) 0 k) =
            detC m (matMinor A j k) := by
          apply detC_congr; intro r c hr hc
          simp only [matMinor, moveRowTo0, replaceRow, Nat.not_lt_zero, ↓reduceIte]
          by_cases hlt : r < j
          · have h2 : r + 1 ≤ j := by omega
            have h3 : r ≠ j := by omega
            simp [h2, hlt, h3]
          · have h2 : ¬ r + 1 ≤ j := by omega
            have h3 : r + 1 ≠ j := by omega
            simp [h2, hlt, h3]
        rw [hrow0, hmin]
      rw [hdet0] at hmov
      have hsign2 : cSign j * cSign j = 1 := by unfold cSign; split <;> grind
      have hmul : cSign j * cSum (fun k => cSign k * A i k * detC m (matMinor A j k)) (m + 1) =
          detC (m + 1) (replaceRow A j (fun k => A i k)) := by
        rw [hmov]; grind
      rw [← hmul, cSum_mul_left]
      apply cSum_congr; intro k hk
      simp only [adjC, cSign_add]; grind
    rw [hexpand]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact detC_congr fun r c _ _ => by simp only [replaceRow]; split <;> simp [*]
    · simp only [hij, ↓reduceIte]
      exact detC_eq_zero_of_eq_rows hi hj hij (fun c _ => by simp [replaceRow, hij])

/-! ### Polynomial Determinants, Formal Derivative, & Faddeev–LeVerrier = `det(xI - M)` -/

/-- Exact polynomial sum `∑_{k < n} f k` in `Q[x]`. -/
@[expose] public def pSum (f : Nat → FmpqPoly) : Nat → FmpqPoly
  | 0 => []
  | n + 1 => qPolyAdd (pSum f n) (f n)

public theorem evalQPolyComplex_pSum (f : Nat → FmpqPoly) (n : Nat) (z : CComplex) :
    evalQPolyComplex (pSum f n) z = cSum (fun j => evalQPolyComplex (f j) z) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pSum, cSum, evalQPolyComplex_add, ih]; rfl

/-- Formal derivative of `FmpqPoly`. -/
@[expose] public def qPolyDerivAux (idx : Nat) : FmpqPoly → FmpqPoly
  | [] => []
  | c :: cs => ((idx : Rat) * c) :: qPolyDerivAux (idx + 1) cs

@[expose] public def qPolyDeriv : FmpqPoly → FmpqPoly
  | [] => []
  | _ :: cs => qPolyNormalise (qPolyDerivAux 1 cs)

/-- Coefficient-extensionality for `FmpqPoly`: equal evaluations at all `x : CReal` imply
equal coefficients `p.getD i 0 = q.getD i 0` and equal `qPolyNormalise`! -/
public theorem qPoly_getD_eq_of_eval_real {p q : FmpqPoly}
    (heval : ∀ x : CReal, evalQPolyReal p x = evalQPolyReal q x) (i : Nat) :
    p.getD i 0 = q.getD i 0 := by
  let n := max p.length q.length
  let p' : List CReal := (p ++ List.replicate (n - p.length) (0 : Rat)).map CReal.ofRat
  let q' : List CReal := (q ++ List.replicate (n - q.length) (0 : Rat)).map CReal.ofRat
  have hpad : ∀ (a : FmpqPoly) (k : Nat) (x : CReal),
      evalRealPoly ((a ++ List.replicate k (0 : Rat)).map CReal.ofRat) x = evalQPolyReal a x := by
    intro a k x
    induction a with
    | nil =>
      simp only [List.nil_append, evalQPolyReal, List.map_nil, evalRealPoly]
      induction k with
      | zero => rfl
      | succ t iht => simp only [List.replicate_succ, List.map_cons, evalRealPoly, iht]; grind
    | cons c cs ih =>
      simp only [List.cons_append, List.map_cons, evalRealPoly, evalQPolyReal] at ih ⊢
      rw [ih]
  have hlen : p'.length = q'.length := by
    simp only [p', q', List.length_map, List.length_append, List.length_replicate, n]; omega
  have heq : p' = q' := evalRealPoly_eq_iff_coeffs_eq hlen (fun x => by
    rw [hpad, hpad, heval x])
  have hget : p'.getD i 0 = q'.getD i 0 := congrArg (fun l => l.getD i 0) heq
  have hgetPad : ∀ (a : FmpqPoly) (k j : Nat),
      ((a ++ List.replicate k (0 : Rat)).map CReal.ofRat).getD j 0 = CReal.ofRat (a.getD j 0) := by
    intro a k j
    induction a generalizing j with
    | nil =>
      simp only [List.nil_append, List.getD_nil]
      induction k generalizing j with
      | zero => rfl
      | succ t iht =>
        cases j with
        | zero => rfl
        | succ j' => exact iht j'
    | cons c cs ih =>
      cases j with
      | zero => rfl
      | succ j' => exact ih j'
  rw [hgetPad, hgetPad] at hget
  exact CReal.ofRat_inj.mp hget

public theorem qPolyNormalise_eq_of_getD {p q : FmpqPoly}
    (h : ∀ i : Nat, p.getD i 0 = q.getD i 0) : qPolyNormalise p = qPolyNormalise q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b bs ih =>
      have hb0 : b = 0 := (h 0).symm
      have hbs : qPolyNormalise bs = [] := (ih (fun i => h (i + 1))).symm
      simp only [qPolyNormalise, hbs, hb0, ↓reduceIte]
  | cons a as ih =>
    cases q with
    | nil =>
      have ha0 : a = 0 := h 0
      have has : qPolyNormalise as = [] := ih (q := []) (fun i => h (i + 1))
      simp only [qPolyNormalise, has, ha0, ↓reduceIte]
    | cons b bs =>
      have hab : a = b := h 0
      have htail := ih (fun i => h (i + 1))
      simp only [qPolyNormalise, hab, htail]

public theorem qPoly_normalise_eq_of_eval_complex {p q : FmpqPoly}
    (heval : ∀ z : CComplex, evalQPolyComplex p z = evalQPolyComplex q z) :
    qPolyNormalise p = qPolyNormalise q := by
  apply qPolyNormalise_eq_of_getD
  apply qPoly_getD_eq_of_eval_real
  intro x
  have h := heval (CComplex.ofReal x)
  rw [evalQPolyComplex_ofReal, evalQPolyComplex_ofReal] at h
  exact congrArg Prod.fst h

private theorem qPolyNormalise_getD (p : FmpqPoly) (i : Nat) :
    (qPolyNormalise p).getD i 0 = p.getD i 0 :=
  qPoly_getD_eq_of_eval_real (fun x => evalQPolyReal_normalise p x) i

public theorem qPolyDeriv_getD (p : FmpqPoly) (i : Nat) :
    (qPolyDeriv p).getD i 0 = ((i + 1 : Nat) : Rat) * p.getD (i + 1) 0 := by
  cases p with
  | nil => simp [qPolyDeriv]
  | cons c cs =>
    simp only [qPolyDeriv, qPolyNormalise_getD, List.getD_cons_succ]
    suffices ∀ (k : Nat) (l : FmpqPoly) (j : Nat),
        (qPolyDerivAux k l).getD j 0 = ((k + j : Nat) : Rat) * l.getD j 0 by
      simpa [Nat.add_comm] using this 1 cs i
    intro k l
    induction l generalizing k with
    | nil => intro j; simp [qPolyDerivAux]
    | cons a as ih =>
      intro j
      cases j with
      | zero => simp [qPolyDerivAux]
      | succ j' =>
        simp only [qPolyDerivAux, List.getD_cons_succ]
        rw [ih (k + 1) j']
        congr 1; congr 1; omega

public theorem qPolyAdd_getD (a b : FmpqPoly) (i : Nat) :
    (qPolyAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  unfold qPolyAdd; rw [qPolyNormalise_getD]
  induction a generalizing b i with
  | nil => simp [qPolyAddRaw]; grind
  | cons u us ih =>
    cases b with
    | nil => simp [qPolyAddRaw]; grind
    | cons v vs =>
      cases i with
      | zero => rfl
      | succ j => exact ih vs j

public theorem qPolyScale_getD (c : Rat) (p : FmpqPoly) (i : Nat) :
    (qPolyScale c p).getD i 0 = c * p.getD i 0 := by
  unfold qPolyScale; rw [qPolyNormalise_getD]
  induction p generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

public theorem qPolyDeriv_normalise (p : FmpqPoly) :
    qPolyDeriv (qPolyNormalise p) = qPolyDeriv p := by
  have hnorm : qPolyIsNormal (qPolyDeriv (qPolyNormalise p)) ∧ qPolyIsNormal (qPolyDeriv p) := by
    have hn : ∀ a : FmpqPoly, qPolyNormalise (qPolyNormalise a) = qPolyNormalise a := fun a =>
      qPolyNormalise_eq_of_getD (qPolyNormalise_getD a)
    constructor
    · unfold qPolyIsNormal qPolyDeriv; split
      · rfl
      · exact (hn _).symm
    · unfold qPolyIsNormal qPolyDeriv; split
      · rfl
      · exact (hn _).symm
  rw [hnorm.1, hnorm.2]
  apply qPolyNormalise_eq_of_getD; intro i
  rw [qPolyDeriv_getD, qPolyDeriv_getD, qPolyNormalise_getD]

public theorem qPolyDeriv_add (a b : FmpqPoly) :
    qPolyDeriv (qPolyAdd a b) = qPolyAdd (qPolyDeriv a) (qPolyDeriv b) := by
  have hn : ∀ p : FmpqPoly, qPolyNormalise (qPolyNormalise p) = qPolyNormalise p := fun p =>
    qPolyNormalise_eq_of_getD (qPolyNormalise_getD p)
  have h1 : qPolyIsNormal (qPolyDeriv (qPolyAdd a b)) := by
    unfold qPolyIsNormal qPolyDeriv; split
    · rfl
    · exact (hn _).symm
  have h2 : qPolyIsNormal (qPolyAdd (qPolyDeriv a) (qPolyDeriv b)) := by
    unfold qPolyIsNormal qPolyAdd; exact (hn _).symm
  rw [h1, h2]
  apply qPolyNormalise_eq_of_getD; intro i
  rw [qPolyDeriv_getD, qPolyAdd_getD, qPolyAdd_getD, qPolyDeriv_getD, qPolyDeriv_getD]; grind

public theorem qPolyDeriv_scale (c : Rat) (p : FmpqPoly) :
    qPolyDeriv (qPolyScale c p) = qPolyScale c (qPolyDeriv p) := by
  have hn : ∀ a : FmpqPoly, qPolyNormalise (qPolyNormalise a) = qPolyNormalise a := fun a =>
    qPolyNormalise_eq_of_getD (qPolyNormalise_getD a)
  have h1 : qPolyIsNormal (qPolyDeriv (qPolyScale c p)) := by
    unfold qPolyIsNormal qPolyDeriv; split
    · rfl
    · exact (hn _).symm
  have h2 : qPolyIsNormal (qPolyScale c (qPolyDeriv p)) := by
    unfold qPolyIsNormal qPolyScale; exact (hn _).symm
  rw [h1, h2]
  apply qPolyNormalise_eq_of_getD; intro i
  rw [qPolyDeriv_getD, qPolyScale_getD, qPolyScale_getD, qPolyDeriv_getD]; grind

public theorem qPolyDeriv_cons (c : Rat) (p : FmpqPoly) :
    qPolyDeriv (c :: p) = qPolyAdd p (0 :: qPolyDeriv p) := by
  have hn : ∀ a : FmpqPoly, qPolyNormalise (qPolyNormalise a) = qPolyNormalise a := fun a =>
    qPolyNormalise_eq_of_getD (qPolyNormalise_getD a)
  have h1 : qPolyIsNormal (qPolyDeriv (c :: p)) := by
    unfold qPolyIsNormal qPolyDeriv; exact (hn _).symm
  have h2 : qPolyIsNormal (qPolyAdd p (0 :: qPolyDeriv p)) := by
    unfold qPolyIsNormal qPolyAdd; exact (hn _).symm
  rw [h1, h2]
  apply qPolyNormalise_eq_of_getD; intro i
  rw [qPolyDeriv_getD, qPolyAdd_getD]
  cases i with
  | zero => simp; grind
  | succ j =>
    simp only [List.getD_cons_succ, qPolyDeriv_getD]
    have hcast : ((j + 1 + 1 : Nat) : Rat) = 1 + ((j + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]; grind
    rw [hcast]; grind

public theorem qPolyDeriv_mul (a b : FmpqPoly) :
    qPolyDeriv (qPolyMul a b) =
      qPolyAdd (qPolyMul (qPolyDeriv a) b) (qPolyMul a (qPolyDeriv b)) := by
  unfold qPolyMul
  rw [qPolyDeriv_normalise]
  induction a with
  | nil =>
    simp only [qPolyMulRaw, qPolyDeriv, qPolyNormalise, qPolyAdd, qPolyAddRaw]
  | cons c cs ih =>
    have hm : qPolyMulRaw (c :: cs) b =
        qPolyAddRaw (b.map fun x => c * x) (0 :: qPolyMulRaw cs b) := rfl
    have heq1 : qPolyDeriv (qPolyMulRaw (c :: cs) b) =
        qPolyAdd (qPolyScale c (qPolyDeriv b))
          (qPolyAdd (qPolyMulRaw cs b) (0 :: qPolyDeriv (qPolyMulRaw cs b))) := by
      have hadd : qPolyNormalise (qPolyMulRaw (c :: cs) b) =
          qPolyAdd (qPolyScale c b) (0 :: qPolyMulRaw cs b) := by
        apply qPoly_normalise_eq_of_eval_complex; intro z
        rw [hm]
        have hrhs : evalQPolyComplex (qPolyAddRaw (qPolyScale c b) (0 :: qPolyMulRaw cs b)) z =
            CComplex.ofRat c * evalQPolyComplex b z +
              evalQPolyComplex (0 :: qPolyMulRaw cs b) z := by
          rw [← evalQPolyComplex_normalise]
          exact (evalQPolyComplex_add _ _ z).trans (by rw [evalQPolyComplex_scale]; rfl)
        have ha : evalQPolyComplex (qPolyAddRaw (b.map fun x => c * x) (0 :: qPolyMulRaw cs b)) z =
            evalQPolyComplex (b.map fun x => c * x) z +
              evalQPolyComplex (0 :: qPolyMulRaw cs b) z := by
          rw [← evalQPolyComplex_normalise]; exact evalQPolyComplex_add _ _ z
        have hs : evalQPolyComplex (b.map fun x => c * x) z =
            CComplex.ofRat c * evalQPolyComplex b z := by
          rw [← evalQPolyComplex_normalise]; exact evalQPolyComplex_scale c b z
        rw [ha, hs, ← hrhs]
      rw [← qPolyDeriv_normalise (qPolyMulRaw (c :: cs) b), hadd, qPolyDeriv_add,
        qPolyDeriv_scale, qPolyDeriv_cons]
    rw [heq1, ih]
    have hnorm : ∀ p : FmpqPoly, qPolyNormalise (qPolyNormalise p) = qPolyNormalise p := fun p =>
      qPolyNormalise_eq_of_getD (qPolyNormalise_getD p)
    have hL : qPolyIsNormal (qPolyAdd (qPolyScale c (qPolyDeriv b))
        (qPolyAdd (qPolyMulRaw cs b)
          (0 :: qPolyAdd (qPolyNormalise (qPolyMulRaw (qPolyDeriv cs) b))
            (qPolyNormalise (qPolyMulRaw cs (qPolyDeriv b)))))) := by
      unfold qPolyIsNormal qPolyAdd; exact (hnorm _).symm
    have hR : qPolyIsNormal (qPolyAdd (qPolyNormalise (qPolyMulRaw (qPolyDeriv (c :: cs)) b))
        (qPolyNormalise (qPolyMulRaw (c :: cs) (qPolyDeriv b)))) := by
      unfold qPolyIsNormal qPolyAdd; exact (hnorm _).symm
    rw [hL, hR]
    apply qPoly_normalise_eq_of_eval_complex; intro z
    rw [qPolyDeriv_cons]
    have h0mul : ∀ p : FmpqPoly,
        evalQPolyComplex (0 :: p) z = z * evalQPolyComplex p z := fun p => by
      change (0 : CComplex) + z * evalQPolyComplex p z = _; grind
    have hm1 : ∀ x y : FmpqPoly, evalQPolyComplex (qPolyNormalise (qPolyMulRaw x y)) z =
        evalQPolyComplex x z * evalQPolyComplex y z := fun x y => evalQPolyComplex_mul x y z
    have hm2 : ∀ x y : FmpqPoly, evalQPolyComplex (qPolyMulRaw x y) z =
        evalQPolyComplex x z * evalQPolyComplex y z := fun x y => by
      rw [← evalQPolyComplex_normalise]; exact evalQPolyComplex_mul x y z
    have hcons : evalQPolyComplex (c :: cs) z = CComplex.ofRat c + z * evalQPolyComplex cs z := rfl
    simp only [evalQPolyComplex_add, evalQPolyComplex_scale, h0mul, hm1, hm2, hcons]
    grind

/-- Exact Laplace polynomial determinant `detPoly n A ∈ Q[x]` for `A : Nat → Nat → FmpqPoly`. -/
@[expose] public def detPoly : Nat → (Nat → Nat → FmpqPoly) → FmpqPoly
  | 0, _ => [1]
  | n + 1, A =>
    pSum (fun j =>
      let s : Rat := if j % 2 = 0 then 1 else -1
      qPolyScale s (qPolyMul (A 0 j) (detPoly n (matMinor A 0 j)))) (n + 1)

public theorem detPoly_evalC (n : Nat) (A : Nat → Nat → FmpqPoly) (z : CComplex) :
    evalQPolyComplex (detPoly n A) z = detC n (fun i j => evalQPolyComplex (A i j) z) := by
  induction n generalizing A with
  | zero =>
    simp only [detPoly, detC]
    change (1 : CComplex) + z * 0 = 1; grind
  | succ m ih =>
    simp only [detPoly, detC, evalQPolyComplex_pSum]
    apply cSum_congr; intro j hj
    rw [evalQPolyComplex_scale, evalQPolyComplex_mul, ih]
    have hs : CComplex.ofRat (if j % 2 = 0 then 1 else -1) = cSign j := by
      unfold cSign; split
      · rfl
      · exact CComplex.ofRat_neg 1
    change CComplex.ofRat (if j % 2 = 0 then 1 else -1) *
        (evalQPolyComplex (A 0 j) z * _) = _
    rw [hs]
    exact (CComplex.cMul_assoc ..).symm

public theorem detPoly_congr {n : Nat} {A B : Nat → Nat → FmpqPoly}
    (h : ∀ i j, i < n → j < n → A i j = B i j) : detPoly n A = detPoly n B := by
  induction n generalizing A B with
  | zero => rfl
  | succ m ih =>
    simp only [detPoly]
    have hcongr : ∀ k, k ≤ m + 1 →
        pSum (fun j => qPolyScale (if j % 2 = 0 then 1 else -1)
            (qPolyMul (A 0 j) (detPoly m (matMinor A 0 j)))) k =
        pSum (fun j => qPolyScale (if j % 2 = 0 then 1 else -1)
            (qPolyMul (B 0 j) (detPoly m (matMinor B 0 j)))) k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        simp only [pSum, iht (by omega), h 0 t (by omega) (by omega)]
        congr 2; congr 1
        apply ih; intro i j hi hj
        unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
        apply h (i + 1) _ (by omega); split <;> omega
    exact hcongr (m + 1) (Nat.le_refl _)

/-- **Formal Jacobi Determinant-Derivative Formula (`detPoly_deriv`):**
`(det A)' = ∑_{r < n} det (replaceRow A r (A'_r))` (purely algebraic over `Q[x]`). -/
public theorem detPoly_deriv (n : Nat) (A : Nat → Nat → FmpqPoly) :
    qPolyNormalise (qPolyDeriv (detPoly n A)) =
      qPolyNormalise
        (pSum (fun r => detPoly n (replaceRow A r (fun j => qPolyDeriv (A r j)))) n) := by
  apply qPoly_normalise_eq_of_eval_complex; intro z
  induction n generalizing A with
  | zero => simp [detPoly, qPolyDeriv, pSum]; rfl
  | succ m ih =>
    have hpSumDeriv : ∀ (f : Nat → FmpqPoly) (k : Nat),
        qPolyDeriv (pSum f k) = pSum (fun j => qPolyDeriv (f j)) k := by
      intro f k
      induction k with
      | zero => rfl
      | succ t iht => simp only [pSum, qPolyDeriv_add, iht]
    simp only [detPoly, hpSumDeriv, evalQPolyComplex_pSum]
    have hL : cSum (fun j =>
          evalQPolyComplex (qPolyDeriv (qPolyScale (if j % 2 = 0 then 1 else -1)
            (qPolyMul (A 0 j) (detPoly m (matMinor A 0 j))))) z) (m + 1) =
        cSum (fun j =>
          cSign j * evalQPolyComplex (qPolyDeriv (A 0 j)) z *
            detC m (fun i c => evalQPolyComplex (matMinor A 0 j i c) z)) (m + 1) +
        cSum (fun r => cSum (fun j =>
          cSign j * evalQPolyComplex (A 0 j) z *
            detC m (fun i c => evalQPolyComplex
              (replaceRow (matMinor A 0 j) r (fun c' => qPolyDeriv (matMinor A 0 j r c')) i c) z))
          (m + 1)) m := by
      conv => rhs; arg 2; rw [cSum_swap]
      rw [← cSum_add]
      apply cSum_congr; intro j hj
      rw [qPolyDeriv_scale, qPolyDeriv_mul, evalQPolyComplex_scale, evalQPolyComplex_add,
        evalQPolyComplex_mul, evalQPolyComplex_mul, detPoly_evalC]
      have hih := ih (matMinor A 0 j)
      rw [evalQPolyComplex_pSum] at hih
      change CComplex.ofRat _ * (evalQPolyComplex (qPolyDeriv (A 0 j)) z * _ +
          evalQPolyComplex (A 0 j) z * _) = _
      rw [hih, cSum_mul_left]
      have hmul : CComplex.ofRat (if j % 2 = 0 then 1 else -1) *
          (evalQPolyComplex (qPolyDeriv (A 0 j)) z *
            detC m (fun i j_1 => evalQPolyComplex (matMinor A 0 j i j_1) z) +
          cSum (fun r => evalQPolyComplex (A 0 j) z *
            evalQPolyComplex (detPoly m (replaceRow (matMinor A 0 j) r
              (fun c' => qPolyDeriv (matMinor A 0 j r c')))) z) m) =
        CComplex.ofRat (if j % 2 = 0 then 1 else -1) *
          evalQPolyComplex (qPolyDeriv (A 0 j)) z *
            detC m (fun i j_1 => evalQPolyComplex (matMinor A 0 j i j_1) z) +
        cSum (fun r => CComplex.ofRat (if j % 2 = 0 then 1 else -1) *
          (evalQPolyComplex (A 0 j) z *
            evalQPolyComplex (detPoly m (replaceRow (matMinor A 0 j) r
              (fun c' => qPolyDeriv (matMinor A 0 j r c')))) z)) m := by
        have hdist : ∀ a b c : CComplex, a * (b + c) = a * b + a * c := fun _ _ _ => by grind
        have hassoc : ∀ a b c : CComplex, a * (b * c) = a * b * c := fun _ _ _ => by grind
        rw [hdist, hassoc, cSum_mul_left]
      rw [hmul]
      have hs : CComplex.ofRat (if j % 2 = 0 then 1 else -1) = cSign j := by
        unfold cSign; split
        · rfl
        · exact CComplex.ofRat_neg 1
      rw [hs]
      have hsub : cSum (fun r => cSign j * (evalQPolyComplex (A 0 j) z *
            evalQPolyComplex (detPoly m (replaceRow (matMinor A 0 j) r
              (fun c' => qPolyDeriv (matMinor A 0 j r c')))) z)) m =
          cSum (fun r => cSign j * evalQPolyComplex (A 0 j) z *
            detC m (fun i c => evalQPolyComplex
              (replaceRow (matMinor A 0 j) r
                (fun c' => qPolyDeriv (matMinor A 0 j r c')) i c) z)) m := by
        apply cSum_congr; intro r _; rw [detPoly_evalC]; grind
      rw [hsub]
    rw [hL]
    have hR : cSum (fun r =>
          evalQPolyComplex (detPoly (m + 1)
            (replaceRow A r (fun j => qPolyDeriv (A r j)))) z) (m + 1) =
        evalQPolyComplex (detPoly (m + 1)
          (replaceRow A 0 (fun j => qPolyDeriv (A 0 j)))) z +
        cSum (fun r =>
          evalQPolyComplex (detPoly (m + 1)
            (replaceRow A (r + 1) (fun j => qPolyDeriv (A (r + 1) j)))) z) m := by
      have hshift : ∀ (f : Nat → CComplex) (k : Nat),
          cSum f (k + 1) = f 0 + cSum (fun r => f (r + 1)) k := by
        intro f k; induction k with
        | zero => simp only [cSum]; grind
        | succ t iht =>
          change cSum f (t + 1) + f (t + 1) = f 0 + (cSum (fun r => f (r + 1)) t + f (t + 1))
          rw [iht]; grind
      exact hshift _ m
    have hR0 : cSum (fun r => cSum (fun j_1 =>
          evalQPolyComplex (qPolyScale (if j_1 % 2 = 0 then 1 else -1)
            (qPolyMul (replaceRow A r (fun j_2 => qPolyDeriv (A r j_2)) 0 j_1)
              (detPoly m (matMinor (replaceRow A r fun j_2 => qPolyDeriv (A r j_2)) 0 j_1)))) z)
          (m + 1)) (m + 1) =
        cSum (fun r => evalQPolyComplex (detPoly (m + 1)
          (replaceRow A r fun j => qPolyDeriv (A r j))) z) (m + 1) :=
      cSum_congr fun r _ => by simp only [detPoly, evalQPolyComplex_pSum]
    rw [hR0, hR]
    congr 1
    · rw [detPoly_evalC]; simp only [detC]
      apply cSum_congr; intro j hj
      have h0 : replaceRow A 0 (fun c => qPolyDeriv (A 0 c)) 0 j = qPolyDeriv (A 0 j) := by
        simp [replaceRow]
      rw [h0]; congr 1
    · apply cSum_congr; intro r hr
      rw [detPoly_evalC]; simp only [detC]
      apply cSum_congr; intro j hj
      have h0 : replaceRow A (r + 1) (fun c => qPolyDeriv (A (r + 1) c)) 0 j = A 0 j := by
        simp [replaceRow]
      rw [h0]; congr 1
      apply detC_congr; intro i c _ _
      simp only [matMinor, replaceRow, Nat.not_lt_zero, ↓reduceIte]
      by_cases hir : i = r
      · subst hir; simp
      · simp [hir]

/-- Polynomial characteristic matrix `x * I - M` over `Q[x]`. -/
@[expose] public def charMatPoly (M : FmpqMat) (i j : Nat) : FmpqPoly :=
  if i = j then [-M.get i j, 1] else [-M.get i j]

/-- Determinant characteristic polynomial `det(x * I - M) ∈ Q[x]`. -/
@[expose] public def charPolyDet (M : FmpqMat) : FmpqPoly :=
  qPolyNormalise (detPoly M.rows (charMatPoly M))

/-- Polynomial adjugate matrix `adj(x * I - M)` over `Q[x]`. -/
@[expose] public def adjCharPoly (M : FmpqMat) (i j : Nat) : FmpqPoly :=
  match M.rows with
  | 0 => []
  | m + 1 =>
    let s : Rat := if (i + j) % 2 = 0 then 1 else -1
    qPolyScale s (detPoly m (matMinor (charMatPoly M) j i))

private theorem charMatPoly_evalC (M : FmpqMat) (z : CComplex) (i j : Nat) :
    evalQPolyComplex (charMatPoly M i j) z =
      (if i = j then z else 0) - CComplex.ofRat (M.get i j) := by
  unfold charMatPoly
  split
  · change CComplex.ofRat (-M.get i j) + z * (1 + z * 0) = _; grind
  · change CComplex.ofRat (-M.get i j) + z * 0 = _; grind

public theorem charPolyDet_evalC (M : FmpqMat) (z : CComplex) :
    evalQPolyComplex (charPolyDet M) z =
      detC M.rows (fun i j => (if i = j then z else 0) - CComplex.ofRat (M.get i j)) := by
  unfold charPolyDet
  rw [evalQPolyComplex_normalise, detPoly_evalC]
  exact detC_congr fun i j _ _ => charMatPoly_evalC M z i j

private theorem adjCharPoly_evalC (M : FmpqMat) (z : CComplex) (i j : Nat) :
    evalQPolyComplex (adjCharPoly M i j) z =
      adjC M.rows (fun r c => (if r = c then z else 0) - CComplex.ofRat (M.get r c)) i j := by
  unfold adjCharPoly adjC
  cases h : M.rows with
  | zero => rfl
  | succ m =>
    rw [evalQPolyComplex_scale, detPoly_evalC]
    have hs : CComplex.ofRat (if (i + j) % 2 = 0 then 1 else -1) = cSign (i + j) := by
      unfold cSign; split
      · rfl
      · exact CComplex.ofRat_neg 1
    rw [hs]; congr 1
    exact detC_congr fun r c _ _ => charMatPoly_evalC M z _ _

/-- Degree bound for `detPoly` of `(x I - M)` and its minors. -/
private theorem charPolyDet_getD_ge {n : Nat} {A : Nat → Nat → FmpqPoly}
    (hdeg : ∀ i j, i < n → j < n → ∀ k, 1 < k → (A i j).getD k 0 = 0) :
    ∀ k, n < k → (detPoly n A).getD k 0 = 0 := by
  have hmul_deg : ∀ (a b : FmpqPoly) (da db : Nat),
      (∀ k, da < k → a.getD k 0 = 0) →
      (∀ k, db < k → b.getD k 0 = 0) →
      ∀ k, da + db < k → (qPolyMul a b).getD k 0 = 0 := by
    intro a b da db ha hb
    unfold qPolyMul
    suffices ∀ k, da + db < k → (qPolyMulRaw a b).getD k 0 = 0 by
      intro k hk; rw [qPolyNormalise_getD]; exact this k hk
    induction a generalizing da with
    | nil => intro k _; simp [qPolyMulRaw]
    | cons c cs ih =>
      intro k hk
      simp only [qPolyMulRaw]
      have hadd := qPolyAdd_getD (b.map fun x => c * x) (0 :: qPolyMulRaw cs b) k
      unfold qPolyAdd at hadd; rw [qPolyNormalise_getD] at hadd
      rw [hadd]
      have hmap : (b.map fun x => c * x).getD k 0 = c * b.getD k 0 := by
        have := qPolyScale_getD c b k; unfold qPolyScale at this
        rwa [qPolyNormalise_getD] at this
      rw [hmap]
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.getD_cons_succ]
        cases da with
        | zero =>
          have hb0 : b.getD (k' + 1) 0 = 0 := hb (k' + 1) (by omega)
          have hcs0 : ∀ j, cs.getD j 0 = 0 := fun j => ha (j + 1) (by omega)
          have hm0 : (qPolyMulRaw cs b).getD k' 0 = 0 := by
            have hev : ∀ x : CReal, evalQPolyReal (qPolyMulRaw cs b) x = evalQPolyReal [] x := by
              intro x
              have hcsN : qPolyNormalise cs = [] :=
                qPolyNormalise_eq_of_getD (q := []) (fun j => hcs0 j)
              rw [← evalQPolyReal_normalise,
                show qPolyNormalise (qPolyMulRaw cs b) = qPolyMul cs b from rfl,
                evalQPolyReal_mul, ← evalQPolyReal_normalise cs, hcsN]
              change (0 : CReal) * _ = 0; grind
            exact qPoly_getD_eq_of_eval_real hev k'
          rw [hb0, hm0]; grind
        | succ da' =>
          have hb0 : b.getD (k' + 1) 0 = 0 := hb (k' + 1) (by omega)
          have hih := ih da' (fun j hj => ha (j + 1) (by omega)) k' (by omega)
          rw [hb0, hih]; grind
  -- Generalize: if each entry has degree ≤ 1, then detPoly n A has degree ≤ n!
  suffices ∀ (m : Nat) (B : Nat → Nat → FmpqPoly),
      (∀ i j, i < m → j < m → ∀ k, 1 < k → (B i j).getD k 0 = 0) →
      ∀ k, m < k → (detPoly m B).getD k 0 = 0 from
    this n A hdeg
  intro m
  induction m with
  | zero =>
    intro B _ k hk
    cases k with | zero => omega | succ _ => rfl
  | succ p ih =>
    intro B hB k hk
    simp only [detPoly]
    suffices ∀ t, t ≤ p + 1 →
        (pSum (fun j => qPolyScale (if j % 2 = 0 then 1 else -1)
          (qPolyMul (B 0 j) (detPoly p (matMinor B 0 j)))) t).getD k 0 = 0 from
      this (p + 1) (Nat.le_refl _)
    intro t
    induction t with
    | zero => intro _; rfl
    | succ s ihs =>
      intro hs
      simp only [pSum, qPolyAdd_getD, ihs (by omega), qPolyScale_getD]
      have hterm := hmul_deg (B 0 s) (detPoly p (matMinor B 0 s)) 1 p
        (fun j hj => hB 0 s (by omega) (by omega) j hj)
        (ih (matMinor B 0 s) (fun i j hi hj r hr => by
          unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact hB (i + 1) _ (by omega) (by split <;> omega) r hr))
        k (by omega)
      rw [hterm]; grind

private theorem qPolyMul_const_getD (c0 : Rat) (b : FmpqPoly) (k : Nat) :
    (qPolyMul [c0] b).getD k 0 = c0 * b.getD k 0 := by
  have heq : ∀ x : CReal, evalQPolyReal (qPolyMul [c0] b) x =
      evalQPolyReal (qPolyScale c0 b) x := fun x => by
    rw [evalQPolyReal_mul, evalQPolyReal_scale]
    change (CReal.ofRat c0 + x * 0) * evalQPolyReal b x = CReal.ofRat c0 * evalQPolyReal b x
    grind
  rw [qPoly_getD_eq_of_eval_real heq k, qPolyScale_getD]

private theorem qPolyMul_linear_getD_zero (c0 c1 : Rat) (b : FmpqPoly) :
    (qPolyMul [c0, c1] b).getD 0 0 = c0 * b.getD 0 0 := by
  have heq := qPoly_getD_eq_of_eval_real (p := qPolyMul [c0, c1] b)
    (q := qPolyAdd (qPolyScale c0 b) (0 :: qPolyScale c1 b)) (fun x => by
      rw [evalQPolyReal_mul, evalQPolyReal_add, evalQPolyReal_scale]
      change (CReal.ofRat c0 + x * (CReal.ofRat c1 + x * 0)) * evalQPolyReal b x =
        CReal.ofRat c0 * evalQPolyReal b x + (0 + x * evalQPolyReal (qPolyScale c1 b) x)
      rw [evalQPolyReal_scale]; grind) 0
  rw [heq, qPolyAdd_getD, qPolyScale_getD]; simp; grind

private theorem qPolyMul_linear_getD_succ (c0 c1 : Rat) (b : FmpqPoly) (k : Nat) :
    (qPolyMul [c0, c1] b).getD (k + 1) 0 = c0 * b.getD (k + 1) 0 + c1 * b.getD k 0 := by
  have heq := qPoly_getD_eq_of_eval_real (p := qPolyMul [c0, c1] b)
    (q := qPolyAdd (qPolyScale c0 b) (0 :: qPolyScale c1 b)) (fun x => by
      rw [evalQPolyReal_mul, evalQPolyReal_add, evalQPolyReal_scale]
      change (CReal.ofRat c0 + x * (CReal.ofRat c1 + x * 0)) * evalQPolyReal b x =
        CReal.ofRat c0 * evalQPolyReal b x + (0 + x * evalQPolyReal (qPolyScale c1 b) x)
      rw [evalQPolyReal_scale]; grind) (k + 1)
  rw [heq, qPolyAdd_getD, qPolyScale_getD, List.getD_cons_succ, qPolyScale_getD]

private theorem pSum_getD (f : Nat → FmpqPoly) (n k : Nat) :
    (pSum f n).getD k 0 = polyRatSum (fun j => (f j).getD k 0) n := by
  induction n with
  | zero => rfl
  | succ t ih => simp only [pSum, polyRatSum, qPolyAdd_getD, ih]

public theorem polyRatSum_congr {f g : Nat → Rat} {n : Nat}
    (h : ∀ j, j < n → f j = g j) : polyRatSum f n = polyRatSum g n := by
  induction n with
  | zero => rfl
  | succ t ih => simp only [polyRatSum, ih (fun j hj => h j (by omega)), h t (by omega)]

public theorem polyRatSum_zero (n : Nat) : polyRatSum (fun _ => (0 : Rat)) n = 0 := by
  induction n with
  | zero => rfl
  | succ t ih => simp only [polyRatSum, ih]; grind

public theorem polyRatSum_add (f g : Nat → Rat) (n : Nat) :
    polyRatSum (fun j => f j + g j) n = polyRatSum f n + polyRatSum g n := by
  induction n with
  | zero => simp only [polyRatSum]; grind
  | succ t ih => simp only [polyRatSum, ih]; grind

public theorem polyRatSum_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) :
    c * polyRatSum f n = polyRatSum (fun j => c * f j) n := by
  induction n with
  | zero => simp only [polyRatSum]; grind
  | succ t ih => simp only [polyRatSum, ← ih]; grind

public theorem polyRatSum_mul_right (f : Nat → Rat) (c : Rat) (n : Nat) :
    polyRatSum f n * c = polyRatSum (fun j => f j * c) n := by
  induction n with
  | zero => simp only [polyRatSum]; grind
  | succ t ih => simp only [polyRatSum, ← ih]; grind

public theorem polyRatSum_single (f : Nat → Rat) {n idx : Nat} (hi : idx < n)
    (h0 : ∀ j, j < n → j ≠ idx → f j = 0) : polyRatSum f n = f idx := by
  induction n with
  | zero => omega
  | succ t ih =>
    simp only [polyRatSum]
    by_cases ht : idx = t
    · subst ht
      rw [polyRatSum_congr (fun j hj => h0 j (by omega) (by omega)), polyRatSum_zero]; grind
    · rw [ih (by omega) (fun j hj hne => h0 j (by omega) hne), h0 t (by omega) (Ne.symm ht)]; grind

public theorem polyRatSum_swap (f : Nat → Nat → Rat) (m n : Nat) :
    polyRatSum (fun i => polyRatSum (fun j => f i j) n) m =
      polyRatSum (fun j => polyRatSum (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [polyRatSum, polyRatSum_zero]
  | succ t ih => simp only [polyRatSum, ih, polyRatSum_add]

public theorem polyRatSum_const (c : Rat) (n : Nat) :
    polyRatSum (fun _ => c) n = (n : Rat) * c := by
  induction n with
  | zero => simp [polyRatSum]
  | succ t ih =>
    simp only [polyRatSum, ih]
    have : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [this]; grind

private theorem charPolyDet_lead_gen (n : Nat) (A : Nat → Nat → FmpqPoly)
    (hdiag : ∀ i, i < n → ∃ a : Rat, A i i = [a, 1])
    (hoff : ∀ i j, i < n → j < n → i ≠ j → ∃ a : Rat, A i j = [a]) :
    (detPoly n A).getD n 0 = 1 := by
  have hdeg : ∀ (m : Nat) (B : Nat → Nat → FmpqPoly),
      (∀ i j, i < m → j < m → ∀ k, 1 < k → (B i j).getD k 0 = 0) →
      ∀ k, m < k → (detPoly m B).getD k 0 = 0 := by
    intro m B hB k hk
    exact charPolyDet_getD_ge (n := m) (A := B) hB k hk
  induction n generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [detPoly, pSum_getD]
    rw [polyRatSum_single _ (idx := 0) (by omega)]
    · obtain ⟨a0, ha0⟩ := hdiag 0 (by omega)
      simp only [Nat.zero_mod, ↓reduceIte, qPolyScale_getD, ha0, qPolyMul_linear_getD_succ]
      have hdeg0 : (detPoly m (matMinor A 0 0)).getD (m + 1) 0 = 0 := by
        apply hdeg m (matMinor A 0 0) _ (m + 1) (by omega)
        intro i j hi hj r hr
        unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
        by_cases hij : i + 1 = j + 1
        · rw [hij]; obtain ⟨a, ha⟩ := hdiag (j + 1) (by omega); rw [ha]
          cases r with | zero => omega | succ r' => cases r' with | zero => omega | succ _ => rfl
        · obtain ⟨a, ha⟩ := hoff (i + 1) (j + 1) (by omega) (by omega) hij; rw [ha]
          cases r with | zero => omega | succ _ => rfl
      have hih : (detPoly m (matMinor A 0 0)).getD m 0 = 1 := by
        apply ih
        · intro i hi; unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact hdiag (i + 1) (by omega)
        · intro i j hi hj hne; unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact hoff (i + 1) (j + 1) (by omega) (by omega) (by omega)
      rw [hdeg0, hih]; grind
    · intro j hj hne
      obtain ⟨aj, haj⟩ := hoff 0 j (by omega) hj (Ne.symm hne)
      simp only [qPolyScale_getD, haj, qPolyMul_const_getD]
      have hdegj : (detPoly m (matMinor A 0 j)).getD (m + 1) 0 = 0 := by
        apply hdeg m (matMinor A 0 j) _ (m + 1) (by omega)
        intro i c hi hc r hr
        unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
        let c' := if c < j then c else c + 1
        have hc' : c' < m + 1 := by dsimp [c']; split <;> omega
        by_cases hij : i + 1 = c'
        · rw [hij]; obtain ⟨a, ha⟩ := hdiag c' hc'; rw [ha]
          cases r with | zero => omega | succ r' => cases r' with | zero => omega | succ _ => rfl
        · obtain ⟨a, ha⟩ := hoff (i + 1) c' (by omega) hc' hij; rw [ha]
          cases r with | zero => omega | succ _ => rfl
      rw [hdegj]; grind

private theorem charPolyDet_lead (M : FmpqMat) :
    (charPolyDet M).getD M.rows 0 = 1 := by
  unfold charPolyDet; rw [qPolyNormalise_getD]
  apply charPolyDet_lead_gen
  · intro i _; exact ⟨-M.get i i, by simp [charMatPoly]⟩
  · intro i j _ _ hne; exact ⟨-M.get i j, by simp [charMatPoly, hne]⟩

private theorem charPolyDet_getD_gt (M : FmpqMat) {k : Nat} (hk : M.rows < k) :
    (charPolyDet M).getD k 0 = 0 := by
  unfold charPolyDet; rw [qPolyNormalise_getD]
  apply charPolyDet_getD_ge (n := M.rows) (A := charMatPoly M) _ k hk
  intro i j _ _ r hr
  unfold charMatPoly; split
  · cases r with | zero => omega | succ r' => cases r' with | zero => omega | succ _ => rfl
  · cases r with | zero => omega | succ _ => rfl

private theorem adjCharPoly_getD_ge (M : FmpqMat) (i j : Nat) {k : Nat} (hk : M.rows ≤ k) :
    (adjCharPoly M i j).getD k 0 = 0 := by
  unfold adjCharPoly
  cases h : M.rows with
  | zero => rfl
  | succ m =>
    rw [h] at hk
    rw [qPolyScale_getD]
    have h0 : (detPoly m (matMinor (charMatPoly M) j i)).getD k 0 = 0 := by
      apply charPolyDet_getD_ge (n := m) (A := matMinor (charMatPoly M) j i) _ k (by omega)
      intro r c _ _ d hd
      unfold matMinor charMatPoly
      cases d with
      | zero => omega
      | succ d' =>
        cases d' with
        | zero => omega
        | succ _ => split <;> split <;> split <;> rfl
    rw [h0]; grind

public theorem qMatOfFn_get (r c : Nat) (f : Nat → Nat → Rat) {i j : Nat}
    (hi : i < r) (hj : j < c) : (FmpqMat.ofFn r c f).get i j = f i j := by
  unfold FmpqMat.ofFn FmpqMat.get
  dsimp only
  have hlen : ∀ (a : Nat) (g : Nat → List Rat),
      (∀ k, (g k).length = c) →
      ∀ x y, x < a → y < c →
        (polyMapRange a g).flatten.getD (x * c + y) 0 = (g x).getD y 0 := by
    intro a g hgl
    suffices ∀ (start n : Nat) (x y : Nat), x < n → y < c →
        (polyMapRangeAux g start n).flatten.getD (x * c + y) 0 = (g (start + x)).getD y 0 by
      intro x y hx hy
      have h0 := this 0 a x y hx hy; rwa [Nat.zero_add] at h0
    intro start n
    induction n generalizing start with
    | zero => intro _ _ hx; omega
    | succ t ih =>
      intro x y hx hy
      simp only [polyMapRangeAux, List.flatten_cons]
      have hgetApp : ∀ (l1 l2 : List Rat) (idx : Nat),
          (l1 ++ l2).getD idx 0 =
            if idx < l1.length then l1.getD idx 0 else l2.getD (idx - l1.length) 0 := by
        intro l1 l2 idx
        induction l1 generalizing idx with
        | nil => simp
        | cons u us ih1 =>
          cases idx with
          | zero => simp
          | succ idx' =>
            simp only [List.cons_append, List.getD_cons_succ, List.length_cons,
              Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
            exact ih1 idx'
      rw [hgetApp, hgl start]
      cases x with
      | zero => simp [hy]
      | succ x' =>
        have hnot : ¬ (x' + 1) * c + y < c := by
          have : (x' + 1) * c = x' * c + c := Nat.add_mul x' 1 c |> fun h => by simpa using h
          omega
        have hsub : (x' + 1) * c + y - c = x' * c + y := by
          have : (x' + 1) * c = x' * c + c := Nat.add_mul x' 1 c |> fun h => by simpa using h
          omega
        simp only [hnot, ↓reduceIte, hsub]
        have hih := ih (start + 1) x' y (by omega) hy
        rw [show start + 1 + x' = start + (x' + 1) by omega] at hih
        exact hih
  have hrow : ∀ x, (polyMapRange c fun j => f x j).length = c := fun x => by
    suffices ∀ s k, (polyMapRangeAux (fun j => f x j) s k).length = k from this 0 c
    intro s k; induction k generalizing s with
    | zero => rfl
    | succ t iht => simp [polyMapRangeAux, iht]
  rw [hlen r (fun i => polyMapRange c fun j => f i j) hrow i j hi hj]
  suffices ∀ s k y, y < k → (polyMapRangeAux (fun j => f i j) s k).getD y 0 = f i (s + y) by
    have h0 := this 0 c j hj; rwa [Nat.zero_add] at h0
  intro s k; induction k generalizing s with
  | zero => intro _ hy; omega
  | succ t iht =>
    intro y hy
    cases y with
    | zero => simp [polyMapRangeAux]
    | succ y' =>
      simp only [polyMapRangeAux, List.getD_cons_succ]
      rw [iht (s + 1) y' (by omega), show s + 1 + y' = s + (y' + 1) by omega]

public theorem qMatOfFn_wf (r c : Nat) (f : Nat → Nat → Rat) : (FmpqMat.ofFn r c f).Wf := by
  unfold FmpqMat.Wf FmpqMat.ofFn; dsimp only
  suffices ∀ s k, (polyMapRangeAux (fun i => polyMapRange c fun j => f i j) s k).flatten.length =
      k * c from this 0 r
  intro s k
  induction k generalizing s with
  | zero => simp [polyMapRangeAux]
  | succ t iht =>
    simp only [polyMapRangeAux, List.flatten_cons, List.length_append, iht]
    have hrow : ∀ a m, (polyMapRangeAux (fun j => f s j) a m).length = m := by
      intro a m; induction m generalizing a with
      | zero => rfl
      | succ u ihu => simp [polyMapRangeAux, ihu]
    unfold polyMapRange; rw [hrow 0 c, Nat.succ_mul, Nat.add_comm]

public theorem qMatMul_get {a b : FmpqMat} (_hab : a.cols = b.rows) {i j : Nat}
    (hi : i < a.rows) (hj : j < b.cols) :
    (qMatMul a b).get i j = polyRatSum (fun k => a.get i k * b.get k j) a.cols :=
  qMatOfFn_get a.rows b.cols _ hi hj

/-- **Exact Faddeev–LeVerrier Correctness (`charpoly_eq_charPolyDet`):**
for any square `FmpqMat`, `Ref.Poly.charpoly M` equals `det(x * I - M)`! -/
public theorem charpoly_eq_charPolyDet {M : FmpqMat} (hsq : M.rows = M.cols) :
    charpoly M = charPolyDet M := by
  cases hn : M.rows with
  | zero =>
    unfold charpoly charPolyDet
    rw [hn]; rfl
  | succ n' =>
    let n := n' + 1
    have hrows : M.rows = n := hn
    have hcols : M.cols = n := hsq.symm.trans hn
    -- 1. Coefficient identities from (x I - M) * adj(x I - M) = charPolyDet M * I
    have hadj_mul : ∀ i j, i < n → j < n →
        ∀ k : Nat,
          (pSum (fun t => qPolyMul (charMatPoly M i t) (adjCharPoly M t j)) n).getD k 0 =
            if i = j then (charPolyDet M).getD k 0 else 0 := by
      intro i j hi hj k
      have hev : ∀ z : CComplex,
          evalQPolyComplex (pSum (fun t => qPolyMul (charMatPoly M i t) (adjCharPoly M t j)) n) z =
          evalQPolyComplex (if i = j then charPolyDet M else []) z := by
        intro z
        rw [evalQPolyComplex_pSum]
        have hL : cSum (fun t => evalQPolyComplex (qPolyMul (charMatPoly M i t)
              (adjCharPoly M t j)) z) n =
            cSum (fun t => ((if i = t then z else 0) - CComplex.ofRat (M.get i t)) *
              adjC n (fun r c => (if r = c then z else 0) - CComplex.ofRat (M.get r c)) t j) n := by
          apply cSum_congr; intro t _
          rw [evalQPolyComplex_mul, charMatPoly_evalC, adjCharPoly_evalC, hrows]; rfl
        rw [hL, mul_adjC
          (A := fun r c => (if r = c then z else 0) - CComplex.ofRat (M.get r c)) hi hj]
        split
        · rw [charPolyDet_evalC, hrows]
        · rfl
      have hnorm := qPoly_normalise_eq_of_eval_complex hev
      have hget := congrArg (fun p => p.getD k 0) hnorm
      rw [qPolyNormalise_getD, qPolyNormalise_getD] at hget
      rw [hget]; split <;> rfl
    have hrec_succ : ∀ i j, i < n → j < n → ∀ d : Nat,
        (adjCharPoly M i j).getD d 0 -
          polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD (d + 1) 0) n =
          if i = j then (charPolyDet M).getD (d + 1) 0 else 0 := by
      intro i j hi hj d
      have h := hadj_mul i j hi hj (d + 1)
      rw [pSum_getD] at h
      have hsplit : polyRatSum (fun t =>
            (qPolyMul (charMatPoly M i t) (adjCharPoly M t j)).getD (d + 1) 0) n =
          (adjCharPoly M i j).getD d 0 -
            polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD (d + 1) 0) n := by
        have hterm : ∀ t, t < n →
            (qPolyMul (charMatPoly M i t) (adjCharPoly M t j)).getD (d + 1) 0 =
              (if t = i then (adjCharPoly M i j).getD d 0 else 0) +
              (-M.get i t) * (adjCharPoly M t j).getD (d + 1) 0 := by
          intro t _
          unfold charMatPoly
          by_cases hit : i = t
          · subst hit
            simp only [↓reduceIte, qPolyMul_linear_getD_succ]; grind
          · have hti : t ≠ i := Ne.symm hit
            simp only [hit, hti, ↓reduceIte, qPolyMul_const_getD]; grind
        rw [polyRatSum_congr hterm, polyRatSum_add,
          polyRatSum_single (fun t => if t = i then (adjCharPoly M i j).getD d 0 else 0) hi
            (fun t _ hne => by simp [hne])]
        simp only [↓reduceIte]
        have hneg : polyRatSum (fun t => (-M.get i t) * (adjCharPoly M t j).getD (d + 1) 0) n =
            -polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD (d + 1) 0) n := by
          rw [← show (-1 : Rat) *
              polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD (d + 1) 0) n =
              -polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD (d + 1) 0) n by grind,
            polyRatSum_mul_left]
          apply polyRatSum_congr; intro t _; grind
        rw [hneg]; grind
      rw [← hsplit]; exact h
    have hrec_zero : ∀ i j, i < n → j < n →
        -polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD 0 0) n =
          if i = j then (charPolyDet M).getD 0 0 else 0 := by
      intro i j hi hj
      have h := hadj_mul i j hi hj 0
      rw [pSum_getD] at h
      have hterm : ∀ t, t < n →
          (qPolyMul (charMatPoly M i t) (adjCharPoly M t j)).getD 0 0 =
            (-M.get i t) * (adjCharPoly M t j).getD 0 0 := by
        intro t _
        unfold charMatPoly; split
        · exact qPolyMul_linear_getD_zero _ _ _
        · exact qPolyMul_const_getD _ _ _
      rw [polyRatSum_congr hterm] at h
      have hneg : polyRatSum (fun t => (-M.get i t) * (adjCharPoly M t j).getD 0 0) n =
          -polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD 0 0) n := by
        rw [← show (-1 : Rat) * polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD 0 0) n =
            -polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD 0 0) n by grind,
          polyRatSum_mul_left]
        apply polyRatSum_congr; intro t _; grind
      rwa [hneg] at h
    -- 2. Trace-derivative identity from detPoly_deriv: (d + 1) * c_{d+1} = ∑_r adj(r, r)[d]
    have htr_deriv : ∀ d : Nat,
        ((d + 1 : Nat) : Rat) * (charPolyDet M).getD (d + 1) 0 =
          polyRatSum (fun r => (adjCharPoly M r r).getD d 0) n := by
      intro d
      have hd := detPoly_deriv n (charMatPoly M)
      have hget := congrArg (fun p => p.getD d 0) hd
      rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDeriv_getD, pSum_getD] at hget
      have hch : (charPolyDet M).getD (d + 1) 0 = (detPoly n (charMatPoly M)).getD (d + 1) 0 := by
        unfold charPolyDet; rw [qPolyNormalise_getD, hrows]
      rw [hch, hget]
      apply polyRatSum_congr; intro r hr
      -- detPoly n (replaceRow (charMatPoly M) r e_r) = adjCharPoly M r r
      have hev : ∀ z : CComplex,
          evalQPolyComplex (detPoly n (replaceRow (charMatPoly M) r
            (fun j => qPolyDeriv (charMatPoly M r j)))) z =
          evalQPolyComplex (adjCharPoly M r r) z := by
        intro z
        rw [detPoly_evalC, adjCharPoly_evalC, hrows]
        have hmov := detC_moveRowTo0 hr (fun i j =>
          evalQPolyComplex (replaceRow (charMatPoly M) r
            (fun c => qPolyDeriv (charMatPoly M r c)) i j) z)
        have hsign2 : cSign r * cSign r = 1 := by unfold cSign; split <;> grind
        have hdet0 : detC n (moveRowTo0 (fun i j =>
              evalQPolyComplex (replaceRow (charMatPoly M) r
                (fun c => qPolyDeriv (charMatPoly M r c)) i j) z) r) =
            cSign r * detC n' (matMinor (fun i j =>
              (if i = j then z else 0) - CComplex.ofRat (M.get i j)) r r) := by
          change detC (n' + 1) _ = _
          simp only [detC]
          rw [cSum_single _ (idx := r) hr]
          · have hr0 : moveRowTo0 (fun i j => evalQPolyComplex (replaceRow (charMatPoly M) r
                (fun c => qPolyDeriv (charMatPoly M r c)) i j) z) r 0 r = 1 := by
              simp only [moveRowTo0, replaceRow, charMatPoly, ↓reduceIte, qPolyDeriv,
                qPolyDerivAux, qPolyNormalise]
              have h1 : ((1 : Nat) : Rat) * 1 = 1 := by grind
              have hne : (1 : Rat) ≠ 0 := by decide
              rw [h1]; simp only [hne, ↓reduceIte]
              change CComplex.ofRat 1 + z * 0 = 1; grind
            have hmin : detC n' (matMinor (moveRowTo0 (fun i j =>
                  evalQPolyComplex (replaceRow (charMatPoly M) r
                    (fun c => qPolyDeriv (charMatPoly M r c)) i j) z) r) 0 r) =
                detC n' (matMinor (fun i j =>
                  (if i = j then z else 0) - CComplex.ofRat (M.get i j)) r r) := by
              apply detC_congr; intro i c hi hc
              simp only [matMinor, moveRowTo0, replaceRow, Nat.not_lt_zero, ↓reduceIte]
              by_cases hir : i < r
              · have h1 : i + 1 ≠ 0 := by omega
                have h2 : i + 1 ≤ r := by omega
                have h3 : i ≠ r := by omega
                simp only [h1, h2, hir, h3, ↓reduceIte, Nat.add_sub_cancel]
                exact charMatPoly_evalC M z i (if c < r then c else c + 1)
              · have h1 : i + 1 ≠ 0 := by omega
                have h2 : ¬ i + 1 ≤ r := by omega
                have h3 : i + 1 ≠ r := by omega
                simp only [h1, h2, hir, h3, ↓reduceIte]
                exact charMatPoly_evalC M z (i + 1) (if c < r then c else c + 1)
            rw [hr0, hmin]; grind
          · intro j hj hne
            have hrj : moveRowTo0 (fun i c => evalQPolyComplex (replaceRow (charMatPoly M) r
                (fun c' => qPolyDeriv (charMatPoly M r c')) i c) z) r 0 j = 0 := by
              simp only [moveRowTo0, replaceRow, charMatPoly, Ne.symm hne, ↓reduceIte, qPolyDeriv]
              rfl
            rw [hrj]; grind
        rw [hdet0] at hmov
        have hadj : adjC n (fun i j => (if i = j then z else 0) - CComplex.ofRat (M.get i j)) r r =
            detC n' (matMinor (fun i j =>
              (if i = j then z else 0) - CComplex.ofRat (M.get i j)) r r) := by
          change cSign (r + r) * _ = _
          rw [cSign_add, hsign2]; grind
        rw [hadj]; grind
      have hnorm := qPoly_normalise_eq_of_eval_complex hev
      have hg := congrArg (fun p => p.getD d 0) hnorm
      rwa [qPolyNormalise_getD, qPolyNormalise_getD] at hg
    -- 3. Coefficient matrix B_k = adj[n - 1 - k], prove B_0 = I, B_k = M * B_{k-1} + c_{n-k} I,
    --    and c_{n-k} = -tr(M * B_{k-1}) / k!
    let B : Nat → FmpqMat := fun k =>
      FmpqMat.ofFn n n fun i j => (adjCharPoly M i j).getD (n - 1 - k) 0
    have hB0 : ∀ i j, i < n → j < n → (B 0).get i j = if i = j then 1 else 0 := by
      intro i j hi hj
      rw [qMatOfFn_get n n _ hi hj]
      have h := hrec_succ i j hi hj (n - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hlead := charPolyDet_lead M; rw [hrows] at hlead
      rw [hn1, hlead] at h
      have hsum0 : polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD n 0) n = 0 := by
        rw [polyRatSum_congr (g := fun _ => (0 : Rat)) (fun t _ => by
          rw [adjCharPoly_getD_ge M t j (by omega)]; exact Rat.mul_zero _), polyRatSum_zero]
      rw [hsum0] at h; grind
    have hBstep : ∀ k, 1 ≤ k → k < n → ∀ i j, i < n → j < n →
        (B k).get i j = (qMatMul M (B (k - 1))).get i j +
          (if i = j then (charPolyDet M).getD (n - k) 0 else 0) := by
      intro k hk1 hkn i j hi hj
      rw [qMatOfFn_get n n _ hi hj, qMatMul_get (by rw [hcols]; rfl) (by omega) hj]
      have h := hrec_succ i j hi hj (n - 1 - k)
      have hd1 : n - 1 - k + 1 = n - k := by omega
      have hprev : n - 1 - (k - 1) = n - k := by omega
      rw [hd1] at h
      have hsumEq : polyRatSum (fun t => M.get i t * (B (k - 1)).get t j) M.cols =
          polyRatSum (fun t => M.get i t * (adjCharPoly M t j).getD (n - k) 0) n := by
        rw [hcols]; apply polyRatSum_congr; intro t ht
        rw [qMatOfFn_get n n _ ht hj, hprev]
      rw [hsumEq]; grind
    have hck : ∀ k, 1 ≤ k → k ≤ n →
        (charPolyDet M).getD (n - k) 0 =
          -(qMatTrace (qMatMul M (B (k - 1)))) / (k : Rat) := by
      intro k hk1 hkn
      have hkp : (k : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hk1)
      by_cases htop : k = n
      · subst htop
        simp only [Nat.sub_self]
        have hsum : polyRatSum (fun i =>
            -polyRatSum (fun t => M.get i t * (adjCharPoly M t i).getD 0 0) n) n =
            polyRatSum (fun i => (charPolyDet M).getD 0 0) n := by
          apply polyRatSum_congr; intro i hi
          have h := hrec_zero i i hi hi; simpa using h
        rw [polyRatSum_const] at hsum
        have htr : qMatTrace (qMatMul M (B (n - 1))) =
            polyRatSum
              (fun i => polyRatSum (fun t => M.get i t * (adjCharPoly M t i).getD 0 0) n) n := by
          unfold qMatTrace
          have hmr : (qMatMul M (B (n - 1))).rows = n := hrows
          rw [hmr]
          apply polyRatSum_congr; intro i hi
          rw [qMatMul_get (by rw [hcols]; rfl) (by omega) hi, hcols]
          apply polyRatSum_congr; intro t ht
          rw [qMatOfFn_get n n _ ht hi, show n - 1 - (n - 1) = 0 by omega]
        have hneg : polyRatSum (fun i =>
            -polyRatSum (fun t => M.get i t * (adjCharPoly M t i).getD 0 0) n) n =
            -qMatTrace (qMatMul M (B (n - 1))) := by
          let f : Nat → Rat := fun i =>
            polyRatSum (fun t => M.get i t * (adjCharPoly M t i).getD 0 0) n
          have h1 : (-1 : Rat) * polyRatSum f n = -polyRatSum f n := by grind
          rw [htr]; change polyRatSum (fun i => -f i) n = -polyRatSum f n
          rw [← h1, polyRatSum_mul_left]
          apply polyRatSum_congr; intro i _; grind
        rw [hneg] at hsum
        rw [Rat.div_def]; grind
      · have hkn' : k < n := by omega
        have hd := htr_deriv (n - 1 - k)
        have hidx : n - 1 - k + 1 = n - k := by omega
        rw [hidx] at hd
        have htrB : polyRatSum (fun r => (adjCharPoly M r r).getD (n - 1 - k) 0) n =
            qMatTrace (qMatMul M (B (k - 1))) + (n : Rat) * (charPolyDet M).getD (n - k) 0 := by
          have hsum : polyRatSum (fun r => (B k).get r r) n =
              polyRatSum (fun r => (qMatMul M (B (k - 1))).get r r +
                (charPolyDet M).getD (n - k) 0) n := by
            apply polyRatSum_congr; intro r hr
            have hs := hBstep k hk1 hkn' r r hr hr; simpa using hs
          have hL : polyRatSum (fun r => (adjCharPoly M r r).getD (n - 1 - k) 0) n =
              polyRatSum (fun r => (B k).get r r) n :=
            polyRatSum_congr fun r hr =>
              (qMatOfFn_get n n (fun i j => (adjCharPoly M i j).getD (n - 1 - k) 0) hr hr).symm
          rw [hL, hsum, polyRatSum_add, polyRatSum_const]
          congr 1
          unfold qMatTrace
          have hmr : (qMatMul M (B (k - 1))).rows = n := hrows
          rw [hmr]
        rw [htrB] at hd
        have hcast : ((n - k : Nat) : Rat) = (n : Rat) - (k : Rat) := by
          have : (n - k) + k = n := by omega
          have h1 : ((n - k : Nat) : Rat) + (k : Rat) = (n : Rat) := by
            rw [← Rat.natCast_add, this]
          grind
        rw [hcast] at hd
        rw [Rat.div_def]; grind
    -- 4. Match charpolyLoop step-by-step!
    have hMB0 : ∀ i j, i < n → j < n → (qMatMul M (B 0)).get i j = M.get i j := by
      intro i j hi hj
      rw [qMatMul_get (by rw [hcols]; rfl) (by omega) hj, hcols]
      rw [polyRatSum_congr (fun t ht => by rw [hB0 t j ht hj])]
      rw [polyRatSum_single _ hj (fun t _ hne => by simp [hne])]
      simp
    have hcLast : -(qMatTrace M) = (charPolyDet M).getD (n - 1) 0 := by
      have h1 := hck 1 (Nat.le_refl 1) (by omega)
      have htr : qMatTrace (qMatMul M (B 0)) = qMatTrace M := by
        unfold qMatTrace
        have hmr : (qMatMul M (B 0)).rows = n := hrows
        rw [hmr, hrows]
        exact polyRatSum_congr fun i hi => hMB0 i i hi hi
      rw [Nat.sub_self, htr] at h1
      have hdiv1 : -(qMatTrace M) / ((1 : Nat) : Rat) = -(qMatTrace M) := by
        rw [Rat.div_def]; grind
      rw [hdiv1] at h1; exact h1.symm
    let tailCs : Nat → List Rat := fun j =>
      polyMapRange (j + 1) fun idx => (charPolyDet M).getD (n - j + idx) 0
    have hloop : ∀ (rem : Nat) (hrem : rem ≤ n - 1) (mCur : FmpqMat),
        mCur.rows = n → mCur.cols = n →
        (∀ i j, i < n → j < n → mCur.get i j = (qMatMul M (B (n - 1 - rem))).get i j) →
        charpolyLoop M n rem mCur (tailCs (n - rem)) =
          polyMapRange (n + 1) fun idx => (charPolyDet M).getD idx 0 := by
      intro rem
      induction rem with
      | zero =>
        intro _ _ _ _ _
        simp only [charpolyLoop, tailCs, Nat.sub_zero, Nat.sub_self, Nat.zero_add]
      | succ r ih =>
        intro hr mCur hmr hmc hmEq
        let k := n - r
        have hk2 : 2 ≤ k := by omega
        have hkn : k ≤ n := by omega
        let j := n - (r + 1)
        have hj1 : 1 ≤ j := by omega
        have hjn : j < n := by omega
        have hhead : (tailCs (n - (r + 1))).headD 0 = (charPolyDet M).getD (n - j) 0 := by
          dsimp [tailCs, j, polyMapRange, polyMapRangeAux]
        have hmShift : ∀ i c, i < n → c < n →
            (FmpqMat.ofFn n n fun i' j' =>
              mCur.get i' j' + if i' = j' then (tailCs (n - (r + 1))).headD 0 else 0).get i c =
            (B j).get i c := by
          intro i c hi hc
          rw [qMatOfFn_get n n _ hi hc, hhead, hmEq i c hi hc]
          have hjprev : n - 1 - (r + 1) = j - 1 := by omega
          rw [hjprev]
          exact (hBstep j hj1 hjn i c hi hc).symm
        let mShift := FmpqMat.ofFn n n fun i' j' =>
          mCur.get i' j' + if i' = j' then (tailCs (n - (r + 1))).headD 0 else 0
        have hmNext : ∀ i c, i < n → c < n →
            (qMatMul M mShift).get i c = (qMatMul M (B j)).get i c := by
          intro i c hi hc
          rw [qMatMul_get (by rw [hcols]; rfl) (by omega) hc,
            qMatMul_get (by rw [hcols]; rfl) (by omega) hc, hcols]
          exact polyRatSum_congr fun t ht => by rw [hmShift t c ht hc]
        have hck_eq : -(qMatTrace (qMatMul M mShift)) / ((n - r : Nat) : Rat) =
            (charPolyDet M).getD (n - (n - r)) 0 := by
          have htr : qMatTrace (qMatMul M mShift) = qMatTrace (qMatMul M (B j)) := by
            unfold qMatTrace
            have hmr1 : (qMatMul M mShift).rows = n := hrows
            have hmr2 : (qMatMul M (B j)).rows = n := hrows
            rw [hmr1, hmr2]
            exact polyRatSum_congr fun i hi => hmNext i i hi hi
          rw [htr]
          have h1 := hck (n - r) (by omega) (by omega)
          have hj_eq : n - r - 1 = j := by omega
          rw [hj_eq] at h1; exact h1.symm
        have hcons : (charPolyDet M).getD (n - (n - r)) 0 :: tailCs (n - (r + 1)) =
            tailCs (n - r) := by
          dsimp only [tailCs, polyMapRange]
          have hlen1 : n - r + 1 = (n - (r + 1) + 1) + 1 := by omega
          rw [hlen1]
          simp only [polyMapRangeAux, Nat.add_zero]
          congr 1
          suffices ∀ s len,
              polyMapRangeAux (fun idx => (charPolyDet M).getD (n - (n - (r + 1)) + idx) 0) s len =
              polyMapRangeAux (fun idx => (charPolyDet M).getD (n - (n - r) + idx) 0) (s + 1) len by
            exact this 0 (n - (r + 1) + 1)
          intro s len
          induction len generalizing s with
          | zero => rfl
          | succ u ihu =>
            simp only [polyMapRangeAux]
            congr 1
            · congr 1; omega
            · exact ihu (s + 1)
        simp only [charpolyLoop]
        change charpolyLoop M n r (qMatMul M mShift)
            ((-(qMatTrace (qMatMul M mShift)) / ((n - r : Nat) : Rat)) :: tailCs (n - (r + 1))) = _
        rw [hck_eq, hcons]
        have hj_eq : n - 1 - r = j := by omega
        apply ih (by omega) (qMatMul M mShift) (by dsimp [qMatMul]; exact hrows) rfl
        intro i c hi hc; rw [hj_eq]; exact hmNext i c hi hc
    have htail1 : [-(qMatTrace M), 1] = tailCs (n - (n - 1)) := by
      have h1 : n - (n - 1) = 1 := by omega
      rw [h1]
      dsimp only [tailCs, polyMapRange, polyMapRangeAux]
      have hlead := charPolyDet_lead M; rw [hrows] at hlead
      simp only [Nat.add_zero, show n - 1 + 1 = n by omega, hlead, hcLast]
    unfold charpoly
    rw [hn]
    change qPolyNormalise (charpolyLoop M n (n - 1) M [-(qMatTrace M), 1]) = charPolyDet M
    rw [htail1]
    have hrun := hloop (n - 1) (Nat.le_refl _) M hrows hcols
      (fun i j hi hj => by rw [Nat.sub_self]; exact (hMB0 i j hi hj).symm)
    rw [hrun]
    apply qPolyNormalise_eq_of_getD; intro idx
    by_cases hidx : idx < n + 1
    · have hgetRange : ∀ s len y, y < len →
          (polyMapRangeAux (fun i => (charPolyDet M).getD i 0) s len).getD y 0 =
            (charPolyDet M).getD (s + y) 0 := by
        intro s len; induction len generalizing s with
        | zero => intro _ hy; omega
        | succ u ihu =>
          intro y hy; cases y with
          | zero => simp [polyMapRangeAux]
          | succ y' =>
            simp only [polyMapRangeAux, List.getD_cons_succ]
            rw [ihu (s + 1) y' (by omega), show s + 1 + y' = s + (y' + 1) by omega]
      unfold polyMapRange
      rw [hgetRange 0 (n + 1) idx hidx, Nat.zero_add]
      unfold charPolyDet; rw [qPolyNormalise_getD]
    · have hge : (polyMapRange (n + 1) fun i => (charPolyDet M).getD i 0).length ≤ idx := by
        have hlen : ∀ s len,
            (polyMapRangeAux (fun i => (charPolyDet M).getD i 0) s len).length = len := by
          intro s len; induction len generalizing s with
          | zero => rfl
          | succ u ihu => simp only [polyMapRangeAux, List.length_cons, ihu]
        change (polyMapRangeAux _ 0 (n + 1)).length ≤ idx
        rw [hlen]; omega
      have hget0 : ∀ (l : List Rat) (i : Nat), l.length ≤ i → l.getD i 0 = 0 := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons _ _ ih =>
          intro i hi; cases i with
          | zero => simp at hi
          | succ j => exact ih j (by simp at hi; omega)
      rw [hget0 _ idx hge]
      have hgt := charPolyDet_getD_gt M (k := idx) (by omega)
      unfold charPolyDet at hgt; rw [qPolyNormalise_getD] at hgt
      exact hgt.symm

/-- **Full `IsCharpoly` Correctness Theorem for Faddeev–LeVerrier `charpoly M`:** -/
public theorem charpoly_isCharpoly {M : FmpqMat} (hwf : M.Wf) (hsq : M.rows = M.cols) :
    IsCharpoly M (charpoly M) := by
  have heq := charpoly_eq_charPolyDet hsq
  have hnorm : qPolyIsNormal (charpoly M) := by
    rw [heq]; unfold qPolyIsNormal charPolyDet
    exact (qPolyNormalise_eq_of_getD (qPolyNormalise_getD _)).symm
  have hlen : (charpoly M).length = M.rows + 1 := by
    rw [heq]
    have hlead : (charPolyDet M).getD M.rows 0 = 1 := charPolyDet_lead M
    have hgt : ∀ k, M.rows < k → (charPolyDet M).getD k 0 = 0 :=
      fun k hk => charPolyDet_getD_gt M hk
    have hge : M.rows + 1 ≤ (charPolyDet M).length := by
      apply Classical.byContradiction; intro hlt
      have hget0 : ∀ (l : List Rat) (i : Nat), l.length ≤ i → l.getD i 0 = 0 := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons _ _ ih =>
          intro i hi
          cases i with
          | zero => simp at hi
          | succ j => exact ih j (by simp at hi; omega)
      rw [hget0 _ M.rows (by omega)] at hlead; exact absurd hlead (by decide)
    have hle : (charPolyDet M).length ≤ M.rows + 1 := by
      apply Classical.byContradiction; intro hgt'
      have hlast_ne : ∀ l : FmpqPoly, qPolyIsNormal l → l ≠ [] → l.getD (l.length - 1) 0 ≠ 0 := by
        intro l
        induction l with
        | nil => intro _ h; exact absurd rfl h
        | cons a as ih =>
          intro hn _
          cases as with
          | nil =>
            unfold qPolyIsNormal qPolyNormalise at hn
            simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero]
            intro ha0; subst ha0; simp at hn
            contradiction
          | cons b bs =>
            have hnas : qPolyIsNormal (b :: bs) := by
              unfold qPolyIsNormal qPolyNormalise at hn ⊢
              cases hq : qPolyNormalise (b :: bs) with
              | nil =>
                rw [hq] at hn
                by_cases ha0 : a = 0 <;> simp [ha0] at hn
              | cons u us =>
                rw [hq] at hn
                exact (List.cons.inj hn).2.trans hq.symm
            simpa using ih hnas (by simp)
      have hne : charPolyDet M ≠ [] := fun h0 => by rw [h0] at hge; simp at hge
      have hnz := hlast_ne (charPolyDet M) (heq ▸ hnorm) hne
      exact hnz (hgt ((charPolyDet M).length - 1) (by omega))
    omega
  have hmonic : qPolyIsMonic (charpoly M) := by
    refine ⟨hnorm, fun h0 => by rw [h0] at hlen; simp at hlen, ?_⟩
    unfold qPolyLead; rw [← hnorm]
    have hlast_eq : ∀ (l : List Rat), l ≠ [] → polyLastD l 0 = l.getD (l.length - 1) 0 := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a as ih =>
        intro _
        cases as with
        | nil => rfl
        | cons b bs => simpa [polyLastD] using ih (by simp)
    rw [hlast_eq _ (fun h0 => by rw [h0] at hlen; simp at hlen), hlen, Nat.add_sub_cancel, heq]
    exact charPolyDet_lead M
  refine ⟨hwf, hsq, hmonic, hlen, fun x => ?_⟩
  have hC : evalQPolyComplex (charpoly M) (CComplex.ofRat x) =
      CComplex.ofRat (qMatDet (qMatCharAt M x)) := by
    rw [heq, charPolyDet_evalC]
    unfold qMatDet
    suffices ∀ (n : Nat) (A : Nat → Nat → Rat),
        detC n (fun i j => CComplex.ofRat (A i j)) = CComplex.ofRat (qMatDetFn n A) by
      have hcon : detC M.rows (fun i j => (if i = j then CComplex.ofRat x else 0) -
            CComplex.ofRat (M.get i j)) =
          detC M.rows (fun i j => CComplex.ofRat ((qMatCharAt M x).get i j)) := by
        apply detC_congr; intro i j hi hj
        unfold qMatCharAt
        rw [qMatOfFn_get M.rows M.cols _ hi (hsq ▸ hj)]
        split
        · rw [CComplex.ofRat_sub]
        · rw [CComplex.ofRat_sub]; rfl
      rw [hcon]; exact this M.rows (qMatCharAt M x).get
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro A
      simp only [detC, qMatDetFn]
      have hsum : ∀ (f : Nat → Rat) (k : Nat),
          cSum (fun j => CComplex.ofRat (f j)) k = CComplex.ofRat (polyRatSum f k) := by
        intro f k; induction k with
        | zero => rfl
        | succ t iht => simp only [cSum, polyRatSum, iht, CComplex.ofRat_add_grind]
      rw [← hsum]
      apply cSum_congr; intro j _
      have hmin : detC m (matMinor (fun i j => CComplex.ofRat (A i j)) 0 j) =
          CComplex.ofRat (qMatDetFn m (qMatMinorFn A 0 j)) := by
        rw [← ih (qMatMinorFn A 0 j)]
        apply detC_congr; intro r c _ _
        unfold matMinor qMatMinorFn
        simp only [Nat.not_lt_zero, ↓reduceIte]
      have hs : CComplex.ofRat (if j % 2 = 0 then 1 else -1) = cSign j := by
        unfold cSign; split
        · rfl
        · exact CComplex.ofRat_neg 1
      rw [hmin, CComplex.ofRat_mul_grind, CComplex.ofRat_mul_grind, hs]
  have hL : evalQPolyComplex (charpoly M) (CComplex.ofRat x) =
      CComplex.ofRat (evalQPoly (charpoly M) x) := by
    change evalQPolyComplex (charpoly M) (CComplex.ofReal (CReal.ofRat x)) = _
    rw [evalQPolyComplex_ofReal, evalQPolyReal_ofRat]; rfl
  rw [hL] at hC
  exact CReal.ofRat_inj.mp (congrArg Prod.fst hC)

/-- **Eigenvalue Root Theorem (`charpoly_root_of_eigen`):**
every eigenvalue `λ ∈ ℂ` of a square rational matrix `M` (`M v = λ v`, `v ≠ 0`) is a root of
`charpoly M`! -/
public theorem charpoly_root_of_eigen {M : FmpqMat} (hsq : M.rows = M.cols)
    {lam : CComplex} {v : Nat → CComplex}
    (heig : ∀ i, i < M.rows →
      cSum (fun j => CComplex.ofRat (M.get i j) * v j) M.rows = lam * v i)
    (hv : ∃ j, j < M.rows ∧ v j ≠ 0) :
    evalQPolyComplex (charpoly M) lam = (0, 0) := by
  rw [charpoly_eq_charPolyDet hsq, charPolyDet_evalC]
  apply detC_eq_zero_of_mulVec_eq_zero _ hv
  intro i hi
  have hsplit : cSum
      (fun j => ((if i = j then lam else 0) - CComplex.ofRat (M.get i j)) * v j) M.rows =
      cSum (fun j => (if i = j then lam else 0) * v j) M.rows -
      cSum (fun j => CComplex.ofRat (M.get i j) * v j) M.rows := by
    have hsub : ∀ (f g : Nat → CComplex) (k : Nat),
        cSum (fun j => f j - g j) k = cSum f k - cSum g k := by
      intro f g k; induction k with
      | zero => simp only [cSum]; grind
      | succ t iht => simp only [cSum, iht]; grind
    rw [← hsub]; apply cSum_congr; intro j _; grind
  rw [hsplit, heig i hi,
    cSum_single (fun j => (if i = j then lam else 0) * v j) hi
      (fun j _ hne => by simp [Ne.symm hne]; grind)]
  simp only [↓reduceIte]; grind

/-! ### Matrix Powers & Exact Newton–Girard Recurrence -/

/-- Exact rational matrix power `M^k` (`qMatOne M.rows` for `k = 0`). -/
@[expose] public def qMatPow (M : FmpqMat) : Nat → FmpqMat
  | 0 => qMatOne M.rows
  | k + 1 => qMatMul M (qMatPow M k)

public theorem qMatPow_dims (M : FmpqMat) (_hsq : M.rows = M.cols) (k : Nat) :
    (qMatPow M k).rows = M.rows ∧ (qMatPow M k).cols = M.rows := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih => exact ⟨rfl, ih.2⟩

/-- Newton–Girard recurrence reconstructing monic degree-`n` polynomial `[c_0, ..., c_{n-1}, 1]`
from power sums `p : Nat → Rat` (`c_n = 1`, `c_{n-k} = -(1/k) ∑_{j=1}^k c_{n-k+j} * p j`). -/
@[expose] public def newtonGirardLoop (p : Nat → Rat) : Nat → Nat → List Rat → List Rat
  | 0, _, cs => cs
  | rem + 1, k, cs =>
    let s := polyRatSum (fun j => cs.getD j 0 * p (j + 1)) k
    let ck := -s / (k : Rat)
    newtonGirardLoop p rem (k + 1) (ck :: cs)

@[expose] public def newtonGirardPoly (n : Nat) (p : Nat → Rat) : FmpqPoly :=
  qPolyNormalise (newtonGirardLoop p n 1 [1])

public theorem qMatMul_assoc_get {A B C : FmpqMat}
    (h1 : A.cols = B.rows) (h2 : B.cols = C.rows) {i j : Nat}
    (hi : i < A.rows) (hj : j < C.cols) :
    (qMatMul (qMatMul A B) C).get i j = (qMatMul A (qMatMul B C)).get i j := by
  have hL0 : (qMatMul (qMatMul A B) C).get i j =
      polyRatSum (fun k => (qMatMul A B).get i k * C.get k j) B.cols :=
    qMatMul_get (a := qMatMul A B) (b := C) h2 hi hj
  have hR0 : (qMatMul A (qMatMul B C)).get i j =
      polyRatSum (fun t => A.get i t * (qMatMul B C).get t j) A.cols :=
    qMatMul_get (a := A) (b := qMatMul B C) h1 hi hj
  rw [hL0, hR0]
  have hL : polyRatSum (fun k => (qMatMul A B).get i k * C.get k j) B.cols =
      polyRatSum
        (fun k => polyRatSum (fun t => A.get i t * B.get t k * C.get k j) A.cols) B.cols := by
    apply polyRatSum_congr; intro k hk
    rw [qMatMul_get h1 hi hk, polyRatSum_mul_right]
  have hR : polyRatSum (fun t => A.get i t * (qMatMul B C).get t j) A.cols =
      polyRatSum
        (fun t => polyRatSum (fun k => A.get i t * (B.get t k * C.get k j)) B.cols) A.cols := by
    apply polyRatSum_congr; intro t ht
    rw [qMatMul_get h2 (h1 ▸ ht) hj, polyRatSum_mul_left]
  rw [hL, hR, polyRatSum_swap]
  apply polyRatSum_congr; intro t _; apply polyRatSum_congr; intro k _; grind

private theorem qMatPow_mul_comm (M : FmpqMat) (hsq : M.rows = M.cols) (k : Nat)
    {i j : Nat} (hi : i < M.rows) (hj : j < M.rows) :
    (qMatMul (qMatPow M k) M).get i j = (qMatPow M (k + 1)).get i j := by
  induction k generalizing i j with
  | zero =>
    have hdims := qMatPow_dims M hsq 0
    have hL0 : (qMatMul (qMatPow M 0) M).get i j =
        polyRatSum (fun t => (qMatPow M 0).get i t * M.get t j) (qMatPow M 0).cols :=
      qMatMul_get hdims.2 hi (hsq ▸ hj)
    have hR0 : (qMatPow M 1).get i j =
        polyRatSum (fun t => M.get i t * (qMatPow M 0).get t j) M.cols :=
      qMatMul_get (a := M) (b := qMatPow M 0) hsq.symm hi hj
    rw [hL0, hR0, hdims.2, ← hsq]
    rw [polyRatSum_congr (fun t ht => by
      have h1 : (qMatPow M 0).get i t = if i = t then 1 else 0 :=
        qMatOfFn_get M.rows M.rows _ hi ht
      rw [h1])]
    rw [polyRatSum_single _ hi (fun t _ hne => by simp [Ne.symm hne])]
    rw [polyRatSum_congr (fun t ht => by
      have h1 : (qMatPow M 0).get t j = if t = j then 1 else 0 :=
        qMatOfFn_get M.rows M.rows _ ht hj
      rw [h1])]
    rw [polyRatSum_single _ hj (fun t _ hne => by simp [hne])]
    simp only [↓reduceIte, Rat.one_mul, Rat.mul_one]
  | succ t ih =>
    have hd := qMatPow_dims M hsq t
    have hd1 := qMatPow_dims M hsq (t + 1)
    change (qMatMul (qMatMul M (qMatPow M t)) M).get i j =
      (qMatMul M (qMatPow M (t + 1))).get i j
    rw [qMatMul_assoc_get (by rw [← hsq, hd.1]) hd.2 hi (hsq ▸ hj)]
    rw [qMatMul_get (a := M) (b := qMatMul (qMatPow M t) M) (by rw [← hsq]; exact hd.1.symm) hi
        (hsq ▸ hj),
      qMatMul_get (a := M) (b := qMatPow M (t + 1)) (by rw [← hsq]; exact hd1.1) hi
        (by rw [hd1.2]; exact hj)]
    rw [← hsq]
    exact polyRatSum_congr fun r hr => by rw [ih hr hj]

/-- **Exact Newton's Identities (`newtonGirard_eq_charpoly`):**
reconstructing a polynomial from matrix power-sum traces `p_k = tr(M^k)` via Newton–Girard
yields the EXACT same polynomial as Faddeev–LeVerrier `charpoly M`! -/
public theorem newtonGirard_eq_charpoly {M : FmpqMat} (hsq : M.rows = M.cols) :
    newtonGirardPoly M.rows (fun k => qMatTrace (qMatPow M k)) = charpoly M := by
  cases hn : M.rows with
  | zero => unfold newtonGirardPoly newtonGirardLoop charpoly; rw [hn]; rfl
  | succ n' =>
    let n := n' + 1
    have hrows : M.rows = n := hn
    have hcols : M.cols = n := hsq.symm.trans hn
    let trP : Nat → Rat := fun k => qMatTrace (qMatPow M k)
    have hloopEq : ∀ (rem k : Nat) (cs : List Rat) (mCur : FmpqMat),
        rem + k = n + 1 → 2 ≤ k →
        mCur.rows = n → mCur.cols = n →
        (∀ i j, i < n → j < n →
          mCur.get i j = polyRatSum
            (fun r => cs.getD (r + 1) 0 * (qMatPow M (r + 1)).get i j) (k - 1)) →
        newtonGirardLoop trP rem k cs = charpolyLoop M n rem mCur cs := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _ _ _ _; rfl
      | succ r' ih =>
        intro k cs mCur hrk hk2 hmr hmc hmCur
        have hkn : n - r' = k := by omega
        let mShift := FmpqMat.ofFn n n fun i j =>
          mCur.get i j + if i = j then cs.headD 0 else 0
        let mNext := qMatMul M mShift
        have hmShift_get : ∀ i j, i < n → j < n →
            mShift.get i j = polyRatSum (fun r => cs.getD r 0 * (qMatPow M r).get i j) k := by
          intro i j hi hj
          rw [qMatOfFn_get n n _ hi hj, hmCur i j hi hj]
          have hhead : cs.headD 0 = cs.getD 0 0 := by cases cs <;> rfl
          have hI : (qMatPow M 0).get i j = if i = j then 1 else 0 := by
            unfold qMatPow qMatOne; rw [hrows]; exact qMatOfFn_get n n _ hi hj
          have hshift : ∀ (f : Nat → Rat) (t : Nat),
              f 0 + polyRatSum (fun r => f (r + 1)) t = polyRatSum f (t + 1) := by
            intro f t; induction t with
            | zero => simp only [polyRatSum]; grind
            | succ u ihu =>
              change f 0 + (polyRatSum (fun r => f (r + 1)) u + f (u + 1)) =
                polyRatSum f (u + 1) + f (u + 1)
              rw [← ihu]; grind
          have hk1 : (k - 1) + 1 = k := by omega
          rw [← hk1, ← hshift (fun r => cs.getD r 0 * (qMatPow M r).get i j) (k - 1), hI, ← hhead]
          split <;> grind
        have hmNext_get : ∀ i j, i < n → j < n →
            mNext.get i j = polyRatSum (fun r => cs.getD r 0 * (qMatPow M (r + 1)).get i j) k := by
          intro i j hi hj
          rw [qMatMul_get (by rw [hcols]; rfl) (by omega) hj, hcols]
          have hcon : polyRatSum (fun t => M.get i t * mShift.get t j) n =
              polyRatSum (fun t =>
                polyRatSum (fun r => cs.getD r 0 * (M.get i t * (qMatPow M r).get t j)) k) n := by
            apply polyRatSum_congr; intro t ht
            rw [hmShift_get t j ht hj, polyRatSum_mul_left]
            apply polyRatSum_congr; intro r _; grind
          rw [hcon, polyRatSum_swap]
          apply polyRatSum_congr; intro r _
          rw [← polyRatSum_mul_left]
          congr 1
          have hpow1 : (qMatPow M (r + 1)).get i j =
              polyRatSum (fun t => M.get i t * (qMatPow M r).get t j) n := by
            have hd := qMatPow_dims M hsq r
            change (qMatMul M (qMatPow M r)).get i j = _
            rw [qMatMul_get (a := M) (b := qMatPow M r)
              (by rw [← hsq, hd.1]) (by omega) (by rw [hd.2, hrows]; exact hj), hcols]
          exact hpow1.symm
        have htr : qMatTrace mNext = polyRatSum (fun r => cs.getD r 0 * trP (r + 1)) k := by
          unfold qMatTrace
          have hmr : mNext.rows = n := hrows
          rw [hmr]
          have hcon : polyRatSum (fun i => mNext.get i i) n =
              polyRatSum (fun i =>
                polyRatSum (fun r => cs.getD r 0 * (qMatPow M (r + 1)).get i i) k) n :=
            polyRatSum_congr fun i hi => hmNext_get i i hi hi
          rw [hcon, polyRatSum_swap]
          apply polyRatSum_congr; intro r _
          rw [← polyRatSum_mul_left]
          congr 1; unfold trP qMatTrace; rw [(qMatPow_dims M hsq (r + 1)).1, hrows]
        simp only [newtonGirardLoop, charpolyLoop]
        change newtonGirardLoop trP r' (k + 1)
            ((-polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) k / (k : Rat)) :: cs) =
          charpolyLoop M n r' mNext ((-(qMatTrace mNext) / ((n - r' : Nat) : Rat)) :: cs)
        rw [hkn, htr]
        apply ih (k + 1) _ mNext (by omega) (by omega) (by dsimp [mNext, qMatMul]; exact hrows) rfl
        intro i j hi hj
        simp only [Nat.add_sub_cancel, List.getD_cons_succ]
        exact hmNext_get i j hi hj
    unfold newtonGirardPoly charpoly
    rw [hn]
    change qPolyNormalise (newtonGirardLoop trP (n' + 1) 1 [1]) =
      qPolyNormalise (charpolyLoop M n n' M [-(qMatTrace M), 1])
    simp only [newtonGirardLoop, polyRatSum, List.getD_cons_zero]
    have htr1 : (0 + (1 : Rat) * trP 1) = qMatTrace M := by
      have hM1 : qMatTrace (qMatPow M 1) = qMatTrace M := by
        unfold qMatTrace; rw [(qMatPow_dims M hsq 1).1, hrows]
        apply polyRatSum_congr; intro i hi
        change (qMatMul M (qMatOne M.rows)).get i i = M.get i i
        rw [qMatMul_get (a := M) (b := qMatOne M.rows)
          (by rw [← hsq]; rfl) (by omega) (by rw [hrows]; exact hi), hcols]
        rw [polyRatSum_congr (fun t ht => by
          have h1 : (qMatOne M.rows).get t i = if t = i then 1 else 0 :=
            qMatOfFn_get M.rows M.rows _ (by omega) (by omega)
          rw [h1])]
        rw [polyRatSum_single _ hi (fun t _ hne => by simp [hne])]
        simp only [↓reduceIte, Rat.mul_one]
      dsimp only [trP]; rw [hM1]; grind
    have hdiv1 : -(0 + (1 : Rat) * trP 1) / ((1 : Nat) : Rat) = -(qMatTrace M) := by
      rw [htr1, Rat.div_def]; grind
    rw [hdiv1]
    congr 1
    apply hloopEq n' 2 [-(qMatTrace M), 1] M (by omega) (by omega) hrows hcols
    intro i j hi hj
    simp only [Nat.reduceSub, polyRatSum, List.getD_cons_succ, List.getD_cons_zero]
    have hM1 : (qMatPow M 1).get i j = M.get i j := by
      change (qMatMul M (qMatOne M.rows)).get i j = M.get i j
      rw [qMatMul_get (a := M) (b := qMatOne M.rows)
        (by rw [← hsq]; rfl) (by omega) (by rw [hrows]; exact hj), hcols]
      rw [polyRatSum_congr (fun t ht => by
        have h1 : (qMatOne M.rows).get t j = if t = j then 1 else 0 :=
          qMatOfFn_get M.rows M.rows _ (by omega) (by omega)
        rw [h1])]
      rw [polyRatSum_single _ hj (fun t _ hne => by simp [hne])]
      simp only [↓reduceIte, Rat.mul_one]
    rw [hM1]; grind


/-! ## `#assert_std3` Verification Guards -/

#assert_std3 detC_eq_zero_of_mulVec_eq_zero
#assert_std3 mul_adjC
#assert_std3 detPoly_deriv
#assert_std3 charpoly_eq_charPolyDet
#assert_std3 charpoly_isCharpoly
#assert_std3 charpoly_root_of_eigen
#assert_std3 newtonGirard_eq_charpoly

end LeanQbe.T.Examples.Flint.Proofs
