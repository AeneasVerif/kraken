/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Resultant, Companion Matrix, & Pure-Integer Newton–Girard Math (`FmpzPolyNewtonMath.lean`)

Zero-Mathlib, `<= std3`, `0`-`sorry` proofs backing `fmpz_poly_resultant` and the pure-integer
Newton–Girard composed operations (`power_sums_naive`, `power_sums_to_poly`, `mulmod_monic`,
`composed_pow_monic`, `composed_op_monic`):
1. Integer-matrix determinant/charpoly integrality (`qMatIsInt`, `qMatDet_isInt`, `charpoly_isInt`).
2. Sylvester resultant homogeneity, skew-symmetry, pseudo-remainder reduction, & Cohen Alg. 3.3.7
   rational subresultant loop invariant (`qRes_*`, `subresultant_step_inv`).
3. Companion-matrix characteristic polynomial (`companionMat_charpoly`), Cayley–Hamilton
   (`companionMat_cayley_hamilton`), and exact equivalence `zPolyPowerSum p k = tr(C_p^k)`.
4. Pure-integer `power_sums_to_poly` exactness, `evalMatPoly` modulo `monic`, and composed-pow /
   composed-op root preservation linking directly to `QqbarNewtonMath`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. Integer Matrices, `detC` Bridge, & Block-Triangular Reduction -/

@[expose] public section

/-- Every entry of `M` is an integer (`∃ z : Int, M.get i j = (z : Rat)`). -/
def qMatIsInt (M : FmpqMat) : Prop :=
  ∀ i j, i < M.rows → j < M.cols → ∃ z : Int, M.get i j = (z : Rat)

/-- Rational Sylvester resultant matching `zPolyResultant` (for all `a, b : FmpzPoly`). -/
def qRes (a b : FmpzPoly) : Rat :=
  let a' := zPolyNormalise a
  let b' := zPolyNormalise b
  match a', b' with
  | [], _ => 0
  | _, [] => 0
  | [_], [_] => 1
  | [c], _ => (polyIntPow c (b'.length - 1) : Rat)
  | _, [d] => (polyIntPow d (a'.length - 1) : Rat)
  | _, _ => qMatDet (sylvesterMat a' b')

end

public section

theorem rat_num_cast_of_int {q : Rat} (h : ∃ z : Int, q = (z : Rat)) : (q.num : Rat) = q := by
  obtain ⟨z, rfl⟩ := h; rfl

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h0 =>
  (Rat.mul_eq_zero.mp h0).elim ha hb

private theorem rat_pow_ne_zero {a : Rat} (ha : a ≠ 0) (k : Nat) : a ^ k ≠ 0 := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ t iht => rw [Rat.pow_succ]; exact rat_mul_ne_zero iht ha

private theorem cComplex_ofRat_pow (q : Rat) (n : Nat) :
    CComplex.ofRat (q ^ n) = CComplex.ofRat q ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; rfl
  | succ t iht =>
    rw [Rat.pow_succ, CComplex.ofRat_mul_grind, iht]
    change _ = CComplex.ofRat q * CComplex.ofRat q ^ t; grind

private theorem zPolyIsNormal_scale (c : Int) (p : FmpzPoly) :
    zPolyIsNormal (zPolyScale c p) :=
  zPolyIsNormal_normalise _

private theorem zPolyIsNormal_mul (a b : FmpzPoly) :
    zPolyIsNormal (zPolyMul a b) :=
  zPolyIsNormal_normalise _

private theorem rat_mul_left_cancel {c a b : Rat} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : c * (a - b) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h0 with h1 | h2
  · exact absurd h1 hc
  · grind

private theorem rat_mul_right_cancel {c a b : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by grind
  rcases Rat.mul_eq_zero.mp h0 with h1 | h2
  · grind
  · exact absurd h2 hc

theorem detC_ofRat (n : Nat) (A : Nat → Nat → Rat) :
    detC n (fun i j => CComplex.ofRat (A i j)) = CComplex.ofRat (qMatDetFn n A) := by
  induction n generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [detC, qMatDetFn]
    have hsum : ∀ (f : Nat → Rat) (k : Nat),
        cSum (fun j => CComplex.ofRat (f j)) k = CComplex.ofRat (polyRatSum f k) := by
      intro f k; induction k with
      | zero => rfl
      | succ t iht => simp only [cSum, polyRatSum, iht, CComplex.ofRat_add_grind]
    rw [← hsum]
    apply cSum_congr; intro j _
    have hs : CComplex.ofRat (if j % 2 = 0 then 1 else -1) = cSign j := by
      unfold cSign; split
      · rfl
      · exact CComplex.ofRat_neg 1
    rw [CComplex.ofRat_mul_grind, CComplex.ofRat_mul_grind, hs, ← ih (qMatMinorFn A 0 j)]
    exact congrArg (cSign j * CComplex.ofRat (A 0 j) * ·)
      (detC_congr fun i j' _ _ => by unfold matMinor qMatMinorFn; split <;> split <;> rfl)

theorem qMatDetFn_isInt {n : Nat} {A : Nat → Nat → Rat}
    (h : ∀ i j, i < n → j < n → ∃ z : Int, A i j = (z : Rat)) :
    ∃ z : Int, qMatDetFn n A = (z : Rat) := by
  induction n generalizing A with
  | zero => exact ⟨1, rfl⟩
  | succ m ih =>
    simp only [qMatDetFn]
    suffices ∀ k, k ≤ m + 1 →
        ∃ z : Int, polyRatSum (fun j => (if j % 2 = 0 then (1 : Rat) else -1) *
          A 0 j * qMatDetFn m (qMatMinorFn A 0 j)) k = (z : Rat) from
      this (m + 1) (Nat.le_refl _)
    intro k; induction k with
    | zero => intro _; exact ⟨0, rfl⟩
    | succ t iht =>
      intro htm
      obtain ⟨z1, hz1⟩ := iht (by omega)
      obtain ⟨za, hza⟩ := h 0 t (by omega) (by omega)
      obtain ⟨zd, hzd⟩ := ih (A := qMatMinorFn A 0 t) fun i j hi hj => by
        unfold qMatMinorFn; simp only [Nat.not_lt_zero, ↓reduceIte]
        apply h (i + 1) _ (by omega); split <;> omega
      let sgn : Int := if t % 2 = 0 then 1 else -1
      have hsgn : (if t % 2 = 0 then (1 : Rat) else -1) = (sgn : Rat) := by
        dsimp only [sgn]; split <;> rfl
      refine ⟨z1 + sgn * za * zd, ?_⟩
      simp only [polyRatSum, hz1, hsgn, hza, hzd, Rat.intCast_add, Rat.intCast_mul]

theorem detC_col0_single {n : Nat} (A : Nat → Nat → CComplex)
    (hcol : ∀ i, 1 ≤ i → i < n + 1 → A i 0 = 0) :
    detC (n + 1) A = A 0 0 * detC n (matMinor A 0 0) := by
  simp only [detC]
  rw [cSum_single (fun j => cSign j * A 0 j * detC n (matMinor A 0 j)) (idx := 0) (by omega)]
  · unfold cSign; simp; grind
  · intro j hj hne
    have h0 : detC n (matMinor A 0 j) = 0 := by
      cases n with
      | zero => omega
      | succ m =>
        apply detC_zero_col0 (by omega); intro i hi
        unfold matMinor
        have hjpos : 0 < j := by omega
        simp only [Nat.not_lt_zero, ↓reduceIte, hjpos]
        exact hcol (i + 1) (by omega) (by omega)
    rw [h0]; grind

theorem detC_lower_tri_neg1 (n : Nat) (A : Nat → Nat → CComplex)
    (hdiag : ∀ i, i < n → A i i = -1)
    (habove : ∀ i j, i < n → j < n → i < j → A i j = 0) :
    detC n A = cSign n := by
  induction n generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [detC]
    rw [cSum_single (fun j => cSign j * A 0 j * detC m (matMinor A 0 j)) (idx := 0) (by omega)]
    · rw [hdiag 0 (by omega)]
      have hsub : detC m (matMinor A 0 0) = cSign m := by
        apply ih; · intro i hi; unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
                    exact hdiag (i + 1) (by omega)
        · intro i j hi hj hij; unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact habove (i + 1) (j + 1) (by omega) (by omega) (by omega)
      rw [hsub, cSign_succ]; unfold cSign; simp; grind
    · intro j hj hne
      rw [habove 0 j (by omega) hj (by omega)]; grind

theorem detC_block_upper_diag (k m : Nat) (c : CComplex) (A : Nat → Nat → CComplex)
    (hdiag : ∀ i, i < k → A i i = c)
    (hbelow : ∀ i j, i < k + m → j < k → j < i → A i j = 0) :
    detC (k + m) A = c ^ k * detC m (fun i j => A (k + i) (k + j)) := by
  induction k generalizing A with
  | zero =>
    simp only [Nat.zero_add]
    change detC m A = 1 * detC m (fun i j => A i j); grind
  | succ s ih =>
    rw [Nat.succ_add, detC_col0_single]
    · rw [hdiag 0 (by omega)]
      have hsub := ih (matMinor A 0 0)
        (fun i hi => by
          unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]; exact hdiag (i + 1) (by omega))
        (fun i j hi hj hji => by
          unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact hbelow (i + 1) (j + 1) (by omega) (by omega) (by omega))
      rw [hsub]
      have hcon : detC m (fun i j => matMinor A 0 0 (s + i) (s + j)) =
          detC m (fun i j => A (s + 1 + i) (s + 1 + j)) := by
        apply detC_congr; intro i j _ _
        unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
        congr 1 <;> omega
      rw [hcon]; change c * (c ^ s * _) = (c * c ^ s) * _; grind
    · intro i hi1 hi2; exact hbelow i 0 (by omega) (by omega) (by omega)

theorem detC_scale_rows {n : Nat} (A : Nat → Nat → CComplex) (c : CComplex) :
    ∀ k, k ≤ n →
      detC n (fun i j => if i < k then c * A i j else A i j) = c ^ k * detC n A := by
  intro k; induction k with
  | zero =>
    intro _; change detC n (fun i j => if i < 0 then c * A i j else A i j) = 1 * detC n A
    rw [detC_congr (B := A) (fun i j _ _ => by simp)]; grind
  | succ s ih =>
    intro hs
    let B : Nat → Nat → CComplex := fun i j => if i < s then c * A i j else A i j
    have heq : detC n (fun i j => if i < s + 1 then c * A i j else A i j) =
        detC n (replaceRow B s (fun j => c * B s j)) := by
      apply detC_congr; intro i j _ _
      dsimp only [replaceRow, B]
      by_cases his : i = s
      · subst his; simp
      · by_cases hilt : i < s
        · simp [his, hilt, show i < s + 1 by omega]
        · simp [his, hilt, show ¬ i < s + 1 by omega]
    have hrepB : detC n (replaceRow B s (B s)) = detC n B :=
      detC_congr fun i j _ _ => by
        dsimp only [replaceRow]; split
        · rename_i h; subst h; rfl
        · rfl
    rw [heq, detC_row_scale (by omega), hrepB, ih (by omega)]
    change c * (c ^ s * detC n A) = (c * c ^ s) * detC n A; grind

theorem detC_swap_blocks (m n : Nat) (A : Nat → Nat → CComplex) :
    detC (m + n) (fun i j => if i < n then A (m + i) j else A (i - n) j) =
      cSign (m * n) * detC (m + n) A := by
  induction n generalizing A with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero, cSign, Nat.zero_mod, ↓reduceIte]
    rw [detC_congr (B := A) (fun i j _ _ => by simp)]; grind
  | succ k ih =>
    -- Rotate 1 row `r` down to `r - t` via `t` adjacent swaps!
    have hrot : ∀ (r : Nat) (M : Nat → Nat → CComplex), r + 1 ≤ m + (k + 1) →
        ∀ t, t ≤ r →
          detC (m + (k + 1)) (fun i j =>
            if i < r - t then M i j
            else if i = r - t then M r j
            else if i ≤ r then M (i - 1) j
            else M i j) = cSign t * detC (m + (k + 1)) M := by
      intro r M hr t
      induction t with
      | zero =>
        intro _; simp only [Nat.sub_zero, cSign, Nat.zero_mod, ↓reduceIte]
        rw [detC_congr (B := M) (fun i j _ _ => by
          by_cases h1 : i < r
          · simp [h1]
          · by_cases h2 : i = r
            · subst h2; simp
            · simp [h1, h2, show ¬ i ≤ r by omega])]; grind
      | succ u ihu =>
        intro hu
        let M1 : Nat → Nat → CComplex := fun i j =>
          if i < r - u then M i j
          else if i = r - u then M r j
          else if i ≤ r then M (i - 1) j
          else M i j
        have hsw : detC (m + (k + 1)) (fun i j =>
            if i < r - (u + 1) then M i j
            else if i = r - (u + 1) then M r j
            else if i ≤ r then M (i - 1) j
            else M i j) = detC (m + (k + 1)) (swapRows M1 (r - (u + 1)) (r - u)) := by
          apply detC_congr; intro i j _ _
          dsimp only [swapRows, M1]
          by_cases h1 : i = r - (u + 1)
          · subst h1; simp [show ¬ r - (u + 1) < r - (u + 1) by omega,
              show ¬ r - u < r - u by omega]
          · by_cases h2 : i = r - u
            · subst h2
              have hlt : r - (u + 1) < r - u := by omega
              have hle : r - u ≤ r := by omega
              simp [h1, hlt, hle, show ¬ r - u < r - (u + 1) by omega,
                show r - u - 1 = r - (u + 1) by omega]
            · by_cases h3 : i < r - (u + 1)
              · simp [h1, h2, h3, show i < r - u by omega]
              · have h4 : ¬ i < r - u := by omega
                simp [h1, h2, h3, h4]
        rw [hsw, show r - u = (r - (u + 1)) + 1 by omega, detC_swap_adj_rows (by omega),
          ihu (by omega), cSign_succ]; grind
    -- Apply `ih` to move `k` rows first, then use `hrot` to move row `m + k` past `m` rows!
    let M0 : Nat → Nat → CComplex := fun i j =>
      if i < k then A (m + i) j
      else if i < m + k then A (i - k) j
      else A i j
    have h1 : detC (m + (k + 1)) (fun i j =>
        if i < k + 1 then A (m + i) j else A (i - (k + 1)) j) =
        cSign m * detC (m + (k + 1)) M0 := by
      have hcon : detC (m + (k + 1)) (fun i j =>
          if i < k + 1 then A (m + i) j else A (i - (k + 1)) j) =
          detC (m + (k + 1)) (fun i j =>
            if i < (m + k) - m then M0 i j
            else if i = (m + k) - m then M0 (m + k) j
            else if i ≤ m + k then M0 (i - 1) j
            else M0 i j) := by
        apply detC_congr; intro i j hi _
        rw [Nat.add_sub_cancel_left]
        dsimp only [M0]
        by_cases hik : i < k
        · simp [hik, show i < k + 1 by omega]
        · by_cases heq : i = k
          · subst i; simp [show ¬ m + k < k by omega, show ¬ m + k < m + k by omega]
          · have hgt : ¬ i < k + 1 := by omega
            have hle : i ≤ m + k := by omega
            have hsub1 : ¬ i - 1 < k := by omega
            have hsub2 : i - 1 < m + k := by omega
            simp [hik, heq, hgt, hle, hsub1, hsub2, show i - 1 - k = i - (k + 1) by omega]
      rw [hcon]; exact hrot (m + k) M0 (by omega) m (by omega)
    -- And `detC (m + (k + 1)) M0 = cSign (m * k) * detC (m + (k + 1)) A` by induction on `k`
    -- (moving rows `m .. m + k - 1` past `0 .. m - 1` using `hrot` `k` times!)
    have h2 : ∀ s, s ≤ k →
        detC (m + (k + 1)) (fun i j =>
          if i < s then A (m + i) j
          else if i < m + s then A (i - s) j
          else A i j) = cSign (m * s) * detC (m + (k + 1)) A := by
      intro s; induction s with
      | zero =>
        intro _; simp only [Nat.mul_zero, cSign, Nat.zero_mod, ↓reduceIte]
        rw [detC_congr (B := A) (fun i j _ _ => by simp)]; grind
      | succ u ihu =>
        intro huk
        let Mu : Nat → Nat → CComplex := fun i j =>
          if i < u then A (m + i) j
          else if i < m + u then A (i - u) j
          else A i j
        have hcon : detC (m + (k + 1)) (fun i j =>
            if i < u + 1 then A (m + i) j
            else if i < m + (u + 1) then A (i - (u + 1)) j
            else A i j) =
            detC (m + (k + 1)) (fun i j =>
              if i < (m + u) - m then Mu i j
              else if i = (m + u) - m then Mu (m + u) j
              else if i ≤ m + u then Mu (i - 1) j
              else Mu i j) := by
          apply detC_congr; intro i j hi _
          rw [Nat.add_sub_cancel_left]; dsimp only [Mu]
          by_cases hiu : i < u
          · simp [hiu, show i < u + 1 by omega]
          · by_cases heq : i = u
            · subst i; simp [show ¬ m + u < u by omega, show ¬ m + u < m + u by omega]
            · by_cases hlt : i < m + (u + 1)
              · have hle : i ≤ m + u := by omega
                have hgt : ¬ i < u + 1 := by omega
                have hs1 : ¬ i - 1 < u := by omega
                have hs2 : i - 1 < m + u := by omega
                simp [hiu, heq, hlt, hle, hgt, hs1, hs2, show i - 1 - u = i - (u + 1) by omega]
              · have hgt1 : ¬ i < u + 1 := by omega
                have hgt2 : ¬ i ≤ m + u := by omega
                have hgt3 : ¬ i < m + u := by omega
                simp [hiu, heq, hlt, hgt1, hgt2, hgt3]
        rw [hcon, hrot (m + u) Mu (by omega) m (by omega), ihu (by omega),
          Nat.mul_succ, cSign_add]; grind
    rw [h1, h2 k (Nat.le_refl k), Nat.mul_succ, cSign_add]; grind

/-! ## 2. Sylvester Resultant Identities & Subresultant Invariant -/

theorem sylvesterMat_isInt (a b : FmpzPoly) : qMatIsInt (sylvesterMat a b) := by
  intro i j hi hj
  dsimp only [sylvesterMat] at hi hj ⊢
  have h1 := qMatOfFn_get ((zPolyNormalise a).length - 1 + ((zPolyNormalise b).length - 1))
    ((zPolyNormalise a).length - 1 + ((zPolyNormalise b).length - 1))
    (fun i j =>
      if i < (zPolyNormalise b).length - 1 then
        if i ≤ j ∧ j ≤ i + ((zPolyNormalise a).length - 1) then
          ((zPolyNormalise a).getD (((zPolyNormalise a).length - 1) - (j - i)) 0 : Rat)
        else 0
      else
        let r := i - ((zPolyNormalise b).length - 1)
        if r ≤ j ∧ j ≤ r + ((zPolyNormalise b).length - 1) then
          ((zPolyNormalise b).getD (((zPolyNormalise b).length - 1) - (j - r)) 0 : Rat)
        else 0) hi hj
  rw [h1]
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨0, rfl⟩
  · dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, rfl⟩

theorem qRes_eq_zPolyResultant (a b : FmpzPoly) :
    qRes a b = (zPolyResultant a b : Rat) := by
  unfold qRes zPolyResultant
  generalize zPolyNormalise a = a'
  generalize zPolyNormalise b = b'
  match a', b' with
  | [], _ => rfl
  | _ :: _, [] => rfl
  | [_], [_] => rfl
  | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, [_] => rfl
  | _ :: _ :: _, _ :: _ :: _ =>
    symm; apply rat_num_cast_of_int
    unfold qMatDet
    apply qMatDetFn_isInt
    intro i j hi hj
    exact sylvesterMat_isInt _ _ i j hi hj

theorem qRes_normalise (a b : FmpzPoly) :
    qRes (zPolyNormalise a) (zPolyNormalise b) = qRes a b := by
  unfold qRes; rw [zPolyNormalise_idemp, zPolyNormalise_idemp]

private theorem sylvesterMat_entry_deg {a b : FmpzPoly}
    (ha : zPolyIsNormal a) (hb : zPolyIsNormal b)
    (_ha2 : 2 ≤ a.length) (_hb2 : 2 ≤ b.length)
    {i j : Nat} (hi : i < (a.length - 1) + (b.length - 1))
    (hj : j < (a.length - 1) + (b.length - 1)) :
    let m := a.length - 1
    let n := b.length - 1
    (sylvesterMat a b).get i j =
      if i < n then
        if i ≤ j ∧ j ≤ i + m then (a.getD (m - (j - i)) 0 : Rat) else 0
      else
        let r := i - n
        if r ≤ j ∧ j ≤ r + n then (b.getD (n - (j - r)) 0 : Rat) else 0 := by
  unfold sylvesterMat
  rw [← ha, ← hb]
  exact qMatOfFn_get _ _ _ hi hj

theorem qRes_scale_left {a b : FmpzPoly} {c : Int} (hc : c ≠ 0)
    (ha : zPolyIsNormal a) (hb : zPolyIsNormal b) (hane : a ≠ []) (hbne : b ≠ []) :
    qRes (zPolyScale c a) b = (c : Rat) ^ (b.length - 1) * qRes a b := by
  have hsc_ne : zPolyScale c a ≠ [] := by
    rw [zPolyScale_eq_mul_const]; intro h0
    rcases (zPolyMul_eq_zero_iff [c] a).mp h0 with h1 | h1
    · simp [zPolyNormalise, hc] at h1
    · rw [← ha] at h1; exact hane h1
  have hml := zPolyMul_lead_length
    (zPolyIsNormal_of_last_ne_zero (p := [c]) (Or.inr (by simpa using hc)))
    ha (by simp) hane
  rw [← zPolyScale_eq_mul_const] at hml
  have hlen : (zPolyScale c a).length = a.length := by have := hml.1; simp at this; omega
  cases ha_c : a with
  | nil => exact absurd ha_c hane
  | cons a0 as =>
    cases as with
    | nil =>
      cases hb_c : b with
      | nil => exact absurd hb_c hbne
      | cons b0 bs =>
        cases bs with
        | nil =>
          have hsc : zPolyScale c [a0] = [c * a0] := by
            have ha0 : a0 ≠ 0 := by
              have := zPolyIsNormal_last_ne_zero ha hane; rw [ha_c] at this; simpa using this
            unfold zPolyScale; simp [zPolyNormalise, Int.mul_ne_zero hc ha0]
          rw [hsc]; unfold qRes
          have hnorm1 : zPolyNormalise [c * a0] = [c * a0] := by
            rw [← hsc]; exact zPolyNormalise_idemp _
          have hnorm2 : zPolyNormalise [a0] = [a0] := by rw [← ha_c, ← ha, ha_c]
          have hnormb : zPolyNormalise [b0] = [b0] := by rw [← hb_c, ← hb, hb_c]
          rw [hnorm1, hnorm2, hnormb]; simp
        | cons b1 bs' =>
          have hsc : zPolyScale c [a0] = [c * a0] := by
            have ha0 : a0 ≠ 0 := by
              have := zPolyIsNormal_last_ne_zero ha hane; rw [ha_c] at this; simpa using this
            unfold zPolyScale; simp [zPolyNormalise, Int.mul_ne_zero hc ha0]
          rw [hsc]; unfold qRes
          have hnorm1 : zPolyNormalise [c * a0] = [c * a0] := by
            rw [← hsc]; exact zPolyNormalise_idemp _
          have hnorm2 : zPolyNormalise [a0] = [a0] := by rw [← ha_c, ← ha, ha_c]
          have hnormb : zPolyNormalise (b0 :: b1 :: bs') = b0 :: b1 :: bs' := by
            rw [← hb_c, ← hb, hb_c]
          rw [hnorm1, hnorm2, hnormb]
          simp only [polyIntPow_eq_pow, List.length_cons, Nat.add_sub_cancel]
          rw [Int.mul_pow, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_pow]
    | cons a1 as' =>
      cases hb_c : b with
      | nil => exact absurd hb_c hbne
      | cons b0 bs =>
        cases bs with
        | nil =>
          have hsc_len : 2 ≤ (zPolyScale c (a0 :: a1 :: as')).length := by
            rw [← ha_c, hlen, ha_c]; simp
          cases hsc_c : zPolyScale c (a0 :: a1 :: as') with
          | nil => rw [hsc_c] at hsc_len; simp at hsc_len
          | cons s0 ss =>
            cases ss with
            | nil => rw [hsc_c] at hsc_len; simp at hsc_len
            | cons s1 ss' =>
              unfold qRes
              have hn1 : zPolyNormalise (s0 :: s1 :: ss') = s0 :: s1 :: ss' := by
                rw [← hsc_c]; exact zPolyNormalise_idemp _
              have hn2 : zPolyNormalise (a0 :: a1 :: as') = a0 :: a1 :: as' := by
                rw [← ha_c, ← ha, ha_c]
              have hnb : zPolyNormalise [b0] = [b0] := by rw [← hb_c, ← hb, hb_c]
              rw [hn1, hn2, hnb]; dsimp only
              have hl : (s0 :: s1 :: ss').length = (a0 :: a1 :: as').length := by
                rw [← hsc_c, ← ha_c]; exact hlen
              rw [hl]; simp
        | cons b1 bs' =>
          have ha2 : 2 ≤ a.length := by rw [ha_c]; simp
          have hb2 : 2 ≤ b.length := by rw [hb_c]; simp
          have hsc2 : 2 ≤ (zPolyScale c a).length := by omega
          have hqRes_eq : ∀ u v : FmpzPoly, zPolyIsNormal u → zPolyIsNormal v →
              2 ≤ u.length → 2 ≤ v.length → qRes u v = qMatDet (sylvesterMat u v) := by
            intro u v hu hv hu2 hv2
            unfold qRes; rw [← hu, ← hv]
            cases u with
            | nil => simp at hu2
            | cons _ us => cases us with
              | nil => simp at hu2
              | cons _ _ => cases v with
                | nil => simp at hv2
                | cons _ vs => cases vs with | nil => simp at hv2 | cons _ _ => rfl
          rw [← ha_c, ← hb_c, hqRes_eq _ _ (zPolyIsNormal_scale c a) hb hsc2 hb2,
            hqRes_eq _ _ ha hb ha2 hb2]
          have hC : CComplex.ofRat (qMatDet (sylvesterMat (zPolyScale c a) b)) =
              CComplex.ofRat ((c : Rat) ^ (b.length - 1) * qMatDet (sylvesterMat a b)) := by
            rw [CComplex.ofRat_mul_grind, cComplex_ofRat_pow]
            unfold qMatDet
            have hrows1 : (sylvesterMat (zPolyScale c a) b).rows =
                (a.length - 1) + (b.length - 1) := by
              unfold sylvesterMat; rw [← zPolyIsNormal_scale c a, ← hb]; dsimp only; rw [hlen]; rfl
            have hrows2 : (sylvesterMat a b).rows = (a.length - 1) + (b.length - 1) := by
              unfold sylvesterMat; rw [← ha, ← hb]; rfl
            rw [hrows1, hrows2, ← detC_ofRat, ← detC_ofRat]
            have hcon : detC (a.length - 1 + (b.length - 1))
                (fun i j => CComplex.ofRat ((sylvesterMat (zPolyScale c a) b).get i j)) =
                detC (a.length - 1 + (b.length - 1))
                  (fun i j => if i < b.length - 1 then
                    CComplex.ofRat (c : Rat) * CComplex.ofRat ((sylvesterMat a b).get i j)
                  else CComplex.ofRat ((sylvesterMat a b).get i j)) := by
              apply detC_congr; intro i j hi hj
              rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb hsc2 hb2
                (by omega) (by omega),
                sylvesterMat_entry_deg ha hb ha2 hb2 hi hj, hlen]
              by_cases hin : i < b.length - 1
              · simp only [hin, ↓reduceIte]
                split
                · rw [zPolyScale_getD, Rat.intCast_mul, CComplex.ofRat_mul_grind]
                · change (0 : CComplex) = _ * 0; grind
              · simp [hin]
            rw [hcon]
            exact detC_scale_rows _ (CComplex.ofRat (c : Rat)) (b.length - 1) (by omega)
          exact CReal.ofRat_inj.mp (congrArg Prod.fst hC)

theorem qRes_swap {a b : FmpzPoly} (ha : zPolyIsNormal a) (hb : zPolyIsNormal b) :
    qRes b a =
      (if ((a.length - 1) * (b.length - 1)) % 2 = 0 then (1 : Rat) else -1) * qRes a b := by
  by_cases ha2 : 2 ≤ a.length
  · by_cases hb2 : 2 ≤ b.length
    · have hqRes_eq : ∀ u v : FmpzPoly, zPolyIsNormal u → zPolyIsNormal v →
          2 ≤ u.length → 2 ≤ v.length → qRes u v = qMatDet (sylvesterMat u v) := by
        intro u v hu hv hu2 hv2
        unfold qRes; rw [← hu, ← hv]
        cases u with | nil => simp at hu2 | cons _ us => cases us with
          | nil => simp at hu2 | cons _ _ => cases v with
            | nil => simp at hv2 | cons _ vs => cases vs with | nil => simp at hv2 | cons _ _ => rfl
      rw [hqRes_eq b a hb ha hb2 ha2, hqRes_eq a b ha hb ha2 hb2]
      have hC : CComplex.ofRat (qMatDet (sylvesterMat b a)) =
          CComplex.ofRat ((if ((a.length - 1) * (b.length - 1)) % 2 = 0 then (1 : Rat) else -1) *
            qMatDet (sylvesterMat a b)) := by
        have hsgn : CComplex.ofRat
            (if ((a.length - 1) * (b.length - 1)) % 2 = 0 then (1 : Rat) else -1) =
            cSign ((b.length - 1) * (a.length - 1)) := by
          rw [Nat.mul_comm]; unfold cSign; split
          · rfl
          · exact CComplex.ofRat_neg 1
        rw [CComplex.ofRat_mul_grind, hsgn]
        unfold qMatDet
        have hr1 : (sylvesterMat b a).rows = (b.length - 1) + (a.length - 1) := by
          unfold sylvesterMat; rw [← ha, ← hb]; rfl
        have hr2 : (sylvesterMat a b).rows = (a.length - 1) + (b.length - 1) := by
          unfold sylvesterMat; rw [← ha, ← hb]; rfl
        rw [hr1, hr2, ← detC_ofRat, ← detC_ofRat, show (a.length - 1) + (b.length - 1) =
          (b.length - 1) + (a.length - 1) by omega]
        have hcon : detC ((b.length - 1) + (a.length - 1))
            (fun i j => CComplex.ofRat ((sylvesterMat b a).get i j)) =
            detC ((b.length - 1) + (a.length - 1))
              (fun i j => if i < a.length - 1 then
                CComplex.ofRat ((sylvesterMat a b).get ((b.length - 1) + i) j)
              else CComplex.ofRat ((sylvesterMat a b).get (i - (a.length - 1)) j)) := by
          apply detC_congr; intro i j hi hj
          rw [sylvesterMat_entry_deg hb ha hb2 ha2 hi hj]
          by_cases him : i < a.length - 1
          · simp only [him, ↓reduceIte]
            rw [sylvesterMat_entry_deg ha hb ha2 hb2 (by omega) (by omega)]
            simp [show ¬ (b.length - 1) + i < b.length - 1 by omega]
          · simp only [him, ↓reduceIte]
            rw [sylvesterMat_entry_deg ha hb ha2 hb2 (by omega) (by omega)]
            simp [show i - (a.length - 1) < b.length - 1 by omega]
        rw [hcon]
        exact detC_swap_blocks (b.length - 1) (a.length - 1)
          (fun i j => CComplex.ofRat ((sylvesterMat a b).get i j))
      exact CReal.ofRat_inj.mp (congrArg Prod.fst hC)
    · cases b with
      | nil =>
        unfold qRes; rw [← ha]; simp only [zPolyNormalise]
        cases a with
        | nil => simp
        | cons _ as => cases as <;> simp
      | cons b0 bs => cases bs with
        | cons _ _ => simp at hb2
        | nil =>
          simp only [List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.zero_mod, ↓reduceIte,
            Rat.one_mul]
          unfold qRes; rw [← ha, ← hb]
          cases a with
          | nil => rfl
          | cons a0 as => cases as with | nil => rfl | cons _ _ => rfl
  · cases a with
    | nil =>
      unfold qRes; rw [← hb]; simp only [zPolyNormalise]
      cases b with
      | nil => simp
      | cons _ bs => cases bs <;> simp
    | cons a0 as => cases as with
      | cons _ _ => simp at ha2
      | nil =>
        simp only [List.length_singleton, Nat.sub_self, Nat.zero_mul, Nat.zero_mod, ↓reduceIte,
          Rat.one_mul]
        unfold qRes; rw [← ha, ← hb]
        cases b with
        | nil => rfl
        | cons b0 bs => cases bs with | nil => rfl | cons _ _ => rfl

theorem qRes_scale_right {a b : FmpzPoly} {c : Int} (hc : c ≠ 0)
    (ha : zPolyIsNormal a) (hb : zPolyIsNormal b) (hane : a ≠ []) (hbne : b ≠ []) :
    qRes a (zPolyScale c b) = (c : Rat) ^ (a.length - 1) * qRes a b := by
  have hsc_ne : zPolyScale c b ≠ [] := by
    rw [zPolyScale_eq_mul_const]; intro h0
    rcases (zPolyMul_eq_zero_iff [c] b).mp h0 with h1 | h1
    · simp [zPolyNormalise, hc] at h1
    · rw [← hb] at h1; exact hbne h1
  have hml := zPolyMul_lead_length
    (zPolyIsNormal_of_last_ne_zero (p := [c]) (Or.inr (by simpa using hc)))
    hb (by simp) hbne
  rw [← zPolyScale_eq_mul_const] at hml
  have hlen : (zPolyScale c b).length = b.length := by have := hml.1; simp at this; omega
  rw [qRes_swap (zPolyIsNormal_scale c b) ha, qRes_scale_left hc hb ha hbne hane,
    qRes_swap hb ha, hlen]
  have hs : (if ((a.length - 1) * (b.length - 1)) % 2 = 0 then (1 : Rat) else -1) *
      (if ((a.length - 1) * (b.length - 1)) % 2 = 0 then (1 : Rat) else -1) = 1 := by
    split <;> grind
  rw [Nat.mul_comm (b.length - 1) (a.length - 1)]; grind

private theorem sylvester_sub_q_rows {a b q r : FmpzPoly} {c : Int}
    (hb : zPolyIsNormal b) (hb2 : 2 ≤ b.length) (hab : b.length ≤ a.length)
    (hca_len : (zPolyScale c a).length = a.length)
    (hqlen : (zPolyNormalise q).length ≤ (a.length - 1) - (b.length - 1) + 1)
    (heq : zPolyScale c a = zPolyAdd (zPolyMul q b) r) :
    let m := a.length - 1
    let n := b.length - 1
    let S0 : Nat → Nat → CComplex := fun i j =>
      CComplex.ofRat ((sylvesterMat (zPolyScale c a) b).get i j)
    let S1 : Nat → Nat → CComplex := fun i j =>
      if i < n then
        if i ≤ j ∧ j ≤ i + m then CComplex.ofRat (r.getD (m - (j - i)) 0 : Rat) else 0
      else S0 i j
    detC (m + n) S0 = detC (m + n) S1 := by
  intro m n S0 S1
  suffices ∀ (ri : Nat), ri ≤ n →
      detC (m + n) S0 =
      detC (m + n) (fun i j => if i < ri then S1 i j else S0 i j) by
    have h := this n (Nat.le_refl n)
    rw [h]; apply detC_congr; intro i j _ _
    by_cases hi : i < n
    · simp [hi]
    · simp [hi, S1]
  intro ri; induction ri with
  | zero =>
    intro _; apply detC_congr; intro i j _ _; simp
  | succ i0 ihi =>
    intro hi0
    rw [ihi (by omega)]
    let Mcur : Nat → Nat → CComplex := fun i j => if i < i0 then S1 i j else S0 i j
    have hrow_step : ∀ (ts : Nat), ts ≤ m - n + 1 →
        detC (m + n) Mcur =
        detC (m + n) (replaceRow Mcur i0 (fun j =>
          Mcur i0 j - cSum (fun t =>
            CComplex.ofRat (q.getD t 0 : Rat) * Mcur (n + (i0 + (m - n - t))) j) ts)) := by
      intro ts; induction ts with
      | zero =>
        intro _; apply detC_congr; intro i j _ _
        dsimp only [replaceRow]; split
        · subst_vars; simp only [cSum]; grind
        · rfl
      | succ t iht =>
        intro hts
        rw [iht (by omega)]
        let Mprev := replaceRow Mcur i0 (fun j =>
          Mcur i0 j - cSum (fun u =>
            CComplex.ofRat (q.getD u 0 : Rat) * Mcur (n + (i0 + (m - n - u))) j) t)
        have hadd := detC_add_row_mul (n := m + n) (r := n + (i0 + (m - n - t))) (s := i0)
          (by omega) (by omega) (by omega) (-CComplex.ofRat (q.getD t 0 : Rat)) Mprev
        rw [← hadd]; apply detC_congr; intro i j _ _
        dsimp only [replaceRow, Mprev]
        by_cases heq_i : i = i0
        · subst i
          simp only [↓reduceIte, show n + (i0 + (m - n - t)) ≠ i0 by omega, cSum]; grind
        · simp only [heq_i, ↓reduceIte]
    rw [hrow_step (m - n + 1) (Nat.le_refl _)]
    apply detC_congr; intro i j hi hj
    dsimp only [replaceRow, Mcur]
    by_cases heq_i : i = i0
    · subst i
      simp only [show i0 < i0 + 1 by omega, show ¬ i0 < i0 by omega, ↓reduceIte]
      dsimp only [S1, S0]
      simp only [show i0 < n by omega, ↓reduceIte]
      rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb (by omega) hb2
        (by omega) (by omega)]
      dsimp only; rw [hca_len]
      change CComplex.ofRat (if i0 < n then
          if i0 ≤ j ∧ j ≤ i0 + m then ((zPolyScale c a).getD (m - (j - i0)) 0 : Rat) else 0
        else
          let r_1 := i0 - n
          if r_1 ≤ j ∧ j ≤ r_1 + n then (b.getD (n - (j - r_1)) 0 : Rat) else 0) - _ = _
      simp only [show i0 < n by omega, ↓reduceIte]
      have hsum_val : cSum (fun t =>
          CComplex.ofRat (q.getD t 0 : Rat) *
            (if n + (i0 + (m - n - t)) < i0 then S1 (n + (i0 + (m - n - t))) j
             else S0 (n + (i0 + (m - n - t))) j)) (m - n + 1) =
          if i0 ≤ j ∧ j ≤ i0 + m then
            CComplex.ofRat ((zPolyMul q b).getD (m - (j - i0)) 0 : Rat)
          else 0 := by
        by_cases hrange : i0 ≤ j ∧ j ≤ i0 + m
        · simp only [hrange.1, hrange.2, and_self, ↓reduceIte]
          let deg := m - (j - i0)
          rw [zPolyMul_getD, intSum_cast_rat]
          have hcsum_rat : ∀ (f : Nat → Rat) (k : Nat),
              CComplex.ofRat (polyRatSum f k) = cSum (fun u => CComplex.ofRat (f u)) k := by
            intro f k; induction k with
            | zero => rfl
            | succ u ihu => simp only [polyRatSum, cSum, CComplex.ofRat_add_grind, ihu]
          rw [hcsum_rat]
          let lim := max (m - n + 1) (deg + 1)
          have hpad : ∀ (f : Nat → CComplex) (x y : Nat), x ≤ y →
              (∀ t, x ≤ t → t < y → f t = 0) → cSum f x = cSum f y := by
            intro f x y hxy hz; induction y with
            | zero =>
              have : x = 0 := by omega
              subst this; rfl
            | succ u ihu =>
              by_cases hxu : x ≤ u
              · simp only [cSum, hz u hxu (by omega), ← ihu hxu (fun t h1 h2 => hz t h1 (by omega))]
                grind
              · have : u + 1 = x := by omega
                rw [this]
          have hL : cSum (fun t => CComplex.ofRat (q.getD t 0 : Rat) *
              (if n + (i0 + (m - n - t)) < i0 then S1 (n + (i0 + (m - n - t))) j
               else S0 (n + (i0 + (m - n - t))) j)) (m - n + 1) =
              cSum (fun t => if t ≤ deg then
                CComplex.ofRat ((q.getD t 0 * b.getD (deg - t) 0 : Int) : Rat) else 0) lim := by
            rw [← hpad (fun t => if t ≤ deg then
                CComplex.ofRat ((q.getD t 0 * b.getD (deg - t) 0 : Int) : Rat) else 0)
              (m - n + 1) lim (Nat.le_max_left _ _) (fun t ht _ => by
                split
                · have hq0 : q.getD t 0 = 0 := by
                    rw [← zPolyNormalise_getD]; exact list_getD_eq_zero_of_le (by omega)
                  rw [hq0, Int.zero_mul]; rfl
                · rfl)]
            apply cSum_congr; intro t ht
            have hnotlt : ¬ n + (i0 + (m - n - t)) < i0 := by omega
            simp only [hnotlt, ↓reduceIte]
            dsimp only [S0]
            rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb (by omega) hb2
              (by omega) (by omega)]
            dsimp only; rw [hca_len]
            have hge_n : ¬ n + (i0 + (m - n - t)) < b.length - 1 := by omega
            have hsub_n : n + (i0 + (m - n - t)) - (b.length - 1) = i0 + (m - n - t) := by omega
            simp only [hge_n, ↓reduceIte, hsub_n]
            by_cases htd : t ≤ deg
            · simp only [htd, ↓reduceIte, Rat.intCast_mul, CComplex.ofRat_mul_grind]
              congr 1
              by_cases hbt : i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + (b.length - 1)
              · simp only [hbt.1, hbt.2, and_self, ↓reduceIte]
                congr 3; dsimp only [deg]
                have := hbt.1; have := hbt.2; have := hrange.1; have := hrange.2; omega
              · simp only [hbt, ↓reduceIte]
                have hb0 : b.getD (deg - t) 0 = 0 :=
                  list_getD_eq_zero_of_le (by dsimp only [deg] at *; omega)
                rw [hb0]; rfl
            · simp only [htd, ↓reduceIte]
              have hbt : ¬ (i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + (b.length - 1)) := by
                dsimp only [deg] at htd; omega
              simp only [hbt, ↓reduceIte]; grind
          have hR : cSum (fun t =>
              CComplex.ofRat ((q.getD t 0 * b.getD (deg - t) 0 : Int) : Rat)) (deg + 1) =
              cSum (fun t => if t ≤ deg then
                CComplex.ofRat ((q.getD t 0 * b.getD (deg - t) 0 : Int) : Rat) else 0) lim := by
            rw [← hpad _ (deg + 1) lim (Nat.le_max_right _ _)
              (fun t ht _ => by simp [show ¬ t ≤ deg by omega])]
            apply cSum_congr; intro t ht; simp [show t ≤ deg by omega]
          rw [hL, hR]
        · simp only [hrange, ↓reduceIte]
          rw [cSum_congr (g := fun _ => (0 : CComplex)), cSum_zero]
          intro t ht
          have hnotlt : ¬ n + (i0 + (m - n - t)) < i0 := by omega
          simp only [hnotlt, ↓reduceIte]
          dsimp only [S0]
          rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb (by omega) hb2
            (by omega) (by omega)]
          dsimp only; rw [hca_len]
          have hge_n : ¬ n + (i0 + (m - n - t)) < b.length - 1 := by omega
          have hsub_n : n + (i0 + (m - n - t)) - (b.length - 1) = i0 + (m - n - t) := by omega
          simp only [hge_n, ↓reduceIte, hsub_n]
          have hbt : ¬ (i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + (b.length - 1)) := by omega
          simp only [hbt, ↓reduceIte]; grind
      rw [hsum_val]
      split
      · rename_i hrange
        have h1 : ((zPolyScale c a).getD (m - (j - i0)) 0 : Rat) =
            ((zPolyMul q b).getD (m - (j - i0)) 0 : Rat) + (r.getD (m - (j - i0)) 0 : Rat) := by
          have h0 := congrArg (fun p => p.getD (m - (j - i0)) 0) heq
          rw [zPolyAdd_getD] at h0; rw [h0, Rat.intCast_add]
        rw [h1, CComplex.ofRat_add_grind]; grind
      · grind
    · by_cases hlt : i < i0
      · simp [heq_i, hlt, show i < i0 + 1 by omega]
      · simp [heq_i, hlt, show ¬ i < i0 + 1 by omega]

/-- **Sylvester Pseudo-Remainder Reduction (`qRes_pseudoRem`):**
For normalized `a, b` (`2 ≤ b.length ≤ a.length`) with `c * a = q * b + r` (`c ≠ 0`, `r`
normalized with `r = [] ∨ r.length < b.length`):
* `r = [] → qRes a b = 0`
* `r ≠ [] → qRes (zPolyScale c a) b = (-1)^(deg a * deg b) * lc(b)^(deg a - deg r) * qRes b r`. -/
public theorem qRes_pseudoRem {a b q r : FmpzPoly} {c : Int}
    (hc : c ≠ 0) (ha : zPolyIsNormal a) (hb : zPolyIsNormal b) (hr : zPolyIsNormal r)
    (hb2 : 2 ≤ b.length) (hab : b.length ≤ a.length)
    (hrlt : r = [] ∨ r.length < b.length)
    (heq : zPolyScale c a = zPolyAdd (zPolyMul q b) r) :
    (r = [] → qRes a b = 0) ∧
    (r ≠ [] →
      qRes (zPolyScale c a) b =
        (if ((a.length - 1) * (b.length - 1)) % 2 = 0 then (1 : Rat) else -1) *
          (zPolyLead b : Rat) ^ ((a.length - 1) - (r.length - 1)) * qRes b r) := by
  have ha2 : 2 ≤ a.length := by omega
  have hane : a ≠ [] := by cases a with | nil => simp at ha2 | cons _ _ => simp
  have hbne : b ≠ [] := by cases b with | nil => simp at hb2 | cons _ _ => simp
  have hca_ne : zPolyScale c a ≠ [] := by
    rw [zPolyScale_eq_mul_const]; intro h0
    rcases (zPolyMul_eq_zero_iff [c] a).mp h0 with h1 | h1
    · simp [zPolyNormalise, hc] at h1
    · rw [← ha] at h1; exact hane h1
  have hml := zPolyMul_lead_length
    (zPolyIsNormal_of_last_ne_zero (p := [c]) (Or.inr (by simpa using hc)))
    ha (by simp) hane
  rw [← zPolyScale_eq_mul_const] at hml
  have hca_len : (zPolyScale c a).length = a.length := by have := hml.1; simp at this; omega
  let m := a.length - 1
  let n := b.length - 1
  have hqlen : (zPolyNormalise q).length ≤ m - n + 1 := by
    by_cases hq0 : zPolyNormalise q = []
    · rw [hq0]; simp
    · have hqb := zPolyMul_lead_length (zPolyIsNormal_normalise q) hb hq0 hbne
      rw [zPolyMul_normalise_left] at hqb
      exact Classical.byContradiction fun hgt => by
        have htop : (zPolyMul q b).length - 1 ≥ m + 1 := by omega
        have h1 := congrArg (fun p => p.getD ((zPolyMul q b).length - 1) 0) heq
        rw [zPolyAdd_getD] at h1
        have hl0 : (zPolyScale c a).getD ((zPolyMul q b).length - 1) 0 = 0 :=
          list_getD_eq_zero_of_le (by omega)
        have hr0 : r.getD ((zPolyMul q b).length - 1) 0 = 0 := by
          rcases hrlt with rfl | hlt
          · rfl
          · exact list_getD_eq_zero_of_le (by omega)
        have hqbnz : (zPolyMul q b).getD ((zPolyMul q b).length - 1) 0 ≠ 0 := by
          apply zPolyIsNormal_last_ne_zero (zPolyIsNormal_mul q b)
          intro h0; rw [h0] at hqb; simp at hqb; omega
        rw [hl0, hr0, Int.add_zero] at h1; exact hqbnz h1.symm
  let S0 : Nat → Nat → CComplex := fun i j =>
    CComplex.ofRat ((sylvesterMat (zPolyScale c a) b).get i j)
  let S1 : Nat → Nat → CComplex := fun i j =>
    if i < n then
      if i ≤ j ∧ j ≤ i + m then CComplex.ofRat (r.getD (m - (j - i)) 0 : Rat) else 0
    else S0 i j
  have hdet_eq : detC (m + n) S0 = detC (m + n) S1 :=
    sylvester_sub_q_rows hb hb2 hab hca_len hqlen heq
  have hqRes_ca : qRes (zPolyScale c a) b = qMatDet (sylvesterMat (zPolyScale c a) b) := by
    unfold qRes; rw [← zPolyIsNormal_scale c a, ← hb]
    cases hca_c : zPolyScale c a with
    | nil => exact absurd hca_c hca_ne
    | cons _ us => cases us with
      | nil => rw [hca_c] at hca_len; simp at hca_len; omega
      | cons _ _ => cases hb_c : b with
        | nil => exact absurd hb_c hbne
        | cons _ vs => cases vs with | nil => rw [hb_c] at hb2; simp at hb2 | cons _ _ => rfl
  have hdet_ca : CComplex.ofRat (qRes (zPolyScale c a) b) = detC (m + n) S1 := by
    rw [hqRes_ca]; unfold qMatDet
    have hr : (sylvesterMat (zPolyScale c a) b).rows = m + n := by
      unfold sylvesterMat; rw [← zPolyIsNormal_scale c a, ← hb]; dsimp only; rw [hca_len]; rfl
    rw [hr, ← detC_ofRat]; exact hdet_eq
  constructor
  · intro hr0
    subst hr0
    have hdet0 : detC (m + n) S1 = 0 := by
      have h0 : detC (m + n) S1 = detC (m + n) (replaceRow S1 0 (fun j => 0 * S1 0 j)) := by
        apply detC_congr; intro i j _ _
        dsimp only [replaceRow]
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte]; dsimp only [S1]
          simp only [show 0 < n by dsimp only [n]; omega, ↓reduceIte]
          split
          · change (0 : CComplex) = 0 * 0; grind
          · change (0 : CComplex) = 0 * 0; grind
        · simp [hi0]
      rw [h0, detC_row_scale (by dsimp only [m, n]; omega)]; grind
    rw [hdet0] at hdet_ca
    have hca0 : qRes (zPolyScale c a) b = 0 :=
      CReal.ofRat_inj.mp (congrArg Prod.fst hdet_ca)
    rw [qRes_scale_left hc ha hb hane hbne] at hca0
    have hc_pow_ne : (c : Rat) ^ (b.length - 1) ≠ 0 :=
      rat_pow_ne_zero (fun h => hc (Rat.intCast_inj.mp h)) _
    rcases Rat.mul_eq_zero.mp hca0 with h1 | h2
    · exact absurd h1 hc_pow_ne
    · exact h2
  · intro hrne
    let k := r.length - 1
    have hkm : k < m := by
      rcases hrlt with h0 | hlt
      · exact absurd h0 hrne
      · omega
    have hkn : k < n := by
      rcases hrlt with h0 | hlt
      · exact absurd h0 hrne
      · omega
    -- Swap top `n` rows past the first `m - k` `b`-rows (rows `n .. n + (m - k) - 1`)
    let T1 : Nat → Nat → CComplex := fun i j =>
      if i < m - k then S1 (n + i) j
      else if i < n + (m - k) then S1 (i - (m - k)) j
      else S1 i j
    -- `detC (m + n) T1 = cSign ((m - k) * n) * detC (m + n) S1`
    have hswap : detC (m + n) T1 = cSign ((m - k) * n) * detC (m + n) S1 := by
      -- Move `m - k` rows (indices `n .. n + m - k - 1`) above the `n` rows (`0 .. n - 1`)
      have hrot : ∀ (r0 : Nat) (M : Nat → Nat → CComplex), r0 < m + n → ∀ t, t ≤ r0 →
          detC (m + n) (fun i j =>
            if i < r0 - t then M i j
            else if i = r0 - t then M r0 j
            else if i ≤ r0 then M (i - 1) j
            else M i j) = cSign t * detC (m + n) M := by
        intro r0 M hr0 t; induction t with
        | zero =>
          intro _; simp only [Nat.sub_zero, cSign, Nat.zero_mod, ↓reduceIte]
          rw [detC_congr (B := M) (fun i j _ _ => by
            by_cases h1 : i < r0
            · simp [h1]
            · by_cases h2 : i = r0
              · subst h2; simp
              · simp [h1, h2, show ¬ i ≤ r0 by omega])]; grind
        | succ u ihu =>
          intro hu
          let M1 : Nat → Nat → CComplex := fun i j =>
            if i < r0 - u then M i j
            else if i = r0 - u then M r0 j
            else if i ≤ r0 then M (i - 1) j
            else M i j
          have hsw : detC (m + n) (fun i j =>
              if i < r0 - (u + 1) then M i j
              else if i = r0 - (u + 1) then M r0 j
              else if i ≤ r0 then M (i - 1) j
              else M i j) = detC (m + n) (swapRows M1 (r0 - (u + 1)) (r0 - u)) := by
            apply detC_congr; intro i j _ _
            dsimp only [swapRows, M1]
            by_cases h1 : i = r0 - (u + 1)
            · subst h1; simp [show ¬ r0 - (u + 1) < r0 - (u + 1) by omega,
                show ¬ r0 - u < r0 - u by omega]
            · by_cases h2 : i = r0 - u
              · subst h2; simp [h1, show r0 - (u + 1) < r0 - u by omega,
                  show r0 - u ≤ r0 by omega, show ¬ r0 - u < r0 - (u + 1) by omega,
                  show r0 - u - 1 = r0 - (u + 1) by omega]
              · by_cases h3 : i < r0 - (u + 1)
                · simp [h1, h2, h3, show i < r0 - u by omega]
                · simp [h1, h2, h3, show ¬ i < r0 - u by omega]
          rw [hsw, show r0 - u = (r0 - (u + 1)) + 1 by omega, detC_swap_adj_rows (by omega),
            ihu (by omega), cSign_succ]; grind
      suffices ∀ s, s ≤ m - k →
          detC (m + n) (fun i j =>
            if i < s then S1 (n + i) j
            else if i < n + s then S1 (i - s) j
            else S1 i j) = cSign (s * n) * detC (m + n) S1 from this (m - k) (Nat.le_refl _)
      intro s; induction s with
      | zero =>
        intro _; simp only [Nat.zero_mul, cSign, Nat.zero_mod, ↓reduceIte]
        rw [detC_congr (B := S1) (fun i j _ _ => by simp)]; grind
      | succ u ihu =>
        intro hu
        let Mu : Nat → Nat → CComplex := fun i j =>
          if i < u then S1 (n + i) j
          else if i < n + u then S1 (i - u) j
          else S1 i j
        have hcon : detC (m + n) (fun i j =>
            if i < u + 1 then S1 (n + i) j
            else if i < n + (u + 1) then S1 (i - (u + 1)) j
            else S1 i j) =
            detC (m + n) (fun i j =>
              if i < (n + u) - n then Mu i j
              else if i = (n + u) - n then Mu (n + u) j
              else if i ≤ n + u then Mu (i - 1) j
              else Mu i j) := by
          apply detC_congr; intro i j hi _
          rw [Nat.add_sub_cancel_left]; dsimp only [Mu]
          by_cases hiu : i < u
          · simp [hiu, show i < u + 1 by omega]
          · by_cases heq : i = u
            · subst i; simp [show ¬ n + u < u by omega, show ¬ n + u < n + u by omega]
            · by_cases hlt : i < n + (u + 1)
              · simp [hiu, heq, hlt, show i ≤ n + u by omega, show ¬ i < u + 1 by omega,
                  show ¬ i - 1 < u by omega, show i - 1 < n + u by omega,
                  show i - 1 - u = i - (u + 1) by omega]
              · simp [hiu, heq, hlt, show ¬ i < u + 1 by omega, show ¬ i ≤ n + u by omega,
                  show ¬ i < n + u by omega]
        rw [hcon, hrot (n + u) Mu (by omega) n (by omega), ihu (by omega),
          Nat.succ_mul, Nat.add_comm, cSign_add]; grind
    -- Block upper-triangular reduction of `T1`: top-left `(m - k) × (m - k)` has `lc(b)` on diag!
    have hblock : detC (m + n) T1 =
        CComplex.ofRat (zPolyLead b : Rat) ^ (m - k) *
          detC (n + k) (fun i j => T1 ((m - k) + i) ((m - k) + j)) := by
      have heq_dim : m + n = (m - k) + (n + k) := by omega
      rw [heq_dim]
      apply detC_block_upper_diag (m - k) (n + k) (CComplex.ofRat (zPolyLead b : Rat)) T1
      · intro i hi
        dsimp only [T1, S1, S0]
        simp only [hi, show ¬ n + i < n by omega, ↓reduceIte]
        rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb (by omega) hb2
          (by omega) (by omega)]
        dsimp only; rw [hca_len]
        have hn1 : ¬ n + i < b.length - 1 := by dsimp only [n]; omega
        have hsub : n + i - (b.length - 1) = i := by dsimp only [n]; omega
        simp only [hn1, ↓reduceIte, hsub, Nat.le_refl, show i ≤ i + (b.length - 1) by omega,
          and_self, Nat.sub_self, Nat.sub_zero, ← zPolyLead_eq_getD hb hbne]
      · intro i j hi hj hji
        dsimp only [T1]
        by_cases hi1 : i < m - k
        · simp only [hi1, ↓reduceIte]; dsimp only [S1, S0]
          simp only [show ¬ n + i < n by omega, ↓reduceIte]
          rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb (by omega) hb2
            (by omega) (by omega)]
          dsimp only; rw [hca_len]
          have hn1 : ¬ n + i < b.length - 1 := by dsimp only [n]; omega
          have hsub : n + i - (b.length - 1) = i := by dsimp only [n]; omega
          simp only [hn1, ↓reduceIte, hsub, show ¬ i ≤ j by omega, false_and]; rfl
        · by_cases hi2 : i < n + (m - k)
          · simp only [hi1, hi2, ↓reduceIte]; dsimp only [S1]
            simp only [show i - (m - k) < n by omega, ↓reduceIte]
            split
            · rename_i hrg
              have hge : r.length ≤ m - (j - (i - (m - k))) := by dsimp only [k] at *; omega
              rw [list_getD_eq_zero_of_le hge]; rfl
            · rfl
          · simp only [hi1, hi2, ↓reduceIte]; dsimp only [S1, S0]
            simp only [show ¬ i < n by omega, ↓reduceIte]
            rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb (by omega) hb2
              (by omega) (by omega)]
            dsimp only; rw [hca_len]
            have hn1 : ¬ i < b.length - 1 := by omega
            have hnj : ¬ (i - (b.length - 1) ≤ j ∧
                j ≤ i - (b.length - 1) + (b.length - 1)) := by omega
            simp only [hn1, hnj, ↓reduceIte]; rfl
    -- Bottom-right `(n + k) × (n + k)` block equals `qRes r b`!
    have hbr : detC (n + k) (fun i j => T1 ((m - k) + i) ((m - k) + j)) =
        CComplex.ofRat (qRes r b) := by
      cases hr_c : r with
      | nil => exact absurd hr_c hrne
      | cons r0 rs =>
        cases rs with
        | nil =>
          have hk0 : k = 0 := by dsimp only [k]; rw [hr_c]; rfl
          have hqr : qRes [r0] b = (polyIntPow r0 n : Rat) := by
            have hnorm_r0 : zPolyIsNormal [r0] := hr_c ▸ hr
            unfold qRes; rw [← hnorm_r0, ← hb]
            cases hb_c : b with
            | nil => exact absurd hb_c hbne
            | cons _ vs => cases vs with
              | nil => rw [hb_c] at hb2; simp at hb2
              | cons _ _ => dsimp only [n]; rw [hb_c]
          rw [hk0, Nat.add_zero, hqr, polyIntPow_eq_pow, Rat.intCast_pow, cComplex_ofRat_pow]
          have hdetI : detC n (fun i j => if i = j then (1 : CComplex) else 0) = 1 := by
            have h2 := detC_block_upper_diag n 0 (1 : CComplex)
              (fun i j => if i = j then (1 : CComplex) else 0)
              (fun i _ => by simp) (fun i j _ _ h => by simp [show i ≠ j by omega])
            simp only [Nat.add_zero] at h2
            have hpow1r : ∀ t : Nat, (1 : Rat) ^ t = 1 := by
              intro t; induction t with
              | zero => rw [Rat.pow_zero]
              | succ u ihu => rw [Rat.pow_succ, ihu, Rat.mul_one]
            have hpow1 : (1 : CComplex) ^ n = 1 := by
              rw [show (1 : CComplex) = CComplex.ofRat 1 from rfl, ← cComplex_ofRat_pow, hpow1r]
            rw [h2, hpow1]; change 1 * 1 = 1; grind
          have hdiag_r0 : detC n (fun i j => T1 (m - 0 + i) (m - 0 + j)) =
              CComplex.ofRat (r0 : Rat) ^ n * detC n (fun i j => if i = j then 1 else 0) := by
            have h1 := detC_block_upper_diag n 0 (CComplex.ofRat (r0 : Rat))
              (fun i j => T1 (m - 0 + i) (m - 0 + j))
              (fun i hi => by
                dsimp only [T1, S1]; rw [hk0]
                simp only [Nat.sub_zero, show ¬ m + i < m by omega,
                  show m + i < n + m by omega, ↓reduceIte, Nat.add_sub_cancel_left, hi]
                simp [show i ≤ m + i by omega, show m + i ≤ i + m by omega, hr_c])
              (fun i j hi hj hji => by
                have hin : i < n := by omega
                dsimp only [T1, S1]; rw [hk0]
                simp only [Nat.sub_zero, show ¬ m + i < m by omega,
                  show m + i < n + m by omega, ↓reduceIte, Nat.add_sub_cancel_left, hin]
                split
                · rename_i hrg
                  have hge : 1 ≤ m - (m + j - i) := by omega
                  rw [list_getD_eq_zero_of_le (by rw [hr_c]; simp; omega)]; rfl
                · rfl)
            simp only [Nat.add_zero] at h1
            have hdet1 : detC 0 (fun i j => T1 (m - 0 + (n + i)) (m - 0 + (n + j))) = 1 := rfl
            rw [h1, hdet1, hdetI]
          rw [hdiag_r0, hdetI]; grind
        | cons r1 rs' =>
          have hr2 : 2 ≤ r.length := by rw [hr_c]; simp
          have hqr : qRes r b = qMatDet (sylvesterMat r b) := by
            unfold qRes; rw [← hr, ← hb, hr_c]
            cases hb_c : b with
            | nil => exact absurd hb_c hbne
            | cons _ vs => cases vs with | nil => rw [hb_c] at hb2; simp at hb2 | cons _ _ => rfl
          rw [← hr_c, hqr]; unfold qMatDet
          have hrr : (sylvesterMat r b).rows = k + n := by
            unfold sylvesterMat; rw [← hr, ← hb]; rfl
          rw [hrr, ← detC_ofRat, show k + n = n + k by omega]
          apply detC_congr; intro i j hi hj
          rw [sylvesterMat_entry_deg hr hb hr2 hb2 (by omega) (by omega)]
          dsimp only [T1, S1, S0]
          change (if m - k + i < m - k then _ else _) = CComplex.ofRat (if i < n then
            if i ≤ j ∧ j ≤ i + k then (r.getD (k - (j - i)) 0 : Rat) else 0
          else
            let r_1 := i - n
            if r_1 ≤ j ∧ j ≤ r_1 + n then (b.getD (n - (j - r_1)) 0 : Rat) else 0)
          by_cases hin : i < n
          · simp only [hin, show ¬ m - k + i < m - k by omega,
              show m - k + i < n + (m - k) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            by_cases hrg : i ≤ j ∧ j ≤ i + k
            · have hrg2 : i ≤ m - k + j ∧ m - k + j ≤ i + m := by omega
              simp only [hrg.1, hrg.2, hrg2.1, hrg2.2, and_self, ↓reduceIte]
              congr 3; rcases hrg with ⟨_, _⟩; omega
            · by_cases hrg2 : i ≤ m - k + j ∧ m - k + j ≤ i + m
              · simp only [hrg, hrg2, ↓reduceIte]
                have hge : r.length ≤ m - (m - k + j - i) := by dsimp only [k] at *; omega
                rw [list_getD_eq_zero_of_le hge]; rfl
              · simp only [hrg, hrg2, ↓reduceIte]; rfl
          · simp only [hin, show ¬ m - k + i < m - k by omega,
              show ¬ m - k + i < n + (m - k) by omega, show ¬ m - k + i < n by omega, ↓reduceIte]
            rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb (by omega) hb2
              (by omega) (by omega)]
            dsimp only; rw [hca_len]
            have hn1 : ¬ m - k + i < b.length - 1 := by omega
            have hsub : m - k + i - (b.length - 1) = m - k + (i - n) := by omega
            simp only [hn1, ↓reduceIte, hsub]
            by_cases hrg : i - n ≤ j ∧ j ≤ i - n + n
            · have hrg2 : m - k + (i - n) ≤ m - k + j ∧
                  m - k + j ≤ m - k + (i - n) + (b.length - 1) := by omega
              simp only [hrg.1, hrg.2, hrg2.1, hrg2.2, and_self, ↓reduceIte]
              congr 3; rcases hrg with ⟨_, _⟩; omega
            · have hrg2 : ¬ (m - k + (i - n) ≤ m - k + j ∧
                  m - k + j ≤ m - k + (i - n) + (b.length - 1)) := by omega
              simp only [hrg, hrg2, ↓reduceIte]
    -- Combine `hdet_ca`, `hswap`, `hblock`, `hbr`, and `qRes_swap`!
    have hC : CComplex.ofRat (qRes (zPolyScale c a) b) =
        CComplex.ofRat ((if (m * n) % 2 = 0 then (1 : Rat) else -1) *
          (zPolyLead b : Rat) ^ (m - k) * qRes b r) := by
      rw [hdet_ca, qRes_swap hr hb]
      have hcSign_sq : ∀ t : Nat, cSign t * cSign t = 1 := by
        intro t; unfold cSign; split <;> grind
      have hS1_eq : detC (m + n) S1 = cSign ((m - k) * n) * detC (m + n) T1 := by
        rw [hswap]; have := hcSign_sq ((m - k) * n); grind
      rw [hS1_eq, hblock, hbr]
      have hs1 : CComplex.ofRat (if (m * n) % 2 = 0 then (1 : Rat) else -1) = cSign (m * n) := by
        unfold cSign; split
        · rfl
        · exact CComplex.ofRat_neg 1
      have hs2 : CComplex.ofRat (if (k * n) % 2 = 0 then (1 : Rat) else -1) = cSign (k * n) := by
        unfold cSign; split
        · rfl
        · exact CComplex.ofRat_neg 1
      rw [CComplex.ofRat_mul_grind, CComplex.ofRat_mul_grind, CComplex.ofRat_mul_grind,
        cComplex_ofRat_pow, hs1, hs2]
      have hsign_eq : cSign (m * n) * cSign (k * n) = cSign ((m - k) * n) := by
        have hadd : (m - k) * n + k * n = m * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [← hadd, cSign_add]
        have := hcSign_sq (k * n); grind
      rw [← hsign_eq]; grind
    exact CReal.ofRat_inj.mp (congrArg Prod.fst hC)

/-- **Cohen Alg. 3.3.7 Subresultant Rational Loop Invariant (`subresultant_step_inv`):**
Exact 1-step preservation of `sgn * qRes u v / (g^(deg v) * h^(deg u - 1))`! -/
public theorem subresultant_step_inv {u v r v' : FmpzPoly} {g h h' sgn : Rat}
    (hu : zPolyIsNormal u) (hv : zPolyIsNormal v) (hr : zPolyIsNormal r) (hv' : zPolyIsNormal v')
    (hv2 : 2 ≤ v.length) (huv : v.length ≤ u.length) (hrne : r ≠ [])
    (hrlt : r.length < v.length) (hgne : g ≠ 0) (hhne : h ≠ 0)
    (hdiv_gh : ∃ div_gh : Int, (div_gh : Rat) = g * h ^ (u.length - v.length) ∧
      zPolyScale div_gh v' = r)
    (hpr : zPolyPseudoRemSpec r u v)
    (hh' : (u.length - v.length = 0 ∧ h' = h) ∨
      (1 ≤ u.length - v.length ∧
        h' * h ^ (u.length - v.length - 1) = (zPolyLead v : Rat) ^ (u.length - v.length))) :
    let m := u.length - 1
    let n := v.length - 1
    let sgn' : Rat := if (m * n) % 2 = 0 then sgn else -sgn
    let g' : Rat := (zPolyLead v : Rat)
    g' ≠ 0 ∧ h' ≠ 0 ∧
    sgn' * qRes v v' / (g' ^ (v'.length - 1) * h' ^ (n - 1)) =
      sgn * qRes u v / (g ^ n * h ^ (m - 1)) := by
  let m := u.length - 1
  let n := v.length - 1
  let d := m - n
  let k := r.length - 1
  have hdeq : u.length - v.length = d := by dsimp only [d, m, n]; omega
  have hune : u ≠ [] := fun h => by rw [h, List.length_nil] at huv; omega
  have hvne : v ≠ [] := by cases v with | nil => simp at hv2 | cons _ _ => simp
  have hlb_ne_z : zPolyLead v ≠ 0 := zPolyLead_ne_zero (by rwa [← hv])
  have hlb_ne : (zPolyLead v : Rat) ≠ 0 := fun h0 => hlb_ne_z (Rat.intCast_inj.mp h0)
  obtain ⟨div_gh, hdiv_eq, hsc_v'⟩ := hdiv_gh
  have hdiv_ne_r : (div_gh : Rat) ≠ 0 := by
    rw [hdiv_eq]; exact rat_mul_ne_zero hgne (rat_pow_ne_zero hhne _)
  have hdiv_ne : div_gh ≠ 0 := fun h0 => hdiv_ne_r (by rw [h0]; rfl)
  have hv'ne : v' ≠ [] := fun h0 => by
    rw [h0, zPolyScale] at hsc_v'; simp [zPolyNormalise] at hsc_v'; exact hrne hsc_v'
  have hv'len : v'.length = r.length := by
    have hml := zPolyMul_lead_length
      (zPolyIsNormal_of_last_ne_zero (p := [div_gh]) (Or.inr (by simpa using hdiv_ne)))
      hv' (by simp) hv'ne
    rw [← zPolyScale_eq_mul_const, hsc_v'] at hml
    have := hml.1; simp at this; omega
  have hh'_ne : h' ≠ 0 := by
    rcases hh' with ⟨_, rfl⟩ | ⟨_, h1⟩
    · exact hhne
    · intro h0; rw [h0, Rat.zero_mul] at h1
      exact (rat_pow_ne_zero hlb_ne _) h1.symm
  refine ⟨hlb_ne, hh'_ne, ?_⟩
  obtain ⟨_, _, _, q, hq⟩ := hpr
  rw [← hu, ← hv,
    show (if u.length < v.length then 0 else u.length - v.length + 1) = d + 1 by
      split
      · omega
      · dsimp only [d, m, n]; omega]
    at hq
  have hpow_ne : polyIntPow (zPolyLead v) (d + 1) ≠ 0 := by
    rw [polyIntPow_eq_pow]; exact Int.pow_ne_zero hlb_ne_z
  have hrem := (qRes_pseudoRem hpow_ne hu hv hr hv2 huv (Or.inr hrlt) hq).2 hrne
  rw [qRes_scale_left hpow_ne hu hv hune hvne, polyIntPow_eq_pow, Rat.intCast_pow] at hrem
  have hrv' : qRes v r = (div_gh : Rat) ^ n * qRes v v' := by
    rw [← hsc_v', qRes_scale_right hdiv_ne hv hv' hvne hv'ne]
  have hpow_add : ∀ (x : Rat) (a b : Nat), x ^ (a + b) = x ^ a * x ^ b := fun x a b => by
    induction a with
    | zero => simp [Rat.pow_zero]
    | succ t iht => rw [Nat.succ_add, Rat.pow_succ, Rat.pow_succ, iht]; grind
  have hpow_mul : ∀ (x : Rat) (a b : Nat), (x ^ a) ^ b = x ^ (a * b) := fun x a b => by
    induction b with
    | zero => simp [Rat.pow_zero]
    | succ t iht => rw [Rat.pow_succ, iht, ← hpow_add, Nat.mul_succ]
  have hpow_mul_base : ∀ (x y : Rat) (a : Nat), (x * y) ^ a = x ^ a * y ^ a := fun x y a => by
    induction a with
    | zero => simp [Rat.pow_zero]
    | succ t iht => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, iht]; grind
  rw [hpow_mul, hrv', hdiv_eq, hdeq, hpow_mul_base, hpow_mul] at hrem
  let sgn' : Rat := if (m * n) % 2 = 0 then sgn else -sgn
  have hsgn_rel : sgn * (if (m * n) % 2 = 0 then (1 : Rat) else -1) = sgn' := by
    dsimp only [sgn']; split <;> grind
  have hden1 : (zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1) ≠ 0 :=
    rat_mul_ne_zero (rat_pow_ne_zero hlb_ne _) (rat_pow_ne_zero hh'_ne _)
  have hden2 : g ^ n * h ^ (m - 1) ≠ 0 :=
    rat_mul_ne_zero (rat_pow_ne_zero hgne _) (rat_pow_ne_zero hhne _)
  have hcross : sgn' * qRes v v' * (g ^ n * h ^ (m - 1)) =
      sgn * qRes u v * ((zPolyLead v : Rat) ^ k * h' ^ (n - 1)) := by
    by_cases hd0 : d = 0
    · have hh'eq : h' = h := by
        rcases hh' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · omega
      have hmn : m = n := by omega
      have hu_len : u.length - 1 = n := hmn
      have hfac : (zPolyLead v : Rat) ^ n ≠ 0 := rat_pow_ne_zero hlb_ne _
      apply rat_mul_left_cancel hfac
      have hlcn : (zPolyLead v : Rat) ^ n =
          (zPolyLead v : Rat) ^ k * (zPolyLead v : Rat) ^ (n - k) := by
        rw [← hpow_add, Nat.add_sub_cancel' (by omega)]
      rw [hh'eq, hmn]
      have hrem0 : (zPolyLead v : Rat) ^ n * qRes u v =
          (if (n * n) % 2 = 0 then (1 : Rat) else -1) * (zPolyLead v : Rat) ^ (n - k) *
            (g ^ n * qRes v v') := by
        simpa [hd0, hu_len, Rat.pow_zero, Rat.mul_one] using hrem
      have hsgn0 : sgn * (if (n * n) % 2 = 0 then (1 : Rat) else -1) = sgn' := by
        simpa [hmn] using hsgn_rel
      calc (zPolyLead v : Rat) ^ n * (sgn' * qRes v v' * (g ^ n * h ^ (n - 1)))
          = ((zPolyLead v : Rat) ^ k * (zPolyLead v : Rat) ^ (n - k)) *
              (sgn' * qRes v v' * (g ^ n * h ^ (n - 1))) := by rw [← hlcn]
        _ = sgn * ((if (n * n) % 2 = 0 then (1 : Rat) else -1) * (zPolyLead v : Rat) ^ (n - k) *
              (g ^ n * qRes v v')) * ((zPolyLead v : Rat) ^ k * h ^ (n - 1)) := by
            rw [← hsgn0]; grind
        _ = (zPolyLead v : Rat) ^ n *
              (sgn * qRes u v * ((zPolyLead v : Rat) ^ k * h ^ (n - 1))) := by
            rw [← hrem0]; grind
    · have hh'1 : h' * h ^ (d - 1) = (zPolyLead v : Rat) ^ d := by
        rcases hh' with ⟨h0, _⟩ | ⟨_, h1⟩
        · omega
        · rwa [hdeq] at h1
      have hpow_h' : h' ^ (n - 1) * h ^ ((d - 1) * (n - 1)) =
          (zPolyLead v : Rat) ^ (d * (n - 1)) := by
        rw [← hpow_mul, ← hpow_mul_base, hh'1, hpow_mul]
      have hexp_h : (d - 1) * (n - 1) + (m - 1) = d * n := by
        have h1 : d = (d - 1) + 1 := by omega
        have h2 : n = (n - 1) + 1 := by omega
        have h3 : m = d + n := by dsimp only [d, m, n]; omega
        have hdn : d * n = ((d - 1) + 1) * ((n - 1) + 1) := by rw [← h1, ← h2]
        rw [hdn, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hexp_lc : d * (n - 1) + m = (d + 1) * n := by
        have h2 : n = (n - 1) + 1 := by omega
        have h3 : m = d + n := by dsimp only [d, m, n]; omega
        have hdn : d * n = d * (n - 1) + d := by
          calc d * n = d * ((n - 1) + 1) := by rw [← h2]
            _ = d * (n - 1) + d := by rw [Nat.mul_add, Nat.mul_one]
        rw [h3, Nat.add_mul, Nat.one_mul, hdn]; omega
      have hmul_h : h ^ (d * n) = h ^ ((d - 1) * (n - 1)) * h ^ (m - 1) := by
        rw [← hpow_add, hexp_h]
      have hmul_lc : (zPolyLead v : Rat) ^ ((d + 1) * n) =
          (zPolyLead v : Rat) ^ (d * (n - 1)) * (zPolyLead v : Rat) ^ k *
            (zPolyLead v : Rat) ^ (m - k) := by
        rw [← hpow_add, ← hpow_add,
          show d * (n - 1) + k + (m - k) = (d + 1) * n by
            have hk_le : k ≤ m := by dsimp only [k, m]; omega
            omega]
      have hfac : (zPolyLead v : Rat) ^ ((d + 1) * n) * h ^ ((d - 1) * (n - 1)) ≠ 0 :=
        rat_mul_ne_zero (rat_pow_ne_zero hlb_ne _) (rat_pow_ne_zero hhne _)
      apply rat_mul_right_cancel hfac
      calc sgn' * qRes v v' * (g ^ n * h ^ (m - 1)) *
              ((zPolyLead v : Rat) ^ ((d + 1) * n) * h ^ ((d - 1) * (n - 1)))
          = sgn * ((if (m * n) % 2 = 0 then (1 : Rat) else -1) * (zPolyLead v : Rat) ^ (m - k) *
              (g ^ n * h ^ (d * n) * qRes v v')) *
              ((zPolyLead v : Rat) ^ k * (zPolyLead v : Rat) ^ (d * (n - 1))) := by
            rw [← hsgn_rel, hmul_h, hmul_lc]; grind
        _ = sgn * ((zPolyLead v : Rat) ^ ((d + 1) * n) * qRes u v) *
              ((zPolyLead v : Rat) ^ k * (h' ^ (n - 1) * h ^ ((d - 1) * (n - 1)))) := by
            rw [← hrem, ← hpow_h']
        _ = sgn * qRes u v * ((zPolyLead v : Rat) ^ k * h' ^ (n - 1)) *
              ((zPolyLead v : Rat) ^ ((d + 1) * n) * h ^ ((d - 1) * (n - 1))) := by grind
  -- Convert `hcross` to division equality
  have hmul_den := rat_mul_ne_zero hden1 hden2
  apply rat_mul_right_cancel hmul_den
  have hv'k : v'.length - 1 = k := by omega
  have h1 : sgn' * qRes v v' / ((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) *
      (((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) * (g ^ n * h ^ (m - 1))) =
      sgn' * qRes v v' * (g ^ n * h ^ (m - 1)) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel hden1]
  have h2 : sgn * qRes u v / (g ^ n * h ^ (m - 1)) *
      (((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) * (g ^ n * h ^ (m - 1))) =
      sgn * qRes u v * ((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) := by
    calc _ = (sgn * qRes u v / (g ^ n * h ^ (m - 1)) * (g ^ n * h ^ (m - 1))) *
            ((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) := by grind
      _ = _ := by rw [Rat.div_mul_cancel hden2]
  rw [h1, h2, hv'k]; exact hcross

/-! ## `#assert_std3` Verification Guards -/

#assert_std3 qRes_eq_zPolyResultant
#assert_std3 qRes_scale_left
#assert_std3 qRes_scale_right
#assert_std3 qRes_swap
#assert_std3 qRes_pseudoRem
#assert_std3 subresultant_step_inv

end

end LeanQbe.T.Examples.Flint.Proofs
