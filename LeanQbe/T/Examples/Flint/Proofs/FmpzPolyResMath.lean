/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
import Init.Data.Rat.Lemmas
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

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := CComplex) (· + ·) := ⟨CComplex.cAdd_assoc⟩
private local instance : Std.Commutative (α := CComplex) (· + ·) := ⟨CComplex.cAdd_comm⟩
private local instance : Std.Associative (α := CComplex) (· * ·) := ⟨CComplex.cMul_assoc⟩
private local instance : Std.Commutative (α := CComplex) (· * ·) := ⟨CComplex.cMul_comm⟩

private theorem cc_add_zero (a : CComplex) : a + 0 = a := CComplex.cAdd_zero a
private theorem cc_one_mul (a : CComplex) : 1 * a = a := CComplex.one_cMul a
private theorem cc_mul_one (a : CComplex) : a * 1 = a := CComplex.cMul_one a
private theorem cc_mul_zero (a : CComplex) : a * 0 = 0 := CComplex.cMul_zero a
private theorem cc_zero_mul (a : CComplex) : 0 * a = 0 := CComplex.zero_cMul a
private theorem cc_sub_zero (a : CComplex) : a - 0 = a := by
  apply CComplex.ext <;> exact CReal.sub_zero _
private theorem cc_neg_one_mul (a : CComplex) : (-1 : CComplex) * a = -a := by
  change CComplex.cMul (CComplex.cNeg CComplex.one) a = CComplex.cNeg a
  rw [CComplex.cNeg_cMul, CComplex.one_cMul]
private theorem cc_neg_mul_left (a b : CComplex) : (-a) * b = -(a * b) := CComplex.cNeg_cMul a b
private theorem cc_sub_add_step (a b c : CComplex) : (a - b) + (-c) = a - (b + c) := by
  change CComplex.cAdd (CComplex.cSub a b) (CComplex.cNeg c) = CComplex.cSub a (CComplex.cAdd b c)
  apply CComplex.ext <;> simp only [CComplex.cAdd, CComplex.cSub, CComplex.cNeg] <;>
    rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.add_assoc]
private theorem cc_add_sub_left (a b : CComplex) : (a + b) - a = b := by
  change CComplex.cSub (CComplex.cAdd a b) a = b
  rw [CComplex.cSub_eq_cAdd_cNeg, CComplex.cAdd_comm a b, CComplex.cAdd_assoc,
    CComplex.cAdd_cNeg, CComplex.cAdd_zero]
private theorem cc_cSign_sq (t : Nat) : cSign t * cSign t = 1 := by
  unfold cSign; split
  · exact CComplex.one_cMul 1
  · change CComplex.cMul (CComplex.cNeg CComplex.one) (CComplex.cNeg CComplex.one) = CComplex.one
    rw [CComplex.cNeg_cMul, CComplex.cMul_cNeg, CComplex.one_cMul]
    exact CComplex.ext (CReal.neg_neg _) (CReal.neg_neg _)
private theorem nat_sub_succ_lt {r u : Nat} (hu : u + 1 ≤ r) : r - (u + 1) < r - u := by
  have h1 : r - (u + 1) + 1 = r - u := by
    rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hu)]
  rw [← h1]; exact Nat.lt_succ_self _
private theorem nat_sub_succ_eq_pred {r u : Nat} : r - u - 1 = r - (u + 1) :=
  (Nat.sub_add_eq r u 1).symm
private theorem nat_lt_succ_of_lt_ne {i u : Nat} (h1 : ¬ i < u) (h2 : i ≠ u) : ¬ i < u + 1 :=
  Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)))
private theorem nat_pred_ge_of_gt {i u : Nat} (h1 : ¬ i < u) (h2 : i ≠ u) : ¬ i - 1 < u := by
  have hge : u + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2))
  exact Nat.not_lt.mpr (Nat.le_sub_of_add_le hge)
private theorem nat_pred_lt_of_lt_succ {i n : Nat} (h : i < n + 1) (hpos : 0 < i) : i - 1 < n := by
  have hle : i ≤ n := Nat.le_of_lt_succ h
  exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) hle
private theorem nat_pos_of_ge_ne {i u : Nat} (h1 : ¬ i < u) (h2 : i ≠ u) : 0 < i :=
  Nat.lt_of_le_of_lt (Nat.zero_le u) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2))
private theorem nat_sub1_sub_eq (i u : Nat) : i - 1 - u = i - (u + 1) := by
  rw [Nat.sub_sub, Nat.add_comm 1 u]

private theorem detC_rot_row (dim : Nat) (r0 : Nat) (M : Nat → Nat → CComplex) (hr0 : r0 < dim) :
    ∀ t, t ≤ r0 →
      detC dim (fun i j =>
        if i < r0 - t then M i j
        else if i = r0 - t then M r0 j
        else if i ≤ r0 then M (i - 1) j
        else M i j) = cSign t * detC dim M := by
  intro t; induction t with
  | zero =>
    intro _; simp only [Nat.sub_zero, cSign, Nat.zero_mod, ↓reduceIte, cc_one_mul]
    exact detC_congr fun i j _ _ => by
      by_cases h1 : i < r0
      · simp [h1]
      · by_cases h2 : i = r0
        · subst h2; simp
        · simp [h1, h2, Nat.not_le.mpr (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2))]
  | succ u ihu =>
    intro hu
    let M1 : Nat → Nat → CComplex := fun i j =>
      if i < r0 - u then M i j
      else if i = r0 - u then M r0 j
      else if i ≤ r0 then M (i - 1) j
      else M i j
    have hlt_ru : r0 - (u + 1) < r0 - u := nat_sub_succ_lt hu
    have hsucc_ru : r0 - u = (r0 - (u + 1)) + 1 := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hu)]
    have hsw : detC dim (fun i j =>
        if i < r0 - (u + 1) then M i j
        else if i = r0 - (u + 1) then M r0 j
        else if i ≤ r0 then M (i - 1) j
        else M i j) = detC dim (swapRows M1 (r0 - (u + 1)) (r0 - u)) := by
      apply detC_congr; intro i j _ _
      dsimp only [swapRows, M1]
      by_cases h1 : i = r0 - (u + 1)
      · subst h1; simp [Nat.lt_irrefl]
      · by_cases h2 : i = r0 - u
        · subst h2
          simp [h1, hlt_ru, Nat.sub_le r0 u, Nat.not_lt.mpr (Nat.le_of_lt hlt_ru),
            nat_sub_succ_eq_pred]
        · by_cases h3 : i < r0 - (u + 1)
          · simp [h1, h2, h3, Nat.lt_trans h3 hlt_ru]
          · have h4 : ¬ i < r0 - u := by
              rw [hsucc_ru]; exact nat_lt_succ_of_lt_ne h3 h1
            simp [h1, h2, h3, h4]
    have hlt_dim : r0 - (u + 1) + 1 < dim := by
      rw [← hsucc_ru]; exact Nat.lt_of_le_of_lt (Nat.sub_le r0 u) hr0
    rw [hsw, hsucc_ru, detC_swap_adj_rows hlt_dim, ihu (Nat.le_of_succ_le hu), cSign_succ]
    exact (cc_neg_mul_left _ _).symm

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
    change CComplex.ofRat q ^ t * CComplex.ofRat q = CComplex.ofRat q * CComplex.ofRat q ^ t
    ac_rfl

private theorem zPolyIsNormal_scale (c : Int) (p : FmpzPoly) :
    zPolyIsNormal (zPolyScale c p) :=
  zPolyIsNormal_normalise _

private theorem zPolyIsNormal_mul (a b : FmpzPoly) :
    zPolyIsNormal (zPolyMul a b) :=
  zPolyIsNormal_normalise _

private theorem rat_mul_left_cancel {c a b : Rat} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 := congrArg (c⁻¹ * ·) h
  rwa [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel c hc, Rat.one_mul, Rat.one_mul] at h1

private theorem rat_mul_right_cancel {c a b : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b :=
  rat_mul_left_cancel hc (by rwa [Rat.mul_comm c a, Rat.mul_comm c b])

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
      obtain ⟨z1, hz1⟩ := iht (Nat.le_of_succ_le htm)
      obtain ⟨za, hza⟩ := h 0 t (Nat.zero_lt_succ m) htm
      obtain ⟨zd, hzd⟩ := ih (A := qMatMinorFn A 0 t) fun i j hi hj => by
        unfold qMatMinorFn; simp only [Nat.not_lt_zero, ↓reduceIte]
        apply h (i + 1) _ (Nat.succ_lt_succ hi)
        split
        · exact Nat.lt_succ_of_lt hj
        · exact Nat.succ_lt_succ hj
      let sgn : Int := if t % 2 = 0 then 1 else -1
      have hsgn : (if t % 2 = 0 then (1 : Rat) else -1) = (sgn : Rat) := by
        dsimp only [sgn]; split <;> rfl
      refine ⟨z1 + sgn * za * zd, ?_⟩
      simp only [polyRatSum, hz1, hsgn, hza, hzd, Rat.intCast_add, Rat.intCast_mul]

theorem detC_col0_single {n : Nat} (A : Nat → Nat → CComplex)
    (hcol : ∀ i, 1 ≤ i → i < n + 1 → A i 0 = 0) :
    detC (n + 1) A = A 0 0 * detC n (matMinor A 0 0) := by
  simp only [detC]
  rw [cSum_single (fun j => cSign j * A 0 j * detC n (matMinor A 0 j)) (idx := 0)
    (Nat.zero_lt_succ n)]
  · unfold cSign; simp only [Nat.zero_mod, ↓reduceIte, cc_one_mul]
  · intro j hj hne
    have h0 : detC n (matMinor A 0 j) = 0 := by
      cases n with
      | zero => exact absurd (Nat.lt_one_iff.mp hj) hne
      | succ m =>
        apply detC_zero_col0 (Nat.zero_lt_succ m); intro i hi
        unfold matMinor
        have hjpos : 0 < j := Nat.pos_of_ne_zero hne
        simp only [Nat.not_lt_zero, ↓reduceIte, hjpos]
        exact hcol (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) (Nat.succ_lt_succ hi)
    rw [h0, cc_mul_zero]

theorem detC_lower_tri_neg1 (n : Nat) (A : Nat → Nat → CComplex)
    (hdiag : ∀ i, i < n → A i i = -1)
    (habove : ∀ i j, i < n → j < n → i < j → A i j = 0) :
    detC n A = cSign n := by
  induction n generalizing A with
  | zero => rfl
  | succ m ih =>
    simp only [detC]
    rw [cSum_single (fun j => cSign j * A 0 j * detC m (matMinor A 0 j)) (idx := 0)
      (Nat.zero_lt_succ m)]
    · rw [hdiag 0 (Nat.zero_lt_succ m)]
      have hsub : detC m (matMinor A 0 0) = cSign m := by
        apply ih
        · intro i hi; unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact hdiag (i + 1) (Nat.succ_lt_succ hi)
        · intro i j hi hj hij; unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact habove (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (Nat.succ_lt_succ hij)
      rw [hsub, cSign_succ]; unfold cSign; simp only [Nat.zero_mod, ↓reduceIte, cc_one_mul]
      exact cc_neg_one_mul _
    · intro j hj hne
      rw [habove 0 j (Nat.zero_lt_succ m) hj (Nat.pos_of_ne_zero hne), cc_mul_zero, cc_zero_mul]

theorem detC_block_upper_diag (k m : Nat) (c : CComplex) (A : Nat → Nat → CComplex)
    (hdiag : ∀ i, i < k → A i i = c)
    (hbelow : ∀ i j, i < k + m → j < k → j < i → A i j = 0) :
    detC (k + m) A = c ^ k * detC m (fun i j => A (k + i) (k + j)) := by
  induction k generalizing A with
  | zero =>
    simp only [Nat.zero_add]
    change detC m A = 1 * detC m (fun i j => A i j); rw [cc_one_mul]
  | succ s ih =>
    rw [Nat.succ_add, detC_col0_single]
    · rw [hdiag 0 (Nat.zero_lt_succ s)]
      have hsub := ih (matMinor A 0 0)
        (fun i hi => by
          unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact hdiag (i + 1) (Nat.succ_lt_succ hi))
        (fun i j hi hj hji => by
          unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
          exact hbelow (i + 1) (j + 1) (Nat.succ_add s m ▸ Nat.succ_lt_succ hi)
            (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hji))
      rw [hsub]
      have hcon : detC m (fun i j => matMinor A 0 0 (s + i) (s + j)) =
          detC m (fun i j => A (s + 1 + i) (s + 1 + j)) := by
        apply detC_congr; intro i j _ _
        unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
        rw [Nat.add_right_comm s 1 i, Nat.add_right_comm s 1 j]
      rw [hcon]; change c * (c ^ s * _) = (c * c ^ s) * _; ac_rfl
    · intro i hi1 hi2
      exact hbelow i 0 (Nat.succ_add s m ▸ hi2) (Nat.zero_lt_succ s) hi1

theorem detC_scale_rows {n : Nat} (A : Nat → Nat → CComplex) (c : CComplex) :
    ∀ k, k ≤ n →
      detC n (fun i j => if i < k then c * A i j else A i j) = c ^ k * detC n A := by
  intro k; induction k with
  | zero =>
    intro _; change detC n (fun i j => if i < 0 then c * A i j else A i j) = 1 * detC n A
    rw [detC_congr (B := A) (fun i j _ _ => by simp), cc_one_mul]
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
        · simp [his, hilt, Nat.lt_succ_of_lt hilt]
        · simp [his, hilt, nat_lt_succ_of_lt_ne hilt his]
    have hrepB : detC n (replaceRow B s (B s)) = detC n B :=
      detC_congr fun i j _ _ => by
        dsimp only [replaceRow]; split
        · rename_i h; subst h; rfl
        · rfl
    rw [heq, detC_row_scale hs, hrepB, ih (Nat.le_of_succ_le hs)]
    change c * (c ^ s * detC n A) = (c * c ^ s) * detC n A; ac_rfl

theorem detC_swap_blocks (m n : Nat) (A : Nat → Nat → CComplex) :
    detC (m + n) (fun i j => if i < n then A (m + i) j else A (i - n) j) =
      cSign (m * n) * detC (m + n) A := by
  induction n generalizing A with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero, cSign, Nat.zero_mod, ↓reduceIte, cc_one_mul]
    exact detC_congr (B := A) (fun i j _ _ => by simp)
  | succ k ih =>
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
        · simp [hik, Nat.lt_succ_of_lt hik]
        · by_cases heq : i = k
          · subst i; simp [Nat.not_lt.mpr (Nat.le_add_left k m), Nat.lt_irrefl]
          · have hgt : ¬ i < k + 1 := nat_lt_succ_of_lt_ne hik heq
            have hle : i ≤ m + k := Nat.le_of_lt_succ hi
            have hsub1 : ¬ i - 1 < k := nat_pred_ge_of_gt hik heq
            have hsub2 : i - 1 < m + k := nat_pred_lt_of_lt_succ hi (nat_pos_of_ge_ne hik heq)
            simp [hik, heq, hgt, hle, hsub1, hsub2, nat_sub1_sub_eq]
      rw [hcon]
      exact detC_rot_row (m + (k + 1)) (m + k) M0 (Nat.lt_succ_self (m + k)) m
        (Nat.le_add_right m k)
    have h2 : ∀ s, s ≤ k →
        detC (m + (k + 1)) (fun i j =>
          if i < s then A (m + i) j
          else if i < m + s then A (i - s) j
          else A i j) = cSign (m * s) * detC (m + (k + 1)) A := by
      intro s; induction s with
      | zero =>
        intro _; simp only [Nat.mul_zero, cSign, Nat.zero_mod, ↓reduceIte, cc_one_mul]
        exact detC_congr (B := A) (fun i j _ _ => by simp)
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
          · simp [hiu, Nat.lt_succ_of_lt hiu]
          · by_cases heq : i = u
            · subst i; simp [Nat.not_lt.mpr (Nat.le_add_left u m), Nat.lt_irrefl]
            · by_cases hlt : i < m + (u + 1)
              · have hle : i ≤ m + u := Nat.le_of_lt_succ hlt
                have hgt : ¬ i < u + 1 := nat_lt_succ_of_lt_ne hiu heq
                have hs1 : ¬ i - 1 < u := nat_pred_ge_of_gt hiu heq
                have hs2 : i - 1 < m + u := nat_pred_lt_of_lt_succ hlt (nat_pos_of_ge_ne hiu heq)
                simp [hiu, heq, hlt, hle, hgt, hs1, hs2, nat_sub1_sub_eq]
              · have hgt1 : ¬ i < u + 1 := nat_lt_succ_of_lt_ne hiu heq
                have hgt2 : ¬ i ≤ m + u := Nat.not_le.mpr (Nat.lt_of_succ_le (Nat.le_of_not_lt hlt))
                have hgt3 : ¬ i < m + u := Nat.not_lt.mpr (Nat.le_of_lt (Nat.not_le.mp hgt2))
                simp [hiu, heq, hlt, hgt1, hgt2, hgt3]
        have hmuLt : m + u < m + (k + 1) :=
          Nat.add_lt_add_left (Nat.lt_succ_of_lt (Nat.lt_of_succ_le huk)) m
        rw [hcon, detC_rot_row (m + (k + 1)) (m + u) Mu hmuLt m (Nat.le_add_right m u),
          ihu (Nat.le_of_succ_le huk), Nat.mul_succ, cSign_add]
        ac_rfl
    rw [h1, h2 k (Nat.le_refl k), Nat.mul_succ, cSign_add]; ac_rfl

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

private theorem nat_syl_sum {m n t : Nat} (hnm : n ≤ m) (ht : t ≤ m - n) :
    n + (m - n - t) + t = m := by
  rw [Nat.add_assoc, Nat.sub_add_cancel ht, Nat.add_sub_of_le hnm]

private theorem nat_syl_idx_eq {m n t i0 j : Nat} (hnm : n ≤ m) (ht : t ≤ m - n)
    (hi : i0 ≤ j) (hj : j ≤ i0 + m) (htd : t ≤ m - (j - i0))
    (hlo : i0 + (m - n - t) ≤ j) (hhi : j ≤ i0 + (m - n - t) + n) :
    n - (j - (i0 + (m - n - t))) = m - (j - i0) - t := by
  let d := j - i0
  let r := m - n - t
  have hjd : i0 + d = j := Nat.add_sub_of_le hi
  have hdm : d ≤ m := Nat.le_of_add_le_add_left (hjd.symm ▸ hj)
  have hrd : r ≤ d := Nat.le_of_add_le_add_left (hjd.symm ▸ hlo)
  have hjr : j - (i0 + r) = d - r := by rw [← hjd, Nat.add_sub_add_left]
  have hdrn : d - r ≤ n := by
    have h1 : r + (d - r) ≤ r + n := by
      rw [Nat.add_sub_of_le hrd]
      exact Nat.le_of_add_le_add_left (by rw [hjd, ← Nat.add_assoc]; exact hhi)
    exact Nat.le_of_add_le_add_left h1
  have hdt : d + t ≤ m := by
    have h1 := Nat.add_le_add_left htd d; rwa [Nat.add_sub_of_le hdm] at h1
  change n - (j - (i0 + r)) = m - d - t
  rw [hjr]
  apply Nat.add_right_cancel (m := d + t)
  rw [Nat.sub_sub m d t, Nat.sub_add_cancel hdt, ← Nat.add_assoc,
    show n - (d - r) + d = n + r from by
      have h1 : (n - (d - r)) + (d - r) + r = n + r := by rw [Nat.sub_add_cancel hdrn]
      rwa [Nat.add_assoc, Nat.sub_add_cancel hrd] at h1,
    nat_syl_sum hnm ht]

private theorem nat_syl_out_ge {m n t i0 j : Nat} (hnm : n ≤ m) (ht : t ≤ m - n)
    (hi : i0 ≤ j) (hj : j ≤ i0 + m) (htd : t ≤ m - (j - i0))
    (hnot : ¬ (i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + n)) :
    n + 1 ≤ m - (j - i0) - t := by
  let d := j - i0
  let r := m - n - t
  have hjd : i0 + d = j := Nat.add_sub_of_le hi
  have hdm : d ≤ m := Nat.le_of_add_le_add_left (hjd.symm ▸ hj)
  have hdt : d + t ≤ m := by
    have h1 := Nat.add_le_add_left htd d; rwa [Nat.add_sub_of_le hdm] at h1
  have hdnr : d ≤ r + n := by
    have h1 : d + t ≤ (r + n) + t := by rw [Nat.add_comm r n, nat_syl_sum hnm ht]; exact hdt
    exact Nat.le_of_add_le_add_right h1
  have hhi : j ≤ i0 + r + n := by
    rw [← hjd, Nat.add_assoc]; exact Nat.add_le_add_left hdnr i0
  have hlt : j < i0 + r := Nat.lt_of_not_ge fun hlo => hnot ⟨hlo, hhi⟩
  have hdr : d < r := Nat.lt_of_add_lt_add_left (hjd.symm ▸ hlt)
  have h1 : n + 1 + (d + t) ≤ m := by
    have hsum : n + r + t = m := nat_syl_sum hnm ht
    rw [← hsum, ← Nat.add_assoc (n + 1) d t]
    exact Nat.add_le_add_right
      (by rw [Nat.add_assoc, Nat.add_comm 1 d]; exact Nat.add_le_add_left hdr n) t
  change n + 1 ≤ m - d - t
  rw [Nat.sub_sub m d t]; exact Nat.le_sub_of_add_le h1

private theorem nat_syl_not_htd {m n t i0 j : Nat} (hnm : n ≤ m) (ht : t ≤ m - n)
    (hi : i0 ≤ j) (hnot : ¬ t ≤ m - (j - i0)) :
    ¬ (i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + n) := by
  rintro ⟨_, hhi⟩
  apply hnot
  let d := j - i0
  have hjd : i0 + d = j := Nat.add_sub_of_le hi
  have hdnr : d ≤ (m - n - t) + n :=
    Nat.le_of_add_le_add_left (by rw [hjd, ← Nat.add_assoc]; exact hhi)
  have hdt : d + t ≤ m := by
    have h1 := Nat.add_le_add_right hdnr t
    rwa [Nat.add_comm (m - n - t) n, nat_syl_sum hnm ht] at h1
  exact Nat.le_sub_of_add_le' hdt

private theorem nat_syl_not_range {m n t i0 j : Nat} (hnm : n ≤ m) (ht : t ≤ m - n)
    (hnot : ¬ (i0 ≤ j ∧ j ≤ i0 + m)) :
    ¬ (i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + n) := by
  rintro ⟨hlo, hhi⟩
  apply hnot
  refine ⟨Nat.le_trans (Nat.le_add_right i0 _) hlo, ?_⟩
  have h1 : (m - n - t) + n ≤ m := by
    rw [Nat.add_comm]
    exact Nat.le_trans (Nat.le_add_right _ t) (Nat.le_of_eq (nat_syl_sum hnm ht))
  exact Nat.le_trans hhi (by rw [Nat.add_assoc]; exact Nat.add_le_add_left h1 i0)

private theorem qRes_eq_det_of_len2 {u v : FmpzPoly} (hu : zPolyIsNormal u) (hv : zPolyIsNormal v)
    (hu2 : 2 ≤ u.length) (hv2 : 2 ≤ v.length) : qRes u v = qMatDet (sylvesterMat u v) := by
  unfold qRes; rw [← hu, ← hv]
  cases u with
  | nil => simp at hu2
  | cons _ us => cases us with
    | nil => simp at hu2
    | cons _ _ => cases v with
      | nil => simp at hv2
      | cons _ vs => cases vs with | nil => simp at hv2 | cons _ _ => rfl

private theorem zPolyScale_len_eq {c : Int} {p : FmpzPoly} (hc : c ≠ 0)
    (hp : zPolyIsNormal p) (hpne : p ≠ []) : (zPolyScale c p).length = p.length := by
  have hml := zPolyMul_lead_length
    (zPolyIsNormal_of_last_ne_zero (p := [c]) (Or.inr (by simpa using hc))) hp (by simp) hpne
  rw [← zPolyScale_eq_mul_const] at hml
  have h1 := hml.1; simp only [List.length_singleton, Nat.add_sub_cancel_left] at h1
  exact h1

theorem qRes_scale_left {a b : FmpzPoly} {c : Int} (hc : c ≠ 0)
    (ha : zPolyIsNormal a) (hb : zPolyIsNormal b) (hane : a ≠ []) (hbne : b ≠ []) :
    qRes (zPolyScale c a) b = (c : Rat) ^ (b.length - 1) * qRes a b := by
  have hlen : (zPolyScale c a).length = a.length := zPolyScale_len_eq hc ha hane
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
          have hsc2 : 2 ≤ (zPolyScale c a).length := hlen.symm ▸ ha2
          rw [← ha_c, ← hb_c, qRes_eq_det_of_len2 (zPolyIsNormal_scale c a) hb hsc2 hb2,
            qRes_eq_det_of_len2 ha hb ha2 hb2]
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
                (hlen.symm ▸ hi) (hlen.symm ▸ hj),
                sylvesterMat_entry_deg ha hb ha2 hb2 hi hj, hlen]
              by_cases hin : i < b.length - 1
              · simp only [hin, ↓reduceIte]
                split
                · rw [zPolyScale_getD, Rat.intCast_mul, CComplex.ofRat_mul_grind]
                · exact (cc_mul_zero _).symm
              · simp [hin]
            rw [hcon]
            exact detC_scale_rows _ (CComplex.ofRat (c : Rat)) (b.length - 1) (Nat.le_add_left _ _)
          exact CReal.ofRat_inj.mp (congrArg Prod.fst hC)

theorem qRes_swap {a b : FmpzPoly} (ha : zPolyIsNormal a) (hb : zPolyIsNormal b) :
    qRes b a =
      (if ((a.length - 1) * (b.length - 1)) % 2 = 0 then (1 : Rat) else -1) * qRes a b := by
  by_cases ha2 : 2 ≤ a.length
  · by_cases hb2 : 2 ≤ b.length
    · rw [qRes_eq_det_of_len2 hb ha hb2 ha2, qRes_eq_det_of_len2 ha hb ha2 hb2]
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
        rw [hr1, hr2, ← detC_ofRat, ← detC_ofRat, Nat.add_comm (a.length - 1) (b.length - 1)]
        have hcon : detC ((b.length - 1) + (a.length - 1))
            (fun i j => CComplex.ofRat ((sylvesterMat b a).get i j)) =
            detC ((b.length - 1) + (a.length - 1))
              (fun i j => if i < a.length - 1 then
                CComplex.ofRat ((sylvesterMat a b).get ((b.length - 1) + i) j)
              else CComplex.ofRat ((sylvesterMat a b).get (i - (a.length - 1)) j)) := by
          apply detC_congr; intro i j hi hj
          rw [sylvesterMat_entry_deg hb ha hb2 ha2 hi hj]
          have hj' : j < (a.length - 1) + (b.length - 1) := Nat.add_comm (b.length - 1) _ ▸ hj
          by_cases him : i < a.length - 1
          · simp only [him, ↓reduceIte]
            have hi' : (b.length - 1) + i < (a.length - 1) + (b.length - 1) := by
              rw [Nat.add_comm]; exact Nat.add_lt_add_right him _
            rw [sylvesterMat_entry_deg ha hb ha2 hb2 hi' hj']
            simp [Nat.not_lt.mpr (Nat.le_add_right (b.length - 1) i)]
          · simp only [him, ↓reduceIte]
            have hsubLt : i - (a.length - 1) < b.length - 1 :=
              Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt him) (Nat.add_comm (b.length - 1) _ ▸ hi)
            have hi' : i - (a.length - 1) < (a.length - 1) + (b.length - 1) :=
              Nat.lt_of_lt_of_le hsubLt (Nat.le_add_left _ _)
            rw [sylvesterMat_entry_deg ha hb ha2 hb2 hi' hj']
            simp [hsubLt]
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
  have hlen : (zPolyScale c b).length = b.length := zPolyScale_len_eq hc hb hbne
  rw [qRes_swap (zPolyIsNormal_scale c b) ha, qRes_scale_left hc hb ha hbne hane,
    qRes_swap hb ha, hlen]
  ac_rfl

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
  have hnm : n ≤ m := Nat.sub_le_sub_right hab 1
  have hca2 : 2 ≤ (zPolyScale c a).length := hca_len.symm ▸ Nat.le_trans hb2 hab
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
    have hi0n : i0 < n := hi0
    have hi0mn : i0 < m + n := Nat.lt_of_lt_of_le hi0n (Nat.le_add_left n m)
    rw [ihi (Nat.le_of_succ_le hi0)]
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
        · subst_vars; simp only [cSum, cc_sub_zero]
        · rfl
      | succ t iht =>
        intro hts
        rw [iht (Nat.le_of_succ_le hts)]
        let Mprev := replaceRow Mcur i0 (fun j =>
          Mcur i0 j - cSum (fun u =>
            CComplex.ofRat (q.getD u 0 : Rat) * Mcur (n + (i0 + (m - n - u))) j) t)
        have hrmn : n + (i0 + (m - n - t)) < m + n := by
          rw [Nat.add_comm m n]
          apply Nat.add_lt_add_left
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi0n _)
            (by
              rw [Nat.add_comm n]
              exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ t) n)
                (Nat.le_of_eq (Nat.sub_add_cancel hnm)))
        have hne_i0 : n + (i0 + (m - n - t)) ≠ i0 :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le hi0n (Nat.le_add_right n _))
        have hadd := detC_add_row_mul (n := m + n) (r := n + (i0 + (m - n - t))) (s := i0)
          hrmn hi0mn hne_i0 (-CComplex.ofRat (q.getD t 0 : Rat)) Mprev
        rw [← hadd]; apply detC_congr; intro i j _ _
        dsimp only [replaceRow, Mprev]
        by_cases heq_i : i = i0
        · subst i
          simp only [↓reduceIte, hne_i0, cSum, cc_neg_mul_left]
          exact cc_sub_add_step _ _ _
        · simp only [heq_i, ↓reduceIte]
    rw [hrow_step (m - n + 1) (Nat.le_refl _)]
    apply detC_congr; intro i j hi hj
    dsimp only [replaceRow, Mcur]
    by_cases heq_i : i = i0
    · subst i
      simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte]
      dsimp only [S1, S0]
      simp only [hi0n, ↓reduceIte]
      rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb hca2 hb2
        (hca_len.symm ▸ hi) (hca_len.symm ▸ hj)]
      dsimp only; rw [hca_len]
      change CComplex.ofRat (if i0 < n then
          if i0 ≤ j ∧ j ≤ i0 + m then ((zPolyScale c a).getD (m - (j - i0)) 0 : Rat) else 0
        else
          let r_1 := i0 - n
          if r_1 ≤ j ∧ j ≤ r_1 + n then (b.getD (n - (j - r_1)) 0 : Rat) else 0) - _ = _
      simp only [hi0n, ↓reduceIte]
      have hsum_val : cSum (fun t =>
          CComplex.ofRat (q.getD t 0 : Rat) *
            (if n + (i0 + (m - n - t)) < i0 then S1 (n + (i0 + (m - n - t))) j
             else S0 (n + (i0 + (m - n - t))) j)) (m - n + 1) =
          if i0 ≤ j ∧ j ≤ i0 + m then
            CComplex.ofRat ((zPolyMul q b).getD (m - (j - i0)) 0 : Rat)
          else 0 := by
        have hrow_lt : ∀ t, n + (i0 + (m - n - t)) < (zPolyScale c a).length - 1 + (b.length - 1) :=
          fun t => by
            rw [hca_len, Nat.add_comm (a.length - 1) (b.length - 1)]
            apply Nat.add_lt_add_left
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi0n _)
              (by rw [Nat.add_comm n]
                  exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ t) n)
                    (Nat.le_of_eq (Nat.sub_add_cancel hnm)))
        have hnot_i0 : ∀ t, ¬ n + (i0 + (m - n - t)) < i0 :=
          fun t => Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt hi0n) (Nat.le_add_right n _))
        have hnot_n : ∀ t, ¬ n + (i0 + (m - n - t)) < b.length - 1 :=
          fun t => Nat.not_lt.mpr (Nat.le_add_right n _)
        have hsub_n : ∀ t, n + (i0 + (m - n - t)) - (b.length - 1) = i0 + (m - n - t) :=
          fun t => Nat.add_sub_cancel_left n _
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
            | zero => rw [Nat.eq_zero_of_le_zero hxy]
            | succ u ihu =>
              by_cases hxu : x ≤ u
              · simp only [cSum, hz u hxu (Nat.lt_succ_self u),
                  ← ihu hxu (fun t h1 h2 => hz t h1 (Nat.lt_succ_of_lt h2)), cc_add_zero]
              · have heq_u : u + 1 = x :=
                  Nat.le_antisymm (Nat.succ_le_of_lt (Nat.lt_of_not_ge hxu)) hxy
                rw [heq_u]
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
                    rw [← zPolyNormalise_getD]
                    exact list_getD_eq_zero_of_le (Nat.le_trans hqlen ht)
                  rw [hq0, Int.zero_mul]; rfl
                · rfl)]
            apply cSum_congr; intro t ht
            have ht_le : t ≤ m - n := Nat.le_of_lt_succ ht
            simp only [hnot_i0 t, ↓reduceIte]
            dsimp only [S0]
            rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb hca2 hb2
              (hrow_lt t) (hca_len.symm ▸ hj)]
            dsimp only; rw [hca_len]
            simp only [hnot_n t, ↓reduceIte, hsub_n t]
            by_cases htd : t ≤ deg
            · simp only [htd, ↓reduceIte, Rat.intCast_mul, CComplex.ofRat_mul_grind]
              congr 1
              by_cases hbt : i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + (b.length - 1)
              · simp only [hbt.1, hbt.2, and_self, ↓reduceIte]
                congr 3
                exact nat_syl_idx_eq hnm ht_le hrange.1 hrange.2 htd hbt.1 hbt.2
              · simp only [hbt, ↓reduceIte]
                have hb0 : b.getD (deg - t) 0 = 0 := by
                  have hge : b.length ≤ deg - t := by
                    have h1 := nat_syl_out_ge hnm ht_le hrange.1 hrange.2 htd hbt
                    rwa [Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hb2)] at h1
                  exact list_getD_eq_zero_of_le hge
                rw [hb0]; rfl
            · simp only [htd, ↓reduceIte]
              have hbt : ¬ (i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + (b.length - 1)) :=
                nat_syl_not_htd hnm ht_le hrange.1 htd
              simp only [hbt, ↓reduceIte]; exact cc_mul_zero _
          have hR : cSum (fun t =>
              CComplex.ofRat ((q.getD t 0 * b.getD (deg - t) 0 : Int) : Rat)) (deg + 1) =
              cSum (fun t => if t ≤ deg then
                CComplex.ofRat ((q.getD t 0 * b.getD (deg - t) 0 : Int) : Rat) else 0) lim := by
            rw [← hpad _ (deg + 1) lim (Nat.le_max_right _ _)
              (fun t ht _ => by simp [Nat.not_le.mpr (Nat.lt_of_succ_le ht)])]
            apply cSum_congr; intro t ht; simp [Nat.le_of_lt_succ ht]
          rw [hL, hR]
        · simp only [hrange, ↓reduceIte]
          rw [cSum_congr (g := fun _ => (0 : CComplex)), cSum_zero]
          intro t ht
          have ht_le : t ≤ m - n := Nat.le_of_lt_succ ht
          simp only [hnot_i0 t, ↓reduceIte]
          dsimp only [S0]
          rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb hca2 hb2
            (hrow_lt t) (hca_len.symm ▸ hj)]
          dsimp only; rw [hca_len]
          simp only [hnot_n t, ↓reduceIte, hsub_n t]
          have hbt : ¬ (i0 + (m - n - t) ≤ j ∧ j ≤ i0 + (m - n - t) + (b.length - 1)) :=
            nat_syl_not_range hnm ht_le hrange
          simp only [hbt, ↓reduceIte]; exact cc_mul_zero _
      rw [hsum_val]
      split
      · rename_i hrange
        have h1 : ((zPolyScale c a).getD (m - (j - i0)) 0 : Rat) =
            ((zPolyMul q b).getD (m - (j - i0)) 0 : Rat) + (r.getD (m - (j - i0)) 0 : Rat) := by
          have h0 := congrArg (fun p => p.getD (m - (j - i0)) 0) heq
          rw [zPolyAdd_getD] at h0; rw [h0, Rat.intCast_add]
        rw [h1, CComplex.ofRat_add_grind]; exact cc_add_sub_left _ _
      · exact cc_sub_zero _
    · by_cases hlt : i < i0
      · simp [heq_i, hlt, Nat.lt_succ_of_lt hlt]
      · simp [heq_i, hlt, nat_lt_succ_of_lt_ne hlt heq_i]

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
  have ha2 : 2 ≤ a.length := Nat.le_trans hb2 hab
  have hane : a ≠ [] := by cases a with | nil => simp at ha2 | cons _ _ => simp
  have hbne : b ≠ [] := by cases b with | nil => simp at hb2 | cons _ _ => simp
  have hca_len : (zPolyScale c a).length = a.length := zPolyScale_len_eq hc ha hane
  have hca2 : 2 ≤ (zPolyScale c a).length := hca_len.symm ▸ ha2
  let m := a.length - 1
  let n := b.length - 1
  have hnm : n ≤ m := Nat.sub_le_sub_right hab 1
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hb2
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le hn_pos hnm
  have hm_succ : m + 1 = a.length := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) ha2)
  have hn_succ : n + 1 = b.length := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hb2)
  have hqlen : (zPolyNormalise q).length ≤ m - n + 1 := by
    by_cases hq0 : zPolyNormalise q = []
    · rw [hq0]; simp
    · have hqb := zPolyMul_lead_length (zPolyIsNormal_normalise q) hb hq0 hbne
      rw [zPolyMul_normalise_left] at hqb
      have hqb_len : (zPolyMul q b).length = (zPolyNormalise q).length + n := by
        have h1 := hqb.1
        rw [Nat.add_sub_assoc (Nat.le_trans (by decide : 1 ≤ 2) hb2)] at h1; exact h1
      exact Classical.byContradiction fun hgt => by
        have hqgt : m - n + 2 ≤ (zPolyNormalise q).length := Nat.lt_of_not_ge hgt
        have htop_ge : m + 2 ≤ (zPolyMul q b).length := by
          rw [hqb_len]
          have h1 := Nat.add_le_add_right hqgt n
          rwa [Nat.add_right_comm (m - n) 2 n, Nat.sub_add_cancel hnm] at h1
        have htop : m + 1 ≤ (zPolyMul q b).length - 1 := Nat.le_sub_of_add_le htop_ge
        have h1 := congrArg (fun p => p.getD ((zPolyMul q b).length - 1) 0) heq
        rw [zPolyAdd_getD] at h1
        have hl0 : (zPolyScale c a).getD ((zPolyMul q b).length - 1) 0 = 0 :=
          list_getD_eq_zero_of_le (by rw [hca_len, ← hm_succ]; exact htop)
        have hr0 : r.getD ((zPolyMul q b).length - 1) 0 = 0 := by
          rcases hrlt with rfl | hlt
          · rfl
          · exact list_getD_eq_zero_of_le
              (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hab)) (hm_succ ▸ htop))
        have hqbnz : (zPolyMul q b).getD ((zPolyMul q b).length - 1) 0 ≠ 0 := by
          apply zPolyIsNormal_last_ne_zero (zPolyIsNormal_mul q b)
          intro h0; rw [h0] at htop_ge; exact absurd htop_ge (by simp)
        rw [hl0, hr0, Int.add_zero] at h1; exact hqbnz h1.symm
  let S0 : Nat → Nat → CComplex := fun i j =>
    CComplex.ofRat ((sylvesterMat (zPolyScale c a) b).get i j)
  let S1 : Nat → Nat → CComplex := fun i j =>
    if i < n then
      if i ≤ j ∧ j ≤ i + m then CComplex.ofRat (r.getD (m - (j - i)) 0 : Rat) else 0
    else S0 i j
  have hdet_eq : detC (m + n) S0 = detC (m + n) S1 :=
    sylvester_sub_q_rows hb hb2 hab hca_len hqlen heq
  have hqRes_ca : qRes (zPolyScale c a) b = qMatDet (sylvesterMat (zPolyScale c a) b) :=
    qRes_eq_det_of_len2 (zPolyIsNormal_scale c a) hb hca2 hb2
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
          simp only [hn_pos, ↓reduceIte]
          split <;> exact (cc_zero_mul _).symm
        · simp [hi0]
      rw [h0, detC_row_scale (Nat.lt_of_lt_of_le hn_pos (Nat.le_add_left n m)), cc_zero_mul]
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
    have hr_lt_b : r.length < b.length := hrlt.resolve_left hrne
    have hr_pos : 1 ≤ r.length := by
      cases r with
      | nil => exact absurd rfl hrne
      | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hk_succ : k + 1 = r.length := Nat.sub_add_cancel hr_pos
    have hkn : k < n :=
      Nat.lt_of_succ_lt_succ (show k + 1 < n + 1 by rw [hk_succ, hn_succ]; exact hr_lt_b)
    have hkm : k < m := Nat.lt_of_lt_of_le hkn hnm
    have hkm_le : k ≤ m := Nat.le_of_lt hkm
    -- Swap top `n` rows past the first `m - k` `b`-rows (rows `n .. n + (m - k) - 1`)
    let T1 : Nat → Nat → CComplex := fun i j =>
      if i < m - k then S1 (n + i) j
      else if i < n + (m - k) then S1 (i - (m - k)) j
      else S1 i j
    -- `detC (m + n) T1 = cSign ((m - k) * n) * detC (m + n) S1`
    have hswap : detC (m + n) T1 = cSign ((m - k) * n) * detC (m + n) S1 := by
      suffices ∀ s, s ≤ m - k →
          detC (m + n) (fun i j =>
            if i < s then S1 (n + i) j
            else if i < n + s then S1 (i - s) j
            else S1 i j) = cSign (s * n) * detC (m + n) S1 from this (m - k) (Nat.le_refl _)
      intro s; induction s with
      | zero =>
        intro _; simp only [Nat.zero_mul, cSign, Nat.zero_mod, ↓reduceIte, cc_one_mul]
        exact detC_congr (B := S1) (fun i j _ _ => by simp)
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
          · simp [hiu, Nat.lt_succ_of_lt hiu]
          · by_cases heq : i = u
            · subst i; simp [Nat.not_lt.mpr (Nat.le_add_left u n), Nat.lt_irrefl]
            · by_cases hlt : i < n + (u + 1)
              · have hlt' : i < (n + u) + 1 := Nat.add_assoc n u 1 ▸ hlt
                simp [hiu, heq, hlt, Nat.le_of_lt_succ hlt', nat_lt_succ_of_lt_ne hiu heq,
                  nat_pred_ge_of_gt hiu heq,
                  nat_pred_lt_of_lt_succ hlt' (nat_pos_of_ge_ne hiu heq), nat_sub1_sub_eq]
              · have hgt2 : ¬ i ≤ n + u := Nat.not_le.mpr (Nat.lt_of_succ_le (Nat.le_of_not_lt hlt))
                have hgt3 : ¬ i < n + u := Nat.not_lt.mpr (Nat.le_of_lt (Nat.not_le.mp hgt2))
                simp [hiu, heq, hlt, nat_lt_succ_of_lt_ne hiu heq, hgt2, hgt3]
        have hnu_lt : n + u < m + n := by
          rw [Nat.add_comm m n]
          exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hu (Nat.sub_le m k)) n
        rw [hcon, detC_rot_row (m + n) (n + u) Mu hnu_lt n (Nat.le_add_right n u),
          ihu (Nat.le_of_succ_le hu), Nat.succ_mul, Nat.add_comm, cSign_add]
        ac_rfl
    -- Block upper-triangular reduction of `T1`: top-left `(m - k) × (m - k)` has `lc(b)` on diag!
    have heq_dim : m + n = (m - k) + (n + k) := by
      rw [Nat.add_comm n k, ← Nat.add_assoc, Nat.sub_add_cancel hkm_le]
    have hblock : detC (m + n) T1 =
        CComplex.ofRat (zPolyLead b : Rat) ^ (m - k) *
          detC (n + k) (fun i j => T1 ((m - k) + i) ((m - k) + j)) := by
      rw [heq_dim]
      apply detC_block_upper_diag (m - k) (n + k) (CComplex.ofRat (zPolyLead b : Rat)) T1
      · intro i hi
        dsimp only [T1, S1, S0]
        simp only [hi, Nat.not_lt.mpr (Nat.le_add_right n i), ↓reduceIte]
        have hni_lt : n + i < (zPolyScale c a).length - 1 + (b.length - 1) := by
          rw [hca_len, Nat.add_comm n i]
          exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le hi (Nat.sub_le m k)) n
        have hi_lt : i < (zPolyScale c a).length - 1 + (b.length - 1) := by
          rw [hca_len]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi (Nat.sub_le m k))
            (Nat.le_add_right m n)
        rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb hca2 hb2 hni_lt hi_lt]
        dsimp only; rw [hca_len]
        have hn_not : ¬ n + i < b.length - 1 := Nat.not_lt.mpr (Nat.le_add_right n i)
        have hn_sub : n + i - (b.length - 1) = i := Nat.add_sub_cancel_left n i
        simp only [hn_not, ↓reduceIte, hn_sub, Nat.le_refl, Nat.le_add_right, and_self,
          Nat.sub_self, Nat.sub_zero, ← zPolyLead_eq_getD hb hbne]
      · intro i j hi hj hji
        dsimp only [T1]
        have hi_mn : i < (zPolyScale c a).length - 1 + (b.length - 1) := by
          rw [hca_len, heq_dim]; exact hi
        have hj_mn : j < (zPolyScale c a).length - 1 + (b.length - 1) := by
          rw [hca_len, heq_dim]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
        by_cases hi1 : i < m - k
        · simp only [hi1, ↓reduceIte]; dsimp only [S1, S0]
          simp only [Nat.not_lt.mpr (Nat.le_add_right n i), ↓reduceIte]
          have hni_lt : n + i < (zPolyScale c a).length - 1 + (b.length - 1) := by
            rw [hca_len, Nat.add_comm n i]
            exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le hi1 (Nat.sub_le m k)) n
          rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb hca2 hb2 hni_lt hj_mn]
          dsimp only; rw [hca_len]
          have hn_not : ¬ n + i < b.length - 1 := Nat.not_lt.mpr (Nat.le_add_right n i)
          have hn_sub : n + i - (b.length - 1) = i := Nat.add_sub_cancel_left n i
          simp only [hn_not, ↓reduceIte, hn_sub, Nat.not_le.mpr hji, false_and]; rfl
        · by_cases hi2 : i < n + (m - k)
          · simp only [hi1, hi2, ↓reduceIte]; dsimp only [S1]
            have hsub_n : i - (m - k) < n :=
              Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) (Nat.add_comm n (m - k) ▸ hi2)
            simp only [hsub_n, ↓reduceIte]
            split
            · rename_i hrg
              have hge : r.length ≤ m - (j - (i - (m - k))) := by
                have hjle : j - (i - (m - k)) < m - k :=
                  Nat.lt_of_le_of_lt (Nat.sub_le j _) hj
                have h1 : k + 1 + (j - (i - (m - k))) ≤ m := by
                  have h2 := Nat.add_le_add_left (Nat.succ_le_of_lt hjle) k
                  rw [Nat.add_sub_of_le hkm_le] at h2
                  rwa [Nat.add_right_comm k 1, Nat.add_assoc]
                rw [← hk_succ]; exact Nat.le_sub_of_add_le h1
              rw [list_getD_eq_zero_of_le hge]; rfl
            · rfl
          · simp only [hi1, hi2, ↓reduceIte]; dsimp only [S1, S0]
            have hge_n : ¬ i < b.length - 1 :=
              Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right n (m - k)) (Nat.le_of_not_lt hi2))
            simp only [show ¬ i < n from hge_n, ↓reduceIte]
            rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb hca2 hb2 hi_mn hj_mn]
            dsimp only; rw [hca_len]
            have hnj : ¬ (i - (b.length - 1) ≤ j ∧
                j ≤ i - (b.length - 1) + (b.length - 1)) := fun ⟨hlo, _⟩ => by
              have h1 : m - k ≤ i - n :=
                Nat.le_sub_of_add_le' (Nat.le_of_not_lt hi2)
              exact Nat.not_le.mpr hj (Nat.le_trans h1 hlo)
            simp only [hge_n, hnj, ↓reduceIte]; rfl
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
              (fun i _ => by simp) (fun i j _ _ h => by simp [Nat.ne_of_gt h])
            simp only [Nat.add_zero] at h2
            have hpow1r : ∀ t : Nat, (1 : Rat) ^ t = 1 := by
              intro t; induction t with
              | zero => rw [Rat.pow_zero]
              | succ u ihu => rw [Rat.pow_succ, ihu, Rat.mul_one]
            have hpow1 : (1 : CComplex) ^ n = 1 := by
              rw [show (1 : CComplex) = CComplex.ofRat 1 from rfl, ← cComplex_ofRat_pow, hpow1r]
            rw [h2, hpow1]; exact cc_one_mul _
          have hdiag_r0 : detC n (fun i j => T1 (m - 0 + i) (m - 0 + j)) =
              CComplex.ofRat (r0 : Rat) ^ n * detC n (fun i j => if i = j then 1 else 0) := by
            have h1 := detC_block_upper_diag n 0 (CComplex.ofRat (r0 : Rat))
              (fun i j => T1 (m - 0 + i) (m - 0 + j))
              (fun i hi => by
                dsimp only [T1, S1]; rw [hk0]
                simp only [Nat.sub_zero, Nat.not_lt.mpr (Nat.le_add_right m i),
                  Nat.add_comm n m ▸ Nat.add_lt_add_left hi m, ↓reduceIte,
                  Nat.add_sub_cancel_left, hi]
                simp [Nat.le_add_left i m, Nat.le_of_eq (Nat.add_comm m i), hr_c])
              (fun i j hi hj hji => by
                have hin : i < n := Nat.add_zero n ▸ hi
                dsimp only [T1, S1]; rw [hk0]
                simp only [Nat.sub_zero, Nat.not_lt.mpr (Nat.le_add_right m i),
                  Nat.add_comm n m ▸ Nat.add_lt_add_left hin m, ↓reduceIte,
                  Nat.add_sub_cancel_left, hin]
                split
                · rename_i hrg
                  have hge : 1 ≤ m - (m + j - i) := by
                    have hlt_mj : m + j - i < m := by
                      have h1 : m + j < m + i := Nat.add_lt_add_left hji m
                      exact Nat.sub_lt_left_of_lt_add (Nat.le_trans
                        (Nat.le_of_lt (Nat.lt_of_lt_of_le hin hnm)) (Nat.le_add_right m j))
                        (Nat.add_comm m i ▸ h1)
                    exact Nat.sub_pos_of_lt hlt_mj
                  rw [list_getD_eq_zero_of_le (by rw [hr_c]; exact hge)]; rfl
                · rfl)
            simp only [Nat.add_zero] at h1
            have hdet1 : detC 0 (fun i j => T1 (m - 0 + (n + i)) (m - 0 + (n + j))) = 1 := rfl
            rw [h1, hdet1, hdetI]
          rw [hdiag_r0, hdetI, cc_mul_one]
        | cons r1 rs' =>
          have hr2 : 2 ≤ r.length := by rw [hr_c]; simp
          have hqr : qRes r b = qMatDet (sylvesterMat r b) :=
            qRes_eq_det_of_len2 hr hb hr2 hb2
          rw [← hr_c, hqr]; unfold qMatDet
          have hrr : (sylvesterMat r b).rows = k + n := by
            unfold sylvesterMat; rw [← hr, ← hb]; rfl
          rw [hrr, ← detC_ofRat, Nat.add_comm k n]
          apply detC_congr; intro i j hi hj
          rw [sylvesterMat_entry_deg hr hb hr2 hb2 (Nat.add_comm n k ▸ hi) (Nat.add_comm n k ▸ hj)]
          dsimp only [T1, S1, S0]
          change (if m - k + i < m - k then _ else _) = CComplex.ofRat (if i < n then
            if i ≤ j ∧ j ≤ i + k then (r.getD (k - (j - i)) 0 : Rat) else 0
          else
            let r_1 := i - n
            if r_1 ≤ j ∧ j ≤ r_1 + n then (b.getD (n - (j - r_1)) 0 : Rat) else 0)
          by_cases hin : i < n
          · simp only [hin, Nat.not_lt.mpr (Nat.le_add_right (m - k) i),
              Nat.add_comm n (m - k) ▸ Nat.add_lt_add_left hin (m - k), ↓reduceIte,
              Nat.add_sub_cancel_left]
            by_cases hrg : i ≤ j ∧ j ≤ i + k
            · have hrg2 : i ≤ m - k + j ∧ m - k + j ≤ i + m :=
                ⟨Nat.le_trans hrg.1 (Nat.le_add_left j (m - k)), by
                  have h1 := Nat.add_le_add_left hrg.2 (m - k)
                  rwa [Nat.add_left_comm (m - k) i k, Nat.sub_add_cancel hkm_le] at h1⟩
              simp only [hrg.1, hrg.2, hrg2.1, hrg2.2, and_self, ↓reduceIte]
              congr 3
              have h1 : m - k + j - i = m - k + (j - i) := Nat.add_sub_assoc hrg.1 (m - k)
              rw [h1, Nat.sub_add_eq, Nat.sub_sub_self hkm_le]
            · by_cases hrg2 : i ≤ m - k + j ∧ m - k + j ≤ i + m
              · simp only [hrg, hrg2, ↓reduceIte]
                have hge : r.length ≤ m - (m - k + j - i) := by
                  have hj_lt_i : j < i := by
                    by_cases hij : i ≤ j
                    · exfalso; apply hrg; refine ⟨hij, ?_⟩
                      have h1 : m - k + j ≤ m - k + (i + k) := by
                        rw [Nat.add_left_comm (m - k) i k, Nat.sub_add_cancel hkm_le]; exact hrg2.2
                      exact Nat.le_of_add_le_add_left h1
                    · exact Nat.lt_of_not_ge hij
                  have hsub_lt : m - k + j - i < m - k := by
                    have h1 : m - k + j < m - k + i := Nat.add_lt_add_left hj_lt_i (m - k)
                    exact Nat.sub_lt_left_of_lt_add hrg2.1 (Nat.add_comm (m - k) i ▸ h1)
                  have h1 : k + 1 + (m - k + j - i) ≤ m := by
                    have h2 := Nat.add_le_add_left (Nat.succ_le_of_lt hsub_lt) k
                    rw [Nat.add_sub_of_le hkm_le] at h2
                    rwa [Nat.add_right_comm k 1, Nat.add_assoc]
                  rw [← hk_succ]; exact Nat.le_sub_of_add_le h1
                rw [list_getD_eq_zero_of_le hge]; rfl
              · simp only [hrg, hrg2, ↓reduceIte]; rfl
          · have hnot_nm : ¬ m - k + i < n + (m - k) := by
              rw [Nat.add_comm n (m - k)]
              exact Nat.not_lt.mpr (Nat.add_le_add_left (Nat.le_of_not_lt hin) (m - k))
            have hnot_n : ¬ m - k + i < b.length - 1 :=
              Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_lt hin) (Nat.le_add_left i (m - k)))
            simp only [hin, Nat.not_lt.mpr (Nat.le_add_right (m - k) i), hnot_nm,
              show ¬ m - k + i < n from hnot_n, ↓reduceIte]
            have hi_ca : m - k + i < (zPolyScale c a).length - 1 + (b.length - 1) := by
              rw [hca_len, heq_dim]; exact Nat.add_lt_add_left hi (m - k)
            have hj_ca : m - k + j < (zPolyScale c a).length - 1 + (b.length - 1) := by
              rw [hca_len, heq_dim]; exact Nat.add_lt_add_left hj (m - k)
            rw [sylvesterMat_entry_deg (zPolyIsNormal_scale c a) hb hca2 hb2 hi_ca hj_ca]
            dsimp only; rw [hca_len]
            have hsub : m - k + i - (b.length - 1) = m - k + (i - n) :=
              Nat.add_sub_assoc (Nat.le_of_not_lt hin) (m - k)
            simp only [hnot_n, ↓reduceIte, hsub]
            by_cases hrg : i - n ≤ j ∧ j ≤ i - n + n
            · have hrg2 : m - k + (i - n) ≤ m - k + j ∧
                  m - k + j ≤ m - k + (i - n) + (b.length - 1) :=
                ⟨Nat.add_le_add_left hrg.1 (m - k),
                 by rw [Nat.add_assoc]; exact Nat.add_le_add_left hrg.2 (m - k)⟩
              simp only [hrg.1, hrg.2, hrg2.1, hrg2.2, and_self, ↓reduceIte]
              congr 3; rw [Nat.add_sub_add_left]
            · have hrg2 : ¬ (m - k + (i - n) ≤ m - k + j ∧
                  m - k + j ≤ m - k + (i - n) + (b.length - 1)) := fun ⟨h1, h2⟩ =>
                hrg ⟨Nat.le_of_add_le_add_left h1,
                  Nat.le_of_add_le_add_left (by rw [← Nat.add_assoc]; exact h2)⟩
              simp only [hrg, hrg2, ↓reduceIte]
    -- Combine `hdet_ca`, `hswap`, `hblock`, `hbr`, and `qRes_swap`!
    have hC : CComplex.ofRat (qRes (zPolyScale c a) b) =
        CComplex.ofRat ((if (m * n) % 2 = 0 then (1 : Rat) else -1) *
          (zPolyLead b : Rat) ^ (m - k) * qRes b r) := by
      rw [hdet_ca, qRes_swap hr hb]
      have hS1_eq : detC (m + n) S1 = cSign ((m - k) * n) * detC (m + n) T1 := by
        rw [hswap]
        calc detC (m + n) S1
            = 1 * detC (m + n) S1 := (cc_one_mul _).symm
          _ = (cSign ((m - k) * n) * cSign ((m - k) * n)) * detC (m + n) S1 := by rw [cc_cSign_sq]
          _ = cSign ((m - k) * n) * (cSign ((m - k) * n) * detC (m + n) S1) := by ac_rfl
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
          rw [← Nat.add_mul, Nat.sub_add_cancel hkm_le]
        rw [← hadd, cSign_add]
        calc cSign ((m - k) * n) * cSign (k * n) * cSign (k * n)
            = cSign ((m - k) * n) * (cSign (k * n) * cSign (k * n)) := by ac_rfl
          _ = cSign ((m - k) * n) := by rw [cc_cSign_sq, cc_mul_one]
      rw [← hsign_eq]; ac_rfl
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
  have hv1 : 1 ≤ v.length := Nat.le_trans (by decide : 1 ≤ 2) hv2
  have hu1 : 1 ≤ u.length := Nat.le_trans hv1 huv
  have hnm : n ≤ m := Nat.sub_le_sub_right huv 1
  have hn_pos : 1 ≤ n := Nat.sub_pos_of_lt hv2
  have hdeq : u.length - v.length = d := by
    dsimp only [d, m, n]
    conv => lhs; rw [← Nat.sub_add_cancel hu1, ← Nat.sub_add_cancel hv1, Nat.add_sub_add_right]
  have hune : u ≠ [] := fun h => by rw [h, List.length_nil] at hu1; exact absurd hu1 (by decide)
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
    have h1 := zPolyScale_len_eq hdiv_ne hv' hv'ne; rw [hsc_v'] at h1; exact h1.symm
  have hh'_ne : h' ≠ 0 := by
    rcases hh' with ⟨_, rfl⟩ | ⟨_, h1⟩
    · exact hhne
    · intro h0; rw [h0, Rat.zero_mul] at h1
      exact (rat_pow_ne_zero hlb_ne _) h1.symm
  refine ⟨hlb_ne, hh'_ne, ?_⟩
  obtain ⟨_, _, _, q, hq⟩ := hpr
  rw [← hu, ← hv,
    show (if u.length < v.length then 0 else u.length - v.length + 1) = d + 1 by
      rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.not_lt.mpr huv), hdeq]]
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
    | succ t iht => rw [Nat.succ_add, Rat.pow_succ, Rat.pow_succ, iht]; ac_rfl
  have hpow_mul : ∀ (x : Rat) (a b : Nat), (x ^ a) ^ b = x ^ (a * b) := fun x a b => by
    induction b with
    | zero => simp [Rat.pow_zero]
    | succ t iht => rw [Rat.pow_succ, iht, ← hpow_add, Nat.mul_succ]
  have hpow_mul_base : ∀ (x y : Rat) (a : Nat), (x * y) ^ a = x ^ a * y ^ a := fun x y a => by
    induction a with
    | zero => simp [Rat.pow_zero]
    | succ t iht => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, iht]; ac_rfl
  rw [hpow_mul, hrv', hdiv_eq, hdeq, hpow_mul_base, hpow_mul] at hrem
  let sgn' : Rat := if (m * n) % 2 = 0 then sgn else -sgn
  have hsgn_rel : sgn * (if (m * n) % 2 = 0 then (1 : Rat) else -1) = sgn' := by
    dsimp only [sgn']; split
    · exact Rat.mul_one sgn
    · rw [Rat.mul_neg, Rat.mul_one]
  have hden1 : (zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1) ≠ 0 :=
    rat_mul_ne_zero (rat_pow_ne_zero hlb_ne _) (rat_pow_ne_zero hh'_ne _)
  have hden2 : g ^ n * h ^ (m - 1) ≠ 0 :=
    rat_mul_ne_zero (rat_pow_ne_zero hgne _) (rat_pow_ne_zero hhne _)
  have hkn_le : k ≤ n := Nat.sub_le_sub_right (Nat.le_of_lt hrlt) 1
  have hkm_le : k ≤ m := Nat.le_trans hkn_le hnm
  have hcross : sgn' * qRes v v' * (g ^ n * h ^ (m - 1)) =
      sgn * qRes u v * ((zPolyLead v : Rat) ^ k * h' ^ (n - 1)) := by
    by_cases hd0 : d = 0
    · have hh'eq : h' = h := by
        rcases hh' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · rw [hdeq, hd0] at h1; exact absurd h1 (by decide)
      have hmn : m = n := by
        have h1 := Nat.sub_add_cancel hnm; rw [show m - n = 0 from hd0, Nat.zero_add] at h1
        exact h1.symm
      have hu_len : u.length - 1 = n := hmn
      have hfac : (zPolyLead v : Rat) ^ n ≠ 0 := rat_pow_ne_zero hlb_ne _
      apply rat_mul_left_cancel hfac
      have hlcn : (zPolyLead v : Rat) ^ n =
          (zPolyLead v : Rat) ^ k * (zPolyLead v : Rat) ^ (n - k) := by
        rw [← hpow_add, Nat.add_sub_cancel' hkn_le]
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
            rw [← hsgn0]; ac_rfl
        _ = (zPolyLead v : Rat) ^ n *
              (sgn * qRes u v * ((zPolyLead v : Rat) ^ k * h ^ (n - 1))) := by
            rw [← hrem0]; ac_rfl
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hh'1 : h' * h ^ (d - 1) = (zPolyLead v : Rat) ^ d := by
        rcases hh' with ⟨h0, _⟩ | ⟨_, h1⟩
        · rw [hdeq] at h0; exact absurd h0 hd0
        · rwa [hdeq] at h1
      have hpow_h' : h' ^ (n - 1) * h ^ ((d - 1) * (n - 1)) =
          (zPolyLead v : Rat) ^ (d * (n - 1)) := by
        rw [← hpow_mul, ← hpow_mul_base, hh'1, hpow_mul]
      have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd1
      have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
      have hm_eq : d + n = m := Nat.sub_add_cancel hnm
      have hm1_eq : (d - 1) + n = m - 1 := by
        rw [← hm_eq, ← hd_eq, Nat.add_right_comm, Nat.add_sub_cancel]
        exact (Nat.add_sub_cancel (d - 1 + n) 1).symm
      have hexp_h : (d - 1) * (n - 1) + (m - 1) = d * n := by
        calc (d - 1) * (n - 1) + (m - 1)
            = (d - 1) * (n - 1) + ((d - 1) + n) := by rw [hm1_eq]
          _ = ((d - 1) * (n - 1) + (d - 1)) + n := (Nat.add_assoc _ _ _).symm
          _ = (d - 1) * ((n - 1) + 1) + n := by rw [Nat.mul_add, Nat.mul_one]
          _ = (d - 1) * n + 1 * n := by rw [hn_eq, Nat.one_mul]
          _ = ((d - 1) + 1) * n := (Nat.add_mul _ _ _).symm
          _ = d * n := by rw [hd_eq]
      have hexp_lc : d * (n - 1) + m = (d + 1) * n := by
        calc d * (n - 1) + m
            = d * (n - 1) + (d + n) := by rw [hm_eq]
          _ = (d * (n - 1) + d) + n := (Nat.add_assoc _ _ _).symm
          _ = d * ((n - 1) + 1) + 1 * n := by rw [Nat.mul_add, Nat.mul_one, Nat.one_mul]
          _ = d * n + 1 * n := by rw [hn_eq]
          _ = (d + 1) * n := (Nat.add_mul _ _ _).symm
      have hmul_h : h ^ (d * n) = h ^ ((d - 1) * (n - 1)) * h ^ (m - 1) := by
        rw [← hpow_add, hexp_h]
      have hmul_lc : (zPolyLead v : Rat) ^ ((d + 1) * n) =
          (zPolyLead v : Rat) ^ (d * (n - 1)) * (zPolyLead v : Rat) ^ k *
            (zPolyLead v : Rat) ^ (m - k) := by
        rw [← hpow_add, ← hpow_add, Nat.add_assoc, Nat.add_sub_of_le hkm_le, hexp_lc]
      have hfac : (zPolyLead v : Rat) ^ ((d + 1) * n) * h ^ ((d - 1) * (n - 1)) ≠ 0 :=
        rat_mul_ne_zero (rat_pow_ne_zero hlb_ne _) (rat_pow_ne_zero hhne _)
      apply rat_mul_right_cancel hfac
      calc sgn' * qRes v v' * (g ^ n * h ^ (m - 1)) *
              ((zPolyLead v : Rat) ^ ((d + 1) * n) * h ^ ((d - 1) * (n - 1)))
          = sgn * ((if (m * n) % 2 = 0 then (1 : Rat) else -1) * (zPolyLead v : Rat) ^ (m - k) *
              (g ^ n * h ^ (d * n) * qRes v v')) *
              ((zPolyLead v : Rat) ^ k * (zPolyLead v : Rat) ^ (d * (n - 1))) := by
            rw [← hsgn_rel, hmul_h, hmul_lc]; ac_rfl
        _ = sgn * ((zPolyLead v : Rat) ^ ((d + 1) * n) * qRes u v) *
              ((zPolyLead v : Rat) ^ k * (h' ^ (n - 1) * h ^ ((d - 1) * (n - 1)))) := by
            rw [← hrem, ← hpow_h']
        _ = sgn * qRes u v * ((zPolyLead v : Rat) ^ k * h' ^ (n - 1)) *
              ((zPolyLead v : Rat) ^ ((d + 1) * n) * h ^ ((d - 1) * (n - 1))) := by ac_rfl
  -- Convert `hcross` to division equality
  have hmul_den := rat_mul_ne_zero hden1 hden2
  apply rat_mul_right_cancel hmul_den
  have hv'k : v'.length - 1 = k := congrArg (· - 1) hv'len
  have h1 : sgn' * qRes v v' / ((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) *
      (((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) * (g ^ n * h ^ (m - 1))) =
      sgn' * qRes v v' * (g ^ n * h ^ (m - 1)) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel hden1]
  have h2 : sgn * qRes u v / (g ^ n * h ^ (m - 1)) *
      (((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) * (g ^ n * h ^ (m - 1))) =
      sgn * qRes u v * ((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) := by
    calc _ = (sgn * qRes u v / (g ^ n * h ^ (m - 1)) * (g ^ n * h ^ (m - 1))) *
            ((zPolyLead v : Rat) ^ (v'.length - 1) * h' ^ (n - 1)) := by ac_rfl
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
