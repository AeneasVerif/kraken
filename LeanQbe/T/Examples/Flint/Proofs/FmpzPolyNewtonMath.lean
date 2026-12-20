/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Companion Matrix & Pure-Integer Newton–Girard Math (`FmpzPolyNewtonMath.lean`)

Zero-Mathlib, `<= std3`, `0`-`sorry` proofs backing `fmpz_poly_power_sums_naive`,
`fmpz_poly_power_sums_to_poly`, `fmpz_poly_mulmod_monic`, `fmpz_poly_composed_pow_monic`,
and `fmpz_poly_composed_op_monic`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance : Std.Associative (α := CComplex) (· + ·) := ⟨CComplex.cAdd_assoc⟩
private local instance : Std.Commutative (α := CComplex) (· + ·) := ⟨CComplex.cAdd_comm⟩
private local instance : Std.Associative (α := CComplex) (· * ·) := ⟨CComplex.cMul_assoc⟩
private local instance : Std.Commutative (α := CComplex) (· * ·) := ⟨CComplex.cMul_comm⟩

@[expose] public section

/-- Matrix polynomial evaluation `∑_{j < d} g_j * M^j` (size `M.rows × M.rows`). -/
def evalMatPoly (M : FmpqMat) (g : FmpzPoly) (d : Nat) : FmpqMat :=
  FmpqMat.ofFn M.rows M.rows fun i l =>
    polyRatSum (fun j => (g.getD j 0 : Rat) * (qMatPow M j).get i l) d

end

public section

private theorem cc_add_assoc (a b c : CComplex) : a + b + c = a + (b + c) :=
  CComplex.cAdd_assoc a b c
private theorem cc_add_comm (a b : CComplex) : a + b = b + a := CComplex.cAdd_comm a b
private theorem cc_mul_assoc (a b c : CComplex) : a * b * c = a * (b * c) :=
  CComplex.cMul_assoc a b c
private theorem cc_sub_eq_add_neg (a b : CComplex) : a - b = a + -b :=
  CComplex.cSub_eq_cAdd_cNeg a b
private theorem cc_add_zero (z : CComplex) : z + 0 = z := CComplex.cAdd_zero z
private theorem cc_zero_add (z : CComplex) : 0 + z = z := CComplex.zero_cAdd z
private theorem cc_mul_one (z : CComplex) : z * 1 = z := CComplex.cMul_one z
private theorem cc_one_mul (z : CComplex) : 1 * z = z := CComplex.one_cMul z
private theorem cc_mul_zero (z : CComplex) : z * 0 = 0 := CComplex.cMul_zero z
private theorem cc_zero_mul (z : CComplex) : 0 * z = 0 := CComplex.zero_cMul z
private theorem cc_sub_zero (z : CComplex) : z - 0 = z := by
  change CComplex.cSub z CComplex.zero = z
  rw [CComplex.cSub_eq_cAdd_cNeg]
  exact CComplex.ext (by simp [CComplex.cAdd, CComplex.cNeg, CComplex.zero, CReal.neg_zero,
    CReal.add_zero]) (by simp [CComplex.cAdd, CComplex.cNeg, CComplex.zero, CReal.neg_zero,
    CReal.add_zero])
private theorem cc_zero_sub (z : CComplex) : 0 - z = -z := by
  change CComplex.cSub CComplex.zero z = CComplex.cNeg z
  rw [CComplex.cSub_eq_cAdd_cNeg, CComplex.zero_cAdd]
private theorem cc_neg_neg (z : CComplex) : -(-z) = z :=
  CComplex.ext (CReal.neg_neg z.1) (CReal.neg_neg z.2)
private theorem cc_neg_one_mul (z : CComplex) : (-1 : CComplex) * z = -z := by
  change CComplex.cMul (CComplex.cNeg CComplex.one) z = CComplex.cNeg z
  rw [CComplex.cNeg_cMul, CComplex.one_cMul]
private theorem cc_neg_one_mul_neg_one : (-1 : CComplex) * (-1) = 1 := by
  rw [cc_neg_one_mul, cc_neg_neg]
private theorem cc_mul_add (a b c : CComplex) : a * (b + c) = a * b + a * c :=
  CComplex.cMul_cAdd a b c

private theorem polyRatSum_shift (f : Nat → Rat) (n : Nat) :
    f 0 + polyRatSum (fun i => f (i + 1)) n = polyRatSum f (n + 1) := by
  induction n with
  | zero => simp only [polyRatSum, Rat.add_zero, Rat.zero_add]
  | succ t iht =>
    change f 0 + (polyRatSum (fun i => f (i + 1)) t + f (t + 1)) =
      polyRatSum f (t + 1) + f (t + 1)
    rw [← Rat.add_assoc, iht]

private theorem polyRatSum_rev (n : Nat) (f : Nat → Rat) :
    polyRatSum f n = polyRatSum (fun j => f (n - 1 - j)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ t iht =>
    simp only [polyRatSum, Nat.add_sub_cancel, Nat.sub_self]
    have h1 : polyRatSum (fun j => f (t - j)) t = polyRatSum (fun j => f (j + 1)) t := by
      rw [iht (fun j => f (j + 1))]
      apply polyRatSum_congr; intro j hj; congr 1
      have h1 : t - 1 - j + 1 = t - j := by
        have hjt : j + 1 ≤ t := hj
        have hj1 : j ≤ t - 1 := Nat.le_sub_of_add_le hjt
        have hpos : 0 < t - j := Nat.sub_pos_of_lt hj
        rw [Nat.sub_right_comm, Nat.sub_add_cancel hpos]
      exact h1.symm
    rw [h1, Rat.add_comm (polyRatSum (fun j => f (j + 1)) t) (f 0), polyRatSum_shift f t]; rfl

private theorem polyRatSum_pad (f : Nat → Rat) {a b : Nat} (hab : a ≤ b)
    (hz : ∀ x, a ≤ x → x < b → f x = 0) :
    polyRatSum f a = polyRatSum f b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ w ihw =>
    by_cases haw : a ≤ w
    · simp only [polyRatSum, hz w haw (Nat.lt_succ_self w), Rat.add_zero]
      exact ihw haw (fun x h1 h2 => hz x h1 (Nat.lt_succ_of_lt h2))
    · rw [Nat.le_antisymm hab (Nat.lt_of_not_ge haw)]

private theorem cSum_shift (f : Nat → CComplex) (k : Nat) :
    f 0 + cSum (fun j => f (j + 1)) k = cSum f (k + 1) := by
  induction k with
  | zero => simp only [cSum, cc_add_zero, cc_zero_add]
  | succ t iht =>
    change f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1)) = cSum f (t + 1) + f (t + 1)
    rw [← cc_add_assoc, iht]

private theorem qPolyNormalise_getD_nm (p : FmpqPoly) (i : Nat) :
    (qPolyNormalise p).getD i 0 = p.getD i 0 := by
  induction p generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hq : qPolyNormalise cs with
    | nil =>
      by_cases hc : c = 0
      · subst hc; simp only [↓reduceIte]
        cases i with
        | zero => rfl
        | succ j => have := ih j; rw [hq] at this; simpa using this
      · simp only [hc, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ j => have := ih j; rw [hq] at this; simpa using this
    | cons d ds =>
      cases i with
      | zero => rfl
      | succ j => have := ih j; rw [hq] at this; simpa using this

private theorem qPolyMulRaw_getD_nm (a b : FmpqPoly) (k : Nat) :
    (qPolyMulRaw a b).getD k 0 = polyRatSum (fun i => a.getD i 0 * b.getD (k - i) 0) (k + 1) := by
  induction a generalizing k with
  | nil =>
    simp only [qPolyMulRaw, List.getD_nil]
    symm; rw [polyRatSum_congr (g := fun _ => 0) (fun i _ => by simp), polyRatSum_zero]
  | cons x xs ih =>
    simp only [qPolyMulRaw]
    have hadd : ∀ u v : FmpqPoly, (qPolyAddRaw u v).getD k 0 = u.getD k 0 + v.getD k 0 := by
      intro u v; rw [← qPolyNormalise_getD_nm]; exact qPolyAdd_getD u v k
    rw [hadd]
    have hmap : ∀ (l : FmpqPoly) (m : Nat), (l.map (x * ·)).getD m 0 = x * l.getD m 0 := by
      intro l; induction l with
      | nil => intro m; simp
      | cons y ys ihy => intro m; cases m with | zero => simp | succ j => simpa using ihy j
    rw [hmap]
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, Nat.sub_zero, polyRatSum, Rat.add_zero, Rat.zero_add]
    | succ j =>
      simp only [List.getD_cons_succ, ih j]
      rw [← polyRatSum_shift (fun i => (x :: xs).getD i 0 * b.getD (j + 1 - i) 0) (j + 1)]
      congr 1; apply polyRatSum_congr; intro i _
      simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]

private theorem qMatPow_mul_right (C : FmpqMat) (hsq : C.rows = C.cols) (s : Nat) :
    ∀ i j, i < C.rows → j < C.rows →
      (qMatMul (qMatPow C s) C).get i j = (qMatPow C (s + 1)).get i j := by
  induction s with
  | zero =>
    intro i j hi hj
    have h1 : (qMatPow C 0).cols = C.rows := rfl
    have h2 : C.cols = (qMatOne C.rows).rows := hsq.symm
    rw [qMatMul_get h1 hi (hsq ▸ hj)]
    change polyRatSum (fun u => (qMatOne C.rows).get i u * C.get u j) C.rows =
      (qMatMul C (qMatOne C.rows)).get i j
    rw [qMatMul_get h2 hi hj, ← hsq]
    rw [polyRatSum_single (fun u => (qMatOne C.rows).get i u * C.get u j) (idx := i) hi
      (fun u hu hne => by
        dsimp only [qMatOne]; rw [qMatOfFn_get C.rows C.rows _ hi hu]; simp [Ne.symm hne])]
    rw [polyRatSum_single (fun u => C.get i u * (qMatOne C.rows).get u j) (idx := j) hj
      (fun u hu hne => by
        dsimp only [qMatOne]; rw [qMatOfFn_get C.rows C.rows _ hu hj]; simp [hne])]
    dsimp only [qMatOne]
    rw [qMatOfFn_get C.rows C.rows _ hi hi, qMatOfFn_get C.rows C.rows _ hj hj]; simp
  | succ u ihu =>
    intro i j hi hj
    have hdu := qMatPow_dims C hsq u
    have hdu1 := qMatPow_dims C hsq (u + 1)
    change (qMatMul (qMatMul C (qMatPow C u)) C).get i j = (qMatMul C (qMatPow C (u + 1))).get i j
    rw [qMatMul_assoc_get (by rw [hdu.1]; exact hsq.symm) (by rw [hdu.2]) hi (hsq ▸ hj)]
    have hmul_r : C.cols = (qMatMul (qMatPow C u) C).rows := by
      change C.cols = (qMatPow C u).rows; rw [hdu.1]; exact hsq.symm
    rw [qMatMul_get hmul_r hi (hsq ▸ hj),
      qMatMul_get (by rw [hdu1.1]; exact hsq.symm) hi (hdu1.2 ▸ hj), ← hsq]
    exact polyRatSum_congr fun r hr => by rw [ihu r j hr hj]

private theorem qMatPow_add_get (C : FmpqMat) (hsq : C.rows = C.cols) {d : Nat} (hrows : C.rows = d)
    (u v : Nat) (i j : Nat) (hi : i < d) (hj : j < d) :
    (qMatPow C (u + v)).get i j =
      polyRatSum (fun l => (qMatPow C u).get i l * (qMatPow C v).get l j) d := by
  induction u generalizing i with
  | zero =>
    rw [Nat.zero_add,
      polyRatSum_single (fun l => (qMatPow C 0).get i l * (qMatPow C v).get l j) (idx := i) hi
        (fun l hl hne => by
          dsimp only [qMatPow, qMatOne]; rw [hrows, qMatOfFn_get d d _ hi hl]
          simp [Ne.symm hne])]
    dsimp only [qMatPow, qMatOne]; rw [hrows, qMatOfFn_get d d _ hi hi]; simp
  | succ t iht =>
    have hdt := qMatPow_dims C hsq t
    have hdtv := qMatPow_dims C hsq (t + v)
    rw [Nat.succ_add]
    change (qMatMul C (qMatPow C (t + v))).get i j = _
    rw [qMatMul_get (by rw [hdtv.1]; exact hsq.symm) (hrows ▸ hi) (by rw [hdtv.2, hrows]; exact hj),
      ← hsq, hrows]
    have h1 : polyRatSum (fun r => C.get i r * (qMatPow C (t + v)).get r j) d =
        polyRatSum (fun r => polyRatSum (fun l =>
          C.get i r * (qMatPow C t).get r l * (qMatPow C v).get l j) d) d := by
      apply polyRatSum_congr; intro r hr
      rw [iht r hr, polyRatSum_mul_left]
      exact polyRatSum_congr fun l _ => (Rat.mul_assoc ..).symm
    rw [h1, polyRatSum_swap]
    apply polyRatSum_congr; intro l hl
    rw [← polyRatSum_mul_right]; congr 1
    change _ = (qMatMul C (qMatPow C t)).get i l
    rw [qMatMul_get (by rw [hdt.1]; exact hsq.symm) (hrows ▸ hi) (by rw [hdt.2, hrows]; exact hl),
      ← hsq, hrows]

private theorem ngLoop_get (trP : Nat → Rat) (n : Nat) :
    ∀ (rem r : Nat) (cs : List Rat),
      rem + r = n + 1 → cs.length = r →
      (∀ idx, idx < r →
        cs.getD idx 0 = (newtonGirardLoop trP rem r cs).getD (rem + idx) 0) ∧
      (1 ≤ rem →
        (newtonGirardLoop trP rem r cs).getD (rem - 1) 0 =
          -(polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) r) / (r : Rat)) := by
  intro rem; induction rem with
  | zero =>
    intro r cs _ _
    exact ⟨fun _ _ => by simp [newtonGirardLoop], fun h => nomatch h⟩
  | succ rem' ih =>
    intro r cs hsum hcs
    simp only [newtonGirardLoop]
    let ck := -polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) r / (r : Rat)
    have hsum' : rem' + (r + 1) = n + 1 := by
      rw [← Nat.add_assoc, Nat.add_right_comm rem' r 1]; exact hsum
    obtain ⟨h1, _⟩ := ih (r + 1) (ck :: cs) hsum' (by simp [hcs])
    refine ⟨fun idx hidx => ?_, fun _ => ?_⟩
    · have hstep := h1 (idx + 1) (Nat.succ_lt_succ hidx)
      rw [Nat.succ_add, ← Nat.add_succ]; exact hstep
    · have hstep := h1 0 (Nat.succ_pos r)
      rw [Nat.add_sub_cancel]; dsimp only [ck] at hstep; simpa using hstep.symm

private theorem ngLoop_split (trP : Nat → Rat) (n : Nat) (P : FmpqPoly)
    (hget : ∀ i, (newtonGirardLoop trP n 1 [1]).getD i 0 = P.getD i 0) :
    ∀ (s : Nat), s ≤ n →
      ∃ cs : List Rat, cs.length = s + 1 ∧
        newtonGirardLoop trP n 1 [1] = newtonGirardLoop trP (n - s) (s + 1) cs ∧
        (∀ j, j ≤ s → cs.getD j 0 = P.getD (n - s + j) 0) := by
  intro s; induction s with
  | zero =>
    intro _; refine ⟨[1], rfl, rfl, fun j hj => ?_⟩
    rw [Nat.le_zero.mp hj, Nat.sub_zero, Nat.add_zero]
    have h1 := (ngLoop_get trP n n 1 [1] rfl rfl).1 0 (Nat.succ_pos 0)
    rw [Nat.add_zero, hget] at h1; exact h1
  | succ u ihu =>
    intro hun
    obtain ⟨cs, hlen_cs, heq_cs, hget_cs⟩ := ihu (Nat.le_of_succ_le hun)
    have hrem_pos : n - u = (n - (u + 1)) + 1 := by
      rw [Nat.sub_add_eq]
      exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hun)).symm
    rw [hrem_pos, newtonGirardLoop] at heq_cs
    let ck := -polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) (u + 1) / ((u + 1 : Nat) : Rat)
    have hsum : n - (u + 1) + (u + 2) = n + 1 := by
      rw [show u + 2 = (u + 1) + 1 from rfl, ← Nat.add_assoc, Nat.sub_add_cancel hun]
    refine ⟨ck :: cs, by simp [hlen_cs], heq_cs, fun j hj => ?_⟩
    cases j with
    | zero =>
      have h1 := (ngLoop_get trP n (n - (u + 1)) (u + 2) (ck :: cs) hsum
        (by simp [hlen_cs])).1 0 (Nat.succ_pos _)
      rw [Nat.add_zero, ← heq_cs, hget] at h1
      simpa [Nat.add_zero] using h1
    | succ j' =>
      simp only [List.getD_cons_succ, hget_cs j' (Nat.le_of_succ_le_succ hj)]
      congr 1
      rw [hrem_pos, Nat.add_right_comm, Nat.add_assoc]

private theorem zPolyToQ_isMonic {p : FmpzPoly} (hmon : zPolyIsMonic p) (hlen : 2 ≤ p.length) :
    qPolyIsMonic (zPolyToQ p) := by
  have hnorm : qPolyIsNormal (zPolyToQ p) := by
    unfold qPolyIsNormal; rw [zPolyToQ_normalise, ← hmon.1]
  have hne : zPolyToQ p ≠ [] := by
    cases h : p with
    | nil => exact absurd h hmon.2.1
    | cons _ _ => simp [zPolyToQ]
  have hlead : qPolyLead (zPolyToQ p) = 1 := by
    unfold qPolyLead; rw [← hnorm, polyLastD_eq_getD _ 0 hne]
    dsimp only [zPolyToQ]; rw [List.length_map]
    have hlt : p.length - 1 < p.length :=
      Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hlen) (by decide)
    rw [list_getD_lt (by rw [List.length_map]; exact hlt), List.getElem_map,
      ← list_getD_lt hlt, ← zPolyLead_eq_getD hmon.1 hmon.2.1, hmon.2.2]
    rfl
  exact ⟨hnorm, hne, hlead⟩

/-! ## 3. Companion Matrix `charpoly`, Cayley–Hamilton, & Pure-Integer Newton–Girard -/

private theorem companionMat_det_aux (d : Nat) (hd : 1 ≤ d) (a : List Rat) (z : CComplex) :
    detC d (fun i j =>
      (if i = j then z else 0) -
      CComplex.ofRat (if i + 1 < d then (if j = i + 1 then 1 else 0) else -(a.getD j 0))) =
    z ^ d + cSum (fun j => CComplex.ofRat (a.getD j 0) * z ^ j) d := by
  induction d generalizing a with
  | zero => exact nomatch hd
  | succ m ih =>
    cases m with
    | zero =>
      simp only [detC, cSum, cSign, Nat.zero_mod, ↓reduceIte, Nat.lt_irrefl, CComplex.ofRat_neg]
      change 0 + 1 * (z - -(CComplex.ofRat (a.getD 0 0))) * 1 =
        (z * 1) + (0 + CComplex.ofRat (a.getD 0 0) * 1)
      rw [cc_zero_add, cc_zero_add, cc_one_mul, cc_mul_one, cc_mul_one, cc_mul_one,
        cc_sub_eq_add_neg, cc_neg_neg]
    | succ m' =>
      let n := m' + 1
      let A : Nat → Nat → CComplex := fun i j =>
        (if i = j then z else 0) -
        CComplex.ofRat (if i + 1 < n + 1 then (if j = i + 1 then 1 else 0) else -(a.getD j 0))
      have h01lt : 0 + 1 < n + 1 := Nat.succ_lt_succ (Nat.succ_pos m')
      have hrow0 : ∀ j, 2 ≤ j → j < n + 1 → A 0 j = 0 := fun j hj _ => by
        dsimp only [A]
        have h0j : (0 : Nat) ≠ j := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hj)
        have hj1 : j ≠ 0 + 1 := Nat.ne_of_gt hj
        simp only [h0j, h01lt, hj1, ↓reduceIte]
        exact cc_sub_zero 0
      have hA00 : A 0 0 = z := by
        dsimp only [A]; simp only [h01lt, ↓reduceIte, show (0 : Nat) ≠ 1 by decide]
        exact cc_sub_zero z
      have hA01 : A 0 1 = -1 := by
        dsimp only [A]; simp only [h01lt, ↓reduceIte, show (0 : Nat) ≠ 1 by decide]
        exact cc_zero_sub 1
      have hexpand : detC (n + 1) A = z * detC n (matMinor A 0 0) + detC n (matMinor A 0 1) := by
        simp only [detC]
        have hsplit : ∀ (f : Nat → CComplex) (k : Nat), 1 ≤ k →
            (∀ j, 2 ≤ j → j < k + 1 → f j = 0) → cSum f (k + 1) = f 0 + f 1 := by
          intro f k hk hf
          have h2 : cSum f (k + 1) = cSum f 2 := by
            induction k with
            | zero => exact nomatch hk
            | succ t iht =>
              cases t with
              | zero => rfl
              | succ t' =>
                change cSum f (t' + 2) + f (t' + 2) = cSum f 2
                rw [hf (t' + 2) (Nat.le_add_left 2 t') (Nat.lt_succ_self _), cc_add_zero]
                exact iht (Nat.succ_pos t') (fun j h1 h2 => hf j h1 (Nat.lt_succ_of_lt h2))
          rw [h2]; simp only [cSum, cc_zero_add]
        rw [hsplit _ n (Nat.succ_pos m') (fun j hj1 hj2 => by
          rw [hrow0 j hj1 hj2, cc_mul_zero, cc_zero_mul])]
        rw [hA00, hA01]
        have hc0 : cSign 0 = 1 := rfl
        have hc1 : cSign 1 = -1 := by unfold cSign; simp
        rw [hc0, hc1, cc_one_mul, cc_neg_one_mul_neg_one, cc_one_mul]
      have hM00 : detC n (matMinor A 0 0) =
          z ^ n + cSum (fun j => CComplex.ofRat ((a.drop 1).getD j 0) * z ^ j) n := by
        rw [← ih (Nat.succ_pos m') (a.drop 1)]
        apply detC_congr; intro i j hi hj
        dsimp only [matMinor, A]
        simp only [Nat.not_lt_zero, ↓reduceIte]
        by_cases h1 : i + 1 < n
        · have h1' : i + 1 < m' + 1 := h1
          have h2' : i + 1 + 1 < n + 1 := Nat.succ_lt_succ h1
          simp only [h1', h2', ↓reduceIte]
          by_cases he : i = j
          · subst he; simp
          · by_cases hji : j = i + 1
            · subst hji; simp
            · simp [he, hji]
        · have h1' : ¬ i + 1 < m' + 1 := h1
          have h2' : ¬ i + 1 + 1 < n + 1 := fun h => h1 (Nat.lt_of_succ_lt_succ h)
          simp only [h1', h2', ↓reduceIte]
          have hdrop : (a.drop 1).getD j 0 = a.getD (j + 1) 0 := by
            cases a with | nil => simp | cons _ _ => simp
          rw [hdrop]
          by_cases he : i = j
          · subst he; simp
          · simp [he]
      have hM01 : detC n (matMinor A 0 1) = CComplex.ofRat (a.getD 0 0) := by
        let B := matMinor A 0 1
        have hmv := detC_moveRowTo0 (n := n) (r := n - 1) (Nat.lt_succ_self m') B
        have hc_sq : cSign m' * cSign m' = 1 := by
          unfold cSign; split
          · exact cc_one_mul 1
          · exact cc_neg_one_mul_neg_one
        have hB_eq : detC n B = cSign m' * detC n (moveRowTo0 B m') := by
          change detC n B = cSign (n - 1) * detC n (moveRowTo0 B (n - 1))
          rw [hmv, ← cc_mul_assoc, show n - 1 = m' from rfl, hc_sq, cc_one_mul]
        rw [hB_eq, show n = m' + 1 from rfl, detC_col0_single]
        · have h00 : moveRowTo0 B m' 0 0 = CComplex.ofRat (a.getD 0 0) := by
            dsimp only [moveRowTo0, B, matMinor, A, n]
            simp only [Nat.not_lt_zero, show (0 : Nat) < 1 by decide, ↓reduceIte,
              Nat.succ_ne_zero, Nat.lt_irrefl, CComplex.ofRat_neg]
            change 0 - -(CComplex.ofRat (a.getD 0 0)) = _
            rw [cc_zero_sub, cc_neg_neg]
          have htri : detC m' (matMinor (moveRowTo0 B m') 0 0) = cSign m' := by
            apply detC_lower_tri_neg1
            · intro i hi
              dsimp only [matMinor, moveRowTo0, B, A, n]
              have hne : i + 1 ≠ i + 1 + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
              have hlt : i + 1 + 1 < m' + 1 + 1 := Nat.succ_lt_succ (Nat.succ_lt_succ hi)
              simp only [Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero,
                Nat.succ_le_of_lt hi, Nat.add_sub_cancel, Nat.not_lt_of_ge (Nat.succ_pos i),
                hne, hlt]
              exact cc_zero_sub 1
            · intro i j hi hj hij
              dsimp only [matMinor, moveRowTo0, B, A, n]
              have hlt : i + 1 + 1 < m' + 1 + 1 := Nat.succ_lt_succ (Nat.succ_lt_succ hi)
              have hne1 : i + 1 ≠ j + 1 + 1 :=
                Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.succ_lt_succ hij))
              have hne2 : j + 1 + 1 ≠ i + 1 + 1 :=
                Nat.ne_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ hij))
              simp only [Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero,
                Nat.succ_le_of_lt hi, Nat.add_sub_cancel, Nat.not_lt_of_ge (Nat.succ_pos j),
                hne1, hlt, hne2]
              exact cc_sub_zero 0
          rw [h00, htri, show cSign m' * (CComplex.ofRat (a.getD 0 0) * cSign m') =
            (cSign m' * cSign m') * CComplex.ofRat (a.getD 0 0) by ac_rfl, hc_sq, cc_one_mul]
        · intro i hi1 hi2
          dsimp only [moveRowTo0, B, matMinor, A, n]
          have him : i - 1 + 1 = i := Nat.sub_add_cancel hi1
          have hlt : i - 1 + 1 + 1 < m' + 1 + 1 := by
            rw [him]; exact Nat.succ_lt_succ hi2
          have hne0 : i - 1 + 1 ≠ 0 := by rw [him]; exact Nat.ne_of_gt hi1
          have hne1 : (0 : Nat) ≠ i - 1 + 1 + 1 := Nat.ne_of_lt (Nat.succ_pos _)
          simp only [Nat.ne_of_gt hi1, Nat.le_of_lt_succ hi2, Nat.not_lt_zero,
            show (0 : Nat) < 1 by decide, ↓reduceIte, hlt, hne0, hne1]
          exact cc_sub_zero 0
      rw [hexpand, hM00, hM01]
      have hshift : CComplex.ofRat (a.getD 0 0) +
          z * cSum (fun j => CComplex.ofRat ((a.drop 1).getD j 0) * z ^ j) n =
          cSum (fun j => CComplex.ofRat (a.getD j 0) * z ^ j) (n + 1) := by
        rw [cSum_mul_left, ← cSum_shift (fun j => CComplex.ofRat (a.getD j 0) * z ^ j) n]
        congr 1
        · exact (cc_mul_one _).symm
        · apply cSum_congr; intro j _
          have hdrop : (a.drop 1).getD j 0 = a.getD (j + 1) 0 := by
            cases a with | nil => simp | cons _ _ => simp
          rw [hdrop]; change z * (CComplex.ofRat (a.getD (j + 1) 0) * z ^ j) =
            CComplex.ofRat (a.getD (j + 1) 0) * (z * z ^ j)
          ac_rfl
      change z * (z ^ n + cSum (fun j => CComplex.ofRat ((a.drop 1).getD j 0) * z ^ j) n) +
        CComplex.ofRat (a.getD 0 0) = (z * z ^ n) + _
      rw [cc_mul_add, ← hshift]; ac_rfl

/-- **Companion Matrix Characteristic Polynomial (`companionMat_charpoly`):**
For any monic `A ∈ Q[x]` of degree `d ≥ 1`, `charpoly (companionMat A) = A`! -/
public theorem companionMat_charpoly {A : FmpqPoly} (hmon : qPolyIsMonic A) (hlen : 2 ≤ A.length) :
    charpoly (companionMat A) = A := by
  rw [charpoly_eq_charPolyDet (M := companionMat A) rfl]
  have hnorm_l : qPolyIsNormal (charPolyDet (companionMat A)) := by
    unfold qPolyIsNormal charPolyDet
    exact (qPolyNormalise_eq_of_getD (qPolyNormalise_getD_nm _)).symm
  have h1 := qPoly_normalise_eq_of_eval_complex (p := charPolyDet (companionMat A)) (q := A)
    fun z => by
      rw [charPolyDet_evalC]
      let d := A.length - 1
      have hd1 : 1 ≤ d := Nat.le_sub_of_add_le hlen
      have hlenEq : A.length = d + 1 := (Nat.sub_add_cancel (Nat.le_of_succ_le hlen)).symm
      have hcon : detC (companionMat A).rows (fun i j =>
          (if i = j then z else 0) - CComplex.ofRat ((companionMat A).get i j)) =
          detC d (fun i j => (if i = j then z else 0) -
            CComplex.ofRat (if i + 1 < d then (if j = i + 1 then 1 else 0)
              else -(A.getD j 0))) := by
        apply detC_congr; intro i j hi hj
        unfold companionMat; rw [qMatOfFn_get d d _ hi hj]
      rw [hcon, companionMat_det_aux d hd1 A z]
      have hlead : A.getD d 0 = 1 := by
        have hl := hmon.2.2; unfold qPolyLead at hl; rw [← hmon.1] at hl
        rw [polyLastD_eq_getD A 0 hmon.2.1] at hl; exact hl
      have hexp : ∀ p : FmpqPoly,
          evalQPolyComplex p z = cSum (fun j => CComplex.ofRat (p.getD j 0) * z ^ j) p.length := by
        intro p; induction p with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.length_cons]
          change CComplex.ofRat c + z * evalQPolyComplex cs z = _
          rw [ih, cSum_mul_left,
            ← cSum_shift (fun j => CComplex.ofRat ((c :: cs).getD j 0) * z ^ j) cs.length]
          congr 1
          · exact (cc_mul_one _).symm
          · apply cSum_congr; intro j _
            simp only [List.getD_cons_succ]
            change z * (CComplex.ofRat (cs.getD j 0) * z ^ j) =
              CComplex.ofRat (cs.getD j 0) * (z * z ^ j)
            ac_rfl
      rw [hexp A, hlenEq]; simp only [cSum, hlead]
      change z ^ d + _ = _ + 1 * z ^ d
      rw [cc_one_mul, cc_add_comm]
  rw [← hnorm_l, ← hmon.1] at h1; exact h1

/-- **Companion Matrix Cayley–Hamilton Theorem (`companionMat_cayley_hamilton`):**
For any `A : FmpqPoly` with `d = A.length - 1 ≥ 1`, `C = companionMat A` satisfies
`C^d + ∑_{r < d} A_r * C^r = 0` entrywise! -/
public theorem companionMat_cayley_hamilton {A : FmpqPoly} (hlen : 2 ≤ A.length) :
    let d := A.length - 1
    let C := companionMat A
    ∀ i j, i < d → j < d →
      (qMatPow C d).get i j +
        polyRatSum (fun r => A.getD r 0 * (qMatPow C r).get i j) d = 0 := by
  intro d C
  have hsq : C.rows = C.cols := rfl
  have hrows : C.rows = d := rfl
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlen
  have hrow_shift : ∀ (M : FmpqMat) (i j : Nat),
      M.rows = d → M.cols = d → i + 1 < d → j < d →
      (qMatMul C M).get i j = M.get (i + 1) j := by
    intro M i j hmr hmc hi hj
    have hi_lt : i < d := Nat.lt_of_succ_lt hi
    rw [qMatMul_get (by rw [hmr]; rfl) hi_lt (by rw [hmc]; exact hj), ← hsq, hrows]
    rw [polyRatSum_single (fun k => C.get i k * M.get k j) (idx := i + 1) hi]
    · dsimp only [C, companionMat]
      rw [qMatOfFn_get d d _ hi_lt hi]
      simp [show i + 1 < A.length - 1 from hi]
    · intro k hk hne
      dsimp only [C, companionMat]
      rw [qMatOfFn_get d d _ hi_lt hk]
      simp [show i + 1 < A.length - 1 from hi, hne]
  have hpow_row0 : ∀ k, k < d → ∀ j, j < d →
      (qMatPow C k).get 0 j = if j = k then 1 else 0 := by
    intro k; induction k with
    | zero =>
      intro _ j hj; dsimp only [qMatPow, qMatOne]
      rw [qMatOfFn_get C.rows C.rows _ hd_pos hj]
      by_cases h : j = 0 <;> simp [h, eq_comm]
    | succ t iht =>
      intro ht j hj
      have ht_lt : t < d := Nat.lt_of_succ_lt ht
      have hd := qMatPow_dims C hsq t
      have hcomm := qMatPow_mul_right C hsq t 0 j hd_pos hj
      rw [← hcomm, qMatMul_get (by rw [hd.2]) (by rw [hd.1]; exact hd_pos) hj, hd.2, hrows]
      rw [polyRatSum_single (fun u => (qMatPow C t).get 0 u * C.get u j) (idx := t) ht_lt
        (fun u hu hne => by rw [iht ht_lt u hu]; simp [hne])]
      rw [iht ht_lt t ht_lt]; simp only [↓reduceIte, Rat.one_mul]
      dsimp only [C, companionMat]; rw [qMatOfFn_get d d _ ht_lt hj]
      simp [show t + 1 < A.length - 1 from ht]
  have hpow_d0 : ∀ j, j < d → (qMatPow C d).get 0 j = -(A.getD j 0) := by
    intro j hj
    cases hd_c : d with
    | zero => exact absurd (hd_c ▸ hd_pos) (Nat.lt_irrefl 0)
    | succ d' =>
      have hj' : j < d' + 1 := hd_c ▸ hj
      have hd'lt : d' < d := by rw [hd_c]; exact Nat.lt_succ_self d'
      have hd1 := qMatPow_dims C hsq d'
      have hcomm := qMatPow_mul_right C hsq d' 0 j hd_pos (by rw [hrows, hd_c]; exact hj')
      rw [← hcomm, qMatMul_get (by rw [hd1.2]) (by rw [hd1.1]; exact hd_pos)
        (by rw [← hsq, hrows, hd_c]; exact hj'), hd1.2, hrows, hd_c]
      rw [polyRatSum_single (fun u => (qMatPow C d').get 0 u * C.get u j) (idx := d')
        (Nat.lt_succ_self d') (fun u hu hne => by
          rw [hpow_row0 d' hd'lt u (by rw [hd_c]; exact hu)]; simp [hne])]
      rw [hpow_row0 d' hd'lt d' hd'lt]
      simp only [↓reduceIte, Rat.one_mul]
      dsimp only [C, companionMat]
      rw [qMatOfFn_get (A.length - 1) (A.length - 1) _ hd'lt hj]
      simp [show ¬ d' + 1 < A.length - 1 by change ¬ d' + 1 < d; rw [hd_c]; exact Nat.lt_irrefl _]
  have hrow_i : ∀ i, i < d → ∀ k j, j < d →
      (qMatPow C k).get i j = (qMatPow C (k + i)).get 0 j := by
    intro i; induction i with
    | zero => intro _ k j _; rfl
    | succ i' ihi =>
      intro hi k j hj
      have hdk := qMatPow_dims C hsq k
      have h1 := hrow_shift (qMatPow C k) i' j hdk.1 hdk.2 hi hj
      change (qMatPow C (k + 1)).get i' j = (qMatPow C k).get (i' + 1) j at h1
      rw [← h1, ihi (Nat.lt_of_succ_lt hi) (k + 1) j hj, Nat.add_right_comm k 1 i', Nat.add_assoc]
  have hch0 : ∀ j, j < d →
      (qMatPow C d).get 0 j + polyRatSum (fun r => A.getD r 0 * (qMatPow C r).get 0 j) d = 0 := by
    intro j hj
    rw [hpow_d0 j hj,
      polyRatSum_single (fun r => A.getD r 0 * (qMatPow C r).get 0 j) (idx := j) hj
        (fun r hr hne => by rw [hpow_row0 r hr j hj]; simp [Ne.symm hne])]
    rw [hpow_row0 j hj j hj]; simp only [↓reduceIte, Rat.mul_one, Rat.neg_add_cancel]
  have hcht : ∀ t j, j < d →
      (qMatPow C (d + t)).get 0 j +
        polyRatSum (fun r => A.getD r 0 * (qMatPow C (r + t)).get 0 j) d = 0 := by
    intro t; induction t with
    | zero => exact hch0
    | succ u ihu =>
      intro j hj
      have hmul_r : ∀ (k : Nat), (qMatPow C (k + (u + 1))).get 0 j =
          polyRatSum (fun l => (qMatPow C (k + u)).get 0 l * C.get l j) d := by
        intro k
        have hdk := qMatPow_dims C hsq (k + u)
        have hcomm := qMatPow_mul_right C hsq (k + u) 0 j hd_pos hj
        rw [← Nat.add_assoc k u 1, ← hcomm,
          qMatMul_get (by rw [hdk.2]) (by rw [hdk.1]; exact hd_pos) hj, hdk.2, hrows]
      rw [hmul_r d]
      have hcon : polyRatSum (fun r => A.getD r 0 * (qMatPow C (r + (u + 1))).get 0 j) d =
          polyRatSum (fun l =>
            polyRatSum (fun r => A.getD r 0 * (qMatPow C (r + u)).get 0 l) d * C.get l j) d := by
        have h1 : polyRatSum (fun r => A.getD r 0 * (qMatPow C (r + (u + 1))).get 0 j) d =
            polyRatSum (fun r => polyRatSum (fun l =>
              A.getD r 0 * (qMatPow C (r + u)).get 0 l * C.get l j) d) d := by
          apply polyRatSum_congr; intro r _
          rw [hmul_r r, polyRatSum_mul_left]
          exact polyRatSum_congr fun l _ => (Rat.mul_assoc ..).symm
        rw [h1, polyRatSum_swap]
        apply polyRatSum_congr; intro l _; rw [polyRatSum_mul_right]
      rw [hcon, ← polyRatSum_add]
      rw [polyRatSum_congr (g := fun _ => 0) (fun l hl => by
        rw [← Rat.add_mul, ihu l hl, Rat.zero_mul]), polyRatSum_zero]
  intro i j hi hj
  rw [hrow_i i hi d j hj]
  have hcon : polyRatSum (fun r => A.getD r 0 * (qMatPow C r).get i j) d =
      polyRatSum (fun r => A.getD r 0 * (qMatPow C (r + i)).get 0 j) d :=
    polyRatSum_congr fun r _ => by rw [hrow_i i hi r j hj]
  rw [hcon]; exact hcht i j hj

/-- **Pure-Integer Power Sums Equal Companion-Matrix Traces (`zPolyPowerSum_eq_companionTrace`):**
For any monic integer polynomial `p` of degree `d ≥ 1`, `(zPolyPowerSum p k : Rat) = tr(C_p^k)`! -/
public theorem zPolyPowerSum_eq_companionTrace {p : FmpzPoly} (hmon : zPolyIsMonic p)
    (hlen : 2 ≤ p.length) :
    ∀ k : Nat, (zPolyPowerSum p k : Rat) = qMatTrace (qMatPow (companionMat (zPolyToQ p)) k) := by
  let A := zPolyToQ p
  let d := p.length - 1
  let C := companionMat A
  have hAlen : A.length = p.length := List.length_map _
  have hAmon : qPolyIsMonic A := zPolyToQ_isMonic hmon hlen
  have hng := newtonGirard_eq_charpoly (M := C) rfl
  rw [companionMat_charpoly hAmon (by rw [hAlen]; exact hlen)] at hng
  have hCrows : C.rows = d := by
    change (zPolyToQ p).length - 1 = p.length - 1
    dsimp only [zPolyToQ]; rw [List.length_map]
  have hng_coeff : ∀ k, 1 ≤ k → k ≤ d →
      let trP := fun r => qMatTrace (qMatPow C r)
      ((k : Nat) : Rat) * A.getD (d - k) 0 +
        polyRatSum (fun j => A.getD (d - (j + 1)) 0 * trP (k - 1 - j)) (k - 1) + trP k = 0 := by
    let trP := fun r => qMatTrace (qMatPow C r)
    intro k hk1 hkd
    have hget_ng : ∀ i, (newtonGirardLoop trP d 1 [1]).getD i 0 = A.getD i 0 := fun i => by
      have hng' := hng
      unfold newtonGirardPoly at hng'; rw [hCrows] at hng'
      rw [← qPolyNormalise_getD_nm]; exact congrArg (fun q => q.getD i 0) hng'
    have hkm1_le : k - 1 ≤ d := Nat.le_trans (Nat.sub_le k 1) hkd
    have hkm1_add : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    obtain ⟨cs, hlen_cs, heq_cs, hget_cs⟩ := ngLoop_split trP d A hget_ng (k - 1) hkm1_le
    rw [hkm1_add] at heq_cs hlen_cs
    have hsum_dk : d - (k - 1) + k = d + 1 := by
      conv => lhs; arg 2; rw [← hkm1_add]
      rw [← Nat.add_assoc, Nat.sub_add_cancel hkm1_le]
    have hrem_pos : 1 ≤ d - (k - 1) :=
      Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hk1 (by decide)) hkd)
    have hstep := (ngLoop_get trP d (d - (k - 1)) k cs hsum_dk hlen_cs).2 hrem_pos
    have hsub_eq : d - (k - 1) - 1 = d - k := by
      rw [Nat.sub_sub, hkm1_add]
    rw [hsub_eq, ← heq_cs, hget_ng] at hstep
    have hk_ne : ((k : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hk1)
    have hmul_k := congrArg (fun x => x * ((k : Nat) : Rat)) hstep
    rw [Rat.div_mul_cancel hk_ne] at hmul_k
    have hsum_split : polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) k =
        polyRatSum (fun j => A.getD (d - (j + 1)) 0 * trP (k - 1 - j)) (k - 1) + trP k := by
      conv => lhs; rw [← hkm1_add]
      simp only [polyRatSum]
      have hlast : cs.getD (k - 1) 0 = 1 := by
        rw [hget_cs (k - 1) (Nat.le_refl _), Nat.sub_add_cancel hkm1_le]
        have hl := hAmon.2.2; unfold qPolyLead at hl
        rw [← hAmon.1, polyLastD_eq_getD A 0 hAmon.2.1] at hl
        rwa [hAlen] at hl
      rw [hlast, Rat.one_mul, hkm1_add]
      congr 1
      rw [polyRatSum_rev (k - 1)]
      apply polyRatSum_congr; intro j hj
      have hj1 : k - 1 - 1 - j ≤ k - 1 := Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
      rw [hget_cs (k - 1 - 1 - j) hj1]
      congr 1
      · congr 1
        have h1 : k - 1 - 1 - j = k - 1 - (j + 1) := by rw [Nat.sub_sub, Nat.add_comm 1 j]
        have hjle : j + 1 ≤ k - 1 := hj
        rw [h1]
        have h2 : d - (k - 1) + (k - 1 - (j + 1)) + (j + 1) = d := by
          rw [Nat.add_assoc, Nat.sub_add_cancel hjle, Nat.sub_add_cancel hkm1_le]
        exact Nat.eq_sub_of_add_eq h2
      · congr 1
        have hj1_le : j + 1 ≤ k - 1 := hj
        rw [Nat.sub_right_comm (k - 1) 1 j, Nat.sub_add_cancel (Nat.sub_pos_of_lt hj)]
    rw [hsum_split] at hmul_k
    dsimp only
    rw [Rat.mul_comm ((k : Nat) : Rat), hmul_k, Rat.add_assoc, Rat.neg_add_cancel]
  intro k
  induction k using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      rw [zPolyPowerSum_zero]
      unfold qMatPow qMatTrace qMatOne
      change ((d : Nat) : Rat) = _
      rw [hCrows]
      change ((d : Nat) : Rat) =
        polyRatSum (fun i => (FmpqMat.ofFn d d fun i j => if i = j then 1 else 0).get i i) d
      rw [polyRatSum_congr (g := fun _ => (1 : Rat)) (fun i hi => by
        rw [qMatOfFn_get d d _ hi hi]; simp), polyRatSum_const, Rat.mul_one]
    | succ m' =>
      have hps_step : (zPolyPowerSum p (m' + 1) : Rat) =
          -(polyRatSum (fun j =>
              ((p.getD (d - (j + 1)) 0 * zPolyPowerSum p (m' - j) : Int) : Rat)) (min m' d) +
            if m' + 1 ≤ d then ((m' + 1 : Nat) : Rat) * (p.getD (d - (m' + 1)) 0 : Rat)
            else 0) := by
        rw [zPolyPowerSum_succ]; dsimp only
        rw [show ∀ x : Int, x.neg = -x from fun _ => rfl, Rat.intCast_neg, Rat.intCast_add,
          intSum_cast_rat]
        split
        · rw [Rat.intCast_mul, Rat.intCast_natCast]
        · rfl
      rw [hps_step]
      have hAget : ∀ i, A.getD i 0 = (p.getD i 0 : Rat) := fun i => by
        dsimp only [A, zPolyToQ]
        by_cases hi : i < p.length
        · rw [list_getD_lt (by simp [hi]), List.getElem_map, list_getD_lt hi]
        · have hge := Nat.le_of_not_lt hi
          rw [list_getD_eq_zero_of_le (by rw [List.length_map]; exact hge),
            list_getD_eq_zero_of_le hge]; rfl
      by_cases hle : m' + 1 ≤ d
      · have hmin : min m' d = m' := Nat.min_eq_left (Nat.le_of_succ_le hle)
        simp only [hle, ↓reduceIte, hmin]
        have hng_m := hng_coeff (m' + 1) (Nat.succ_pos m') hle
        dsimp only at hng_m
        simp only [Nat.add_sub_cancel] at hng_m
        have hsum_eq : polyRatSum (fun j =>
            ((p.getD (d - (j + 1)) 0 * zPolyPowerSum p (m' - j) : Int) : Rat)) m' =
            polyRatSum (fun j => A.getD (d - (j + 1)) 0 * qMatTrace (qMatPow C (m' - j))) m' := by
          apply polyRatSum_congr; intro j _
          rw [Rat.intCast_mul, hAget, ih (m' - j) (Nat.lt_succ_of_le (Nat.sub_le m' j))]
        rw [hsum_eq, ← hAget]
        have h1 := congrArg (· + -(qMatTrace (qMatPow C (m' + 1)))) hng_m
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.zero_add] at h1
        have h2 := congrArg Neg.neg h1
        rw [Rat.neg_neg, Rat.add_comm] at h2
        exact h2
      · have hdle : d ≤ m' := Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)
        have hmin : min m' d = d := Nat.min_eq_right hdle
        simp only [hle, ↓reduceIte, hmin, Rat.add_zero]
        let s := m' + 1 - d
        have hsd : s + d = m' + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hdle)
        have hch := companionMat_cayley_hamilton (A := A) (by rw [hAlen]; exact hlen)
        dsimp only at hch
        have htr_ch : qMatTrace (qMatPow C (m' + 1)) +
            polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d = 0 := by
          have hsum_tr : qMatTrace (qMatPow C (m' + 1)) +
              polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d =
              polyRatSum (fun i => polyRatSum (fun l =>
                (qMatPow C s).get i l *
                  ((qMatPow C d).get l i +
                    polyRatSum (fun r => A.getD r 0 * (qMatPow C r).get l i) d)) d) d := by
            have hL1 : qMatTrace (qMatPow C (m' + 1)) =
                polyRatSum (fun i => polyRatSum (fun l =>
                  (qMatPow C s).get i l * (qMatPow C d).get l i) d) d := by
              unfold qMatTrace; rw [(qMatPow_dims C rfl (m' + 1)).1, hCrows]
              apply polyRatSum_congr; intro i hi
              rw [← hsd]; exact qMatPow_add_get C rfl hCrows s d i i hi hi
            have hL2 : polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d =
                polyRatSum (fun i => polyRatSum (fun l => (qMatPow C s).get i l *
                  polyRatSum (fun r => A.getD r 0 * (qMatPow C r).get l i) d) d) d := by
              have h1 : polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d =
                  polyRatSum (fun r => polyRatSum (fun i => polyRatSum (fun l =>
                    A.getD r 0 * ((qMatPow C s).get i l * (qMatPow C r).get l i)) d) d) d := by
                apply polyRatSum_congr; intro r _
                unfold qMatTrace; rw [(qMatPow_dims C rfl (r + s)).1, hCrows, polyRatSum_mul_left]
                apply polyRatSum_congr; intro i hi
                rw [Nat.add_comm r s, qMatPow_add_get C rfl hCrows s r i i hi hi,
                  polyRatSum_mul_left]
              rw [h1, polyRatSum_swap]
              apply polyRatSum_congr; intro i _
              rw [polyRatSum_swap]
              apply polyRatSum_congr; intro l _
              rw [polyRatSum_mul_left]
              exact polyRatSum_congr fun r _ => by ac_rfl
            rw [hL1, hL2, ← polyRatSum_add]
            apply polyRatSum_congr; intro i _; rw [← polyRatSum_add]
            exact polyRatSum_congr fun l _ => (Rat.mul_add ..).symm
          rw [hsum_tr, polyRatSum_congr (g := fun _ => 0) (fun i hi => by
            rw [polyRatSum_congr (g := fun _ => 0) (fun l hl => by
              have := hch l i (by rw [hAlen]; exact hl) (by rw [hAlen]; exact hi)
              rw [show A.length - 1 = d by rw [hAlen]] at this; rw [this, Rat.mul_zero]),
              polyRatSum_zero]), polyRatSum_zero]
        have hsum_eq : polyRatSum (fun j =>
            ((p.getD (d - (j + 1)) 0 * zPolyPowerSum p (m' - j) : Int) : Rat)) d =
            polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d := by
          rw [polyRatSum_rev d (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s)))]
          apply polyRatSum_congr; intro j hj
          rw [Rat.intCast_mul, ih (m' - j) (Nat.lt_succ_of_le (Nat.sub_le m' j)), hAget]
          congr 1
          · congr 2; dsimp only [d]; rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm 1 j, Nat.sub_sub]
          · congr 2
            have h1 : d - 1 - j = d - (j + 1) := by rw [Nat.sub_sub, Nat.add_comm 1 j]
            rw [h1]
            have h2 : d - (j + 1) + s + j = m' := by
              rw [Nat.add_right_comm (d - (j + 1)) s j]
              have hj1 : j + 1 ≤ d := hj
              have hdj : d - (j + 1) + j + 1 = d := by
                rw [Nat.add_assoc, Nat.sub_add_cancel hj1]
              have h3 : (d - (j + 1) + j + s) + 1 = m' + 1 := by
                rw [Nat.add_right_comm _ s 1, hdj, Nat.add_comm d s, hsd]
              exact Nat.succ.inj h3
            exact (Nat.eq_sub_of_add_eq h2).symm
        rw [hsum_eq]
        have h1 := congrArg (· + -(qMatTrace (qMatPow C (m' + 1)))) htr_ch
        rw [Rat.add_comm (qMatTrace _), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
          Rat.zero_add] at h1
        have h2 := congrArg Neg.neg h1
        rwa [Rat.neg_neg] at h2

/-! ## 4. Integer-Matrix `charpoly` Integrality & Pure-Integer Composed Ops -/

private theorem poly_int_of_rat_add {a b : FmpqPoly}
    (ha : ∀ i, ∃ z : Int, a.getD i 0 = (z : Rat))
    (hb : ∀ i, ∃ z : Int, b.getD i 0 = (z : Rat)) :
    ∀ i, ∃ z : Int, (qPolyAdd a b).getD i 0 = (z : Rat) := by
  intro i; rw [qPolyAdd_getD]
  obtain ⟨za, hza⟩ := ha i; obtain ⟨zb, hzb⟩ := hb i
  exact ⟨za + zb, by rw [hza, hzb, Rat.intCast_add]⟩

private theorem poly_int_of_rat_mul {a b : FmpqPoly}
    (ha : ∀ i, ∃ z : Int, a.getD i 0 = (z : Rat))
    (hb : ∀ i, ∃ z : Int, b.getD i 0 = (z : Rat)) :
    ∀ i, ∃ z : Int, (qPolyMul a b).getD i 0 = (z : Rat) := by
  intro k; unfold qPolyMul; rw [qPolyNormalise_getD_nm, qPolyMulRaw_getD_nm]
  suffices ∀ n, ∃ z : Int, polyRatSum (fun i => a.getD i 0 * b.getD (k - i) 0) n = (z : Rat) from
    this (k + 1)
  intro n; induction n with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨z1, hz1⟩ := ih; obtain ⟨za, hza⟩ := ha m; obtain ⟨zb, hzb⟩ := hb (k - m)
    exact ⟨z1 + za * zb, by simp only [polyRatSum, hz1, hza, hzb, Rat.intCast_add, Rat.intCast_mul]⟩

private theorem poly_int_of_pSum {f : Nat → FmpqPoly} {n : Nat}
    (hf : ∀ k, k < n → ∀ i, ∃ z : Int, (f k).getD i 0 = (z : Rat)) :
    ∀ i, ∃ z : Int, (pSum f n).getD i 0 = (z : Rat) := by
  induction n with
  | zero => intro i; exact ⟨0, rfl⟩
  | succ m ih =>
    intro i; simp only [pSum]
    exact poly_int_of_rat_add (ih fun k hk => hf k (Nat.lt_succ_of_lt hk))
      (hf m (Nat.lt_succ_self m)) i

private theorem detPoly_isInt {n : Nat} {A : Nat → Nat → FmpqPoly}
    (h : ∀ i j, i < n → j < n → ∀ k, ∃ z : Int, (A i j).getD k 0 = (z : Rat)) :
    ∀ k, ∃ z : Int, (detPoly n A).getD k 0 = (z : Rat) := by
  induction n generalizing A with
  | zero =>
    intro k; cases k with | zero => exact ⟨1, rfl⟩ | succ _ => exact ⟨0, rfl⟩
  | succ m ih =>
    simp only [detPoly]
    apply poly_int_of_pSum; intro j hj k
    rw [qPolyScale_getD]
    have hmul : ∃ zm : Int, (qPolyMul (A 0 j) (detPoly m (matMinor A 0 j))).getD k 0 = (zm : Rat) :=
      poly_int_of_rat_mul (h 0 j (Nat.succ_pos m) hj) (ih fun i j' hi hj' => by
        unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
        apply h (i + 1) _ (Nat.succ_lt_succ hi)
        split
        · exact Nat.lt_succ_of_lt hj'
        · exact Nat.succ_lt_succ hj') k
    obtain ⟨zm, hzm⟩ := hmul
    by_cases h2 : j % 2 = 0
    · exact ⟨zm, by simp only [h2, ↓reduceIte, Rat.one_mul]; exact hzm⟩
    · exact ⟨-zm, by
        simp only [h2, ↓reduceIte, Rat.intCast_neg, hzm, Rat.neg_mul, Rat.one_mul]⟩

/-- **Integer-Matrix `charpoly` Integrality (`charpoly_isInt`):**
Every coefficient of `charpoly M` for an integer matrix `M` is an integer! -/
public theorem charpoly_isInt {M : FmpqMat} (hsq : M.rows = M.cols) (hint : qMatIsInt M) :
    ∀ k, ∃ z : Int, (charpoly M).getD k 0 = (z : Rat) := by
  intro k
  rw [charpoly_eq_charPolyDet hsq]; unfold charPolyDet; rw [qPolyNormalise_getD_nm]
  exact detPoly_isInt (fun i j hi hj r => by
    unfold charMatPoly
    obtain ⟨z, hz⟩ := hint i j hi (hsq ▸ hj)
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [hz]
      cases r with
      | zero => exact ⟨-z, by simp [Rat.intCast_neg]⟩
      | succ r' => cases r' with
        | zero => exact ⟨1, rfl⟩
        | succ _ => exact ⟨0, rfl⟩
    · simp only [hij, ↓reduceIte]; rw [hz]
      cases r with
      | zero => exact ⟨-z, by simp [Rat.intCast_neg]⟩
      | succ _ => exact ⟨0, rfl⟩) k

theorem qMatIsInt_companion {p : FmpzPoly} : qMatIsInt (companionMat (zPolyToQ p)) := by
  intro i j hi hj
  dsimp only [companionMat] at hi hj ⊢
  rw [qMatOfFn_get ((zPolyToQ p).length - 1) ((zPolyToQ p).length - 1) _ hi hj]
  split
  · split
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · by_cases h : j < p.length
    · refine ⟨-(p[j]'h), ?_⟩
      dsimp only [zPolyToQ]; rw [list_getD_lt (by simp [h]), List.getElem_map, Rat.intCast_neg]
    · exact ⟨0, by
        dsimp only [zPolyToQ]
        rw [list_getD_eq_zero_of_le (by rw [List.length_map]; exact Nat.le_of_not_lt h)]; rfl⟩

theorem qMatIsInt_mul {A B : FmpqMat} (hab : A.cols = B.rows)
    (hA : qMatIsInt A) (hB : qMatIsInt B) : qMatIsInt (qMatMul A B) := by
  intro i j hi hj
  rw [qMatMul_get hab hi hj]
  suffices ∀ n, n ≤ A.cols → ∃ z : Int, polyRatSum (fun k => A.get i k * B.get k j) n = (z : Rat)
    from this A.cols (Nat.le_refl _)
  intro n; induction n with
  | zero => intro _; exact ⟨0, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨z1, hz1⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨za, hza⟩ := hA i m hi hm
    obtain ⟨zb, hzb⟩ := hB m j (hab ▸ hm) hj
    exact ⟨z1 + za * zb, by simp only [polyRatSum, hz1, hza, hzb, Rat.intCast_add, Rat.intCast_mul]⟩

theorem qMatIsInt_pow {M : FmpqMat} (hsq : M.rows = M.cols) (hM : qMatIsInt M) (e : Nat) :
    qMatIsInt (qMatPow M e) := by
  induction e with
  | zero =>
    intro i j hi hj; dsimp only [qMatPow, qMatOne] at hi hj ⊢
    rw [qMatOfFn_get M.rows M.rows _ hi hj]; split
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  | succ t ih =>
    exact qMatIsInt_mul (by rw [(qMatPow_dims M hsq t).1, hsq]) hM ih

theorem qMatIsInt_kroneckerSum {A B : FmpqMat} (hAsq : A.rows = A.cols) (hBsq : B.rows = B.cols)
    (hA : qMatIsInt A) (hB : qMatIsInt B) :
    qMatIsInt (kroneckerSum A B) := by
  intro r c hr hc
  dsimp only [kroneckerSum] at hr hc ⊢
  rw [qMatOfFn_get (A.rows * B.rows) (A.rows * B.rows) _ hr hc]
  have hn : 0 < B.rows := by
    cases h : B.rows with
    | zero => dsimp only [FmpqMat.ofFn] at hr; rw [h, Nat.mul_zero] at hr; exact nomatch hr
    | succ _ => exact Nat.succ_pos _
  have hr1 : r / B.rows < A.rows := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc1 : c / B.rows < A.cols := by
    rw [← hAsq]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr2 : r % B.rows < B.rows := Nat.mod_lt r hn
  have hc2 : c % B.rows < B.cols := by rw [← hBsq]; exact Nat.mod_lt c hn
  have h1 : ∃ z1 : Int, (if r % B.rows = c % B.rows then A.get (r / B.rows) (c / B.rows) else 0) =
      (z1 : Rat) := by
    split
    · exact hA _ _ hr1 hc1
    · exact ⟨0, rfl⟩
  have h2 : ∃ z2 : Int, (if r / B.rows = c / B.rows then B.get (r % B.rows) (c % B.rows) else 0) =
      (z2 : Rat) := by
    split
    · exact hB _ _ hr2 hc2
    · exact ⟨0, rfl⟩
  obtain ⟨z1, hz1⟩ := h1; obtain ⟨z2, hz2⟩ := h2
  exact ⟨z1 + z2, by rw [hz1, hz2, Rat.intCast_add]⟩

theorem qMatIsInt_kroneckerProd {A B : FmpqMat} (hAsq : A.rows = A.cols) (hBsq : B.rows = B.cols)
    (hA : qMatIsInt A) (hB : qMatIsInt B) :
    qMatIsInt (kroneckerProd A B) := by
  intro r c hr hc
  dsimp only [kroneckerProd] at hr hc ⊢
  rw [qMatOfFn_get (A.rows * B.rows) (A.rows * B.rows) _ hr hc]
  have hn : 0 < B.rows := by
    cases h : B.rows with
    | zero => dsimp only [FmpqMat.ofFn] at hr; rw [h, Nat.mul_zero] at hr; exact nomatch hr
    | succ _ => exact Nat.succ_pos _
  have hr1 : r / B.rows < A.rows := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc1 : c / B.rows < A.cols := by
    rw [← hAsq]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr2 : r % B.rows < B.rows := Nat.mod_lt r hn
  have hc2 : c % B.rows < B.cols := by rw [← hBsq]; exact Nat.mod_lt c hn
  obtain ⟨z1, hz1⟩ := hA _ _ hr1 hc1
  obtain ⟨z2, hz2⟩ := hB _ _ hr2 hc2
  exact ⟨z1 * z2, by rw [hz1, hz2, Rat.intCast_mul]⟩

/-- **Exact Inverse Newton–Girard Recovery for Integer Matrices (`powerSumsToPoly_eq_charpoly`):**
If `M` is an `n × n` integer matrix (`1 ≤ n`), `ps[k] = tr(M^k)` for `0 ≤ k ≤ n`, and `out`
satisfies the pure-integer recurrence `out[n] = 1`, `out[n - k] = (-(ps[k] + ∑_{j=1}^{k-1}
out[n - j] * ps[k - j])).ediv k`, then `zPolyToQ out = charpoly M`! -/
public theorem powerSumsToPoly_eq_charpoly {M : FmpqMat} {ps out : FmpzPoly}
    (hsq : M.rows = M.cols) (hint : qMatIsInt M) (_hn1 : 1 ≤ M.rows)
    (hps : ∀ k, k ≤ M.rows → (ps.getD k 0 : Rat) = qMatTrace (qMatPow M k))
    (hout_len : out.length = M.rows + 1)
    (hout_lead : out.getD M.rows 0 = 1)
    (hout_rec : ∀ k, 1 ≤ k → k ≤ M.rows →
      let acc := ps.getD k 0 +
        intSum (fun j => out.getD (M.rows - (j + 1)) 0 * ps.getD (k - (j + 1)) 0) (k - 1)
      out.getD (M.rows - k) 0 = (-acc).ediv (k : Int)) :
    zPolyToQ out = charpoly M := by
  let n := M.rows
  let trP := fun k => qMatTrace (qMatPow M k)
  have hng := newtonGirard_eq_charpoly hsq
  have hget_ng : ∀ i, (newtonGirardLoop trP n 1 [1]).getD i 0 = (charpoly M).getD i 0 := fun i => by
    rw [← hng]; unfold newtonGirardPoly; exact (qPolyNormalise_getD_nm _ i).symm
  have hmatch : ∀ k, k ≤ n → (out.getD (n - k) 0 : Rat) = (charpoly M).getD (n - k) 0 := by
    intro k; induction k using Nat.strongRecOn with
    | ind m ih =>
      intro hmn
      cases m with
      | zero =>
        rw [Nat.sub_zero, hout_lead, ← hget_ng]
        have := (ngLoop_get trP n n 1 [1] rfl rfl).1 0 (Nat.succ_pos 0)
        simpa using this
      | succ m' =>
        have hm'_le : m' ≤ n := Nat.le_of_succ_le hmn
        obtain ⟨cs, hlen_cs, heq_cs, hget_cs⟩ := ngLoop_split trP n (charpoly M) hget_ng m' hm'_le
        have hsum_nm : n - m' + (m' + 1) = n + 1 := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel hm'_le]
        have hrec_q := (ngLoop_get trP n (n - m') (m' + 1) cs hsum_nm hlen_cs).2
          (Nat.sub_pos_of_lt hmn)
        rw [Nat.sub_sub, ← heq_cs, hget_ng] at hrec_q
        obtain ⟨z, hz⟩ := charpoly_isInt hsq hint (n - (m' + 1))
        let acc := ps.getD (m' + 1) 0 +
          intSum (fun j => out.getD (n - (j + 1)) 0 * ps.getD (m' + 1 - (j + 1)) 0) m'
        have hacc_eq : (acc : Rat) =
            polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) (m' + 1) := by
          dsimp only [acc]; rw [Rat.intCast_add, intSum_cast_rat, hps (m' + 1) hmn]
          simp only [polyRatSum]
          have hlast : cs.getD m' 0 = 1 := by
            rw [hget_cs m' (Nat.le_refl _), Nat.sub_add_cancel hm'_le, ← hget_ng]
            have := (ngLoop_get trP n n 1 [1] rfl rfl).1 0 (Nat.succ_pos 0)
            simpa using this.symm
          rw [hlast, Rat.one_mul, Rat.add_comm]
          congr 1
          rw [polyRatSum_rev m' (fun j => cs.getD j 0 * trP (j + 1))]
          apply polyRatSum_congr; intro j hj
          have hj_le_n : j + 1 ≤ n := Nat.le_trans hj hm'_le
          have hsub_le_n : m' + 1 - (j + 1) ≤ n := Nat.le_trans (Nat.sub_le _ _) hmn
          rw [Rat.intCast_mul, ih (j + 1) (Nat.succ_lt_succ hj) hj_le_n,
            hps (m' + 1 - (j + 1)) hsub_le_n,
            hget_cs (m' - 1 - j) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))]
          congr 1
          · congr 1
            have h1 : m' - 1 - j = m' - (j + 1) := by rw [Nat.sub_sub, Nat.add_comm 1 j]
            rw [h1]
            have h2 : n - m' + (m' - (j + 1)) + (j + 1) = n := by
              rw [Nat.add_assoc, Nat.sub_add_cancel hj, Nat.sub_add_cancel hm'_le]
            exact (Nat.eq_sub_of_add_eq h2).symm
          · congr 2
            rw [Nat.succ_sub_succ_eq_sub, Nat.sub_right_comm m' 1 j,
              Nat.sub_add_cancel (Nat.sub_pos_of_lt hj)]
        rw [hz, ← hacc_eq] at hrec_q
        have hm1_ne : ((m' + 1 : Nat) : Rat) ≠ 0 :=
          Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos m'))
        have hmul_z := congrArg (· * ((m' + 1 : Nat) : Rat)) hrec_q
        rw [Rat.div_mul_cancel hm1_ne, ← Rat.intCast_neg, ← Rat.intCast_natCast, ← Rat.intCast_mul]
          at hmul_z
        have hz_int : z * ((m' + 1 : Nat) : Int) = -acc := Rat.intCast_inj.mp hmul_z
        have hed : (-acc).ediv ((m' + 1 : Nat) : Int) = z := by
          rw [← hz_int]
          change (z * ((m' + 1 : Nat) : Int)) / ((m' + 1 : Nat) : Int) = z
          exact Int.mul_ediv_cancel z (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m'))
        have hout_m := hout_rec (m' + 1) (Nat.succ_pos m') hmn
        dsimp only at hout_m
        change (out.getD (n - (m' + 1)) 0 : Rat) = _
        rw [hout_m]
        change (((-acc).ediv ((m' + 1 : Nat) : Int)) : Rat) = _
        rw [hed, ← hz]
  have hnorm_out : qPolyIsNormal (zPolyToQ out) := by
    unfold qPolyIsNormal; rw [zPolyToQ_normalise]
    have hzn : zPolyIsNormal out := zPolyIsNormal_of_last_ne_zero (Or.inr (by
      rw [hout_len, Nat.add_sub_cancel, hout_lead]; decide))
    rw [← hzn]
  have hnorm_cp : qPolyIsNormal (charpoly M) := by
    rw [charpoly_eq_charPolyDet hsq]; unfold qPolyIsNormal charPolyDet
    exact (qPolyNormalise_eq_of_getD (qPolyNormalise_getD_nm _)).symm
  have hcp_gt : ∀ i, n < i → (charpoly M).getD i 0 = 0 := fun i hi => by
    have hlen_loop : ∀ (rem r : Nat) (cs : List Rat),
        (newtonGirardLoop trP rem r cs).length = rem + cs.length := by
      intro rem; induction rem with
      | zero => intro _ _; simp [newtonGirardLoop]
      | succ rem' ih =>
        intro r cs; simp only [newtonGirardLoop, ih, List.length_cons]
        rw [Nat.succ_add, Nat.add_succ]
    rw [← hget_ng]
    exact list_getD_eq_zero_of_le (by rw [hlen_loop]; exact hi)
  have hget_all : ∀ i, (zPolyToQ out).getD i 0 = (charpoly M).getD i 0 := by
    intro i
    by_cases hi : i ≤ n
    · have hi_lt : i < out.length := by rw [hout_len]; exact Nat.lt_succ_of_le hi
      have hout_q : (zPolyToQ out).getD i 0 = (out.getD i 0 : Rat) := by
        dsimp only [zPolyToQ]
        rw [list_getD_lt (by rw [List.length_map]; exact hi_lt), List.getElem_map,
          list_getD_lt hi_lt]
      rw [hout_q, ← Nat.sub_sub_self hi]
      exact hmatch (n - i) (Nat.sub_le n i)
    · have hgt := Nat.lt_of_not_ge hi
      rw [list_getD_eq_zero_of_le (by rw [zPolyToQ, List.length_map, hout_len]; exact hgt),
        hcp_gt i hgt]
  have h1 := qPolyNormalise_eq_of_getD hget_all
  rw [← hnorm_out, ← hnorm_cp] at h1; exact h1

/-- `evalMatPoly C g` respects polynomial multiplication modulo `monic` (via Cayley–Hamilton)! -/
public theorem evalMatPoly_mul_mod {monic a b q r : FmpzPoly}
    (hmon : zPolyIsMonic monic) (hlen : 2 ≤ monic.length)
    (ha_len : a.length ≤ monic.length - 1) (hb_len : b.length ≤ monic.length - 1)
    (hr_len : r.length ≤ monic.length - 1)
    (hmod : zPolyMul a b = zPolyAdd (zPolyMul q monic) r) :
    let d := monic.length - 1
    let C := companionMat (zPolyToQ monic)
    ∀ i j, i < d → j < d →
      (qMatMul (evalMatPoly C a d) (evalMatPoly C b d)).get i j =
        (evalMatPoly C r d).get i j := by
  intro d C
  have hsq : C.rows = C.cols := rfl
  have hCrows : C.rows = d := by
    change (zPolyToQ monic).length - 1 = monic.length - 1
    dsimp only [zPolyToQ]; rw [List.length_map]
  have hlenEq : monic.length = d + 1 := (Nat.sub_add_cancel (Nat.le_of_succ_le hlen)).symm
  have hch := companionMat_cayley_hamilton (A := zPolyToQ monic) (by
    dsimp only [zPolyToQ]; rw [List.length_map]; exact hlen)
  dsimp only at hch
  let ev (p : FmpzPoly) (n : Nat) (i j : Nat) : Rat :=
    polyRatSum (fun k => (p.getD k 0 : Rat) * (qMatPow C k).get i j) n
  have hev_pad : ∀ p n1 n2 i j, p.length ≤ n1 → n1 ≤ n2 → ev p n1 i j = ev p n2 i j :=
    fun p n1 n2 i j hp1 h12 => polyRatSum_pad _ h12 fun x hx _ => by
      rw [list_getD_eq_zero_of_le (Nat.le_trans hp1 hx), Rat.intCast_zero, Rat.zero_mul]
  have hev_monic : ∀ i j, i < d → j < d → ev monic (d + 1) i j = 0 := by
    intro i j hi hj
    dsimp only [ev]; simp only [polyRatSum]
    have hlead : monic.getD d 0 = 1 := by
      rw [← zPolyLead_eq_getD hmon.1 hmon.2.1, hmon.2.2]
    rw [hlead, Rat.intCast_one, Rat.one_mul]
    have hcon : polyRatSum (fun k => (monic.getD k 0 : Rat) * (qMatPow C k).get i j) d =
        polyRatSum (fun k => (zPolyToQ monic).getD k 0 * (qMatPow C k).get i j) d := by
      apply polyRatSum_congr; intro k hk
      have hk_lt : k < monic.length := Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)
      congr 1; dsimp only [zPolyToQ]
      rw [list_getD_lt hk_lt, list_getD_lt (by rw [List.length_map]; exact hk_lt), List.getElem_map]
    rw [hcon, Rat.add_comm]
    have hlenQ : (zPolyToQ monic).length - 1 = d := by
      dsimp only [zPolyToQ, d]; rw [List.length_map]
    have h1 := hch i j (hlenQ.symm ▸ hi) (hlenQ.symm ▸ hj)
    rwa [hlenQ] at h1
  have hev_mul : ∀ (u v : FmpzPoly) (nu nv : Nat),
      u.length ≤ nu → v.length ≤ nv → ∀ i j, i < d → j < d →
      ev (zPolyMul u v) (nu + nv) i j =
        polyRatSum (fun l => ev u nu i l * ev v nv l j) d := by
    intro u v nu nv hu hv i j hi hj
    dsimp only [ev]
    have hR : polyRatSum (fun l =>
          polyRatSum (fun s => (u.getD s 0 : Rat) * (qMatPow C s).get i l) nu *
          polyRatSum (fun t => (v.getD t 0 : Rat) * (qMatPow C t).get l j) nv) d =
        polyRatSum (fun s => polyRatSum (fun t =>
          (u.getD s 0 : Rat) * (v.getD t 0 : Rat) * (qMatPow C (s + t)).get i j) nv) nu := by
      have h1 : polyRatSum (fun l =>
            polyRatSum (fun s => (u.getD s 0 : Rat) * (qMatPow C s).get i l) nu *
            polyRatSum (fun t => (v.getD t 0 : Rat) * (qMatPow C t).get l j) nv) d =
          polyRatSum (fun l => polyRatSum (fun s => polyRatSum (fun t =>
            (u.getD s 0 : Rat) * (v.getD t 0 : Rat) *
              ((qMatPow C s).get i l * (qMatPow C t).get l j)) nv) nu) d := by
        apply polyRatSum_congr; intro l _
        rw [polyRatSum_mul_right]; apply polyRatSum_congr; intro s _
        rw [polyRatSum_mul_left]; exact polyRatSum_congr fun t _ => by ac_rfl
      rw [h1, polyRatSum_swap]
      apply polyRatSum_congr; intro s _
      rw [polyRatSum_swap]
      apply polyRatSum_congr; intro t _
      rw [← polyRatSum_mul_left, ← qMatPow_add_get C rfl hCrows s t i j hi hj]
    rw [hR]
    have hL : polyRatSum (fun k => ((zPolyMul u v).getD k 0 : Rat) * (qMatPow C k).get i j)
          (nu + nv) =
        polyRatSum (fun k => polyRatSum (fun s =>
          (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j) (k + 1))
          (nu + nv) := by
      apply polyRatSum_congr; intro k _
      rw [zPolyMul_getD, intSum_cast_rat, polyRatSum_mul_right]
      apply polyRatSum_congr; intro s _; rw [Rat.intCast_mul]
    rw [hL]
    have hpad_s : polyRatSum (fun k => polyRatSum (fun s =>
          (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j) (k + 1))
          (nu + nv) =
        polyRatSum (fun k => polyRatSum (fun s =>
          if s ≤ k then (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j
          else 0) nu) (nu + nv) := by
      apply polyRatSum_congr; intro k _
      let lim := max (k + 1) nu
      rw [show polyRatSum (fun s => (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) *
            (qMatPow C k).get i j) (k + 1) =
          polyRatSum (fun s => if s ≤ k then
            (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j else 0) (k + 1)
          from polyRatSum_congr fun s hs => by simp [Nat.le_of_lt_succ hs]]
      rw [polyRatSum_pad _ (Nat.le_max_left (k + 1) nu)
        (fun s hs _ => by simp [Nat.not_le_of_gt hs])]
      symm
      rw [polyRatSum_pad _ (Nat.le_max_right (k + 1) nu) (fun s hs _ => by
        split
        · rw [list_getD_eq_zero_of_le (Nat.le_trans hu hs)]; simp
        · rfl)]
    rw [hpad_s, polyRatSum_swap]
    apply polyRatSum_congr; intro s hs
    have hshift_sum : ∀ (f : Nat → Rat) (m1 m2 : Nat),
        (∀ t, m2 ≤ t → f t = 0) → s + m2 ≤ m1 →
        polyRatSum (fun k => if s ≤ k then f (k - s) else 0) m1 = polyRatSum f m2 := by
      intro f m1 m2 hfz hle
      rw [← polyRatSum_pad _ hle (fun w hw _ => by
        split
        · rename_i hsw
          exact hfz (w - s) (Nat.le_sub_of_add_le (Nat.add_comm m2 s ▸ hw))
        · rfl)]
      clear hfz hle
      induction m2 with
      | zero =>
        rw [Nat.add_zero, polyRatSum_congr (g := fun _ => 0) (fun k hk => by
          simp [Nat.not_le_of_gt hk]), polyRatSum_zero]; rfl
      | succ u ihu =>
        rw [Nat.add_succ]; simp only [polyRatSum, Nat.le_add_right s u, ↓reduceIte,
          Nat.add_sub_cancel_left]
        rw [ihu]
    have hcon_k : polyRatSum (fun k =>
          if s ≤ k then (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j
          else 0) (nu + nv) =
        polyRatSum (fun k =>
          if s ≤ k then (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) *
            (qMatPow C (s + (k - s))).get i j
          else 0) (nu + nv) := by
      apply polyRatSum_congr; intro k _
      split
      · rename_i h; rw [Nat.add_sub_cancel' h]
      · rfl
    rw [hcon_k]
    exact hshift_sum (fun t => (u.getD s 0 : Rat) * (v.getD t 0 : Rat) *
        (qMatPow C (s + t)).get i j) (nu + nv) nv
      (fun t ht => by rw [list_getD_eq_zero_of_le (l := v) (Nat.le_trans hv ht)]; simp)
      (Nat.add_le_add_right (Nat.le_of_lt hs) nv)
  intro i j hi hj
  have hdim : (evalMatPoly C a d).cols = (evalMatPoly C b d).rows := rfl
  rw [qMatMul_get hdim (by change i < C.rows; rw [hCrows]; exact hi)
    (by change j < C.rows; rw [hCrows]; exact hj)]
  dsimp only [evalMatPoly]
  rw [qMatOfFn_get C.rows C.rows _ (by rw [hCrows]; exact hi) (by rw [hCrows]; exact hj)]
  have hcol_d : (FmpqMat.ofFn C.rows C.rows fun i' l' =>
      polyRatSum (fun j' => (a.getD j' 0 : Rat) * (qMatPow C j').get i' l') d).cols = d := hCrows
  rw [hcol_d]
  have hcon_l : polyRatSum (fun l =>
        (FmpqMat.ofFn C.rows C.rows fun i' l' =>
          polyRatSum (fun j' => (a.getD j' 0 : Rat) * (qMatPow C j').get i' l') d).get i l *
        (FmpqMat.ofFn C.rows C.rows fun i' l' =>
          polyRatSum (fun j' => (b.getD j' 0 : Rat) * (qMatPow C j').get i' l') d).get l j) d =
      polyRatSum (fun l => ev a d i l * ev b d l j) d := by
    apply polyRatSum_congr; intro l hl
    rw [qMatOfFn_get C.rows C.rows _ (hCrows ▸ hi) (hCrows ▸ hl),
      qMatOfFn_get C.rows C.rows _ (hCrows ▸ hl) (hCrows ▸ hj)]
  rw [hcon_l, ← hev_mul a b d d ha_len hb_len i j hi hj]
  let N := max (d + d)
    (max (zPolyMul a b).length (max (zPolyMul q monic).length (q.length + (d + 1))))
  have h1 : ev (zPolyMul a b) (d + d) i j = ev (zPolyMul a b) N i j := by
    have hlen_ab : (zPolyMul a b).length ≤ d + d := by
      by_cases ha0 : zPolyNormalise a = []
      · rw [(zPolyMul_eq_zero_iff a b).mpr (Or.inl ha0)]; exact Nat.zero_le _
      · by_cases hb0 : zPolyNormalise b = []
        · rw [(zPolyMul_eq_zero_iff a b).mpr (Or.inr hb0)]; exact Nat.zero_le _
        · rw [← zPolyMul_normalise_left, ← zPolyMul_normalise_right]
          have hml := (zPolyMul_lead_length (zPolyIsNormal_normalise a) (zPolyIsNormal_normalise b)
            ha0 hb0).1
          rw [hml]
          exact Nat.le_trans (Nat.sub_le _ 1)
            (Nat.add_le_add (Nat.le_trans (zPolyNormalise_length_le a) ha_len)
              (Nat.le_trans (zPolyNormalise_length_le b) hb_len))
    exact hev_pad _ _ _ i j hlen_ab (Nat.le_max_left _ _)
  rw [h1, hmod]
  have hadd_ev : ev (zPolyAdd (zPolyMul q monic) r) N i j =
      ev (zPolyMul q monic) N i j + ev r N i j := by
    dsimp only [ev]; rw [← polyRatSum_add]
    apply polyRatSum_congr; intro k _
    rw [zPolyAdd_getD, Rat.intCast_add, Rat.add_mul]
  rw [hadd_ev]
  have hqm0 : ev (zPolyMul q monic) N i j = 0 := by
    have hqm_len : (zPolyMul q monic).length ≤ q.length + (d + 1) := by
      by_cases hq0 : zPolyNormalise q = []
      · rw [(zPolyMul_eq_zero_iff q monic).mpr (Or.inl hq0)]; exact Nat.zero_le _
      · rw [← zPolyMul_normalise_left]
        have hml := (zPolyMul_lead_length (zPolyIsNormal_normalise q) hmon.1 hq0 hmon.2.1).1
        rw [hml, hlenEq]
        exact Nat.le_trans (Nat.sub_le _ 1)
          (Nat.add_le_add_right (zPolyNormalise_length_le q) (d + 1))
    rw [← hev_pad _ (q.length + (d + 1)) N i j hqm_len
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]
    rw [hev_mul q monic q.length (d + 1) (Nat.le_refl _) (Nat.le_of_eq hlenEq) i j hi hj]
    rw [polyRatSum_congr (g := fun _ => 0) (fun l hl => by
      rw [hev_monic l j hl hj, Rat.mul_zero]), polyRatSum_zero]
  have hd_le_N : d ≤ N := Nat.le_trans (Nat.le_add_right d d) (Nat.le_max_left _ _)
  rw [hqm0, Rat.zero_add, ← hev_pad r d N i j hr_len hd_le_N]

/-- **Composed-Pow Root Preservation (`composedPow_monic_root`):**
If `rz` satisfies `zPolyToQ rz = charpoly (qMatPow (companionMat (zPolyToQ monic)) e)`,
then every complex root `α` of `monic` yields `rz(α^e) = 0`! -/
public theorem composedPow_monic_root {monic rz : FmpzPoly} {e : Nat} {α : CComplex}
    (hmon : zPolyIsMonic monic) (hlen : 2 ≤ monic.length)
    (hrz : zPolyToQ rz = charpoly (qMatPow (companionMat (zPolyToQ monic)) e))
    (hroot : evalZPolyComplex monic α = (0, 0)) :
    evalZPolyComplex rz (α ^ e) = (0, 0) := by
  have hAmon := zPolyToQ_isMonic hmon hlen
  rw [evalZPolyComplex_eq_evalQPolyComplex, hrz]
  exact companionPow_root hAmon (by dsimp only [zPolyToQ]; rw [List.length_map]; exact hlen)
    (by rwa [← evalZPolyComplex_eq_evalQPolyComplex]) e

/-- **Composed-Sum / Composed-Product Root Preservation (`composedOp_monic_root`):**
Links pure-integer `fmpz_poly_composed_op_monic` directly to `newtonGirardComposedSum_root` and
`newtonGirardComposedProd_root`! -/
public theorem composedOp_monic_root {pa pb rz : FmpzPoly} {α β : CComplex}
    (hA : zPolyIsMonic pa) (hAlen : 2 ≤ pa.length)
    (hB : zPolyIsMonic pb) (hBlen : 2 ≤ pb.length)
    (hrootA : evalZPolyComplex pa α = (0, 0)) (hrootB : evalZPolyComplex pb β = (0, 0)) :
    (zPolyToQ rz = composedSum (zPolyToQ pa) (zPolyToQ pb) →
      evalZPolyComplex rz (α + β) = (0, 0)) ∧
    (zPolyToQ rz = composedProd (zPolyToQ pa) (zPolyToQ pb) →
      evalZPolyComplex rz (α * β) = (0, 0)) := by
  have hAm := zPolyToQ_isMonic hA hAlen
  have hBm := zPolyToQ_isMonic hB hBlen
  have hAlenQ : 2 ≤ (zPolyToQ pa).length := by
    dsimp only [zPolyToQ]; rw [List.length_map]; exact hAlen
  have hBlenQ : 2 ≤ (zPolyToQ pb).length := by
    dsimp only [zPolyToQ]; rw [List.length_map]; exact hBlen
  constructor
  · intro hsum; rw [evalZPolyComplex_eq_evalQPolyComplex, hsum]
    exact composedSum_root hAm hAlenQ hBm hBlenQ
      (by rwa [← evalZPolyComplex_eq_evalQPolyComplex])
      (by rwa [← evalZPolyComplex_eq_evalQPolyComplex])
  · intro hprod; rw [evalZPolyComplex_eq_evalQPolyComplex, hprod]
    exact composedProd_root hAm hAlenQ hBm hBlenQ
      (by rwa [← evalZPolyComplex_eq_evalQPolyComplex])
      (by rwa [← evalZPolyComplex_eq_evalQPolyComplex])

theorem qMatTrace_evalMatPoly (C : FmpqMat) (g : FmpzPoly) (d : Nat) (hC : C.rows = d) :
    qMatTrace (evalMatPoly C g d) =
      polyRatSum (fun j => (g.getD j 0 : Rat) * qMatTrace (qMatPow C j)) d := by
  unfold qMatTrace evalMatPoly
  have hrows : (FmpqMat.ofFn C.rows C.rows fun i l =>
      polyRatSum (fun j => (g.getD j 0 : Rat) * (qMatPow C j).get i l) d).rows = d := hC
  rw [hrows]
  have hcon : polyRatSum (fun i => (FmpqMat.ofFn C.rows C.rows fun i' l =>
      polyRatSum (fun j => (g.getD j 0 : Rat) * (qMatPow C j).get i' l) d).get i i) d =
      polyRatSum (fun i => polyRatSum (fun j =>
        (g.getD j 0 : Rat) * (qMatPow C j).get i i) d) d :=
    polyRatSum_congr fun i hi => qMatOfFn_get C.rows C.rows _ (hC ▸ hi) (hC ▸ hi)
  rw [hcon, polyRatSum_swap]
  apply polyRatSum_congr; intro j _
  rw [← polyRatSum_mul_left]; congr 1
  have hdj : (qMatPow C j).rows = d := by
    induction j with | zero => exact hC | succ _ _ => exact hC
  rw [hdj]

/-! ## `#assert_std3` Verification Guards -/

#assert_std3 companionMat_charpoly
#assert_std3 companionMat_cayley_hamilton
#assert_std3 zPolyPowerSum_eq_companionTrace
#assert_std3 charpoly_isInt
#assert_std3 powerSumsToPoly_eq_charpoly
#assert_std3 evalMatPoly_mul_mod
#assert_std3 composedPow_monic_root
#assert_std3 composedOp_monic_root

end

end LeanQbe.T.Examples.Flint.Proofs
