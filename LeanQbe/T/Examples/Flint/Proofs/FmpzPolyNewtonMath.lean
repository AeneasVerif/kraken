/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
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

@[expose] public section

/-- Matrix polynomial evaluation `∑_{j < d} g_j * M^j` (size `M.rows × M.rows`). -/
def evalMatPoly (M : FmpqMat) (g : FmpzPoly) (d : Nat) : FmpqMat :=
  FmpqMat.ofFn M.rows M.rows fun i l =>
    polyRatSum (fun j => (g.getD j 0 : Rat) * (qMatPow M j).get i l) d

end

public section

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
      simp only [List.getD_cons_zero, Nat.sub_zero, polyRatSum]
      change x * b.getD 0 0 + 0 = 0 + x * b.getD 0 0; grind
    | succ j =>
      simp only [List.getD_cons_succ, ih j]
      have hshift : ∀ (f : Nat → Rat) (n : Nat),
          f 0 + polyRatSum (fun i => f (i + 1)) n = polyRatSum f (n + 1) := by
        intro f n; induction n with
        | zero => simp only [polyRatSum]; grind
        | succ t iht =>
          change f 0 + (polyRatSum (fun i => f (i + 1)) t + f (t + 1)) =
            polyRatSum f (t + 1) + f (t + 1)
          rw [← iht]; grind
      rw [← hshift (fun i => (x :: xs).getD i 0 * b.getD (j + 1 - i) 0) (j + 1)]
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

/-! ## 3. Companion Matrix `charpoly`, Cayley–Hamilton, & Pure-Integer Newton–Girard -/

private theorem companionMat_det_aux (d : Nat) (hd : 1 ≤ d) (a : List Rat) (z : CComplex) :
    detC d (fun i j =>
      (if i = j then z else 0) -
      CComplex.ofRat (if i + 1 < d then (if j = i + 1 then 1 else 0) else -(a.getD j 0))) =
    z ^ d + cSum (fun j => CComplex.ofRat (a.getD j 0) * z ^ j) d := by
  induction d generalizing a with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [detC, cSum, cSign, Nat.zero_mod, ↓reduceIte, Nat.lt_irrefl, CComplex.ofRat_neg]
      change 0 + 1 * (z - -(CComplex.ofRat (a.getD 0 0))) * 1 =
        (z * 1) + (0 + CComplex.ofRat (a.getD 0 0) * 1)
      grind
    | succ m' =>
      let n := m' + 1
      let A : Nat → Nat → CComplex := fun i j =>
        (if i = j then z else 0) -
        CComplex.ofRat (if i + 1 < n + 1 then (if j = i + 1 then 1 else 0) else -(a.getD j 0))
      -- Expand `detC (n + 1) A` along row 0: only `j = 0` (`z`) and `j = 1` (`-1`) are nonzero!
      have hrow0 : ∀ j, 2 ≤ j → j < n + 1 → A 0 j = 0 := fun j hj _ => by
        dsimp only [A]
        simp only [show ¬ 0 = j by omega, show 0 + 1 < n + 1 by omega, show ¬ j = 0 + 1 by omega,
          ↓reduceIte]
        change (0 : CComplex) - 0 = 0; grind
      have hA00 : A 0 0 = z := by
        dsimp only [A]; simp [show 0 + 1 < n + 1 by omega]; change z - 0 = z; grind
      have hA01 : A 0 1 = -1 := by
        dsimp only [A]; simp [show 0 + 1 < n + 1 by omega]; change 0 - 1 = -1; grind
      have hexpand : detC (n + 1) A = z * detC n (matMinor A 0 0) + detC n (matMinor A 0 1) := by
        simp only [detC]
        have hsplit : ∀ (f : Nat → CComplex) (k : Nat), 1 ≤ k →
            (∀ j, 2 ≤ j → j < k + 1 → f j = 0) → cSum f (k + 1) = f 0 + f 1 := by
          intro f k hk hf
          have h2 : cSum f (k + 1) = cSum f 2 := by
            induction k with
            | zero => omega
            | succ t iht =>
              by_cases ht : t = 0
              · subst ht; rfl
              · change cSum f (t + 1) + f (t + 1) = cSum f 2
                rw [hf (t + 1) (by omega) (by omega),
                  iht (by omega) (fun j h1 h2 => hf j h1 (by omega))]
                grind
          rw [h2]; simp only [cSum]; grind
        rw [hsplit _ n (by omega) (fun j hj1 hj2 => by rw [hrow0 j hj1 hj2]; grind)]
        rw [hA00, hA01]
        have hc0 : cSign 0 = 1 := rfl
        have hc1 : cSign 1 = -1 := by unfold cSign; simp
        rw [hc0, hc1]; grind
      -- Minor `(0, 0)` is the `n × n` companion matrix of `a.drop 1`!
      have hM00 : detC n (matMinor A 0 0) =
          z ^ n + cSum (fun j => CComplex.ofRat ((a.drop 1).getD j 0) * z ^ j) n := by
        rw [← ih (by omega) (a.drop 1)]
        apply detC_congr; intro i j hi hj
        dsimp only [matMinor, A]
        simp only [Nat.not_lt_zero, ↓reduceIte]
        have hlt_iff : (i + 1 + 1 < n + 1) ↔ (i + 1 < n) := by omega
        by_cases h1 : i + 1 < n
        · have h1' : i + 1 < m' + 1 := h1
          have h2' : i + 1 + 1 < n + 1 := hlt_iff.mpr h1
          simp only [h1', h2', ↓reduceIte]
          by_cases he : i = j
          · subst he; simp
          · by_cases hji : j = i + 1
            · subst hji; simp
            · simp [he, hji]
        · have h1' : ¬ i + 1 < m' + 1 := h1
          have h2' : ¬ i + 1 + 1 < n + 1 := by omega
          simp only [h1', h2', ↓reduceIte]
          have hdrop : (a.drop 1).getD j 0 = a.getD (j + 1) 0 := by
            cases a with | nil => simp | cons _ _ => simp
          rw [hdrop]
          by_cases he : i = j
          · subst he; simp
          · simp [he]
      -- Minor `(0, 1)`: move last row `n - 1` to row `0`, expand col 0 = `[a_0, 0, ..., 0]`,
      -- leaving `(n - 1) × (n - 1)` lower-triangular with `-1` on diagonal!
      have hM01 : detC n (matMinor A 0 1) = CComplex.ofRat (a.getD 0 0) := by
        let B := matMinor A 0 1
        have hmv := detC_moveRowTo0 (n := n) (r := n - 1) (by omega) B
        have hc_sq : cSign (n - 1) * cSign (n - 1) = 1 := by unfold cSign; split <;> grind
        have hB_eq : detC n B = cSign (n - 1) * detC n (moveRowTo0 B (n - 1)) := by
          rw [hmv]; grind
        rw [hB_eq, show n - 1 = m' from rfl, show n = m' + 1 from rfl, detC_col0_single]
        · have h00 : moveRowTo0 B m' 0 0 = CComplex.ofRat (a.getD 0 0) := by
            dsimp only [moveRowTo0, B, matMinor, A, n]
            simp only [Nat.not_lt_zero, show (0 : Nat) < 1 by decide, ↓reduceIte,
              show ¬ m' + 1 = 0 by omega, show ¬ m' + 1 + 1 < m' + 1 + 1 by omega,
              CComplex.ofRat_neg]
            change 0 - -(CComplex.ofRat (a.getD 0 0)) = _; grind
          have htri : detC m' (matMinor (moveRowTo0 B m') 0 0) = cSign m' := by
            apply detC_lower_tri_neg1
            · intro i hi
              dsimp only [matMinor, moveRowTo0, B, A, n]
              simp only [Nat.not_lt_zero, ↓reduceIte, show i + 1 ≠ 0 by omega,
                show i + 1 ≤ m' by omega, Nat.add_sub_cancel, show ¬ i + 1 < 1 by omega,
                show ¬ i + 1 = i + 1 + 1 by omega, show i + 1 + 1 < m' + 1 + 1 by omega]
              change 0 - 1 = -1; grind
            · intro i j hi hj hij
              dsimp only [matMinor, moveRowTo0, B, A, n]
              simp only [Nat.not_lt_zero, ↓reduceIte, show i + 1 ≠ 0 by omega,
                show i + 1 ≤ m' by omega, Nat.add_sub_cancel, show ¬ j + 1 < 1 by omega,
                show ¬ i + 1 = j + 1 + 1 by omega, show i + 1 + 1 < m' + 1 + 1 by omega,
                show ¬ j + 1 + 1 = i + 1 + 1 by omega]
              change (0 : CComplex) - 0 = 0; grind
          rw [h00, htri]; have : m' = n - 1 := rfl; rw [← this] at hc_sq; grind
        · intro i hi1 hi2
          dsimp only [moveRowTo0, B, matMinor, A, n]
          simp only [show i ≠ 0 by omega, show i ≤ m' by omega, Nat.not_lt_zero,
            show (0 : Nat) < 1 by decide, ↓reduceIte,
            show i - 1 + 1 + 1 < m' + 1 + 1 by omega, show ¬ i - 1 + 1 = 0 by omega,
            show ¬ 0 = i - 1 + 1 + 1 by omega]
          change (0 : CComplex) - 0 = 0; grind
      rw [hexpand, hM00, hM01]
      have hshift : CComplex.ofRat (a.getD 0 0) +
          z * cSum (fun j => CComplex.ofRat ((a.drop 1).getD j 0) * z ^ j) n =
          cSum (fun j => CComplex.ofRat (a.getD j 0) * z ^ j) (n + 1) := by
        rw [cSum_mul_left]
        have hstep : ∀ (f : Nat → CComplex) (k : Nat),
            f 0 + cSum (fun j => f (j + 1)) k = cSum f (k + 1) := by
          intro f k; induction k with
          | zero => simp only [cSum]; grind
          | succ t iht =>
            change f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1)) = cSum f (t + 1) + f (t + 1)
            rw [← iht]; grind
        rw [← hstep (fun j => CComplex.ofRat (a.getD j 0) * z ^ j) n]
        congr 1
        · change CComplex.ofRat (a.getD 0 0) = CComplex.ofRat (a.getD 0 0) * 1; grind
        · apply cSum_congr; intro j _
          have hdrop : (a.drop 1).getD j 0 = a.getD (j + 1) 0 := by
            cases a with | nil => simp | cons _ _ => simp
          rw [hdrop]; change z * (CComplex.ofRat (a.getD (j + 1) 0) * z ^ j) =
            CComplex.ofRat (a.getD (j + 1) 0) * (z * z ^ j); grind
      change z * (z ^ n + cSum (fun j => CComplex.ofRat ((a.drop 1).getD j 0) * z ^ j) n) +
        CComplex.ofRat (a.getD 0 0) = (z * z ^ n) + _
      rw [← hshift]; grind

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
      have hd1 : 1 ≤ d := by omega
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
          rw [ih, cSum_mul_left]
          have hstep : ∀ (f : Nat → CComplex) (k : Nat),
              f 0 + cSum (fun j => f (j + 1)) k = cSum f (k + 1) := by
            intro f k; induction k with
            | zero => simp only [cSum]; grind
            | succ t iht =>
              change f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1)) = cSum f (t + 1) + f (t + 1)
              rw [← iht]; grind
          rw [← hstep (fun j => CComplex.ofRat ((c :: cs).getD j 0) * z ^ j) cs.length]
          congr 1
          · change CComplex.ofRat c = CComplex.ofRat c * 1; grind
          · apply cSum_congr; intro j _
            simp only [List.getD_cons_succ]
            change z * (CComplex.ofRat (cs.getD j 0) * z ^ j) =
              CComplex.ofRat (cs.getD j 0) * (z * z ^ j); grind
      rw [hexp A, show A.length = d + 1 by omega]; simp only [cSum, hlead]
      change z ^ d + _ = _ + 1 * z ^ d; grind
  rw [← hnorm_l, ← hmon.1] at h1; exact h1

/-- **Companion Matrix Cayley–Hamilton Theorem (`companionMat_cayley_hamilton`):**
For any `A : FmpqPoly` with `d = A.length - 1 ≥ 1`, `C = companionMat A` satisfies
`C^d + ∑_{r < d} A_r * C^r = 0` entrywise! -/
public theorem companionMat_cayley_hamilton {A : FmpqPoly} (_hlen : 2 ≤ A.length) :
    let d := A.length - 1
    let C := companionMat A
    ∀ i j, i < d → j < d →
      (qMatPow C d).get i j +
        polyRatSum (fun r => A.getD r 0 * (qMatPow C r).get i j) d = 0 := by
  intro d C
  have hsq : C.rows = C.cols := rfl
  have hrows : C.rows = d := rfl
  -- Row shift: for `i + 1 < d`, `(C * M).get i j = M.get (i + 1) j`
  have hrow_shift : ∀ (M : FmpqMat) (i j : Nat),
      M.rows = d → M.cols = d → i + 1 < d → j < d →
      (qMatMul C M).get i j = M.get (i + 1) j := by
    intro M i j hmr hmc hi hj
    rw [qMatMul_get (by rw [hmr]; rfl) (by omega) (by rw [hmc]; exact hj)]
    rw [polyRatSum_single (fun k => C.get i k * M.get k j) (idx := i + 1) (by omega)]
    · dsimp only [C, companionMat]
      rw [qMatOfFn_get d d _ (by omega) (by omega)]
      simp [show i + 1 < A.length - 1 from hi]
    · intro k hk hne
      dsimp only [C, companionMat]
      rw [qMatOfFn_get d d _ (by omega) hk]
      simp [show i + 1 < A.length - 1 from hi, hne]
  -- Row 0 of `C^k` for `k < d` is standard basis `e_k`
  have hpow_row0 : ∀ k, k < d → ∀ j, j < d →
      (qMatPow C k).get 0 j = if j = k then 1 else 0 := by
    intro k; induction k with
    | zero =>
      intro _ j hj; dsimp only [qMatPow, qMatOne]
      rw [qMatOfFn_get C.rows C.rows _ (by omega) hj]
      by_cases h : j = 0 <;> simp [h, eq_comm]
    | succ t iht =>
      intro ht j hj
      have hd := qMatPow_dims C hsq t
      have hcomm := qMatPow_mul_right C hsq t 0 j (by omega) hj
      rw [← hcomm, qMatMul_get (by rw [hd.2]) (by rw [hd.1]; omega) hj, hd.2, hrows]
      rw [polyRatSum_single (fun u => (qMatPow C t).get 0 u * C.get u j) (idx := t) (by omega)
        (fun u hu hne => by rw [iht (by omega) u hu]; simp [hne])]
      rw [iht (by omega) t (by omega)]; simp only [↓reduceIte, Rat.one_mul]
      dsimp only [C, companionMat]; rw [qMatOfFn_get d d _ (by omega) hj]
      simp [show t + 1 < A.length - 1 from ht]
  -- Row 0 of `C^d` is `-A.getD j 0`
  have hpow_d0 : ∀ j, j < d → (qMatPow C d).get 0 j = -(A.getD j 0) := by
    intro j hj
    cases hd_c : d with
    | zero => omega
    | succ d' =>
      have hj' : j < d' + 1 := hd_c ▸ hj
      have hd1 := qMatPow_dims C hsq d'
      have hcomm := qMatPow_mul_right C hsq d' 0 j (by omega) (by rw [hrows, hd_c]; exact hj')
      rw [← hcomm, qMatMul_get (by rw [hd1.2]) (by rw [hd1.1]; omega)
        (by rw [← hsq, hrows, hd_c]; exact hj'), hd1.2, hrows, hd_c]
      rw [polyRatSum_single (fun u => (qMatPow C d').get 0 u * C.get u j) (idx := d')
        (by omega) (fun u hu hne => by
          rw [hpow_row0 d' (by rw [hd_c]; omega) u (by rw [hd_c]; exact hu)]; simp [hne])]
      rw [hpow_row0 d' (by rw [hd_c]; omega) d' (by rw [hd_c]; omega)]
      simp only [↓reduceIte, Rat.one_mul]
      dsimp only [C, companionMat]
      rw [qMatOfFn_get (A.length - 1) (A.length - 1) _ (by change d' < d; rw [hd_c]; omega)
        (by change j < d; exact hj)]
      simp [show ¬ d' + 1 < A.length - 1 by change ¬ d' + 1 < d; rw [hd_c]; omega]
  -- Row `i` of `C^k` equals row `0` of `C^(k + i)`!
  have hrow_i : ∀ i, i < d → ∀ k j, j < d →
      (qMatPow C k).get i j = (qMatPow C (k + i)).get 0 j := by
    intro i; induction i with
    | zero => intro _ k j _; rfl
    | succ i' ihi =>
      intro hi k j hj
      have hdk := qMatPow_dims C hsq k
      have h1 := hrow_shift (qMatPow C k) i' j hdk.1 hdk.2 hi hj
      change (qMatPow C (k + 1)).get i' j = (qMatPow C k).get (i' + 1) j at h1
      rw [← h1, ihi (by omega) (k + 1) j hj, show k + 1 + i' = k + (i' + 1) by omega]
  -- Row 0 identity: `(C^d).get 0 j + ∑_{r<d} A_r * (C^r).get 0 j = 0`
  have hch0 : ∀ j, j < d →
      (qMatPow C d).get 0 j + polyRatSum (fun r => A.getD r 0 * (qMatPow C r).get 0 j) d = 0 := by
    intro j hj
    rw [hpow_d0 j hj,
      polyRatSum_single (fun r => A.getD r 0 * (qMatPow C r).get 0 j) (idx := j) hj
        (fun r hr hne => by rw [hpow_row0 r hr j hj]; simp [Ne.symm hne])]
    rw [hpow_row0 j hj j hj]; simp; grind
  -- Multiply row 0 identity on the right by `C^t` to shift `(d + t)` and `(r + t)`!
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
        have hcomm := qMatPow_mul_right C hsq (k + u) 0 j (by omega) hj
        rw [show k + (u + 1) = k + u + 1 by omega, ← hcomm,
          qMatMul_get (by rw [hdk.2]) (by rw [hdk.1]; omega) hj, hdk.2, hrows]
      rw [hmul_r d]
      have hcon : polyRatSum (fun r => A.getD r 0 * (qMatPow C (r + (u + 1))).get 0 j) d =
          polyRatSum (fun l =>
            polyRatSum (fun r => A.getD r 0 * (qMatPow C (r + u)).get 0 l) d * C.get l j) d := by
        have h1 : polyRatSum (fun r => A.getD r 0 * (qMatPow C (r + (u + 1))).get 0 j) d =
            polyRatSum (fun r => polyRatSum (fun l =>
              A.getD r 0 * (qMatPow C (r + u)).get 0 l * C.get l j) d) d := by
          apply polyRatSum_congr; intro r _
          rw [hmul_r r, polyRatSum_mul_left]; apply polyRatSum_congr; intro l _; grind
        rw [h1, polyRatSum_swap]
        apply polyRatSum_congr; intro l _; rw [polyRatSum_mul_right]
      rw [hcon, ← polyRatSum_add]
      rw [polyRatSum_congr (g := fun _ => 0) (fun l hl => by
        have := ihu l hl; grind), polyRatSum_zero]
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
  have hAmon : qPolyIsMonic A := by
    have hnorm : qPolyIsNormal A := by unfold qPolyIsNormal A; rw [zPolyToQ_normalise, ← hmon.1]
    have hne : A ≠ [] := by
      cases h : p with
      | nil => exact absurd h hmon.2.1
      | cons _ _ => dsimp only [A, zPolyToQ]; simp [h]
    have hlead : qPolyLead A = 1 := by
      unfold qPolyLead; rw [← hnorm, polyLastD_eq_getD A 0 hne, hAlen]
      have hd_lt : d < p.length := by omega
      dsimp only [A, zPolyToQ]
      rw [list_getD_lt (by rw [List.length_map]; exact hd_lt), List.getElem_map,
        ← list_getD_lt hd_lt, ← zPolyLead_eq_getD hmon.1 hmon.2.1, hmon.2.2]
      rfl
    exact ⟨hnorm, hne, hlead⟩
  have hng := newtonGirard_eq_charpoly (M := C) rfl
  rw [companionMat_charpoly hAmon (by rw [hAlen]; exact hlen)] at hng
  have hCrows : C.rows = d := by
    change (zPolyToQ p).length - 1 = p.length - 1
    dsimp only [zPolyToQ]; rw [List.length_map]
  -- Extract Newton's identity for `1 ≤ k ≤ d` from `newtonGirardLoop`!
  have hng_coeff : ∀ k, 1 ≤ k → k ≤ d →
      let trP := fun r => qMatTrace (qMatPow C r)
      ((k : Nat) : Rat) * A.getD (d - k) 0 +
        polyRatSum (fun j => A.getD (d - (j + 1)) 0 * trP (k - 1 - j)) (k - 1) + trP k = 0 := by
    let trP := fun r => qMatTrace (qMatPow C r)
    -- `newtonGirardLoop trP rem r cs` prepends `rem` elements onto `cs` so at step `r`,
    -- the `r`-th head element `c_{d - r}` equals `-(∑_{j < r} cs[j] * trP (j + 1)) / r`!
    have hloop_get : ∀ (rem r : Nat) (cs : List Rat),
        rem + r = d + 1 → cs.length = r →
        (∀ idx, idx < r → cs.getD idx 0 = (newtonGirardLoop trP rem r cs).getD (rem + idx) 0) ∧
        (1 ≤ rem →
          (newtonGirardLoop trP rem r cs).getD (rem - 1) 0 =
            -(polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) r) / (r : Rat)) := by
      intro rem; induction rem with
      | zero =>
        intro r cs _ _
        exact ⟨fun idx _ => by simp [newtonGirardLoop], fun h => by omega⟩
      | succ rem' ih =>
        intro r cs hsum hcs
        simp only [newtonGirardLoop]
        let ck := -polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) r / (r : Rat)
        obtain ⟨h1, _⟩ := ih (r + 1) (ck :: cs) (by omega) (by simp [hcs])
        refine ⟨fun idx hidx => ?_, fun _ => ?_⟩
        · have hstep := h1 (idx + 1) (by omega)
          rw [show rem' + 1 + idx = rem' + (idx + 1) by omega]; exact hstep
        · have hstep := h1 0 (by omega)
          rw [Nat.add_sub_cancel]; dsimp only [ck] at hstep; simpa using hstep.symm
    intro k hk1 hkd
    have hget_ng : ∀ i, (newtonGirardLoop trP d 1 [1]).getD i 0 = A.getD i 0 := fun i => by
      have hng' := hng
      unfold newtonGirardPoly at hng'; rw [hCrows] at hng'
      rw [← qPolyNormalise_getD_nm]; exact congrArg (fun q => q.getD i 0) hng'
    -- Walk `k - 1` steps of `newtonGirardLoop trP d 1 [1]` to get `cs_k`!
    have hsplit_loop : ∀ (s : Nat), s ≤ d →
        ∃ cs : List Rat, cs.length = s + 1 ∧
          newtonGirardLoop trP d 1 [1] = newtonGirardLoop trP (d - s) (s + 1) cs ∧
          (∀ j, j ≤ s → cs.getD j 0 = A.getD (d - s + j) 0) := by
      intro s; induction s with
      | zero =>
        intro _; refine ⟨[1], rfl, rfl, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.sub_zero, Nat.add_zero, List.getD_cons_zero]
        have h1 := (hloop_get d 1 [1] (by omega) rfl).1 0 (by omega)
        rw [Nat.add_zero, hget_ng] at h1; exact h1
      | succ u ihu =>
        intro hud
        obtain ⟨cs, hlen_cs, heq_cs, hget_cs⟩ := ihu (by omega)
        have hrem_pos : d - u = (d - (u + 1)) + 1 := by omega
        rw [hrem_pos, newtonGirardLoop] at heq_cs
        let ck := -polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) (u + 1) / ((u + 1 : Nat) : Rat)
        refine ⟨ck :: cs, by simp [hlen_cs], heq_cs, fun j hj => ?_⟩
        cases j with
        | zero =>
          have h1 := (hloop_get (d - (u + 1)) (u + 2) (ck :: cs) (by omega)
            (by simp [hlen_cs])).1 0 (by omega)
          rw [Nat.add_zero, ← heq_cs, hget_ng] at h1
          simpa [Nat.add_zero] using h1
        | succ j' =>
          simp only [List.getD_cons_succ, hget_cs j' (by omega)]
          congr 1; omega
    obtain ⟨cs, hlen_cs, heq_cs, hget_cs⟩ := hsplit_loop (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at heq_cs hlen_cs
    have hstep := (hloop_get (d - (k - 1)) k cs (by omega) hlen_cs).2 (by omega)
    rw [show d - (k - 1) - 1 = d - k by omega, ← heq_cs, hget_ng] at hstep
    have hk_ne : ((k : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hk1)
    have hmul_k := congrArg (fun x => x * ((k : Nat) : Rat)) hstep
    rw [Rat.div_mul_cancel hk_ne] at hmul_k
    -- `k * A[d - k] = -∑_{j < k} cs[j] * trP (j + 1)`
    have hsum_split : polyRatSum (fun j => cs.getD j 0 * trP (j + 1)) k =
        polyRatSum (fun j => A.getD (d - (j + 1)) 0 * trP (k - 1 - j)) (k - 1) + trP k := by
      have hk1' : k = (k - 1) + 1 := by omega
      conv => lhs; rw [hk1']
      simp only [polyRatSum]
      have hlast : cs.getD (k - 1) 0 = 1 := by
        rw [hget_cs (k - 1) (Nat.le_refl _), show d - (k - 1) + (k - 1) = d by omega]
        have hl := hAmon.2.2; unfold qPolyLead at hl
        rw [← hAmon.1, polyLastD_eq_getD A 0 hAmon.2.1] at hl
        rwa [hAlen] at hl
      rw [hlast, Rat.one_mul, show k - 1 + 1 = k by omega]
      congr 1
      -- Reverse index `j ↦ (k - 2) - j` in `polyRatSum` of length `k - 1`
      have hrev : ∀ (n : Nat) (f : Nat → Rat),
          polyRatSum f n = polyRatSum (fun j => f (n - 1 - j)) n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ t iht =>
          intro f; simp only [polyRatSum]
          have h1 : polyRatSum (fun j => f (t - j)) t = polyRatSum (fun j => f (j + 1)) t := by
            rw [iht (fun j => f (j + 1))]
            apply polyRatSum_congr; intro j hj; congr 1; omega
          have hshift : ∀ (g : Nat → Rat) (m : Nat),
              g 0 + polyRatSum (fun j => g (j + 1)) m = polyRatSum g (m + 1) := by
            intro g m; induction m with
            | zero => simp only [polyRatSum]; grind
            | succ u ihu =>
              change g 0 + (polyRatSum (fun j => g (j + 1)) u + g (u + 1)) =
                polyRatSum g (u + 1) + g (u + 1); rw [← ihu]; grind
          rw [show t + 1 - 1 - t = 0 by omega]
          have hcon : polyRatSum (fun j => f (t + 1 - 1 - j)) t =
              polyRatSum (fun j => f (t - j)) t :=
            polyRatSum_congr fun j _ => by congr 1
          rw [hcon, h1, Rat.add_comm (polyRatSum (fun j => f (j + 1)) t) (f 0), hshift f t]; rfl
      rw [hrev (k - 1)]
      apply polyRatSum_congr; intro j hj
      rw [hget_cs (k - 1 - 1 - j) (by omega)]
      congr 1
      · congr 1; omega
      · congr 1; omega
    rw [hsum_split] at hmul_k
    grind
  -- Now prove `∀ k, (zPolyPowerSum p k : Rat) = qMatTrace (qMatPow C k)` by strong induction!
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
        · rw [list_getD_eq_zero_of_le (by simp; omega), list_getD_eq_zero_of_le (by omega)]; rfl
      by_cases hle : m' + 1 ≤ d
      · have hmin : min m' d = m' := Nat.min_eq_left (by omega)
        simp only [hle, ↓reduceIte, hmin]
        have hng_m := hng_coeff (m' + 1) (by omega) hle
        dsimp only at hng_m
        simp only [Nat.add_sub_cancel] at hng_m
        have hsum_eq : polyRatSum (fun j =>
            ((p.getD (d - (j + 1)) 0 * zPolyPowerSum p (m' - j) : Int) : Rat)) m' =
            polyRatSum (fun j => A.getD (d - (j + 1)) 0 * qMatTrace (qMatPow C (m' - j))) m' := by
          apply polyRatSum_congr; intro j hj
          rw [Rat.intCast_mul, hAget, ih (m' - j) (by omega)]
        rw [hsum_eq, ← hAget]; grind
      · have hmin : min m' d = d := Nat.min_eq_right (by omega)
        simp only [hle, ↓reduceIte, hmin, Rat.add_zero]
        -- Use Cayley–Hamilton multiplied by `C^(m' + 1 - d)` and take trace!
        let s := m' + 1 - d
        have hch := companionMat_cayley_hamilton (A := A) (by omega)
        dsimp only at hch
        have htr_ch : qMatTrace (qMatPow C (m' + 1)) +
            polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d = 0 := by
          -- Multiply `C^s` on the left of Cayley–Hamilton and sum diagonal entries!
          have hpow_add_mat : ∀ (u v : Nat) (i j : Nat), i < d → j < d →
              (qMatPow C (u + v)).get i j =
                polyRatSum (fun l => (qMatPow C u).get i l * (qMatPow C v).get l j) d := by
            intro u; induction u with
            | zero =>
              intro v i j hi hj
              have hdv := qMatPow_dims C rfl v
              rw [Nat.zero_add,
                polyRatSum_single (fun l => (qMatPow C 0).get i l * (qMatPow C v).get l j)
                  (idx := i) hi (fun l hl hne => by
                    dsimp only [qMatPow, qMatOne]; rw [hCrows, qMatOfFn_get d d _ hi hl]
                    simp [Ne.symm hne])]
              dsimp only [qMatPow, qMatOne]; rw [hCrows, qMatOfFn_get d d _ hi hi]; simp
            | succ t iht =>
              intro v i j hi hj
              have hdt := qMatPow_dims C rfl t
              have hdv := qMatPow_dims C rfl v
              have hdtv := qMatPow_dims C rfl (t + v)
              rw [Nat.succ_add]
              change (qMatMul C (qMatPow C (t + v))).get i j = _
              rw [qMatMul_get (by rw [hdtv.1]; rfl) (by rw [hCrows]; exact hi)
                (by rw [hdtv.2, hCrows]; exact hj), show C.cols = d from hCrows]
              have h1 : polyRatSum (fun r => C.get i r * (qMatPow C (t + v)).get r j) d =
                  polyRatSum (fun r => polyRatSum (fun l =>
                    C.get i r * (qMatPow C t).get r l * (qMatPow C v).get l j) d) d := by
                apply polyRatSum_congr; intro r hr
                rw [iht v r j hr hj, polyRatSum_mul_left]; apply polyRatSum_congr; intro l _; grind
              rw [h1, polyRatSum_swap]
              apply polyRatSum_congr; intro l hl
              rw [← polyRatSum_mul_right]
              congr 1
              change _ = (qMatMul C (qMatPow C t)).get i l
              rw [qMatMul_get (by rw [hdt.1]; rfl) (by rw [hCrows]; exact hi)
                (by rw [hdt.2, hCrows]; exact hl), show C.cols = d from hCrows]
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
              rw [show m' + 1 = s + d by omega]; exact hpow_add_mat s d i i hi hi
            have hL2 : polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d =
                polyRatSum (fun i => polyRatSum (fun l => (qMatPow C s).get i l *
                  polyRatSum (fun r => A.getD r 0 * (qMatPow C r).get l i) d) d) d := by
              have h1 : polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d =
                  polyRatSum (fun r => polyRatSum (fun i => polyRatSum (fun l =>
                    A.getD r 0 * ((qMatPow C s).get i l * (qMatPow C r).get l i)) d) d) d := by
                apply polyRatSum_congr; intro r _
                unfold qMatTrace; rw [(qMatPow_dims C rfl (r + s)).1, hCrows, polyRatSum_mul_left]
                apply polyRatSum_congr; intro i hi
                rw [Nat.add_comm r s, hpow_add_mat s r i i hi hi, polyRatSum_mul_left]
              rw [h1, polyRatSum_swap]
              apply polyRatSum_congr; intro i _
              rw [polyRatSum_swap]
              apply polyRatSum_congr; intro l _
              rw [polyRatSum_mul_left]; apply polyRatSum_congr; intro r _; grind
            rw [hL1, hL2, ← polyRatSum_add]
            apply polyRatSum_congr; intro i _; rw [← polyRatSum_add]
            apply polyRatSum_congr; intro l _; grind
          rw [hsum_tr, polyRatSum_congr (g := fun _ => 0) (fun i hi => by
            rw [polyRatSum_congr (g := fun _ => 0) (fun l hl => by
              have := hch l i (by rw [hAlen]; exact hl) (by rw [hAlen]; exact hi)
              rw [show A.length - 1 = d by rw [hAlen]] at this; rw [this, Rat.mul_zero]),
              polyRatSum_zero]), polyRatSum_zero]
        -- Reindex `r ∈ [0, d)` to `j = d - 1 - r ∈ [0, d)`
        have hsum_eq : polyRatSum (fun j =>
            ((p.getD (d - (j + 1)) 0 * zPolyPowerSum p (m' - j) : Int) : Rat)) d =
            polyRatSum (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s))) d := by
          have hrev : ∀ (n : Nat) (f : Nat → Rat),
              polyRatSum f n = polyRatSum (fun j => f (n - 1 - j)) n := by
            intro n; induction n with
            | zero => intro _; rfl
            | succ t iht =>
              intro f; simp only [polyRatSum]
              have h1 : polyRatSum (fun j => f (t - j)) t = polyRatSum (fun j => f (j + 1)) t := by
                rw [iht (fun j => f (j + 1))]; apply polyRatSum_congr; intro j hj; congr 1; omega
              have hshift : ∀ (g : Nat → Rat) (u : Nat),
                  g 0 + polyRatSum (fun j => g (j + 1)) u = polyRatSum g (u + 1) := by
                intro g u; induction u with
                | zero => simp only [polyRatSum]; grind
                | succ w ihw =>
                  change g 0 + (polyRatSum (fun j => g (j + 1)) w + g (w + 1)) =
                    polyRatSum g (w + 1) + g (w + 1); rw [← ihw]; grind
              rw [show t + 1 - 1 - t = 0 by omega]
              have hcon : polyRatSum (fun j => f (t + 1 - 1 - j)) t =
                  polyRatSum (fun j => f (t - j)) t := polyRatSum_congr fun j _ => by congr 1
              rw [hcon, h1, Rat.add_comm (polyRatSum (fun j => f (j + 1)) t) (f 0), hshift f t]
              rfl
          rw [hrev d (fun r => A.getD r 0 * qMatTrace (qMatPow C (r + s)))]
          apply polyRatSum_congr; intro j hj
          rw [Rat.intCast_mul, ih (m' - j) (by omega), hAget]
          congr 1
          · congr 2; omega
          · congr 2; dsimp only [s, d]; omega
        rw [hsum_eq]; grind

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
    exact poly_int_of_rat_add (ih fun k hk => hf k (by omega)) (hf m (by omega)) i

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
      poly_int_of_rat_mul (h 0 j (by omega) hj) (ih fun i j' hi hj' => by
        unfold matMinor; simp only [Nat.not_lt_zero, ↓reduceIte]
        apply h (i + 1) _ (by omega); split <;> omega) k
    obtain ⟨zm, hzm⟩ := hmul
    by_cases h2 : j % 2 = 0
    · exact ⟨zm, by simp only [h2, ↓reduceIte, Rat.one_mul]; exact hzm⟩
    · exact ⟨-zm, by simp only [h2, ↓reduceIte, Rat.intCast_neg]; rw [hzm]; grind⟩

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
    · exact ⟨0, by dsimp only [zPolyToQ]; rw [list_getD_eq_zero_of_le (by simp; omega)]; rfl⟩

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
    obtain ⟨z1, hz1⟩ := ih (by omega)
    obtain ⟨za, hza⟩ := hA i m hi (by omega)
    obtain ⟨zb, hzb⟩ := hB m j (by omega) hj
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
    | zero => dsimp only [FmpqMat.ofFn] at hr; rw [h, Nat.mul_zero] at hr; omega
    | succ _ => omega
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
    | zero => dsimp only [FmpqMat.ofFn] at hr; rw [h, Nat.mul_zero] at hr; omega
    | succ _ => omega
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
  have hng := newtonGirard_eq_charpoly hsq
  have hget_ng : ∀ i, (newtonGirardLoop (fun k => qMatTrace (qMatPow M k)) n 1 [1]).getD i 0 =
      (charpoly M).getD i 0 := fun i => by
    rw [← hng]; unfold newtonGirardPoly; exact (qPolyNormalise_getD_nm _ i).symm
  -- Step-by-step induction matching `out[n - k]` to `(charpoly M).getD (n - k) 0`!
  have hloop_get : ∀ (rem r : Nat) (cs : List Rat),
      rem + r = n + 1 → cs.length = r →
      (∀ idx, idx < r →
        cs.getD idx 0 =
          (newtonGirardLoop (fun k => qMatTrace (qMatPow M k)) rem r cs).getD (rem + idx) 0) ∧
      (1 ≤ rem →
        (newtonGirardLoop (fun k => qMatTrace (qMatPow M k)) rem r cs).getD (rem - 1) 0 =
          -(polyRatSum (fun j => cs.getD j 0 * qMatTrace (qMatPow M (j + 1))) r) / (r : Rat)) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _; exact ⟨fun _ _ => by simp [newtonGirardLoop], fun h => by omega⟩
    | succ rem' ih =>
      intro r cs hsum hcs
      simp only [newtonGirardLoop]
      let ck := -polyRatSum (fun j => cs.getD j 0 * qMatTrace (qMatPow M (j + 1))) r / (r : Rat)
      obtain ⟨h1, _⟩ := ih (r + 1) (ck :: cs) (by omega) (by simp [hcs])
      exact ⟨fun idx hidx => by
        rw [show rem' + 1 + idx = rem' + (idx + 1) by omega]; exact h1 (idx + 1) (by omega),
        fun _ => by
          rw [Nat.add_sub_cancel]; have := (h1 0 (by omega)).symm
          dsimp only [ck] at this; simpa using this⟩
  have hmatch : ∀ k, k ≤ n → (out.getD (n - k) 0 : Rat) = (charpoly M).getD (n - k) 0 := by
    intro k; induction k using Nat.strongRecOn with
    | ind m ih =>
      intro hmn
      cases m with
      | zero =>
        rw [Nat.sub_zero, hout_lead, ← hget_ng]
        have := (hloop_get n 1 [1] (by omega) rfl).1 0 (by omega)
        simpa using this
      | succ m' =>
        have hstep_cs : ∃ cs : List Rat, cs.length = m' + 1 ∧
            newtonGirardLoop (fun r => qMatTrace (qMatPow M r)) n 1 [1] =
              newtonGirardLoop (fun r => qMatTrace (qMatPow M r)) (n - m') (m' + 1) cs ∧
            (∀ j, j ≤ m' → cs.getD j 0 = (charpoly M).getD (n - m' + j) 0) := by
          suffices ∀ s, s ≤ n → ∃ cs : List Rat, cs.length = s + 1 ∧
              newtonGirardLoop (fun r => qMatTrace (qMatPow M r)) n 1 [1] =
                newtonGirardLoop (fun r => qMatTrace (qMatPow M r)) (n - s) (s + 1) cs ∧
              (∀ j, j ≤ s → cs.getD j 0 = (charpoly M).getD (n - s + j) 0) from
            this m' (by omega)
          intro s; induction s with
          | zero =>
            intro _; refine ⟨[1], rfl, rfl, fun j hj => ?_⟩
            have : j = 0 := by omega
            subst this
            have := (hloop_get n 1 [1] (by omega) rfl).1 0 (by omega)
            rw [Nat.add_zero, hget_ng] at this; simpa using this
          | succ u ihu =>
            intro hun
            obtain ⟨cs, hlen_cs, heq_cs, hget_cs⟩ := ihu (by omega)
            have hrem_pos : n - u = (n - (u + 1)) + 1 := by omega
            rw [hrem_pos, newtonGirardLoop] at heq_cs
            let ck := -polyRatSum (fun j => cs.getD j 0 * qMatTrace (qMatPow M (j + 1))) (u + 1) /
              ((u + 1 : Nat) : Rat)
            refine ⟨ck :: cs, by simp [hlen_cs], heq_cs, fun j hj => ?_⟩
            cases j with
            | zero =>
              have h1 := (hloop_get (n - (u + 1)) (u + 2) (ck :: cs) (by omega)
                (by simp [hlen_cs])).1 0 (by omega)
              rw [Nat.add_zero, ← heq_cs, hget_ng] at h1; simpa using h1
            | succ j' =>
              simp only [List.getD_cons_succ, hget_cs j' (by omega)]; congr 1; omega
        obtain ⟨cs, hlen_cs, heq_cs, hget_cs⟩ := hstep_cs
        have hrec_q := (hloop_get (n - m') (m' + 1) cs (by omega) hlen_cs).2 (by omega)
        rw [show n - m' - 1 = n - (m' + 1) by omega, ← heq_cs, hget_ng] at hrec_q
        obtain ⟨z, hz⟩ := charpoly_isInt hsq hint (n - (m' + 1))
        let acc := ps.getD (m' + 1) 0 +
          intSum (fun j => out.getD (n - (j + 1)) 0 * ps.getD (m' + 1 - (j + 1)) 0) m'
        have hacc_eq : (acc : Rat) =
            polyRatSum (fun j => cs.getD j 0 * qMatTrace (qMatPow M (j + 1))) (m' + 1) := by
          dsimp only [acc]; rw [Rat.intCast_add, intSum_cast_rat, hps (m' + 1) hmn]
          simp only [polyRatSum]
          have hlast : cs.getD m' 0 = 1 := by
            rw [hget_cs m' (Nat.le_refl _), show n - m' + m' = n by omega, ← hget_ng]
            have := (hloop_get n 1 [1] (by omega) rfl).1 0 (by omega); simpa using this.symm
          rw [hlast, Rat.one_mul, Rat.add_comm]
          congr 1
          have hrev : ∀ (t : Nat) (f : Nat → Rat),
              polyRatSum f t = polyRatSum (fun j => f (t - 1 - j)) t := by
            intro t; induction t with
            | zero => intro _; rfl
            | succ u ihu =>
              intro f; simp only [polyRatSum]
              have h1 : polyRatSum (fun j => f (u - j)) u = polyRatSum (fun j => f (j + 1)) u := by
                rw [ihu (fun j => f (j + 1))]; apply polyRatSum_congr; intro j hj; congr 1; omega
              have hshift : ∀ (g : Nat → Rat) (w : Nat),
                  g 0 + polyRatSum (fun j => g (j + 1)) w = polyRatSum g (w + 1) := by
                intro g w; induction w with
                | zero => simp only [polyRatSum]; grind
                | succ v ihv =>
                  change g 0 + (polyRatSum (fun j => g (j + 1)) v + g (v + 1)) =
                    polyRatSum g (v + 1) + g (v + 1); rw [← ihv]; grind
              rw [show u + 1 - 1 - u = 0 by omega]
              have hcon : polyRatSum (fun j => f (u + 1 - 1 - j)) u =
                  polyRatSum (fun j => f (u - j)) u := polyRatSum_congr fun j _ => by congr 1
              rw [hcon, h1, Rat.add_comm (polyRatSum (fun j => f (j + 1)) u) (f 0), hshift f u]
              rfl
          rw [hrev m' (fun j => cs.getD j 0 * qMatTrace (qMatPow M (j + 1)))]
          apply polyRatSum_congr; intro j hj
          rw [Rat.intCast_mul, ih (j + 1) (by omega) (by omega), hps (m' + 1 - (j + 1)) (by omega),
            hget_cs (m' - 1 - j) (by omega)]
          congr 1
          · congr 1; omega
          · congr 2; omega
        rw [hz, ← hacc_eq] at hrec_q
        have hm1_ne : ((m' + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
        have hmul_z := congrArg (· * ((m' + 1 : Nat) : Rat)) hrec_q
        rw [Rat.div_mul_cancel hm1_ne, ← Rat.intCast_neg, ← Rat.intCast_natCast, ← Rat.intCast_mul]
          at hmul_z
        have hz_int : z * ((m' + 1 : Nat) : Int) = -acc := Rat.intCast_inj.mp hmul_z
        have hed : (-acc).ediv ((m' + 1 : Nat) : Int) = z := by
          rw [← hz_int]
          change (z * ((m' + 1 : Nat) : Int)) / ((m' + 1 : Nat) : Int) = z
          exact Int.mul_ediv_cancel z (by omega)
        have hout_m := hout_rec (m' + 1) (by omega) hmn
        dsimp only at hout_m
        change (out.getD (n - (m' + 1)) 0 : Rat) = _
        rw [hout_m]
        change (((-acc).ediv ((m' + 1 : Nat) : Int)) : Rat) = _
        rw [hed, ← hz]
  -- `zPolyToQ out` and `charpoly M` are both normalized and agree at every index!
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
        (newtonGirardLoop (fun k => qMatTrace (qMatPow M k)) rem r cs).length =
          rem + cs.length := by
      intro rem; induction rem with
      | zero => intro _ _; simp [newtonGirardLoop]
      | succ rem' ih => intro r cs; simp only [newtonGirardLoop, ih]; simp; omega
    rw [← hget_ng]
    exact list_getD_eq_zero_of_le (by rw [hlen_loop]; simp; omega)
  have hget_all : ∀ i, (zPolyToQ out).getD i 0 = (charpoly M).getD i 0 := by
    intro i
    by_cases hi : i ≤ n
    · have hout_q : (zPolyToQ out).getD i 0 = (out.getD i 0 : Rat) := by
        dsimp only [zPolyToQ]; rw [list_getD_lt (by simp; omega), List.getElem_map,
          list_getD_lt (by omega)]
      rw [hout_q, show i = n - (n - i) by omega]
      exact hmatch (n - i) (by omega)
    · rw [list_getD_eq_zero_of_le (by simp [zPolyToQ, hout_len]; omega), hcp_gt i (by omega)]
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
  -- For ANY `p : FmpzPoly`, `evalMatPoly C p p.length` depends only on `p mod monic`!
  -- Actually simpler: prove `evalMatPoly C p n` is a ring homomorphism from `Z[x]/(monic)`!
  intro d C
  have hsq : C.rows = C.cols := rfl
  have hCrows : C.rows = d := by
    change (zPolyToQ monic).length - 1 = monic.length - 1
    dsimp only [zPolyToQ]; rw [List.length_map]
  have hch := companionMat_cayley_hamilton (A := zPolyToQ monic) (by simp [zPolyToQ]; omega)
  dsimp only at hch
  -- Full entrywise ring homomorphism for `evalMatPolyN C p n` (sum up to any `n ≥ p.length`)!
  let ev (p : FmpzPoly) (n : Nat) (i j : Nat) : Rat :=
    polyRatSum (fun k => (p.getD k 0 : Rat) * (qMatPow C k).get i j) n
  have hev_pad : ∀ p n1 n2 i j, p.length ≤ n1 → n1 ≤ n2 → ev p n1 i j = ev p n2 i j := by
    intro p n1 n2 i j hp1 h12; induction n2 with
    | zero =>
      have : n1 = 0 := by omega
      subst this; rfl
    | succ t iht =>
      by_cases h1t : n1 ≤ t
      · dsimp only [ev] at iht ⊢; simp only [polyRatSum]
        rw [list_getD_eq_zero_of_le (by omega), Rat.intCast_zero, Rat.zero_mul, Rat.add_zero]
        exact iht h1t
      · have : t + 1 = n1 := by omega
        rw [this]
  -- `ev monic (d + 1) i j = 0` by Cayley–Hamilton!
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
    have h1 := hch i j (by simp [zPolyToQ]; omega) (by simp [zPolyToQ]; omega)
    have hlenQ : (zPolyToQ monic).length - 1 = d := by
      dsimp only [zPolyToQ, d]; rw [List.length_map]
    rwa [hlenQ] at h1
  -- `ev (zPolyMul u v) = ev u * ev v`!
  have hpow_add_mat : ∀ (u v : Nat) (i j : Nat), i < d → j < d →
      (qMatPow C (u + v)).get i j =
        polyRatSum (fun l => (qMatPow C u).get i l * (qMatPow C v).get l j) d := by
    intro u; induction u with
    | zero =>
      intro v i j hi hj
      rw [Nat.zero_add,
        polyRatSum_single (fun l => (qMatPow C 0).get i l * (qMatPow C v).get l j) (idx := i) hi
          (fun l hl hne => by
            dsimp only [qMatPow, qMatOne]; rw [hCrows, qMatOfFn_get d d _ hi hl]
            simp [Ne.symm hne])]
      dsimp only [qMatPow, qMatOne]; rw [hCrows, qMatOfFn_get d d _ hi hi]; simp
    | succ t iht =>
      intro v i j hi hj
      have hdt := qMatPow_dims C rfl t
      have hdtv := qMatPow_dims C rfl (t + v)
      rw [Nat.succ_add]; change (qMatMul C (qMatPow C (t + v))).get i j = _
      rw [qMatMul_get (by rw [hdtv.1]; rfl) (by rw [hCrows]; exact hi)
        (by rw [hdtv.2, hCrows]; exact hj), ← hsq, hCrows]
      have h1 : polyRatSum (fun w => C.get i w * (qMatPow C (t + v)).get w j) d =
          polyRatSum (fun w => polyRatSum (fun l =>
            C.get i w * (qMatPow C t).get w l * (qMatPow C v).get l j) d) d := by
        apply polyRatSum_congr; intro w hw
        rw [iht v w j hw hj, polyRatSum_mul_left]; apply polyRatSum_congr; intro l _; grind
      rw [h1, polyRatSum_swap]; apply polyRatSum_congr; intro l hl
      rw [← polyRatSum_mul_right]; congr 1
      change _ = (qMatMul C (qMatPow C t)).get i l
      rw [qMatMul_get (by rw [hdt.1]; rfl) (by rw [hCrows]; exact hi)
        (by rw [hdt.2, hCrows]; exact hl), ← hsq, hCrows]
  have hev_mul : ∀ (u v : FmpzPoly) (nu nv : Nat),
      u.length ≤ nu → v.length ≤ nv → ∀ i j, i < d → j < d →
      ev (zPolyMul u v) (nu + nv) i j =
        polyRatSum (fun l => ev u nu i l * ev v nv l j) d := by
    intro u v nu nv hu hv i j hi hj
    dsimp only [ev]
    -- Expand RHS into double sum over `(s < nu, t < nv)`, group by `k = s + t`!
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
        rw [polyRatSum_mul_left]; apply polyRatSum_congr; intro t _; grind
      rw [h1, polyRatSum_swap]
      apply polyRatSum_congr; intro s _
      rw [polyRatSum_swap]
      apply polyRatSum_congr; intro t _
      rw [← polyRatSum_mul_left, ← hpow_add_mat s t i j hi hj]
    rw [hR]
    -- Expand LHS using `zPolyMul_getD`
    have hL : polyRatSum (fun k => ((zPolyMul u v).getD k 0 : Rat) * (qMatPow C k).get i j)
          (nu + nv) =
        polyRatSum (fun k => polyRatSum (fun s =>
          (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j) (k + 1))
          (nu + nv) := by
      apply polyRatSum_congr; intro k _
      rw [zPolyMul_getD, intSum_cast_rat, polyRatSum_mul_right]
      apply polyRatSum_congr; intro s _; rw [Rat.intCast_mul]
    rw [hL]
    -- Both sides equal `∑_{s < nu} ∑_{t < nv} u[s]*v[t]*C^{s+t}[i,j]`: pad inner sum and swap!
    have hpad_s : polyRatSum (fun k => polyRatSum (fun s =>
          (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j) (k + 1))
          (nu + nv) =
        polyRatSum (fun k => polyRatSum (fun s =>
          if s ≤ k then (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j
          else 0) nu) (nu + nv) := by
      apply polyRatSum_congr; intro k hk
      let lim := max (k + 1) nu
      have hpad : ∀ (f : Nat → Rat) (a b : Nat), a ≤ b → (∀ x, a ≤ x → x < b → f x = 0) →
          polyRatSum f a = polyRatSum f b := by
        intro f a b hab hz; induction b with
        | zero =>
          have : a = 0 := by omega
          subst this; rfl
        | succ w ihw =>
          by_cases haw : a ≤ w
          · simp only [polyRatSum, hz w haw (by omega), Rat.add_zero]
            exact ihw haw (fun x h1 h2 => hz x h1 (by omega))
          · have : w + 1 = a := by omega
            rw [this]
      rw [show polyRatSum (fun s => (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) *
            (qMatPow C k).get i j) (k + 1) =
          polyRatSum (fun s => if s ≤ k then
            (u.getD s 0 : Rat) * (v.getD (k - s) 0 : Rat) * (qMatPow C k).get i j else 0) (k + 1)
          from polyRatSum_congr fun s hs => by simp [show s ≤ k by omega]]
      rw [hpad _ (k + 1) lim (Nat.le_max_left _ _) (fun s hs _ => by simp [show ¬ s ≤ k by omega])]
      symm
      rw [hpad _ nu lim (Nat.le_max_right _ _) (fun s hs _ => by
        split
        · rw [list_getD_eq_zero_of_le (by omega)]; simp
        · rfl)]
    rw [hpad_s, polyRatSum_swap]
    apply polyRatSum_congr; intro s hs
    -- Shift index `k = s + t` (since `v[t] = 0` for `t ≥ nv`)!
    have hshift_sum : ∀ (f : Nat → Rat) (m1 m2 : Nat),
        (∀ t, m2 ≤ t → f t = 0) → s + m2 ≤ m1 →
        polyRatSum (fun k => if s ≤ k then f (k - s) else 0) m1 = polyRatSum f m2 := by
      intro f m1 m2 hfz hle
      have hpad_hi : ∀ w, s + m2 ≤ w →
          polyRatSum (fun k => if s ≤ k then f (k - s) else 0) w =
          polyRatSum (fun k => if s ≤ k then f (k - s) else 0) (s + m2) := by
        intro w; induction w with
        | zero =>
          intro h
          have : s + m2 = 0 := by omega
          rw [this]
        | succ w' ihw =>
          intro hw
          by_cases hsw : s + m2 ≤ w'
          · simp only [polyRatSum]
            have h0 : (if s ≤ w' then f (w' - s) else 0) = 0 := by
              split
              · exact hfz (w' - s) (by omega)
              · rfl
            rw [h0, Rat.add_zero]; exact ihw hsw
          · have : w' + 1 = s + m2 := by omega
            rw [this]
      rw [hpad_hi m1 hle]
      clear hpad_hi hfz hle
      induction m2 with
      | zero =>
        rw [Nat.add_zero, polyRatSum_congr (g := fun _ => 0) (fun k hk => by
          simp [show ¬ s ≤ k by omega]), polyRatSum_zero]; rfl
      | succ u ihu =>
        rw [Nat.add_succ]; simp only [polyRatSum, show s ≤ s + u by omega, ↓reduceIte,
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
      (fun t ht => by rw [list_getD_eq_zero_of_le (l := v) (by omega)]; simp) (by omega)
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
      · rw [(zPolyMul_eq_zero_iff a b).mpr (Or.inl ha0)]; simp
      · by_cases hb0 : zPolyNormalise b = []
        · rw [(zPolyMul_eq_zero_iff a b).mpr (Or.inr hb0)]; simp
        · rw [← zPolyMul_normalise_left, ← zPolyMul_normalise_right]
          have hml := (zPolyMul_lead_length (zPolyIsNormal_normalise a) (zPolyIsNormal_normalise b)
            ha0 hb0).1
          have hna := zPolyNormalise_length_le a
          have hnb := zPolyNormalise_length_le b
          omega
    exact hev_pad _ _ _ i j hlen_ab (Nat.le_max_left _ _)
  rw [h1, hmod]
  have hadd_ev : ev (zPolyAdd (zPolyMul q monic) r) N i j =
      ev (zPolyMul q monic) N i j + ev r N i j := by
    dsimp only [ev]; rw [← polyRatSum_add]
    apply polyRatSum_congr; intro k _
    rw [zPolyAdd_getD, Rat.intCast_add]; grind
  rw [hadd_ev]
  have hqm0 : ev (zPolyMul q monic) N i j = 0 := by
    have hqm_len : (zPolyMul q monic).length ≤ q.length + (d + 1) := by
      by_cases hq0 : zPolyNormalise q = []
      · rw [(zPolyMul_eq_zero_iff q monic).mpr (Or.inl hq0)]; simp
      · rw [← zPolyMul_normalise_left]
        have hml := (zPolyMul_lead_length (zPolyIsNormal_normalise q) hmon.1 hq0 hmon.2.1).1
        have hnq := zPolyNormalise_length_le q
        omega
    rw [← hev_pad _ (q.length + (d + 1)) N i j hqm_len
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]
    rw [hev_mul q monic q.length (d + 1) (Nat.le_refl _) (by omega) i j hi hj]
    rw [polyRatSum_congr (g := fun _ => 0) (fun l hl => by
      rw [hev_monic l j hl hj, Rat.mul_zero]), polyRatSum_zero]
  rw [hqm0, Rat.zero_add, ← hev_pad r d N i j hr_len (by omega)]

/-- **Composed-Pow Root Preservation (`composedPow_monic_root`):**
If `rz` satisfies `zPolyToQ rz = charpoly (qMatPow (companionMat (zPolyToQ monic)) e)`,
then every complex root `α` of `monic` yields `rz(α^e) = 0`! -/
public theorem composedPow_monic_root {monic rz : FmpzPoly} {e : Nat} {α : CComplex}
    (hmon : zPolyIsMonic monic) (hlen : 2 ≤ monic.length)
    (hrz : zPolyToQ rz = charpoly (qMatPow (companionMat (zPolyToQ monic)) e))
    (hroot : evalZPolyComplex monic α = (0, 0)) :
    evalZPolyComplex rz (α ^ e) = (0, 0) := by
  have hAmon : qPolyIsMonic (zPolyToQ monic) := by
    have hnorm : qPolyIsNormal (zPolyToQ monic) := by
      unfold qPolyIsNormal; rw [zPolyToQ_normalise, ← hmon.1]
    have hne : zPolyToQ monic ≠ [] := by
      cases h : monic with | nil => exact absurd h hmon.2.1 | cons _ _ => simp [zPolyToQ]
    have hlead : qPolyLead (zPolyToQ monic) = 1 := by
      unfold qPolyLead; rw [← hnorm, polyLastD_eq_getD _ 0 hne]
      dsimp only [zPolyToQ]; rw [List.length_map]
      rw [list_getD_lt (by rw [List.length_map]; omega), List.getElem_map,
        ← list_getD_lt (by omega), ← zPolyLead_eq_getD hmon.1 hmon.2.1, hmon.2.2]; rfl
    exact ⟨hnorm, hne, hlead⟩
  rw [evalZPolyComplex_eq_evalQPolyComplex, hrz]
  exact companionPow_root hAmon (by simp [zPolyToQ]; omega)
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
  have mkMonic : ∀ p : FmpzPoly, zPolyIsMonic p → 2 ≤ p.length → qPolyIsMonic (zPolyToQ p) := by
    intro p hp hpl
    have hnorm : qPolyIsNormal (zPolyToQ p) := by
      unfold qPolyIsNormal; rw [zPolyToQ_normalise, ← hp.1]
    have hne : zPolyToQ p ≠ [] := by
      cases h : p with | nil => exact absurd h hp.2.1 | cons _ _ => simp [zPolyToQ]
    have hlead : qPolyLead (zPolyToQ p) = 1 := by
      unfold qPolyLead; rw [← hnorm, polyLastD_eq_getD _ 0 hne]
      dsimp only [zPolyToQ]; rw [List.length_map]
      rw [list_getD_lt (by rw [List.length_map]; omega), List.getElem_map,
        ← list_getD_lt (by omega), ← zPolyLead_eq_getD hp.1 hp.2.1, hp.2.2]; rfl
    exact ⟨hnorm, hne, hlead⟩
  have hAm := mkMonic pa hA hAlen
  have hBm := mkMonic pb hB hBlen
  constructor
  · intro hsum; rw [evalZPolyComplex_eq_evalQPolyComplex, hsum]
    exact composedSum_root hAm (by simp [zPolyToQ]; omega) hBm (by simp [zPolyToQ]; omega)
      (by rwa [← evalZPolyComplex_eq_evalQPolyComplex])
      (by rwa [← evalZPolyComplex_eq_evalQPolyComplex])
  · intro hprod; rw [evalZPolyComplex_eq_evalQPolyComplex, hprod]
    exact composedProd_root hAm (by simp [zPolyToQ]; omega) hBm (by simp [zPolyToQ]; omega)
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
