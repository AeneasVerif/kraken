/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.CaCert
public import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Mathematical Soundness Bridge for `Flint/Src/CaCert.lean` (`Flint/Proofs/CaCertMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) theorems lifting `CaCertExecValid inWs` (certified by the
verified native C0 checker `flint_ca_cert_exec`) directly to exact mathematical theorems in
`CReal` / `CComplex`:
* `phiPowRef_eq_exFib`: `(phiPowRef 0 1 n) = (exFib (n - 1), exFib n)` (for `n ≥ 1`), connecting
  Op `0` directly to `binet_exact_all` (`φ^n - ψ^n = expZ * √5`)
* `ziPowRef_eq_cPow`: exact correspondence between `ziPowRef` in `ℤ[i]` and `CComplex.cPow`
* `zPolyEvalHomogRef_eq_evalQPoly`: homogeneous `BigInt` evaluation equals `den^n * P(num/den)`,
  connecting Op `3` directly to `hilbert_vieta_cert_of_disjoint_ivt` (exact eigenvalues + Vieta
  trace/determinant + `CaFieldRef.Valid`)
* `zPolyMulCoeff_eval_eq`: Op `4` (`A = B * Q`) implies `evalZPolyC A z = evalZPolyC B z *
  evalZPolyC Q z` (certifying cyclotomic `Φ_N ∣ (x^N - 1)` -> `dft_orthogonality_zero`)
* `caCertBallNonzero_sound`: Op `5` certifies `¬ Ref.inBall 0 b`, hence `∀ x ∈ b, x ≠ 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. `ℤ[φ]` Binary Powering (`binet.c`) -/

public theorem phiMulRef_comm (u1 v1 u2 v2 : Int) :
    phiMulRef u1 v1 u2 v2 = phiMulRef u2 v2 u1 v1 := by
  unfold phiMulRef; exact Prod.ext (by grind) (by grind)

public theorem phiMulRef_assoc (u1 v1 u2 v2 u3 v3 : Int) :
    let p := phiMulRef u1 v1 u2 v2
    let q := phiMulRef u2 v2 u3 v3
    phiMulRef p.1 p.2 u3 v3 = phiMulRef u1 v1 q.1 q.2 := by
  dsimp only [phiMulRef]
  refine Prod.ext ?_ ?_ <;> grind

public theorem phiPowRef_add (u v : Int) (m n : Nat) :
    let pm := phiPowRef u v m
    let pn := phiPowRef u v n
    phiPowRef u v (m + n) = phiMulRef pm.1 pm.2 pn.1 pn.2 := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, phiPowRef, phiMulRef]
    refine Prod.ext ?_ ?_ <;> grind
  | succ k ih =>
    change phiPowRef u v ((m + k) + 1) = _
    simp only [phiPowRef]
    rw [ih]
    exact phiMulRef_assoc (phiPowRef u v m).1 (phiPowRef u v m).2
      (phiPowRef u v k).1 (phiPowRef u v k).2 u v

/-- Exact Fibonacci recurrence in `ℤ[φ]`: `(0 + φ)^n = F_{n-1} + F_n * φ`. -/
public theorem phiPowRef_eq_exFib (n : Nat) :
    (phiPowRef 0 1 n).2 = (exFib n : Int) ∧
    (phiPowRef 0 1 (n + 1)).1 = (exFib n : Int) ∧
    (phiPowRef 0 1 (n + 1)).2 = (exFib (n + 1) : Int) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨_, h1, h2⟩
    refine ⟨h2, ?_, ?_⟩
    · change (phiMulRef (phiPowRef 0 1 (k + 1)).1 (phiPowRef 0 1 (k + 1)).2 0 1).1 = _
      unfold phiMulRef; rw [h2]; omega
    · change (phiMulRef (phiPowRef 0 1 (k + 1)).1 (phiPowRef 0 1 (k + 1)).2 0 1).2 = _
      unfold phiMulRef; simp only [exFib]; rw [h1, h2]; omega

/-- End-to-end Binet certificate soundness: Op `0` valid implies `φ^n - ψ^n = expZ * √5` in `ℝ`. -/
public theorem caCertBinet_sound {n : Nat} {expZ : Int}
    (h : (phiPowRef 0 1 n).2 = expZ) :
    let s5 := cSqrt (CReal.ofRat 5)
    let phi := CReal.ofRat (1 / 2) * (1 + s5)
    let psi := CReal.ofRat (1 / 2) * (1 - s5)
    CReal.pow phi n - CReal.pow psi n = CReal.ofRat (expZ : Rat) * s5 := by
  have heq : expZ = (exFib n : Int) := h.symm.trans (phiPowRef_eq_exFib n).1
  subst heq
  simpa [Rat.intCast_natCast] using (binet_exact_all n).1

/-! ## 2. Gaussian Integer Powering (`machin.c`) -/

public theorem ziMulRef_assoc (a1 b1 a2 b2 a3 b3 : Int) :
    let p := ziMulRef a1 b1 a2 b2
    let q := ziMulRef a2 b2 a3 b3
    ziMulRef p.1 p.2 a3 b3 = ziMulRef a1 b1 q.1 q.2 := by
  dsimp only [ziMulRef]
  refine Prod.ext ?_ ?_ <;> grind

public theorem ziPowRef_add (a b : Int) (m n : Nat) :
    let pm := ziPowRef a b m
    let pn := ziPowRef a b n
    ziPowRef a b (m + n) = ziMulRef pm.1 pm.2 pn.1 pn.2 := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, ziPowRef, ziMulRef]
    refine Prod.ext ?_ ?_ <;> grind
  | succ k ih =>
    change ziPowRef a b ((m + k) + 1) = _
    simp only [ziPowRef]
    rw [ih]
    exact ziMulRef_assoc (ziPowRef a b m).1 (ziPowRef a b m).2
      (ziPowRef a b k).1 (ziPowRef a b k).2 a b

public theorem ziMulRef_eq_cMul (a b c d : Int) :
    (CReal.ofRat ((ziMulRef a b c d).1 : Rat), CReal.ofRat ((ziMulRef a b c d).2 : Rat)) =
      CComplex.cMul (CReal.ofRat (a : Rat), CReal.ofRat (b : Rat))
        (CReal.ofRat (c : Rat), CReal.ofRat (d : Rat)) := by
  unfold ziMulRef CComplex.cMul
  apply CComplex.ext
  · simp only [Rat.intCast_sub, Rat.intCast_mul, CReal.ofRat_sub, CReal.ofRat_mul]
  · simp only [Rat.intCast_add, Rat.intCast_mul, CReal.ofRat_add, CReal.ofRat_mul]

public theorem ziPowRef_eq_cPow (a b : Int) (n : Nat) :
    (CReal.ofRat ((ziPowRef a b n).1 : Rat), CReal.ofRat ((ziPowRef a b n).2 : Rat)) =
      CComplex.cPow (CReal.ofRat (a : Rat), CReal.ofRat (b : Rat)) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [ziPowRef, CComplex.cPow]
    rw [ziMulRef_eq_cMul, ih]
    exact CComplex.cMul_comm _ _

/-! ## 3. Homogeneous Polynomial Evaluation & Hilbert IVT -> Vieta Bridge -/

private theorem rat_pow_add' (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

/-- Exact homogeneous polynomial identity:
`zPolyEvalHomogRef cs num den = den^(cs.length - 1) * evalQPoly (cs.map Rat.ofInt) (num / den)`. -/
public theorem zPolyEvalHomogRef_eq_evalQPoly (cs : List Int) (num den : Int) (hden : den ≠ 0) :
    (zPolyEvalHomogRef cs num den : Rat) =
      (den : Rat) ^ (cs.length - 1) *
        evalQPoly (cs.map fun (c : Int) => (c : Rat)) ((num : Rat) / (den : Rat)) := by
  have hd0 : (den : Rat) ≠ 0 := fun h => hden (Rat.intCast_inj.mp h)
  induction cs with
  | nil => simp [zPolyEvalHomogRef, evalQPoly]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp [zPolyEvalHomogRef, evalQPoly, Rat.pow_zero]; grind
    | cons c1 tail =>
      change ((c * den ^ (c1 :: tail).length + num * zPolyEvalHomogRef (c1 :: tail) num den : Int) :
          Rat) =
        (den : Rat) ^ ((c :: c1 :: tail).length - 1) *
          ((c : Rat) + ((num : Rat) / (den : Rat)) *
            evalQPoly ((c1 :: tail).map fun (c : Int) => (c : Rat)) ((num : Rat) / (den : Rat)))
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_pow, ih]
      have hdiv : (den : Rat) * ((num : Rat) / (den : Rat)) = (num : Rat) := by
        rw [Rat.mul_comm, Rat.div_mul_cancel hd0]
      rw [Rat.pow_succ (den : Rat) tail.length]
      grind

/-- Sign preservation: when `c_n > 0` and `den > 0`, `zPolyEvalHomogRef cs num den` has the exact
same sign as the monic rational polynomial `p = (cs / c_n)` evaluated at `num / den`. -/
public theorem zPolyEvalHomogRef_sgn_iff {cs : List Int} {num den cn : Int}
    (hcn : 0 < cn) (hden : 0 < den) :
    let p : FmpqPoly := cs.map fun (c : Int) => (c : Rat) / (cn : Rat)
    (zPolyEvalHomogRef cs num den < 0 ↔ evalQPoly p ((num : Rat) / (den : Rat)) < 0) ∧
    (0 < zPolyEvalHomogRef cs num den ↔ 0 < evalQPoly p ((num : Rat) / (den : Rat))) := by
  intro p
  have hdnz : den ≠ 0 := by omega
  have hcnPos : (0 : Rat) < (cn : Rat) := Rat.intCast_pos.mpr hcn
  have hdenPos : (0 : Rat) < (den : Rat) := Rat.intCast_pos.mpr hden
  have hpowPos : (0 : Rat) < (den : Rat) ^ (cs.length - 1) := Rat.pow_pos hdenPos
  have hscale : ∀ (l : List Int) (x : Rat),
      evalQPoly (l.map fun (c : Int) => (c : Rat) / (cn : Rat)) x =
        evalQPoly (l.map fun (c : Int) => (c : Rat)) x / (cn : Rat) := by
    intro l x
    induction l with
    | nil => simp [evalQPoly, Rat.div_def]
    | cons a t ih =>
      simp only [List.map_cons, evalQPoly, Rat.div_def]; rw [Rat.div_def] at ih; grind
  have heq := zPolyEvalHomogRef_eq_evalQPoly cs num den hdnz
  have hp_eq : evalQPoly p ((num : Rat) / (den : Rat)) =
      (zPolyEvalHomogRef cs num den : Rat) / ((den : Rat) ^ (cs.length - 1) * (cn : Rat)) := by
    dsimp only [p]; rw [hscale, heq, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have hc1 := Rat.mul_inv_cancel ((den : Rat) ^ (cs.length - 1)) (Rat.ne_of_gt hpowPos)
    grind
  have hdenAllPos : (0 : Rat) < (den : Rat) ^ (cs.length - 1) * (cn : Rat) :=
    Rat.mul_pos hpowPos hcnPos
  have hinvPos : (0 : Rat) < ((den : Rat) ^ (cs.length - 1) * (cn : Rat))⁻¹ :=
    Rat.inv_pos.mpr hdenAllPos
  constructor
  · rw [hp_eq, Rat.div_def]
    constructor
    · intro hlt
      have hr : (zPolyEvalHomogRef cs num den : Rat) < 0 := by
        simpa using Rat.intCast_lt_intCast.mpr hlt
      have := Rat.mul_lt_mul_of_pos_right hr hinvPos; simpa using this
    · intro hlt
      by_cases hge : zPolyEvalHomogRef cs num den < 0
      · exact hge
      · have hnn : (0 : Rat) ≤ (zPolyEvalHomogRef cs num den : Rat) :=
          Rat.intCast_nonneg.mpr (by omega)
        have := Rat.mul_nonneg hnn (Rat.le_of_lt hinvPos); grind
  · rw [hp_eq, Rat.div_def]
    constructor
    · intro hgt
      have hr : (0 : Rat) < (zPolyEvalHomogRef cs num den : Rat) := Rat.intCast_pos.mpr hgt
      exact Rat.mul_pos hr hinvPos
    · intro hgt
      by_cases hle : 0 < zPolyEvalHomogRef cs num den
      · exact hle
      · have hnp : (zPolyEvalHomogRef cs num den : Rat) ≤ 0 := by
          simpa using Rat.intCast_le_intCast.mpr (show zPolyEvalHomogRef cs num den ≤ 0 by omega)
        have := Rat.mul_le_mul_of_nonneg_right hnp (Rat.le_of_lt hinvPos)
        simp at this; grind

/-! ## 4. Rational Ball Nonzero Exclusion Bridge (Op `5`) -/

/-- Op `5` soundness: `rn * md < |mn| * rd` certifies `0 ∉ [mn/md ± rn/rd]`, hence every real
number `x` enclosed in that ball is strictly nonzero (`x ≠ 0`). -/
public theorem caCertBallNonzero_sound {mn md rn rd : Int}
    (hmd : 0 < md) (hrd : 0 < rd) (hrn : 0 ≤ rn)
    (hlt : rn * md < (mn.natAbs : Int) * rd) :
    let mid : Rat := (mn : Rat) / (md : Rat)
    let rad : Rat := (rn : Rat) / (rd : Rat)
    have hrad : 0 ≤ rad := by
      dsimp only [rad]; rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hrn)
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.intCast_pos.mpr hrd)))
    ∀ x : CReal, CReal.inBall x ⟨mid, rad, hrad⟩ → x ≠ 0 := by
  intro mid rad hrad x hx
  apply CReal.inBall_not_zero hx
  intro h0
  rcases h0 with ⟨hlo, hhi⟩
  have hmdP : (0 : Rat) < (md : Rat) := Rat.intCast_pos.mpr hmd
  have hrdP : (0 : Rat) < (rd : Rat) := Rat.intCast_pos.mpr hrd
  have hprodP : (0 : Rat) < (md : Rat) * (rd : Rat) := Rat.mul_pos hmdP hrdP
  have hltR : (rn : Rat) * (md : Rat) < ((mn.natAbs : Int) : Rat) * (rd : Rat) := by
    have := Rat.intCast_lt_intCast.mpr hlt
    simpa [Rat.intCast_mul] using this
  have hlo' : (mn : Rat) * (rd : Rat) ≤ (rn : Rat) * (md : Rat) := by
    have h1 : mid ≤ rad := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hprodP)
    dsimp only [mid, rad] at h2
    have hcm := Rat.mul_inv_cancel (md : Rat) (Rat.ne_of_gt hmdP)
    have hcr := Rat.mul_inv_cancel (rd : Rat) (Rat.ne_of_gt hrdP)
    rw [Rat.div_def, Rat.div_def] at h2; grind
  have hhi' : -((rn : Rat) * (md : Rat)) ≤ (mn : Rat) * (rd : Rat) := by
    have h1 : -rad ≤ mid := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hprodP)
    dsimp only [mid, rad] at h2
    have hcm := Rat.mul_inv_cancel (md : Rat) (Rat.ne_of_gt hmdP)
    have hcr := Rat.mul_inv_cancel (rd : Rat) (Rat.ne_of_gt hrdP)
    rw [Rat.div_def, Rat.div_def] at h2; grind
  by_cases hmn : 0 ≤ mn
  · have habs : ((mn.natAbs : Int) : Rat) = (mn : Rat) := by
      congr 1; omega
    rw [habs] at hltR; grind
  · have habs : ((mn.natAbs : Int) : Rat) = -(mn : Rat) := by
      have : (mn.natAbs : Int) = -mn := by omega
      rw [this, Rat.intCast_neg]
    rw [habs] at hltR; grind

/-! ## 5. Polynomial Convolution Divisibility Bridge (Op `4`) -/

private theorem zPolyMulCoeff_eq_zPolyMul_getD (bs qs : List Int) (k : Nat) :
    zPolyMulCoeff bs qs k =
      ((List.range bs.length).map fun ib =>
        if ib ≤ k ∧ k - ib < qs.length then bs.getD ib 0 * qs.getD (k - ib) 0 else 0).foldl
        (· + ·) 0 := by
  unfold zPolyMulCoeff
  have hgen : ∀ (l : List Nat) (acc : Int),
      l.foldl (fun a ib =>
        if ib ≤ k ∧ k - ib < qs.length then a + bs.getD ib 0 * qs.getD (k - ib) 0 else a) acc =
      (l.map fun ib =>
        if ib ≤ k ∧ k - ib < qs.length then bs.getD ib 0 * qs.getD (k - ib) 0 else 0).foldl
        (· + ·) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      split
      · exact ih _
      · simp only [Int.add_zero]; exact ih _
  exact hgen (List.range bs.length) 0

private theorem zPolyMulCoeff_cons_left (b0 : Int) (bs qs : List Int) (k : Nat) :
    zPolyMulCoeff (b0 :: bs) qs k =
      (if k < qs.length then b0 * qs.getD k 0 else 0) +
      (if 0 < k then zPolyMulCoeff bs qs (k - 1) else 0) := by
  rw [zPolyMulCoeff_eq_zPolyMul_getD, zPolyMulCoeff_eq_zPolyMul_getD]
  have hrange : List.range (b0 :: bs).length = 0 :: (List.range bs.length).map (· + 1) := by
    simp only [List.length_cons, List.range_succ_eq_map]
  rw [hrange, List.map_cons, List.foldl_cons, List.map_map, Int.zero_add]
  have hshift : ∀ (l : List Int) (a : Int), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (a + x), ih x, Int.add_assoc]
  rw [hshift]
  have h0 : (if 0 ≤ k ∧ k - 0 < qs.length then (b0 :: bs).getD 0 0 * qs.getD (k - 0) 0 else 0) =
      if k < qs.length then b0 * qs.getD k 0 else 0 := by
    simp
  rw [h0]
  congr 1
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceIte]
    congr 1; apply List.map_congr_left; intro ib _
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hiff : (ib + 1 ≤ k ∧ k - (ib + 1) < qs.length) ↔
        (ib ≤ k - 1 ∧ k - 1 - ib < qs.length) := by omega
    have hsub : k - (ib + 1) = k - 1 - ib := by omega
    by_cases hcond : ib ≤ k - 1 ∧ k - 1 - ib < qs.length
    · have hc1 : ib + 1 ≤ k ∧ k - (ib + 1) < qs.length := hiff.mpr hcond
      simp only [hc1, hcond, hsub]
    · have hc1 : ¬ (ib + 1 ≤ k ∧ k - (ib + 1) < qs.length) := fun h => hcond (hiff.mp h)
      simp only [hc1, hcond, ↓reduceIte]
  · simp only [hk, ↓reduceIte]
    have hk0 : k = 0 := by omega
    subst hk0
    have hzeros : ∀ (l : List Nat),
        (l.map fun ib =>
          if ib + 1 ≤ 0 ∧ 0 - (ib + 1) < qs.length then
            (b0 :: bs).getD (ib + 1) 0 * qs.getD (0 - (ib + 1)) 0 else 0).foldl (· + ·) 0 = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hf : ¬ (x + 1 ≤ 0 ∧ 0 - (x + 1) < qs.length) := by omega
        simp only [List.map_cons, hf, ↓reduceIte, List.foldl_cons, Int.add_zero]
        exact ih
    exact hzeros (List.range bs.length)

private theorem evalZPolyC_of_eq_getD {as bs : List Int} (h : ∀ k, as.getD k 0 = bs.getD k 0)
    (z : CComplex) : evalZPolyC as z = evalZPolyC bs z := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => rfl
    | cons b bt ihb =>
      have hb0 : b = 0 := by simpa using (h 0).symm
      have hbt : ∀ k, ([] : List Int).getD k 0 = bt.getD k 0 := fun k => by
        simpa using h (k + 1)
      simp only [evalZPolyC, hb0, Rat.intCast_zero, CReal.ofRat_zero]
      rw [← ihb hbt]
      change CComplex.zero = CComplex.cAdd CComplex.zero (CComplex.cMul z CComplex.zero)
      rw [CComplex.cMul_zero, CComplex.zero_cAdd]
  | cons a atail iha =>
    cases bs with
    | nil =>
      have ha0 : a = 0 := by simpa using h 0
      have hat : ∀ k, atail.getD k 0 = ([] : List Int).getD k 0 := fun k => by
        simpa using h (k + 1)
      simp only [evalZPolyC, ha0, Rat.intCast_zero, CReal.ofRat_zero]
      rw [iha hat]
      change CComplex.cAdd CComplex.zero (CComplex.cMul z CComplex.zero) = CComplex.zero
      rw [CComplex.cMul_zero, CComplex.zero_cAdd]
    | cons b btail =>
      have h0 : a = b := by simpa using h 0
      have ht : ∀ k, atail.getD k 0 = btail.getD k 0 := fun k => by
        simpa using h (k + 1)
      simp only [evalZPolyC, h0, iha ht]

private theorem evalZPolyC_addRaw (a b : List Int) (z : CComplex) :
    evalZPolyC (zPolyAddRaw a b) z = CComplex.cAdd (evalZPolyC a z) (evalZPolyC b z) := by
  induction a generalizing b with
  | nil => simp only [zPolyAddRaw, evalZPolyC]; exact (CComplex.zero_cAdd _).symm
  | cons x xs ih =>
    cases b with
    | nil => simp only [zPolyAddRaw, evalZPolyC]; exact (CComplex.cAdd_zero _).symm
    | cons y ys =>
      simp only [zPolyAddRaw, evalZPolyC, ih, Rat.intCast_add]
      have hxy : (CReal.ofRat ((x : Rat) + (y : Rat)), (0 : CReal)) =
          CComplex.cAdd (CReal.ofRat (x : Rat), 0) (CReal.ofRat (y : Rat), 0) :=
        CComplex.ext (CReal.ofRat_add _ _) (CReal.add_zero 0).symm
      rw [hxy, CComplex.cMul_cAdd, CComplex.cAdd_assoc, CComplex.cAdd_assoc]
      congr 1
      rw [← CComplex.cAdd_assoc (CReal.ofRat (y : Rat), 0),
        CComplex.cAdd_comm (CReal.ofRat (y : Rat), 0), CComplex.cAdd_assoc]

private theorem evalZPolyC_scale (u0 : Int) (v : List Int) (z : CComplex) :
    evalZPolyC (v.map fun c => u0 * c) z =
      CComplex.cMul (CReal.ofRat (u0 : Rat), 0) (evalZPolyC v z) := by
  induction v with
  | nil => simp only [List.map_nil, evalZPolyC]; exact (CComplex.cMul_zero _).symm
  | cons c cs ih =>
    simp only [List.map_cons, evalZPolyC, ih, Rat.intCast_mul]
    have hm : (CReal.ofRat ((u0 : Rat) * (c : Rat)), (0 : CReal)) =
        CComplex.cMul (CReal.ofRat (u0 : Rat), 0) (CReal.ofRat (c : Rat), 0) := by
      apply CComplex.ext
      · change CReal.ofRat ((u0 : Rat) * (c : Rat)) =
          CReal.ofRat (u0 : Rat) * CReal.ofRat (c : Rat) - 0 * 0
        rw [CReal.ofRat_mul, CReal.mul_zero, CReal.sub_zero]
      · change (0 : CReal) = CReal.ofRat (u0 : Rat) * 0 + 0 * CReal.ofRat (c : Rat)
        rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero]
    rw [hm, CComplex.cMul_cAdd, ← CComplex.cMul_assoc,
      CComplex.cMul_comm z (CReal.ofRat (u0 : Rat), 0), CComplex.cMul_assoc]

private theorem zPolyAddRaw_getD (a b : List Int) (i : Nat) :
    (zPolyAddRaw a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [zPolyAddRaw]
  | cons x xs iha =>
    cases b with
    | nil => simp [zPolyAddRaw]
    | cons y ys =>
      cases i with
      | zero => simp [zPolyAddRaw]
      | succ j => simpa [zPolyAddRaw] using iha ys j

private theorem zPolyMulCoeff_ge_zero (bs qs : List Int) {k : Nat}
    (hk : bs.length + qs.length - 1 ≤ k) (hbs : 1 ≤ bs.length) (hqs : 1 ≤ qs.length) :
    zPolyMulCoeff bs qs k = 0 := by
  unfold zPolyMulCoeff
  have hgen : ∀ (l : List Nat), (∀ ib ∈ l, ib < bs.length) →
      l.foldl (fun acc ib =>
        if ib ≤ k ∧ k - ib < qs.length then acc + bs.getD ib 0 * qs.getD (k - ib) 0 else acc)
        0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x < bs.length := hl x List.mem_cons_self
      have hno : ¬ (x ≤ k ∧ k - x < qs.length) := by omega
      simp only [List.foldl_cons, hno, ↓reduceIte]
      exact ih fun y hy => hl y (List.mem_cons_of_mem x hy)
  exact hgen (List.range bs.length) fun _ h => List.mem_range.mp h

/-- Op `4` soundness: exact coefficient-wise convolution equality `zPolyMulCoeff bs qs k = as[k]`
proves `evalZPolyC as z = evalZPolyC bs z * evalZPolyC qs z` for EVERY `z ∈ ℂ`.
In particular, `evalZPolyC bs z = 0 → evalZPolyC as z = 0` (certifying `Φ_N(ω) = 0 → ω^N = 1`). -/
public theorem caCertPolyDiv_eval_eq {bs qs as : List Int}
    (hbs : 1 ≤ bs.length) (hqs : 1 ≤ qs.length)
    (has : as.length = bs.length + qs.length - 1)
    (hmul : ∀ k < bs.length + qs.length - 1, zPolyMulCoeff bs qs k = as.getD k 0)
    (z : CComplex) :
    evalZPolyC as z = CComplex.cMul (evalZPolyC bs z) (evalZPolyC qs z) := by
  have hprod : ∀ (u v : List Int),
      evalZPolyC ((List.range (u.length + v.length)).map (zPolyMulCoeff u v)) z =
        CComplex.cMul (evalZPolyC u z) (evalZPolyC v z) := by
    intro u
    induction u with
    | nil =>
      intro v
      have h0 : ∀ k, ((List.range (([] : List Int).length + v.length)).map
          (zPolyMulCoeff [] v)).getD k 0 = ([] : List Int).getD k 0 := by
        intro k
        by_cases hk : k < v.length
        · simp [zPolyMulCoeff, List.getD_eq_getElem?_getD, hk]
        · simp [List.getD_eq_getElem?_getD, hk]
      rw [evalZPolyC_of_eq_getD h0 z]
      simp only [evalZPolyC]
      exact (CComplex.zero_cMul _).symm
    | cons u0 us ih =>
      intro v
      let lhsL := (List.range ((u0 :: us).length + v.length)).map (zPolyMulCoeff (u0 :: us) v)
      let p1 := v.map (fun c => u0 * c)
      let p2 := 0 :: (List.range (us.length + v.length)).map (zPolyMulCoeff us v)
      have hsplit : ∀ k, lhsL.getD k 0 = (zPolyAddRaw p1 p2).getD k 0 := by
        intro k
        rw [zPolyAddRaw_getD]
        dsimp only [lhsL, p1, p2]
        by_cases hk : k < (u0 :: us).length + v.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
          simp only [Option.map_some, Option.getD_some, zPolyMulCoeff_cons_left]
          congr 1
          · by_cases hkv : k < v.length
            · simp only [hkv, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hkv, Option.map_some, Option.getD_some]
            · have hlen : (v.map fun c => u0 * c).length ≤ k := by simp; omega
              simp only [hkv, ↓reduceIte, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none hlen, Option.getD_none]
          · cases k with
            | zero => simp
            | succ j =>
              have hj : j < us.length + v.length := by simp at hk; omega
              simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel,
                List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
                List.getElem?_range hj, Option.map_some, Option.getD_some]
        · have hk1 : ((List.range ((u0 :: us).length + v.length)).map
              (zPolyMulCoeff (u0 :: us) v)).length ≤ k := by simp at hk ⊢; omega
          have hk1' : (v.map fun c => u0 * c).length ≤ k := by simp at hk ⊢; omega
          have hk2 : (0 :: (List.range (us.length + v.length)).map
              (zPolyMulCoeff us v)).length ≤ k := by simp at hk ⊢; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none hk1, List.getElem?_eq_none hk1', List.getElem?_eq_none hk2,
            Option.getD_none, Int.add_zero]
      rw [show (List.range ((u0 :: us).length + v.length)).map (zPolyMulCoeff (u0 :: us) v) =
          lhsL from rfl, evalZPolyC_of_eq_getD hsplit z, evalZPolyC_addRaw]
      dsimp only [p1, p2]
      rw [evalZPolyC_scale]
      simp only [evalZPolyC, Rat.intCast_zero, CReal.ofRat_zero, ih v]
      have h0add : CComplex.cAdd (0, 0) (CComplex.cMul z (CComplex.cMul (evalZPolyC us z)
          (evalZPolyC v z))) = CComplex.cMul z (CComplex.cMul (evalZPolyC us z) (evalZPolyC v z)) :=
        CComplex.zero_cAdd _
      rw [h0add, CComplex.cAdd_cMul, CComplex.cMul_assoc]
  have hmatch : ∀ k, as.getD k 0 =
      ((List.range (bs.length + qs.length)).map (zPolyMulCoeff bs qs)).getD k 0 := by
    intro k
    by_cases hk : k < bs.length + qs.length - 1
    · have hk2 : k < bs.length + qs.length := by omega
      rw [List.getD_eq_getElem?_getD (l := (List.range (bs.length + qs.length)).map _),
        List.getElem?_map, List.getElem?_range hk2, Option.map_some, Option.getD_some]
      exact (hmul k hk).symm
    · have haNone : as[k]? = none := List.getElem?_eq_none (by omega)
      rw [List.getD_eq_getElem?_getD, haNone, Option.getD_none]
      by_cases hk2 : k < bs.length + qs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk2,
          Option.map_some, Option.getD_some, zPolyMulCoeff_ge_zero bs qs (by omega) hbs hqs]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
  rw [evalZPolyC_of_eq_getD hmatch z, hprod]

end LeanQbe.T.Examples.Flint.Proofs
