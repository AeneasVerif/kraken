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
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Companion Matrix, Kronecker & Newton–Girard Composed Operations (`QqbarNewtonMath.lean`)

Pure `<= std3`, `0`-`sorry` soundness proofs for `qqbar` binary & power operations:
* Companion matrix Vandermonde eigenvector theorem (`companionMat_eigen`).
* Kronecker sum/product eigenvector theorems (`kroneckerSum_eigen`, `kroneckerProd_eigen`).
* Exact composed sum, composed product, and powering root soundness (`composedSum_root`,
  `composedProd_root`, `companionPow_root` matching `qqbar_composed_op` & `qqbar_pow_ui`).
* Exact Newton–Girard power-sum equivalence and root soundness (`newtonGirardComposedSum_root`,
  `newtonGirardComposedProd_root`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 5. Companion Matrix, Kronecker & Newton–Girard Composed Sum/Product Soundness -/

/-- Companion matrix `C_A ∈ Q^{m × m}` of monic polynomial `A` (`m = A.length - 1`),
matching `qqbar_fill_companion` verbatim! -/
@[expose] public def companionMat (A : FmpqPoly) : FmpqMat :=
  let m := A.length - 1
  FmpqMat.ofFn m m fun i j =>
    if i + 1 < m then (if j = i + 1 then 1 else 0)
    else -(A.getD j 0)

/-- **Vandermonde Eigenvector Theorem (`companionMat_eigen`):**
for any monic `A ∈ Q[x]` of degree `m ≥ 1` with `A(α) = 0`, `v_α = (1, α, ..., α^{m-1})`
satisfies `C_A v_α = α v_α` with `v_α 0 = 1 ≠ 0`! -/
public theorem companionMat_eigen {A : FmpqPoly} {α : CComplex}
    (hmonic : qPolyIsMonic A) (hlen : 2 ≤ A.length)
    (hroot : evalQPolyComplex A α = (0, 0)) :
    let m := A.length - 1
    (∀ i, i < m →
      cSum (fun j => CComplex.ofRat ((companionMat A).get i j) * α ^ j) m = α * α ^ i) ∧
    (∃ j, j < m ∧ α ^ j ≠ 0) := by
  intro m
  have hm : 1 ≤ m := by omega
  refine ⟨fun i hi => ?_, ⟨0, hm, CComplex.zero_ne_one.symm⟩⟩
  by_cases hlt : i + 1 < m
  · have hlt' : i + 1 < A.length - 1 := hlt
    rw [cSum_single _ (idx := i + 1) hlt]
    · unfold companionMat
      rw [qMatOfFn_get m m _ hi hlt]
      simp only [hlt', ↓reduceIte]
      change (1 : CComplex) * (α * α ^ i) = α * α ^ i; grind
    · intro j hj hne
      unfold companionMat
      rw [qMatOfFn_get m m _ hi hj]
      simp only [hlt', hne, ↓reduceIte]
      change (0 : CComplex) * _ = 0; grind
  · have hlt' : ¬ i + 1 < A.length - 1 := hlt
    have him : i = m - 1 := by omega
    have hAeval : evalQPolyComplex A α =
        cSum (fun j => CComplex.ofRat (A.getD j 0) * α ^ j) m + α ^ m := by
      have hlead : A.getD m 0 = 1 := by
        have hlast : ∀ (l : List Rat), l ≠ [] → polyLastD l 0 = l.getD (l.length - 1) 0 := by
          intro l; induction l with
          | nil => intro h; exact absurd rfl h
          | cons a as ih =>
            intro _; cases as with
            | nil => rfl
            | cons b bs => simpa [polyLastD] using ih (by simp)
        have hl := hmonic.2.2; unfold qPolyLead at hl; rw [← hmonic.1] at hl
        rw [hlast A hmonic.2.1] at hl; exact hl
      have hexp : ∀ (p : FmpqPoly),
          evalQPolyComplex p α = cSum (fun j => CComplex.ofRat (p.getD j 0) * α ^ j) p.length := by
        intro p
        induction p with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.length_cons]
          change CComplex.ofRat c + α * evalQPolyComplex cs α = _
          rw [ih, cSum_mul_left]
          have hshift : ∀ (f : Nat → CComplex) (k : Nat),
              f 0 + cSum (fun j => f (j + 1)) k = cSum f (k + 1) := by
            intro f k; induction k with
            | zero => simp only [cSum]; grind
            | succ t iht =>
              change f 0 + (cSum (fun j => f (j + 1)) t + f (t + 1)) =
                cSum f (t + 1) + f (t + 1)
              rw [← iht]; grind
          rw [← hshift (fun j => CComplex.ofRat ((c :: cs).getD j 0) * α ^ j) cs.length]
          congr 1
          · change CComplex.ofRat c = CComplex.ofRat c * 1; grind
          · apply cSum_congr; intro j _
            simp only [List.getD_cons_succ]
            change α * (CComplex.ofRat (cs.getD j 0) * α ^ j) =
              CComplex.ofRat (cs.getD j 0) * (α * α ^ j)
            grind
      have hlenEq : A.length = m + 1 := by omega
      rw [hexp A, hlenEq]; simp only [cSum, hlead]
      change _ + 1 * α ^ m = _ + α ^ m; grind
    rw [hroot] at hAeval
    have hsum : cSum (fun j => CComplex.ofRat ((companionMat A).get i j) * α ^ j) m =
        -cSum (fun j => CComplex.ofRat (A.getD j 0) * α ^ j) m := by
      rw [← show (-1 : CComplex) * cSum (fun j => CComplex.ofRat (A.getD j 0) * α ^ j) m =
          -cSum (fun j => CComplex.ofRat (A.getD j 0) * α ^ j) m by grind, cSum_mul_left]
      apply cSum_congr; intro j hj
      unfold companionMat
      rw [qMatOfFn_get m m _ hi hj]
      simp only [hlt', ↓reduceIte, CComplex.ofRat_neg_grind]; grind
    rw [hsum]
    have hpow : α ^ m = α * α ^ i := by
      have hm_eq : m = i + 1 := by omega
      rw [hm_eq]; rfl
    rw [hpow] at hAeval
    change (0 : CComplex) = _ at hAeval; grind

/-- Kronecker sum `A ⊗ I_n + I_m ⊗ B` (`m = A.rows, n = B.rows`),
matching `qqbar_fill_kronecker(..., 0)` verbatim! -/
@[expose] public def kroneckerSum (A B : FmpqMat) : FmpqMat :=
  let m := A.rows
  let n := B.rows
  FmpqMat.ofFn (m * n) (m * n) fun r c =>
    let i1 := r / n; let i2 := r % n
    let j1 := c / n; let j2 := c % n
    (if i2 = j2 then A.get i1 j1 else 0) + (if i1 = j1 then B.get i2 j2 else 0)

/-- Kronecker product `A ⊗ B` (`m = A.rows, n = B.rows`),
matching `qqbar_fill_kronecker(..., 1)` verbatim! -/
@[expose] public def kroneckerProd (A B : FmpqMat) : FmpqMat :=
  let m := A.rows
  let n := B.rows
  FmpqMat.ofFn (m * n) (m * n) fun r c =>
    A.get (r / n) (c / n) * B.get (r % n) (c % n)

private theorem cSum_prod_index (f : Nat → Nat → CComplex) (m n : Nat) :
    cSum (fun k => f (k / n) (k % n)) (m * n) =
      cSum (fun i => cSum (fun j => f i j) n) m := by
  cases n with
  | zero => simp only [Nat.mul_zero, cSum]; exact (cSum_zero m).symm
  | succ n' =>
    let d := n' + 1
    induction m with
    | zero => simp [cSum]
    | succ m' ih =>
      have hmul : (m' + 1) * d = m' * d + d := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul]
      have hsplit : ∀ k, k ≤ d →
          cSum (fun t => f (t / d) (t % d)) (m' * d + k) =
            cSum (fun t => f (t / d) (t % d)) (m' * d) +
            cSum (fun j => f m' j) k := by
        intro k
        induction k with
        | zero => intro _; simp only [Nat.add_zero, cSum]; grind
        | succ t iht =>
          intro hle
          have htd : t < d := by omega
          rw [show m' * d + (t + 1) = (m' * d + t) + 1 by omega]
          simp only [cSum, iht (by omega)]
          have hdiv : (m' * d + t) / d = m' := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt htd, Nat.add_zero]
          have hmod : (m' * d + t) % d = t := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htd]
          rw [hdiv, hmod]; grind
      rw [hsplit d (Nat.le_refl d), ih]; rfl

private theorem polyRatSum_prod_index (f : Nat → Nat → Rat) (m n : Nat) :
    polyRatSum (fun k => f (k / n) (k % n)) (m * n) =
      polyRatSum (fun i => polyRatSum (fun j => f i j) n) m := by
  cases n with
  | zero => simp only [Nat.mul_zero, polyRatSum]; exact (polyRatSum_zero m).symm
  | succ n' =>
    let d := n' + 1
    induction m with
    | zero => simp [polyRatSum]
    | succ m' ih =>
      have hmul : (m' + 1) * d = m' * d + d := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul]
      have hsplit : ∀ k, k ≤ d →
          polyRatSum (fun t => f (t / d) (t % d)) (m' * d + k) =
            polyRatSum (fun t => f (t / d) (t % d)) (m' * d) +
            polyRatSum (fun j => f m' j) k := by
        intro k
        induction k with
        | zero => intro _; simp only [Nat.add_zero, polyRatSum]; grind
        | succ t iht =>
          intro hle
          have htd : t < d := by omega
          rw [show m' * d + (t + 1) = (m' * d + t) + 1 by omega]
          simp only [polyRatSum, iht (by omega)]
          have hdiv : (m' * d + t) / d = m' := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt htd, Nat.add_zero]
          have hmod : (m' * d + t) % d = t := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htd]
          rw [hdiv, hmod]; grind
      rw [hsplit d (Nat.le_refl d), ih]; rfl

/-- Exact Kronecker sum eigenvector theorem:
`A u = α u ∧ B v = β v → (A ⊕ B)(u ⊗ v) = (α + β)(u ⊗ v)`. -/
public theorem kroneckerSum_eigen {A B : FmpqMat} {α β : CComplex} {u v : Nat → CComplex}
    (hu : ∀ i, i < A.rows → cSum (fun j => CComplex.ofRat (A.get i j) * u j) A.rows = α * u i)
    (hv : ∀ i, i < B.rows → cSum (fun j => CComplex.ofRat (B.get i j) * v j) B.rows = β * v i)
    (hu_nz : ∃ i, i < A.rows ∧ u i ≠ 0) (hv_nz : ∃ j, j < B.rows ∧ v j ≠ 0) :
    let w : Nat → CComplex := fun k => u (k / B.rows) * v (k % B.rows)
    (∀ r, r < (kroneckerSum A B).rows →
      cSum (fun c => CComplex.ofRat ((kroneckerSum A B).get r c) * w c) (kroneckerSum A B).rows =
        (α + β) * w r) ∧
    (∃ k, k < (kroneckerSum A B).rows ∧ w k ≠ 0) := by
  intro w
  let m := A.rows; let n := B.rows
  obtain ⟨i0, hi0, hu0⟩ := hu_nz
  obtain ⟨j0, hj0, hv0⟩ := hv_nz
  have hn : 0 < n := by omega
  constructor
  · intro r hr
    have hr1 : r / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr2 : r % n < n := Nat.mod_lt r hn
    have hcon : cSum (fun c => CComplex.ofRat ((kroneckerSum A B).get r c) * w c) (m * n) =
        cSum (fun c =>
          (CComplex.ofRat (if r % n = c % n then A.get (r / n) (c / n) else 0) +
           CComplex.ofRat (if r / n = c / n then B.get (r % n) (c % n) else 0)) *
          (u (c / n) * v (c % n))) (m * n) := by
      apply cSum_congr; intro c hc
      unfold kroneckerSum
      rw [qMatOfFn_get (m * n) (m * n) _ hr hc, CComplex.ofRat_add_grind]
    change cSum (fun c => CComplex.ofRat ((kroneckerSum A B).get r c) * w c) (m * n) = _
    rw [hcon, cSum_prod_index (fun j1 j2 =>
      (CComplex.ofRat (if r % n = j2 then A.get (r / n) j1 else 0) +
       CComplex.ofRat (if r / n = j1 then B.get (r % n) j2 else 0)) * (u j1 * v j2)) m n]
    have hsplit : cSum (fun j1 => cSum (fun j2 =>
          (CComplex.ofRat (if r % n = j2 then A.get (r / n) j1 else 0) +
           CComplex.ofRat (if r / n = j1 then B.get (r % n) j2 else 0)) * (u j1 * v j2)) n) m =
        cSum (fun j1 => cSum (fun j2 =>
          CComplex.ofRat (if r % n = j2 then A.get (r / n) j1 else 0) * (u j1 * v j2)) n) m +
        cSum (fun j1 => cSum (fun j2 =>
          CComplex.ofRat (if r / n = j1 then B.get (r % n) j2 else 0) * (u j1 * v j2)) n) m := by
      rw [← cSum_add]; apply cSum_congr; intro j1 _
      rw [← cSum_add]; apply cSum_congr; intro j2 _; grind
    rw [hsplit]
    have hpart1 : cSum (fun j1 => cSum (fun j2 =>
          CComplex.ofRat (if r % n = j2 then A.get (r / n) j1 else 0) * (u j1 * v j2)) n) m =
        α * u (r / n) * v (r % n) := by
      have hinner : ∀ j1, j1 < m →
          cSum (fun j2 => CComplex.ofRat (if r % n = j2 then A.get (r / n) j1 else 0) *
            (u j1 * v j2)) n = CComplex.ofRat (A.get (r / n) j1) * u j1 * v (r % n) := by
        intro j1 _
        rw [cSum_single _ (idx := r % n) hr2 (fun j2 _ hne => by
          have : r % n ≠ j2 := Ne.symm hne; simp [this]; grind)]
        simp only [↓reduceIte]; grind
      rw [cSum_congr hinner, ← cSum_mul_right, hu (r / n) hr1]
    have hpart2 : cSum (fun j1 => cSum (fun j2 =>
          CComplex.ofRat (if r / n = j1 then B.get (r % n) j2 else 0) * (u j1 * v j2)) n) m =
        u (r / n) * (β * v (r % n)) := by
      rw [cSum_single _ (idx := r / n) hr1]
      · simp only [↓reduceIte]
        have hcon2 : cSum (fun j2 => CComplex.ofRat (B.get (r % n) j2) * (u (r / n) * v j2)) n =
            u (r / n) * cSum (fun j2 => CComplex.ofRat (B.get (r % n) j2) * v j2) n := by
          rw [cSum_mul_left]; apply cSum_congr; intro j2 _; grind
        rw [hcon2, hv (r % n) hr2]
      · intro j1 _ hne
        have hne' : r / n ≠ j1 := Ne.symm hne
        rw [cSum_congr (g := fun _ => (0 : CComplex)) (fun j2 _ => by
          simp only [hne', ↓reduceIte]; change (0 : CComplex) * _ = 0; grind), cSum_zero]
    rw [hpart1, hpart2]; dsimp only [w]; grind
  · refine ⟨i0 * n + j0, ?_, ?_⟩
    · change i0 * n + j0 < m * n
      have h1 : (i0 + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · dsimp only [w]
      have hdiv : (i0 * n + j0) / n = i0 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj0, Nat.add_zero]
      have hmod : (i0 * n + j0) % n = j0 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj0]
      rw [hdiv, hmod]
      intro h0
      rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
      · exact hu0 h1
      · exact hv0 h2

/-- Exact Kronecker product eigenvector theorem:
`A u = α u ∧ B v = β v → (A ⊗ B)(u ⊗ v) = (α β)(u ⊗ v)`. -/
public theorem kroneckerProd_eigen {A B : FmpqMat} {α β : CComplex} {u v : Nat → CComplex}
    (hu : ∀ i, i < A.rows → cSum (fun j => CComplex.ofRat (A.get i j) * u j) A.rows = α * u i)
    (hv : ∀ i, i < B.rows → cSum (fun j => CComplex.ofRat (B.get i j) * v j) B.rows = β * v i)
    (hu_nz : ∃ i, i < A.rows ∧ u i ≠ 0) (hv_nz : ∃ j, j < B.rows ∧ v j ≠ 0) :
    let w : Nat → CComplex := fun k => u (k / B.rows) * v (k % B.rows)
    (∀ r, r < (kroneckerProd A B).rows →
      cSum (fun c => CComplex.ofRat ((kroneckerProd A B).get r c) * w c) (kroneckerProd A B).rows =
        (α * β) * w r) ∧
    (∃ k, k < (kroneckerProd A B).rows ∧ w k ≠ 0) := by
  intro w
  let m := A.rows; let n := B.rows
  obtain ⟨i0, hi0, hu0⟩ := hu_nz
  obtain ⟨j0, hj0, hv0⟩ := hv_nz
  have hn : 0 < n := by omega
  constructor
  · intro r hr
    have hr1 : r / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr2 : r % n < n := Nat.mod_lt r hn
    have hcon : cSum (fun c => CComplex.ofRat ((kroneckerProd A B).get r c) * w c) (m * n) =
        cSum (fun c => (CComplex.ofRat (A.get (r / n) (c / n)) * u (c / n)) *
          (CComplex.ofRat (B.get (r % n) (c % n)) * v (c % n))) (m * n) := by
      apply cSum_congr; intro c hc
      unfold kroneckerProd
      rw [qMatOfFn_get (m * n) (m * n) _ hr hc, CComplex.ofRat_mul_grind]; dsimp only [w]; grind
    change cSum (fun c => CComplex.ofRat ((kroneckerProd A B).get r c) * w c) (m * n) = _
    rw [hcon, cSum_prod_index (fun j1 j2 =>
      (CComplex.ofRat (A.get (r / n) j1) * u j1) *
      (CComplex.ofRat (B.get (r % n) j2) * v j2)) m n]
    have hfac : cSum (fun j1 => cSum (fun j2 =>
          (CComplex.ofRat (A.get (r / n) j1) * u j1) *
          (CComplex.ofRat (B.get (r % n) j2) * v j2)) n) m =
        cSum (fun j1 => CComplex.ofRat (A.get (r / n) j1) * u j1) m *
        cSum (fun j2 => CComplex.ofRat (B.get (r % n) j2) * v j2) n := by
      rw [cSum_mul_right]
      apply cSum_congr; intro j1 _; rw [← cSum_mul_left]
    rw [hfac, hu (r / n) hr1, hv (r % n) hr2]; dsimp only [w]; grind
  · refine ⟨i0 * n + j0, ?_, ?_⟩
    · change i0 * n + j0 < m * n
      have h1 : (i0 + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · dsimp only [w]
      have hdiv : (i0 * n + j0) / n = i0 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj0, Nat.add_zero]
      have hmod : (i0 * n + j0) % n = j0 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj0]
      rw [hdiv, hmod]
      intro h0
      rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
      · exact hu0 h1
      · exact hv0 h2

/-- Exact composed sum polynomial `A ⊕ B = charpoly(C_A ⊗ I_n + I_m ⊗ C_B)`. -/
@[expose] public def composedSum (A B : FmpqPoly) : FmpqPoly :=
  charpoly (kroneckerSum (companionMat A) (companionMat B))

/-- Exact composed product polynomial `A ⊗ B = charpoly(C_A ⊗ C_B)`. -/
@[expose] public def composedProd (A B : FmpqPoly) : FmpqPoly :=
  charpoly (kroneckerProd (companionMat A) (companionMat B))

/-- **Composed Sum Root Soundness (`composedSum_root`):**
for any monic `A, B ∈ Q[x]` of degree `≥ 1` with `A(α) = 0` and `B(β) = 0` (`α, β ∈ ℂ`),
`(A ⊕ B)(α + β) = 0`! -/
public theorem composedSum_root {A B : FmpqPoly} {α β : CComplex}
    (hA : qPolyIsMonic A) (hAlen : 2 ≤ A.length)
    (hB : qPolyIsMonic B) (hBlen : 2 ≤ B.length)
    (hrootA : evalQPolyComplex A α = (0, 0)) (hrootB : evalQPolyComplex B β = (0, 0)) :
    evalQPolyComplex (composedSum A B) (α + β) = (0, 0) := by
  obtain ⟨heA, hnzA⟩ := companionMat_eigen hA hAlen hrootA
  obtain ⟨heB, hnzB⟩ := companionMat_eigen hB hBlen hrootB
  obtain ⟨heS, hnzS⟩ := kroneckerSum_eigen (A := companionMat A) (B := companionMat B)
    heA heB hnzA hnzB
  exact charpoly_root_of_eigen (M := kroneckerSum (companionMat A) (companionMat B)) rfl heS hnzS

/-- **Composed Product Root Soundness (`composedProd_root`):**
for any monic `A, B ∈ Q[x]` of degree `≥ 1` with `A(α) = 0` and `B(β) = 0` (`α, β ∈ ℂ`),
`(A ⊗ B)(α * β) = 0`! -/
public theorem composedProd_root {A B : FmpqPoly} {α β : CComplex}
    (hA : qPolyIsMonic A) (hAlen : 2 ≤ A.length)
    (hB : qPolyIsMonic B) (hBlen : 2 ≤ B.length)
    (hrootA : evalQPolyComplex A α = (0, 0)) (hrootB : evalQPolyComplex B β = (0, 0)) :
    evalQPolyComplex (composedProd A B) (α * β) = (0, 0) := by
  obtain ⟨heA, hnzA⟩ := companionMat_eigen hA hAlen hrootA
  obtain ⟨heB, hnzB⟩ := companionMat_eigen hB hBlen hrootB
  obtain ⟨heP, hnzP⟩ := kroneckerProd_eigen (A := companionMat A) (B := companionMat B)
    heA heB hnzA hnzB
  exact charpoly_root_of_eigen (M := kroneckerProd (companionMat A) (companionMat B)) rfl heP hnzP

/-- **Companion-Matrix Powering Soundness (`companionPow_root` — matches `qqbar_pow_ui`):**
if `A(α) = 0`, then `charpoly(C_A^e)` vanishes at `α^e`! -/
public theorem companionPow_root {A : FmpqPoly} {α : CComplex}
    (hA : qPolyIsMonic A) (hAlen : 2 ≤ A.length)
    (hrootA : evalQPolyComplex A α = (0, 0)) (e : Nat) :
    evalQPolyComplex (charpoly (qMatPow (companionMat A) e)) (α ^ e) = (0, 0) := by
  have ⟨heA, hnzA⟩ := companionMat_eigen hA hAlen hrootA
  let C := companionMat A
  have hsq : C.rows = C.cols := rfl
  have hePow : ∀ k i, i < C.rows →
      cSum (fun j => CComplex.ofRat ((qMatPow C k).get i j) * α ^ j) C.rows = α ^ k * α ^ i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [cSum_single _ (idx := i) hi]
      · dsimp [qMatPow, qMatOne]; rw [qMatOfFn_get C.rows C.rows _ hi hi]; simp; grind
      · intro j hj hne
        dsimp [qMatPow, qMatOne]; rw [qMatOfFn_get C.rows C.rows _ hi hj]
        simp [Ne.symm hne]; grind
    | succ t iht =>
      intro i hi
      have hdt := qMatPow_dims C hsq t
      have hcon : cSum (fun j => CComplex.ofRat ((qMatPow C (t + 1)).get i j) * α ^ j) C.rows =
          cSum (fun j => cSum (fun r => CComplex.ofRat (C.get i r) *
            (CComplex.ofRat ((qMatPow C t).get r j) * α ^ j)) C.rows) C.rows := by
        apply cSum_congr; intro j hj
        change CComplex.ofRat ((qMatMul C (qMatPow C t)).get i j) * α ^ j = _
        rw [qMatMul_get (a := C) (b := qMatPow C t) (by rw [← hsq, hdt.1]) hi
          (by rw [hdt.2]; exact hj), ← hsq]
        have hsum : ∀ (f : Nat → Rat) (n : Nat),
            CComplex.ofRat (polyRatSum f n) = cSum (fun r => CComplex.ofRat (f r)) n := by
          intro f n; induction n with
          | zero => rfl
          | succ u ihu => simp only [polyRatSum, cSum, CComplex.ofRat_add_grind, ihu]
        rw [hsum, cSum_mul_right]
        apply cSum_congr; intro r _; rw [CComplex.ofRat_mul_grind]; grind
      rw [hcon, cSum_swap]
      have hinner : cSum (fun r => cSum (fun j => CComplex.ofRat (C.get i r) *
            (CComplex.ofRat ((qMatPow C t).get r j) * α ^ j)) C.rows) C.rows =
          α ^ t * cSum (fun r => CComplex.ofRat (C.get i r) * α ^ r) C.rows := by
        rw [cSum_mul_left]
        apply cSum_congr; intro r hr
        rw [← cSum_mul_left, iht r hr]; grind
      rw [hinner]
      have hhe := heA i hi
      dsimp only [C]
      change α ^ t * cSum (fun r => CComplex.ofRat ((companionMat A).get i r) * α ^ r)
        (A.length - 1) = _
      rw [hhe]; change α ^ t * (α * α ^ i) = (α * α ^ t) * α ^ i; grind
  have hde := qMatPow_dims C hsq e
  apply charpoly_root_of_eigen (M := qMatPow C e) (by rw [hde.1, hde.2]) _
    (by rw [hde.1]; exact hnzA)
  intro i hi; rw [hde.1] at hi ⊢; exact hePow e i hi

/-! ### Exact Newton–Girard Power-Sum Formulations (`newtonGirardComposedSum/Prod`) -/

/-- Exact Newton–Girard composed-sum power sums `p_{A⊕B}(k) = ∑_{j=0}^k C(k, j) p_A(j) p_B(k-j)`. -/
@[expose] public def newtonGirardSumPower (pA pB : Nat → Rat) (k : Nat) : Rat :=
  polyRatSum (fun j => (nat_choose_rec k j : Rat) * pA j * pB (k - j)) (k + 1)

/-- Exact Newton–Girard composed-product power sums `p_{A⊗B}(k) = p_A(k) * p_B(k)`. -/
@[expose] public def newtonGirardProdPower (pA pB : Nat → Rat) (k : Nat) : Rat :=
  pA k * pB k

/-- Newton–Girard composed sum polynomial directly from companion power-sum traces. -/
@[expose] public def newtonGirardComposedSum (A B : FmpqPoly) : FmpqPoly :=
  let m := A.length - 1; let n := B.length - 1
  let pA := fun k => qMatTrace (qMatPow (companionMat A) k)
  let pB := fun k => qMatTrace (qMatPow (companionMat B) k)
  newtonGirardPoly (m * n) (newtonGirardSumPower pA pB)

/-- Newton–Girard composed product polynomial directly from companion power-sum traces. -/
@[expose] public def newtonGirardComposedProd (A B : FmpqPoly) : FmpqPoly :=
  let m := A.length - 1; let n := B.length - 1
  let pA := fun k => qMatTrace (qMatPow (companionMat A) k)
  let pB := fun k => qMatTrace (qMatPow (companionMat B) k)
  newtonGirardPoly (m * n) (newtonGirardProdPower pA pB)

private theorem qMatTrace_kroneckerProd (A B : FmpqMat) :
    qMatTrace (kroneckerProd A B) = qMatTrace A * qMatTrace B := by
  unfold qMatTrace
  have hrows : (kroneckerProd A B).rows = A.rows * B.rows := rfl
  rw [hrows]
  have hcon : polyRatSum (fun r => (kroneckerProd A B).get r r) (A.rows * B.rows) =
      polyRatSum (fun r => A.get (r / B.rows) (r / B.rows) * B.get (r % B.rows) (r % B.rows))
        (A.rows * B.rows) :=
    polyRatSum_congr fun r hr => by
      unfold kroneckerProd; exact qMatOfFn_get (A.rows * B.rows) (A.rows * B.rows) _ hr hr
  rw [hcon, polyRatSum_prod_index (fun i j => A.get i i * B.get j j) A.rows B.rows,
    polyRatSum_mul_right]
  apply polyRatSum_congr; intro i _; rw [← polyRatSum_mul_left]

private theorem kroneckerProd_mul_get {A1 A2 B1 B2 : FmpqMat}
    (hA1 : A1.rows = A1.cols) (hA2 : A2.rows = A1.rows) (hA2s : A2.rows = A2.cols)
    (hB1 : B1.rows = B1.cols) (hB2 : B2.rows = B1.rows) (hB2s : B2.rows = B2.cols)
    {r c : Nat} (hr : r < A1.rows * B1.rows) (hc : c < A1.rows * B1.rows) :
    (qMatMul (kroneckerProd A1 B1) (kroneckerProd A2 B2)).get r c =
      (kroneckerProd (qMatMul A1 A2) (qMatMul B1 B2)).get r c := by
  let m := A1.rows; let n := B1.rows
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    have : r < m * 0 := h0 ▸ hr
    rw [Nat.mul_zero] at this; exact Nat.not_lt_zero _ this
  have hr1 : r / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr2 : r % n < n := Nat.mod_lt r hn
  have hc1 : c / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hc2 : c % n < n := Nat.mod_lt c hn
  have hdim : (kroneckerProd A1 B1).cols = (kroneckerProd A2 B2).rows := by
    change A1.rows * B1.rows = A2.rows * B2.rows; rw [hA2, hB2]
  rw [qMatMul_get (a := kroneckerProd A1 B1) (b := kroneckerProd A2 B2) hdim hr
    (by change c < A2.rows * B2.rows; rw [hA2, hB2]; exact hc)]
  have hR : (kroneckerProd (qMatMul A1 A2) (qMatMul B1 B2)).get r c =
      (qMatMul A1 A2).get (r / n) (c / n) * (qMatMul B1 B2).get (r % n) (c % n) := by
    unfold kroneckerProd
    exact qMatOfFn_get (m * n) (m * n) _ hr hc
  rw [hR]
  have hL : polyRatSum
      (fun k => (kroneckerProd A1 B1).get r k * (kroneckerProd A2 B2).get k c) (m * n) =
      polyRatSum (fun k => (A1.get (r / n) (k / n) * A2.get (k / n) (c / n)) *
        (B1.get (r % n) (k % n) * B2.get (k % n) (c % n))) (m * n) := by
    apply polyRatSum_congr; intro k hk
    have h1 : (kroneckerProd A1 B1).get r k = A1.get (r / n) (k / n) * B1.get (r % n) (k % n) :=
      qMatOfFn_get (m * n) (m * n) _ hr hk
    have h2 : (kroneckerProd A2 B2).get k c = A2.get (k / n) (c / n) * B2.get (k % n) (c % n) := by
      unfold kroneckerProd
      rw [qMatOfFn_get (A2.rows * B2.rows) (A2.rows * B2.rows) _ (by rw [hA2, hB2]; exact hk)
        (by rw [hA2, hB2]; exact hc), hB2]
    rw [h1, h2]; grind
  change polyRatSum
      (fun k => (kroneckerProd A1 B1).get r k * (kroneckerProd A2 B2).get k c) (m * n) = _
  rw [hL, polyRatSum_prod_index (fun k1 k2 =>
    (A1.get (r / n) k1 * A2.get k1 (c / n)) * (B1.get (r % n) k2 * B2.get k2 (c % n))) m n]
  rw [qMatMul_get (a := A1) (b := A2) (by rw [← hA1, hA2]) hr1 (by rw [← hA2s, hA2]; exact hc1),
    qMatMul_get (a := B1) (b := B2) (by rw [← hB1, hB2]) hr2 (by rw [← hB2s, hB2]; exact hc2),
    ← hA1, ← hB1, polyRatSum_mul_right]
  apply polyRatSum_congr; intro k1 _; rw [← polyRatSum_mul_left]

private theorem qMatPow_kroneckerProd_get {A B : FmpqMat}
    (hA : A.rows = A.cols) (hB : B.rows = B.cols) (k : Nat)
    {r c : Nat} (hr : r < A.rows * B.rows) (hc : c < A.rows * B.rows) :
    (qMatPow (kroneckerProd A B) k).get r c =
      (kroneckerProd (qMatPow A k) (qMatPow B k)).get r c := by
  let m := A.rows; let n := B.rows
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    have : r < m * 0 := h0 ▸ hr
    rw [Nat.mul_zero] at this; exact Nat.not_lt_zero _ this
  induction k generalizing r c with
  | zero =>
    have hr1 : r / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr2 : r % n < n := Nat.mod_lt r hn
    have hc1 : c / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hc2 : c % n < n := Nat.mod_lt c hn
    have hL : (qMatPow (kroneckerProd A B) 0).get r c = if r = c then 1 else 0 :=
      qMatOfFn_get (m * n) (m * n) _ hr hc
    have hR : (kroneckerProd (qMatPow A 0) (qMatPow B 0)).get r c =
        (qMatPow A 0).get (r / n) (c / n) * (qMatPow B 0).get (r % n) (c % n) :=
      qMatOfFn_get (m * n) (m * n) _ hr hc
    have hA0 : (qMatPow A 0).get (r / n) (c / n) = if r / n = c / n then 1 else 0 :=
      qMatOfFn_get m m _ hr1 hc1
    have hB0 : (qMatPow B 0).get (r % n) (c % n) = if r % n = c % n then 1 else 0 :=
      qMatOfFn_get n n _ hr2 hc2
    rw [hL, hR, hA0, hB0]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : ¬ (r / n = c / n ∧ r % n = c % n) := fun ⟨h1, h2⟩ =>
        hrc (by rw [← Nat.div_add_mod r n, ← Nat.div_add_mod c n, h1, h2])
      by_cases h1 : r / n = c / n
      · have h2 : r % n ≠ c % n := fun h => hne ⟨h1, h⟩
        simp [hrc, h1, h2]
      · simp [hrc, h1]
  | succ t iht =>
    have hdA := qMatPow_dims A hA t
    have hdB := qMatPow_dims B hB t
    have hdP := qMatPow_dims (kroneckerProd A B) rfl t
    change (qMatMul (kroneckerProd A B) (qMatPow (kroneckerProd A B) t)).get r c =
      (kroneckerProd (qMatMul A (qMatPow A t)) (qMatMul B (qMatPow B t))).get r c
    rw [← kroneckerProd_mul_get hA hdA.1 (by rw [hdA.1, hdA.2])
      hB hdB.1 (by rw [hdB.1, hdB.2]) hr hc]
    have hL := qMatMul_get (a := kroneckerProd A B) (b := qMatPow (kroneckerProd A B) t)
      (by exact hdP.1.symm) hr (by rw [hdP.2]; exact hc)
    have hR := qMatMul_get (a := kroneckerProd A B)
      (b := kroneckerProd (qMatPow A t) (qMatPow B t))
      (by change m * n = (qMatPow A t).rows * (qMatPow B t).rows; rw [hdA.1, hdB.1]) hr
      (by change c < (qMatPow A t).rows * (qMatPow B t).rows; rw [hdA.1, hdB.1]; exact hc)
    rw [hL, hR]
    apply polyRatSum_congr; intro k hk
    rw [iht hk hc]

private theorem qMatTrace_kroneckerProd_pow {A B : FmpqMat}
    (hA : A.rows = A.cols) (hB : B.rows = B.cols) (k : Nat) :
    qMatTrace (qMatPow (kroneckerProd A B) k) =
      qMatTrace (qMatPow A k) * qMatTrace (qMatPow B k) := by
  have hdP := qMatPow_dims (kroneckerProd A B) rfl k
  have hdA := qMatPow_dims A hA k
  have hdB := qMatPow_dims B hB k
  have htr : qMatTrace (qMatPow (kroneckerProd A B) k) =
      qMatTrace (kroneckerProd (qMatPow A k) (qMatPow B k)) := by
    unfold qMatTrace
    have hrows : (kroneckerProd (qMatPow A k) (qMatPow B k)).rows = A.rows * B.rows := by
      change (qMatPow A k).rows * (qMatPow B k).rows = _; rw [hdA.1, hdB.1]
    rw [hdP.1, hrows]
    exact polyRatSum_congr fun r hr => qMatPow_kroneckerProd_get hA hB k hr hr
  rw [htr, qMatTrace_kroneckerProd]

private theorem qMatPow_kroneckerSum_get {A B : FmpqMat}
    (hA : A.rows = A.cols) (hB : B.rows = B.cols) (k : Nat)
    {r c : Nat} (hr : r < A.rows * B.rows) (hc : c < A.rows * B.rows) :
    (qMatPow (kroneckerSum A B) k).get r c =
      polyRatSum (fun j => (nat_choose_rec k j : Rat) *
        (kroneckerProd (qMatPow A j) (qMatPow B (k - j))).get r c) (k + 1) := by
  let m := A.rows; let n := B.rows
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    have : r < m * 0 := h0 ▸ hr
    rw [Nat.mul_zero] at this; exact Nat.not_lt_zero _ this
  have hsumSplit : ∀ i j, i < m * n → j < m * n →
      (kroneckerSum A B).get i j =
        (kroneckerProd A (qMatOne n)).get i j + (kroneckerProd (qMatOne m) B).get i j := by
    intro i j hi hj
    have hi1 : i / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hi2 : i % n < n := Nat.mod_lt i hn
    have hj1 : j / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj2 : j % n < n := Nat.mod_lt j hn
    have hS : (kroneckerSum A B).get i j =
        (if i % n = j % n then A.get (i / n) (j / n) else 0) +
        (if i / n = j / n then B.get (i % n) (j % n) else 0) :=
      qMatOfFn_get (m * n) (m * n) _ hi hj
    have hP1 : (kroneckerProd A (qMatOne n)).get i j =
        A.get (i / n) (j / n) * (qMatOne n).get (i % n) (j % n) :=
      qMatOfFn_get (m * n) (m * n) _ hi hj
    have hP2 : (kroneckerProd (qMatOne m) B).get i j =
        (qMatOne m).get (i / n) (j / n) * B.get (i % n) (j % n) :=
      qMatOfFn_get (m * n) (m * n) _ hi hj
    have hI1 : (qMatOne n).get (i % n) (j % n) = if i % n = j % n then 1 else 0 :=
      qMatOfFn_get n n _ hi2 hj2
    have hI2 : (qMatOne m).get (i / n) (j / n) = if i / n = j / n then 1 else 0 :=
      qMatOfFn_get m m _ hi1 hj1
    rw [hS, hP1, hP2, hI1, hI2]
    split <;> split <;> grind
  induction k generalizing r c with
  | zero =>
    simp only [polyRatSum, nat_choose_rec, Nat.sub_zero]
    have h0 : (qMatPow (kroneckerSum A B) 0).get r c =
        (qMatPow (kroneckerProd A B) 0).get r c := rfl
    rw [h0, qMatPow_kroneckerProd_get hA hB 0 hr hc]; grind
  | succ t iht =>
    have hr1 : r / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr2 : r % n < n := Nat.mod_lt r hn
    have hc1 : c / n < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hc2 : c % n < n := Nat.mod_lt c hn
    have hdS := qMatPow_dims (kroneckerSum A B) rfl t
    change (qMatMul (kroneckerSum A B) (qMatPow (kroneckerSum A B) t)).get r c = _
    rw [qMatMul_get (a := kroneckerSum A B) (b := qMatPow (kroneckerSum A B) t)
      hdS.1.symm hr (by rw [hdS.2]; exact hc)]
    have hcon : polyRatSum
        (fun u => (kroneckerSum A B).get r u * (qMatPow (kroneckerSum A B) t).get u c)
          (m * n) =
        polyRatSum (fun j => (nat_choose_rec t j : Rat) *
          (kroneckerProd (qMatPow A (j + 1)) (qMatPow B (t - j))).get r c) (t + 1) +
        polyRatSum (fun j => (nat_choose_rec t j : Rat) *
          (kroneckerProd (qMatPow A j) (qMatPow B (t - j + 1))).get r c) (t + 1) := by
      have h1 : polyRatSum
          (fun u => (kroneckerSum A B).get r u * (qMatPow (kroneckerSum A B) t).get u c)
            (m * n) =
          polyRatSum (fun u => polyRatSum (fun j => (nat_choose_rec t j : Rat) *
            ((kroneckerProd A (qMatOne n)).get r u *
              (kroneckerProd (qMatPow A j) (qMatPow B (t - j))).get u c +
             (kroneckerProd (qMatOne m) B).get r u *
              (kroneckerProd (qMatPow A j) (qMatPow B (t - j))).get u c)) (t + 1)) (m * n) := by
        apply polyRatSum_congr; intro u hu
        rw [hsumSplit r u hr hu, iht hu hc, polyRatSum_mul_left]
        apply polyRatSum_congr; intro j _; grind
      rw [h1, polyRatSum_swap, ← polyRatSum_add]
      apply polyRatSum_congr; intro j _
      have hdAj := qMatPow_dims A hA j
      have hdBj := qMatPow_dims B hB (t - j)
      have hX := kroneckerProd_mul_get hA hdAj.1 (by rw [hdAj.1, hdAj.2])
        (B1 := qMatOne n) rfl hdBj.1 (by rw [hdBj.1, hdBj.2]) hr hc
      have hY := kroneckerProd_mul_get (A1 := qMatOne m) rfl hdAj.1 (by rw [hdAj.1, hdAj.2])
        hB hdBj.1 (by rw [hdBj.1, hdBj.2]) hr hc
      have h1B : ∀ i1 j1, i1 < n → j1 < n → (qMatMul (qMatOne n) (qMatPow B (t - j))).get i1 j1 =
          (qMatPow B (t - j)).get i1 j1 := by
        intro i1 j1 hi1 hj1
        rw [qMatMul_get (a := qMatOne n) (b := qMatPow B (t - j)) hdBj.1.symm hi1
          (by rw [hdBj.2]; exact hj1)]
        rw [polyRatSum_congr (fun u hu => by
          have hg : (qMatOne n).get i1 u = if i1 = u then 1 else 0 :=
            qMatOfFn_get n n _ hi1 hu
          rw [hg])]
        change polyRatSum _ n = _
        rw [polyRatSum_single _ hi1 (fun u _ hne => by simp [Ne.symm hne])]
        simp only [↓reduceIte, Rat.one_mul]
      have h1A : ∀ i1 j1, i1 < m → j1 < m → (qMatMul (qMatOne m) (qMatPow A j)).get i1 j1 =
          (qMatPow A j).get i1 j1 := by
        intro i1 j1 hi1 hj1
        rw [qMatMul_get (a := qMatOne m) (b := qMatPow A j) hdAj.1.symm hi1
          (by rw [hdAj.2]; exact hj1)]
        rw [polyRatSum_congr (fun u hu => by
          have hg : (qMatOne m).get i1 u = if i1 = u then 1 else 0 :=
            qMatOfFn_get m m _ hi1 hu
          rw [hg])]
        change polyRatSum _ m = _
        rw [polyRatSum_single _ hi1 (fun u _ hne => by simp [Ne.symm hne])]
        simp only [↓reduceIte, Rat.one_mul]
      have hX' : polyRatSum (fun u => (kroneckerProd A (qMatOne n)).get r u *
            (kroneckerProd (qMatPow A j) (qMatPow B (t - j))).get u c) (m * n) =
          (kroneckerProd (qMatPow A (j + 1)) (qMatPow B (t - j))).get r c := by
        have hm := qMatMul_get (a := kroneckerProd A (qMatOne n))
          (b := kroneckerProd (qMatPow A j) (qMatPow B (t - j)))
          (by change m * n = (qMatPow A j).rows * (qMatPow B (t - j)).rows; rw [hdAj.1, hdBj.1]) hr
          (by
            change c < (qMatPow A j).rows * (qMatPow B (t - j)).rows
            rw [hdAj.1, hdBj.1]; exact hc)
        change polyRatSum _ (kroneckerProd A (qMatOne n)).cols = _
        rw [← hm, hX]
        have hL1 : (kroneckerProd (qMatMul A (qMatPow A j))
            (qMatMul (qMatOne n) (qMatPow B (t - j)))).get r c =
            (qMatMul A (qMatPow A j)).get (r / n) (c / n) *
              (qMatMul (qMatOne n) (qMatPow B (t - j))).get (r % n) (c % n) :=
          qMatOfFn_get (m * n) (m * n) _ hr hc
        have hR1 : (kroneckerProd (qMatPow A (j + 1)) (qMatPow B (t - j))).get r c =
            (qMatPow A (j + 1)).get (r / n) (c / n) * (qMatPow B (t - j)).get (r % n) (c % n) := by
          unfold kroneckerProd
          rw [qMatOfFn_get ((qMatPow A (j + 1)).rows * (qMatPow B (t - j)).rows)
            ((qMatPow A (j + 1)).rows * (qMatPow B (t - j)).rows) _
            (by rw [(qMatPow_dims A hA (j + 1)).1, hdBj.1]; exact hr)
            (by rw [(qMatPow_dims A hA (j + 1)).1, hdBj.1]; exact hc), hdBj.1]
        rw [hL1, hR1, h1B (r % n) (c % n) hr2 hc2]; rfl
      have hY' : polyRatSum (fun u => (kroneckerProd (qMatOne m) B).get r u *
            (kroneckerProd (qMatPow A j) (qMatPow B (t - j))).get u c) (m * n) =
          (kroneckerProd (qMatPow A j) (qMatPow B (t - j + 1))).get r c := by
        have hm := qMatMul_get (a := kroneckerProd (qMatOne m) B)
          (b := kroneckerProd (qMatPow A j) (qMatPow B (t - j)))
          (by change m * n = (qMatPow A j).rows * (qMatPow B (t - j)).rows; rw [hdAj.1, hdBj.1]) hr
          (by
            change c < (qMatPow A j).rows * (qMatPow B (t - j)).rows
            rw [hdAj.1, hdBj.1]; exact hc)
        change polyRatSum _ (kroneckerProd (qMatOne m) B).cols = _
        rw [← hm, hY]
        have hL1 : (kroneckerProd (qMatMul (qMatOne m) (qMatPow A j))
            (qMatMul B (qMatPow B (t - j)))).get r c =
            (qMatMul (qMatOne m) (qMatPow A j)).get (r / n) (c / n) *
              (qMatMul B (qMatPow B (t - j))).get (r % n) (c % n) :=
          qMatOfFn_get (m * n) (m * n) _ hr hc
        have hR1 : (kroneckerProd (qMatPow A j) (qMatPow B (t - j + 1))).get r c =
            (qMatPow A j).get (r / n) (c / n) * (qMatPow B (t - j + 1)).get (r % n) (c % n) := by
          unfold kroneckerProd
          rw [qMatOfFn_get ((qMatPow A j).rows * (qMatPow B (t - j + 1)).rows)
            ((qMatPow A j).rows * (qMatPow B (t - j + 1)).rows) _
            (by rw [hdAj.1, (qMatPow_dims B hB (t - j + 1)).1]; exact hr)
            (by rw [hdAj.1, (qMatPow_dims B hB (t - j + 1)).1]; exact hc),
            (qMatPow_dims B hB (t - j + 1)).1]
        rw [hL1, hR1, h1A (r / n) (c / n) hr1 hc1]; rfl
      rw [← polyRatSum_mul_left, polyRatSum_add, hX', hY']; grind
    change polyRatSum (fun u => (kroneckerSum A B).get r u *
      (qMatPow (kroneckerSum A B) t).get u c) (m * n) = _
    rw [hcon]
    -- Pascal's triangle reindexing: exact same 12 lines as cComplex_binomial!
    have hA' : polyRatSum (fun j => (nat_choose_rec t j : Rat) *
          (kroneckerProd (qMatPow A (j + 1)) (qMatPow B (t - j))).get r c) (t + 1) =
        polyRatSum (fun j => if j = 0 then (0 : Rat) else (nat_choose_rec t (j - 1) : Rat) *
          (kroneckerProd (qMatPow A j) (qMatPow B (t + 1 - j))).get r c) (t + 2) := by
      suffices ∀ s, s ≤ t + 1 →
          polyRatSum (fun j => (nat_choose_rec t j : Rat) *
            (kroneckerProd (qMatPow A (j + 1)) (qMatPow B (t - j))).get r c) s =
          polyRatSum (fun j => if j = 0 then (0 : Rat) else (nat_choose_rec t (j - 1) : Rat) *
            (kroneckerProd (qMatPow A j) (qMatPow B (t + 1 - j))).get r c) (s + 1) from
        this (t + 1) (Nat.le_refl _)
      intro s; induction s with
      | zero => intro _; simp only [polyRatSum, ↓reduceIte]; grind
      | succ u ihu =>
        intro hu
        have hsub : t + 1 - (u + 1) = t - u := by omega
        simp only [polyRatSum, ihu (by omega), Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ↓reduceIte, Nat.add_sub_cancel, hsub]
    have hB' : polyRatSum (fun j => (nat_choose_rec t j : Rat) *
          (kroneckerProd (qMatPow A j) (qMatPow B (t - j + 1))).get r c) (t + 1) =
        polyRatSum (fun j => (nat_choose_rec t j : Rat) *
          (kroneckerProd (qMatPow A j) (qMatPow B (t + 1 - j))).get r c) (t + 2) := by
      change _ = polyRatSum (fun j => (nat_choose_rec t j : Rat) *
          (kroneckerProd (qMatPow A j) (qMatPow B (t + 1 - j))).get r c) (t + 1) +
        (nat_choose_rec t (t + 1) : Rat) *
          (kroneckerProd (qMatPow A (t + 1)) (qMatPow B (t + 1 - (t + 1)))).get r c
      rw [nat_choose_gt (show t < t + 1 by omega)]
      have hcon2 : polyRatSum (fun j => (nat_choose_rec t j : Rat) *
            (kroneckerProd (qMatPow A j) (qMatPow B (t - j + 1))).get r c) (t + 1) =
          polyRatSum (fun j => (nat_choose_rec t j : Rat) *
            (kroneckerProd (qMatPow A j) (qMatPow B (t + 1 - j))).get r c) (t + 1) := by
        apply polyRatSum_congr; intro j hj
        rw [show t - j + 1 = t + 1 - j by omega]
      rw [hcon2]; grind
    rw [hA', hB', ← polyRatSum_add]
    apply polyRatSum_congr; intro j _
    cases j with
    | zero => simp only [↓reduceIte, nat_choose_rec]; grind
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, nat_choose_rec, Rat.natCast_add]; grind

private theorem qMatTrace_kroneckerSum_pow {A B : FmpqMat}
    (hA : A.rows = A.cols) (hB : B.rows = B.cols) (k : Nat) :
    qMatTrace (qMatPow (kroneckerSum A B) k) =
      newtonGirardSumPower (fun j => qMatTrace (qMatPow A j))
        (fun j => qMatTrace (qMatPow B j)) k := by
  have hdS := qMatPow_dims (kroneckerSum A B) rfl k
  unfold qMatTrace newtonGirardSumPower
  have hrows : (kroneckerSum A B).rows = A.rows * B.rows := rfl
  rw [hdS.1, hrows]
  have hcon : polyRatSum (fun r => (qMatPow (kroneckerSum A B) k).get r r) (A.rows * B.rows) =
      polyRatSum (fun r => polyRatSum (fun j => (nat_choose_rec k j : Rat) *
        (kroneckerProd (qMatPow A j) (qMatPow B (k - j))).get r r) (k + 1)) (A.rows * B.rows) :=
    polyRatSum_congr fun r hr => qMatPow_kroneckerSum_get hA hB k hr hr
  rw [hcon, polyRatSum_swap]
  apply polyRatSum_congr; intro j _
  rw [← polyRatSum_mul_left]
  have htr : polyRatSum (fun r => (kroneckerProd (qMatPow A j) (qMatPow B (k - j))).get r r)
        (A.rows * B.rows) =
      qMatTrace (qMatPow A j) * qMatTrace (qMatPow B (k - j)) := by
    have hdA := qMatPow_dims A hA j
    have hdB := qMatPow_dims B hB (k - j)
    have h1 := qMatTrace_kroneckerProd (qMatPow A j) (qMatPow B (k - j))
    unfold qMatTrace at h1
    have hkr : (kroneckerProd (qMatPow A j) (qMatPow B (k - j))).rows = A.rows * B.rows := by
      change (qMatPow A j).rows * (qMatPow B (k - j)).rows = _; rw [hdA.1, hdB.1]
    rw [hkr] at h1
    exact h1
  rw [htr, ← Rat.mul_assoc]; rfl

public theorem newtonGirardComposedSum_eq_composedSum (A B : FmpqPoly) :
    newtonGirardComposedSum A B = composedSum A B := by
  unfold newtonGirardComposedSum composedSum
  rw [← newtonGirard_eq_charpoly (M := kroneckerSum (companionMat A) (companionMat B)) rfl]
  unfold newtonGirardPoly
  congr 1
  have hfun : (fun k => qMatTrace (qMatPow (kroneckerSum (companionMat A) (companionMat B)) k)) =
      newtonGirardSumPower (fun k => qMatTrace (qMatPow (companionMat A) k))
        (fun k => qMatTrace (qMatPow (companionMat B) k)) := by
    funext k; exact qMatTrace_kroneckerSum_pow rfl rfl k
  rw [hfun]; rfl

public theorem newtonGirardComposedProd_eq_composedProd (A B : FmpqPoly) :
    newtonGirardComposedProd A B = composedProd A B := by
  unfold newtonGirardComposedProd composedProd
  rw [← newtonGirard_eq_charpoly (M := kroneckerProd (companionMat A) (companionMat B)) rfl]
  unfold newtonGirardPoly
  congr 1
  have hfun : (fun k => qMatTrace (qMatPow (kroneckerProd (companionMat A) (companionMat B)) k)) =
      newtonGirardProdPower (fun k => qMatTrace (qMatPow (companionMat A) k))
        (fun k => qMatTrace (qMatPow (companionMat B) k)) := by
    funext k; exact qMatTrace_kroneckerProd_pow rfl rfl k
  rw [hfun]; rfl

/-- **Newton–Girard Composed Sum Root Soundness (`newtonGirardComposedSum_root`):** -/
public theorem newtonGirardComposedSum_root {A B : FmpqPoly} {α β : CComplex}
    (hA : qPolyIsMonic A) (hAlen : 2 ≤ A.length)
    (hB : qPolyIsMonic B) (hBlen : 2 ≤ B.length)
    (hrootA : evalQPolyComplex A α = (0, 0)) (hrootB : evalQPolyComplex B β = (0, 0)) :
    evalQPolyComplex (newtonGirardComposedSum A B) (α + β) = (0, 0) := by
  rw [newtonGirardComposedSum_eq_composedSum]
  exact composedSum_root hA hAlen hB hBlen hrootA hrootB

/-- **Newton–Girard Composed Product Root Soundness (`newtonGirardComposedProd_root`):** -/
public theorem newtonGirardComposedProd_root {A B : FmpqPoly} {α β : CComplex}
    (hA : qPolyIsMonic A) (hAlen : 2 ≤ A.length)
    (hB : qPolyIsMonic B) (hBlen : 2 ≤ B.length)
    (hrootA : evalQPolyComplex A α = (0, 0)) (hrootB : evalQPolyComplex B β = (0, 0)) :
    evalQPolyComplex (newtonGirardComposedProd A B) (α * β) = (0, 0) := by
  rw [newtonGirardComposedProd_eq_composedProd]
  exact composedProd_root hA hAlen hB hBlen hrootA hrootB


/-! ## `#assert_std3` Verification Guards -/

#assert_std3 companionMat_eigen
#assert_std3 kroneckerSum_eigen
#assert_std3 kroneckerProd_eigen
#assert_std3 composedSum_root
#assert_std3 composedProd_root
#assert_std3 companionPow_root
#assert_std3 newtonGirardComposedSum_eq_composedSum
#assert_std3 newtonGirardComposedProd_eq_composedProd
#assert_std3 newtonGirardComposedSum_root
#assert_std3 newtonGirardComposedProd_root

end LeanQbe.T.Examples.Flint.Proofs
