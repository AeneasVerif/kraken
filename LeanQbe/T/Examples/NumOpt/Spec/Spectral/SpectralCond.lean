/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.Spectral.SpectralCond`: Opt-In Noise Weighting, Schmid `MS`/`MS1`, & Cholesky Spec

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) exact theory over `ℚ` and every
`[ArchimedeanField R]` for the opt-in domain-adapted spectral conditioner layer:

1. **Matrix, Banded Lower-Triangular, & Quadratic-Form Algebra** (`Mat`, `LowerBand`, `quadFormR`,
   `frobSq`, Cauchy–Schwarz Frobenius perturbation `quadFormR_frob_bound`, and residual-error
   quadratic perturbation `half_normSqR_perturb_bound`).
2. **Multi-Derivative Noise-Weighted Objective** (`SpectralStack`, `multiFitR`,
   `unifiedMultiSpectralObjR`, `l0MultiSpectralObjR`, `unifiedL0MultiObjR`) covering both convex
   Tier-1/Tier-2 (`UnifiedProb`) and cardinality-constrained `ℓ₀` (`L0BwenProb` / `L0C1` Rashomon).
3. **Exact & Perturbed Banded Cholesky Compression Theorems** (`banded_cholesky_compression_exactR`,
   `banded_cholesky_compression_perturbedR`, `compressed_resR_eq`, `ar_whitener_diag_fold`).
4. **Exact Linear-Boundary Polynomial Nullspace Theorems** (`weighted_linear_extrap_const`,
   `weighted_linear_extrap_linear`, `weighted_linear_extrap_affineR`,
   `linear_extrap_preserves_affineR`, `filt_F0_const_idR`, `filt_F1_const_zeroR`,
   `filt_F1_linear_oneR`, `filt_F2_const_zeroR`, `filt_F2_linear_zeroR`, `filt_F2_affine_zeroR`,
   `general_nonunif_nullspace_transferR`) on all rows including boundaries.
5. **Compositional Optimality-Transfer Theorems** (`spectral_cond_unified_opt_transferR`,
   `spectral_cond_unified_exact_transferR`, `spectral_cond_l0_opt_transferR`,
   `spectral_cond_topm_rashomon_transferR`, `spectral_cond_frob_err_to_deltaR`) lifting any
   `tol`-optimal solution or Top-`M` Rashomon pool certified on compressed `BWN1` `(L^T X, L^T y)`
   to `(tol + δ_cond)`-optimality on `J_multi` over EVERY `[ArchimedeanField R]`.
6. **`SPC1` Conditioner Wire Format & Certified Output Constants** matching `bwen_spectral_cond.h`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec.Spectral

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField

/-! ### 0. Pure-Kernel `Rat` / `Nat` / `[ArchimedeanField R]` Micro-Kit -/

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
private local instance {R : Type u} [ArchimedeanField R] :
    Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)]

private theorem ar_neg_neg {R : Type u} [ArchimedeanField R] (a : R) : -(-a) = a :=
  add_left_cancel (c := -a) (by rw [add_neg_cancel, neg_add_cancel])
private theorem ar_neg_add {R : Type u} [ArchimedeanField R] (a b : R) : -(a + b) = -a + -b :=
  add_left_cancel (c := a + b) (by
    rw [add_neg_cancel, show a + b + (-a + -b) = (a + -a) + (b + -b) by ac_rfl,
      add_neg_cancel, add_neg_cancel, add_zero])
private theorem ar_neg_le_neg {R : Type u} [ArchimedeanField R] {a b : R} (h : a ≤ b) :
    -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  rw [show -a + -b + a = -b + (a + -a) by ac_rfl,
    show -a + -b + b = -a + (b + -b) by ac_rfl,
    add_neg_cancel, add_neg_cancel, add_zero, add_zero] at h1
  exact h1
private theorem ar_add_le {R : Type u} [ArchimedeanField R] {a b c d : R}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
private theorem ar_mul_sub {R : Type u} [ArchimedeanField R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
private theorem ar_sub_mul {R : Type u} [ArchimedeanField R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]
private theorem ar_ofRat_two_mul {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]
    exact congrArg ofRat (by
      change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add])
  rw [h2, right_distrib, one_mul]
private theorem ar_ofRat_half_two {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
  rw [← ofRat_mul]; exact congrArg ofRat r_half_mul_two
private theorem ar_transfer_2delta {R : Type u} [ArchimedeanField R]
    {f1 f2 g1 g2 p1 p2 tol δ : R}
    (hopt : (f1 + p1) - (f2 + p2) ≤ tol)
    (he1 : -δ ≤ f1 - g1 ∧ f1 - g1 ≤ δ)
    (he2 : -δ ≤ f2 - g2 ∧ f2 - g2 ≤ δ) :
    (g1 + p1) - (g2 + p2) ≤ tol + ofRat 2 * δ := by
  have h1 : g1 - f1 ≤ δ := by
    have h := ar_neg_le_neg he1.1
    rwa [ar_neg_neg, sub_eq_add_neg, ar_neg_add, ar_neg_neg, add_comm, ← sub_eq_add_neg] at h
  have hre : (g1 + p1) - (g2 + p2) = ((f1 + p1) - (f2 + p2)) + ((g1 - f1) + (f2 - g2)) := by
    simp only [sub_eq_add_neg, ar_neg_add]
    rw [show f1 + p1 + (-f2 + -p2) + (g1 + -f1 + (f2 + -g2)) =
      g1 + p1 + (-g2 + -p2) + (f1 + -f1) + (-f2 + f2) by ac_rfl,
      add_neg_cancel, neg_add_cancel, add_zero, add_zero]
  rw [hre, ar_ofRat_two_mul]
  exact ar_add_le hopt (ar_add_le h1 he2.2)

/-! ## 1. Matrix, Banded Factor, & Quadratic-Form Algebra (`ℚ` & `[ArchimedeanField R]`) -/

/-- Exact rational matrix of shape `m × n`. -/
public abbrev Mat (m n : Nat) : Type := Fin m → Fin n → Rat

@[expose] public def matTranspose {m n : Nat} (A : Mat m n) : Mat n m :=
  fun j i => A i j

@[expose] public def matMulVec {m n : Nat} (A : Mat m n) (v : RVec n) : RVec m :=
  fun i => finSum fun j => A i j * v j

@[expose] public def matMulVecR {m n : Nat} {R : Type u} [ArchimedeanField R]
    (A : Mat m n) (v : Fin n → R) : Fin m → R :=
  fun i => finSumR fun j => ofRat (A i j) * v j

@[expose] public def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => finSum fun t => A i t * B t j

@[expose] public def matSub {m n : Nat} (A B : Mat m n) : Mat m n :=
  fun i j => A i j - B i j

@[expose] public def diagMat {n : Nat} (w : RVec n) : Mat n n :=
  fun i j => if i = j then w i else 0

@[expose] public def idMat (n : Nat) : Mat n n :=
  fun i j => if i = j then 1 else 0

@[expose] public def quadForm {n : Nat} (M : Mat n n) (r : RVec n) : Rat :=
  dot r (matMulVec M r)

@[expose] public def quadFormR {n : Nat} {R : Type u} [ArchimedeanField R]
    (M : Mat n n) (r : Fin n → R) : R :=
  dotR r (matMulVecR M r)

@[expose] public def frobSq {m n : Nat} (E : Mat m n) : Rat :=
  finSum fun i => finSum fun j => ratSq (E i j)

/-- Banded lower-triangular matrix `L` of size `n × n` and half-bandwidth `b`, stored as
`band d j = L[j + d, j]` for `0 ≤ d ≤ b`, `0 ≤ j < n - d`. -/
public structure LowerBand (n b : Nat) where
  band : Nat → Nat → Rat

namespace LowerBand

@[expose] public def toMat {n b : Nat} (L : LowerBand n b) : Mat n n :=
  fun i j => if j.val ≤ i.val ∧ i.val - j.val ≤ b then L.band (i.val - j.val) j.val else 0

@[expose] public def gram {n b : Nat} (L : LowerBand n b) : Mat n n :=
  matMul L.toMat (matTranspose L.toMat)

@[expose] public def applyLT {n b : Nat} (L : LowerBand n b) (v : RVec n) : RVec n :=
  matMulVec (matTranspose L.toMat) v

@[expose] public def applyLTR {n b : Nat} {R : Type u} [ArchimedeanField R]
    (L : LowerBand n b) (v : Fin n → R) : Fin n → R :=
  matMulVecR (matTranspose L.toMat) v

@[expose] public def applyLTDiag {n b : Nat} (L : LowerBand n b) (w v : RVec n) : RVec n :=
  L.applyLT (fun i => w i * v i)

@[expose] public def applyLTDiagR {n b : Nat} {R : Type u} [ArchimedeanField R]
    (L : LowerBand n b) (w : RVec n) (v : Fin n → R) : Fin n → R :=
  L.applyLTR (fun i => ofRat (w i) * v i)

end LowerBand

/-- Symmetric lower-band matrix `M` stored via `band d j = M[j + d, j]` (`0 ≤ d ≤ b`). -/
@[expose] public def symBandMat (n b : Nat) (band : Nat → Nat → Rat) : Mat n n :=
  fun i j =>
    if j.val ≤ i.val then
      if i.val - j.val ≤ b then band (i.val - j.val) j.val else 0
    else
      if j.val - i.val ≤ b then band (j.val - i.val) i.val else 0

public section

private theorem absR_le_of_sqR_le {R : Type u} [ArchimedeanField R] {a B : R}
    (hB : 0 ≤ B) (hsq : sqR a ≤ sqR B) : absR a ≤ B := by
  have hsq' : sqR (absR a) ≤ sqR B := by rw [absR_sq a]; exact hsq
  by_cases hle : absR a ≤ B
  · exact hle
  · exfalso
    have hgt : B < absR a := lt_iff_le_not_le.mpr ⟨(le_total _ _).resolve_left hle, hle⟩
    have hpos : 0 < absR a :=
      lt_iff_le_not_le.mpr ⟨le_trans hB (le_of_lt hgt),
        fun h0 => (lt_iff_le_not_le.mp hgt).2 (le_trans h0 hB)⟩
    have hlt : sqR B < sqR (absR a) := by
      unfold sqR
      have ha := mul_le_mul_of_nonneg_left (le_of_lt hgt) hB
      have hb := mul_lt_mul_of_pos_right hgt hpos
      exact lt_iff_le_not_le.mpr ⟨le_trans ha (le_of_lt hb),
        fun hba => (lt_iff_le_not_le.mp hb).2 (le_trans hba ha)⟩
    exact (lt_iff_le_not_le.mp hlt).2 hsq'

private theorem foldl_add_comm_list {R : Type u} [ArchimedeanField R] {α β : Type}
    (xs : List α) (ys : List β) (f : α → β → R) :
    xs.foldl (fun acc a => acc + ys.foldl (fun bacc b => bacc + f a b) 0) 0 =
      ys.foldl (fun acc b => acc + xs.foldl (fun aacc a => aacc + f a b) 0) 0 := by
  have hshift : ∀ {γ : Type} (l : List γ) (g : γ → R) (init : R),
      l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
    intro γ l g
    induction l with
    | nil => intro init; simp only [List.foldl_nil]; exact (add_zero init).symm
    | cons c cs ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih (init + g c), ih (0 + g c), zero_add, add_assoc]
  have hadd : ∀ {γ : Type} (l : List γ) (g h : γ → R),
      l.foldl (fun acc x => acc + (g x + h x)) 0 =
        l.foldl (fun acc x => acc + g x) 0 + l.foldl (fun acc x => acc + h x) 0 := by
    intro γ l g h
    induction l with
    | nil => simp only [List.foldl_nil]; exact (add_zero 0).symm
    | cons c cs ih =>
      simp only [List.foldl_cons]
      rw [hshift cs (fun x => g x + h x), hshift cs g, hshift cs h, ih,
        zero_add, zero_add, zero_add]; ac_rfl
  have hzero : ∀ {γ : Type} (l : List γ), l.foldl (fun acc (_ : γ) => acc + (0 : R)) 0 = 0 := by
    intro γ l
    induction l with
    | nil => rfl
    | cons _ cs ih =>
      simp only [List.foldl_cons]
      rw [add_zero]
      exact ih
  have hcongr : ∀ {γ : Type} (l : List γ) (g h : γ → R), (∀ x, g x = h x) →
      l.foldl (fun acc x => acc + g x) 0 = l.foldl (fun acc x => acc + h x) 0 := by
    intro γ l g h he; rw [show g = h from funext he]
  induction xs with
  | nil => simp only [List.foldl_nil]; exact (hzero ys).symm
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [hshift as (fun x => ys.foldl (fun bacc b => bacc + f x b) 0), zero_add, ih]
    have hrew : ys.foldl (fun acc b => acc +
        as.foldl (fun aacc x => aacc + f x b) (0 + f a b)) 0 =
        ys.foldl (fun acc b => acc + (f a b + as.foldl (fun aacc x => aacc + f x b) 0)) 0 :=
      hcongr ys _ _ fun b => by rw [hshift as (fun x => f x b) (0 + f a b), zero_add]
    rw [hrew, hadd ys (fun b => f a b) (fun b => as.foldl (fun aacc x => aacc + f x b) 0)]

/-- Swap double finite sums over any `[ArchimedeanField R]`. -/
public theorem finSumR_comm {m n : Nat} {R : Type u} [ArchimedeanField R]
    (f : Fin m → Fin n → R) :
    finSumR (fun i => finSumR (fun j => f i j)) =
      finSumR (fun j => finSumR (fun i => f i j)) :=
  foldl_add_comm_list (List.finRange m) (List.finRange n) f

/-- Swap double finite sums over `Rat`. -/
public theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Rat) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) :=
  finSumR_comm (R := Rat) f

/-- `finSumR` right scalar distribution. -/
public theorem finSumR_mul_right {n : Nat} {R : Type u} [ArchimedeanField R]
    (f : Fin n → R) (c : R) :
    finSumR (fun i => f i * c) = finSumR f * c := by
  rw [mul_comm, ← finSumR_mul_left]
  exact finSumR_congr fun i => mul_comm (f i) c

/-- `finSum` right scalar distribution over `Rat`. -/
public theorem finSum_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    finSum (fun i => f i * c) = finSum f * c :=
  finSumR_mul_right (R := Rat) f c

/-- `finSumR` distributes over a `Fin n` Kronecker delta. -/
public theorem finSumR_ite_eq {n : Nat} {R : Type u} [ArchimedeanField R]
    (j : Fin n) (v : R) :
    finSumR (fun i : Fin n => if i = j then v else 0) = v := by
  have h1 : finSumR (fun i : Fin n => if i = j then v else 0) =
      finSumR (fun i : Fin n => (if i = j then ofRat (R := R) 1 else 0) * v) :=
    finSumR_congr fun i => by
      by_cases h : i = j <;> simp only [h, ↓reduceIte, one_mul, zero_mul]
  rw [h1, finSumR_mul_right]
  have h2 : finSumR (fun i : Fin n => if i = j then ofRat (R := R) 1 else 0) = ofRat 1 := by
    have hof : finSumR (fun i : Fin n => ofRat (R := R) (if i = j then (1 : Rat) else 0)) =
        ofRat (finSum (fun i : Fin n => if i = j then (1 : Rat) else 0)) := (ofRat_finSum _).symm
    have hcongr : finSumR (fun i : Fin n => if i = j then ofRat (R := R) 1 else 0) =
        finSumR (fun i : Fin n => ofRat (R := R) (if i = j then (1 : Rat) else 0)) :=
      finSumR_congr fun i => by
        by_cases h : i = j <;> simp only [h, ↓reduceIte, ofRat_zero]
    rw [hcongr, hof, finSum_ite_eq]
  rw [h2, one_mul]

private theorem diagMat_mulVecR {n : Nat} {R : Type u} [ArchimedeanField R]
    (w : RVec n) (v : Fin n → R) (i : Fin n) :
    matMulVecR (diagMat w) v i = ofRat (w i) * v i := by
  unfold matMulVecR diagMat
  have hEq : finSumR (fun j : Fin n => ofRat (R := R) (if i = j then w i else 0) * v j) =
      finSumR (fun j : Fin n => if j = i then ofRat (w i) * v i else 0) :=
    finSumR_congr fun j => by
      by_cases h : j = i
      · subst h; simp only [↓reduceIte]
      · have hne : i ≠ j := fun he => h he.symm
        simp only [h, hne, ↓reduceIte, ofRat_zero, zero_mul]
  rw [hEq, finSumR_ite_eq]

public theorem matMulVecR_ofRat {m n : Nat} {R : Type u} [ArchimedeanField R]
    (A : Mat m n) (v : RVec n) (i : Fin m) :
    matMulVecR A (fun j => ofRat (R := R) (v j)) i = ofRat (matMulVec A v i) := by
  unfold matMulVecR matMulVec
  rw [ofRat_finSum]
  exact finSumR_congr fun j => (ofRat_mul (A i j) (v j)).symm

public theorem quadFormR_ofRat {n : Nat} {R : Type u} [ArchimedeanField R]
    (M : Mat n n) (r : RVec n) :
    quadFormR M (fun i => ofRat (R := R) (r i)) = ofRat (quadForm M r) := by
  unfold quadFormR quadForm dotR dot
  rw [ofRat_finSum]
  exact finSumR_congr fun i => by rw [matMulVecR_ofRat, ofRat_mul]

public theorem matMul_vecR {m k n : Nat} {R : Type u} [ArchimedeanField R]
    (A : Mat m k) (B : Mat k n) (v : Fin n → R) (i : Fin m) :
    matMulVecR (matMul A B) v i = matMulVecR A (matMulVecR B v) i := by
  unfold matMulVecR matMul
  have h1 : finSumR (fun j => ofRat (finSum fun t => A i t * B t j) * v j) =
      finSumR (fun j => finSumR (fun t => ofRat (A i t) * (ofRat (B t j) * v j))) := by
    refine finSumR_congr fun j => ?_
    rw [ofRat_finSum, ← finSumR_mul_right]
    exact finSumR_congr fun t => by rw [ofRat_mul, mul_assoc]
  rw [h1, finSumR_comm]
  exact finSumR_congr fun t => finSumR_mul_left (ofRat (A i t)) (fun j => ofRat (B t j) * v j)

public theorem matMul_vec {m k n : Nat} (A : Mat m k) (B : Mat k n) (v : RVec n) (i : Fin m) :
    matMulVec (matMul A B) v i = matMulVec A (matMulVec B v) i :=
  matMul_vecR (R := Rat) A B v i

public theorem matMulVecR_sub {m n : Nat} {R : Type u} [ArchimedeanField R]
    (A : Mat m n) (u v : Fin n → R) (i : Fin m) :
    matMulVecR A (fun j => u j - v j) i = matMulVecR A u i - matMulVecR A v i := by
  unfold matMulVecR; rw [← finSumR_sub]
  exact finSumR_congr fun j => ar_mul_sub _ _ _

/-- **Compressed Residual Identity (`<= std3`):**
`(A y) - (A X) β = A (y - X β)` for ALL `β ∈ R^p`. -/
public theorem compressed_resR_eq {n p : Nat} {R : Type u} [ArchimedeanField R]
    (A : Mat n n) (X : Mat n p) (y : RVec n) (β : Fin p → R) (i : Fin n) :
    ofRat (matMulVec A y i) -
        finSumR (fun j : Fin p => ofRat (matMul A X i j) * β j) =
      matMulVecR A (fun r => ofRat (y r) - finSumR (fun j : Fin p => ofRat (X r j) * β j)) i := by
  rw [← matMulVecR_ofRat A y i, matMulVecR_sub]
  congr 1; exact matMul_vecR A X β i

public theorem normSqR_matTranspose_mulVec {m n : Nat} {R : Type u} [ArchimedeanField R]
    (A : Mat n m) (r : Fin n → R) :
    normSqR (matMulVecR (matTranspose A) r) = quadFormR (matMul A (matTranspose A)) r := by
  unfold normSqR quadFormR dotR sqR
  have h1 : finSumR (fun k : Fin m =>
        matMulVecR (matTranspose A) r k * matMulVecR (matTranspose A) r k) =
      finSumR (fun k : Fin m =>
        finSumR (fun i : Fin n => ofRat (A i k) * r i *
          matMulVecR (matTranspose A) r k)) := by
    refine finSumR_congr fun k => ?_
    unfold matMulVecR matTranspose; rw [← finSumR_mul_right]
  rw [h1, finSumR_comm]
  refine finSumR_congr fun i => ?_
  have h2 : finSumR (fun k : Fin m =>
        ofRat (A i k) * r i * matMulVecR (matTranspose A) r k) =
      r i * finSumR (fun k : Fin m =>
        ofRat (A i k) * matMulVecR (matTranspose A) r k) := by
    rw [← finSumR_mul_left]; exact finSumR_congr fun k => by ac_rfl
  rw [h2]; congr 1; exact (matMul_vecR A (matTranspose A) r i).symm

public theorem normSqR_matMulVec {m n : Nat} {R : Type u} [ArchimedeanField R]
    (A : Mat m n) (r : Fin n → R) :
    normSqR (matMulVecR A r) = quadFormR (matMul (matTranspose A) A) r :=
  normSqR_matTranspose_mulVec (matTranspose A) r

public theorem normSqR_weighted_matMulVec {m n : Nat} {R : Type u} [ArchimedeanField R]
    (W : RVec m) (A : Mat m n) (r : Fin n → R) :
    normSqR (fun i => ofRat (W i) * matMulVecR A r i) =
      quadFormR (fun a b => finSum fun i => ratSq (W i) * A i a * A i b) r := by
  let WA : Mat m n := fun i j => W i * A i j
  have hWA : (fun i => ofRat (W i) * matMulVecR A r i) = matMulVecR WA r := by
    funext i; unfold matMulVecR WA; rw [← finSumR_mul_left]
    exact finSumR_congr fun j => by rw [ofRat_mul, mul_assoc]
  rw [hWA, normSqR_matMulVec WA r]
  unfold quadFormR dotR matMulVecR matMul matTranspose WA ratSq
  refine finSumR_congr fun a => congrArg (r a * ·) (finSumR_congr fun b => ?_)
  congr 1; apply congrArg ofRat; exact finSum_congr fun i => by ac_rfl

/-- **Cauchy–Schwarz Frobenius Perturbation Bound (`<= std3`, zero `sqrt`):**
If `‖E‖_F^2 ≤ ε^2` with `0 ≤ ε`, then `|r^T E r| ≤ ε * ‖r‖₂²` for EVERY `r : Fin n → R`! -/
public theorem quadFormR_frob_bound {n : Nat} {R : Type u} [ArchimedeanField R]
    (E : Mat n n) {ε : Rat} (hε : 0 ≤ ε) (hfrob : frobSq E ≤ ratSq ε) (r : Fin n → R) :
    absR (quadFormR E r) ≤ ofRat ε * normSqR r := by
  have hnr : 0 ≤ normSqR r := normSqR_nonneg r
  have hcs1 : sqR (quadFormR E r) ≤ normSqR r * normSqR (matMulVecR E r) :=
    cauchy_schwarz_sqR r (matMulVecR E r)
  have hrow : ∀ i : Fin n,
      sqR (matMulVecR E r i) ≤
        finSumR (fun j : Fin n => ofRat (R := R) (ratSq (E i j))) * normSqR r := fun i => by
    have hcs_i := cauchy_schwarz_sqR (fun j : Fin n => ofRat (R := R) (E i j)) r
    have hnormE : normSqR (fun j : Fin n => ofRat (R := R) (E i j)) =
        finSumR (fun j : Fin n => ofRat (R := R) (ratSq (E i j))) := by
      unfold normSqR sqR ratSq; exact finSumR_congr fun j => (ofRat_mul (E i j) (E i j)).symm
    rwa [hnormE] at hcs_i
  have hsum_rows : normSqR (matMulVecR E r) ≤ ofRat (frobSq E) * normSqR r := by
    unfold normSqR frobSq
    have hle := finSumR_le hrow
    rw [finSumR_mul_right] at hle
    have hEq : finSumR (fun i : Fin n =>
          finSumR (fun j : Fin n => ofRat (R := R) (ratSq (E i j)))) =
        ofRat (finSum fun i => finSum fun j => ratSq (E i j)) := by
      rw [ofRat_finSum]; exact finSumR_congr fun i => (ofRat_finSum _).symm
    rwa [hEq] at hle
  have hsq_le : sqR (quadFormR E r) ≤ sqR (ofRat ε * normSqR r) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_rows hnr
    have h2 : ofRat (R := R) (frobSq E) ≤ ofRat (ratSq ε) := ofRat_le hfrob
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hnr) hnr
    have h4 : normSqR r * (ofRat (ratSq ε) * normSqR r) = sqR (ofRat ε * normSqR r) := by
      unfold sqR ratSq; rw [ofRat_mul]; ac_rfl
    exact le_trans (le_trans hcs1 h1) (le_trans h3 (h4 ▸ le_refl _))
  exact absR_le_of_sqR_le (mul_nonneg (ofRat_nonneg hε) hnr) hsq_le

/-- **Residual Quadratic Perturbation Bound (`<= std3`, zero `sqrt`):**
If `‖u - v‖₂² ≤ δ²` (`0 ≤ δ`) and `‖v‖₂² ≤ B²` (`0 ≤ B`), then
`|½ ‖u‖₂² - ½ ‖v‖₂²| ≤ δ * B + ½ δ²` over EVERY `[ArchimedeanField R]`! -/
public theorem half_normSqR_perturb_bound {n : Nat} {R : Type u} [ArchimedeanField R]
    (u v : Fin n → R) {δ B : R} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hdiff : normSqR (fun i => u i - v i) ≤ sqR δ) (hv : normSqR v ≤ sqR B) :
    absR (ofRat (1 / 2) * normSqR u - ofRat (1 / 2) * normSqR v) ≤
      δ * B + ofRat (1 / 2) * sqR δ := by
  let d : Fin n → R := fun i => u i - v i
  have hdecomp : normSqR u - normSqR v = ofRat 2 * dotR d v + normSqR d := by
    unfold normSqR dotR sqR d
    rw [← finSumR_sub, ← finSumR_mul_left, ← finSumR_add]
    refine finSumR_congr fun i => ?_
    rw [ar_ofRat_two_mul, ar_sub_mul, ar_sub_mul, ar_mul_sub, ar_mul_sub]
    simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]
    rw [show u i * v i + -(v i * v i) + (u i * v i + -(v i * v i)) +
          (u i * u i + -(u i * v i) + (-(v i * u i) + v i * v i)) =
        u i * u i + -(v i * v i) + (u i * v i + -(u i * v i)) +
          (u i * v i + -(u i * v i)) + (-(v i * v i) + v i * v i) by ac_rfl,
      add_neg_cancel, neg_add_cancel, add_zero, add_zero, add_zero]
  have hhalf : ofRat (1 / 2) * normSqR u - ofRat (1 / 2) * normSqR v =
      dotR d v + ofRat (1 / 2) * normSqR d := by
    rw [← ar_mul_sub, hdecomp, left_distrib, ← mul_assoc, ar_ofRat_half_two, one_mul]
  have hprod : normSqR d * normSqR v ≤ sqR (δ * B) := by
    have h1 : normSqR d * normSqR v ≤ sqR δ * sqR B :=
      le_trans (mul_le_mul_of_nonneg_right hdiff (normSqR_nonneg v))
        (mul_le_mul_of_nonneg_left hv (sqR_nonneg δ))
    have h2 : sqR δ * sqR B = sqR (δ * B) := by unfold sqR; ac_rfl
    exact h2 ▸ h1
  have hdot_le : absR (dotR d v) ≤ δ * B :=
    absR_le_of_sqR_le (mul_nonneg hδ hB) (le_trans (cauchy_schwarz_sqR d v) hprod)
  have htri : absR (dotR d v + ofRat (1 / 2) * normSqR d) ≤
      absR (dotR d v) + absR (ofRat (1 / 2) * normSqR d) := absR_triangle _ _
  have hd_abs : absR (ofRat (R := R) (1 / 2) * normSqR d) = ofRat (1 / 2) * normSqR d :=
    absR_of_nonneg (mul_nonneg (le_of_lt ofRat_half_pos) (normSqR_nonneg d))
  have hd_le : ofRat (R := R) (1 / 2) * normSqR d ≤ ofRat (1 / 2) * sqR δ :=
    mul_le_mul_of_nonneg_left hdiff (le_of_lt ofRat_half_pos)
  rw [hhalf]; exact le_trans htri (by rw [hd_abs]; exact ar_add_le hdot_le hd_le)

/-! ## 2. Multi-Derivative Noise-Weighted Stack & Objectives (`UnifiedProb` & `L0BwenProb`) -/

/-- Multi-derivative noise-weighted operator stack (`k = 0, 1, 2`):
`J_fit(r) = ½ ∑_{k=0}^2 α_k ‖W_k F_k r‖₂² + ½ δ ‖r‖₂²`. -/
public structure SpectralStack (n : Nat) where
  F : Fin 3 → Mat n n
  W : Fin 3 → RVec n
  alpha : Fin 3 → Rat
  delta : Rat
  halpha : ∀ k : Fin 3, 0 ≤ alpha k
  hdelta : 0 ≤ delta

namespace SpectralStack

@[expose] public def normalMat {n : Nat} (S : SpectralStack n) : Mat n n :=
  fun a b =>
    finSum (fun k : Fin 3 =>
      S.alpha k * finSum (fun i : Fin n => ratSq (S.W k i) * S.F k i a * S.F k i b)) +
    S.delta * idMat n a b

@[expose] public def multiFit {n : Nat} (S : SpectralStack n) (r : RVec n) : Rat :=
  (1 / 2) *
    (finSum (fun k : Fin 3 => S.alpha k * normSq (fun i => S.W k i * matMulVec (S.F k) r i)) +
      S.delta * normSq r)

@[expose] public def multiFitR {n : Nat} {R : Type u} [ArchimedeanField R]
    (S : SpectralStack n) (r : Fin n → R) : R :=
  ofRat (1 / 2) *
    (finSumR (fun k : Fin 3 =>
        ofRat (S.alpha k) * normSqR (fun i => ofRat (S.W k i) * matMulVecR (S.F k) r i)) +
      ofRat S.delta * normSqR r)

public theorem multiFitR_ofRat {n : Nat} {R : Type u} [ArchimedeanField R]
    (S : SpectralStack n) (r : RVec n) :
    S.multiFitR (fun i => ofRat (R := R) (r i)) = ofRat (S.multiFit r) := by
  unfold multiFitR multiFit
  rw [ofRat_mul, ofRat_add, ofRat_mul, ofRat_normSq, ofRat_finSum]
  congr 1; congr 1
  refine finSumR_congr fun k => ?_
  rw [ofRat_mul, ofRat_normSq]
  congr 1; unfold normSqR
  exact finSumR_congr fun i => by dsimp only; rw [matMulVecR_ofRat, ofRat_mul]

/-- **Exact Quadratic-Form Identity (`<= std3`):** `S.multiFitR r = ½ r^T S.normalMat r`. -/
public theorem multiFitR_eq_half_quadFormR {n : Nat} {R : Type u} [ArchimedeanField R]
    (S : SpectralStack n) (r : Fin n → R) :
    S.multiFitR r = ofRat (1 / 2) * quadFormR S.normalMat r := by
  unfold multiFitR; congr 1
  have hEach : ∀ k : Fin 3,
      normSqR (fun i => ofRat (S.W k i) * matMulVecR (S.F k) r i) =
        quadFormR (fun a b => finSum fun i => ratSq (S.W k i) * S.F k i a * S.F k i b) r :=
    fun k => normSqR_weighted_matMulVec (S.W k) (S.F k) r
  have hid : normSqR r = quadFormR (idMat n) r := by
    unfold normSqR quadFormR dotR sqR
    refine finSumR_congr fun a => congrArg (r a * ·) ?_
    have h1 : matMulVecR (idMat n) r a = ofRat (1 : Rat) * r a := diagMat_mulVecR (fun _ => 1) r a
    rw [h1, one_mul]
  have hK : finSumR (fun k : Fin 3 =>
        ofRat (S.alpha k) * normSqR (fun i => ofRat (S.W k i) * matMulVecR (S.F k) r i)) =
      finSumR (fun a : Fin n => r a * finSumR (fun b : Fin n =>
        ofRat (finSum fun k : Fin 3 =>
          S.alpha k * finSum fun i => ratSq (S.W k i) * S.F k i a * S.F k i b) * r b)) := by
    have h1 : finSumR (fun k : Fin 3 =>
          ofRat (S.alpha k) * normSqR (fun i => ofRat (S.W k i) * matMulVecR (S.F k) r i)) =
        finSumR (fun k : Fin 3 => finSumR (fun a : Fin n =>
          r a * (ofRat (S.alpha k) * finSumR (fun b : Fin n =>
            ofRat (finSum fun i => ratSq (S.W k i) * S.F k i a * S.F k i b) * r b)))) := by
      refine finSumR_congr fun k => ?_
      rw [hEach k]; unfold quadFormR dotR matMulVecR
      rw [← finSumR_mul_left]; exact finSumR_congr fun a => by ac_rfl
    rw [h1, finSumR_comm (m := 3) (n := n)]
    refine finSumR_congr fun a => ?_
    rw [finSumR_mul_left]
    refine congrArg (r a * ·) ?_
    have h2 : finSumR (fun k : Fin 3 =>
          ofRat (S.alpha k) * finSumR (fun b : Fin n =>
            ofRat (finSum fun i => ratSq (S.W k i) * S.F k i a * S.F k i b) * r b)) =
        finSumR (fun k : Fin 3 => finSumR (fun b : Fin n =>
          ofRat (S.alpha k * finSum fun i => ratSq (S.W k i) * S.F k i a * S.F k i b) * r b)) := by
      refine finSumR_congr fun k => ?_
      rw [← finSumR_mul_left]; exact finSumR_congr fun b => by rw [ofRat_mul, mul_assoc]
    rw [h2, finSumR_comm (m := 3) (n := n)]
    refine finSumR_congr fun b => ?_
    rw [ofRat_finSum, ← finSumR_mul_right]
  rw [hK, hid]
  unfold quadFormR dotR matMulVecR normalMat
  rw [← finSumR_mul_left, ← finSumR_add]
  refine finSumR_congr fun a => ?_
  have hd : ofRat S.delta * finSumR (fun b : Fin n => ofRat (idMat n a b) * r b) =
      finSumR (fun b : Fin n => ofRat (S.delta * idMat n a b) * r b) := by
    rw [← finSumR_mul_left]; exact finSumR_congr fun b => by rw [ofRat_mul, mul_assoc]
  have hmul : r a * finSumR (fun b : Fin n =>
      ofRat (finSum fun k : Fin 3 =>
        S.alpha k * finSum fun i => ratSq (S.W k i) * S.F k i a * S.F k i b) * r b) +
    ofRat S.delta * (r a * finSumR (fun b : Fin n => ofRat (idMat n a b) * r b)) =
    r a * (finSumR (fun b : Fin n =>
      ofRat (finSum fun k : Fin 3 =>
        S.alpha k * finSum fun i => ratSq (S.W k i) * S.F k i a * S.F k i b) * r b) +
      finSumR (fun b : Fin n => ofRat (S.delta * idMat n a b) * r b)) := by
    rw [← hd, left_distrib]; congr 1; ac_rfl
  rw [hmul, ← finSumR_add]; congr 1
  exact finSumR_congr fun b => by rw [ofRat_add, right_distrib]

end SpectralStack

/-- Multi-derivative noise-weighted convex Tier-1/Tier-2 objective over `Rat`. -/
@[expose] public def unifiedMultiSpectralObj (P : UnifiedProb)
    (S : SpectralStack P.n) (β : RVec P.p) (s : Fin P.effNg → Rat) : Rat :=
  S.multiFit (P.res β) + finSum (fun g : Fin P.effNg => P.blockPen g β (s g))

/-- Multi-derivative noise-weighted convex Tier-1/Tier-2 objective over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def unifiedMultiSpectralObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (S : SpectralStack P.n) (β : Fin P.p → R) (s : Fin P.effNg → R) : R :=
  S.multiFitR (P.resR β) + finSumR (fun g : Fin P.effNg => P.blockPenR g β (s g))

/-- Multi-derivative noise-weighted `L0BwenProb` objective over `Rat`. -/
@[expose] public def l0MultiSpectralObj {n p : Nat} (P : L0BwenProb n p)
    (S : SpectralStack n) (β : RVec p) : Rat :=
  S.multiFit (P.res β) + finSum (fun j => P.primalL0Coord j (β j))

/-- Multi-derivative noise-weighted `L0BwenProb` objective over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def l0MultiSpectralObjR {n p : Nat}
    {R : Type u} [ArchimedeanField R] (P : L0BwenProb n p)
    (S : SpectralStack n) (β : Fin p → R) : R :=
  S.multiFitR (P.resR β) +
    finSumR (fun j =>
      (open Classical in if β j = 0 then (0 : R) else ofRat (P.lam0 j)) +
        P.toBwenProblem.penCoordR j (β j))

/-- Multi-derivative noise-weighted `UnifiedProb + lam0` objective (matching `L0CardChecker`)
over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def unifiedL0MultiObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (S : SpectralStack P.n) (β : Fin P.p → R) : R :=
  S.multiFitR (P.resR β) +
    finSumR (fun j =>
      (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (β j))

/-- Compressed `UnifiedProb + lam0` objective over `[ArchimedeanField R]`. -/
@[expose] public noncomputable def unifiedL0ObjR {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) (β : Fin P.p → R) : R :=
  ofRat (1 / 2) * normSqR (P.resR β) +
    finSumR (fun j =>
      (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (β j))

/-! ## 3. Exact & Perturbed Banded Cholesky Compression Theorems (`<= std3`) -/

/-- **Exact Banded Cholesky Compression Theorem (`<= std3`, `[ArchimedeanField R]`):**
Whenever `L L^T = ∑_{k=0}^2 α_k F_k^T W_k^2 F_k + δ I_n`, for EVERY residual `r ∈ R^n`:
`½ ‖L^T r‖₂² = ½ ∑_{k=0}^2 α_k ‖W_k F_k r‖₂² + ½ δ ‖r‖₂²`! -/
public theorem banded_cholesky_compression_exactR {n b : Nat} {R : Type u} [ArchimedeanField R]
    (S : SpectralStack n) (L : LowerBand n b)
    (hchol : ∀ i j : Fin n, L.gram i j = S.normalMat i j) (r : Fin n → R) :
    ofRat (1 / 2) * normSqR (L.applyLTR r) = S.multiFitR r := by
  rw [S.multiFitR_eq_half_quadFormR r]
  unfold LowerBand.applyLTR
  rw [normSqR_matTranspose_mulVec L.toMat r]
  congr 1
  unfold quadFormR dotR matMulVecR
  refine finSumR_congr fun i => congrArg (r i * ·) (finSumR_congr fun j => ?_)
  exact congrArg (· * r j) (congrArg ofRat (hchol i j))

/-- Exact Banded Cholesky Compression Theorem over `ℚ`. -/
public theorem banded_cholesky_compression_exact {n b : Nat}
    (S : SpectralStack n) (L : LowerBand n b)
    (hchol : ∀ i j : Fin n, L.gram i j = S.normalMat i j) (r : RVec n) :
    (1 / 2 : Rat) * normSq (L.applyLT r) = S.multiFit r :=
  banded_cholesky_compression_exactR (R := Rat) S L hchol r

/-- **Certified Perturbed Banded Cholesky Compression Theorem (`<= std3`, `[ArchimedeanField R]`):**
Whenever `‖L L^T - S.normalMat‖_F^2 ≤ ε_chol^2` (`0 ≤ ε_chol`), for EVERY `r ∈ R^n`:
`|½ ‖L^T r‖₂² - S.multiFitR r| ≤ ½ ε_chol ‖r‖₂²`! -/
public theorem banded_cholesky_compression_perturbedR {n b : Nat}
    {R : Type u} [ArchimedeanField R]
    (S : SpectralStack n) (L : LowerBand n b) {εChol : Rat}
    (hε : 0 ≤ εChol) (hfrob : frobSq (matSub L.gram S.normalMat) ≤ ratSq εChol)
    (r : Fin n → R) :
    absR (ofRat (1 / 2) * normSqR (L.applyLTR r) - S.multiFitR r) ≤
      ofRat (1 / 2) * (ofRat εChol * normSqR r) := by
  rw [S.multiFitR_eq_half_quadFormR r]
  unfold LowerBand.applyLTR
  rw [normSqR_matTranspose_mulVec L.toMat r]
  have hsub : quadFormR (matMul L.toMat (matTranspose L.toMat)) r - quadFormR S.normalMat r =
      quadFormR (matSub L.gram S.normalMat) r := by
    unfold quadFormR dotR matMulVecR matSub LowerBand.gram
    rw [← finSumR_sub]
    refine finSumR_congr fun i => ?_
    have h1 : r i * finSumR (fun j => ofRat (matMul L.toMat (matTranspose L.toMat) i j) * r j) -
        r i * finSumR (fun j => ofRat (S.normalMat i j) * r j) =
        r i * (finSumR (fun j => ofRat (matMul L.toMat (matTranspose L.toMat) i j) * r j) -
          finSumR (fun j => ofRat (S.normalMat i j) * r j)) := (ar_mul_sub _ _ _).symm
    rw [h1, ← finSumR_sub]; congr 1
    exact finSumR_congr fun j => by rw [ofRat_sub, ar_sub_mul]
  have hfac : ofRat (1 / 2) * quadFormR (matMul L.toMat (matTranspose L.toMat)) r -
      ofRat (1 / 2) * quadFormR S.normalMat r =
      ofRat (1 / 2) * quadFormR (matSub L.gram S.normalMat) r := by
    rw [← hsub, ar_mul_sub]
  rw [hfac, absR_mul, absR_of_nonneg (le_of_lt ofRat_half_pos)]
  exact mul_le_mul_of_nonneg_left
    (quadFormR_frob_bound (matSub L.gram S.normalMat) hε hfrob r)
    (le_of_lt ofRat_half_pos)

/-- Certified Perturbed Banded Cholesky Compression Theorem over `ℚ`. -/
public theorem banded_cholesky_compression_perturbed {n b : Nat}
    (S : SpectralStack n) (L : LowerBand n b) {εChol : Rat}
    (hε : 0 ≤ εChol) (hfrob : frobSq (matSub L.gram S.normalMat) ≤ ratSq εChol)
    (r : RVec n) :
    ((1 / 2 : Rat) * normSq (L.applyLT r) - S.multiFit r).abs ≤
      (1 / 2 : Rat) * (εChol * normSq r) := by
  have h := banded_cholesky_compression_perturbedR (R := Rat) S L hε hfrob r
  have hAbs : ∀ x : Rat, absR (R := Rat) x = x.abs := fun x => by
    have heq := ofRat_abs (R := Rat) x
    exact heq.symm
  rw [hAbs] at h
  exact h

/-- **Diagonal Noise Weighting + `AR(q)` Whitener Folding Lemma (`<= std3`):**
Folding any `2.5×`-capped diagonal weight/mask vector `w` and lower-banded `AR(q)` whitener `U`
into a single-block `SpectralStack` satisfies
`S.multiFitR r = ½ ‖diag(mask) U diag(w) r‖₂² + ½ δ ‖r‖₂²`. -/
public theorem ar_whitener_diag_fold {n : Nat} {R : Type u} [ArchimedeanField R]
    (U : Mat n n) (w mask : RVec n) (delta : Rat) (hdelta : 0 ≤ delta) (r : Fin n → R) :
    let F0 : Mat n n := matMul U (diagMat w)
    let S : SpectralStack n := {
      F := fun k => if k.val = 0 then F0 else fun _ _ => 0
      W := fun k => if k.val = 0 then mask else fun _ => 0
      alpha := fun k => if k.val = 0 then 1 else 0
      delta := delta
      halpha := fun k => by by_cases h : k.val = 0 <;> simp [h] <;> decide
      hdelta := hdelta
    }
    S.multiFitR r =
      ofRat (1 / 2) *
        (normSqR (fun i => ofRat (mask i) * matMulVecR U (fun j => ofRat (w j) * r j) i) +
          ofRat delta * normSqR r) := by
  intro F0 S
  have hF0 : ∀ i : Fin n, matMulVecR F0 r i = matMulVecR U (fun j => ofRat (w j) * r j) i := by
    intro i; rw [matMul_vecR]
    change finSumR (fun j => ofRat (U i j) * matMulVecR (diagMat w) r j) =
      finSumR (fun j => ofRat (U i j) * (ofRat (w j) * r j))
    exact finSumR_congr fun j => by rw [diagMat_mulVecR]
  unfold SpectralStack.multiFitR
  congr 1; congr 1
  change (List.finRange 3).foldl (fun acc (k : Fin 3) =>
    acc + ofRat (S.alpha k) * normSqR (fun i => ofRat (S.W k i) * matMulVecR (S.F k) r i)) 0 = _
  have hfin3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  rw [hfin3]
  simp only [List.foldl_cons, List.foldl_nil, S, ↓reduceIte, zero_add]
  have h1 : (1 : Nat) ≠ 0 := by decide
  have h2 : (2 : Nat) ≠ 0 := by decide
  simp only [h1, h2, ↓reduceIte, ofRat_zero, zero_mul, add_zero, one_mul]
  unfold normSqR
  exact finSumR_congr fun i => by dsimp only; rw [hF0 i]

/-! ## 4. Exact Linear-Boundary Polynomial Nullspace Theorems (`<= std3`) -/

/-- Exact weighted-OLS linear extrapolation weights `e_j(t)` matching `build_linear_extrap_edges`
in `modern_spec_filter.h` and `bwen_spectral_cond.h`. -/
@[expose] public def weightedLinearExtrapRow {me : Nat} (u w : RVec me) (ut : Rat) : RVec me :=
  let sw := finSum w
  let su := finSum (fun j => w j * u j)
  let suu := finSum (fun j => w j * u j * u j)
  let det := sw * suu - su * su
  fun j => ((suu * w j - su * w j * u j) + ut * (-su * w j + sw * w j * u j)) / det

/-- **Weighted-OLS Constant Reproduction (`<= std3`):** `∑_j e_j(ut) = 1`. -/
public theorem weighted_linear_extrap_const {me : Nat} (u w : RVec me) (ut : Rat)
    (hdet : finSum w * finSum (fun j => w j * u j * u j) -
        finSum (fun j => w j * u j) * finSum (fun j => w j * u j) ≠ 0) :
    finSum (weightedLinearExtrapRow u w ut) = 1 := by
  unfold weightedLinearExtrapRow
  let sw := finSum w
  let su := finSum (fun j => w j * u j)
  let suu := finSum (fun j => w j * u j * u j)
  let det := sw * suu - su * su
  change finSum (fun j =>
    ((suu * w j - su * w j * u j) + ut * (-su * w j + sw * w j * u j)) / det) = 1
  have hdiv : finSum (fun j =>
        ((suu * w j - su * w j * u j) + ut * (-su * w j + sw * w j * u j)) / det) =
      (1 / det) * finSum (fun j =>
        (suu * w j - su * w j * u j) + ut * (-su * w j + sw * w j * u j)) := by
    rw [← finSum_mul_left]
    exact finSum_congr fun j => by rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  rw [hdiv, finSum_add, finSum_sub]
  have h1 : finSum (fun j => suu * w j) = suu * sw := finSum_mul_left suu w
  have h2 : finSum (fun j => su * w j * u j) = su * su := by
    have : (fun j => su * w j * u j) = (fun j => su * (w j * u j)) :=
      funext fun j => Rat.mul_assoc _ _ _
    rw [this, finSum_mul_left]
  have h3 : finSum (fun j => ut * (-su * w j + sw * w j * u j)) = 0 := by
    rw [finSum_mul_left, finSum_add]
    have ha : finSum (fun j => -su * w j) = (-su) * sw := finSum_mul_left (-su) w
    have hb : finSum (fun j => sw * w j * u j) = sw * su := by
      have : (fun j => sw * w j * u j) = (fun j => sw * (w j * u j)) :=
        funext fun j => Rat.mul_assoc _ _ _
      rw [this, finSum_mul_left]
    rw [ha, hb, Rat.neg_mul, Rat.mul_comm su sw, Rat.neg_add_cancel, Rat.mul_zero]
  rw [h1, h2, h3]
  have hnum : suu * sw - su * su + 0 = det := by dsimp only [det]; rw [Rat.add_zero, Rat.mul_comm]
  rw [hnum, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel det hdet]

/-- **Weighted-OLS Linear Ramp Reproduction (`<= std3`):** `∑_j e_j(ut) * u_j = ut`. -/
public theorem weighted_linear_extrap_linear {me : Nat} (u w : RVec me) (ut : Rat)
    (hdet : finSum w * finSum (fun j => w j * u j * u j) -
        finSum (fun j => w j * u j) * finSum (fun j => w j * u j) ≠ 0) :
    finSum (fun j => weightedLinearExtrapRow u w ut j * u j) = ut := by
  unfold weightedLinearExtrapRow
  let sw := finSum w
  let su := finSum (fun j => w j * u j)
  let suu := finSum (fun j => w j * u j * u j)
  let det := sw * suu - su * su
  change finSum (fun j =>
    ((suu * w j - su * w j * u j) + ut * (-su * w j + sw * w j * u j)) / det * u j) = ut
  have hdiv : finSum (fun j =>
        ((suu * w j - su * w j * u j) + ut * (-su * w j + sw * w j * u j)) / det * u j) =
      (1 / det) * finSum (fun j =>
        (suu * (w j * u j) - su * (w j * u j * u j)) +
        ut * ((-su) * (w j * u j) + sw * (w j * u j * u j))) := by
    rw [← finSum_mul_left]
    refine finSum_congr fun j => ?_
    rw [Rat.div_def, Rat.div_def, Rat.one_mul,
      show ((suu * w j - su * w j * u j) + ut * (-su * w j + sw * w j * u j)) * det⁻¹ * u j =
        det⁻¹ * (((suu * w j - su * w j * u j) + ut * (-su * w j + sw * w j * u j)) * u j) by
          ac_rfl]
    congr 1
    rw [Rat.add_mul, r_sub_mul, Rat.mul_assoc ut, Rat.add_mul]
    congr 1
    · congr 1 <;> ac_rfl
    · congr 1; congr 1 <;> ac_rfl
  rw [hdiv, finSum_add, finSum_sub]
  have h1 : finSum (fun j => suu * (w j * u j)) = suu * su := finSum_mul_left suu _
  have h2 : finSum (fun j => su * (w j * u j * u j)) = su * suu := finSum_mul_left su _
  have h3 : finSum (fun j => ut * ((-su) * (w j * u j) + sw * (w j * u j * u j))) =
      ut * ((-su) * su + sw * suu) := by
    rw [finSum_mul_left, finSum_add, finSum_mul_left, finSum_mul_left]
  rw [h1, h2, h3]
  have hnum : (suu * su - su * suu) + ut * ((-su) * su + sw * suu) = ut * det := by
    dsimp only [det]
    rw [Rat.mul_comm suu su, Rat.sub_self, Rat.zero_add, Rat.neg_mul, Rat.add_comm,
      ← Rat.sub_eq_add_neg]
  rw [hnum, Rat.div_def, Rat.one_mul, Rat.mul_comm ut det, ← Rat.mul_assoc,
    Rat.inv_mul_cancel det hdet, Rat.one_mul]

/-- **Weighted-OLS Exact Affine Reproduction (`<= std3`, `[ArchimedeanField R]`):**
On ANY grid `gridEdge` (uniform or arbitrary non-uniform) with `scale ≠ 0` and `det ≠ 0`,
`∑_j e_j(target) * (c0 + c1 * gridEdge_j) = c0 + c1 * target`! -/
public theorem weighted_linear_extrap_affineR {me : Nat} {R : Type u} [ArchimedeanField R]
    (g0 scale target : Rat) (gridEdge w : RVec me) (hscale : scale ≠ 0)
    (hdet :
      let u : RVec me := fun j => (gridEdge j - g0) / scale
      finSum w * finSum (fun j => w j * u j * u j) -
        finSum (fun j => w j * u j) * finSum (fun j => w j * u j) ≠ 0)
    (c0 c1 : R) :
    let u : RVec me := fun j => (gridEdge j - g0) / scale
    let ut : Rat := (target - g0) / scale
    let row : RVec me := weightedLinearExtrapRow u w ut
    finSumR (fun j => ofRat (row j) * (c0 + c1 * ofRat (gridEdge j))) =
      c0 + c1 * ofRat target := by
  intro u ut row
  have hc := weighted_linear_extrap_const u w ut hdet
  have hl := weighted_linear_extrap_linear u w ut hdet
  have hcancel : ∀ x : Rat, g0 + scale * ((x - g0) / scale) = x := fun x => by
    rw [Rat.div_def, show scale * ((x - g0) * scale⁻¹) = (x - g0) * (scale * scale⁻¹) by ac_rfl,
      Rat.mul_inv_cancel scale hscale, Rat.mul_one, Rat.add_comm, Rat.sub_add_cancel]
  have hgrid : ∀ j : Fin me, gridEdge j = g0 + scale * u j := fun j => (hcancel (gridEdge j)).symm
  have hlam : finSum (fun j => row j * gridEdge j) = target := by
    have h1 : finSum (fun j => row j * gridEdge j) =
        finSum (fun j => g0 * row j + scale * (row j * u j)) :=
      finSum_congr fun j => by
        rw [hgrid j, Rat.mul_add]; congr 1 <;> ac_rfl
    rw [h1, finSum_add, finSum_mul_left, finSum_mul_left, hc, hl, Rat.mul_one]
    exact hcancel target
  have hsplit : finSumR (fun j => ofRat (row j) * (c0 + c1 * ofRat (gridEdge j))) =
      ofRat (finSum row) * c0 + c1 * ofRat (finSum fun j => row j * gridEdge j) := by
    have h1 : finSumR (fun j => ofRat (row j) * (c0 + c1 * ofRat (gridEdge j))) =
        finSumR (fun j => ofRat (row j) * c0) +
        finSumR (fun j => c1 * ofRat (row j * gridEdge j)) := by
      rw [← finSumR_add]
      exact finSumR_congr fun j => by rw [ofRat_mul, left_distrib]; congr 1; ac_rfl
    rw [h1, finSumR_mul_right, finSumR_mul_left, ← ofRat_finSum, ← ofRat_finSum]
  rw [hsplit, hc, hlam, one_mul]

/-- Linear boundary extension operator `E ∈ ℚ^{(n + 2m) × n}` from left/right rows `eL, eR`. -/
@[expose] public def linearExtrapMat (n m me : Nat) (_hme : me ≤ n)
    (eL eR : Fin m → Fin me → Rat) : Mat (n + 2 * m) n :=
  fun r j =>
    if hL : r.val < m then
      if hj : j.val < me then eL ⟨r.val, hL⟩ ⟨j.val, hj⟩ else 0
    else if hI : r.val < n + m then
      if j.val = r.val - m then 1 else 0
    else
      if hj : n - me ≤ j.val then
        eR ⟨r.val - (n + m),
          Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hI)
            (by rw [show n + m + m = n + 2 * m by rw [Nat.two_mul, Nat.add_assoc]]; exact r.isLt)⟩
          ⟨j.val - (n - me),
            Nat.sub_lt_left_of_lt_add hj
              (by rw [Nat.sub_add_cancel _hme]; exact j.isLt)⟩
      else 0

/-- Extended grid `lamExt` of length `n + 2m`. -/
@[expose] public def extGrid (n m : Nat) (lam : RVec n) (tL tR : RVec m) : RVec (n + 2 * m) :=
  fun r =>
    if hL : r.val < m then tL ⟨r.val, hL⟩
    else if hI : r.val < n + m then
      lam ⟨r.val - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hL) (Nat.add_comm n m ▸ hI)⟩
    else tR ⟨r.val - (n + m),
      Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hI)
        (by rw [show n + m + m = n + 2 * m by rw [Nat.two_mul, Nat.add_assoc]]; exact r.isLt)⟩

/-- **Exact Linear Boundary Extension Theorem (`<= std3`, `[ArchimedeanField R]`):**
`E (c0 · 1 + c1 · λ) = c0 · 1 + c1 · λ_ext` on ALL `n + 2m` rows! -/
public theorem linear_extrap_preserves_affineR {n m me : Nat} {R : Type u} [ArchimedeanField R]
    (hme : me ≤ n) (lam : RVec n) (tL tR : RVec m) (eL eR : Fin m → Fin me → Rat)
    (hLconst : ∀ a : Fin m, finSum (eL a) = 1)
    (hLlin : ∀ a : Fin m,
      finSum (fun t : Fin me => eL a t * lam ⟨t.val, Nat.lt_of_lt_of_le t.isLt hme⟩) = tL a)
    (hRconst : ∀ a : Fin m, finSum (eR a) = 1)
    (hRlin : ∀ a : Fin m,
      finSum (fun t : Fin me =>
        eR a t * lam ⟨n - me + t.val,
          Nat.lt_of_lt_of_eq (Nat.add_lt_add_left t.isLt (n - me))
            (Nat.sub_add_cancel hme)⟩) = tR a)
    (c0 c1 : R) (r : Fin (n + 2 * m)) :
    matMulVecR (linearExtrapMat n m me hme eL eR) (fun j => c0 + c1 * ofRat (lam j)) r =
      c0 + c1 * ofRat (extGrid n m lam tL tR r) := by
  unfold matMulVecR linearExtrapMat extGrid
  have hSplitRow : ∀ (row : RVec n),
      finSumR (fun j : Fin n => ofRat (row j) * (c0 + c1 * ofRat (lam j))) =
        ofRat (finSum row) * c0 + c1 * ofRat (finSum fun j => row j * lam j) := fun row => by
    have h1 : finSumR (fun j : Fin n => ofRat (row j) * (c0 + c1 * ofRat (lam j))) =
        finSumR (fun j : Fin n => ofRat (row j) * c0) +
        finSumR (fun j : Fin n => c1 * ofRat (row j * lam j)) := by
      rw [← finSumR_add]
      exact finSumR_congr fun j => by rw [ofRat_mul, left_distrib]; congr 1; ac_rfl
    rw [h1, finSumR_mul_right, finSumR_mul_left, ← ofRat_finSum, ← ofRat_finSum]
  by_cases hL : r.val < m
  · simp only [hL, ↓reduceDIte]
    rw [hSplitRow]
    have hSlice : ∀ (g : Fin n → Rat),
        finSum (fun j : Fin n => if j.val < me then g j else 0) =
          finSum (fun t : Fin me => g ⟨t.val, Nat.lt_of_lt_of_le t.isLt hme⟩) := fun g => by
      have hs := finSum_slice_eq_rangeSum (p := n) (g0 := 0) (g1 := me) (Nat.zero_le me) hme g
      have hsub : finSum (fun t : Fin (me - 0) =>
            g ⟨0 + t.val, by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le t.isLt hme⟩) =
          finSum (fun t : Fin me => g ⟨t.val, Nat.lt_of_lt_of_le t.isLt hme⟩) :=
        finSum_congr fun t => congrArg g (Fin.ext (Nat.zero_add t.val))
      rw [← hsub, hs]; unfold rangeSum
      exact finSum_congr fun j => by simp only [Nat.zero_le, true_and]
    have hA : finSum (fun j : Fin n =>
          if hj : j.val < me then eL ⟨r.val, hL⟩ ⟨j.val, hj⟩ else 0) =
        finSum (eL ⟨r.val, hL⟩) := by
      have h1 := finSum_congr (n := n) (f := fun j : Fin n =>
          if hj : j.val < me then eL ⟨r.val, hL⟩ ⟨j.val, hj⟩ else 0)
        (g := fun j : Fin n => if j.val < me then
          (if hj : j.val < me then eL ⟨r.val, hL⟩ ⟨j.val, hj⟩ else 0) else 0)
        (fun j => by by_cases hj : j.val < me <;> simp [hj])
      rw [h1, hSlice]; exact finSum_congr fun t => by simp [t.isLt]
    have hB : finSum (fun j : Fin n =>
          (if hj : j.val < me then eL ⟨r.val, hL⟩ ⟨j.val, hj⟩ else 0) * lam j) =
        finSum (fun t : Fin me =>
          eL ⟨r.val, hL⟩ t * lam ⟨t.val, Nat.lt_of_lt_of_le t.isLt hme⟩) := by
      have h1 := finSum_congr (n := n)
        (f := fun j : Fin n =>
          (if hj : j.val < me then eL ⟨r.val, hL⟩ ⟨j.val, hj⟩ else 0) * lam j)
        (g := fun j : Fin n => if j.val < me then
          (if hj : j.val < me then eL ⟨r.val, hL⟩ ⟨j.val, hj⟩ else 0) * lam j else 0)
        (fun j => by by_cases hj : j.val < me <;> simp [hj])
      rw [h1, hSlice]; exact finSum_congr fun t => by simp [t.isLt]
    rw [hA, hB, hLconst ⟨r.val, hL⟩, hLlin ⟨r.val, hL⟩, one_mul]
  · by_cases hI : r.val < n + m
    · simp only [hL, hI, ↓reduceDIte]
      have hrm : r.val - m < n :=
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hL) (Nat.add_comm n m ▸ hI)
      have hEq : finSumR (fun j : Fin n =>
            ofRat (R := R) (if j.val = r.val - m then (1 : Rat) else 0) *
              (c0 + c1 * ofRat (lam j))) =
          finSumR (fun j : Fin n =>
            if j = ⟨r.val - m, hrm⟩ then c0 + c1 * ofRat (lam ⟨r.val - m, hrm⟩)
            else 0) :=
        finSumR_congr fun j => by
          by_cases hj : j = ⟨r.val - m, hrm⟩
          · subst hj; simp only [↓reduceIte, one_mul]
          · have hne : j.val ≠ r.val - m := fun hv => hj (Fin.ext hv)
            simp only [hj, hne, ↓reduceIte, ofRat_zero, zero_mul]
      rw [hEq, finSumR_ite_eq]
    · simp only [hL, hI, ↓reduceDIte]
      rw [hSplitRow]
      have hrm : r.val - (n + m) < m :=
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hI)
          (by rw [show n + m + m = n + 2 * m by rw [Nat.two_mul, Nat.add_assoc]]; exact r.isLt)
      have hmeEq : n - (n - me) = me := Nat.sub_sub_self hme
      have htLt : ∀ t : Fin me, n - me + t.val < n := fun t =>
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_left t.isLt (n - me)) (Nat.sub_add_cancel hme)
      have hSlice : ∀ (g : Fin n → Rat),
          finSum (fun j : Fin n => if n - me ≤ j.val then g j else 0) =
            finSum (fun t : Fin me => g ⟨n - me + t.val, htLt t⟩) := fun g => by
        have hcast : ∀ {a b : Nat} (heq : a = b) (f : Fin b → Rat),
            finSum (fun t : Fin a => f ⟨t.val, heq ▸ t.isLt⟩) = finSum f := by
          intro a b heq f; subst heq; rfl
        have hs := finSum_slice_eq_rangeSum (p := n) (g0 := n - me) (g1 := n)
          (Nat.sub_le n me) (Nat.le_refl n) g
        have hEq1 : finSum (fun t : Fin (n - (n - me)) =>
              g ⟨n - me + t.val, htLt ⟨t.val, Nat.lt_of_lt_of_eq t.isLt hmeEq⟩⟩) =
            finSum (fun t : Fin me => g ⟨n - me + t.val, htLt t⟩) :=
          hcast hmeEq (fun t : Fin me => g ⟨n - me + t.val, htLt t⟩)
        rw [← hEq1, hs]; unfold rangeSum
        exact finSum_congr fun j => by simp only [j.isLt, and_true]
      have hA : finSum (fun j : Fin n =>
            if hj : n - me ≤ j.val then
              eR ⟨r.val - (n + m), hrm⟩
                ⟨j.val - (n - me), Nat.sub_lt_left_of_lt_add hj
                  (by rw [Nat.sub_add_cancel hme]; exact j.isLt)⟩ else 0) =
          finSum (eR ⟨r.val - (n + m), hrm⟩) := by
        have h1 := finSum_congr (n := n)
          (f := fun j : Fin n =>
            if hj : n - me ≤ j.val then
              eR ⟨r.val - (n + m), hrm⟩
                ⟨j.val - (n - me), Nat.sub_lt_left_of_lt_add hj
                  (by rw [Nat.sub_add_cancel hme]; exact j.isLt)⟩ else 0)
          (g := fun j : Fin n => if n - me ≤ j.val then
            (if hj : n - me ≤ j.val then
              eR ⟨r.val - (n + m), hrm⟩
                ⟨j.val - (n - me), Nat.sub_lt_left_of_lt_add hj
                  (by rw [Nat.sub_add_cancel hme]; exact j.isLt)⟩ else 0) else 0)
          (fun j => by by_cases hj : n - me ≤ j.val <;> simp [hj])
        rw [h1, hSlice]
        refine finSum_congr fun t => ?_
        have hge : n - me ≤ n - me + t.val := Nat.le_add_right _ _
        simp only [hge, ↓reduceDIte]; congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
      have hB : finSum (fun j : Fin n =>
            (if hj : n - me ≤ j.val then
              eR ⟨r.val - (n + m), hrm⟩
                ⟨j.val - (n - me), Nat.sub_lt_left_of_lt_add hj
                  (by rw [Nat.sub_add_cancel hme]; exact j.isLt)⟩ else 0) * lam j) =
          finSum (fun t : Fin me =>
            eR ⟨r.val - (n + m), hrm⟩ t * lam ⟨n - me + t.val, htLt t⟩) := by
        have h1 := finSum_congr (n := n)
          (f := fun j : Fin n =>
            (if hj : n - me ≤ j.val then
              eR ⟨r.val - (n + m), hrm⟩
                ⟨j.val - (n - me), Nat.sub_lt_left_of_lt_add hj
                  (by rw [Nat.sub_add_cancel hme]; exact j.isLt)⟩ else 0) * lam j)
          (g := fun j : Fin n => if n - me ≤ j.val then
            (if hj : n - me ≤ j.val then
              eR ⟨r.val - (n + m), hrm⟩
                ⟨j.val - (n - me), Nat.sub_lt_left_of_lt_add hj
                  (by rw [Nat.sub_add_cancel hme]; exact j.isLt)⟩ else 0) * lam j else 0)
          (fun j => by by_cases hj : n - me ≤ j.val <;> simp [hj])
        rw [h1, hSlice]
        refine finSum_congr fun t => ?_
        have hge : n - me ≤ n - me + t.val := Nat.le_add_right _ _
        simp only [hge, ↓reduceDIte]; congr 2; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
      rw [hA, hB, hRconst ⟨r.val - (n + m), hrm⟩, hRlin ⟨r.val - (n + m), hrm⟩, one_mul]

/-- Banded Toeplitz correlation matrix `C ∈ ℚ^{n × (n + 2m)}` from kernel `ker`. -/
@[expose] public def toeplitzCorrMat (n m : Nat) (ker : RVec (2 * m + 1)) : Mat n (n + 2 * m) :=
  fun i r =>
    if h : i.val ≤ r.val ∧ r.val - i.val < 2 * m + 1 then
      ker ⟨r.val - i.val, h.2⟩
    else 0

/-- Exact shift evaluation `(C_k v)_i = ∑_{t=0}^{2m} ker(t) * v(i + t)` over `R`. -/
public theorem toeplitzCorrMat_mulVecR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (ker : RVec (2 * m + 1)) (v : Fin (n + 2 * m) → R) (i : Fin n) :
    matMulVecR (toeplitzCorrMat n m ker) v i =
      finSumR (fun t : Fin (2 * m + 1) =>
        ofRat (ker t) * v ⟨i.val + t.val,
          Nat.add_lt_add_of_lt_of_le i.isLt (Nat.le_of_lt_succ t.isLt)⟩) := by
  have hit : ∀ t : Fin (2 * m + 1), i.val + t.val < n + 2 * m := fun t =>
    Nat.add_lt_add_of_lt_of_le i.isLt (Nat.le_of_lt_succ t.isLt)
  let g : Fin (n + 2 * m) → R := fun r =>
    ofRat (toeplitzCorrMat n m ker i r) * v r
  have hsum : finSumR (fun t : Fin (2 * m + 1) => g ⟨i.val + t.val, hit t⟩) =
      finSumR (fun t : Fin (2 * m + 1) =>
        finSumR (fun r : Fin (n + 2 * m) =>
          if r = ⟨i.val + t.val, hit t⟩ then g r else 0)) := by
    refine finSumR_congr fun t => ?_
    have hite := finSumR_ite_eq (⟨i.val + t.val, hit t⟩ : Fin (n + 2 * m))
      (g ⟨i.val + t.val, hit t⟩)
    rw [← hite]
    exact finSumR_congr fun r => by
      by_cases h : r = ⟨i.val + t.val, hit t⟩
      · subst h; simp only [↓reduceIte]
      · simp only [h, ↓reduceIte]
  have hEq : finSumR g = finSumR (fun t : Fin (2 * m + 1) => g ⟨i.val + t.val, hit t⟩) := by
    rw [hsum, finSumR_comm]
    refine finSumR_congr fun r => ?_
    by_cases hr : i.val ≤ r.val ∧ r.val < i.val + (2 * m + 1)
    · have hri : r.val - i.val < 2 * m + 1 := Nat.sub_lt_left_of_lt_add hr.1 hr.2
      have hite := finSumR_ite_eq (⟨r.val - i.val, hri⟩ : Fin (2 * m + 1)) (g r)
      refine hite.symm.trans (finSumR_congr fun t => ?_)
      by_cases ht : t = ⟨r.val - i.val, hri⟩
      · subst ht
        have heq : r = ⟨i.val + (r.val - i.val), hit ⟨r.val - i.val, hri⟩⟩ :=
          Fin.ext (Nat.add_sub_of_le hr.1).symm
        exact (ite_eq_left rfl).trans (ite_eq_left heq).symm
      · have hne : r ≠ ⟨i.val + t.val, hit t⟩ := fun he => by
          have hv : r.val = i.val + t.val := congrArg Fin.val he
          exact ht (Fin.ext (show t.val = r.val - i.val by rw [hv, Nat.add_sub_cancel_left]))
        exact (ite_eq_right ht).trans (ite_eq_right hne).symm
    · have hg0 : g r = 0 := by
        unfold g toeplitzCorrMat
        have hnot : ¬(i.val ≤ r.val ∧ r.val - i.val < 2 * m + 1) := fun ⟨h1, h2⟩ =>
          hr ⟨h1, Nat.add_sub_of_le h1 ▸ Nat.add_lt_add_left h2 i.val⟩
        simp only [hnot, ↓reduceDIte, ofRat_zero, zero_mul]
      have hz : finSumR (fun (_ : Fin (2 * m + 1)) => (0 : R)) = 0 := by
        have hf0 : (fun (_ : Fin (2 * m + 1)) => (0 : R)) =
            (fun _ => ofRat (R := R) (0 : Rat)) := funext fun _ => ofRat_zero.symm
        rw [hf0, ← ofRat_finSum, finSum_zero, ofRat_zero]
      refine (hg0.trans hz.symm).trans (finSumR_congr fun t => ?_)
      have hne : r ≠ ⟨i.val + t.val, hit t⟩ := fun he => by
        have hv : r.val = i.val + t.val := congrArg Fin.val he
        exact hr ⟨hv ▸ Nat.le_add_right i.val t.val, hv ▸ Nat.add_lt_add_left t.isLt i.val⟩
      exact (ite_eq_right hne).symm
  change finSumR g = _
  rw [hEq]
  refine finSumR_congr fun t => ?_
  unfold g toeplitzCorrMat
  have hok : i.val ≤ i.val + t.val ∧ i.val + t.val - i.val < 2 * m + 1 :=
    ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact t.isLt⟩
  rw [dite_eq_left hok]
  have hidx : (⟨i.val + t.val - i.val, hok.2⟩ : Fin (2 * m + 1)) = t :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [hidx]

/-- **Exact Linear-Boundary Affine Action Theorem (`<= std3`, `[ArchimedeanField R]`):** -/
public theorem linear_boundary_affine_actionR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (E : Mat (n + 2 * m) n) (ker : RVec (2 * m + 1)) (lam0 dx : Rat)
    (lam : RVec n) (hE : ∀ (c0 c1 : R) (r : Fin (n + 2 * m)),
      matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r =
        c0 + c1 * ofRat (lam0 + ((r.val : Rat) - (m : Rat)) * dx))
    (c0 c1 : R) (i : Fin n) :
    matMulVecR (matMul (toeplitzCorrMat n m ker) E) (fun j => c0 + c1 * ofRat (lam j)) i =
      (c0 + c1 * ofRat (lam0 + (i.val : Rat) * dx)) * ofRat (finSum ker) +
      c1 * ofRat (finSum fun t : Fin (2 * m + 1) => ((t.val : Rat) - (m : Rat)) * dx * ker t) := by
  rw [matMul_vecR, toeplitzCorrMat_mulVecR]
  have h1 : finSumR (fun t : Fin (2 * m + 1) =>
        ofRat (ker t) * matMulVecR E (fun j => c0 + c1 * ofRat (lam j))
          ⟨i.val + t.val, Nat.add_lt_add_of_lt_of_le i.isLt (Nat.le_of_lt_succ t.isLt)⟩) =
      finSumR (fun t : Fin (2 * m + 1) =>
        (c0 + c1 * ofRat (lam0 + (i.val : Rat) * dx)) * ofRat (ker t) +
        c1 * ofRat (((t.val : Rat) - (m : Rat)) * dx * ker t)) := by
    refine finSumR_congr fun t => ?_
    rw [hE c0 c1 ⟨i.val + t.val, Nat.add_lt_add_of_lt_of_le i.isLt (Nat.le_of_lt_succ t.isLt)⟩]
    have hgrid : lam0 + (((i.val + t.val : Nat) : Rat) - (m : Rat)) * dx =
        (lam0 + (i.val : Rat) * dx) + ((t.val : Rat) - (m : Rat)) * dx := by
      rw [Rat.natCast_add, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.sub_eq_add_neg, Rat.add_mul,
        Rat.add_assoc]
    dsimp only
    rw [hgrid, ofRat_add, ofRat_mul (((t.val : Rat) - (m : Rat)) * dx) (ker t),
      left_distrib c1, left_distrib (ofRat (ker t)), left_distrib (ofRat (ker t)),
      right_distrib c0]
    ac_rfl
  rw [h1, finSumR_add, finSumR_mul_left, finSumR_mul_left, ← ofRat_finSum, ← ofRat_finSum]

/-- `F_0 1 = 1` on ALL `n` rows including boundaries (`<= std3`). -/
public theorem filt_F0_const_idR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (E : Mat (n + 2 * m) n) (k0 : RVec (2 * m + 1)) (lam0 dx : Rat) (lam : RVec n)
    (hE : ∀ (c0 c1 : R) (r : Fin (n + 2 * m)),
      matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r =
        c0 + c1 * ofRat (lam0 + ((r.val : Rat) - (m : Rat)) * dx))
    (hsum : finSum k0 = 1) (i : Fin n) :
    matMulVecR (matMul (toeplitzCorrMat n m k0) E) (fun _ => ofRat (R := R) 1) i = ofRat 1 := by
  have h := linear_boundary_affine_actionR E k0 lam0 dx lam hE (ofRat 1) 0 i
  have hvec : (fun j : Fin n => ofRat (R := R) 1 + (0 : R) * ofRat (lam j)) =
      (fun _ => ofRat (R := R) 1) := funext fun _ => by rw [zero_mul, add_zero]
  rw [hvec, hsum, zero_mul, zero_mul, add_zero, add_zero, mul_one] at h; exact h

/-- `F_1 1 = 0` on ALL `n` rows including boundaries (`<= std3`). -/
public theorem filt_F1_const_zeroR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (E : Mat (n + 2 * m) n) (k1 : RVec (2 * m + 1)) (lam0 dx : Rat) (lam : RVec n)
    (hE : ∀ (c0 c1 : R) (r : Fin (n + 2 * m)),
      matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r =
        c0 + c1 * ofRat (lam0 + ((r.val : Rat) - (m : Rat)) * dx))
    (hsum : finSum k1 = 0) (i : Fin n) :
    matMulVecR (matMul (toeplitzCorrMat n m k1) E) (fun _ => ofRat (R := R) 1) i = 0 := by
  have h := linear_boundary_affine_actionR E k1 lam0 dx lam hE (ofRat 1) 0 i
  have hvec : (fun j : Fin n => ofRat (R := R) 1 + (0 : R) * ofRat (lam j)) =
      (fun _ => ofRat (R := R) 1) := funext fun _ => by rw [zero_mul, add_zero]
  rw [hvec, hsum, ofRat_zero, mul_zero, zero_mul, add_zero] at h; exact h

/-- `F_1 λ = 1` on ALL `n` rows including boundaries (`<= std3`). -/
public theorem filt_F1_linear_oneR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (E : Mat (n + 2 * m) n) (k1 : RVec (2 * m + 1)) (lam0 dx : Rat) (lam : RVec n)
    (hE : ∀ (c0 c1 : R) (r : Fin (n + 2 * m)),
      matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r =
        c0 + c1 * ofRat (lam0 + ((r.val : Rat) - (m : Rat)) * dx))
    (hsum : finSum k1 = 0)
    (hmom1 : finSum (fun t : Fin (2 * m + 1) => ((t.val : Rat) - (m : Rat)) * dx * k1 t) = 1)
    (i : Fin n) :
    matMulVecR (matMul (toeplitzCorrMat n m k1) E) (fun j => ofRat (R := R) (lam j)) i =
      ofRat 1 := by
  have h := linear_boundary_affine_actionR E k1 lam0 dx lam hE 0 (ofRat 1) i
  have hvec : (fun j : Fin n => (0 : R) + ofRat 1 * ofRat (lam j)) =
      (fun j => ofRat (R := R) (lam j)) := funext fun _ => by rw [zero_add, one_mul]
  rw [hvec, hsum, hmom1, ofRat_zero, mul_zero, zero_add, mul_one] at h; exact h

/-- `F_2 (c0 · 1 + c1 · λ) = 0` on ALL `n` rows including boundaries (`<= std3`). -/
public theorem filt_F2_affine_zeroR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (E : Mat (n + 2 * m) n) (k2 : RVec (2 * m + 1)) (lam0 dx : Rat) (lam : RVec n)
    (hE : ∀ (c0 c1 : R) (r : Fin (n + 2 * m)),
      matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r =
        c0 + c1 * ofRat (lam0 + ((r.val : Rat) - (m : Rat)) * dx))
    (hsum : finSum k2 = 0)
    (hmom1 : finSum (fun t : Fin (2 * m + 1) => ((t.val : Rat) - (m : Rat)) * k2 t) = 0)
    (c0 c1 : R) (i : Fin n) :
    matMulVecR (matMul (toeplitzCorrMat n m k2) E) (fun j => c0 + c1 * ofRat (lam j)) i = 0 := by
  have h := linear_boundary_affine_actionR E k2 lam0 dx lam hE c0 c1 i
  have hdx : finSum (fun t : Fin (2 * m + 1) => ((t.val : Rat) - (m : Rat)) * dx * k2 t) = 0 := by
    have heq : (fun t : Fin (2 * m + 1) => ((t.val : Rat) - (m : Rat)) * dx * k2 t) =
        (fun t => dx * (((t.val : Rat) - (m : Rat)) * k2 t)) := funext fun _ => by ac_rfl
    rw [heq, finSum_mul_left, hmom1, Rat.mul_zero]
  rw [hsum, hdx, ofRat_zero, mul_zero, mul_zero, add_zero] at h; exact h

/-- `F_2 1 = 0` on ALL `n` rows including boundaries (`<= std3`). -/
public theorem filt_F2_const_zeroR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (E : Mat (n + 2 * m) n) (k2 : RVec (2 * m + 1)) (lam0 dx : Rat) (lam : RVec n)
    (hE : ∀ (c0 c1 : R) (r : Fin (n + 2 * m)),
      matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r =
        c0 + c1 * ofRat (lam0 + ((r.val : Rat) - (m : Rat)) * dx))
    (hsum : finSum k2 = 0)
    (hmom1 : finSum (fun t : Fin (2 * m + 1) => ((t.val : Rat) - (m : Rat)) * k2 t) = 0)
    (i : Fin n) :
    matMulVecR (matMul (toeplitzCorrMat n m k2) E) (fun _ => ofRat (R := R) 1) i = 0 := by
  have h := filt_F2_affine_zeroR E k2 lam0 dx lam hE hsum hmom1 (ofRat 1) 0 i
  have hvec : (fun j : Fin n => ofRat (R := R) 1 + (0 : R) * ofRat (lam j)) =
      (fun _ => ofRat (R := R) 1) := funext fun _ => by rw [zero_mul, add_zero]
  rwa [hvec] at h

/-- `F_2 λ = 0` on ALL `n` rows including boundaries (`<= std3`). -/
public theorem filt_F2_linear_zeroR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (E : Mat (n + 2 * m) n) (k2 : RVec (2 * m + 1)) (lam0 dx : Rat) (lam : RVec n)
    (hE : ∀ (c0 c1 : R) (r : Fin (n + 2 * m)),
      matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r =
        c0 + c1 * ofRat (lam0 + ((r.val : Rat) - (m : Rat)) * dx))
    (hsum : finSum k2 = 0)
    (hmom1 : finSum (fun t : Fin (2 * m + 1) => ((t.val : Rat) - (m : Rat)) * k2 t) = 0)
    (i : Fin n) :
    matMulVecR (matMul (toeplitzCorrMat n m k2) E) (fun j => ofRat (R := R) (lam j)) i = 0 := by
  have h := filt_F2_affine_zeroR E k2 lam0 dx lam hE hsum hmom1 0 (ofRat 1) i
  have hvec : (fun j : Fin n => (0 : R) + ofRat 1 * ofRat (lam j)) =
      (fun j => ofRat (R := R) (lam j)) := funext fun _ => by rw [zero_add, one_mul]
  rwa [hvec] at h

/-- **General Non-Uniform Grid Nullspace Transfer (`<= std3`):** -/
public theorem general_nonunif_nullspace_transferR {n m : Nat} {R : Type u} [ArchimedeanField R]
    (C : Mat n (n + 2 * m)) (E : Mat (n + 2 * m) n)
    (lam : RVec n) (lamExt : RVec (n + 2 * m))
    (hE : ∀ (c0 c1 : R) (r : Fin (n + 2 * m)),
      matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r = c0 + c1 * ofRat (lamExt r))
    (hCconst : ∀ i : Fin n, finSum (fun r => C i r) = 0)
    (hClin : ∀ i : Fin n, finSum (fun r => C i r * lamExt r) = 0)
    (c0 c1 : R) (i : Fin n) :
    matMulVecR (matMul C E) (fun j => c0 + c1 * ofRat (lam j)) i = 0 := by
  rw [matMul_vecR]
  change finSumR (fun r : Fin (n + 2 * m) =>
      ofRat (C i r) * matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r) = 0
  have h2 : finSumR (fun r : Fin (n + 2 * m) =>
        ofRat (C i r) * matMulVecR E (fun j => c0 + c1 * ofRat (lam j)) r) =
      finSumR (fun r => ofRat (C i r) * c0) +
      finSumR (fun r => c1 * ofRat (C i r * lamExt r)) := by
    rw [← finSumR_add]
    exact finSumR_congr fun r => by rw [hE c0 c1 r, ofRat_mul, left_distrib]; congr 1; ac_rfl
  rw [h2, finSumR_mul_right, finSumR_mul_left, ← ofRat_finSum, ← ofRat_finSum,
    hCconst i, hClin i, ofRat_zero, zero_mul, mul_zero, add_zero]

/-! ## 5. Compositional Optimality-Transfer Theorems (`ℚ` & `[ArchimedeanField R]`) -/

/-- Two `UnifiedProb`s share identical feature dimension, regularizers, box bounds, and group
block structure (differing only in their conditioned data `(X, y)` vs `(X̃, ỹ)`). -/
public structure SameRegAndBox (P Ptilde : UnifiedProb) : Prop where
  hp : Ptilde.p = P.p
  hng : Ptilde.ng = P.ng
  hlamPos : ∀ j : Fin P.p, Ptilde.lamPos ⟨j.val, hp.symm ▸ j.isLt⟩ = P.lamPos j
  hlamNeg : ∀ j : Fin P.p, Ptilde.lamNeg ⟨j.val, hp.symm ▸ j.isLt⟩ = P.lamNeg j
  hrho : ∀ j : Fin P.p, Ptilde.rho ⟨j.val, hp.symm ▸ j.isLt⟩ = P.rho j
  hlo : ∀ j : Fin P.p, Ptilde.lo ⟨j.val, hp.symm ▸ j.isLt⟩ = P.lo j
  hhi : ∀ j : Fin P.p, Ptilde.hi ⟨j.val, hp.symm ▸ j.isLt⟩ = P.hi j
  hgPtr : ∀ k : Fin (P.effNg + 1),
    Ptilde.gPtr ⟨k.val, by dsimp only [UnifiedProb.effNg]; rw [hng]; exact k.isLt⟩ = P.gPtr k
  hgKind : ∀ g : Fin P.effNg,
    Ptilde.gKind ⟨g.val, by dsimp only [UnifiedProb.effNg]; rw [hng]; exact g.isLt⟩ = P.gKind g
  hgWeight : ∀ g : Fin P.effNg,
    Ptilde.gWeight ⟨g.val, by dsimp only [UnifiedProb.effNg]; rw [hng]; exact g.isLt⟩ = P.gWeight g

private theorem sameRegAndBox_boxFeasR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde) (β : Fin P.p → R) :
    Ptilde.BoxFeasR (fun j => β ⟨j.val, h.hp ▸ j.isLt⟩) ↔ P.BoxFeasR β := by
  unfold UnifiedProb.BoxFeasR
  constructor
  · intro hb j
    have h1 := hb ⟨j.val, h.hp.symm ▸ j.isLt⟩
    rw [h.hlo j, h.hhi j] at h1; exact h1
  · intro hb j
    have hj : j.val < P.p := h.hp ▸ j.isLt
    have h1 := hb ⟨j.val, hj⟩
    rw [h.hlo ⟨j.val, hj⟩, h.hhi ⟨j.val, hj⟩]; exact h1

private theorem finSumR_cast {a b : Nat} {R : Type u} [ArchimedeanField R]
    (h : a = b) (f : Fin b → R) :
    finSumR (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) = finSumR f := by
  subst h; rfl

private theorem rangeSumR_cast {a b : Nat} {R : Type u} [ArchimedeanField R]
    (h : a = b) (g0 g1 : Nat) (f : Fin b → R) :
    rangeSumR g0 g1 (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) = rangeSumR g0 g1 f := by
  subst h; rfl

private theorem sameRegAndBox_normBoundsR {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde)
    (β : Fin P.p → R) (s : Fin P.effNg → R) :
    Ptilde.NormBoundsR (fun j => β ⟨j.val, h.hp ▸ j.isLt⟩)
      (fun g => s ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [← h.hng]; exact g.isLt⟩) ↔
      P.NormBoundsR β s := by
  have heff : Ptilde.effNg = P.effNg := by dsimp only [UnifiedProb.effNg]; rw [h.hng]
  unfold UnifiedProb.NormBoundsR UnifiedProb.g0 UnifiedProb.g1
  constructor
  · intro hn g
    have hg' : g.val < Ptilde.effNg := heff.symm ▸ g.isLt
    have h1 := hn ⟨g.val, hg'⟩
    have hp0 : Ptilde.gPtr (Fin.castSucc ⟨g.val, hg'⟩) = P.gPtr g.castSucc := h.hgPtr g.castSucc
    have hp1 : Ptilde.gPtr (Fin.succ ⟨g.val, hg'⟩) = P.gPtr g.succ := h.hgPtr g.succ
    dsimp only at h1
    rw [hp0, hp1, rangeSumR_cast h.hp (f := fun j => sqR (β j))] at h1
    exact h1
  · intro hn g
    have hg' : g.val < P.effNg := heff ▸ g.isLt
    have h1 := hn ⟨g.val, hg'⟩
    have hp0 : Ptilde.gPtr g.castSucc = P.gPtr (Fin.castSucc ⟨g.val, hg'⟩) :=
      h.hgPtr (Fin.castSucc ⟨g.val, hg'⟩)
    have hp1 : Ptilde.gPtr g.succ = P.gPtr (Fin.succ ⟨g.val, hg'⟩) :=
      h.hgPtr (Fin.succ ⟨g.val, hg'⟩)
    dsimp only
    rw [hp0, hp1, rangeSumR_cast h.hp (f := fun j => sqR (β j))]
    exact h1

private theorem sameRegAndBox_pen_eq {R : Type u} [ArchimedeanField R]
    {P Ptilde : UnifiedProb} (h : SameRegAndBox P Ptilde)
    (β : Fin P.p → R) (s : Fin P.effNg → R) :
    finSumR (fun g : Fin Ptilde.effNg =>
      Ptilde.blockPenR g (fun j => β ⟨j.val, h.hp ▸ j.isLt⟩)
        (s ⟨g.val, by dsimp only [UnifiedProb.effNg] at g ⊢; rw [← h.hng]; exact g.isLt⟩)) =
      finSumR (fun g : Fin P.effNg => P.blockPenR g β (s g)) := by
  have heff : Ptilde.effNg = P.effNg := by dsimp only [UnifiedProb.effNg]; rw [h.hng]
  rw [← finSumR_cast heff (fun g : Fin P.effNg => P.blockPenR g β (s g))]
  refine finSumR_congr fun g => ?_
  have hg' : g.val < P.effNg := heff ▸ g.isLt
  let gP : Fin P.effNg := ⟨g.val, hg'⟩
  unfold UnifiedProb.blockPenR UnifiedProb.g0 UnifiedProb.g1 UnifiedProb.penCoordR
  have hp0 : Ptilde.gPtr g.castSucc = P.gPtr gP.castSucc := h.hgPtr gP.castSucc
  have hp1 : Ptilde.gPtr g.succ = P.gPtr gP.succ := h.hgPtr gP.succ
  have hk : Ptilde.gKind g = P.gKind gP := h.hgKind gP
  have hw : Ptilde.gWeight g = P.gWeight gP := h.hgWeight gP
  rw [hp0, hp1, hk, hw]
  have hbase : rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin Ptilde.p =>
        ofRat (Ptilde.lamPos j) * posPartR (β ⟨j.val, h.hp ▸ j.isLt⟩) +
        ofRat (Ptilde.lamNeg j) * negPartR (β ⟨j.val, h.hp ▸ j.isLt⟩) +
        ofRat (Ptilde.rho j / 2) * sqR (β ⟨j.val, h.hp ▸ j.isLt⟩)) =
      rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin P.p =>
        ofRat (P.lamPos j) * posPartR (β j) +
        ofRat (P.lamNeg j) * negPartR (β j) +
        ofRat (P.rho j / 2) * sqR (β j)) := by
    rw [← rangeSumR_cast h.hp]
    refine rangeSumR_congr fun j _ _ => ?_
    have hj' : j.val < P.p := h.hp ▸ j.isLt
    rw [h.hlamPos ⟨j.val, hj'⟩, h.hlamNeg ⟨j.val, hj'⟩, h.hrho ⟨j.val, hj'⟩]
  have habs : rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ)
      (fun j : Fin Ptilde.p => absR (β ⟨j.val, h.hp ▸ j.isLt⟩)) =
      rangeSumR (P.gPtr gP.castSucc) (P.gPtr gP.succ) (fun j : Fin P.p => absR (β j)) :=
    rangeSumR_cast h.hp _ _ (fun j : Fin P.p => absR (β j))
  rw [hbase, habs]

/-- **Compositional Optimality-Transfer Theorem — Convex Tier-1/Tier-2 (`<= std3`,
`[ArchimedeanField R]`):** -/
public theorem spectral_cond_unified_opt_transferR {R : Type u} [ArchimedeanField R]
    (P Ptilde : UnifiedProb) (S : SpectralStack P.n) (hsame : SameRegAndBox P Ptilde)
    {βHat : Fin P.p → R} {sHat : Fin P.effNg → R} {tol δHalf : R}
    (hopt : ∀ (β' : Fin Ptilde.p → R) (s' : Fin Ptilde.effNg → R),
      Ptilde.BoxFeasR β' → Ptilde.NormBoundsR β' s' →
      Ptilde.objR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)
        (fun g => sHat ⟨g.val, by
          dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩) -
        Ptilde.objR β' s' ≤ tol)
    (hfitErr : ∀ β : Fin P.p → R, P.BoxFeasR β →
      absR (ofRat (1 / 2) * normSqR (Ptilde.resR (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩)) -
        S.multiFitR (P.resR β)) ≤ δHalf)
    (hβHat : P.BoxFeasR βHat) :
    ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
      P.BoxFeasR β' → P.NormBoundsR β' s' →
      unifiedMultiSpectralObjR P S βHat sHat - unifiedMultiSpectralObjR P S β' s' ≤
        tol + ofRat 2 * δHalf := by
  intro β' s' hβ' hs'
  have h1 := hopt (fun j => β' ⟨j.val, hsame.hp ▸ j.isLt⟩)
    (fun g => s' ⟨g.val, by
      dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩)
    ((sameRegAndBox_boxFeasR hsame β').mpr hβ')
    ((sameRegAndBox_normBoundsR hsame β' s').mpr hs')
  unfold UnifiedProb.objR at h1
  rw [sameRegAndBox_pen_eq hsame βHat sHat, sameRegAndBox_pen_eq hsame β' s'] at h1
  exact ar_transfer_2delta h1 (absR_le_iff.mp (hfitErr βHat hβHat))
    (absR_le_iff.mp (hfitErr β' hβ'))

/-- Exact (`δHalf = 0`) convex optimality transfer corollary (`<= std3`, `[ArchimedeanField R]`). -/
public theorem spectral_cond_unified_exact_transferR {R : Type u} [ArchimedeanField R]
    (P Ptilde : UnifiedProb) (S : SpectralStack P.n) (hsame : SameRegAndBox P Ptilde)
    {βHat : Fin P.p → R} {sHat : Fin P.effNg → R} {tol : R}
    (hopt : ∀ (β' : Fin Ptilde.p → R) (s' : Fin Ptilde.effNg → R),
      Ptilde.BoxFeasR β' → Ptilde.NormBoundsR β' s' →
      Ptilde.objR (fun j => βHat ⟨j.val, hsame.hp ▸ j.isLt⟩)
        (fun g => sHat ⟨g.val, by
          dsimp only [UnifiedProb.effNg] at g ⊢; rw [← hsame.hng]; exact g.isLt⟩) -
        Ptilde.objR β' s' ≤ tol)
    (hexact : ∀ β : Fin P.p → R,
      ofRat (1 / 2) * normSqR (Ptilde.resR (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩)) =
        S.multiFitR (P.resR β))
    (hβHat : P.BoxFeasR βHat) :
    ∀ (β' : Fin P.p → R) (s' : Fin P.effNg → R),
      P.BoxFeasR β' → P.NormBoundsR β' s' →
      unifiedMultiSpectralObjR P S βHat sHat - unifiedMultiSpectralObjR P S β' s' ≤ tol := by
  have h := spectral_cond_unified_opt_transferR P Ptilde S hsame (δHalf := 0) hopt
    (fun β _ => by rw [hexact β, sub_eq_add_neg, add_neg_cancel, absR_zero]; exact le_refl 0) hβHat
  intro β' s' hβ' hs'
  have h1 := h β' s' hβ' hs'
  rw [mul_zero, add_zero] at h1; exact h1

/-- **Compositional Optimality-Transfer Theorem — Cardinality-Constrained `L0BwenProb` (`<= std3`,
`[ArchimedeanField R]`):** -/
public theorem spectral_cond_l0_opt_transferR {n1 n2 p : Nat} {R : Type u} [ArchimedeanField R]
    (P : L0BwenProb n1 p) (Ptilde : L0BwenProb n2 p) (S : SpectralStack n1)
    (hl0 : Ptilde.lam0 = P.lam0)
    (hlp : Ptilde.lamPos = P.lamPos) (hln : Ptilde.lamNeg = P.lamNeg) (hrho : Ptilde.rho = P.rho)
    (Feas : (Fin p → R) → Prop) {βHat : Fin p → R} {tol δHalf : R}
    (hβHat : Feas βHat)
    (hopt : ∀ β' : Fin p → R, Feas β' → Ptilde.objR βHat - Ptilde.objR β' ≤ tol)
    (hfitErr : ∀ β : Fin p → R, Feas β →
      absR (ofRat (1 / 2) * normSqR (Ptilde.toBwenProblem.resR β) -
        S.multiFitR (P.toBwenProblem.resR β)) ≤ δHalf) :
    ∀ β' : Fin p → R, Feas β' →
      l0MultiSpectralObjR P S βHat - l0MultiSpectralObjR P S β' ≤ tol + ofRat 2 * δHalf := by
  intro β' hβ'
  have hpen : ∀ β : Fin p → R,
      Ptilde.objR β = ofRat (1 / 2) * normSqR (Ptilde.toBwenProblem.resR β) +
        finSumR (fun j =>
          (open Classical in if β j = 0 then (0 : R) else ofRat (P.lam0 j)) +
            P.toBwenProblem.penCoordR j (β j)) := fun β => by
    rw [Ptilde.objR_eq_bwen_add_l0 β]
    unfold BwenProblem.objR BwenProblem.penCoordR
    rw [hl0, hlp, hln, hrho]
    have hsum : finSumR (fun j =>
          ofRat (P.lamPos j) * posPartR (β j) + ofRat (P.lamNeg j) * negPartR (β j) +
            ofRat (P.rho j / 2) * sqR (β j)) +
        finSumR (fun j => open Classical in if β j = 0 then (0 : R) else ofRat (P.lam0 j)) =
        finSumR (fun j =>
          (open Classical in if β j = 0 then (0 : R) else ofRat (P.lam0 j)) +
            (ofRat (P.lamPos j) * posPartR (β j) + ofRat (P.lamNeg j) * negPartR (β j) +
              ofRat (P.rho j / 2) * sqR (β j))) := by
      rw [← finSumR_add]; exact finSumR_congr fun j => add_comm _ _
    rw [add_assoc, hsum]
  have h1 := hopt β' hβ'
  rw [hpen βHat, hpen β'] at h1
  exact ar_transfer_2delta h1 (absR_le_iff.mp (hfitErr βHat hβHat))
    (absR_le_iff.mp (hfitErr β' hβ'))

/-- **Compositional Top-`M` Rashomon Optimality-Transfer Theorem (`<= std3`,
`[ArchimedeanField R]`):** -/
public theorem spectral_cond_topm_rashomon_transferR {R : Type u} [ArchimedeanField R]
    (P Ptilde : UnifiedProb) (lam0 : RVec P.p) (S : SpectralStack P.n)
    (hsame : SameRegAndBox P Ptilde)
    (Feas : (Fin P.p → R) → Prop) (poolLen poolM : Nat)
    (poolBeta : Nat → Fin P.p → R) {tol δHalf : R}
    (hpoolFeas : ∀ a : Nat, a < poolLen → Feas (poolBeta a))
    (hDom : ∀ β : Fin P.p → R, Feas β →
      (∀ a : Nat, a < poolLen → ¬ suppEqR β (poolBeta a)) →
      poolLen = poolM ∧ 0 < poolM ∧
        unifiedL0ObjR Ptilde (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
          (fun j => poolBeta (poolM - 1) ⟨j.val, hsame.hp ▸ j.isLt⟩) -
        unifiedL0ObjR Ptilde (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
          (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩) ≤ tol)
    (hPerSupp : ∀ a : Nat, a < poolLen → ∀ β : Fin P.p → R, Feas β →
      suppEqR β (poolBeta a) →
      unifiedL0ObjR Ptilde (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
        (fun j => poolBeta a ⟨j.val, hsame.hp ▸ j.isLt⟩) -
      unifiedL0ObjR Ptilde (fun j => lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)
        (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩) ≤ tol)
    (hfitErr : ∀ β : Fin P.p → R, Feas β →
      absR (ofRat (1 / 2) * normSqR (Ptilde.resR (fun j => β ⟨j.val, hsame.hp ▸ j.isLt⟩)) -
        S.multiFitR (P.resR β)) ≤ δHalf) :
    (∀ β : Fin P.p → R, Feas β →
      (∀ a : Nat, a < poolLen → ¬ suppEqR β (poolBeta a)) →
      poolLen = poolM ∧ 0 < poolM ∧
        unifiedL0MultiObjR P lam0 S (poolBeta (poolM - 1)) -
          unifiedL0MultiObjR P lam0 S β ≤ tol + ofRat 2 * δHalf) ∧
    (∀ a : Nat, a < poolLen → ∀ β : Fin P.p → R, Feas β →
      suppEqR β (poolBeta a) →
      unifiedL0MultiObjR P lam0 S (poolBeta a) -
        unifiedL0MultiObjR P lam0 S β ≤ tol + ofRat 2 * δHalf) := by
  have hPenEq : ∀ β : Fin P.p → R,
      finSumR (fun j : Fin Ptilde.p =>
        (open Classical in if β ⟨j.val, hsame.hp ▸ j.isLt⟩ = 0 then (0 : R)
          else ofRat (lam0 ⟨j.val, hsame.hp ▸ j.isLt⟩)) +
        Ptilde.penCoordR j (β ⟨j.val, hsame.hp ▸ j.isLt⟩)) =
      finSumR (fun j : Fin P.p =>
        (open Classical in if β j = 0 then (0 : R) else ofRat (lam0 j)) +
        P.penCoordR j (β j)) := fun β => by
    rw [← finSumR_cast hsame.hp]
    refine finSumR_congr fun j => ?_
    have hj' : j.val < P.p := hsame.hp ▸ j.isLt
    unfold UnifiedProb.penCoordR
    rw [hsame.hlamPos ⟨j.val, hj'⟩, hsame.hlamNeg ⟨j.val, hj'⟩, hsame.hrho ⟨j.val, hj'⟩]
  constructor
  · intro β hβ hnot
    obtain ⟨hpm, hpos, hle⟩ := hDom β hβ hnot
    refine ⟨hpm, hpos, ?_⟩
    unfold unifiedL0ObjR at hle
    rw [hPenEq (poolBeta (poolM - 1)), hPenEq β] at hle
    have hlt : poolM - 1 < poolLen := hpm.symm ▸ Nat.sub_lt hpos (by decide)
    exact ar_transfer_2delta hle (absR_le_iff.mp (hfitErr (poolBeta (poolM - 1)) (hpoolFeas _ hlt)))
      (absR_le_iff.mp (hfitErr β hβ))
  · intro a ha β hβ hsupp
    have hle := hPerSupp a ha β hβ hsupp
    unfold unifiedL0ObjR at hle
    rw [hPenEq (poolBeta a), hPenEq β] at hle
    exact ar_transfer_2delta hle (absR_le_iff.mp (hfitErr (poolBeta a) (hpoolFeas a ha)))
      (absR_le_iff.mp (hfitErr β hβ))

/-- **Concrete `iv64.h` Error-to-`δ_cond` Bridge (`<= std3`, `[ArchimedeanField R]`):** -/
public theorem spectral_cond_frob_err_to_deltaR {n p b : Nat} {R : Type u} [ArchimedeanField R]
    (L : LowerBand n b) (M : Mat n n) (w : RVec n)
    (X Xtilde : Mat n p) (y ytilde : RVec n)
    {εChol εX εY : Rat} {Rr RL Rβ : R}
    (hεC : 0 ≤ εChol) (hεX : 0 ≤ εX) (hεY : 0 ≤ εY)
    (_hRr : 0 ≤ Rr) (hRL : 0 ≤ RL) (hRβ : 0 ≤ Rβ)
    (hChol : frobSq (matSub L.gram M) ≤ ratSq εChol)
    (hErrX : frobSq (matSub Xtilde (matMul (matTranspose L.toMat) (matMul (diagMat w) X))) ≤
      ratSq εX)
    (hErrY : normSq (vecSub ytilde (L.applyLTDiag w y)) ≤ ratSq εY)
    (β : Fin p → R)
    (hNormβ : normSqR β ≤ sqR Rβ)
    (hNormWr :
      let r : Fin n → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * β j)
      normSqR (fun i => ofRat (w i) * r i) ≤ sqR Rr)
    (hNormLr :
      let r : Fin n → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * β j)
      normSqR (L.applyLTDiagR w r) ≤ sqR RL) :
    let r : Fin n → R := fun i => ofRat (y i) - finSumR (fun j => ofRat (X i j) * β j)
    let rtilde : Fin n → R :=
      fun i => ofRat (ytilde i) - finSumR (fun j => ofRat (Xtilde i j) * β j)
    let δApp : R := ofRat εY + ofRat εX * Rβ
    absR (ofRat (1 / 2) * normSqR rtilde -
        ofRat (1 / 2) * quadFormR M (fun i => ofRat (w i) * r i)) ≤
      δApp * RL + ofRat (1 / 2) * sqR δApp + ofRat (1 / 2) * (ofRat εChol * sqR Rr) := by
  intro r rtilde δApp
  let wr : Fin n → R := fun i => ofRat (w i) * r i
  let Lwr : Fin n → R := L.applyLTDiagR w r
  let dY : Fin n → R := fun i => ofRat (ytilde i) - ofRat (L.applyLTDiag w y i)
  let dX : Mat n p := matSub Xtilde (matMul (matTranspose L.toMat) (matMul (diagMat w) X))
  let dXβ : Fin n → R := matMulVecR dX β
  have hdecomp : ∀ i : Fin n, rtilde i - Lwr i = dY i - dXβ i := fun i => by
    have hLw : Lwr i = ofRat (L.applyLTDiag w y i) -
        finSumR (fun j : Fin p =>
          ofRat (matMul (matTranspose L.toMat) (matMul (diagMat w) X) i j) * β j) := by
      change matMulVecR (matTranspose L.toMat) (fun t => ofRat (w t) * r t) i = _
      have hwr : (fun t : Fin n => ofRat (w t) * r t) = matMulVecR (diagMat w) r :=
        funext fun t => (diagMat_mulVecR w r t).symm
      rw [hwr, ← matMul_vecR]
      have hres := compressed_resR_eq (matMul (matTranspose L.toMat) (diagMat w)) X y β i
      have hmat : matMul (matMul (matTranspose L.toMat) (diagMat w)) X =
          matMul (matTranspose L.toMat) (matMul (diagMat w) X) := by
        funext a c; unfold matMul
        have h1 : finSum (fun t => finSum (fun k => matTranspose L.toMat a k * diagMat w k t) *
            X t c) = finSum (fun t => finSum (fun k =>
              matTranspose L.toMat a k * (diagMat w k t * X t c))) := by
          refine finSum_congr fun t => ?_
          rw [← finSum_mul_right]; exact finSum_congr fun k => Rat.mul_assoc _ _ _
        rw [h1, finSum_comm]
        exact finSum_congr fun k =>
          finSum_mul_left (matTranspose L.toMat a k) (fun t => diagMat w k t * X t c)
      have hvec : matMulVec (matMul (matTranspose L.toMat) (diagMat w)) y i =
          L.applyLTDiag w y i := by
        rw [matMul_vec]; unfold LowerBand.applyLTDiag LowerBand.applyLT
        congr 1; funext t; exact diagMat_mulVecR (R := Rat) w y t
      rw [hmat, hvec] at hres; exact hres.symm
    change (ofRat (ytilde i) - finSumR (fun j => ofRat (Xtilde i j) * β j)) - Lwr i =
      (ofRat (ytilde i) - ofRat (L.applyLTDiag w y i)) -
        finSumR (fun j => ofRat (Xtilde i j -
          matMul (matTranspose L.toMat) (matMul (diagMat w) X) i j) * β j)
    rw [hLw]
    have hsub : finSumR (fun j : Fin p => ofRat (Xtilde i j) * β j) -
        finSumR (fun j : Fin p =>
          ofRat (matMul (matTranspose L.toMat) (matMul (diagMat w) X) i j) * β j) =
        finSumR (fun j : Fin p => ofRat (Xtilde i j -
          matMul (matTranspose L.toMat) (matMul (diagMat w) X) i j) * β j) := by
      rw [← finSumR_sub]; exact finSumR_congr fun j => by rw [ofRat_sub, ar_sub_mul]
    rw [← hsub]
    simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]; ac_rfl
  have hdY_sq : normSqR dY ≤ sqR (ofRat (R := R) εY) := by
    have hEq : normSqR dY = ofRat (normSq (vecSub ytilde (L.applyLTDiag w y))) := by
      unfold normSqR normSq vecSub sqR ratSq dY
      rw [ofRat_finSum]; exact finSumR_congr fun i => by rw [ofRat_mul, ofRat_sub]
    rw [hEq]
    have h1 := ofRat_le (R := R) hErrY
    unfold ratSq at h1; rw [ofRat_mul] at h1; exact h1
  have hdX_sq : normSqR dXβ ≤ sqR (ofRat (R := R) εX * Rβ) := by
    have hrow : ∀ i : Fin n,
        sqR (dXβ i) ≤ finSumR (fun j : Fin p => ofRat (R := R) (ratSq (dX i j))) * normSqR β := by
      intro i
      have hcs := cauchy_schwarz_sqR (fun j : Fin p => ofRat (R := R) (dX i j)) β
      have hE : normSqR (fun j : Fin p => ofRat (R := R) (dX i j)) =
          finSumR (fun j : Fin p => ofRat (R := R) (ratSq (dX i j))) := by
        unfold normSqR sqR ratSq; exact finSumR_congr fun j => (ofRat_mul _ _).symm
      rwa [hE] at hcs
    have h1 : normSqR dXβ ≤ ofRat (frobSq dX) * normSqR β := by
      unfold normSqR frobSq
      have hle := finSumR_le hrow
      rw [finSumR_mul_right] at hle
      have hEq : finSumR (fun i : Fin n =>
            finSumR (fun j : Fin p => ofRat (R := R) (ratSq (dX i j)))) =
          ofRat (finSum fun i => finSum fun j => ratSq (dX i j)) := by
        rw [ofRat_finSum]; exact finSumR_congr fun i => (ofRat_finSum _).symm
      rwa [hEq] at hle
    have h2 : ofRat (R := R) (frobSq dX) ≤ sqR (ofRat εX) := by
      have hle := ofRat_le (R := R) hErrX
      unfold ratSq at hle; rw [ofRat_mul] at hle; exact hle
    have h3 := le_trans (mul_le_mul_of_nonneg_right h2 (normSqR_nonneg β))
      (mul_le_mul_of_nonneg_left hNormβ (sqR_nonneg _))
    have h4 : sqR (ofRat (R := R) εX) * sqR Rβ = sqR (ofRat εX * Rβ) := by unfold sqR; ac_rfl
    exact le_trans h1 (h4 ▸ h3)
  have hdiff_sq : normSqR (fun i => rtilde i - Lwr i) ≤ sqR δApp := by
    have hEq : normSqR (fun i => rtilde i - Lwr i) =
        normSqR dY - ofRat 2 * dotR dY dXβ + normSqR dXβ := by
      unfold normSqR dotR sqR
      rw [← finSumR_mul_left, ← finSumR_sub, ← finSumR_add]
      have hsqSub : ∀ a b : R, (a - b) * (a - b) = a * a - ofRat 2 * (a * b) + b * b :=
        fun a b => by
          rw [ar_sub_mul, ar_mul_sub, ar_mul_sub, ar_ofRat_two_mul]
          simp only [sub_eq_add_neg, ar_neg_add, ar_neg_neg]; ac_rfl
      refine finSumR_congr fun i => ?_
      dsimp only; rw [hdecomp i]; exact hsqSub (dY i) (dXβ i)
    have hprod : normSqR dY * normSqR dXβ ≤ sqR (ofRat εY * (ofRat εX * Rβ)) := by
      have h1 := le_trans (mul_le_mul_of_nonneg_right hdY_sq (normSqR_nonneg dXβ))
        (mul_le_mul_of_nonneg_left hdX_sq (sqR_nonneg _))
      have h2 : sqR (ofRat (R := R) εY) * sqR (ofRat εX * Rβ) =
          sqR (ofRat εY * (ofRat εX * Rβ)) := by unfold sqR; ac_rfl
      exact h2 ▸ h1
    have hcross_abs : absR (dotR dY dXβ) ≤ ofRat εY * (ofRat εX * Rβ) :=
      absR_le_of_sqR_le (mul_nonneg (ofRat_nonneg hεY) (mul_nonneg (ofRat_nonneg hεX) hRβ))
        (le_trans (cauchy_schwarz_sqR dY dXβ) hprod)
    have hcross : -dotR dY dXβ ≤ ofRat εY * (ofRat εX * Rβ) :=
      le_trans (neg_le_absR _) hcross_abs
    rw [hEq]
    have hδsq : sqR δApp =
        sqR (ofRat εY) + ofRat 2 * (ofRat εY * (ofRat εX * Rβ)) + sqR (ofRat εX * Rβ) := by
      unfold sqR δApp
      rw [left_distrib, right_distrib, right_distrib, ar_ofRat_two_mul]; ac_rfl
    rw [hδsq]
    have h2c : -(ofRat (R := R) 2 * dotR dY dXβ) ≤ ofRat 2 * (ofRat εY * (ofRat εX * Rβ)) := by
      have hm := mul_le_mul_of_nonneg_left hcross (le_of_lt ofRat_two_pos)
      rwa [mul_neg] at hm
    rw [sub_eq_add_neg]
    exact ar_add_le (ar_add_le hdY_sq h2c) hdX_sq
  have hδApp_nn : 0 ≤ δApp := by
    have h1 : (0 : R) ≤ ofRat εY := ofRat_nonneg hεY
    have h2 : (0 : R) ≤ ofRat εX * Rβ := mul_nonneg (ofRat_nonneg hεX) hRβ
    change 0 ≤ ofRat εY + ofRat εX * Rβ
    have h := ar_add_le h1 h2; rwa [zero_add] at h
  have hPart1 := half_normSqR_perturb_bound rtilde Lwr hδApp_nn hRL hdiff_sq hNormLr
  have hPart2 : absR (ofRat (1 / 2) * normSqR Lwr - ofRat (1 / 2) * quadFormR M wr) ≤
      ofRat (1 / 2) * (ofRat εChol * sqR Rr) := by
    have hLwrEq : normSqR Lwr = quadFormR L.gram wr := normSqR_matTranspose_mulVec L.toMat wr
    rw [hLwrEq]
    have hsub : quadFormR L.gram wr - quadFormR M wr = quadFormR (matSub L.gram M) wr := by
      unfold quadFormR dotR matMulVecR matSub
      rw [← finSumR_sub]
      refine finSumR_congr fun i => ?_
      have h1 : wr i * finSumR (fun j => ofRat (L.gram i j) * wr j) -
          wr i * finSumR (fun j => ofRat (M i j) * wr j) =
          wr i * (finSumR (fun j => ofRat (L.gram i j) * wr j) -
            finSumR (fun j => ofRat (M i j) * wr j)) := (ar_mul_sub _ _ _).symm
      rw [h1, ← finSumR_sub]; congr 1
      exact finSumR_congr fun j => by rw [ofRat_sub, ar_sub_mul]
    have hfac : ofRat (1 / 2) * quadFormR L.gram wr - ofRat (1 / 2) * quadFormR M wr =
        ofRat (1 / 2) * quadFormR (matSub L.gram M) wr := by rw [← hsub, ar_mul_sub]
    rw [hfac, absR_mul, absR_of_nonneg (le_of_lt ofRat_half_pos)]
    have hb := quadFormR_frob_bound (matSub L.gram M) hεC hChol wr
    have hRrB := mul_le_mul_of_nonneg_left hNormWr (ofRat_nonneg hεC)
    exact mul_le_mul_of_nonneg_left (le_trans hb hRrB) (le_of_lt ofRat_half_pos)
  have htri : absR (ofRat (1 / 2) * normSqR rtilde - ofRat (1 / 2) * quadFormR M wr) ≤
      absR (ofRat (1 / 2) * normSqR rtilde - ofRat (1 / 2) * normSqR Lwr) +
      absR (ofRat (1 / 2) * normSqR Lwr - ofRat (1 / 2) * quadFormR M wr) := by
    have heq : ofRat (1 / 2) * normSqR rtilde - ofRat (1 / 2) * quadFormR M wr =
        (ofRat (1 / 2) * normSqR rtilde - ofRat (1 / 2) * normSqR Lwr) +
        (ofRat (1 / 2) * normSqR Lwr - ofRat (1 / 2) * quadFormR M wr) := by
      simp only [sub_eq_add_neg]
      rw [show ofRat (1 / 2) * normSqR rtilde + -(ofRat (1 / 2) * normSqR Lwr) +
            (ofRat (1 / 2) * normSqR Lwr + -(ofRat (1 / 2) * quadFormR M wr)) =
          ofRat (1 / 2) * normSqR rtilde + -(ofRat (1 / 2) * quadFormR M wr) +
            (-(ofRat (1 / 2) * normSqR Lwr) + ofRat (1 / 2) * normSqR Lwr) by ac_rfl,
        neg_add_cancel, add_zero]
    rw [heq]; exact absR_triangle _ _
  exact le_trans htri (ar_add_le hPart1 hPart2)

/-! ## 6. `SPC1` Conditioner Wire Format & Certified Output Constants (`bwen_spectral_cond.h`) -/

@[expose] public def spc1WireMagic : BitVec 64 := 0x31435053#64
@[expose] public def spc1WireVersion : BitVec 64 := 1#64
@[expose] public def spc2WireMagic : BitVec 64 := 0x32435053#64
@[expose] public def spc2WireVersion : BitVec 64 := 1#64
@[expose] public def spc1HdrBytes : Nat := 64
@[expose] public def spcOutHdrBytes : Nat := 64
@[expose] public def spcMaxBw : Nat := 64

@[expose] public def spcFlagHasWeights : BitVec 64 := 1#64
@[expose] public def spcFlagHasNormalM : BitVec 64 := 2#64
@[expose] public def spcFlagCheckCap : BitVec 64 := 4#64

@[expose] public def spcHasWeights (flags : BitVec 64) : Bool :=
  (flags &&& spcFlagHasWeights) != 0#64

@[expose] public def spcHasNormalM (flags : BitVec 64) : Bool :=
  (flags &&& spcFlagHasNormalM) != 0#64

@[expose] public def spcHasCheckCap (flags : BitVec 64) : Bool :=
  (flags &&& spcFlagCheckCap) != 0#64

/-- Exact `SPC1` operator buffer byte length (`0` on invalid dimensions/flags). -/
@[expose] public def spc1CondBytesSize (n b : Nat) (flags : BitVec 64) : Nat :=
  if n == 0 || n > bwenMaxDim || b > spcMaxBw || b ≥ n ||
      (flags &&& (~~~7#64)) != 0#64 then 0
  else
    let bandBytes := (b + 1) * n * 8
    let wBytes := if spcHasWeights flags then n * 8 else 0
    let mBytes := if spcHasNormalM flags then bandBytes else 0
    spc1HdrBytes + bandBytes + wBytes + mBytes

@[expose] public def decodeLowerBand (n b : Nat) (lws : List (BitVec 64)) : LowerBand n b where
  band := fun d j =>
    if d ≤ b ∧ j < n then f64ValRat (lws.getD (d * n + j) 0#64) else 0

@[expose] public def decodeSymBandMat (n b : Nat) (mws : List (BitVec 64)) : Mat n n :=
  symBandMat n b (fun d j =>
    if d ≤ b ∧ j < n then f64ValRat (mws.getD (d * n + j) 0#64) else 0)

@[expose] public def decodeDiagWeights (n : Nat) (hasW : Bool) (wws : List (BitVec 64)) : RVec n :=
  fun i => if hasW then f64ValRat (wws.getD i.val 0#64) else 1

@[expose] public def WeightsCapValid {n : Nat} (w : RVec n) (checkCap : Bool) (capRatio : Rat) :
    Prop :=
  (∀ i : Fin n, 0 ≤ w i) ∧
  (checkCap = true →
    1 ≤ capRatio ∧
    ∀ i j : Fin n, 0 < w i → 0 < w j → w i ≤ capRatio * w j)

/-- Banded Cholesky Gram entries outside `|i - j| ≤ b` are identically `0` (`<= std3`). -/
public theorem lowerBand_gram_zero_outside {n b : Nat} (L : LowerBand n b) (i j : Fin n)
    (hgt : b < i.val - j.val ∨ b < j.val - i.val) :
    L.gram i j = 0 := by
  unfold LowerBand.gram matMul LowerBand.toMat matTranspose
  have hzero : ∀ t : Fin n,
      (if t.val ≤ i.val ∧ i.val - t.val ≤ b then L.band (i.val - t.val) t.val else 0) *
      (if t.val ≤ j.val ∧ j.val - t.val ≤ b then L.band (j.val - t.val) t.val else 0) = 0 := by
    intro t
    by_cases hi : t.val ≤ i.val ∧ i.val - t.val ≤ b
    · by_cases hj : t.val ≤ j.val ∧ j.val - t.val ≤ b
      · exfalso
        have hij : i.val - j.val ≤ b := Nat.sub_le_of_le_add (by
          rw [← Nat.sub_add_cancel hi.1]; exact Nat.add_le_add hi.2 hj.1)
        have hji : j.val - i.val ≤ b := Nat.sub_le_of_le_add (by
          rw [← Nat.sub_add_cancel hj.1]; exact Nat.add_le_add hj.2 hi.1)
        rcases hgt with h | h
        · exact Nat.not_le.mpr h hij
        · exact Nat.not_le.mpr h hji
      · simp only [hj, ↓reduceIte, Rat.mul_zero]
    · simp only [hi, ↓reduceIte, Rat.zero_mul]
  rw [finSum_congr hzero, finSum_zero]

public theorem lowerBand_gram_symm {n b : Nat} (L : LowerBand n b) (i j : Fin n) :
    L.gram i j = L.gram j i := by
  unfold LowerBand.gram matMul matTranspose
  exact finSum_congr fun t => Rat.mul_comm _ _

public theorem symBandMat_symm (n b : Nat) (band : Nat → Nat → Rat) (i j : Fin n) :
    symBandMat n b band i j = symBandMat n b band j i := by
  unfold symBandMat
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have heq : i.val = j.val := Nat.le_antisymm h2 h1
      rw [ite_eq_left h1, ite_eq_left h2, heq]
    · rw [ite_eq_left h1, ite_eq_right h2]
  · have h2 : i.val ≤ j.val := Nat.le_of_lt (Nat.not_le.mp h1)
    rw [ite_eq_right h1, ite_eq_left h2]

#assert_std3 banded_cholesky_compression_exactR
#assert_std3 banded_cholesky_compression_exact
#assert_std3 banded_cholesky_compression_perturbedR
#assert_std3 banded_cholesky_compression_perturbed
#assert_std3 ar_whitener_diag_fold
#assert_std3 weighted_linear_extrap_const
#assert_std3 weighted_linear_extrap_linear
#assert_std3 weighted_linear_extrap_affineR
#assert_std3 linear_extrap_preserves_affineR
#assert_std3 filt_F0_const_idR
#assert_std3 filt_F1_const_zeroR
#assert_std3 filt_F1_linear_oneR
#assert_std3 filt_F2_const_zeroR
#assert_std3 filt_F2_linear_zeroR
#assert_std3 filt_F2_affine_zeroR
#assert_std3 general_nonunif_nullspace_transferR
#assert_std3 spectral_cond_unified_opt_transferR
#assert_std3 spectral_cond_unified_exact_transferR
#assert_std3 spectral_cond_l0_opt_transferR
#assert_std3 spectral_cond_topm_rashomon_transferR
#assert_std3 spectral_cond_frob_err_to_deltaR

end

end LeanQbe.T.Examples.NumOpt.Spec.Spectral
