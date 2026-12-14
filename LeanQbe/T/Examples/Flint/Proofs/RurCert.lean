/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Formal RUR Certificate Soundness, Finiteness, & Completeness (`Flint/Proofs/RurCert.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean) algebraic and analytic theory over `CReal`
matching the Rational Univariate Representation (RUR) certificate architecture of
`flint_solve.h` (`flint_solve_system`, `flint_nf_eval_sign`, `flint_solve_check_rur_cert`):

1. **Multivariate Polynomial Ring `ℚ[x_0, ..., x_{n-1}]` (`RurMPoly n`) & Composition**:
   - Exact real evaluation `mpolyEval` over `CReal`, univariate-to-multivariate substitution
     `composePoly : RurMPoly n → (Fin n → FmpqPoly) → FmpqPoly`, and multivariate-in-univariate
     composition `composeUni : FmpqPoly → RurMPoly n → RurMPoly n` / `embedVar`.
   - Exact algebraic polynomial equality `PolyEq` (coefficient-wise in `ℚ[x_0, ..., x_{n-1}]`)
     and ideal membership `InIdeal F p`, with ring closure and zero-vanishing on `InRealVariety`.
2. **RUR Root-Certificate Soundness (`rur_check_root_sound`)**:
   - IVT bracket root existence (`qPoly_exists_root_of_bracket`) handling both strict sign-change
     intervals `lo < hi ∧ M(lo) * M(hi) < 0` and exact rational roots `lo = hi ∧ M(lo) = 0`.
   - Modular equation divisibility (`F_j(h(t)) ≡ 0 (mod M(t))`) and inequality sign filtering
     (`>`, `>=`, `!=`) directly, modulo `M` (`rur_check_root_sound_rem`), and via `RatBall`
     enclosures (`rur_check_root_sound_ball`).
3. **Zero-Dimensional Finiteness (`finiteness_of_univariate_elim`)**:
   - Exact finite real-root list for any nonzero `p : FmpqPoly` (`evalQPolyReal_roots_finite`)
     with `Nodup` and cardinality `≤ deg(p)`.
   - Elimination finiteness: if every coordinate `i : Fin n` has a nonzero univariate eliminant
     `U_i(x_i) ∈ ⟨F⟩`, then `V_ℝ(F)` is contained in a duplicate-free list `S` of length
     `≤ ∏_i deg(U_i)` (with exact filtered solution-list corollaries for varieties and
     semi-algebraic systems).
4. **RUR Completeness & Rouillier Trace-RUR Bézout Reduction (`rur_completeness_of_ideal_mem`)**:
   - If `f(u(x)) ∈ ⟨F⟩` and `x_i - h_i(u(x)) ∈ ⟨F⟩`, every `x ∈ V_ℝ(F)` satisfies `f(u(x)) = 0`
     and `x_i = h_i(u(x))`, making `u` a separating element with `|V_ℝ(F)| ≤ deg(f)`.
   - Rational parameterization form `g_0(u) * x_i - g_i(u) ∈ ⟨F⟩` and purely algebraic Rouillier
     Bézout reduction (`H_1(u) * x_i - H_i(u) ∈ ⟨F⟩` + `s * H_1 + t * f = 1` ⟹
     `x_i - (s * H_i)(u) ∈ ⟨F⟩`, including remainder reduction mod `f` and `qPolyXgcdSpec`).
   - Bidirectional soundness + completeness bijection (`rur_sound_and_complete`) and concrete
     non-vacuity circle-line witness (`rur_circle_line_example`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. Core Definitions: RUR Brackets, `RurMPoly n`, Composition, Ideals, & Inequalities -/

@[expose] public section

/-- Degree of a univariate rational polynomial (`0` for constants and `0`). -/
def qPolyDeg (p : FmpqPoly) : Nat :=
  (qPolyNormalise p).length - 1

/-- Natural-number power `p ^ k` in `ℚ[t]`. -/
def qPolyPow (p : FmpqPoly) : Nat → FmpqPoly
  | 0 => qPolyOne
  | k + 1 => qPolyMul p (qPolyPow p k)

/-- Certified rational isolating root bracket for `M ∈ ℚ[t]`, matching
`flint_solve_check_rur_cert` condition (i): either a strict IVT sign change
`lo < hi ∧ M(lo) * M(hi) < 0` or an exact rational root `lo = hi ∧ M(lo) = 0`. -/
def IsRurBracket (M : FmpqPoly) (lo hi : Rat) : Prop :=
  (lo < hi ∧ evalQPoly M lo * evalQPoly M hi < 0) ∨
  (lo = hi ∧ evalQPoly M lo = 0)

/-- Single sparse rational term `coeff * ∏_{(i, e) ∈ exps} x_i ^ e` in `ℚ[x_0, ..., x_{n-1}]`. -/
structure RurTerm (n : Nat) where
  coeff : Rat
  exps : List (Fin n × Nat)
  deriving DecidableEq

/-- Sparse multivariate rational polynomial in `ℚ[x_0, ..., x_{n-1}]`. -/
abbrev RurMPoly (n : Nat) := List (RurTerm n)

/-- Zero polynomial `0 ∈ ℚ[x_0, ..., x_{n-1}]`. -/
def rurZero {n : Nat} : RurMPoly n := []

/-- Constant polynomial `c ∈ ℚ[x_0, ..., x_{n-1}]`. -/
def rurConst {n : Nat} (c : Rat) : RurMPoly n := [⟨c, []⟩]

/-- Coordinate indeterminate `x_i ∈ ℚ[x_0, ..., x_{n-1}]`. -/
def rurVar {n : Nat} (i : Fin n) : RurMPoly n := [⟨1, [(i, 1)]⟩]

/-- Addition `p + q` in `ℚ[x_0, ..., x_{n-1}]`. -/
def rurAdd {n : Nat} : RurMPoly n → RurMPoly n → RurMPoly n
  | [], q => q
  | t :: ts, q => t :: rurAdd ts q

/-- Negation `-p` in `ℚ[x_0, ..., x_{n-1}]`. -/
def rurNeg {n : Nat} : RurMPoly n → RurMPoly n
  | [] => []
  | t :: ts => ⟨-t.coeff, t.exps⟩ :: rurNeg ts

/-- Subtraction `p - q` in `ℚ[x_0, ..., x_{n-1}]`. -/
def rurSub {n : Nat} (p q : RurMPoly n) : RurMPoly n :=
  rurAdd p (rurNeg q)

/-- Scalar multiplication `c * p` in `ℚ[x_0, ..., x_{n-1}]`. -/
def rurScale {n : Nat} (c : Rat) : RurMPoly n → RurMPoly n
  | [] => []
  | t :: ts => ⟨c * t.coeff, t.exps⟩ :: rurScale c ts

/-- Multiply one term `ta` by a multivariate polynomial `q`. -/
def rurMulTerm {n : Nat} (ta : RurTerm n) : RurMPoly n → RurMPoly n
  | [] => []
  | tb :: tbs => ⟨ta.coeff * tb.coeff, ta.exps ++ tb.exps⟩ :: rurMulTerm ta tbs

/-- Multiplication `p * q` in `ℚ[x_0, ..., x_{n-1}]`. -/
def rurMul {n : Nat} : RurMPoly n → RurMPoly n → RurMPoly n
  | [], _ => []
  | ta :: tas, q => rurAdd (rurMulTerm ta q) (rurMul tas q)

/-- Natural-number power `p ^ k` in `ℚ[x_0, ..., x_{n-1}]`. -/
def rurPow {n : Nat} (p : RurMPoly n) : Nat → RurMPoly n
  | 0 => rurConst 1
  | k + 1 => rurMul p (rurPow p k)

/-- Auxiliary builder for linear separating forms `∑_{j = idx}^{idx + m - 1} c_j * x_j`. -/
def rurLinearFormGo {n : Nat} (c : Fin n → Rat) : (idx m : Nat) → idx + m = n → RurMPoly n
  | _, 0, _ => []
  | idx, m + 1, h =>
    let i : Fin n := ⟨idx, by omega⟩
    ⟨c i, [(i, 1)]⟩ :: rurLinearFormGo c (idx + 1) m (by omega)

/-- Linear separating form `∑_{i < n} c_i * x_i ∈ ℚ[x_0, ..., x_{n-1}]`. -/
def rurLinearForm {n : Nat} (c : Fin n → Rat) : RurMPoly n :=
  rurLinearFormGo c 0 n (Nat.zero_add n)

/-- Evaluate a monomial exponent list `∏_{(i, e) ∈ exps} (x i) ^ e` in `CReal`. -/
def evalExps {n : Nat} : List (Fin n × Nat) → (Fin n → CReal) → CReal
  | [], _ => 1
  | (i, e) :: rest, x => CReal.pow (x i) e * evalExps rest x

/-- Exact real evaluation `P(x) ∈ CReal` of `p : RurMPoly n` at `x : Fin n → CReal`. -/
def mpolyEval {n : Nat} : RurMPoly n → (Fin n → CReal) → CReal
  | [], _ => 0
  | t :: ts, x => CReal.ofRat t.coeff * evalExps t.exps x + mpolyEval ts x

/-- Compose a monomial exponent list with univariate parameterizations `h : Fin n → FmpqPoly`. -/
def composeExps {n : Nat} : List (Fin n × Nat) → (Fin n → FmpqPoly) → FmpqPoly
  | [], _ => qPolyOne
  | (i, e) :: rest, h => qPolyMul (qPolyPow (h i) e) (composeExps rest h)

/-- Substitute univariate parameterizations `x_i := h_i(t)` into `p : RurMPoly n`, yielding
`p(h_0(t), ..., h_{n-1}(t)) ∈ ℚ[t]`. -/
def composePoly {n : Nat} : RurMPoly n → (Fin n → FmpqPoly) → FmpqPoly
  | [], _ => qPolyZero
  | t :: ts, h => qPolyAdd (qPolyScale t.coeff (composeExps t.exps h)) (composePoly ts h)

/-- Compose a univariate polynomial `f ∈ ℚ[t]` with a multivariate polynomial `u ∈ ℚ[x]`,
yielding `f(u(x)) ∈ ℚ[x_0, ..., x_{n-1}]` via Horner's scheme. -/
def composeUni {n : Nat} : FmpqPoly → RurMPoly n → RurMPoly n
  | [], _ => rurZero
  | c :: cs, u => rurAdd (rurConst c) (rurMul u (composeUni cs u))

/-- Embed a univariate polynomial `p ∈ ℚ[t]` into variable `x_i`, yielding `p(x_i)`. -/
def embedVar {n : Nat} (i : Fin n) (p : FmpqPoly) : RurMPoly n :=
  composeUni p (rurVar i)

/-- Total exponent of variable `i` in a sparse exponent list. -/
def expOf {n : Nat} : List (Fin n × Nat) → Fin n → Nat
  | [], _ => 0
  | (j, k) :: rest, i => (if j = i then k else 0) + expOf rest i

/-- Build canonical exponent vector slice `[f idx, ..., f (idx + m - 1)]`. -/
def expVecGo {n : Nat} (f : Fin n → Nat) : (idx m : Nat) → idx + m = n → List Nat
  | _, 0, _ => []
  | idx, m + 1, h => f ⟨idx, by omega⟩ :: expVecGo f (idx + 1) m (by omega)

/-- Canonical length-`n` exponent vector `[e_0, ..., e_{n-1}]` of a sparse exponent list. -/
def expVec {n : Nat} (exps : List (Fin n × Nat)) : List Nat :=
  expVecGo (expOf exps) 0 n (Nat.zero_add n)

/-- Exact coefficient of monomial `e` in `p : RurMPoly n` (summing like terms). -/
def mpolyCoeff {n : Nat} : RurMPoly n → List Nat → Rat
  | [], _ => 0
  | t :: ts, e => (if expVec t.exps = e then t.coeff else 0) + mpolyCoeff ts e

/-- Purely algebraic equality in `ℚ[x_0, ..., x_{n-1}]`: equal coefficient at every monomial. -/
def PolyEq {n : Nat} (p q : RurMPoly n) : Prop :=
  ∀ e : List Nat, mpolyCoeff p e = mpolyCoeff q e

/-- Finite polynomial linear combination `∑_{(g, f) ∈ pairs} g * f` in `ℚ[x_0, ..., x_{n-1}]`. -/
def rurLinComb {n : Nat} : List (RurMPoly n × RurMPoly n) → RurMPoly n
  | [] => rurZero
  | (g, f) :: rest => rurAdd (rurMul g f) (rurLinComb rest)

/-- Ideal membership `p ∈ ⟨F⟩ ⊆ ℚ[x_0, ..., x_{n-1}]`: finite algebraic linear combination
`p = ∑_k g_k * f_k` with `f_k ∈ F`. -/
def InIdeal {n : Nat} (F : List (RurMPoly n)) (p : RurMPoly n) : Prop :=
  ∃ pairs : List (RurMPoly n × RurMPoly n),
    (∀ gf ∈ pairs, gf.2 ∈ F) ∧
    PolyEq p (rurLinComb pairs)

/-- Real algebraic variety `V_ℝ(F) = {x : Fin n → CReal | ∀ f ∈ F, f(x) = 0}`. -/
def InRealVariety {n : Nat} (F : List (RurMPoly n)) (x : Fin n → CReal) : Prop :=
  ∀ f ∈ F, mpolyEval f x = 0

/-- Semi-algebraic inequality constraint kind matching `FlintIneqKind` in `flint_solve.h`. -/
inductive RurIneqKind where
  | gt
  | ge
  | ne
  deriving DecidableEq, Repr

/-- Exact real satisfaction of an inequality kind `k` by `v : CReal`. -/
def RurIneqKind.holds (k : RurIneqKind) (v : CReal) : Prop :=
  match k with
  | .gt => (0 : CReal) < v
  | .ge => (0 : CReal) ≤ v
  | .ne => v ≠ (0 : CReal)

/-- Ball-enclosure sign certificate sufficient for `RurIneqKind.holds`, matching
`flint_nf_eval_sign` Arb ball certification. -/
def RurIneqKind.holdsOnBall (k : RurIneqKind) (b : RatBall) : Prop :=
  match k with
  | .gt => (0 : Rat) < b.mid - b.rad
  | .ge => (0 : Rat) ≤ b.mid - b.rad
  | .ne => ¬ Ref.inBall 0 b

/-- Semi-algebraic inequality constraint `(poly, kind)` in `ℚ[x_0, ..., x_{n-1}]`. -/
structure RurIneq (n : Nat) where
  poly : RurMPoly n
  kind : RurIneqKind
  deriving DecidableEq

/-- Full real semi-algebraic satisfaction of equations `F` and inequalities `Q` at `x`. -/
def SatisfiesSemiAlg {n : Nat} (F : List (RurMPoly n)) (Q : List (RurIneq n))
    (x : Fin n → CReal) : Prop :=
  InRealVariety F x ∧ ∀ iq ∈ Q, iq.kind.holds (mpolyEval iq.poly x)

/-- Product `∏_{i : Fin n} f i` of natural numbers (`1` for `n = 0`). -/
def finProd : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun j => f j.succ)

end

/-! ## 2. Univariate Polynomial Helpers, IVT Root Bracket, & Finite Real Roots -/

private theorem evalQPolyReal_qPolyOne_loc (x : CReal) :
    evalQPolyReal qPolyOne x = 1 := by
  simp [qPolyOne, evalQPolyReal, evalRealPoly, CReal.ofRat_one, CReal.mul_zero, CReal.add_zero]

public theorem evalQPolyReal_qPolyPow (p : FmpqPoly) (k : Nat) (x : CReal) :
    evalQPolyReal (qPolyPow p k) x = CReal.pow (evalQPolyReal p x) k := by
  induction k with
  | zero => exact evalQPolyReal_qPolyOne_loc x
  | succ m ih =>
    simp only [qPolyPow, CReal.pow]
    rw [evalQPolyReal_mul, ih]

/-- Modular vanishing over `CReal`: if `M ∣ P` in `ℚ[t]` and `M(θ) = 0`, then `P(θ) = 0`. -/
public theorem qPolyDivides_evalReal_eq_zero {M P : FmpqPoly} {θ : CReal}
    (hdiv : qPolyDivides M P) (hM : evalQPolyReal M θ = 0) :
    evalQPolyReal P θ = 0 := by
  obtain ⟨q, hq⟩ := hdiv
  rw [← evalQPolyReal_normalise P θ, hq, evalQPolyReal_mul, hM, CReal.mul_zero]

private theorem qPolyNormalise_getD (p : FmpqPoly) (k : Nat) :
    (qPolyNormalise p).getD k 0 = p.getD k 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons c cs ih =>
    unfold qPolyNormalise
    cases hcs : qPolyNormalise cs with
    | nil =>
      cases k with
      | zero => by_cases hc : c = 0 <;> simp [hc]
      | succ j =>
        have hj : cs.getD j 0 = 0 := by
          have := ih j; rw [hcs] at this; exact this.symm
        by_cases hc : c = 0
        · simp only [hc, ↓reduceIte, List.getD_nil, List.getD_cons_succ]; exact hj.symm
        · simp only [hc, ↓reduceIte, List.getD_cons_succ, List.getD_nil]; exact hj.symm
    | cons d ds =>
      cases k with
      | zero => rfl
      | succ j =>
        have := ih j
        rw [hcs] at this
        exact this

private theorem qPolyNormalise_eq_nil_of_getD_zero (w : FmpqPoly)
    (h : ∀ k : Nat, w.getD k 0 = 0) : qPolyNormalise w = [] := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = 0 := h 0
    have hbs : qPolyNormalise bs = [] := ih fun k => h (k + 1)
    unfold qPolyNormalise
    rw [hbs, hb]
    simp

private theorem qPolyNormalise_eq_of_getD_eq {u v : FmpqPoly}
    (h : ∀ k : Nat, u.getD k 0 = v.getD k 0) :
    qPolyNormalise u = qPolyNormalise v := by
  induction u generalizing v with
  | nil =>
    exact (qPolyNormalise_eq_nil_of_getD_zero v fun k => (h k).symm).symm
  | cons a as ih =>
    cases v with
    | nil =>
      exact qPolyNormalise_eq_nil_of_getD_zero (a :: as) h
    | cons b bs =>
      have hab : a = b := h 0
      have htl : qPolyNormalise as = qPolyNormalise bs := ih (v := bs) (fun k => h (k + 1))
      unfold qPolyNormalise
      rw [hab, htl]

private theorem qPolyAddRaw_getD (a b : FmpqPoly) (k : Nat) :
    (qPolyAddRaw a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
  induction a generalizing b k with
  | nil => simp [qPolyAddRaw, List.getD]; grind
  | cons x xs ih =>
    cases b with
    | nil => simp [qPolyAddRaw, List.getD]; grind
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ j => exact ih ys j

private theorem qPolyMulRaw_getD_norm_right (q b : FmpqPoly) (k : Nat) :
    (qPolyMulRaw q (qPolyNormalise b)).getD k 0 = (qPolyMulRaw q b).getD k 0 := by
  have hmap : ∀ (c : Rat) (p : FmpqPoly) (j : Nat),
      (p.map fun x => c * x).getD j 0 = c * p.getD j 0 := by
    intro c p
    induction p with
    | nil => intro _; simp
    | cons x xs ih =>
      intro j
      cases j with
      | zero => rfl
      | succ m => exact ih m
  induction q generalizing k with
  | nil => rfl
  | cons a as ih =>
    simp only [qPolyMulRaw, qPolyAddRaw_getD, hmap, qPolyNormalise_getD]
    cases k with
    | zero => rfl
    | succ j => simp only [List.getD_cons_succ, ih j]

/-- Zero remainder in `qPolyDivremSpec` yields exact divisibility `qPolyDivides b a`. -/
public theorem qPolyDivides_of_divrem_zero {q a b : FmpqPoly}
    (hdiv : qPolyDivremSpec q [] a b) :
    qPolyDivides b a := by
  refine ⟨q, ?_⟩
  rw [hdiv.2.2.2.2]
  apply qPolyNormalise_eq_of_getD_eq
  intro k
  rw [qPolyAddRaw_getD, qPolyMul, qPolyNormalise_getD, qPolyMulRaw_getD_norm_right]
  simp [List.getD]
  grind

/-- **IVT Bracket Soundness (`IsRurBracket`)**: either a strict rational sign-change interval
`lo < hi ∧ M(lo) * M(hi) < 0` or an exact rational root `lo = hi ∧ M(lo) = 0` certifies an exact
real root `θ : CReal` with `lo ≤ θ ≤ hi` and `evalQPolyReal M θ = 0`. -/
public theorem qPoly_exists_root_of_bracket (M : FmpqPoly) {lo hi : Rat}
    (hBr : IsRurBracket M lo hi) :
    ∃ θ : CReal, CReal.ofRat lo ≤ θ ∧ θ ≤ CReal.ofRat hi ∧ evalQPolyReal M θ = 0 := by
  rcases hBr with ⟨hlt, hprod⟩ | ⟨heq, hzero⟩
  · by_cases hlo : evalQPoly M lo ≤ 0
    · have hhi : 0 ≤ evalQPoly M hi := by
        apply Classical.byContradiction; intro hnot
        have hhi_neg : evalQPoly M hi < 0 := Rat.not_le.mp hnot
        have h1 : 0 ≤ -evalQPoly M lo := by grind
        have h2 : 0 ≤ -evalQPoly M hi := by grind
        have h3 := Rat.mul_nonneg h1 h2
        grind
      exact poly_ivt_exists_root M hlt hlo hhi
    · have hlo_pos : 0 ≤ evalQPoly M lo := Rat.le_of_lt (Rat.not_le.mp hlo)
      have hhi : evalQPoly M hi ≤ 0 := by
        apply Classical.byContradiction; intro hnot
        have hhi_pos : 0 < evalQPoly M hi := Rat.not_le.mp hnot
        have hnn := Rat.mul_nonneg hlo_pos (Rat.le_of_lt hhi_pos)
        grind
      exact poly_ivt_exists_root_rev M hlt hlo_pos hhi
  · refine ⟨CReal.ofRat lo, CReal.le_refl _, ?_, ?_⟩
    · rw [heq]; exact CReal.le_refl _
    · rw [evalQPolyReal_ofRat, hzero]; rfl

private theorem evalRealPoly_exists_nonzero_of_factor {p q : List CReal} {r : CReal}
    (hp : ∃ c ∈ p, c ≠ 0) (hfac : ∀ x : CReal, evalRealPoly p x = (x - r) * evalRealPoly q x) :
    ∃ c ∈ q, c ≠ 0 := by
  apply Classical.byContradiction
  intro hnot
  have hq0 : ∀ c ∈ q, c = 0 := fun c hc => Classical.byContradiction fun hne => hnot ⟨c, hc, hne⟩
  have hqeval : ∀ x : CReal, evalRealPoly q x = 0 := by
    intro x
    clear hfac hp hnot
    induction q with
    | nil => rfl
    | cons a as ih =>
      simp only [evalRealPoly, hq0 a (List.Mem.head _),
        ih (fun c hc => hq0 c (List.Mem.tail _ hc)), CReal.mul_zero, CReal.add_zero]
  have hpeval : ∀ x : CReal, evalRealPoly p x = 0 := fun x => by
    rw [hfac x, hqeval x, CReal.mul_zero]
  let pts := polyMapRange p.length fun j => CReal.ofRat ((j + 1 : Nat) : Rat)
  have hpts_len : pts.length = p.length := by
    have haux : ∀ (s m : Nat) (f : Nat → CReal), (polyMapRangeAux f s m).length = m := by
      intro s m f
      induction m generalizing s with
      | zero => rfl
      | succ k ih => simp [polyMapRangeAux, ih]
    exact haux 0 p.length _
  have hnd : PairwiseNe pts := by
    have hget : ∀ (s m idx : Nat) (f : Nat → CReal)
        (h : idx < (polyMapRangeAux f s m).length),
        (polyMapRangeAux f s m)[idx] = f (s + idx) := by
      intro s m
      induction m generalizing s with
      | zero => intro idx _ h; simp [polyMapRangeAux] at h
      | succ k ih =>
        intro idx f h
        cases idx with
        | zero => simp [polyMapRangeAux]
        | succ j =>
          simp only [polyMapRangeAux, List.getElem_cons_succ]
          rw [ih (s + 1) j f (by simp [polyMapRangeAux] at h; exact h)]
          congr 1; omega
    have hpw : ∀ (xs : List CReal),
        (∀ i j, (hi : i < xs.length) → (hj : j < xs.length) → i < j → xs[i] ≠ xs[j]) →
        PairwiseNe xs := by
      intro xs
      induction xs with
      | nil => intro _; trivial
      | cons x xs ih =>
        intro h
        refine ⟨fun y hy => ?_, ih fun i j hi hj hij =>
          h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact h 0 (j + 1) (by simp) (by simp; omega) (by omega)
    apply hpw
    intro i j hi hj hij
    change (polyMapRangeAux (fun k => CReal.ofRat ((k + 1 : Nat) : Rat)) 0 p.length)[i] ≠
      (polyMapRangeAux (fun k => CReal.ofRat ((k + 1 : Nat) : Rat)) 0 p.length)[j]
    rw [hget 0 p.length i _ hi, hget 0 p.length j _ hj]
    intro hEq
    have hnat := Rat.natCast_inj.mp (CReal.ofRat_inj.mp hEq)
    omega
  have hp0 := evalRealPoly_eq_zero_of_too_many_roots p pts hnd
    (by rw [hpts_len]; exact Nat.le_refl _) (fun r _ => hpeval r)
  obtain ⟨c, hc, hne⟩ := hp
  exact hne (hp0 c hc)

/-- **Finite Real-Root Enumeration for Nonzero Real Polynomials**: any polynomial `p : List CReal`
with at least one nonzero coefficient admits a duplicate-free list `L` of ALL its real roots with
`L.length ≤ p.length - 1`. -/
public theorem evalRealPoly_roots_finite (p : List CReal) (hnz : ∃ c ∈ p, c ≠ 0) :
    ∃ L : List CReal, L.Nodup ∧ L.length ≤ p.length - 1 ∧
      ∀ r : CReal, evalRealPoly p r = 0 ↔ r ∈ L := by
  suffices hmain : ∀ (n : Nat) (p : List CReal), p.length ≤ n → (∃ c ∈ p, c ≠ 0) →
      ∃ L : List CReal, L.Nodup ∧ L.length ≤ p.length - 1 ∧
        ∀ r : CReal, evalRealPoly p r = 0 ↔ r ∈ L from
    hmain p.length p (Nat.le_refl _) hnz
  intro n
  induction n with
  | zero =>
    intro p hlen ⟨c, hc, _⟩
    cases p with
    | nil => cases hc
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro p hlen hne
    by_cases hroot : ∃ r : CReal, evalRealPoly p r = 0
    · obtain ⟨r, hr⟩ := hroot
      have hpne : p ≠ [] := by
        intro h0; subst h0; obtain ⟨_, hc, _⟩ := hne; cases hc
      obtain ⟨q, hqlen, _, hqeval⟩ := evalRealPoly_factor_of_root hpne hr
      have hqnz : ∃ c ∈ q, c ≠ 0 := evalRealPoly_exists_nonzero_of_factor hne hqeval
      have hqpos : 1 ≤ q.length := by
        cases q with
        | nil => obtain ⟨_, hc, _⟩ := hqnz; cases hc
        | cons _ _ => simp
      obtain ⟨Lq, hLqNd, hLqLen, hLqMem⟩ := ih q (by omega) hqnz
      by_cases hmem : r ∈ Lq
      · refine ⟨Lq, hLqNd, by omega, fun x => ?_⟩
        rw [hqeval x, CReal.mul_eq_zero_iff, CReal.sub_eq_zero_iff, hLqMem x]
        exact ⟨fun h => h.elim (fun hx => hx ▸ hmem) id, Or.inr⟩
      · refine ⟨r :: Lq, List.nodup_cons.mpr ⟨hmem, hLqNd⟩, by simp; omega, fun x => ?_⟩
        rw [hqeval x, CReal.mul_eq_zero_iff, CReal.sub_eq_zero_iff, hLqMem x, List.mem_cons]
    · refine ⟨[], by simp [List.Nodup], Nat.zero_le _, fun x => ?_⟩
      simp only [List.not_mem_nil, iff_false]
      exact fun hx => hroot ⟨x, hx⟩

private theorem qPolyNormalise_exists_nonzero {p : FmpqPoly} (h : qPolyNormalise p ≠ []) :
    ∃ c ∈ qPolyNormalise p, c ≠ 0 := by
  have hall : ∀ q : FmpqPoly, (∀ c ∈ qPolyNormalise q, c = 0) → qPolyNormalise q = [] := by
    intro q
    induction q with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro h0
      simp only [qPolyNormalise] at h0 ⊢
      cases hcs : qPolyNormalise cs with
      | nil =>
        rw [hcs] at h0
        by_cases hc : c = 0
        · simp [hc]
        · simp only [hc, ↓reduceIte] at h0
          exact absurd (h0 c (List.Mem.head _)) hc
      | cons d ds =>
        rw [hcs] at h0 ih
        have htail : ∀ a ∈ d :: ds, a = 0 := fun a ha => h0 a (List.Mem.tail _ ha)
        have := ih htail
        simp at this
  apply Classical.byContradiction
  intro hnot
  exact h (hall p fun c hc => Classical.byContradiction fun hne => hnot ⟨c, hc, hne⟩)

/-- **Finite Real-Root Enumeration for Nonzero `FmpqPoly`**: any nonzero `p ∈ ℚ[t]`
(`qPolyNormalise p ≠ []`) admits a duplicate-free list `L` of ALL its real roots with
`L.length ≤ qPolyDeg p`. -/
public theorem evalQPolyReal_roots_finite (p : FmpqPoly) (hnz : qPolyNormalise p ≠ []) :
    ∃ L : List CReal, L.Nodup ∧ L.length ≤ qPolyDeg p ∧
      ∀ r : CReal, evalQPolyReal p r = 0 ↔ r ∈ L := by
  obtain ⟨c, hc, hcne⟩ := qPolyNormalise_exists_nonzero hnz
  have hmap_nz : ∃ r ∈ (qPolyNormalise p).map CReal.ofRat, r ≠ 0 :=
    ⟨CReal.ofRat c, List.mem_map_of_mem hc, fun h0 => hcne (CReal.ofRat_inj.mp h0)⟩
  obtain ⟨L, hNd, hLen, hMem⟩ :=
    evalRealPoly_roots_finite ((qPolyNormalise p).map CReal.ofRat) hmap_nz
  refine ⟨L, hNd, ?_, fun r => ?_⟩
  · simpa [qPolyDeg, List.length_map] using hLen
  · rw [← evalQPolyReal_normalise p r]
    exact hMem r

/-! ## 3. Multivariate Evaluation, Composition, `PolyEq`, & `InIdeal` Theory -/

public theorem mpolyEval_zero {n : Nat} (x : Fin n → CReal) :
    mpolyEval (rurZero (n := n)) x = 0 := rfl

public theorem mpolyEval_const {n : Nat} (c : Rat) (x : Fin n → CReal) :
    mpolyEval (rurConst (n := n) c) x = CReal.ofRat c := by
  simp [rurConst, mpolyEval, evalExps, CReal.mul_one, CReal.add_zero]

public theorem mpolyEval_var {n : Nat} (i : Fin n) (x : Fin n → CReal) :
    mpolyEval (rurVar i) x = x i := by
  simp [rurVar, mpolyEval, evalExps, CReal.pow, CReal.ofRat_one, CReal.one_mul,
    CReal.mul_one, CReal.add_zero]

public theorem mpolyEval_add {n : Nat} (p q : RurMPoly n) (x : Fin n → CReal) :
    mpolyEval (rurAdd p q) x = mpolyEval p x + mpolyEval q x := by
  induction p with
  | nil => simp [rurAdd, mpolyEval, CReal.zero_add]
  | cons t ts ih =>
    simp only [rurAdd, mpolyEval] at ih ⊢
    rw [ih, CReal.add_assoc]

public theorem mpolyEval_neg {n : Nat} (p : RurMPoly n) (x : Fin n → CReal) :
    mpolyEval (rurNeg p) x = -mpolyEval p x := by
  induction p with
  | nil => simp [rurNeg, mpolyEval, CReal.neg_zero]
  | cons t ts ih =>
    simp only [rurNeg, mpolyEval] at ih ⊢
    rw [ih, CReal.ofRat_neg, CReal.neg_mul, CReal.neg_add]

public theorem mpolyEval_sub {n : Nat} (p q : RurMPoly n) (x : Fin n → CReal) :
    mpolyEval (rurSub p q) x = mpolyEval p x - mpolyEval q x := by
  rw [rurSub, mpolyEval_add, mpolyEval_neg, CReal.sub_eq_add_neg]

public theorem mpolyEval_scale {n : Nat} (c : Rat) (p : RurMPoly n) (x : Fin n → CReal) :
    mpolyEval (rurScale c p) x = CReal.ofRat c * mpolyEval p x := by
  induction p with
  | nil => simp [rurScale, mpolyEval, CReal.mul_zero]
  | cons t ts ih =>
    simp only [rurScale, mpolyEval] at ih ⊢
    rw [ih, CReal.ofRat_mul, CReal.mul_add, CReal.mul_assoc]

private theorem evalExps_append {n : Nat} (e1 e2 : List (Fin n × Nat)) (x : Fin n → CReal) :
    evalExps (e1 ++ e2) x = evalExps e1 x * evalExps e2 x := by
  induction e1 with
  | nil => simp [evalExps, CReal.one_mul]
  | cons p ps ih =>
    cases p with
    | mk i e =>
      simp only [List.cons_append, evalExps, ih, CReal.mul_assoc]

private theorem mpolyEval_mulTerm {n : Nat} (ta : RurTerm n) (q : RurMPoly n)
    (x : Fin n → CReal) :
    mpolyEval (rurMulTerm ta q) x = CReal.ofRat ta.coeff * evalExps ta.exps x * mpolyEval q x := by
  induction q with
  | nil => simp [rurMulTerm, mpolyEval, CReal.mul_zero]
  | cons tb tbs ih =>
    simp only [rurMulTerm, mpolyEval, ih, CReal.ofRat_mul, evalExps_append]
    grind

public theorem mpolyEval_mul {n : Nat} (p q : RurMPoly n) (x : Fin n → CReal) :
    mpolyEval (rurMul p q) x = mpolyEval p x * mpolyEval q x := by
  induction p with
  | nil => simp [rurMul, mpolyEval, CReal.zero_mul]
  | cons ta tas ih =>
    simp only [rurMul, mpolyEval_add, mpolyEval_mulTerm, ih, mpolyEval]
    grind

public theorem mpolyEval_pow {n : Nat} (p : RurMPoly n) (k : Nat) (x : Fin n → CReal) :
    mpolyEval (rurPow p k) x = CReal.pow (mpolyEval p x) k := by
  induction k with
  | zero => simp [rurPow, mpolyEval_const, CReal.ofRat_one, CReal.pow]
  | succ m ih =>
    simp only [rurPow, CReal.pow]
    rw [mpolyEval_mul, ih]

/-- Evaluation homomorphism for substituting `x_i := h_i(θ)` into a multivariate polynomial. -/
public theorem evalQPolyReal_composePoly {n : Nat} (p : RurMPoly n)
    (h : Fin n → FmpqPoly) (θ : CReal) :
    evalQPolyReal (composePoly p h) θ = mpolyEval p (fun i => evalQPolyReal (h i) θ) := by
  have hexps : ∀ es : List (Fin n × Nat),
      evalQPolyReal (composeExps es h) θ = evalExps es (fun i => evalQPolyReal (h i) θ) := by
    intro es
    induction es with
    | nil => exact evalQPolyReal_qPolyOne_loc θ
    | cons pe rest ih =>
      cases pe with
      | mk i e =>
        simp only [composeExps, evalExps]
        rw [evalQPolyReal_mul, evalQPolyReal_qPolyPow, ih]
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [composePoly, mpolyEval]
    rw [evalQPolyReal_add, evalQPolyReal_scale, hexps, ih]

/-- Evaluation homomorphism for `composeUni p u` (`p(u(x))`). -/
public theorem mpolyEval_composeUni {n : Nat} (p : FmpqPoly) (u : RurMPoly n)
    (x : Fin n → CReal) :
    mpolyEval (composeUni p u) x = evalQPolyReal p (mpolyEval u x) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [composeUni, evalQPolyReal, evalRealPoly, List.map_cons] at ih ⊢
    rw [mpolyEval_add, mpolyEval_const, mpolyEval_mul, ih]

/-- Evaluation homomorphism for single-variable embedding `embedVar i p` (`p(x_i)`). -/
public theorem mpolyEval_embedVar {n : Nat} (i : Fin n) (p : FmpqPoly) (x : Fin n → CReal) :
    mpolyEval (embedVar i p) x = evalQPolyReal p (x i) := by
  rw [embedVar, mpolyEval_composeUni, mpolyEval_var]

/-! ### Algebraic `PolyEq`, Coefficient Arithmetic, & `mpolyEval` Invariance -/

private theorem expOf_append {n : Nat} (e1 e2 : List (Fin n × Nat)) (i : Fin n) :
    expOf (e1 ++ e2) i = expOf e1 i + expOf e2 i := by
  induction e1 with
  | nil => simp [expOf]
  | cons p ps ih =>
    cases p with
    | mk j k =>
      simp only [List.cons_append, expOf, ih]
      omega

private theorem expVecGo_length {n : Nat} (f : Fin n → Nat) :
    ∀ (idx m : Nat) (h : idx + m = n), (expVecGo f idx m h).length = m
  | _, 0, _ => rfl
  | idx, m + 1, h => by
    simp only [expVecGo, List.length_cons, expVecGo_length f (idx + 1) m (by omega)]

private theorem expVec_length {n : Nat} (e : List (Fin n × Nat)) :
    (expVec e).length = n :=
  expVecGo_length (expOf e) 0 n (Nat.zero_add n)

private def expVecAdd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: expVecAdd as bs
  | _, _ => []

private def expVecLe : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && expVecLe as bs
  | _, _ => false

private def expVecSub : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a - b) :: expVecSub as bs
  | _, _ => []

private theorem expVecAdd_comm (a b : List Nat) : expVecAdd a b = expVecAdd b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp [expVecAdd, Nat.add_comm, ih ys]

private theorem expVecAdd_eq_iff {a b e : List Nat} (hab : a.length = b.length) :
    expVecAdd a b = e ↔ expVecLe a e = true ∧ b = expVecSub e a := by
  induction a generalizing b e with
  | nil =>
    cases b with
    | nil =>
      cases e with
      | nil => simp [expVecAdd, expVecLe, expVecSub]
      | cons _ _ => simp [expVecAdd, expVecLe]
    | cons _ _ => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hab
      cases e with
      | nil => simp [expVecAdd, expVecLe]
      | cons z zs =>
        simp only [expVecAdd, expVecLe, expVecSub, List.cons.injEq, Bool.and_eq_true,
          decide_eq_true_eq]
        rw [ih hab]
        constructor
        · rintro ⟨hxy, hle, hys⟩
          exact ⟨⟨by omega, hle⟩, by omega, hys⟩
        · rintro ⟨⟨hxz, hle⟩, hy, hys⟩
          exact ⟨by omega, hle, hys⟩

private theorem expVecGo_add {n : Nat} (f g : Fin n → Nat) :
    ∀ (idx m : Nat) (h : idx + m = n),
      expVecGo (fun i => f i + g i) idx m h =
        expVecAdd (expVecGo f idx m h) (expVecGo g idx m h)
  | _, 0, _ => rfl
  | idx, m + 1, h => by
    simp only [expVecGo, expVecAdd, expVecGo_add f g (idx + 1) m (by omega)]

private theorem expVec_append {n : Nat} (e1 e2 : List (Fin n × Nat)) :
    expVec (e1 ++ e2) = expVecAdd (expVec e1) (expVec e2) := by
  unfold expVec
  rw [show expOf (e1 ++ e2) = fun i => expOf e1 i + expOf e2 i from
    funext (expOf_append e1 e2)]
  exact expVecGo_add (expOf e1) (expOf e2) 0 n (Nat.zero_add n)

private theorem mpolyCoeff_add {n : Nat} (p q : RurMPoly n) (e : List Nat) :
    mpolyCoeff (rurAdd p q) e = mpolyCoeff p e + mpolyCoeff q e := by
  induction p with
  | nil => simp [rurAdd, mpolyCoeff]; grind
  | cons t ts ih =>
    simp only [rurAdd, mpolyCoeff, ih]
    grind

private theorem mpolyCoeff_neg {n : Nat} (p : RurMPoly n) (e : List Nat) :
    mpolyCoeff (rurNeg p) e = -mpolyCoeff p e := by
  induction p with
  | nil => simp [rurNeg, mpolyCoeff]
  | cons t ts ih =>
    simp only [rurNeg, mpolyCoeff, ih]
    split <;> grind

private theorem mpolyCoeff_sub {n : Nat} (p q : RurMPoly n) (e : List Nat) :
    mpolyCoeff (rurSub p q) e = mpolyCoeff p e - mpolyCoeff q e := by
  rw [rurSub, mpolyCoeff_add, mpolyCoeff_neg]; grind

private theorem mpolyCoeff_scale {n : Nat} (c : Rat) (p : RurMPoly n) (e : List Nat) :
    mpolyCoeff (rurScale c p) e = c * mpolyCoeff p e := by
  induction p with
  | nil => simp [rurScale, mpolyCoeff]
  | cons t ts ih =>
    simp only [rurScale, mpolyCoeff, ih]
    split <;> grind

private theorem mpolyCoeff_mulTerm {n : Nat} (ta : RurTerm n) (q : RurMPoly n) (e : List Nat) :
    mpolyCoeff (rurMulTerm ta q) e =
      if expVecLe (expVec ta.exps) e = true then
        ta.coeff * mpolyCoeff q (expVecSub e (expVec ta.exps))
      else 0 := by
  induction q with
  | nil => simp [rurMulTerm, mpolyCoeff]
  | cons tb tbs ih =>
    simp only [rurMulTerm, mpolyCoeff, expVec_append, ih]
    have hiff := expVecAdd_eq_iff (a := expVec ta.exps) (b := expVec tb.exps) (e := e)
      (by rw [expVec_length, expVec_length])
    by_cases hle : expVecLe (expVec ta.exps) e = true
    · by_cases hsub : expVec tb.exps = expVecSub e (expVec ta.exps)
      · have hadd : expVecAdd (expVec ta.exps) (expVec tb.exps) = e := hiff.mpr ⟨hle, hsub⟩
        grind
      · have hadd : expVecAdd (expVec ta.exps) (expVec tb.exps) ≠ e :=
          fun h => hsub (hiff.mp h).2
        grind
    · have hadd : expVecAdd (expVec ta.exps) (expVec tb.exps) ≠ e :=
        fun h => hle (hiff.mp h).1
      grind

public theorem polyEq_refl {n : Nat} (p : RurMPoly n) : PolyEq p p :=
  fun _ => rfl

public theorem polyEq_symm {n : Nat} {p q : RurMPoly n} (h : PolyEq p q) : PolyEq q p :=
  fun e => (h e).symm

public theorem polyEq_trans {n : Nat} {p q r : RurMPoly n}
    (h1 : PolyEq p q) (h2 : PolyEq q r) : PolyEq p r :=
  fun e => (h1 e).trans (h2 e)

public theorem polyEq_add {n : Nat} {p1 p2 q1 q2 : RurMPoly n}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (rurAdd p1 q1) (rurAdd p2 q2) := fun e => by
  rw [mpolyCoeff_add, mpolyCoeff_add, hp e, hq e]

public theorem polyEq_neg {n : Nat} {p q : RurMPoly n} (h : PolyEq p q) :
    PolyEq (rurNeg p) (rurNeg q) := fun e => by
  rw [mpolyCoeff_neg, mpolyCoeff_neg, h e]

public theorem polyEq_sub {n : Nat} {p1 p2 q1 q2 : RurMPoly n}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (rurSub p1 q1) (rurSub p2 q2) :=
  polyEq_add hp (polyEq_neg hq)

public theorem polyEq_scale {n : Nat} (c : Rat) {p q : RurMPoly n} (h : PolyEq p q) :
    PolyEq (rurScale c p) (rurScale c q) := fun e => by
  rw [mpolyCoeff_scale, mpolyCoeff_scale, h e]

public theorem polyEq_mul_right {n : Nat} (p : RurMPoly n) {q1 q2 : RurMPoly n}
    (hq : PolyEq q1 q2) : PolyEq (rurMul p q1) (rurMul p q2) := by
  intro e
  induction p with
  | nil => rfl
  | cons ta tas ih =>
    simp only [rurMul, mpolyCoeff_add, mpolyCoeff_mulTerm, hq _, ih]

private theorem polyEq_mul_zero_right {n : Nat} (p : RurMPoly n) :
    PolyEq (rurMul p rurZero) rurZero := by
  intro e
  induction p with
  | nil => rfl
  | cons ta tas ih =>
    simp only [rurMul, mpolyCoeff_add, mpolyCoeff_mulTerm]
    rw [ih]
    simp only [rurZero, mpolyCoeff]
    split <;> grind

public theorem polyEq_mul_comm {n : Nat} (p q : RurMPoly n) :
    PolyEq (rurMul p q) (rurMul q p) := by
  intro e
  induction p with
  | nil => exact (polyEq_mul_zero_right q e).symm
  | cons ta tas ih =>
    simp only [rurMul, mpolyCoeff_add, ih]
    clear ih
    induction q with
    | nil => simp [rurMulTerm, rurMul, mpolyCoeff]; grind
    | cons tb tbs ihb =>
      simp only [rurMulTerm, rurMul, mpolyCoeff_add, mpolyCoeff] at ihb ⊢
      simp only [expVec_append, expVecAdd_comm (expVec tb.exps) (expVec ta.exps)]
      rw [Rat.mul_comm tb.coeff ta.coeff]
      grind

public theorem polyEq_mul {n : Nat} {p1 p2 q1 q2 : RurMPoly n}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (rurMul p1 q1) (rurMul p2 q2) :=
  polyEq_trans (polyEq_mul_right p1 hq)
    (polyEq_trans (polyEq_mul_comm p1 q2)
      (polyEq_trans (polyEq_mul_right q2 hp) (polyEq_mul_comm q2 p2)))

private theorem polyEq_mul_const_eq_scale {n : Nat} (c : Rat) (p : RurMPoly n) :
    PolyEq (rurMul (rurConst c) p) (rurScale c p) := by
  intro e
  simp only [rurConst, rurMul, mpolyCoeff_add, mpolyCoeff, Rat.add_zero]
  induction p with
  | nil => rfl
  | cons tb tbs ih =>
    simp only [rurMulTerm, rurScale, List.nil_append, mpolyCoeff, ih]

public theorem polyEq_one_mul {n : Nat} (p : RurMPoly n) :
    PolyEq (rurMul (rurConst 1) p) p := by
  intro e
  rw [polyEq_mul_const_eq_scale 1 p e, mpolyCoeff_scale, Rat.one_mul]

private theorem polyEq_mulTerm_add {n : Nat} (ta : RurTerm n) (b c : RurMPoly n) :
    PolyEq (rurMulTerm ta (rurAdd b c)) (rurAdd (rurMulTerm ta b) (rurMulTerm ta c)) := by
  intro e
  rw [mpolyCoeff_add, mpolyCoeff_mulTerm, mpolyCoeff_mulTerm, mpolyCoeff_mulTerm, mpolyCoeff_add]
  split <;> grind

public theorem polyEq_mul_add {n : Nat} (a b c : RurMPoly n) :
    PolyEq (rurMul a (rurAdd b c)) (rurAdd (rurMul a b) (rurMul a c)) := by
  intro e
  induction a with
  | nil => simp [rurMul, rurAdd, mpolyCoeff]
  | cons ta tas ih =>
    simp only [rurMul, mpolyCoeff_add, polyEq_mulTerm_add ta b c e, ih]
    grind

public theorem polyEq_add_mul {n : Nat} (a b c : RurMPoly n) :
    PolyEq (rurMul (rurAdd a b) c) (rurAdd (rurMul a c) (rurMul b c)) := by
  intro e
  induction a with
  | nil => simp [rurAdd, rurMul]
  | cons ta tas ih =>
    simp only [rurAdd, rurMul, mpolyCoeff_add, ih]
    grind

private theorem polyEq_mulTerm_mulTerm {n : Nat} (ta tb : RurTerm n) (c : RurMPoly n) :
    PolyEq (rurMulTerm ⟨ta.coeff * tb.coeff, ta.exps ++ tb.exps⟩ c)
      (rurMulTerm ta (rurMulTerm tb c)) := by
  intro e
  induction c with
  | nil => rfl
  | cons tc tcs ih =>
    simp only [rurMulTerm, mpolyCoeff, ih, Rat.mul_assoc, List.append_assoc]

private theorem polyEq_mulTerm_mul {n : Nat} (ta : RurTerm n) (b c : RurMPoly n) :
    PolyEq (rurMul (rurMulTerm ta b) c) (rurMulTerm ta (rurMul b c)) := by
  intro e
  induction b with
  | nil => simp [rurMulTerm, rurMul, mpolyCoeff]
  | cons tb tbs ih =>
    simp only [rurMulTerm, rurMul, mpolyCoeff_add, polyEq_mulTerm_add ta _ _ e, ih,
      polyEq_mulTerm_mulTerm ta tb c e]

public theorem polyEq_mul_assoc {n : Nat} (a b c : RurMPoly n) :
    PolyEq (rurMul (rurMul a b) c) (rurMul a (rurMul b c)) := by
  intro e
  induction a with
  | nil => rfl
  | cons ta tas ih =>
    simp only [rurMul]
    rw [polyEq_add_mul (rurMulTerm ta b) (rurMul tas b) c e,
      mpolyCoeff_add, mpolyCoeff_add, polyEq_mulTerm_mul ta b c e, ih]

private theorem polyEq_neg_mul {n : Nat} (a b : RurMPoly n) :
    PolyEq (rurMul (rurNeg a) b) (rurNeg (rurMul a b)) := by
  intro e
  induction a with
  | nil => simp [rurNeg, rurMul, mpolyCoeff]
  | cons ta tas ih =>
    simp only [rurNeg, rurMul, mpolyCoeff_add, mpolyCoeff_neg, mpolyCoeff_mulTerm, ih]
    split <;> grind

private theorem polyEq_mul_neg {n : Nat} (a b : RurMPoly n) :
    PolyEq (rurMul a (rurNeg b)) (rurNeg (rurMul a b)) :=
  polyEq_trans (polyEq_mul_comm a (rurNeg b))
    (polyEq_trans (polyEq_neg_mul b a) (polyEq_neg (polyEq_mul_comm b a)))

/-! ### Proof that `PolyEq p q → mpolyEval p x = mpolyEval q x` -/

private def evalExpVecAux {n : Nat} (idx : Nat) : List Nat → (Fin n → CReal) → CReal
  | [], _ => 1
  | e :: es, x =>
    let v := if h : idx < n then CReal.pow (x ⟨idx, h⟩) e else 1
    v * evalExpVecAux (idx + 1) es x

private def evalExpVec {n : Nat} (e : List Nat) (x : Fin n → CReal) : CReal :=
  evalExpVecAux 0 e x

private theorem evalExpVecAux_expVecGo_zero {n : Nat} (x : Fin n → CReal) :
    ∀ (idx m : Nat) (h : idx + m = n),
      evalExpVecAux idx (expVecGo (fun _ => 0) idx m h) x = 1
  | _, 0, _ => rfl
  | idx, m + 1, h => by
    have hlt : idx < n := by omega
    simp only [expVecGo, evalExpVecAux, hlt, ↓reduceDIte, CReal.pow,
      evalExpVecAux_expVecGo_zero x (idx + 1) m (by omega), CReal.one_mul]

private theorem evalExpVecAux_expVecGo_add {n : Nat} (f g : Fin n → Nat) (x : Fin n → CReal) :
    ∀ (idx m : Nat) (h : idx + m = n),
      evalExpVecAux idx (expVecGo (fun i => f i + g i) idx m h) x =
        evalExpVecAux idx (expVecGo f idx m h) x * evalExpVecAux idx (expVecGo g idx m h) x
  | _, 0, _ => by simp [expVecGo, evalExpVecAux, CReal.one_mul]
  | idx, m + 1, h => by
    have hlt : idx < n := by omega
    simp only [expVecGo, evalExpVecAux, hlt, ↓reduceDIte, CReal.pow_add,
      evalExpVecAux_expVecGo_add f g x (idx + 1) m (by omega)]
    grind

private theorem evalExpVecAux_expVecGo_single {n : Nat} (j : Fin n) (k : Nat) (x : Fin n → CReal) :
    ∀ (idx m : Nat) (h : idx + m = n),
      evalExpVecAux idx (expVecGo (fun i => if j = i then k else 0) idx m h) x =
        if idx ≤ j.val then CReal.pow (x j) k else 1
  | idx, 0, h => by
    have hgt : ¬ (idx ≤ j.val) := by have := j.isLt; omega
    simp only [expVecGo, evalExpVecAux, hgt, ↓reduceIte]
  | idx, m + 1, h => by
    have hlt : idx < n := by omega
    simp only [expVecGo, evalExpVecAux, hlt, ↓reduceDIte,
      evalExpVecAux_expVecGo_single j k x (idx + 1) m (by omega)]
    by_cases heq : j = ⟨idx, hlt⟩
    · subst heq
      have hgt : ¬ (idx + 1 ≤ idx) := by omega
      have hle : idx ≤ idx := Nat.le_refl idx
      simp only [↓reduceIte, hgt, hle, CReal.mul_one]
    · have hjne : j.val ≠ idx := fun hv => heq (Fin.ext hv)
      simp only [heq, ↓reduceIte, CReal.pow, CReal.one_mul]
      by_cases hle : idx ≤ j.val
      · have hle1 : idx + 1 ≤ j.val := by omega
        simp only [hle, hle1, ↓reduceIte]
      · have hle1 : ¬ (idx + 1 ≤ j.val) := by omega
        simp only [hle, hle1, ↓reduceIte]

private theorem evalExps_eq_evalExpVec {n : Nat} (exps : List (Fin n × Nat))
    (x : Fin n → CReal) :
    evalExps exps x = evalExpVec (expVec exps) x := by
  unfold evalExpVec expVec
  induction exps with
  | nil =>
    exact (evalExpVecAux_expVecGo_zero x 0 n (Nat.zero_add n)).symm
  | cons pe rest ih =>
    cases pe with
    | mk j k =>
      simp only [evalExps, ih]
      have hexp : expOf ((j, k) :: rest) = fun i => (if j = i then k else 0) + expOf rest i :=
        funext fun _ => rfl
      rw [hexp, evalExpVecAux_expVecGo_add _ _ x 0 n (Nat.zero_add n),
        evalExpVecAux_expVecGo_single j k x 0 n (Nat.zero_add n)]
      simp only [Nat.zero_le, ↓reduceIte]

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as =>
    let rest := dedupList as
    if a ∈ rest then rest else a :: rest

private theorem dedupList_nodup {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList, List.Nodup]
  | cons a as ih =>
    dsimp only [dedupList]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

private theorem mem_dedupList {α : Type} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l generalizing x with
  | nil => simp [dedupList]
  | cons a as ih =>
    dsimp only [dedupList]
    split
    · rename_i ha
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun hx => hx ▸ (ih (x := a)).mp ha) id⟩
    · simp only [List.mem_cons, ih]

private def sumOverMonomials {n : Nat} (p : RurMPoly n) : List (List Nat) → (Fin n → CReal) → CReal
  | [], _ => 0
  | e :: es, x => CReal.ofRat (mpolyCoeff p e) * evalExpVec e x + sumOverMonomials p es x

private theorem sumOverMonomials_eq_mpolyEval {n : Nat} (p : RurMPoly n) (L : List (List Nat))
    (hnd : L.Nodup) (hsub : ∀ t ∈ p, expVec t.exps ∈ L) (x : Fin n → CReal) :
    sumOverMonomials p L x = mpolyEval p x := by
  induction p with
  | nil =>
    simp only [mpolyEval]
    clear hnd hsub
    induction L with
    | nil => rfl
    | cons e es ih =>
      simp only [sumOverMonomials, mpolyCoeff, CReal.ofRat_zero, CReal.zero_mul, CReal.zero_add]
      exact ih
  | cons t ts ih =>
    have htIn : expVec t.exps ∈ L := hsub t (List.Mem.head _)
    have htsSub : ∀ t' ∈ ts, expVec t'.exps ∈ L := fun t' ht' => hsub t' (List.Mem.tail _ ht')
    rw [mpolyEval, ← ih htsSub, evalExps_eq_evalExpVec]
    clear ih htsSub hsub
    induction L with
    | nil => cases htIn
    | cons e es ihL =>
      rw [List.nodup_cons] at hnd
      simp only [sumOverMonomials, mpolyCoeff]
      by_cases he : expVec t.exps = e
      · subst he
        simp only [↓reduceIte, CReal.ofRat_add, CReal.add_mul]
        have hrest : sumOverMonomials (t :: ts) es x = sumOverMonomials ts es x := by
          have hnot : expVec t.exps ∉ es := hnd.1
          clear ihL hnd htIn
          induction es with
          | nil => rfl
          | cons e' es' ihe =>
            simp only [List.mem_cons, not_or] at hnot
            simp only [sumOverMonomials, mpolyCoeff, hnot.1, ↓reduceIte, Rat.zero_add, ihe hnot.2]
        rw [hrest]; grind
      · simp only [he, ↓reduceIte, Rat.zero_add]
        have htIn' : expVec t.exps ∈ es := by
          rcases List.mem_cons.mp htIn with h | h
          · exact absurd h he
          · exact h
        rw [ihL hnd.2 htIn']; grind

/-- **Algebraic-to-Analytic Invariance**: algebraically equal polynomials (`PolyEq p q`) have
identical evaluations at every point `x : Fin n → CReal`. -/
public theorem mpolyEval_eq_of_polyEq {n : Nat} {p q : RurMPoly n}
    (heq : PolyEq p q) (x : Fin n → CReal) :
    mpolyEval p x = mpolyEval q x := by
  let L := dedupList ((p ++ q).map fun t => expVec t.exps)
  have hnd : L.Nodup := dedupList_nodup _
  have hp : ∀ t ∈ p, expVec t.exps ∈ L := fun t ht =>
    mem_dedupList.mpr (List.mem_map_of_mem (List.mem_append_left q ht))
  have hq : ∀ t ∈ q, expVec t.exps ∈ L := fun t ht =>
    mem_dedupList.mpr (List.mem_map_of_mem (List.mem_append_right p ht))
  rw [← sumOverMonomials_eq_mpolyEval p L hnd hp x,
      ← sumOverMonomials_eq_mpolyEval q L hnd hq x]
  clear hnd hp hq
  induction L with
  | nil => rfl
  | cons e es ih => simp only [sumOverMonomials, heq e, ih]

/-! ### Ideal Closure & Zero-Vanishing Soundness -/

public theorem inIdeal_zero {n : Nat} (F : List (RurMPoly n)) :
    InIdeal F rurZero :=
  ⟨[], fun _ h => absurd h (List.not_mem_nil), polyEq_refl _⟩

public theorem inIdeal_mem {n : Nat} {F : List (RurMPoly n)} {f : RurMPoly n} (hf : f ∈ F) :
    InIdeal F f :=
  ⟨[(rurConst 1, f)],
    fun gf hgf => by
      simp only [List.mem_singleton] at hgf
      rw [hgf]; exact hf,
    fun e => by
      simp only [rurLinComb, rurZero]
      rw [mpolyCoeff_add, show mpolyCoeff ([] : RurMPoly n) e = 0 from rfl, Rat.add_zero]
      exact (polyEq_one_mul f e).symm⟩

public theorem inIdeal_of_polyEq {n : Nat} {F : List (RurMPoly n)} {p q : RurMPoly n}
    (heq : PolyEq p q) (hp : InIdeal F p) : InIdeal F q := by
  obtain ⟨pairs, hmem, hpEq⟩ := hp
  exact ⟨pairs, hmem, polyEq_trans (polyEq_symm heq) hpEq⟩

private theorem polyEq_rurLinComb_append {n : Nat}
    (ps qs : List (RurMPoly n × RurMPoly n)) :
    PolyEq (rurLinComb (ps ++ qs)) (rurAdd (rurLinComb ps) (rurLinComb qs)) := by
  intro e
  induction ps with
  | nil => simp [rurLinComb, rurAdd, rurZero]
  | cons gf rest ih =>
    cases gf with
    | mk g f =>
      simp only [List.cons_append, rurLinComb, mpolyCoeff_add, ih]
      grind

public theorem inIdeal_add {n : Nat} {F : List (RurMPoly n)} {p q : RurMPoly n}
    (hp : InIdeal F p) (hq : InIdeal F q) : InIdeal F (rurAdd p q) := by
  obtain ⟨ps, hps, hpEq⟩ := hp
  obtain ⟨qs, hqs, hqEq⟩ := hq
  refine ⟨ps ++ qs, fun gf hgf => ?_, ?_⟩
  · rcases List.mem_append.mp hgf with h | h
    · exact hps gf h
    · exact hqs gf h
  · exact polyEq_trans (polyEq_add hpEq hqEq) (polyEq_symm (polyEq_rurLinComb_append ps qs))

private theorem polyEq_rurLinComb_neg {n : Nat}
    (ps : List (RurMPoly n × RurMPoly n)) :
    PolyEq (rurLinComb (ps.map fun gf => (rurNeg gf.1, gf.2))) (rurNeg (rurLinComb ps)) := by
  intro e
  induction ps with
  | nil => simp [rurLinComb, rurNeg, rurZero, mpolyCoeff]
  | cons gf rest ih =>
    cases gf with
    | mk g f =>
      simp only [List.map_cons, rurLinComb, mpolyCoeff_add, mpolyCoeff_neg, ih,
        polyEq_neg_mul g f e]
      grind

public theorem inIdeal_neg {n : Nat} {F : List (RurMPoly n)} {p : RurMPoly n}
    (hp : InIdeal F p) : InIdeal F (rurNeg p) := by
  obtain ⟨ps, hps, hpEq⟩ := hp
  refine ⟨ps.map fun gf => (rurNeg gf.1, gf.2), ?_, ?_⟩
  · intro gf hgf
    obtain ⟨gf0, hgf0, rfl⟩ := List.mem_map.mp hgf
    exact hps gf0 hgf0
  · exact polyEq_trans (polyEq_neg hpEq) (polyEq_symm (polyEq_rurLinComb_neg ps))

public theorem inIdeal_sub {n : Nat} {F : List (RurMPoly n)} {p q : RurMPoly n}
    (hp : InIdeal F p) (hq : InIdeal F q) : InIdeal F (rurSub p q) :=
  inIdeal_add hp (inIdeal_neg hq)

private theorem polyEq_rurLinComb_mul_left {n : Nat} (c : RurMPoly n)
    (ps : List (RurMPoly n × RurMPoly n)) :
    PolyEq (rurLinComb (ps.map fun gf => (rurMul c gf.1, gf.2))) (rurMul c (rurLinComb ps)) := by
  intro e
  induction ps with
  | nil => exact (polyEq_mul_zero_right c e).symm
  | cons gf rest ih =>
    cases gf with
    | mk g f =>
      simp only [List.map_cons, rurLinComb]
      rw [mpolyCoeff_add, ih, polyEq_mul_add c (rurMul g f) (rurLinComb rest) e,
        mpolyCoeff_add, polyEq_mul_assoc c g f e]

public theorem inIdeal_mul_left {n : Nat} {F : List (RurMPoly n)} (c : RurMPoly n) {p : RurMPoly n}
    (hp : InIdeal F p) : InIdeal F (rurMul c p) := by
  obtain ⟨ps, hps, hpEq⟩ := hp
  refine ⟨ps.map fun gf => (rurMul c gf.1, gf.2), ?_, ?_⟩
  · intro gf hgf
    obtain ⟨gf0, hgf0, rfl⟩ := List.mem_map.mp hgf
    exact hps gf0 hgf0
  · exact polyEq_trans (polyEq_mul_right c hpEq) (polyEq_symm (polyEq_rurLinComb_mul_left c ps))

private theorem mpolyEval_rurLinComb_eq_zero {n : Nat} {F : List (RurMPoly n)}
    {x : Fin n → CReal} (hV : InRealVariety F x)
    (pairs : List (RurMPoly n × RurMPoly n)) (hmem : ∀ gf ∈ pairs, gf.2 ∈ F) :
    mpolyEval (rurLinComb pairs) x = 0 := by
  induction pairs with
  | nil => rfl
  | cons gf rest ih =>
    cases gf with
    | mk g f =>
      simp only [rurLinComb]
      rw [mpolyEval_add, mpolyEval_mul, hV f (hmem (g, f) (List.Mem.head _)),
        CReal.mul_zero, ih (fun p hp => hmem p (List.Mem.tail _ hp)), CReal.add_zero]

/-- **Ideal Zero-Vanishing Soundness over `CReal`**: every polynomial in `⟨F⟩` vanishes at every
real common zero `x ∈ V_ℝ(F)`. -/
public theorem mpolyEval_eq_zero_of_inIdeal {n : Nat} {F : List (RurMPoly n)} {p : RurMPoly n}
    {x : Fin n → CReal} (hV : InRealVariety F x) (hMem : InIdeal F p) :
    mpolyEval p x = 0 := by
  obtain ⟨pairs, hmem, heq⟩ := hMem
  rw [mpolyEval_eq_of_polyEq heq x]
  exact mpolyEval_rurLinComb_eq_zero hV pairs hmem

/-! ### Algebraic Homomorphisms for `composeUni` (Used in Rouillier Bézout Reduction) -/

private theorem polyEq_zero_const {n : Nat} :
    PolyEq (rurConst (n := n) 0) rurZero := by
  intro e
  simp only [rurConst, rurZero, mpolyCoeff]
  split <;> grind

private theorem polyEq_composeUni_normalise {n : Nat} (p : FmpqPoly) (u : RurMPoly n) :
    PolyEq (composeUni (qPolyNormalise p) u) (composeUni p u) := by
  induction p with
  | nil => exact polyEq_refl _
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hcs : qPolyNormalise cs with
    | nil =>
      rw [hcs] at ih
      have h0 : PolyEq (composeUni cs u) rurZero := polyEq_symm ih
      have hmul0 : PolyEq (rurMul u (composeUni cs u)) rurZero :=
        polyEq_trans (polyEq_mul_right u h0) (polyEq_mul_zero_right u)
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte, composeUni]
        intro e
        rw [mpolyCoeff_add, polyEq_zero_const e, hmul0 e]
        simp only [rurZero, mpolyCoeff]
        grind
      · simp only [hc, ↓reduceIte, composeUni]
        intro e
        rw [mpolyCoeff_add, mpolyCoeff_add, polyEq_mul_zero_right u e, hmul0 e]
    | cons d ds =>
      rw [hcs] at ih
      simp only [composeUni]
      exact polyEq_add (polyEq_refl _) (polyEq_mul_right u ih)

private theorem polyEq_composeUni_addRaw {n : Nat} (a b : FmpqPoly) (u : RurMPoly n) :
    PolyEq (composeUni (qPolyAddRaw a b) u) (rurAdd (composeUni a u) (composeUni b u)) := by
  induction a generalizing b with
  | nil =>
    intro e
    simp [qPolyAddRaw, composeUni, rurAdd, rurZero]
  | cons c cs ih =>
    cases b with
    | nil =>
      intro e
      simp only [qPolyAddRaw, composeUni, rurZero, mpolyCoeff_add, mpolyCoeff]
      grind
    | cons d ds =>
      intro e
      simp only [qPolyAddRaw, composeUni]
      rw [mpolyCoeff_add, mpolyCoeff_add, mpolyCoeff_add, mpolyCoeff_add]
      rw [polyEq_mul_right u (ih ds) e, polyEq_mul_add u (composeUni cs u) (composeUni ds u) e,
        mpolyCoeff_add]
      have hconst : mpolyCoeff (rurConst (n := n) (c + d)) e =
          mpolyCoeff (rurConst (n := n) c) e + mpolyCoeff (rurConst (n := n) d) e := by
        simp only [rurConst, mpolyCoeff]
        split <;> grind
      rw [hconst]
      grind

public theorem polyEq_composeUni_add {n : Nat} (a b : FmpqPoly) (u : RurMPoly n) :
    PolyEq (composeUni (qPolyAdd a b) u) (rurAdd (composeUni a u) (composeUni b u)) :=
  polyEq_trans (polyEq_composeUni_normalise _ u) (polyEq_composeUni_addRaw a b u)

private theorem polyEq_composeUni_mapScale {n : Nat} (c : Rat) (p : FmpqPoly) (u : RurMPoly n) :
    PolyEq (composeUni (p.map fun y => c * y) u) (rurMul (rurConst c) (composeUni p u)) := by
  induction p with
  | nil => exact polyEq_symm (polyEq_mul_zero_right (rurConst c))
  | cons a as ih =>
    intro e
    simp only [List.map_cons, composeUni]
    rw [mpolyCoeff_add, polyEq_mul_right u ih e, polyEq_mul_const_eq_scale c _ e,
      mpolyCoeff_scale, mpolyCoeff_add]
    have hca : mpolyCoeff (rurConst (n := n) (c * a)) e =
        c * mpolyCoeff (rurConst (n := n) a) e := by
      simp only [rurConst, mpolyCoeff]
      split <;> grind
    have hcomm : PolyEq (rurMul u (rurMul (rurConst c) (composeUni as u)))
        (rurMul (rurConst c) (rurMul u (composeUni as u))) :=
      polyEq_trans (polyEq_symm (polyEq_mul_assoc u (rurConst c) (composeUni as u)))
        (polyEq_trans (polyEq_mul (polyEq_mul_comm u (rurConst c)) (polyEq_refl _))
          (polyEq_mul_assoc (rurConst c) u (composeUni as u)))
    rw [hca, hcomm e, polyEq_mul_const_eq_scale c _ e, mpolyCoeff_scale]
    grind

public theorem polyEq_composeUni_mul {n : Nat} (a b : FmpqPoly) (u : RurMPoly n) :
    PolyEq (composeUni (qPolyMul a b) u) (rurMul (composeUni a u) (composeUni b u)) := by
  refine polyEq_trans (polyEq_composeUni_normalise _ u) ?_
  induction a with
  | nil =>
    intro e
    simp [qPolyMulRaw, composeUni, rurMul, rurZero]
  | cons c cs ih =>
    simp only [qPolyMulRaw, composeUni]
    refine polyEq_trans (polyEq_composeUni_addRaw _ _ u) ?_
    have hshift : PolyEq (composeUni (0 :: qPolyMulRaw cs b) u)
        (rurMul u (composeUni (qPolyMulRaw cs b) u)) := by
      intro e
      simp only [composeUni, mpolyCoeff_add, polyEq_zero_const e, rurZero, mpolyCoeff]
      grind
    refine polyEq_trans (polyEq_add (polyEq_composeUni_mapScale c b u)
      (polyEq_trans hshift (polyEq_mul_right u ih))) ?_
    have hassoc := polyEq_symm (polyEq_mul_assoc u (composeUni cs u) (composeUni b u))
    exact polyEq_trans (polyEq_add (polyEq_refl _) hassoc)
      (polyEq_symm (polyEq_add_mul (rurConst c) (rurMul u (composeUni cs u)) (composeUni b u)))

public theorem polyEq_composeUni_one {n : Nat} (u : RurMPoly n) :
    PolyEq (composeUni qPolyOne u) (rurConst 1) := by
  intro e
  simp only [qPolyOne, composeUni, mpolyCoeff_add]
  rw [polyEq_mul_zero_right u e]
  simp only [rurZero, mpolyCoeff]
  grind

/-! ## 4. Main Theorem 1: `rur_check_root_sound` (+ Modular & Arb-Ball Variants) -/

/-- Modular inequality reduction over `CReal`: if `r` is the Euclidean remainder of
`composePoly Qm h` modulo `M` and `M(θ) = 0`, then `Qm(h(θ))` satisfies `kind` iff `r(θ)` does. -/
public theorem rur_ineq_of_rem_sign {n : Nat} (Qm : RurMPoly n) (kind : RurIneqKind)
    (M : FmpqPoly) (h : Fin n → FmpqPoly) (q r : FmpqPoly) (θ : CReal)
    (hdiv : qPolyDivremSpec q r (composePoly Qm h) M)
    (hM : evalQPolyReal M θ = 0) :
    kind.holds (evalQPolyReal r θ) ↔
      kind.holds (mpolyEval Qm (fun i => evalQPolyReal (h i) θ)) := by
  rw [← evalQPolyReal_composePoly Qm h θ, qPolyDivrem_evalReal_eq hdiv hM]

/-- Ball-enclosure sign soundness: if `v ∈ b` and `k.holdsOnBall b`, then `k.holds v`. -/
public theorem rur_ineq_of_ball {k : RurIneqKind} {v : CReal} {b : RatBall}
    (hv : CReal.inBall v b) (hb : k.holdsOnBall b) : k.holds v := by
  cases k with
  | gt =>
    have hlt : (0 : CReal) < CReal.ofRat (b.mid - b.rad) := (CReal.ofRat_lt_iff 0 _).mpr hb
    have hle : CReal.ofRat (b.mid - b.rad) ≤ v := hv.1
    exact ⟨CReal.le_trans hlt.1 hle, fun h0 => hlt.2 (CReal.le_antisymm hlt.1 (h0 ▸ hle))⟩
  | ge =>
    have hle0 : (0 : CReal) ≤ CReal.ofRat (b.mid - b.rad) := (CReal.ofRat_le_iff 0 _).mpr hb
    exact CReal.le_trans hle0 hv.1
  | ne =>
    exact CReal.inBall_not_zero hv hb

/-- **Main Theorem 1 — RUR Root-Certificate Soundness (`rur_check_root_sound`)**:
Matches `flint_solve_check_rur_cert` in `flint_solve.h`. Given:
1. IVT root bracket `IsRurBracket M lo hi` (`lo < hi ∧ M(lo) * M(hi) < 0` or
   `lo = hi ∧ M(lo) = 0`),
2. Modular equation witness: `M ∣ composePoly Fj h` in `ℚ[t]` for every `Fj ∈ F`,
3. Inequality sign filter: every `(Qm, kind) ∈ Q` satisfies `kind` on `composePoly Qm h` at
   roots of `M` in `[lo, hi]`,

there exists an exact real root `θ : CReal` with `lo ≤ θ ≤ hi` and `M(θ) = 0` whose coordinate
parameterization `x_i := evalQPolyReal (h i) θ` satisfies EVERY equation in `F` and EVERY
inequality in `Q`. -/
public theorem rur_check_root_sound {n : Nat}
    (F : List (RurMPoly n)) (Q : List (RurIneq n))
    (M : FmpqPoly) (h : Fin n → FmpqPoly) (lo hi : Rat)
    (hBracket : IsRurBracket M lo hi)
    (hEqs : ∀ Fj ∈ F, qPolyDivides M (composePoly Fj h))
    (hIneqs : ∀ iq ∈ Q, ∀ θ : CReal,
      CReal.ofRat lo ≤ θ → θ ≤ CReal.ofRat hi → evalQPolyReal M θ = 0 →
      iq.kind.holds (evalQPolyReal (composePoly iq.poly h) θ)) :
    ∃ θ : CReal,
      CReal.ofRat lo ≤ θ ∧ θ ≤ CReal.ofRat hi ∧
      evalQPolyReal M θ = 0 ∧
      SatisfiesSemiAlg F Q (fun i => evalQPolyReal (h i) θ) := by
  obtain ⟨θ, hlo, hhi, hM⟩ := qPoly_exists_root_of_bracket M hBracket
  refine ⟨θ, hlo, hhi, hM, ?_, ?_⟩
  · intro Fj hFj
    rw [← evalQPolyReal_composePoly Fj h θ]
    exact qPolyDivides_evalReal_eq_zero (hEqs Fj hFj) hM
  · intro iq hiq
    rw [← evalQPolyReal_composePoly iq.poly h θ]
    exact hIneqs iq hiq θ hlo hhi hM

/-- **Modular-Remainder RUR Root-Certificate Soundness (`rur_check_root_sound_rem`)**:
Matches `fmpq_poly_rem` checking directly: equations have Euclidean remainder `[]` modulo `M`
and inequalities are sign-certified on their reduced Euclidean remainder `r` modulo `M`. -/
public theorem rur_check_root_sound_rem {n : Nat}
    (F : List (RurMPoly n)) (Q : List (RurIneq n))
    (M : FmpqPoly) (h : Fin n → FmpqPoly) (lo hi : Rat)
    (hBracket : IsRurBracket M lo hi)
    (hEqs : ∀ Fj ∈ F, ∃ q : FmpqPoly, qPolyDivremSpec q [] (composePoly Fj h) M)
    (hIneqs : ∀ iq ∈ Q, ∃ q r : FmpqPoly,
      qPolyDivremSpec q r (composePoly iq.poly h) M ∧
      ∀ θ : CReal, CReal.ofRat lo ≤ θ → θ ≤ CReal.ofRat hi → evalQPolyReal M θ = 0 →
        iq.kind.holds (evalQPolyReal r θ)) :
    ∃ θ : CReal,
      CReal.ofRat lo ≤ θ ∧ θ ≤ CReal.ofRat hi ∧
      evalQPolyReal M θ = 0 ∧
      SatisfiesSemiAlg F Q (fun i => evalQPolyReal (h i) θ) := by
  apply rur_check_root_sound F Q M h lo hi hBracket
  · intro Fj hFj
    obtain ⟨q, hdiv⟩ := hEqs Fj hFj
    exact qPolyDivides_of_divrem_zero hdiv
  · intro iq hiq θ hlo hhi hM
    obtain ⟨q, r, hdiv, hr⟩ := hIneqs iq hiq
    rw [qPolyDivrem_evalReal_eq hdiv hM]
    exact hr θ hlo hhi hM

/-- **Arb-Ball Remainder RUR Root-Certificate Soundness (`rur_check_root_sound_ball`)**:
Directly bridges `flint_nf_eval_sign`'s `RatBall` enclosure of `r(θ)` over `[lo, hi]` into
exact real semi-algebraic satisfaction of `(F, Q)`. -/
public theorem rur_check_root_sound_ball {n : Nat}
    (F : List (RurMPoly n)) (Q : List (RurIneq n))
    (M : FmpqPoly) (h : Fin n → FmpqPoly) (lo hi : Rat)
    (hBracket : IsRurBracket M lo hi)
    (hEqs : ∀ Fj ∈ F, ∃ q : FmpqPoly, qPolyDivremSpec q [] (composePoly Fj h) M)
    (hBalls : ∀ iq ∈ Q, ∃ (q r : FmpqPoly) (b : RatBall),
      qPolyDivremSpec q r (composePoly iq.poly h) M ∧
      iq.kind.holdsOnBall b ∧
      ∀ θ : CReal, CReal.ofRat lo ≤ θ → θ ≤ CReal.ofRat hi →
        CReal.inBall (evalQPolyReal r θ) b) :
    ∃ θ : CReal,
      CReal.ofRat lo ≤ θ ∧ θ ≤ CReal.ofRat hi ∧
      evalQPolyReal M θ = 0 ∧
      SatisfiesSemiAlg F Q (fun i => evalQPolyReal (h i) θ) := by
  apply rur_check_root_sound_rem F Q M h lo hi hBracket hEqs
  intro iq hiq
  obtain ⟨q, r, b, hdiv, hkb, hin⟩ := hBalls iq hiq
  exact ⟨q, r, hdiv, fun θ hlo hhi _ => rur_ineq_of_ball (hin θ hlo hhi) hkb⟩

/-! ## 5. Main Theorem 2: `finiteness_of_univariate_elim` -/

private def finCons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => a
  | ⟨k + 1, h⟩ => f ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem finCons_inj {α : Type} {n : Nat} {a1 a2 : α} {f1 f2 : Fin n → α}
    (h : finCons a1 f1 = finCons a2 f2) : a1 = a2 ∧ f1 = f2 := by
  refine ⟨?_, ?_⟩
  · have := congrFun h 0; exact this
  · funext j; have := congrFun h j.succ; exact this

private theorem finCons_eta {α : Type} {n : Nat} (x : Fin (n + 1) → α) :
    finCons (x 0) (fun j => x j.succ) = x := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k' => rfl

private def finCartesian {α : Type} : ∀ {n : Nat}, (Fin n → List α) → List (Fin n → α)
  | 0, _ => [fun i => i.elim0]
  | _ + 1, Ls =>
    (Ls 0).flatMap fun a =>
      (finCartesian (fun j => Ls j.succ)).map (finCons a)

private theorem finCartesian_length {α : Type} :
    ∀ {n : Nat} (Ls : Fin n → List α),
      (finCartesian Ls).length = finProd (fun i => (Ls i).length)
  | 0, _ => rfl
  | m + 1, Ls => by
    simp only [finCartesian, finProd]
    have hflat : ∀ (xs : List α) (ys : List (Fin m → α)),
        (xs.flatMap fun a => ys.map (finCons a)).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
        rw [Nat.add_mul, Nat.one_mul]
        omega
    rw [hflat (Ls 0) (finCartesian fun j => Ls j.succ), finCartesian_length (fun j => Ls j.succ)]

private theorem mem_finCartesian {α : Type} :
    ∀ {n : Nat} (Ls : Fin n → List α) (x : Fin n → α),
      x ∈ finCartesian Ls ↔ ∀ i : Fin n, x i ∈ Ls i
  | 0, _, x => by
    simp only [finCartesian, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | _ + 1, Ls, x => by
    simp only [finCartesian, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩ i
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => exact ha
      | succ k' =>
        exact (mem_finCartesian (fun j => Ls j.succ) rest).mp hrest ⟨k', Nat.lt_of_succ_lt_succ hk⟩
    · intro hx
      refine ⟨x 0, hx 0, fun j => x j.succ, ?_, finCons_eta x⟩
      exact (mem_finCartesian (fun j => Ls j.succ) (fun j => x j.succ)).mpr fun j => hx j.succ

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp [List.Nodup]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hmem
    exact hnd.1 ((hf b a hfab) ▸ hb)

private theorem nodup_append_of_disjoint {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a as ih =>
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hx.2 fun b hb => hdisj b (List.Mem.tail _ hb)⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hx.1 h
    · exact hdisj a (List.Mem.head _) h

private theorem finCartesian_nodup {α : Type} :
    ∀ {n : Nat} (Ls : Fin n → List α), (∀ i, (Ls i).Nodup) → (finCartesian Ls).Nodup
  | 0, _, _ => by simp [finCartesian, List.Nodup]
  | _ + 1, Ls, hnd => by
    simp only [finCartesian]
    have htail : (finCartesian (fun j => Ls j.succ)).Nodup :=
      finCartesian_nodup (fun j => Ls j.succ) (fun j => hnd j.succ)
    have hhead : (Ls 0).Nodup := hnd 0
    generalize finCartesian (fun j => Ls j.succ) = ys at htail
    generalize Ls 0 = xs at hhead
    induction xs with
    | nil => simp [List.Nodup]
    | cons a as ih =>
      rw [List.nodup_cons] at hhead
      rw [List.flatMap_cons]
      apply nodup_append_of_disjoint
      · exact nodup_map_inj (fun _ _ h => (finCons_inj h).2) htail
      · exact ih hhead.2
      · intro v hv hv'
        obtain ⟨r1, _, rfl⟩ := List.mem_map.mp hv
        obtain ⟨a', ha', hmap⟩ := List.mem_flatMap.mp hv'
        obtain ⟨r2, _, heq⟩ := List.mem_map.mp hmap
        exact hhead.1 ((finCons_inj heq).1 ▸ ha')

private theorem finProd_mono :
    ∀ {n : Nat} {a b : Fin n → Nat}, (∀ i, a i ≤ b i) → finProd a ≤ finProd b
  | 0, _, _, _ => Nat.le_refl 1
  | _ + 1, _, _, h =>
    Nat.mul_le_mul (h 0) (finProd_mono fun j => h j.succ)

/-- **Main Theorem 2 — Zero-Dimensional Finiteness (`finiteness_of_univariate_elim`)**:
If every coordinate `i : Fin n` admits a nonzero univariate eliminant `U_i ∈ ℚ[t]` with
`embedVar i (U_i) ∈ ⟨F⟩`, then the real variety `V_ℝ(F)` is **finite**: there exists a
duplicate-free list `S : List (Fin n → CReal)` of length `≤ ∏_i deg(U_i)` containing every
`x ∈ V_ℝ(F)`. -/
public theorem finiteness_of_univariate_elim {n : Nat}
    (F : List (RurMPoly n)) (U : Fin n → FmpqPoly)
    (hNz : ∀ i : Fin n, qPolyNormalise (U i) ≠ [])
    (hElim : ∀ i : Fin n, InIdeal F (embedVar i (U i))) :
    ∃ S : List (Fin n → CReal),
      S.Nodup ∧
      S.length ≤ finProd (fun i => qPolyDeg (U i)) ∧
      ∀ x : Fin n → CReal, InRealVariety F x → x ∈ S := by
  let Ls : Fin n → List CReal := fun i =>
    Classical.choose (evalQPolyReal_roots_finite (U i) (hNz i))
  have hLs : ∀ i : Fin n, (Ls i).Nodup ∧ (Ls i).length ≤ qPolyDeg (U i) ∧
      ∀ r : CReal, evalQPolyReal (U i) r = 0 ↔ r ∈ Ls i := fun i =>
    Classical.choose_spec (evalQPolyReal_roots_finite (U i) (hNz i))
  refine ⟨finCartesian Ls, finCartesian_nodup Ls (fun i => (hLs i).1), ?_, ?_⟩
  · rw [finCartesian_length]
    exact finProd_mono fun i => (hLs i).2.1
  · intro x hx
    apply (mem_finCartesian Ls x).mpr
    intro i
    have h0 : mpolyEval (embedVar i (U i)) x = 0 :=
      mpolyEval_eq_zero_of_inIdeal hx (hElim i)
    rw [mpolyEval_embedVar] at h0
    exact (hLs i).2.2 (x i) |>.mp h0

private theorem filter_nodup_len {α : Type} (p : α → Bool) {xs : List α} (hnd : xs.Nodup) :
    (xs.filter p).Nodup ∧ (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp [List.Nodup]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hnd', hlen'⟩ := ih hnd.2
    simp only [List.filter_cons]
    split
    · refine ⟨List.nodup_cons.mpr ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, hnd'⟩,
        by simp; omega⟩
    · exact ⟨hnd', by simp; omega⟩

/-- **Exact Filtered Variety List**: under univariate elimination, `V_ℝ(F)` is **exactly**
enumerated by a duplicate-free list `S` with `S.length ≤ ∏_i deg(U_i)`. -/
public theorem exact_real_variety_list_of_univariate_elim {n : Nat}
    (F : List (RurMPoly n)) (U : Fin n → FmpqPoly)
    (hNz : ∀ i : Fin n, qPolyNormalise (U i) ≠ [])
    (hElim : ∀ i : Fin n, InIdeal F (embedVar i (U i))) :
    ∃ S : List (Fin n → CReal),
      S.Nodup ∧
      S.length ≤ finProd (fun i => qPolyDeg (U i)) ∧
      ∀ x : Fin n → CReal, x ∈ S ↔ InRealVariety F x := by
  obtain ⟨S0, hNd0, hLen0, hSub0⟩ := finiteness_of_univariate_elim F U hNz hElim
  letI := Classical.propDecidable
  let S := S0.filter fun x => decide (InRealVariety F x)
  obtain ⟨hNd, hLen⟩ := filter_nodup_len (fun x => decide (InRealVariety F x)) hNd0
  refine ⟨S, hNd, Nat.le_trans hLen hLen0, fun x => ?_⟩
  simp only [S, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hx => ⟨hSub0 x hx, hx⟩⟩

/-- **Exact Filtered Semi-Algebraic Solution List**: under univariate elimination, the real
semi-algebraic solution set `{x | SatisfiesSemiAlg F Q x}` is **exactly** enumerated by a
duplicate-free list `S` with `S.length ≤ ∏_i deg(U_i)`. -/
public theorem exact_semialg_list_of_univariate_elim {n : Nat}
    (F : List (RurMPoly n)) (Q : List (RurIneq n)) (U : Fin n → FmpqPoly)
    (hNz : ∀ i : Fin n, qPolyNormalise (U i) ≠ [])
    (hElim : ∀ i : Fin n, InIdeal F (embedVar i (U i))) :
    ∃ S : List (Fin n → CReal),
      S.Nodup ∧
      S.length ≤ finProd (fun i => qPolyDeg (U i)) ∧
      ∀ x : Fin n → CReal, x ∈ S ↔ SatisfiesSemiAlg F Q x := by
  obtain ⟨S0, hNd0, hLen0, hSub0⟩ := finiteness_of_univariate_elim F U hNz hElim
  letI := Classical.propDecidable
  let S := S0.filter fun x => decide (SatisfiesSemiAlg F Q x)
  obtain ⟨hNd, hLen⟩ := filter_nodup_len (fun x => decide (SatisfiesSemiAlg F Q x)) hNd0
  refine ⟨S, hNd, Nat.le_trans hLen hLen0, fun x => ?_⟩
  simp only [S, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun hx => ⟨hSub0 x hx.1, hx⟩⟩

/-- Existential-hypothesis wrapper for `finiteness_of_univariate_elim`. -/
public theorem finiteness_of_exists_univariate_elim {n : Nat}
    (F : List (RurMPoly n))
    (hElim : ∀ i : Fin n, ∃ u : FmpqPoly, qPolyNormalise u ≠ [] ∧ InIdeal F (embedVar i u)) :
    ∃ S : List (Fin n → CReal), S.Nodup ∧ ∀ x : Fin n → CReal, InRealVariety F x → x ∈ S := by
  let U : Fin n → FmpqPoly := fun i => Classical.choose (hElim i)
  have hU : ∀ i : Fin n, qPolyNormalise (U i) ≠ [] ∧ InIdeal F (embedVar i (U i)) :=
    fun i => Classical.choose_spec (hElim i)
  obtain ⟨S, hNd, _, hSub⟩ :=
    finiteness_of_univariate_elim F U (fun i => (hU i).1) (fun i => (hU i).2)
  exact ⟨S, hNd, hSub⟩

/-! ## 6. Main Theorem 3: `rur_completeness_of_ideal_mem` & Rouillier Trace-RUR Bézout -/

/-- **Main Theorem 3 — RUR Completeness from Ideal Membership (`rur_completeness_of_ideal_mem`)**:
If `f(u(x)) ∈ ⟨F⟩` and `x_i - h_i(u(x)) ∈ ⟨F⟩` for every coordinate `i : Fin n`, then EVERY real
solution `x ∈ V_ℝ(F)` projects to a real root `θ := mpolyEval u x` of `f` (`f(θ) = 0`) and
recovers all coordinates `x_i = h_i(θ)`. -/
public theorem rur_completeness_of_ideal_mem {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f : FmpqPoly) (h : Fin n → FmpqPoly)
    (hMin : InIdeal F (composeUni f u))
    (hParam : ∀ i : Fin n, InIdeal F (rurSub (rurVar i) (composeUni (h i) u))) :
    ∀ x : Fin n → CReal, InRealVariety F x →
      let θ : CReal := mpolyEval u x
      evalQPolyReal f θ = 0 ∧ ∀ i : Fin n, x i = evalQPolyReal (h i) θ := by
  intro x hx
  refine ⟨?_, ?_⟩
  · have h0 := mpolyEval_eq_zero_of_inIdeal hx hMin
    rwa [mpolyEval_composeUni] at h0
  · intro i
    have h0 := mpolyEval_eq_zero_of_inIdeal hx (hParam i)
    rw [mpolyEval_sub, mpolyEval_var, mpolyEval_composeUni] at h0
    exact CReal.sub_eq_zero_iff.mp h0

/-- **Separating-Element Injectivity**: under RUR ideal-membership completeness, `x ↦ mpolyEval u x`
is injective on `V_ℝ(F)`. -/
public theorem rur_separating_injective {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f : FmpqPoly) (h : Fin n → FmpqPoly)
    (hMin : InIdeal F (composeUni f u))
    (hParam : ∀ i : Fin n, InIdeal F (rurSub (rurVar i) (composeUni (h i) u)))
    {x y : Fin n → CReal} (hx : InRealVariety F x) (hy : InRealVariety F y)
    (hu : mpolyEval u x = mpolyEval u y) : x = y := by
  have hcx := rur_completeness_of_ideal_mem F u f h hMin hParam x hx
  have hcy := rur_completeness_of_ideal_mem F u f h hMin hParam y hy
  funext i
  rw [hcx.2 i, hcy.2 i, hu]

/-- **Complete Finite RUR Parametrization**: when `f` is nonzero (`qPolyNormalise f ≠ []`),
every real solution `x ∈ V_ℝ(F)` is parameterized by one of the `≤ deg(f)` real roots of `f`. -/
public theorem rur_complete_finite_parametrization {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f : FmpqPoly) (h : Fin n → FmpqPoly)
    (hNz : qPolyNormalise f ≠ [])
    (hMin : InIdeal F (composeUni f u))
    (hParam : ∀ i : Fin n, InIdeal F (rurSub (rurVar i) (composeUni (h i) u))) :
    ∃ roots : List CReal,
      roots.Nodup ∧
      roots.length ≤ qPolyDeg f ∧
      (∀ θ : CReal, evalQPolyReal f θ = 0 ↔ θ ∈ roots) ∧
      ∀ x : Fin n → CReal, InRealVariety F x →
        ∃ θ ∈ roots, mpolyEval u x = θ ∧ ∀ i : Fin n, x i = evalQPolyReal (h i) θ := by
  obtain ⟨roots, hNd, hLen, hMem⟩ := evalQPolyReal_roots_finite f hNz
  refine ⟨roots, hNd, hLen, hMem, fun x hx => ?_⟩
  obtain ⟨hf0, hcoords⟩ := rur_completeness_of_ideal_mem F u f h hMin hParam x hx
  exact ⟨mpolyEval u x, (hMem _).mp hf0, rfl, hcoords⟩

/-- **Rational-Parameterization RUR Completeness**: if `g_0(u) * x_i - g_i(u) ∈ ⟨F⟩` and
`g_0` does not vanish on real roots of `f`, then every `x ∈ V_ℝ(F)` satisfies
`x_i = g_i(θ) / g_0(θ)` for `θ = u(x)` with `f(θ) = 0`. -/
public theorem rur_completeness_of_rational_param {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f g0 : FmpqPoly) (g : Fin n → FmpqPoly)
    (hMin : InIdeal F (composeUni f u))
    (hParam : ∀ i : Fin n,
      InIdeal F (rurSub (rurMul (composeUni g0 u) (rurVar i)) (composeUni (g i) u)))
    (hNonvan : ∀ θ : CReal, evalQPolyReal f θ = 0 → evalQPolyReal g0 θ ≠ 0) :
    ∀ x : Fin n → CReal, InRealVariety F x →
      let θ : CReal := mpolyEval u x
      evalQPolyReal f θ = 0 ∧
      evalQPolyReal g0 θ ≠ 0 ∧
      ∀ i : Fin n, x i = evalQPolyReal (g i) θ / evalQPolyReal g0 θ := by
  intro x hx
  have hf0 : evalQPolyReal f (mpolyEval u x) = 0 := by
    have h0 := mpolyEval_eq_zero_of_inIdeal hx hMin
    rwa [mpolyEval_composeUni] at h0
  have hg0 : evalQPolyReal g0 (mpolyEval u x) ≠ 0 := hNonvan _ hf0
  refine ⟨hf0, hg0, fun i => ?_⟩
  have h0 := mpolyEval_eq_zero_of_inIdeal hx (hParam i)
  rw [mpolyEval_sub, mpolyEval_mul, mpolyEval_composeUni, mpolyEval_var,
    mpolyEval_composeUni] at h0
  have hmul : evalQPolyReal g0 (mpolyEval u x) * x i = evalQPolyReal (g i) (mpolyEval u x) :=
    CReal.sub_eq_zero_iff.mp h0
  rw [CReal.div_eq_mul_inv, ← hmul, CReal.mul_comm (evalQPolyReal g0 _),
    CReal.mul_assoc, CReal.mul_inv_cancel hg0, CReal.mul_one]

/-- **Algebraic Rouillier Bézout Reduction (`rur_param_inIdeal_of_bezout`)**:
Given Rouillier's trace-RUR ideal relations `f(u) ∈ ⟨F⟩`, `H_1(u) * x_i - H_i(u) ∈ ⟨F⟩`, and a
Bézout identity `s * H_1 + t * f = 1` in `ℚ[t]`, algebraically deduces
`x_i - (s * H_i)(u) ∈ ⟨F⟩` inside `ℚ[x_0, ..., x_{n-1}]`. -/
public theorem rur_param_inIdeal_of_bezout {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f H1 s t : FmpqPoly) (Hi : Fin n → FmpqPoly)
    (hMin : InIdeal F (composeUni f u))
    (hRouillier : ∀ i : Fin n,
      InIdeal F (rurSub (rurMul (composeUni H1 u) (rurVar i)) (composeUni (Hi i) u)))
    (hBezout : qPolyAdd (qPolyMul s H1) (qPolyMul t f) = qPolyOne) :
    ∀ i : Fin n, InIdeal F (rurSub (rurVar i) (composeUni (qPolyMul s (Hi i)) u)) := by
  intro i
  have hTerm1 : InIdeal F
      (rurMul (composeUni s u)
        (rurSub (rurMul (composeUni H1 u) (rurVar i)) (composeUni (Hi i) u))) :=
    inIdeal_mul_left (composeUni s u) (hRouillier i)
  have hTerm2 : InIdeal F
      (rurMul (rurMul (composeUni t u) (rurVar i)) (composeUni f u)) :=
    inIdeal_mul_left (rurMul (composeUni t u) (rurVar i)) hMin
  have hSum := inIdeal_add hTerm1 hTerm2
  apply inIdeal_of_polyEq _ hSum
  intro e
  have hB : PolyEq (rurAdd (rurMul (composeUni s u) (composeUni H1 u))
      (rurMul (composeUni t u) (composeUni f u))) (rurConst 1) := by
    have h1 := polyEq_composeUni_add (qPolyMul s H1) (qPolyMul t f) u
    rw [hBezout] at h1
    exact polyEq_trans
      (polyEq_add (polyEq_symm (polyEq_composeUni_mul s H1 u))
        (polyEq_symm (polyEq_composeUni_mul t f u)))
      (polyEq_trans (polyEq_symm h1) (polyEq_composeUni_one u))
  have hxi : PolyEq (rurMul (rurAdd (rurMul (composeUni s u) (composeUni H1 u))
        (rurMul (composeUni t u) (composeUni f u))) (rurVar i)) (rurVar i) :=
    polyEq_trans (polyEq_mul hB (polyEq_refl _)) (polyEq_one_mul (rurVar i))
  have hmul_sub : ∀ (a b c : RurMPoly n),
      PolyEq (rurMul a (rurSub b c)) (rurSub (rurMul a b) (rurMul a c)) := fun a b c e' => by
    rw [rurSub, polyEq_mul_add a b (rurNeg c) e', mpolyCoeff_add, polyEq_mul_neg a c e',
      rurSub, mpolyCoeff_add]
  have hT2a := polyEq_mul_right (composeUni t u) (polyEq_mul_comm (rurVar i) (composeUni f u))
  have hT2 : PolyEq (rurMul (rurMul (composeUni t u) (rurVar i)) (composeUni f u))
      (rurMul (rurMul (composeUni t u) (composeUni f u)) (rurVar i)) :=
    polyEq_trans (polyEq_mul_assoc (composeUni t u) (rurVar i) (composeUni f u))
      (polyEq_trans hT2a
        (polyEq_symm (polyEq_mul_assoc (composeUni t u) (composeUni f u) (rurVar i))))
  have hT1a : PolyEq (rurMul (composeUni s u) (rurMul (composeUni H1 u) (rurVar i)))
      (rurMul (rurMul (composeUni s u) (composeUni H1 u)) (rurVar i)) :=
    polyEq_symm (polyEq_mul_assoc (composeUni s u) (composeUni H1 u) (rurVar i))
  rw [mpolyCoeff_add, hmul_sub _ _ _ e, mpolyCoeff_sub, hT1a e, hT2 e, mpolyCoeff_sub]
  have hExpand := polyEq_trans (polyEq_symm (polyEq_add_mul
      (rurMul (composeUni s u) (composeUni H1 u))
      (rurMul (composeUni t u) (composeUni f u)) (rurVar i))) hxi e
  rw [mpolyCoeff_add] at hExpand
  rw [polyEq_composeUni_mul s (Hi i) u e]
  grind

/-- **Reduced-Modulo-`f` Rouillier Bézout Reduction**: reducing `s * H_i` modulo `f` via
`qPolyDivremSpec q_i h_i (qPolyMul s (Hi i)) f` preserves `x_i - h_i(u) ∈ ⟨F⟩`. -/
public theorem rur_param_rem_inIdeal_of_bezout {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f H1 s t : FmpqPoly) (Hi q h : Fin n → FmpqPoly)
    (hMin : InIdeal F (composeUni f u))
    (hRouillier : ∀ i : Fin n,
      InIdeal F (rurSub (rurMul (composeUni H1 u) (rurVar i)) (composeUni (Hi i) u)))
    (hBezout : qPolyAdd (qPolyMul s H1) (qPolyMul t f) = qPolyOne)
    (hRem : ∀ i : Fin n, qPolyDivremSpec (q i) (h i) (qPolyMul s (Hi i)) f) :
    ∀ i : Fin n, InIdeal F (rurSub (rurVar i) (composeUni (h i) u)) := by
  intro i
  have hRaw := rur_param_inIdeal_of_bezout F u f H1 s t Hi hMin hRouillier hBezout i
  have hQf : InIdeal F (rurMul (composeUni (q i) u) (composeUni f u)) :=
    inIdeal_mul_left (composeUni (q i) u) hMin
  have hSum := inIdeal_add hRaw hQf
  apply inIdeal_of_polyEq _ hSum
  intro e
  have hdivEq := (hRem i).2.2.2.2
  have hComp : PolyEq (composeUni (qPolyMul s (Hi i)) u)
      (rurAdd (rurMul (composeUni (q i) u) (composeUni f u)) (composeUni (h i) u)) := by
    have h1 := polyEq_symm (polyEq_composeUni_normalise (qPolyMul s (Hi i)) u)
    rw [hdivEq] at h1
    exact polyEq_trans h1
      (polyEq_trans (polyEq_composeUni_add (qPolyMul (q i) (qPolyNormalise f)) (h i) u)
        (polyEq_add (polyEq_trans (polyEq_composeUni_mul (q i) (qPolyNormalise f) u)
          (polyEq_mul_right _ (polyEq_composeUni_normalise f u))) (polyEq_refl _)))
  rw [mpolyCoeff_add, mpolyCoeff_sub, mpolyCoeff_sub, hComp e, mpolyCoeff_add]
  grind

/-- **Rouillier Trace-RUR Completeness Corollary (Bézout form)**: directly combines
`rur_param_inIdeal_of_bezout` and `rur_completeness_of_ideal_mem`. -/
public theorem rur_completeness_of_rouillier_bezout {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f H1 s t : FmpqPoly) (Hi : Fin n → FmpqPoly)
    (hMin : InIdeal F (composeUni f u))
    (hRouillier : ∀ i : Fin n,
      InIdeal F (rurSub (rurMul (composeUni H1 u) (rurVar i)) (composeUni (Hi i) u)))
    (hBezout : qPolyAdd (qPolyMul s H1) (qPolyMul t f) = qPolyOne) :
    ∀ x : Fin n → CReal, InRealVariety F x →
      let θ : CReal := mpolyEval u x
      evalQPolyReal f θ = 0 ∧
      ∀ i : Fin n, x i = evalQPolyReal (qPolyMul s (Hi i)) θ :=
  rur_completeness_of_ideal_mem F u f (fun i => qPolyMul s (Hi i)) hMin
    (rur_param_inIdeal_of_bezout F u f H1 s t Hi hMin hRouillier hBezout)

/-- **Rouillier Trace-RUR Completeness Corollary (`qPolyXgcdSpec` + remainder form)**:
directly consumes FLINT's `qPolyXgcdSpec qPolyOne s t H1 f` and `qPolyDivremSpec` to certify
completeness of the reduced RUR coordinates `h_i = (s * H_i) mod f`. -/
public theorem rur_completeness_of_rouillier_xgcd {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f H1 s t : FmpqPoly) (Hi q h : Fin n → FmpqPoly)
    (hMin : InIdeal F (composeUni f u))
    (hRouillier : ∀ i : Fin n,
      InIdeal F (rurSub (rurMul (composeUni H1 u) (rurVar i)) (composeUni (Hi i) u)))
    (hXgcd : qPolyXgcdSpec qPolyOne s t H1 f)
    (hRem : ∀ i : Fin n, qPolyDivremSpec (q i) (h i) (qPolyMul s (Hi i)) f) :
    ∀ x : Fin n → CReal, InRealVariety F x →
      let θ : CReal := mpolyEval u x
      evalQPolyReal f θ = 0 ∧ ∀ i : Fin n, x i = evalQPolyReal (h i) θ :=
  rur_completeness_of_ideal_mem F u f h hMin
    (rur_param_rem_inIdeal_of_bezout F u f H1 s t Hi q h hMin hRouillier hXgcd.2.2.2 hRem)

/-- **Bidirectional RUR Soundness & Completeness Bijection (`rur_sound_and_complete`)**:
When `(u, f, h)` satisfies both modular soundness (`f ∣ composePoly Fj h`), ideal completeness
(`f(u) ∈ ⟨F⟩`, `x_i - h_i(u) ∈ ⟨F⟩`), and separating consistency (`u(h(t)) ≡ t (mod f)`),
the maps `θ ↦ (fun i => h_i(θ))` and `x ↦ u(x)` form a **bijection** between real roots of `f`
and the real variety `V_ℝ(F)`. -/
public theorem rur_sound_and_complete {n : Nat}
    (F : List (RurMPoly n)) (u : RurMPoly n)
    (f : FmpqPoly) (h : Fin n → FmpqPoly)
    (hSound : ∀ Fj ∈ F, qPolyDivides f (composePoly Fj h))
    (hMin : InIdeal F (composeUni f u))
    (hParam : ∀ i : Fin n, InIdeal F (rurSub (rurVar i) (composeUni (h i) u)))
    (hSep : qPolyDivides f (qPolySub (composePoly u h) [0, 1])) :
    (∀ θ : CReal, evalQPolyReal f θ = 0 →
      InRealVariety F (fun i => evalQPolyReal (h i) θ) ∧
      mpolyEval u (fun i => evalQPolyReal (h i) θ) = θ) ∧
    (∀ x : Fin n → CReal, InRealVariety F x →
      evalQPolyReal f (mpolyEval u x) = 0 ∧
      (fun i => evalQPolyReal (h i) (mpolyEval u x)) = x) := by
  constructor
  · intro θ hθ
    refine ⟨fun Fj hFj => ?_, ?_⟩
    · rw [← evalQPolyReal_composePoly Fj h θ]
      exact qPolyDivides_evalReal_eq_zero (hSound Fj hFj) hθ
    · have h0 := qPolyDivides_evalReal_eq_zero hSep hθ
      rw [evalQPolyReal_sub, evalQPolyReal_composePoly] at h0
      have ht : evalQPolyReal [0, 1] θ = θ := by
        simp [evalQPolyReal, evalRealPoly, CReal.ofRat_zero, CReal.ofRat_one,
          CReal.zero_add, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
      rw [ht] at h0
      exact CReal.sub_eq_zero_iff.mp h0
  · intro x hx
    obtain ⟨hf0, hcoords⟩ := rur_completeness_of_ideal_mem F u f h hMin hParam x hx
    exact ⟨hf0, funext fun i => (hcoords i).symm⟩

/-! ## 7. Non-Vacuity Concrete Witness: Circle-Line Semi-Algebraic Intersection -/

private theorem qPoly_mul_01_one : qPolyMul [0, 1] [1] = [0, 1] := by
  have h10 : (1 : Rat) ≠ 0 := by grind
  have hnorm : qPolyNormalise [0, 1] = [0, 1] := by simp [qPolyNormalise, h10]
  refine Eq.trans
    (qPolyNormalise_eq_of_getD_eq (u := qPolyMulRaw [0, 1] [1]) (v := [0, 1]) ?_) hnorm
  intro k
  cases k with
  | zero => dsimp only [qPolyMulRaw, qPolyAddRaw, List.map, List.getD]; grind
  | succ k1 =>
    cases k1 with
    | zero => dsimp only [qPolyMulRaw, qPolyAddRaw, List.map, List.getD]; grind
    | succ _ => rfl

private theorem qPoly_mul_01_01 : qPolyMul [0, 1] [0, 1] = [0, 0, 1] := by
  have h10 : (1 : Rat) ≠ 0 := by grind
  have hnorm : qPolyNormalise [0, 0, 1] = [0, 0, 1] := by simp [qPolyNormalise, h10]
  rw [qPolyMul, ← hnorm]
  apply qPolyNormalise_eq_of_getD_eq
  intro k
  cases k with
  | zero => dsimp only [qPolyMulRaw, qPolyAddRaw, List.map, List.getD]; grind
  | succ k1 =>
    cases k1 with
    | zero => dsimp only [qPolyMulRaw, qPolyAddRaw, List.map, List.getD]; grind
    | succ k2 =>
      cases k2 with
      | zero => dsimp only [qPolyMulRaw, qPolyAddRaw, List.map, List.getD]; grind
      | succ _ => rfl

private theorem qPoly_getD_eq_of_eq_circle :
    qPolyNormalise (composePoly
      (rurSub (rurAdd (rurPow (rurVar (n := 2) 0) 2) (rurPow (rurVar (n := 2) 1) 2))
        (rurConst 1))
      (fun _ => [0, 1])) = qPolyMul [1] [-1, 0, 2] := by
  apply qPolyNormalise_eq_of_getD_eq
  intro k
  simp only [composePoly, composeExps, rurSub, rurAdd, rurNeg, rurPow, rurMul, rurMulTerm,
    rurConst, rurVar, qPolyPow, qPolyOne, qPolyZero, List.cons_append, List.nil_append,
    qPoly_mul_01_one, qPoly_mul_01_01]
  simp only [qPolyAdd, qPolyScale, qPolyMulRaw, qPolyAddRaw, List.map_cons, List.map_nil]
  cases k with
  | zero =>
    simp only [qPolyAddRaw_getD, qPolyNormalise_getD, List.getD_cons_zero]
    grind
  | succ k1 =>
    cases k1 with
    | zero =>
      simp only [qPolyAddRaw_getD, qPolyNormalise_getD, List.getD_cons_succ, List.getD_cons_zero]
      grind
    | succ k2 =>
      cases k2 with
      | zero =>
        simp only [qPolyAddRaw_getD, qPolyNormalise_getD, List.getD_cons_succ, List.getD_cons_zero]
        grind
      | succ k3 =>
        simp only [qPolyAddRaw_getD, qPolyNormalise_getD, List.getD_cons_succ, List.getD_nil]
        grind

private theorem qPoly_getD_eq_of_eq_line :
    qPolyNormalise (composePoly (rurSub (rurVar (n := 2) 1) (rurVar (n := 2) 0))
      (fun _ => [0, 1])) = qPolyMul [] [-1, 0, 2] := by
  apply qPolyNormalise_eq_of_getD_eq
  intro k
  simp only [composePoly, composeExps, rurSub, rurAdd, rurNeg, rurVar, qPolyPow, qPolyOne,
    qPolyZero, qPoly_mul_01_one]
  simp only [qPolyAdd, qPolyScale, qPolyMulRaw, List.map_cons, List.map_nil]
  cases k with
  | zero =>
    simp only [qPolyAddRaw_getD, qPolyNormalise_getD, List.getD_cons_zero, List.getD_nil]
    grind
  | succ k1 =>
    cases k1 with
    | zero =>
      simp only [qPolyAddRaw_getD, qPolyNormalise_getD, List.getD_cons_succ, List.getD_cons_zero,
        List.getD_nil]
      grind
    | succ k2 =>
      simp only [qPolyAddRaw_getD, qPolyNormalise_getD, List.getD_cons_succ, List.getD_nil]
      grind

/-- Non-vacuity witness on `{x_0^2 + x_1^2 - 1 = 0, x_1 - x_0 = 0, x_0 > 0}` with RUR
`M(t) = 2 t^2 - 1`, `h_0(t) = h_1(t) = t`, and bracket `[1/2, 1]`:
certifies both `rur_check_root_sound` (existence of `(√2/2, √2/2)`) and
`rur_completeness_of_ideal_mem` (every real solution of `F` lies on
`2 x_0^2 - 1 = 0, x_1 = x_0`). -/
public theorem rur_circle_line_example :
    let x0 : RurMPoly 2 := rurVar 0
    let x1 : RurMPoly 2 := rurVar 1
    let fCircle : RurMPoly 2 := rurSub (rurAdd (rurPow x0 2) (rurPow x1 2)) (rurConst 1)
    let fLine : RurMPoly 2 := rurSub x1 x0
    let F : List (RurMPoly 2) := [fCircle, fLine]
    let Q : List (RurIneq 2) := [⟨x0, .gt⟩]
    let M : FmpqPoly := [-1, 0, 2]
    let h : Fin 2 → FmpqPoly := fun _ => [0, 1]
    (∃ θ : CReal, CReal.ofRat (1 / 2) ≤ θ ∧ θ ≤ CReal.ofRat 1 ∧
      evalQPolyReal M θ = 0 ∧ SatisfiesSemiAlg F Q (fun i => evalQPolyReal (h i) θ)) ∧
    (∀ x : Fin 2 → CReal, InRealVariety F x →
      evalQPolyReal M (x 0) = 0 ∧ x 1 = x 0) := by
  intro x0 x1 fCircle fLine F Q M h
  have hBr : IsRurBracket M (1 / 2) 1 := by
    left
    refine ⟨by grind, ?_⟩
    simp only [M, evalQPoly]
    grind
  have hEqs : ∀ Fj ∈ F, qPolyDivides M (composePoly Fj h) := by
    intro Fj hFj
    simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hFj
    rcases hFj with rfl | rfl
    · exact ⟨[1], qPoly_getD_eq_of_eq_circle⟩
    · exact ⟨[], qPoly_getD_eq_of_eq_line⟩
  have hIneqs : ∀ iq ∈ Q, ∀ θ : CReal,
      CReal.ofRat (1 / 2) ≤ θ → θ ≤ CReal.ofRat 1 → evalQPolyReal M θ = 0 →
      iq.kind.holds (evalQPolyReal (composePoly iq.poly h) θ) := by
    intro iq hiq θ hlo _ _
    simp only [Q, List.mem_singleton] at hiq
    subst hiq
    have hcomp : evalQPolyReal (composePoly x0 h) θ = θ := by
      rw [evalQPolyReal_composePoly, mpolyEval_var]
      simp [h, evalQPolyReal, evalRealPoly, CReal.ofRat_zero, CReal.ofRat_one,
        CReal.zero_add, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
    rw [hcomp]
    have hpos : (0 : CReal) < CReal.ofRat (1 / 2) := (CReal.ofRat_lt_iff 0 _).mpr (by grind)
    exact ⟨CReal.le_trans hpos.1 hlo, fun h0 => hpos.2 (CReal.le_antisymm hpos.1 (h0 ▸ hlo))⟩
  have hSound := rur_check_root_sound F Q M h (1 / 2) 1 hBr hEqs hIneqs
  have hMin : InIdeal F (composeUni M x0) := by
    refine ⟨[(rurConst 1, fCircle), (rurNeg (rurAdd x0 x1), fLine)], ?_, ?_⟩
    · intro gf hgf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgf
      rcases hgf with rfl | rfl <;> simp [F]
    · intro e
      have hf00 : ((0 : Fin 2) = ⟨0, by omega⟩) := rfl
      have hf11 : ((1 : Fin 2) = ⟨0 + 1, by omega⟩) := rfl
      simp only [M, x0, x1, fCircle, fLine, composeUni, rurLinComb, rurConst, rurVar, rurAdd,
        rurSub, rurNeg, rurMul, rurMulTerm, rurPow, rurZero, mpolyCoeff, expVec, expVecGo, expOf,
        List.append_nil, List.cons_append, List.nil_append, hf00, hf11, ↓reduceIte]
      grind
  have hParam : ∀ i : Fin 2, InIdeal F (rurSub (rurVar i) (composeUni (h i) x0)) := by
    intro ⟨i, hi⟩
    have hcomp0 : PolyEq (composeUni ([0, 1] : FmpqPoly) x0) x0 := by
      intro e
      have hf00 : ((0 : Fin 2) = ⟨0, by omega⟩) := rfl
      simp only [composeUni, rurAdd, rurConst, rurMul, rurMulTerm, rurZero, x0, rurVar,
        mpolyCoeff, expVec, expVecGo, expOf, List.append_nil, hf00, ↓reduceIte]
      grind
    match i with
    | 0 =>
      apply inIdeal_of_polyEq _ (inIdeal_zero F)
      intro e
      rw [mpolyCoeff_sub, hcomp0 e]
      change (0 : Rat) = mpolyCoeff x0 e - mpolyCoeff x0 e
      grind
    | 1 =>
      apply inIdeal_of_polyEq _ (inIdeal_mem (f := fLine) (by simp [F]))
      intro e
      change mpolyCoeff (rurSub x1 x0) e = mpolyCoeff (rurSub x1 (composeUni [0, 1] x0)) e
      rw [mpolyCoeff_sub, mpolyCoeff_sub, hcomp0 e]
    | _ + 2 => omega
  refine ⟨hSound, fun x hx => ?_⟩
  obtain ⟨hf0, hcoords⟩ := rur_completeness_of_ideal_mem F x0 M h hMin hParam x hx
  rw [mpolyEval_var] at hf0 hcoords
  have h1 := hcoords 1
  have ht : evalQPolyReal [0, 1] (x 0) = x 0 := by
    simp [evalQPolyReal, evalRealPoly, CReal.ofRat_zero, CReal.ofRat_one,
      CReal.zero_add, CReal.mul_zero, CReal.add_zero, CReal.mul_one]
  exact ⟨hf0, by simpa [h, ht] using h1⟩

/-! ## 8. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 evalQPolyReal_qPolyPow
#assert_std3 qPolyDivides_evalReal_eq_zero
#assert_std3 qPolyDivides_of_divrem_zero
#assert_std3 qPoly_exists_root_of_bracket
#assert_std3 evalRealPoly_roots_finite
#assert_std3 evalQPolyReal_roots_finite
#assert_std3 mpolyEval_zero
#assert_std3 mpolyEval_const
#assert_std3 mpolyEval_var
#assert_std3 mpolyEval_add
#assert_std3 mpolyEval_neg
#assert_std3 mpolyEval_sub
#assert_std3 mpolyEval_scale
#assert_std3 mpolyEval_mul
#assert_std3 mpolyEval_pow
#assert_std3 evalQPolyReal_composePoly
#assert_std3 mpolyEval_composeUni
#assert_std3 mpolyEval_embedVar
#assert_std3 polyEq_refl
#assert_std3 polyEq_symm
#assert_std3 polyEq_trans
#assert_std3 polyEq_add
#assert_std3 polyEq_neg
#assert_std3 polyEq_sub
#assert_std3 polyEq_scale
#assert_std3 polyEq_mul_right
#assert_std3 polyEq_mul_comm
#assert_std3 polyEq_mul
#assert_std3 polyEq_one_mul
#assert_std3 polyEq_mul_add
#assert_std3 polyEq_add_mul
#assert_std3 polyEq_mul_assoc
#assert_std3 mpolyEval_eq_of_polyEq
#assert_std3 inIdeal_zero
#assert_std3 inIdeal_mem
#assert_std3 inIdeal_of_polyEq
#assert_std3 inIdeal_add
#assert_std3 inIdeal_neg
#assert_std3 inIdeal_sub
#assert_std3 inIdeal_mul_left
#assert_std3 mpolyEval_eq_zero_of_inIdeal
#assert_std3 polyEq_composeUni_add
#assert_std3 polyEq_composeUni_mul
#assert_std3 polyEq_composeUni_one
#assert_std3 rur_ineq_of_rem_sign
#assert_std3 rur_ineq_of_ball
#assert_std3 rur_check_root_sound
#assert_std3 rur_check_root_sound_rem
#assert_std3 rur_check_root_sound_ball
#assert_std3 finiteness_of_univariate_elim
#assert_std3 exact_real_variety_list_of_univariate_elim
#assert_std3 exact_semialg_list_of_univariate_elim
#assert_std3 finiteness_of_exists_univariate_elim
#assert_std3 rur_completeness_of_ideal_mem
#assert_std3 rur_separating_injective
#assert_std3 rur_complete_finite_parametrization
#assert_std3 rur_completeness_of_rational_param
#assert_std3 rur_param_inIdeal_of_bezout
#assert_std3 rur_param_rem_inIdeal_of_bezout
#assert_std3 rur_completeness_of_rouillier_bezout
#assert_std3 rur_completeness_of_rouillier_xgcd
#assert_std3 rur_sound_and_complete
#assert_std3 rur_circle_line_example

end LeanQbe.T.Examples.Flint.Proofs
