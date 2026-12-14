/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Proofs.ValidRangeBridge
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# General Algebraic Barrier Theory Over `CReal` (`BRep/Query/Proofs/BarrierTheory.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean) algebraic barrier theory for
one-parameter polynomial families `P(p, x) = ∑ a_i(p) x^i ∈ (ℤ[p])[x]`:
1. `ParamPoly := List FmpzPoly`: arithmetic, formal derivative `paramPolyDeriv`,
   leading coefficient `paramPolyLead`, and evaluation homomorphisms (`evalParamPoly`).
2. Exact determinant theory over `CReal` and `FmpzPoly` (`cRealDetFn`, `zPolyMatDetFn`),
   Sylvester matrix `paramSylvesterMat`, exact resultant `paramResultant`, explicit
   Sylvester-Bezout identity (`paramResultant_bezout`), common-root separation
   (`no_common_root_of_resultant_ne_zero`), and discriminant multiplicity avoidance
   (`no_double_root_of_paramDisc_ne_zero`).
3. General Boolean-formula sign invariance on barrier-free closed intervals `[a, b]`
   (`polyBoolFormula_invariant_on_barrier_free`, `barrierOk_of_polyBoolFormula`).
4. Parametric linear families `a(p) * x + b(p) = 0`: unique root existence, cleared
   substitution `substLinearCleared`, side-inequality invariance, and `BarrierOk`.
5. Parametric quadratic families `a(p) * x^2 + b(p) * x + c(p) = 0`: root-count &
   ordering invariance via `a` and `quadDisc`, exact algebraic reduction `quadReduceG`
   & norm `quadSideNorm`, side-inequality sign invariance driven directly by
   `paramResultant`, and unconditional `BarrierOk` lifting.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref

/-! ## 1. `FmpzPoly` Evaluation Helpers & Parametric Polynomials (`ParamPoly`) -/

@[expose] public section

/-- Power `p ^ n` in `ℤ[x]`. -/
def zPolyPow (p : FmpzPoly) : Nat → FmpzPoly
  | 0 => zPolyOne
  | n + 1 => zPolyMul p (zPolyPow p n)

/-- Parametric univariate polynomial `P(p, x) = ∑_{i=0}^d a_i(p) x^i ∈ (ℤ[p])[x]`
in little-endian order with respect to `x`. -/
abbrev ParamPoly := List FmpzPoly

/-- Exact Horner evaluation of `P(p, x)` at parameter `p : CReal` and variable `x : CReal`. -/
def evalParamPoly : ParamPoly → CReal → CReal → CReal
  | [], _, _ => (0 : CReal)
  | a :: as, p, x => Query.Ref.evalZPolyReal a p + x * evalParamPoly as p x

/-- Leading coefficient `a_d(p) ∈ ℤ[p]` of a `ParamPoly` (`[]` if empty). -/
def paramPolyLead (P : ParamPoly) : FmpzPoly :=
  polyLastD P zPolyZero

/-- Strip trailing zero polynomial coefficients from a `ParamPoly`. -/
def paramPolyTrim : ParamPoly → ParamPoly
  | [] => []
  | a :: as =>
    match paramPolyTrim as with
    | [] => if zPolyNormalise a = [] then [] else [zPolyNormalise a]
    | as' => zPolyNormalise a :: as'

/-- Coefficient-wise addition in `(ℤ[p])[x]`. -/
def paramPolyAdd : ParamPoly → ParamPoly → ParamPoly
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => zPolyAdd a b :: paramPolyAdd as bs

/-- Negation `-P(p, x)` in `(ℤ[p])[x]`. -/
def paramPolyNeg (P : ParamPoly) : ParamPoly :=
  P.map zPolyNeg

/-- Subtraction `P(p, x) - Q(p, x)` in `(ℤ[p])[x]`. -/
def paramPolySub (P Q : ParamPoly) : ParamPoly :=
  paramPolyAdd P (paramPolyNeg Q)

/-- Scalar multiplication `c(p) * P(p, x)` in `(ℤ[p])[x]`. -/
def paramPolyScale (c : FmpzPoly) (P : ParamPoly) : ParamPoly :=
  P.map (zPolyMul c)

/-- Schoolbook multiplication `P(p, x) * Q(p, x)` in `(ℤ[p])[x]`. -/
def paramPolyMul : ParamPoly → ParamPoly → ParamPoly
  | [], _ => []
  | a :: as, Q => paramPolyAdd (paramPolyScale a Q) (zPolyZero :: paramPolyMul as Q)

/-- Auxiliary formal `x`-derivative starting at exponent `idx`. -/
def paramPolyDerivAux (idx : Nat) : ParamPoly → ParamPoly
  | [] => []
  | a :: as => zPolyScale (idx : Int) a :: paramPolyDerivAux (idx + 1) as

/-- Formal `x`-derivative `∂_x P(p, x)` in `(ℤ[p])[x]`. -/
def paramPolyDeriv : ParamPoly → ParamPoly
  | [] => []
  | _ :: as => paramPolyDerivAux 1 as

end

public theorem queryEvalZPolyReal_zero (x : CReal) :
    Query.Ref.evalZPolyReal zPolyZero x = (0 : CReal) := rfl

public theorem queryEvalZPolyReal_one (x : CReal) :
    Query.Ref.evalZPolyReal zPolyOne x = (1 : CReal) := by
  simp only [zPolyOne, Query.Ref.evalZPolyReal]
  have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
  rw [h1]; grind

private theorem evalZPolyReal_eq_flint_loc (p : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal p x = Flint.Proofs.evalZPolyReal p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [Query.Ref.evalZPolyReal, Flint.Proofs.evalZPolyReal, evalRealPoly,
      List.map_cons] at ih ⊢
    rw [ih]

private theorem cRealPow_add (x : CReal) (m n : Nat) :
    cRealPow x (m + n) = cRealPow x m * cRealPow x n := by
  induction m with
  | zero => simp [cRealPow, CReal.one_mul]
  | succ k ih => rw [Nat.succ_add, cRealPow, cRealPow, ih, CReal.mul_assoc]

public theorem queryEvalZPolyReal_add (a b : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolyAdd a b) x =
      Query.Ref.evalZPolyReal a x + Query.Ref.evalZPolyReal b x := by
  rw [evalZPolyReal_eq_flint_loc, evalZPolyReal_eq_flint_loc, evalZPolyReal_eq_flint_loc,
    evalZPolyReal_add]

public theorem queryEvalZPolyReal_sub (a b : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolySub a b) x =
      Query.Ref.evalZPolyReal a x - Query.Ref.evalZPolyReal b x := by
  rw [evalZPolyReal_eq_flint_loc, evalZPolyReal_eq_flint_loc, evalZPolyReal_eq_flint_loc,
    evalZPolyReal_sub]

public theorem queryEvalZPolyReal_scale (c : Int) (p : FmpzPoly) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolyScale c p) x =
      CReal.ofRat (c : Rat) * Query.Ref.evalZPolyReal p x := by
  rw [evalZPolyReal_eq_flint_loc, evalZPolyReal_eq_flint_loc, evalZPolyReal_scale]

public theorem queryEvalZPolyReal_pow (p : FmpzPoly) (n : Nat) (x : CReal) :
    Query.Ref.evalZPolyReal (zPolyPow p n) x = cRealPow (Query.Ref.evalZPolyReal p x) n := by
  induction n with
  | zero => exact queryEvalZPolyReal_one x
  | succ k ih =>
    simp only [zPolyPow, cRealPow]
    rw [queryEvalZPolyReal_mul, ih]

private theorem evalParamPoly_eq_evalRealPoly (P : ParamPoly) (p x : CReal) :
    evalParamPoly P p x = evalRealPoly (P.map fun c => Query.Ref.evalZPolyReal c p) x := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    simp only [evalParamPoly, List.map_cons, evalRealPoly, ih]

public theorem evalParamPoly_trim (P : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyTrim P) p x = evalParamPoly P p x := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    simp only [paramPolyTrim]
    cases h : paramPolyTrim as with
    | nil =>
      rw [h] at ih
      have h0 : evalParamPoly as p x = (0 : CReal) := ih.symm
      by_cases ha : zPolyNormalise a = []
      · simp only [ha, ite_true, evalParamPoly]
        have ha0 : Query.Ref.evalZPolyReal a p = (0 : CReal) := by
          rw [← queryEvalZPolyReal_normalise, ha]; rfl
        rw [ha0, h0]; grind
      · simp only [ha, ite_false, evalParamPoly, queryEvalZPolyReal_normalise, h0]
    | cons b bs =>
      rw [h] at ih
      simp only [evalParamPoly, queryEvalZPolyReal_normalise]
      rw [← ih]; rfl

public theorem evalParamPoly_add (P Q : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyAdd P Q) p x = evalParamPoly P p x + evalParamPoly Q p x := by
  induction P generalizing Q with
  | nil => simp [paramPolyAdd, evalParamPoly, CReal.zero_add]
  | cons a as ih =>
    cases Q with
    | nil => simp [paramPolyAdd, evalParamPoly, CReal.add_zero]
    | cons b bs =>
      simp only [paramPolyAdd, evalParamPoly, queryEvalZPolyReal_add, ih bs]
      grind

public theorem evalParamPoly_neg (P : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyNeg P) p x = -evalParamPoly P p x := by
  induction P with
  | nil => simp [paramPolyNeg, evalParamPoly, CReal.neg_zero]
  | cons a as ih =>
    simp only [paramPolyNeg, List.map_cons, evalParamPoly, queryEvalZPolyReal_neg] at ih ⊢
    rw [ih]; grind

public theorem evalParamPoly_sub (P Q : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolySub P Q) p x = evalParamPoly P p x - evalParamPoly Q p x := by
  rw [paramPolySub, evalParamPoly_add, evalParamPoly_neg, CReal.sub_eq_add_neg]

public theorem evalParamPoly_scale (c : FmpzPoly) (P : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyScale c P) p x =
      Query.Ref.evalZPolyReal c p * evalParamPoly P p x := by
  induction P with
  | nil => simp [paramPolyScale, evalParamPoly, CReal.mul_zero]
  | cons a as ih =>
    simp only [paramPolyScale, List.map_cons, evalParamPoly, queryEvalZPolyReal_mul] at ih ⊢
    rw [ih]; grind

public theorem evalParamPoly_mul (P Q : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyMul P Q) p x = evalParamPoly P p x * evalParamPoly Q p x := by
  induction P with
  | nil => simp [paramPolyMul, evalParamPoly, CReal.zero_mul]
  | cons a as ih =>
    simp only [paramPolyMul, evalParamPoly_add, evalParamPoly_scale, evalParamPoly,
      queryEvalZPolyReal_zero, ih]
    grind

private theorem evalParamPoly_derivAux_shift (idx : Nat) (P : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyDerivAux (idx + 1) P) p x =
      evalParamPoly (paramPolyDerivAux idx P) p x + evalParamPoly P p x := by
  induction P generalizing idx with
  | nil => simp [paramPolyDerivAux, evalParamPoly, CReal.add_zero]
  | cons a as ih =>
    simp only [paramPolyDerivAux, evalParamPoly, queryEvalZPolyReal_scale]
    rw [ih (idx + 1)]
    have hcast : CReal.ofRat (((idx + 1 : Nat) : Int) : Rat) =
        CReal.ofRat ((idx : Int) : Rat) + (1 : CReal) := by
      rw [Rat.intCast_natCast, Rat.natCast_add, CReal.ofRat_add]; rfl
    rw [hcast]; grind

private theorem evalParamPoly_deriv_shift (a : FmpzPoly) (as : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyDeriv (a :: as)) p x =
      evalParamPoly as p x + x * evalParamPoly (paramPolyDeriv as) p x := by
  cases as with
  | nil => simp [paramPolyDeriv, paramPolyDerivAux, evalParamPoly, CReal.mul_zero, CReal.add_zero]
  | cons b bs =>
    simp only [paramPolyDeriv, paramPolyDerivAux, evalParamPoly, queryEvalZPolyReal_scale]
    rw [evalParamPoly_derivAux_shift 1 bs p x]
    have h1 : CReal.ofRat (((1 : Nat) : Int) : Rat) = (1 : CReal) := rfl
    rw [h1]; grind

public theorem evalParamPoly_deriv_add (P Q : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyDeriv (paramPolyAdd P Q)) p x =
      evalParamPoly (paramPolyDeriv P) p x + evalParamPoly (paramPolyDeriv Q) p x := by
  induction P generalizing Q with
  | nil => simp [paramPolyAdd, paramPolyDeriv, evalParamPoly, CReal.zero_add]
  | cons a as ih =>
    cases Q with
    | nil => simp [paramPolyAdd, paramPolyDeriv, evalParamPoly, CReal.add_zero]
    | cons b bs =>
      simp only [paramPolyAdd]
      rw [evalParamPoly_deriv_shift, evalParamPoly_deriv_shift, evalParamPoly_deriv_shift,
        evalParamPoly_add, ih bs]
      grind

public theorem evalParamPoly_deriv_scale (c : FmpzPoly) (P : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyDeriv (paramPolyScale c P)) p x =
      Query.Ref.evalZPolyReal c p * evalParamPoly (paramPolyDeriv P) p x := by
  induction P with
  | nil => simp [paramPolyScale, paramPolyDeriv, evalParamPoly, CReal.mul_zero]
  | cons a as ih =>
    simp only [paramPolyScale, List.map_cons]
    rw [evalParamPoly_deriv_shift, evalParamPoly_deriv_shift]
    change evalParamPoly (paramPolyScale c as) p x +
        x * evalParamPoly (paramPolyDeriv (paramPolyScale c as)) p x = _
    rw [evalParamPoly_scale, ih]; grind

/-- Exact Leibniz product rule for the formal derivative `paramPolyDeriv`. -/
public theorem evalParamPoly_deriv_mul (P Q : ParamPoly) (p x : CReal) :
    evalParamPoly (paramPolyDeriv (paramPolyMul P Q)) p x =
      evalParamPoly (paramPolyDeriv P) p x * evalParamPoly Q p x +
      evalParamPoly P p x * evalParamPoly (paramPolyDeriv Q) p x := by
  induction P with
  | nil => simp [paramPolyMul, paramPolyDeriv, evalParamPoly, CReal.zero_mul, CReal.add_zero]
  | cons a as ih =>
    simp only [paramPolyMul]
    rw [evalParamPoly_deriv_add, evalParamPoly_deriv_scale, evalParamPoly_deriv_shift,
      evalParamPoly_deriv_shift, evalParamPoly_mul, ih]
    simp only [evalParamPoly]
    grind

/-! ## 2. Exact Determinants Over `CReal` & `ℤ[p]` + Sylvester-Bezout Resultant Theory -/

@[expose] public section

/-- Finite sum `∑_{k < n} f k` over `CReal`. -/
def cRealSum (f : Nat → CReal) : Nat → CReal
  | 0 => (0 : CReal)
  | n + 1 => cRealSum f n + f n

/-- Finite sum `∑_{k < n} f k` in `ℤ[p]`. -/
def zPolySum (f : Nat → FmpzPoly) : Nat → FmpzPoly
  | 0 => zPolyZero
  | n + 1 => zPolyAdd (zPolySum f n) (f n)

/-- Matrix minor deleting row `r` and column `c`. -/
def matMinorFn {α : Type} (M : Nat → Nat → α) (r c : Nat) (i j : Nat) : α :=
  M (if i < r then i else i + 1) (if j < c then j else j + 1)

/-- Laplace cofactor determinant of an `n × n` matrix over `CReal` (expanded along row `0`). -/
def cRealDetFn : Nat → (Nat → Nat → CReal) → CReal
  | 0, _ => (1 : CReal)
  | n + 1, M =>
    cRealSum
      (fun j =>
        let s : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
        s * M 0 j * cRealDetFn n (matMinorFn M 0 j))
      (n + 1)

/-- Laplace cofactor determinant of an `n × n` matrix over `ℤ[p]` (expanded along row `0`). -/
def zPolyMatDetFn : Nat → (Nat → Nat → FmpzPoly) → FmpzPoly
  | 0, _ => zPolyOne
  | n + 1, M =>
    zPolySum
      (fun j =>
        let detM := zPolyMatDetFn n (matMinorFn M 0 j)
        let term := zPolyMul (M 0 j) detM
        if j % 2 = 0 then term else zPolyNeg term)
      (n + 1)

/-- Transpose-oriented Sylvester matrix of `P` (formal degree `m = P.length - 1`) and
`Q` (formal degree `n = Q.length - 1`) over `ℤ[p]`.
Row `i` corresponds to `x^i`; columns `0..n-1` are `P, x P, ..., x^{n-1} P`,
and columns `n..n+m-1` are `Q, x Q, ..., x^{m-1} Q`. -/
def paramSylvesterMat (P Q : ParamPoly) (i j : Nat) : FmpzPoly :=
  let m := P.length - 1
  let n := Q.length - 1
  if j < n then
    if j ≤ i ∧ i ≤ j + m then P.getD (i - j) zPolyZero else zPolyZero
  else
    let r := j - n
    if r ≤ i ∧ i ≤ r + n then Q.getD (i - r) zPolyZero else zPolyZero

/-- Exact Sylvester resultant `Res_x(P, Q) ∈ ℤ[p]` (matches `zPolyResultant` up to sign). -/
def paramResultant (P Q : ParamPoly) : FmpzPoly :=
  match P, Q with
  | [], _ => zPolyZero
  | _, [] => zPolyZero
  | [_], [_] => zPolyOne
  | _, _ =>
    let m := P.length - 1
    let n := Q.length - 1
    zPolyMatDetFn (m + n) (paramSylvesterMat P Q)

/-- Explicit Bezout cofactor polynomial `U(p, x)` in `U * P + V * Q = paramResultant P Q`. -/
def paramBezoutU (P Q : ParamPoly) : ParamPoly :=
  let m := P.length - 1
  let n := Q.length - 1
  let S := paramSylvesterMat P Q
  polyMapRange n fun j =>
    let detM := zPolyMatDetFn (m + n - 1) (matMinorFn S 0 j)
    if j % 2 = 0 then detM else zPolyNeg detM

/-- Explicit Bezout cofactor polynomial `V(p, x)` in `U * P + V * Q = paramResultant P Q`. -/
def paramBezoutV (P Q : ParamPoly) : ParamPoly :=
  let m := P.length - 1
  let n := Q.length - 1
  let S := paramSylvesterMat P Q
  polyMapRange m fun r =>
    let j := n + r
    let detM := zPolyMatDetFn (m + n - 1) (matMinorFn S 0 j)
    if j % 2 = 0 then detM else zPolyNeg detM

/-- Discriminant resultant factor `Res_x(P, ∂_x P) ∈ ℤ[p]` (equals `± lc(P) * disc(P)`). -/
def paramDisc (P : ParamPoly) : FmpzPoly :=
  paramResultant P (paramPolyDeriv P)

end

private theorem cRealSum_congr {f g : Nat → CReal} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : cRealSum f n = cRealSum g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [cRealSum]
    rw [ih (fun k hk => h k (by omega)), h m (Nat.lt_succ_self m)]

private theorem cRealSum_zero (n : Nat) : cRealSum (fun _ => (0 : CReal)) n = (0 : CReal) := by
  induction n with
  | zero => rfl
  | succ m ih => simp [cRealSum, ih, CReal.add_zero]

private theorem cRealSum_add (f g : Nat → CReal) (n : Nat) :
    cRealSum (fun k => f k + g k) n = cRealSum f n + cRealSum g n := by
  induction n with
  | zero => simp [cRealSum, CReal.add_zero]
  | succ m ih => simp only [cRealSum, ih]; grind

private theorem cRealSum_scale (c : CReal) (f : Nat → CReal) (n : Nat) :
    cRealSum (fun k => c * f k) n = c * cRealSum f n := by
  induction n with
  | zero => simp [cRealSum, CReal.mul_zero]
  | succ m ih => simp only [cRealSum, ih]; grind

private theorem cRealSum_neg (f : Nat → CReal) (n : Nat) :
    cRealSum (fun k => -f k) n = -cRealSum f n := by
  induction n with
  | zero => simp [cRealSum, CReal.neg_zero]
  | succ m ih => simp only [cRealSum, ih]; grind

private theorem cRealSum_split (f : Nat → CReal) (a b : Nat) :
    cRealSum f (a + b) = cRealSum f a + cRealSum (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [cRealSum, CReal.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, cRealSum, cRealSum, ih]; grind

private theorem cRealSum_comm (f : Nat → Nat → CReal) (m n : Nat) :
    cRealSum (fun i => cRealSum (fun j => f i j) n) m =
      cRealSum (fun j => cRealSum (fun i => f i j) m) n := by
  induction m with
  | zero => simp [cRealSum, cRealSum_zero]
  | succ k ih =>
    simp only [cRealSum, ih, ← cRealSum_add]

private theorem evalZPolyReal_zPolySum (f : Nat → FmpzPoly) (n : Nat) (p : CReal) :
    Query.Ref.evalZPolyReal (zPolySum f n) p =
      cRealSum (fun k => Query.Ref.evalZPolyReal (f k) p) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [zPolySum, cRealSum, queryEvalZPolyReal_add, ih]

/-- Determinant evaluation homomorphism: evaluating `zPolyMatDetFn n M` at `p` equals
`cRealDetFn n` of the evaluated matrix. -/
public theorem evalZPolyReal_zPolyMatDetFn (n : Nat) (M : Nat → Nat → FmpzPoly) (p : CReal) :
    Query.Ref.evalZPolyReal (zPolyMatDetFn n M) p =
      cRealDetFn n (fun i j => Query.Ref.evalZPolyReal (M i j) p) := by
  induction n generalizing M with
  | zero => exact queryEvalZPolyReal_one p
  | succ m ih =>
    simp only [zPolyMatDetFn, cRealDetFn, evalZPolyReal_zPolySum]
    apply cRealSum_congr
    intro j _
    split
    · rw [queryEvalZPolyReal_mul, ih (matMinorFn M 0 j)]
      have hmin : (fun i k => Query.Ref.evalZPolyReal (matMinorFn M 0 j i k) p) =
          matMinorFn (fun i k => Query.Ref.evalZPolyReal (M i k) p) 0 j := by
        funext i k; simp [matMinorFn]
      rw [hmin]; grind
    · rw [queryEvalZPolyReal_neg, queryEvalZPolyReal_mul, ih (matMinorFn M 0 j)]
      have hmin : (fun i k => Query.Ref.evalZPolyReal (matMinorFn M 0 j i k) p) =
          matMinorFn (fun i k => Query.Ref.evalZPolyReal (M i k) p) 0 j := by
        funext i k; simp [matMinorFn]
      rw [hmin]; grind

private theorem cRealDetFn_congr {n : Nat} {A B : Nat → Nat → CReal}
    (h : ∀ i j, i < n → j < n → A i j = B i j) :
    cRealDetFn n A = cRealDetFn n B := by
  induction n generalizing A B with
  | zero => rfl
  | succ m ih =>
    simp only [cRealDetFn]
    apply cRealSum_congr
    intro j hj
    rw [h 0 j (Nat.succ_pos m) hj]
    congr 1
    apply ih
    intro i k hi hk
    simp only [matMinorFn]
    have hif1 : ¬ (i < 0) := Nat.not_lt_zero i
    simp only [hif1, ite_false]
    split <;> exact h (i + 1) _ (by omega) (by omega)

private def setRow0 (M : Nat → Nat → CReal) (r : Nat → CReal) (i j : Nat) : CReal :=
  if i = 0 then r j else M i j

private theorem cRealDetFn_setRow0_add (n : Nat) (M : Nat → Nat → CReal)
    (u v : Nat → CReal) :
    cRealDetFn (n + 1) (setRow0 M (fun j => u j + v j)) =
      cRealDetFn (n + 1) (setRow0 M u) + cRealDetFn (n + 1) (setRow0 M v) := by
  simp only [cRealDetFn, ← cRealSum_add]
  apply cRealSum_congr
  intro j _
  have hm1 : cRealDetFn n (matMinorFn (setRow0 M (fun j => u j + v j)) 0 j) =
      cRealDetFn n (matMinorFn M 0 j) :=
    cRealDetFn_congr fun i k _ _ => by simp [matMinorFn, setRow0]
  have hm2 : cRealDetFn n (matMinorFn (setRow0 M u) 0 j) =
      cRealDetFn n (matMinorFn M 0 j) :=
    cRealDetFn_congr fun i k _ _ => by simp [matMinorFn, setRow0]
  have hm3 : cRealDetFn n (matMinorFn (setRow0 M v) 0 j) =
      cRealDetFn n (matMinorFn M 0 j) :=
    cRealDetFn_congr fun i k _ _ => by simp [matMinorFn, setRow0]
  rw [hm1, hm2, hm3]
  simp only [setRow0, ite_true]
  grind

private theorem cRealDetFn_setRow0_scale (n : Nat) (M : Nat → Nat → CReal)
    (c : CReal) (u : Nat → CReal) :
    cRealDetFn (n + 1) (setRow0 M (fun j => c * u j)) =
      c * cRealDetFn (n + 1) (setRow0 M u) := by
  simp only [cRealDetFn, ← cRealSum_scale]
  apply cRealSum_congr
  intro j _
  have hm1 : cRealDetFn n (matMinorFn (setRow0 M (fun j => c * u j)) 0 j) =
      cRealDetFn n (matMinorFn M 0 j) :=
    cRealDetFn_congr fun i k _ _ => by simp [matMinorFn, setRow0]
  have hm2 : cRealDetFn n (matMinorFn (setRow0 M u) 0 j) =
      cRealDetFn n (matMinorFn M 0 j) :=
    cRealDetFn_congr fun i k _ _ => by simp [matMinorFn, setRow0]
  rw [hm1, hm2]
  simp only [setRow0, ite_true]
  grind

private def swapAdjRows (M : Nat → Nat → CReal) (r : Nat) (i j : Nat) : CReal :=
  if i = r then M (r + 1) j else if i = r + 1 then M r j else M i j

private theorem cRealDetFn_swap_row01 (n : Nat) (M : Nat → Nat → CReal) :
    cRealDetFn (n + 2) (swapAdjRows M 0) = -cRealDetFn (n + 2) M := by
  have expand2 : ∀ (A : Nat → Nat → CReal),
      cRealDetFn (n + 2) A =
        cRealSum (fun j => cRealSum (fun k =>
          let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
          let sk : CReal := if k % 2 = 0 then (1 : CReal) else (-1 : CReal)
          let col := if k < j then k else k + 1
          sj * sk * A 0 j * A 1 col *
            cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 k)) (n + 1)) (n + 2) := by
    intro A
    simp only [cRealDetFn]
    apply cRealSum_congr
    intro j _
    rw [← cRealSum_scale]
    apply cRealSum_congr
    intro k _
    simp only [matMinorFn, Nat.not_lt_zero, ite_false]
    grind
  rw [expand2 (swapAdjRows M 0), expand2 M]
  have hrow : ∀ (A : Nat → Nat → CReal) (j : Nat), j < n + 2 →
      cRealSum (fun k =>
        let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
        let sk : CReal := if k % 2 = 0 then (1 : CReal) else (-1 : CReal)
        let col := if k < j then k else k + 1
        sj * sk * A 0 j * A 1 col *
          cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 k)) (n + 1) =
      cRealSum (fun b =>
        if j < b then
          let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
          let sb : CReal := if b % 2 = 0 then (1 : CReal) else (-1 : CReal);
          -(sj * sb * A 0 j * A 1 b * cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 (b - 1)))
        else if b < j then
          let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
          let sb : CReal := if b % 2 = 0 then (1 : CReal) else (-1 : CReal)
          sj * sb * A 0 j * A 1 b * cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 b)
        else (0 : CReal)) (n + 2) := by
    intro A j hj
    have hlen1 : n + 1 = j + (n + 1 - j) := by omega
    have hlen2 : n + 2 = j + (1 + (n + 1 - j)) := by omega
    rw [hlen1, cRealSum_split, hlen2, cRealSum_split, cRealSum_split]
    have hleft : cRealSum (fun k =>
        let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
        let sk : CReal := if k % 2 = 0 then (1 : CReal) else (-1 : CReal)
        let col := if k < j then k else k + 1
        sj * sk * A 0 j * A 1 col *
          cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 k)) j =
        cRealSum (fun b =>
          if j < b then
            let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
            let sb : CReal := if b % 2 = 0 then (1 : CReal) else (-1 : CReal);
            -(sj * sb * A 0 j * A 1 b * cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 (b - 1)))
          else if b < j then
            let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
            let sb : CReal := if b % 2 = 0 then (1 : CReal) else (-1 : CReal)
            sj * sb * A 0 j * A 1 b * cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 b)
          else (0 : CReal)) j := by
      apply cRealSum_congr
      intro k hk
      have hnj : ¬ (j < k) := by omega
      simp [hk, hnj]
    have hmid : cRealSum (fun k =>
        if j < j + k then
          let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
          let sb : CReal := if (j + k) % 2 = 0 then (1 : CReal) else (-1 : CReal);
          -(sj * sb * A 0 j * A 1 (j + k) *
            cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 (j + k - 1)))
        else if j + k < j then
          let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
          let sb : CReal := if (j + k) % 2 = 0 then (1 : CReal) else (-1 : CReal)
          sj * sb * A 0 j * A 1 (j + k) *
            cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 (j + k))
        else (0 : CReal)) 1 = (0 : CReal) := by
      simp [cRealSum, CReal.zero_add]
    have hright : cRealSum (fun k =>
        let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
        let sk : CReal := if (j + k) % 2 = 0 then (1 : CReal) else (-1 : CReal)
        let col := if j + k < j then j + k else j + k + 1
        sj * sk * A 0 j * A 1 col *
          cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 (j + k))) (n + 1 - j) =
        cRealSum (fun k =>
          if j < j + (1 + k) then
            let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
            let sb : CReal := if (j + (1 + k)) % 2 = 0 then (1 : CReal) else (-1 : CReal);
            -(sj * sb * A 0 j * A 1 (j + (1 + k)) *
              cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 (j + (1 + k) - 1)))
          else if j + (1 + k) < j then
            let sj : CReal := if j % 2 = 0 then (1 : CReal) else (-1 : CReal)
            let sb : CReal := if (j + (1 + k)) % 2 = 0 then (1 : CReal) else (-1 : CReal)
            sj * sb * A 0 j * A 1 (j + (1 + k)) *
              cRealDetFn n (matMinorFn (matMinorFn A 0 j) 0 (j + (1 + k)))
          else (0 : CReal)) (n + 1 - j) := by
      apply cRealSum_congr
      intro k _
      have h1 : ¬ (j + k < j) := by omega
      have h3 : j + (1 + k) = j + k + 1 := by omega
      have h2 : j < j + k + 1 := by omega
      have h4 : j + k + 1 - 1 = j + k := by omega
      simp only [h1, h3, h2, h4, ite_true, ite_false]
      by_cases hmod : (j + k) % 2 = 0
      · have hmod1 : (j + k + 1) % 2 ≠ 0 := by omega
        simp only [hmod, hmod1, ite_true, ite_false]; grind
      · have hmod1 : (j + k + 1) % 2 = 0 := by omega
        simp only [hmod, hmod1, ite_true, ite_false]; grind
    rw [hleft, hmid, hright]; grind
  rw [cRealSum_congr (fun j hj => hrow (swapAdjRows M 0) j hj),
      cRealSum_congr (fun j hj => hrow M j hj)]
  rw [cRealSum_comm, ← cRealSum_neg]
  apply cRealSum_congr
  intro a ha
  rw [← cRealSum_neg]
  apply cRealSum_congr
  intro b hb
  have hmin_eq : ∀ (x y : Nat), x < y →
      cRealDetFn n (matMinorFn (matMinorFn (swapAdjRows M 0) 0 y) 0 x) =
      cRealDetFn n (matMinorFn (matMinorFn M 0 x) 0 (y - 1)) := by
    intro x y hxy
    apply cRealDetFn_congr
    intro i k _ _
    simp only [matMinorFn, swapAdjRows, Nat.not_lt_zero, ite_false]
    have hi0 : i + 1 + 1 ≠ 0 := by omega
    have hi1 : i + 1 + 1 ≠ 1 := by omega
    simp only [hi0, hi1, ite_false]
    congr 1
    by_cases hkx : k < x
    · have hky : k < y := by omega
      have hky1 : k < y - 1 := by omega
      simp [hkx, hky, hky1]
    · by_cases hky1 : k < y - 1
      · have hk1y : k + 1 < y := by omega
        simp [hkx, hky1, hk1y]
      · have hk1y : ¬ (k + 1 < y) := by omega
        have hk1x : ¬ (k + 1 < x) := by omega
        simp [hkx, hky1, hk1y, hk1x]
  have hmin_eq2 : ∀ (x y : Nat), y < x →
      cRealDetFn n (matMinorFn (matMinorFn (swapAdjRows M 0) 0 y) 0 (x - 1)) =
      cRealDetFn n (matMinorFn (matMinorFn M 0 x) 0 y) := by
    intro x y hyx
    apply cRealDetFn_congr
    intro i k _ _
    simp only [matMinorFn, swapAdjRows, Nat.not_lt_zero, ite_false]
    have hi0 : i + 1 + 1 ≠ 0 := by omega
    have hi1 : i + 1 + 1 ≠ 1 := by omega
    simp only [hi0, hi1, ite_false]
    congr 1
    by_cases hky : k < y
    · have hkx : k < x := by omega
      have hkx1 : k < x - 1 := by omega
      simp [hky, hkx, hkx1]
    · by_cases hkx1 : k < x - 1
      · have hk1x : k + 1 < x := by omega
        simp [hky, hkx1, hk1x]
      · have hk1x : ¬ (k + 1 < x) := by omega
        have hk1y : ¬ (k + 1 < y) := by omega
        simp [hky, hkx1, hk1x, hk1y]
  by_cases hab : a < b
  · have hnba : ¬ (b < a) := by omega
    simp only [hab, hnba, ite_true, ite_false, swapAdjRows]
    rw [hmin_eq a b hab]; grind
  · by_cases hba : b < a
    · simp only [hab, hba, ite_true, ite_false, swapAdjRows]
      rw [hmin_eq2 a b hba]; grind
    · simp only [hab, hba, ite_false, CReal.neg_zero]

private theorem cRealDetFn_swap_adj_rows (n r : Nat) (hr : r + 1 < n) (M : Nat → Nat → CReal) :
    cRealDetFn n (swapAdjRows M r) = -cRealDetFn n M := by
  induction n generalizing r M with
  | zero => omega
  | succ m ih =>
    cases r with
    | zero =>
      cases m with
      | zero => omega
      | succ k => exact cRealDetFn_swap_row01 k M
    | succ r' =>
      simp only [cRealDetFn, ← cRealSum_neg]
      apply cRealSum_congr
      intro j _
      have hr0 : swapAdjRows M (r' + 1) 0 j = M 0 j := by
        simp [swapAdjRows]
      have hmin : matMinorFn (swapAdjRows M (r' + 1)) 0 j =
          swapAdjRows (matMinorFn M 0 j) r' := by
        funext i k
        simp only [matMinorFn, swapAdjRows, Nat.not_lt_zero, ite_false]
        by_cases h1 : i = r'
        · subst h1; simp
        · by_cases h2 : i = r' + 1
          · subst h2
            simp
          · simp [h1, h2]
      rw [hr0, hmin, ih r' (by omega) (matMinorFn M 0 j)]
      grind

private theorem cRealDetFn_eq_zero_of_adj_rows_eq {n r : Nat} (hr : r + 1 < n)
    {M : Nat → Nat → CReal} (heq : ∀ j, j < n → M r j = M (r + 1) j) :
    cRealDetFn n M = (0 : CReal) := by
  have hsw := cRealDetFn_swap_adj_rows n r hr M
  have hsame : cRealDetFn n (swapAdjRows M r) = cRealDetFn n M := by
    apply cRealDetFn_congr
    intro i j hi hj
    simp only [swapAdjRows]
    split
    · rename_i h; subst h; exact (heq j hj).symm
    · split
      · rename_i _ h; subst h; exact heq j hj
      · rfl
  rw [hsame] at hsw
  grind

private theorem cRealDetFn_eq_zero_of_row0_eq_row {n k : Nat} (hk0 : 0 < k) (hkn : k < n)
    {M : Nat → Nat → CReal} (heq : ∀ j, j < n → M 0 j = M k j) :
    cRealDetFn n M = (0 : CReal) := by
  induction k generalizing M with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact cRealDetFn_eq_zero_of_adj_rows_eq (r := 0) hkn heq
    | succ r' =>
      have hsw := cRealDetFn_swap_adj_rows n (r' + 1) hkn M
      have h0 : cRealDetFn n (swapAdjRows M (r' + 1)) = (0 : CReal) := by
        apply ih (by omega) (by omega)
        intro j hj
        simp only [swapAdjRows]
        have h1 : (0 : Nat) ≠ r' + 1 := by omega
        have h2 : (0 : Nat) ≠ r' + 1 + 1 := by omega
        simp only [h1, h2, ite_true, ite_false]
        exact heq j hj
      rw [h0] at hsw
      grind

private theorem cRealDetFn_add_row_mul_to_row0 {n k : Nat} (hk0 : 0 < k) (hkn : k < n + 1)
    (M : Nat → Nat → CReal) (c : CReal) :
    cRealDetFn (n + 1) (setRow0 M (fun j => M 0 j + c * M k j)) =
      cRealDetFn (n + 1) M := by
  rw [cRealDetFn_setRow0_add, cRealDetFn_setRow0_scale]
  have hM : cRealDetFn (n + 1) (setRow0 M (fun j => M 0 j)) = cRealDetFn (n + 1) M :=
    cRealDetFn_congr fun i j _ _ => by simp only [setRow0]; split <;> rename_i h <;> simp_all
  have h0 : cRealDetFn (n + 1) (setRow0 M (fun j => M k j)) = (0 : CReal) := by
    apply cRealDetFn_eq_zero_of_row0_eq_row hk0 hkn
    intro j _
    simp only [setRow0, ite_true]
    have hkne : k ≠ 0 := by omega
    simp [hkne]
  rw [hM, h0]; grind

private theorem cRealDetFn_row0_linear_combo (n : Nat) (M : Nat → Nat → CReal)
    (c : Nat → CReal) (hc0 : c 0 = (1 : CReal)) :
    cRealDetFn (n + 1) (setRow0 M (fun j => cRealSum (fun i => c i * M i j) (n + 1))) =
      cRealDetFn (n + 1) M := by
  suffices h : ∀ m : Nat, m ≤ n →
      cRealDetFn (n + 1) (setRow0 M (fun j => cRealSum (fun i => c i * M i j) (m + 1))) =
        cRealDetFn (n + 1) M from h n (Nat.le_refl n)
  intro m hm
  induction m with
  | zero =>
    apply cRealDetFn_congr
    intro i j _ _
    simp only [setRow0]
    split
    · rename_i hi; subst hi; simp [cRealSum, hc0, CReal.zero_add, CReal.one_mul]
    · rfl
  | succ k ih =>
    let M' := setRow0 M (fun j => cRealSum (fun i => c i * M i j) (k + 1))
    have hstep := cRealDetFn_add_row_mul_to_row0 (n := n) (k := k + 1)
      (Nat.succ_pos k) (by omega) M' (c (k + 1))
    have hsame : cRealDetFn (n + 1)
        (setRow0 M (fun j => cRealSum (fun i => c i * M i j) (k + 1 + 1))) =
        cRealDetFn (n + 1) (setRow0 M' (fun j => M' 0 j + c (k + 1) * M' (k + 1) j)) := by
      apply cRealDetFn_congr
      intro i j _ _
      simp only [setRow0, M']
      split
      · simp [cRealSum]
      · simp
    rw [hsame, hstep]
    exact ih (by omega)

private theorem evalParamPoly_eq_cRealSum (P : ParamPoly) (p x : CReal) :
    evalParamPoly P p x =
      cRealSum (fun i => cRealPow x i * Query.Ref.evalZPolyReal (P.getD i zPolyZero) p)
        P.length := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    have hshift : ∀ (m : Nat) (f : Nat → CReal),
        cRealSum f (m + 1) = f 0 + cRealSum (fun k => f (k + 1)) m := by
      intro m f
      induction m with
      | zero => simp [cRealSum, CReal.zero_add, CReal.add_zero]
      | succ k ihk =>
        change cRealSum f (k + 1) + f (k + 1) = f 0 + (cRealSum (fun i => f (i + 1)) k + f (k + 1))
        rw [ihk]; grind
    simp only [List.length_cons, evalParamPoly, ih]
    rw [hshift as.length]
    simp only [cRealPow, CReal.one_mul, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    rw [← cRealSum_scale]
    apply cRealSum_congr
    intro k _
    grind

private theorem sylvester_col_eval_P (P Q : ParamPoly) (p x : CReal)
    {j : Nat} (hj : j < Q.length - 1) (hP : P ≠ []) :
    cRealSum (fun i =>
      cRealPow x i * Query.Ref.evalZPolyReal (paramSylvesterMat P Q i j) p)
      ((P.length - 1) + (Q.length - 1)) =
    cRealPow x j * evalParamPoly P p x := by
  let m := P.length - 1
  let n := Q.length - 1
  have hPlen : P.length = m + 1 := by
    cases P with | nil => exact absurd rfl hP | cons _ _ => simp [m]
  have hsplit : m + n = j + ((m + 1) + (n - 1 - j)) := by omega
  rw [hsplit, cRealSum_split, cRealSum_split]
  have hpre : cRealSum (fun i =>
      cRealPow x i * Query.Ref.evalZPolyReal (paramSylvesterMat P Q i j) p) j = (0 : CReal) := by
    rw [← cRealSum_zero j]
    apply cRealSum_congr
    intro i hi
    have hnj : ¬ (j ≤ i) := by omega
    simp [paramSylvesterMat, hj, hnj, queryEvalZPolyReal_zero, CReal.mul_zero]
  have hpost : cRealSum (fun k =>
      cRealPow x (j + (m + 1 + k)) *
        Query.Ref.evalZPolyReal (paramSylvesterMat P Q (j + (m + 1 + k)) j) p)
      (n - 1 - j) = (0 : CReal) := by
    rw [← cRealSum_zero (n - 1 - j)]
    apply cRealSum_congr
    intro k _
    dsimp only [paramSylvesterMat]
    have hgt : ¬ (j + (m + 1 + k) ≤ j + (P.length - 1)) := by omega
    simp only [hj, hgt, and_false, ite_true, ite_false, queryEvalZPolyReal_zero, CReal.mul_zero]
  have hmid : cRealSum (fun k =>
      cRealPow x (j + k) *
        Query.Ref.evalZPolyReal (paramSylvesterMat P Q (j + k) j) p) (m + 1) =
      cRealPow x j * evalParamPoly P p x := by
    rw [evalParamPoly_eq_cRealSum, hPlen, ← cRealSum_scale]
    apply cRealSum_congr
    intro k hk
    dsimp only [paramSylvesterMat]
    have hle1 : j ≤ j + k := by omega
    have hle2 : j + k ≤ j + (P.length - 1) := by omega
    have hsub : j + k - j = k := by omega
    simp only [hj, hle1, hle2, hsub, and_self, ite_true]
    rw [cRealPow_add]; grind
  rw [hpre, hmid, hpost]; grind

private theorem sylvester_col_eval_Q (P Q : ParamPoly) (p x : CReal)
    {r : Nat} (hr : r < P.length - 1) (hQ : Q ≠ []) :
    cRealSum (fun i =>
      cRealPow x i * Query.Ref.evalZPolyReal (paramSylvesterMat P Q i ((Q.length - 1) + r)) p)
      ((P.length - 1) + (Q.length - 1)) =
    cRealPow x r * evalParamPoly Q p x := by
  let m := P.length - 1
  let n := Q.length - 1
  have hQlen : Q.length = n + 1 := by
    cases Q with | nil => exact absurd rfl hQ | cons _ _ => simp [n]
  have hnotlt : ¬ (n + r < Q.length - 1) := by omega
  have hsubr : n + r - (Q.length - 1) = r := by omega
  have hsplit : m + n = r + ((n + 1) + (m - 1 - r)) := by omega
  change cRealSum (fun i =>
    cRealPow x i * Query.Ref.evalZPolyReal (paramSylvesterMat P Q i (n + r)) p) (m + n) = _
  rw [hsplit, cRealSum_split, cRealSum_split]
  have hpre : cRealSum (fun i =>
      cRealPow x i * Query.Ref.evalZPolyReal (paramSylvesterMat P Q i (n + r)) p) r =
      (0 : CReal) := by
    rw [← cRealSum_zero r]
    apply cRealSum_congr
    intro i hi
    dsimp only [paramSylvesterMat]
    have hnr : ¬ (r ≤ i) := by omega
    simp only [hnotlt, hsubr, hnr, false_and, ite_false, queryEvalZPolyReal_zero, CReal.mul_zero]
  have hpost : cRealSum (fun k =>
      cRealPow x (r + (n + 1 + k)) *
        Query.Ref.evalZPolyReal (paramSylvesterMat P Q (r + (n + 1 + k)) (n + r)) p)
      (m - 1 - r) = (0 : CReal) := by
    rw [← cRealSum_zero (m - 1 - r)]
    apply cRealSum_congr
    intro k _
    dsimp only [paramSylvesterMat]
    have hgt : ¬ (r + (n + 1 + k) ≤ r + (Q.length - 1)) := by omega
    simp only [hnotlt, hsubr, hgt, and_false, ite_false, queryEvalZPolyReal_zero, CReal.mul_zero]
  have hmid : cRealSum (fun k =>
      cRealPow x (r + k) *
        Query.Ref.evalZPolyReal (paramSylvesterMat P Q (r + k) (n + r)) p) (n + 1) =
      cRealPow x r * evalParamPoly Q p x := by
    rw [evalParamPoly_eq_cRealSum, hQlen, ← cRealSum_scale]
    apply cRealSum_congr
    intro k hk
    dsimp only [paramSylvesterMat]
    have hle1 : r ≤ r + k := by omega
    have hle2 : r + k ≤ r + (Q.length - 1) := by omega
    have hsub : r + k - r = k := by omega
    simp only [hnotlt, hsubr, hle1, hle2, hsub, and_self, ite_true]
    rw [cRealPow_add]; grind
  rw [hpre, hmid, hpost]; grind

private theorem polyMapRangeAux_length {α : Type} (f : Nat → α) (s k : Nat) :
    (polyMapRangeAux f s k).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ j ih => simp [polyMapRangeAux, ih]

private theorem polyMapRangeAux_getD {α : Type} (f : Nat → α) (s k idx : Nat) (d : α)
    (h : idx < k) : (polyMapRangeAux f s k).getD idx d = f (s + idx) := by
  induction k generalizing s idx with
  | zero => omega
  | succ j ih =>
    cases idx with
    | zero => simp [polyMapRangeAux]
    | succ idx' =>
      simp only [polyMapRangeAux, List.getD_cons_succ]
      rw [ih (s + 1) idx' (by omega)]
      congr 1; omega

/-- **Explicit Sylvester-Bezout Identity Over `CReal`**: for any parametric polynomials
`P, Q` (non-empty, with `deg P + deg Q ≥ 1`), the explicit cofactor polynomials
`paramBezoutU P Q` and `paramBezoutV P Q` satisfy
`U(p, x) * P(p, x) + V(p, x) * Q(p, x) = Res_x(P, Q)(p)` identically for all `p, x : CReal`. -/
public theorem paramResultant_bezout (P Q : ParamPoly) (hP : P ≠ []) (hQ : Q ≠ [])
    (hdeg : 1 ≤ (P.length - 1) + (Q.length - 1)) (p x : CReal) :
    evalParamPoly (paramBezoutU P Q) p x * evalParamPoly P p x +
      evalParamPoly (paramBezoutV P Q) p x * evalParamPoly Q p x =
      Query.Ref.evalZPolyReal (paramResultant P Q) p := by
  let m := P.length - 1
  let n := Q.length - 1
  have hmn : m + n = (m + n - 1) + 1 := by omega
  have hres : paramResultant P Q = zPolyMatDetFn (m + n) (paramSylvesterMat P Q) := by
    cases P with
    | nil => exact absurd rfl hP
    | cons a as =>
      cases Q with
      | nil => exact absurd rfl hQ
      | cons b bs =>
        cases as with
        | nil =>
          cases bs with
          | nil => simp at hdeg
          | cons _ _ => rfl
        | cons _ _ =>
          cases bs with
          | nil => rfl
          | cons _ _ => rfl
  rw [hres, evalZPolyReal_zPolyMatDetFn]
  let M : Nat → Nat → CReal := fun i j => Query.Ref.evalZPolyReal (paramSylvesterMat P Q i j) p
  let M' : Nat → Nat → CReal :=
    setRow0 M (fun j => cRealSum (fun i => cRealPow x i * M i j) ((m + n - 1) + 1))
  have hdet_eq : cRealDetFn (m + n) M = cRealDetFn ((m + n - 1) + 1) M' := by
    dsimp only [M']
    rw [cRealDetFn_row0_linear_combo (m + n - 1) M (cRealPow x) rfl]
    rw [← hmn]
  rw [hdet_eq]
  simp only [cRealDetFn]
  have hsplit_len : (m + n - 1) + 1 = n + m := by omega
  rw [hsplit_len, cRealSum_split]
  congr 1
  · rw [evalParamPoly_eq_cRealSum]
    have hUlen : (paramBezoutU P Q).length = n := by
      unfold paramBezoutU polyMapRange; exact polyMapRangeAux_length _ 0 n
    rw [hUlen, CReal.mul_comm, ← cRealSum_scale]
    apply cRealSum_congr
    intro j hj
    have hUget : (paramBezoutU P Q).getD j zPolyZero =
        let detM := zPolyMatDetFn (m + n - 1) (matMinorFn (paramSylvesterMat P Q) 0 j)
        if j % 2 = 0 then detM else zPolyNeg detM := by
      unfold paramBezoutU polyMapRange
      simpa using polyMapRangeAux_getD
        (fun k =>
          let detM := zPolyMatDetFn (m + n - 1) (matMinorFn (paramSylvesterMat P Q) 0 k)
          if k % 2 = 0 then detM else zPolyNeg detM) 0 n j zPolyZero hj
    have hcol : M' 0 j = cRealPow x j * evalParamPoly P p x := by
      dsimp only [M', setRow0]
      simp only [ite_true]
      rw [← hmn]
      exact sylvester_col_eval_P P Q p x hj hP
    have hmin : cRealDetFn (m + n - 1) (matMinorFn M' 0 j) =
        Query.Ref.evalZPolyReal
          (zPolyMatDetFn (m + n - 1) (matMinorFn (paramSylvesterMat P Q) 0 j)) p := by
      rw [evalZPolyReal_zPolyMatDetFn]
      apply cRealDetFn_congr
      intro i k _ _
      simp [M', matMinorFn, setRow0, M]
    rw [hUget, hcol, hmin]
    split
    · grind
    · rw [queryEvalZPolyReal_neg]; grind
  · rw [evalParamPoly_eq_cRealSum]
    have hVlen : (paramBezoutV P Q).length = m := by
      unfold paramBezoutV polyMapRange; exact polyMapRangeAux_length _ 0 m
    rw [hVlen, CReal.mul_comm, ← cRealSum_scale]
    apply cRealSum_congr
    intro r hr
    have hVget : (paramBezoutV P Q).getD r zPolyZero =
        let j := n + r
        let detM := zPolyMatDetFn (m + n - 1) (matMinorFn (paramSylvesterMat P Q) 0 j)
        if j % 2 = 0 then detM else zPolyNeg detM := by
      unfold paramBezoutV polyMapRange
      simpa using polyMapRangeAux_getD
        (fun k =>
          let j := n + k
          let detM := zPolyMatDetFn (m + n - 1) (matMinorFn (paramSylvesterMat P Q) 0 j)
          if j % 2 = 0 then detM else zPolyNeg detM) 0 m r zPolyZero hr
    have hcol : M' 0 (n + r) = cRealPow x r * evalParamPoly Q p x := by
      dsimp only [M', setRow0]
      simp only [ite_true]
      rw [← hmn]
      exact sylvester_col_eval_Q P Q p x hr hQ
    have hmin : cRealDetFn (m + n - 1) (matMinorFn M' 0 (n + r)) =
        Query.Ref.evalZPolyReal
          (zPolyMatDetFn (m + n - 1) (matMinorFn (paramSylvesterMat P Q) 0 (n + r))) p := by
      rw [evalZPolyReal_zPolyMatDetFn]
      apply cRealDetFn_congr
      intro i k _ _
      simp [M', matMinorFn, setRow0, M]
    rw [hVget, hcol, hmin]
    dsimp only
    split
    · grind
    · rw [queryEvalZPolyReal_neg]; grind

/-- **Common-Root Vanishing of the Sylvester Resultant**: if `P(p, x) = 0` and `Q(p, x) = 0`
at some `x : CReal` (with `P, Q` non-empty and `deg P + deg Q ≥ 1`), then
`paramResultant P Q` vanishes at `p`. -/
public theorem evalParamPoly_common_root_implies_resultant_zero
    (P Q : ParamPoly) (hP : P ≠ []) (hQ : Q ≠ [])
    (hdeg : 1 ≤ (P.length - 1) + (Q.length - 1)) {p x : CReal}
    (hPx : evalParamPoly P p x = (0 : CReal)) (hQx : evalParamPoly Q p x = (0 : CReal)) :
    Query.Ref.evalZPolyReal (paramResultant P Q) p = (0 : CReal) := by
  have hb := paramResultant_bezout P Q hP hQ hdeg p x
  rw [hPx, hQx, CReal.mul_zero, CReal.mul_zero, CReal.add_zero] at hb
  exact hb.symm

/-- **General Root-Separation Theorem**: if `Res_x(P, Q)(p) ≠ 0`, then `P(p, ·)` and `Q(p, ·)`
share NO common real root `x : CReal`. -/
public theorem no_common_root_of_resultant_ne_zero
    (P Q : ParamPoly) (hP : P ≠ []) (hQ : Q ≠ [])
    (hdeg : 1 ≤ (P.length - 1) + (Q.length - 1)) {p : CReal}
    (hRes : Query.Ref.evalZPolyReal (paramResultant P Q) p ≠ (0 : CReal)) :
    ∀ x : CReal, ¬ (evalParamPoly P p x = (0 : CReal) ∧ evalParamPoly Q p x = (0 : CReal)) :=
  fun _ ⟨hPx, hQx⟩ =>
    hRes (evalParamPoly_common_root_implies_resultant_zero P Q hP hQ hdeg hPx hQx)

/-- **Discriminant Multiplicity-Avoidance Theorem**: for any parametric polynomial `P` of
formal degree `≥ 1` (`2 ≤ P.length`), if `paramDisc P` is nonzero at `p`, then `P(p, ·)`
has NO double real root (`P(p, x) = 0 → ∂_x P(p, x) ≠ 0`). -/
public theorem no_double_root_of_paramDisc_ne_zero
    (P : ParamPoly) (hP : 2 ≤ P.length) {p : CReal}
    (hDisc : Query.Ref.evalZPolyReal (paramDisc P) p ≠ (0 : CReal)) :
    ∀ x : CReal, evalParamPoly P p x = (0 : CReal) →
      evalParamPoly (paramPolyDeriv P) p x ≠ (0 : CReal) := by
  have hPne : P ≠ [] := by intro h; subst h; simp at hP
  have hQne : paramPolyDeriv P ≠ [] := by
    cases P with
    | nil => simp at hP
    | cons _ as =>
      cases as with
      | nil => simp at hP
      | cons _ _ => simp [paramPolyDeriv, paramPolyDerivAux]
  have hdeg : 1 ≤ (P.length - 1) + ((paramPolyDeriv P).length - 1) := by omega
  intro x hPx hDx
  exact no_common_root_of_resultant_ne_zero P (paramPolyDeriv P) hPne hQne hdeg hDisc x
    ⟨hPx, hDx⟩

/-! ## 3. General Boolean-Formula Sign Invariance on Barrier-Free Intervals -/

@[expose] public section

/-- Arbitrary Boolean combinations of strict/weak polynomial sign predicates in `p : CReal`. -/
inductive PolyBoolFormula where
  | pos    (f : FmpzPoly)
  | neg    (f : FmpzPoly)
  | nonneg (f : FmpzPoly)
  | nonpos (f : FmpzPoly)
  | neZero (f : FmpzPoly)
  | eqZero (f : FmpzPoly)
  | and    (a b : PolyBoolFormula)
  | or     (a b : PolyBoolFormula)
  | not    (a : PolyBoolFormula)

/-- Collect all integer polynomials referenced in a `PolyBoolFormula`. -/
def PolyBoolFormula.polys : PolyBoolFormula → List FmpzPoly
  | .pos f => [f]
  | .neg f => [f]
  | .nonneg f => [f]
  | .nonpos f => [f]
  | .neZero f => [f]
  | .eqZero f => [f]
  | .and a b => a.polys ++ b.polys
  | .or a b => a.polys ++ b.polys
  | .not a => a.polys

/-- Exact truth semantics of `PolyBoolFormula` at `p : CReal`. -/
def PolyBoolFormula.holds : PolyBoolFormula → CReal → Prop
  | .pos f, p => (0 : CReal) < Query.Ref.evalZPolyReal f p
  | .neg f, p => Query.Ref.evalZPolyReal f p < (0 : CReal)
  | .nonneg f, p => (0 : CReal) ≤ Query.Ref.evalZPolyReal f p
  | .nonpos f, p => Query.Ref.evalZPolyReal f p ≤ (0 : CReal)
  | .neZero f, p => Query.Ref.evalZPolyReal f p ≠ (0 : CReal)
  | .eqZero f, p => Query.Ref.evalZPolyReal f p = (0 : CReal)
  | .and a b, p => a.holds p ∧ b.holds p
  | .or a b, p => a.holds p ∨ b.holds p
  | .not a, p => ¬ a.holds p

end

/-- Complete strict/weak sign invariance of any barrier polynomial `f ∈ barriers` across
any closed interval `[a, b]` disjoint from `PolyZeros barriers`. -/
public theorem evalZPolyReal_sign_invariant_on_barrier_free
    {barriers : List FmpzPoly} {f : FmpzPoly} (hf : f ∈ barriers)
    {a b : CReal} (hab : a < b)
    (hno : ∀ x : CReal, a ≤ x → x ≤ b → ¬ PolyZeros barriers x) :
    Query.Ref.evalZPolyReal f a ≠ (0 : CReal) ∧
    Query.Ref.evalZPolyReal f b ≠ (0 : CReal) ∧
    ((0 : CReal) < Query.Ref.evalZPolyReal f a ↔ (0 : CReal) < Query.Ref.evalZPolyReal f b) ∧
    (Query.Ref.evalZPolyReal f a < (0 : CReal) ↔ Query.Ref.evalZPolyReal f b < (0 : CReal)) ∧
    ((0 : CReal) ≤ Query.Ref.evalZPolyReal f a ↔ (0 : CReal) ≤ Query.Ref.evalZPolyReal f b) ∧
    (Query.Ref.evalZPolyReal f a ≤ (0 : CReal) ↔ Query.Ref.evalZPolyReal f b ≤ (0 : CReal)) := by
  have hno_f : ∀ x : CReal, a ≤ x → x ≤ b → Query.Ref.evalZPolyReal f x ≠ (0 : CReal) :=
    fun x hax hxb h0 => hno x hax hxb ⟨f, hf, h0⟩
  have hna := hno_f a (CReal.le_refl a) hab.1
  have hnb := hno_f b hab.1 (CReal.le_refl b)
  have hpos := evalZPolyReal_same_sign_of_no_zero f hab hno_f
  have hneg := evalZPolyReal_same_neg_of_no_zero f hab hno_f
  refine ⟨hna, hnb, hpos, hneg, ?_, ?_⟩
  · constructor <;> intro h <;> grind
  · constructor <;> intro h <;> grind

/-- **Truth-Invariance of Arbitrary Boolean Combinations of Polynomial Inequalities**:
every `PolyBoolFormula` whose polynomials lie in `barriers` is truth-invariant across every
barrier-free closed interval `[a, b]`. -/
public theorem polyBoolFormula_invariant_on_barrier_free
    (φ : PolyBoolFormula) (barriers : List FmpzPoly)
    (hSub : ∀ f ∈ φ.polys, f ∈ barriers)
    {a b : CReal} (hab : a < b)
    (hno : ∀ x : CReal, a ≤ x → x ≤ b → ¬ PolyZeros barriers x) :
    φ.holds a ↔ φ.holds b := by
  induction φ with
  | pos f =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [PolyBoolFormula.polys])) hab hno).2.2.1
  | neg f =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [PolyBoolFormula.polys])) hab hno).2.2.2.1
  | nonneg f =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [PolyBoolFormula.polys])) hab hno).2.2.2.2.1
  | nonpos f =>
    exact (evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [PolyBoolFormula.polys])) hab hno).2.2.2.2.2
  | neZero f =>
    have hs := evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [PolyBoolFormula.polys])) hab hno
    exact ⟨fun _ => hs.2.1, fun _ => hs.1⟩
  | eqZero f =>
    have hs := evalZPolyReal_sign_invariant_on_barrier_free
      (hSub f (by simp [PolyBoolFormula.polys])) hab hno
    exact ⟨fun h => absurd h hs.1, fun h => absurd h hs.2.1⟩
  | and p q ihp ihq =>
    have hp := ihp (fun f hf => hSub f (by simp [PolyBoolFormula.polys, hf]))
    have hq := ihq (fun f hf => hSub f (by simp [PolyBoolFormula.polys, hf]))
    exact ⟨fun ⟨h1, h2⟩ => ⟨hp.mp h1, hq.mp h2⟩, fun ⟨h1, h2⟩ => ⟨hp.mpr h1, hq.mpr h2⟩⟩
  | or p q ihp ihq =>
    have hp := ihp (fun f hf => hSub f (by simp [PolyBoolFormula.polys, hf]))
    have hq := ihq (fun f hf => hSub f (by simp [PolyBoolFormula.polys, hf]))
    exact ⟨fun h => h.elim (fun h1 => Or.inl (hp.mp h1)) (fun h2 => Or.inr (hq.mp h2)),
           fun h => h.elim (fun h1 => Or.inl (hp.mpr h1)) (fun h2 => Or.inr (hq.mpr h2))⟩
  | not p ihp =>
    have hp := ihp (fun f hf => hSub f (by simp [PolyBoolFormula.polys, hf]))
    exact ⟨fun h hb => h (hp.mpr hb), fun h ha => h (hp.mp ha)⟩

/-- **General `BarrierOk` Lifting for Boolean Polynomial Formulas**: if `ValidAt prog p ↔ φ.holds p`
and every polynomial in `φ` is listed in `barriers`, then `BarrierOk barriers prog` holds. -/
public theorem barrierOk_of_polyBoolFormula
    (φ : PolyBoolFormula) (barriers : List FmpzPoly)
    (prog : CReal → GExpr GTy.denote .set)
    (hSub : ∀ f ∈ φ.polys, f ∈ barriers)
    (hChar : ∀ p : CReal, ValidAt prog p ↔ φ.holds p) :
    BarrierOk barriers prog := by
  intro a b hab hno
  rw [hChar a, hChar b]
  exact polyBoolFormula_invariant_on_barrier_free φ barriers hSub hab hno

/-! ## 4. Parametric Degree-1 Families (`a(p) * x + b(p) = 0`) -/

@[expose] public section

/-- Unique real root `-b(p) / a(p)` of the parametric linear equation `a(p) * x + b(p) = 0`. -/
noncomputable def linearRoot (a b : FmpzPoly) (p : CReal) : CReal :=
  -(Query.Ref.evalZPolyReal b p) / Query.Ref.evalZPolyReal a p

/-- Cleared-denominator substitution `a(p)^d * G(p, -b(p)/a(p)) ∈ ℤ[p]` (`d = G.length - 1`). -/
def substLinearCleared : ParamPoly → FmpzPoly → FmpzPoly → FmpzPoly
  | [], _, _ => zPolyZero
  | [g0], _, _ => g0
  | g0 :: gs, a, b =>
    zPolySub (zPolyMul (zPolyPow a gs.length) g0) (zPolyMul b (substLinearCleared gs a b))

end

/-- Exact root characterization for `a(p) * x + b(p) = 0` whenever `a(p) ≠ 0`. -/
public theorem linear_root_iff (a b : FmpzPoly) {p : CReal}
    (ha : Query.Ref.evalZPolyReal a p ≠ (0 : CReal)) (x : CReal) :
    evalParamPoly [b, a] p x = (0 : CReal) ↔ x = linearRoot a b p := by
  simp only [evalParamPoly, CReal.mul_zero, CReal.add_zero, linearRoot]
  have hcan : Query.Ref.evalZPolyReal a p * (Query.Ref.evalZPolyReal a p)⁻¹ = (1 : CReal) :=
    CReal.mul_inv_cancel ha
  rw [CReal.div_eq_mul_inv]
  constructor
  · intro h
    have h1 := congrArg (· * (Query.Ref.evalZPolyReal a p)⁻¹) h
    have h2 : (Query.Ref.evalZPolyReal b p + x * Query.Ref.evalZPolyReal a p) *
        (Query.Ref.evalZPolyReal a p)⁻¹ =
        Query.Ref.evalZPolyReal b p * (Query.Ref.evalZPolyReal a p)⁻¹ + x := by
      calc
        (Query.Ref.evalZPolyReal b p + x * Query.Ref.evalZPolyReal a p) *
            (Query.Ref.evalZPolyReal a p)⁻¹
            = Query.Ref.evalZPolyReal b p * (Query.Ref.evalZPolyReal a p)⁻¹ +
              x * (Query.Ref.evalZPolyReal a p * (Query.Ref.evalZPolyReal a p)⁻¹) := by grind
        _ = Query.Ref.evalZPolyReal b p * (Query.Ref.evalZPolyReal a p)⁻¹ + x := by
            rw [hcan]; grind
    rw [h2, CReal.zero_mul] at h1
    grind
  · intro hx
    rw [hx]
    calc
      Query.Ref.evalZPolyReal b p +
          (-Query.Ref.evalZPolyReal b p * (Query.Ref.evalZPolyReal a p)⁻¹) *
            Query.Ref.evalZPolyReal a p
          = Query.Ref.evalZPolyReal b p -
            Query.Ref.evalZPolyReal b p *
              (Query.Ref.evalZPolyReal a p * (Query.Ref.evalZPolyReal a p)⁻¹) := by grind
      _ = (0 : CReal) := by rw [hcan]; grind

/-- Exact cleared-denominator evaluation identity:
`evalZPolyReal (substLinearCleared G a b) p = a(p)^(G.length - 1) * G(p, linearRoot a b p)`. -/
public theorem evalZPolyReal_substLinearCleared (G : ParamPoly) (a b : FmpzPoly) {p : CReal}
    (ha : Query.Ref.evalZPolyReal a p ≠ (0 : CReal)) :
    Query.Ref.evalZPolyReal (substLinearCleared G a b) p =
      cRealPow (Query.Ref.evalZPolyReal a p) (G.length - 1) *
        evalParamPoly G p (linearRoot a b p) := by
  have har : Query.Ref.evalZPolyReal a p * linearRoot a b p = -Query.Ref.evalZPolyReal b p := by
    have h := (linear_root_iff a b ha (linearRoot a b p)).mpr rfl
    simp only [evalParamPoly, CReal.mul_zero, CReal.add_zero] at h
    grind
  induction G with
  | nil => simp [substLinearCleared, evalParamPoly, queryEvalZPolyReal_zero, CReal.mul_zero]
  | cons g0 gs ih =>
    cases gs with
    | nil =>
      simp only [substLinearCleared, evalParamPoly, List.length_singleton, Nat.sub_self,
        cRealPow, CReal.mul_zero, CReal.add_zero, CReal.one_mul]
    | cons g1 gs' =>
      simp only [substLinearCleared, evalParamPoly, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_mul, queryEvalZPolyReal_pow,
        queryEvalZPolyReal_mul, ih]
      simp only [cRealPow]
      let tailVal := Query.Ref.evalZPolyReal g1 p +
        linearRoot a b p * evalParamPoly gs' p (linearRoot a b p)
      have hterm : Query.Ref.evalZPolyReal b p *
          (cRealPow (Query.Ref.evalZPolyReal a p) gs'.length * tailVal) =
          -(Query.Ref.evalZPolyReal a p * linearRoot a b p) *
            (cRealPow (Query.Ref.evalZPolyReal a p) gs'.length * tailVal) := by
        rw [har]; grind
      change cRealPow (Query.Ref.evalZPolyReal a p) (gs'.length + 1) *
            Query.Ref.evalZPolyReal g0 p -
          Query.Ref.evalZPolyReal b p *
            (cRealPow (Query.Ref.evalZPolyReal a p) gs'.length * tailVal) =
          Query.Ref.evalZPolyReal a p * cRealPow (Query.Ref.evalZPolyReal a p) gs'.length *
            (Query.Ref.evalZPolyReal g0 p + linearRoot a b p * tailVal)
      rw [hterm]
      simp only [cRealPow]
      grind

private theorem cReal_pow_pos_of_pos {x : CReal} (hx : (0 : CReal) < x) (k : Nat) :
    (0 : CReal) < cRealPow x k := by
  induction k with
  | zero => exact CReal.zero_lt_one
  | succ m ih => exact cReal_mul_pos hx ih

private theorem cReal_pow_neg_sign {x : CReal} (hx : x < (0 : CReal)) (k : Nat) :
    (k % 2 = 0 → (0 : CReal) < cRealPow x k) ∧
    (k % 2 ≠ 0 → cRealPow x k < (0 : CReal)) := by
  induction k with
  | zero => exact ⟨fun _ => CReal.zero_lt_one, fun h => absurd rfl h⟩
  | succ m ih =>
    constructor
    · intro hmod
      have hm : m % 2 ≠ 0 := by omega
      have hneg : cRealPow x m < (0 : CReal) := ih.2 hm
      have h1 : (0 : CReal) < -x := by grind
      have h2 : (0 : CReal) < -cRealPow x m := by grind
      have h3 := cReal_mul_pos h1 h2
      simp only [cRealPow]; grind
    · intro hmod
      have hm : m % 2 = 0 := by omega
      have hpos : (0 : CReal) < cRealPow x m := ih.1 hm
      have h1 : (0 : CReal) < -x := by grind
      have h3 := cReal_mul_pos h1 hpos
      simp only [cRealPow]; grind

private theorem cReal_same_sign_pow {x y : CReal} (k : Nat)
    (hx : x ≠ (0 : CReal)) (hy : y ≠ (0 : CReal))
    (hpos : (0 : CReal) < x ↔ (0 : CReal) < y) :
    ((0 : CReal) < cRealPow x k ↔ (0 : CReal) < cRealPow y k) ∧
    (cRealPow x k < (0 : CReal) ↔ cRealPow y k < (0 : CReal)) := by
  by_cases hx0 : (0 : CReal) < x
  · have hy0 : (0 : CReal) < y := hpos.mp hx0
    have hpx := cReal_pow_pos_of_pos hx0 k
    have hpy := cReal_pow_pos_of_pos hy0 k
    exact ⟨⟨fun _ => hpy, fun _ => hpx⟩, ⟨fun h => by grind, fun h => by grind⟩⟩
  · have hxn : x < (0 : CReal) := by grind
    have hyn : y < (0 : CReal) := by grind
    by_cases hmod : k % 2 = 0
    · have hpx := (cReal_pow_neg_sign hxn k).1 hmod
      have hpy := (cReal_pow_neg_sign hyn k).1 hmod
      exact ⟨⟨fun _ => hpy, fun _ => hpx⟩, ⟨fun h => by grind, fun h => by grind⟩⟩
    · have hpx := (cReal_pow_neg_sign hxn k).2 hmod
      have hpy := (cReal_pow_neg_sign hyn k).2 hmod
      exact ⟨⟨fun h => by grind, fun h => by grind⟩, ⟨fun _ => hpy, fun _ => hpx⟩⟩

private theorem cReal_mul_sign_iff {s1 s2 u1 u2 : CReal}
    (hs_pos : (0 : CReal) < s1 ↔ (0 : CReal) < s2)
    (hs_neg : s1 < (0 : CReal) ↔ s2 < (0 : CReal))
    (hs1_ne : s1 ≠ (0 : CReal)) (_hs2_ne : s2 ≠ (0 : CReal))
    (hp_pos : (0 : CReal) < s1 * u1 ↔ (0 : CReal) < s2 * u2)
    (hp_neg : s1 * u1 < (0 : CReal) ↔ s2 * u2 < (0 : CReal)) :
    ((0 : CReal) < u1 ↔ (0 : CReal) < u2) ∧ (u1 < (0 : CReal) ↔ u2 < (0 : CReal)) := by
  have _ := hs1_ne
  have helper : ∀ {s u : CReal}, (0 : CReal) < s →
      ((0 : CReal) < s * u ↔ (0 : CReal) < u) ∧ (s * u < (0 : CReal) ↔ u < (0 : CReal)) := by
    intro s u hs
    have hinv : (0 : CReal) < s⁻¹ := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := s)).mpr hs
    have hcan : s⁻¹ * s = (1 : CReal) := CReal.inv_mul_cancel hs.2.symm
    constructor
    · constructor
      · intro hsu
        have h := cReal_mul_pos hinv hsu
        rw [← CReal.mul_assoc, hcan, CReal.one_mul] at h; exact h
      · exact fun hu => cReal_mul_pos hs hu
    · constructor
      · intro hsu
        have h := cReal_mul_pos hinv (show (0 : CReal) < -(s * u) by grind)
        have heq : s⁻¹ * -(s * u) = -u := by
          rw [CReal.mul_neg, ← CReal.mul_assoc, hcan, CReal.one_mul]
        rw [heq] at h; grind
      · intro hu
        have h := cReal_mul_pos hs (show (0 : CReal) < -u by grind)
        rw [CReal.mul_neg] at h; grind
  have helperNeg : ∀ {s u : CReal}, s < (0 : CReal) →
      ((0 : CReal) < s * u ↔ u < (0 : CReal)) ∧ (s * u < (0 : CReal) ↔ (0 : CReal) < u) := by
    intro s u hs
    have hns : (0 : CReal) < -s := by grind
    have h := helper hns (u := u)
    rw [CReal.neg_mul] at h
    constructor
    · constructor
      · intro h1; exact h.2.mp (by grind)
      · intro h1; have := h.2.mpr h1; grind
    · constructor
      · intro h1; exact h.1.mp (by grind)
      · intro h1; have := h.1.mpr h1; grind
  by_cases hs1 : (0 : CReal) < s1
  · have hs2 : (0 : CReal) < s2 := hs_pos.mp hs1
    have h1 := helper hs1 (u := u1)
    have h2 := helper hs2 (u := u2)
    exact ⟨by rw [← h1.1, ← h2.1]; exact hp_pos, by rw [← h1.2, ← h2.2]; exact hp_neg⟩
  · have hs1n : s1 < (0 : CReal) := by grind
    have hs2n : s2 < (0 : CReal) := hs_neg.mp hs1n
    have h1 := helperNeg hs1n (u := u1)
    have h2 := helperNeg hs2n (u := u2)
    exact ⟨by rw [← h1.2, ← h2.2]; exact hp_neg, by rw [← h1.1, ← h2.1]; exact hp_pos⟩

/-- **Parametric Degree-1 Side-Inequality Invariance**: if `a` and `substLinearCleared G a b`
lie in `barriers`, then on every barrier-free closed interval `[u, v]`, `G(p, -b(p)/a(p))`
keeps strict constant nonzero sign (`> 0` and `< 0` both invariant). -/
public theorem linear_side_ineq_invariant
    (a b : FmpzPoly) (G : ParamPoly) (barriers : List FmpzPoly)
    (ha : a ∈ barriers) (hG : substLinearCleared G a b ∈ barriers)
    {u v : CReal} (huv : u < v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros barriers x) :
    ((0 : CReal) < evalParamPoly G u (linearRoot a b u) ↔
     (0 : CReal) < evalParamPoly G v (linearRoot a b v)) ∧
    (evalParamPoly G u (linearRoot a b u) < (0 : CReal) ↔
     evalParamPoly G v (linearRoot a b v) < (0 : CReal)) := by
  have hsa := evalZPolyReal_sign_invariant_on_barrier_free ha huv hno
  have hsG := evalZPolyReal_sign_invariant_on_barrier_free hG huv hno
  have hpow := cReal_same_sign_pow (G.length - 1) hsa.1 hsa.2.1 hsa.2.2.1
  have hu := evalZPolyReal_substLinearCleared G a b hsa.1
  have hv := evalZPolyReal_substLinearCleared G a b hsa.2.1
  have hpow_ne_u : cRealPow (Query.Ref.evalZPolyReal a u) (G.length - 1) ≠ (0 : CReal) := by
    by_cases hp : (0 : CReal) < Query.Ref.evalZPolyReal a u
    · exact (cReal_pow_pos_of_pos hp _).2.symm
    · have hn : Query.Ref.evalZPolyReal a u < (0 : CReal) := by grind
      by_cases hm : (G.length - 1) % 2 = 0
      · exact ((cReal_pow_neg_sign hn _).1 hm).2.symm
      · exact ((cReal_pow_neg_sign hn _).2 hm).2
  have hpow_ne_v : cRealPow (Query.Ref.evalZPolyReal a v) (G.length - 1) ≠ (0 : CReal) := by
    by_cases hp : (0 : CReal) < Query.Ref.evalZPolyReal a v
    · exact (cReal_pow_pos_of_pos hp _).2.symm
    · have hn : Query.Ref.evalZPolyReal a v < (0 : CReal) := by grind
      by_cases hm : (G.length - 1) % 2 = 0
      · exact ((cReal_pow_neg_sign hn _).1 hm).2.symm
      · exact ((cReal_pow_neg_sign hn _).2 hm).2
  apply cReal_mul_sign_iff hpow.1 hpow.2 hpow_ne_u hpow_ne_v
  · rw [← hu, ← hv]; exact hsG.2.2.1
  · rw [← hu, ← hv]; exact hsG.2.2.2.1

/-- **Unconditional `BarrierOk` for Parametric Degree-1 Systems**: if `ValidAt prog p` holds
iff `a(p) * x + b(p) = 0` has a unique real root satisfying side inequalities `G(p, x) > 0`
for all `G ∈ sideGs`, and `a` plus all `substLinearCleared G a b` lie in `barriers`, then
`BarrierOk barriers prog` holds unconditionally. -/
public theorem barrierOk_of_linear_family
    (a b : FmpzPoly) (sideGs : List ParamPoly) (barriers : List FmpzPoly)
    (prog : CReal → GExpr GTy.denote .set)
    (ha : a ∈ barriers)
    (hSides : ∀ G ∈ sideGs, substLinearCleared G a b ∈ barriers)
    (hChar : ∀ p : CReal, ValidAt prog p ↔
      ∃ x : CReal, evalParamPoly [b, a] p x = (0 : CReal) ∧
        (∀ y : CReal, evalParamPoly [b, a] p y = (0 : CReal) → y = x) ∧
        ∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p x) :
    BarrierOk barriers prog := by
  intro u v huv hno
  have hsa := evalZPolyReal_sign_invariant_on_barrier_free ha huv hno
  rw [hChar u, hChar v]
  constructor
  · rintro ⟨xu, hxu, _, hGu⟩
    have hxeq : xu = linearRoot a b u := (linear_root_iff a b hsa.1 xu).mp hxu
    subst hxeq
    refine ⟨linearRoot a b v, (linear_root_iff a b hsa.2.1 _).mpr rfl,
      fun y hy => (linear_root_iff a b hsa.2.1 y).mp hy, fun G hG => ?_⟩
    exact (linear_side_ineq_invariant a b G barriers ha (hSides G hG) huv hno).1.mp (hGu G hG)
  · rintro ⟨xv, hxv, _, hGv⟩
    have hxeq : xv = linearRoot a b v := (linear_root_iff a b hsa.2.1 xv).mp hxv
    subst hxeq
    refine ⟨linearRoot a b u, (linear_root_iff a b hsa.1 _).mpr rfl,
      fun y hy => (linear_root_iff a b hsa.1 y).mp hy, fun G hG => ?_⟩
    exact (linear_side_ineq_invariant a b G barriers ha (hSides G hG) huv hno).1.mpr (hGv G hG)

/-! ## 5. Parametric Degree-2 Families (`a(p) * x^2 + b(p) * x + c(p) = 0`) -/

@[expose] public section

/-- Exact quadratic discriminant `Δ(p) = b(p)^2 - 4 * a(p) * c(p) ∈ ℤ[p]`. -/
def quadDisc (a b c : FmpzPoly) : FmpzPoly :=
  zPolySub (zPolyMul b b) (zPolyScale 4 (zPolyMul a c))

/-- Parametric quadratic polynomial `c(p) + b(p) * x + a(p) * x^2`. -/
def quadParamPoly (a b c : FmpzPoly) : ParamPoly := [c, b, a]

/-- Minus-branch quadratic root `(-b(p) - √Δ(p)) / (2 * a(p))`. -/
noncomputable def quadRootMinus (a b c : FmpzPoly) (p : CReal) : CReal :=
  (-Query.Ref.evalZPolyReal b p - cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p)) /
    ((2 : CReal) * Query.Ref.evalZPolyReal a p)

/-- Plus-branch quadratic root `(-b(p) + √Δ(p)) / (2 * a(p))`. -/
noncomputable def quadRootPlus (a b c : FmpzPoly) (p : CReal) : CReal :=
  (-Query.Ref.evalZPolyReal b p + cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p)) /
    ((2 : CReal) * Query.Ref.evalZPolyReal a p)

/-- Smaller real root `min(quadRootMinus, quadRootPlus)` when `a(p) ≠ 0, Δ(p) > 0`. -/
noncomputable def quadRootLo (a b c : FmpzPoly) (p : CReal) : CReal :=
  haveI := Classical.propDecidable
  if (0 : CReal) < Query.Ref.evalZPolyReal a p then quadRootMinus a b c p
  else quadRootPlus a b c p

/-- Larger real root `max(quadRootMinus, quadRootPlus)` when `a(p) ≠ 0, Δ(p) > 0`. -/
noncomputable def quadRootHi (a b c : FmpzPoly) (p : CReal) : CReal :=
  haveI := Classical.propDecidable
  if (0 : CReal) < Query.Ref.evalZPolyReal a p then quadRootPlus a b c p
  else quadRootMinus a b c p

/-- Algebraic reduction of `G(p, x)` modulo `a(p) * x^2 + b(p) * x + c(p) = 0`:
returns `(L0, L1)` such that `(2 * a(p))^G.length * G(p, x) = L0(p) + L1(p) * (2 * a(p) * x + b(p))`
at every root `x` of the quadratic. -/
def quadReduceG (a b c : FmpzPoly) : ParamPoly → FmpzPoly × FmpzPoly
  | [] => (zPolyZero, zPolyZero)
  | g0 :: gs =>
    let (u0, u1) := quadReduceG a b c gs
    let twoA := zPolyScale 2 a
    let disc := quadDisc a b c
    let L0 := zPolyAdd (zPolyMul (zPolyPow twoA (gs.length + 1)) g0)
      (zPolySub (zPolyMul u1 disc) (zPolyMul b u0))
    let L1 := zPolySub u0 (zPolyMul b u1)
    (L0, L1)

/-- Algebraic norm polynomial `N(p) = L0(p)^2 - L1(p)^2 * Δ(p) ∈ ℤ[p]` of `G(p, x)`
modulo `a(p) * x^2 + b(p) * x + c(p) = 0`. -/
def quadSideNorm (G : ParamPoly) (a b c : FmpzPoly) : FmpzPoly :=
  let (L0, L1) := quadReduceG a b c G
  zPolySub (zPolyMul L0 L0) (zPolyMul (zPolyMul L1 L1) (quadDisc a b c))

end

private theorem evalZPolyReal_quadDisc (a b c : FmpzPoly) (p : CReal) :
    Query.Ref.evalZPolyReal (quadDisc a b c) p =
      Query.Ref.evalZPolyReal b p * Query.Ref.evalZPolyReal b p -
        (4 : CReal) * Query.Ref.evalZPolyReal a p * Query.Ref.evalZPolyReal c p := by
  simp only [quadDisc, queryEvalZPolyReal_sub, queryEvalZPolyReal_mul, queryEvalZPolyReal_scale]
  have h4 : CReal.ofRat ((4 : Int) : Rat) = (4 : CReal) := rfl
  rw [h4]; grind

private theorem quad_complete_square (a b c : FmpzPoly) (p x : CReal) :
    ((2 : CReal) * Query.Ref.evalZPolyReal a p * x + Query.Ref.evalZPolyReal b p) *
      ((2 : CReal) * Query.Ref.evalZPolyReal a p * x + Query.Ref.evalZPolyReal b p) -
      Query.Ref.evalZPolyReal (quadDisc a b c) p =
      (4 : CReal) * Query.Ref.evalZPolyReal a p *
        evalParamPoly (quadParamPoly a b c) p x := by
  simp only [quadParamPoly, evalParamPoly, evalZPolyReal_quadDisc]
  grind

/-- **Negative Discriminant → Zero Real Roots**: if `Δ(p) < 0` and `a(p) ≠ 0`, then
`a(p) * x^2 + b(p) * x + c(p) = 0` has NO real root. -/
public theorem quad_no_real_root_of_disc_neg (a b c : FmpzPoly) {p : CReal}
    (hDisc : Query.Ref.evalZPolyReal (quadDisc a b c) p < (0 : CReal)) :
    ∀ x : CReal, evalParamPoly (quadParamPoly a b c) p x ≠ (0 : CReal) := by
  intro x hx
  have hcs := quad_complete_square a b c p x
  rw [hx, CReal.mul_zero] at hcs
  have hsq := CReal.sq_nonneg
    ((2 : CReal) * Query.Ref.evalZPolyReal a p * x + Query.Ref.evalZPolyReal b p)
  grind

private theorem quad_branch_t_eq (a b c : FmpzPoly) {p : CReal}
    (ha : Query.Ref.evalZPolyReal a p ≠ (0 : CReal)) :
    (2 : CReal) * Query.Ref.evalZPolyReal a p * quadRootPlus a b c p +
      Query.Ref.evalZPolyReal b p =
      cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p) ∧
    (2 : CReal) * Query.Ref.evalZPolyReal a p * quadRootMinus a b c p +
      Query.Ref.evalZPolyReal b p =
      -cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p) := by
  have h2a : (2 : CReal) * Query.Ref.evalZPolyReal a p ≠ (0 : CReal) := by
    intro h0
    rcases CReal.mul_eq_zero_iff.mp h0 with h2 | ha0
    · exact absurd h2 (by grind)
    · exact ha ha0
  have hcan : ((2 : CReal) * Query.Ref.evalZPolyReal a p) *
      ((2 : CReal) * Query.Ref.evalZPolyReal a p)⁻¹ = (1 : CReal) := CReal.mul_inv_cancel h2a
  constructor
  · simp only [quadRootPlus, CReal.div_eq_mul_inv]
    calc
      (2 : CReal) * Query.Ref.evalZPolyReal a p *
          ((-Query.Ref.evalZPolyReal b p + cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p)) *
            ((2 : CReal) * Query.Ref.evalZPolyReal a p)⁻¹) + Query.Ref.evalZPolyReal b p
          = (-Query.Ref.evalZPolyReal b p + cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p)) *
              (((2 : CReal) * Query.Ref.evalZPolyReal a p) *
                ((2 : CReal) * Query.Ref.evalZPolyReal a p)⁻¹) +
            Query.Ref.evalZPolyReal b p := by grind
      _ = cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p) := by rw [hcan]; grind
  · simp only [quadRootMinus, CReal.div_eq_mul_inv]
    calc
      (2 : CReal) * Query.Ref.evalZPolyReal a p *
          ((-Query.Ref.evalZPolyReal b p - cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p)) *
            ((2 : CReal) * Query.Ref.evalZPolyReal a p)⁻¹) + Query.Ref.evalZPolyReal b p
          = (-Query.Ref.evalZPolyReal b p - cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p)) *
              (((2 : CReal) * Query.Ref.evalZPolyReal a p) *
                ((2 : CReal) * Query.Ref.evalZPolyReal a p)⁻¹) +
            Query.Ref.evalZPolyReal b p := by grind
      _ = -cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p) := by rw [hcan]; grind

/-- **Positive Discriminant → Exact 2-Root Characterization**: when `a(p) ≠ 0` and `Δ(p) > 0`,
`quadRootMinus` and `quadRootPlus` are the exact two distinct real roots of
`a(p) * x^2 + b(p) * x + c(p) = 0`. -/
public theorem quad_roots_iff_of_disc_pos (a b c : FmpzPoly) {p : CReal}
    (ha : Query.Ref.evalZPolyReal a p ≠ (0 : CReal))
    (hDisc : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) p) :
    quadRootMinus a b c p ≠ quadRootPlus a b c p ∧
    quadRootLo a b c p < quadRootHi a b c p ∧
    (∀ x : CReal, evalParamPoly (quadParamPoly a b c) p x = (0 : CReal) ↔
      x = quadRootMinus a b c p ∨ x = quadRootPlus a b c p) ∧
    (∀ x : CReal, evalParamPoly (quadParamPoly a b c) p x = (0 : CReal) ↔
      x = quadRootLo a b c p ∨ x = quadRootHi a b c p) := by
  let A := Query.Ref.evalZPolyReal a p
  let B := Query.Ref.evalZPolyReal b p
  let D := Query.Ref.evalZPolyReal (quadDisc a b c) p
  let s := cSqrt D
  have hs_sq : s * s = D := cSqrt_mul_self hDisc.1
  have hs_pos : (0 : CReal) < s := by
    have hnn := cSqrt_nonneg D
    refine ⟨hnn, fun h0 => ?_⟩
    have : D = (0 : CReal) := by rw [← hs_sq, ← h0]; grind
    exact hDisc.2 this.symm
  have h2a_ne : (2 : CReal) * A ≠ (0 : CReal) := by
    intro h0
    rcases CReal.mul_eq_zero_iff.mp h0 with h2 | ha0
    · exact absurd h2 (by grind)
    · exact ha ha0
  have h4a_ne : (4 : CReal) * A ≠ (0 : CReal) := by
    intro h0
    rcases CReal.mul_eq_zero_iff.mp h0 with h4 | ha0
    · exact absurd h4 (by grind)
    · exact ha ha0
  have ht := quad_branch_t_eq a b c ha
  have hne : quadRootMinus a b c p ≠ quadRootPlus a b c p := by
    intro heq
    have h1 : (2 : CReal) * A * quadRootMinus a b c p + B =
        (2 : CReal) * A * quadRootPlus a b c p + B := by rw [heq]
    rw [ht.1, ht.2] at h1
    grind
  have hord : quadRootLo a b c p < quadRootHi a b c p := by
    unfold quadRootLo quadRootHi
    split
    · rename_i haPos
      have h2aPos : (0 : CReal) < (2 : CReal) * A := cReal_mul_pos (by grind) haPos
      have hdiff : quadRootPlus a b c p - quadRootMinus a b c p =
          ((2 : CReal) * s) / ((2 : CReal) * A) := by
        simp only [quadRootPlus, quadRootMinus, CReal.div_eq_mul_inv]
        grind
      have hdpos : (0 : CReal) < ((2 : CReal) * s) / ((2 : CReal) * A) :=
        cReal_div_pos (cReal_mul_pos (by grind) hs_pos) h2aPos
      grind
    · rename_i haNotPos
      have haNeg : A < (0 : CReal) := by grind
      have h2aPos : (0 : CReal) < -((2 : CReal) * A) := by grind
      have hdiff : quadRootMinus a b c p - quadRootPlus a b c p =
          ((2 : CReal) * s) / (-((2 : CReal) * A)) := by
        have hneg_inv : (-((2 : CReal) * A))⁻¹ = -(((2 : CReal) * A)⁻¹) := by
          have h1 := CReal.mul_inv_cancel h2a_ne
          have h2 := CReal.mul_inv_cancel (show -((2 : CReal) * A) ≠ (0 : CReal) by grind)
          have hmul : (-((2 : CReal) * A)) *
              ((-((2 : CReal) * A))⁻¹ - -(((2 : CReal) * A)⁻¹)) = (0 : CReal) := by
            rw [CReal.mul_sub, h2]
            have h3 : (-((2 : CReal) * A)) * (-(((2 : CReal) * A)⁻¹)) = (1 : CReal) := by
              rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, h1]
            rw [h3, CReal.sub_self]
          rcases CReal.mul_eq_zero_iff.mp hmul with h0 | hsub
          · exact absurd h0 (by grind)
          · exact CReal.sub_eq_zero_iff.mp hsub
        simp only [quadRootPlus, quadRootMinus, CReal.div_eq_mul_inv, hneg_inv]
        grind
      have hdpos : (0 : CReal) < ((2 : CReal) * s) / (-((2 : CReal) * A)) :=
        cReal_div_pos (cReal_mul_pos (by grind) hs_pos) h2aPos
      grind
  have hiff : ∀ x : CReal, evalParamPoly (quadParamPoly a b c) p x = (0 : CReal) ↔
      x = quadRootMinus a b c p ∨ x = quadRootPlus a b c p := by
    intro x
    have hcs := quad_complete_square a b c p x
    constructor
    · intro hx
      rw [hx, CReal.mul_zero] at hcs
      have hfac : ((2 : CReal) * A * x + B - s) * ((2 : CReal) * A * x + B + s) = (0 : CReal) := by
        calc
          ((2 : CReal) * A * x + B - s) * ((2 : CReal) * A * x + B + s)
              = ((2 : CReal) * A * x + B) * ((2 : CReal) * A * x + B) - s * s := by grind
          _ = (0 : CReal) := by rw [hs_sq]; exact hcs
      rcases CReal.mul_eq_zero_iff.mp hfac with hp | hm
      · right
        have hlin : (2 : CReal) * A * (x - quadRootPlus a b c p) = (0 : CReal) := by
          have := ht.1; grind
        rcases CReal.mul_eq_zero_iff.mp hlin with h0 | hsub
        · exact absurd h0 h2a_ne
        · exact CReal.sub_eq_zero_iff.mp hsub
      · left
        have hlin : (2 : CReal) * A * (x - quadRootMinus a b c p) = (0 : CReal) := by
          have := ht.2; grind
        rcases CReal.mul_eq_zero_iff.mp hlin with h0 | hsub
        · exact absurd h0 h2a_ne
        · exact CReal.sub_eq_zero_iff.mp hsub
    · rintro (rfl | rfl)
      · rw [ht.2] at hcs
        have hz : (4 : CReal) * A * evalParamPoly (quadParamPoly a b c) p (quadRootMinus a b c p) =
            (0 : CReal) := by
          rw [← hcs, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, hs_sq, CReal.sub_self]
        exact (CReal.mul_eq_zero_iff.mp hz).resolve_left h4a_ne
      · rw [ht.1] at hcs
        have hz : (4 : CReal) * A * evalParamPoly (quadParamPoly a b c) p (quadRootPlus a b c p) =
            (0 : CReal) := by
          rw [← hcs, hs_sq, CReal.sub_self]
        exact (CReal.mul_eq_zero_iff.mp hz).resolve_left h4a_ne
  refine ⟨hne, hord, hiff, fun x => ?_⟩
  rw [hiff x]
  unfold quadRootLo quadRootHi
  split
  · rfl
  · exact ⟨Or.symm, Or.symm⟩

/-- **Quadratic Root-Count & Branch-Ordering Invariance**: if `a` and `quadDisc a b c` lie
in `barriers`, then on every barrier-free closed interval `[u, v]`:
either `P(p, x) = 0` has `0` real roots everywhere on `[u, v]`, OR `P(p, x) = 0` has `2`
distinct real roots `quadRootLo < quadRootHi` everywhere on `[u, v]` with constant branch sign
ordering. -/
public theorem quad_root_count_invariant_on_barrier_free
    (a b c : FmpzPoly) (barriers : List FmpzPoly)
    (ha : a ∈ barriers) (hDisc : quadDisc a b c ∈ barriers)
    {u v : CReal} (huv : u < v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros barriers x) :
    (∀ x : CReal, u ≤ x → x ≤ v →
      ∀ r : CReal, evalParamPoly (quadParamPoly a b c) x r ≠ (0 : CReal)) ∨
    (∀ x : CReal, u ≤ x → x ≤ v →
      quadRootLo a b c x < quadRootHi a b c x ∧
      (∀ r : CReal, evalParamPoly (quadParamPoly a b c) x r = (0 : CReal) ↔
        r = quadRootLo a b c x ∨ r = quadRootHi a b c x)) := by
  have hsa := evalZPolyReal_sign_invariant_on_barrier_free ha huv hno
  have hsd := evalZPolyReal_sign_invariant_on_barrier_free hDisc huv hno
  by_cases hdu : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) u
  · right
    intro x hux hxv
    have hax : Query.Ref.evalZPolyReal a x ≠ (0 : CReal) :=
      fun h0 => hno x hux hxv ⟨a, ha, h0⟩
    have hdx : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) x := by
      by_cases hux_eq : u = x
      · rwa [← hux_eq]
      · have hlt : u < x := ⟨hux, hux_eq⟩
        exact (evalZPolyReal_same_sign_of_no_zero (quadDisc a b c) hlt
          (fun w huw hwx h0 => hno w huw (CReal.le_trans hwx hxv) ⟨quadDisc a b c, hDisc, h0⟩)).mp
          hdu
    have hqr := quad_roots_iff_of_disc_pos a b c hax hdx
    exact ⟨hqr.2.1, hqr.2.2.2⟩
  · left
    have hdu_neg : Query.Ref.evalZPolyReal (quadDisc a b c) u < (0 : CReal) := by grind
    intro x hux hxv
    have hdx_neg : Query.Ref.evalZPolyReal (quadDisc a b c) x < (0 : CReal) := by
      by_cases hux_eq : u = x
      · rwa [← hux_eq]
      · have hlt : u < x := ⟨hux, hux_eq⟩
        exact (evalZPolyReal_same_neg_of_no_zero (quadDisc a b c) hlt
          (fun w huw hwx h0 => hno w huw (CReal.le_trans hwx hxv) ⟨quadDisc a b c, hDisc, h0⟩)).mp
          hdu_neg
    exact quad_no_real_root_of_disc_neg a b c hdx_neg

/-- Exact algebraic reduction identity for `quadReduceG`:
at any root `x` of `a(p)*x^2 + b(p)*x + c(p) = 0`,
`(2*a(p))^G.length * G(p, x) = L0(p) + L1(p) * (2*a(p)*x + b(p))`. -/
public theorem evalZPolyReal_quadReduceG (a b c : FmpzPoly) (G : ParamPoly) {p x : CReal}
    (hx : evalParamPoly (quadParamPoly a b c) p x = (0 : CReal)) :
    let (L0, L1) := quadReduceG a b c G
    let A := Query.Ref.evalZPolyReal a p
    let B := Query.Ref.evalZPolyReal b p
    cRealPow ((2 : CReal) * A) G.length * evalParamPoly G p x =
      Query.Ref.evalZPolyReal L0 p + Query.Ref.evalZPolyReal L1 p * ((2 : CReal) * A * x + B) := by
  have htsq : ((2 : CReal) * Query.Ref.evalZPolyReal a p * x + Query.Ref.evalZPolyReal b p) *
      ((2 : CReal) * Query.Ref.evalZPolyReal a p * x + Query.Ref.evalZPolyReal b p) =
      Query.Ref.evalZPolyReal (quadDisc a b c) p := by
    have hcs := quad_complete_square a b c p x
    rw [hx, CReal.mul_zero] at hcs
    grind
  induction G with
  | nil =>
    simp [quadReduceG, evalParamPoly, queryEvalZPolyReal_zero, CReal.mul_zero,
      CReal.zero_mul, CReal.add_zero]
  | cons g0 gs ih =>
    simp only [quadReduceG, List.length_cons, evalParamPoly]
    dsimp only at ih ⊢
    rw [queryEvalZPolyReal_add, queryEvalZPolyReal_mul, queryEvalZPolyReal_pow,
      queryEvalZPolyReal_scale, queryEvalZPolyReal_sub, queryEvalZPolyReal_mul,
      queryEvalZPolyReal_mul, queryEvalZPolyReal_sub, queryEvalZPolyReal_mul]
    have h2 : CReal.ofRat ((2 : Int) : Rat) = (2 : CReal) := rfl
    rw [h2]
    let A := Query.Ref.evalZPolyReal a p
    let B := Query.Ref.evalZPolyReal b p
    let D := Query.Ref.evalZPolyReal (quadDisc a b c) p
    let t := (2 : CReal) * A * x + B
    let u0 := Query.Ref.evalZPolyReal (quadReduceG a b c gs).1 p
    let u1 := Query.Ref.evalZPolyReal (quadReduceG a b c gs).2 p
    have hstep : cRealPow ((2 : CReal) * A) (gs.length + 1) * (x * evalParamPoly gs p x) =
        (t - B) * (u0 + u1 * t) := by
      have htx : (2 : CReal) * A * x = t - B := by dsimp only [t]; grind
      calc
        cRealPow ((2 : CReal) * A) (gs.length + 1) * (x * evalParamPoly gs p x)
            = ((2 : CReal) * A * x) * (cRealPow ((2 : CReal) * A) gs.length *
                evalParamPoly gs p x) := by simp only [cRealPow]; grind
        _ = (t - B) * (u0 + u1 * t) := by rw [htx, ih]
    calc
      cRealPow ((2 : CReal) * A) (gs.length + 1) *
          (Query.Ref.evalZPolyReal g0 p + x * evalParamPoly gs p x)
          = cRealPow ((2 : CReal) * A) (gs.length + 1) * Query.Ref.evalZPolyReal g0 p +
            (t - B) * (u0 + u1 * t) := by rw [CReal.mul_add, hstep]
      _ = cRealPow ((2 : CReal) * A) (gs.length + 1) * Query.Ref.evalZPolyReal g0 p +
            (u1 * (t * t) - B * u0) + (u0 - B * u1) * t := by grind
      _ = cRealPow ((2 : CReal) * A) (gs.length + 1) * Query.Ref.evalZPolyReal g0 p +
            (u1 * D - B * u0) + (u0 - B * u1) * t := by rw [htsq]

private theorem quad_branch_norm_sign_invariant
    (L0 L1 disc : FmpzPoly) {u v : CReal} (huv : u < v)
    (hDiscPos : ∀ x : CReal, u ≤ x → x ≤ v → (0 : CReal) < Query.Ref.evalZPolyReal disc x)
    (hNormNe : ∀ x : CReal, u ≤ x → x ≤ v →
      Query.Ref.evalZPolyReal (zPolySub (zPolyMul L0 L0) (zPolyMul (zPolyMul L1 L1) disc)) x ≠
        (0 : CReal)) :
    let valPlus := fun x =>
      Query.Ref.evalZPolyReal L0 x +
        Query.Ref.evalZPolyReal L1 x * cSqrt (Query.Ref.evalZPolyReal disc x)
    let valMinus := fun x =>
      Query.Ref.evalZPolyReal L0 x -
        Query.Ref.evalZPolyReal L1 x * cSqrt (Query.Ref.evalZPolyReal disc x)
    ((0 : CReal) < valPlus u ↔ (0 : CReal) < valPlus v) ∧
    (valPlus u < (0 : CReal) ↔ valPlus v < (0 : CReal)) ∧
    ((0 : CReal) < valMinus u ↔ (0 : CReal) < valMinus v) ∧
    (valMinus u < (0 : CReal) ↔ valMinus v < (0 : CReal)) := by
  let N := zPolySub (zPolyMul L0 L0) (zPolyMul (zPolyMul L1 L1) disc)
  have hNeval : ∀ x : CReal, Query.Ref.evalZPolyReal N x =
      Query.Ref.evalZPolyReal L0 x * Query.Ref.evalZPolyReal L0 x -
        Query.Ref.evalZPolyReal L1 x * Query.Ref.evalZPolyReal L1 x *
          Query.Ref.evalZPolyReal disc x := by
    intro x
    simp only [N, queryEvalZPolyReal_sub, queryEvalZPolyReal_mul]
  have hNu_ne : Query.Ref.evalZPolyReal N u ≠ (0 : CReal) := hNormNe u (CReal.le_refl u) huv.1
  have hN_same_pos := evalZPolyReal_same_sign_of_no_zero N huv hNormNe
  have hN_same_neg := evalZPolyReal_same_neg_of_no_zero N huv hNormNe
  have hcasePos : ∀ (x : CReal), (0 : CReal) < Query.Ref.evalZPolyReal disc x →
      (0 : CReal) < Query.Ref.evalZPolyReal N x →
      let s := cSqrt (Query.Ref.evalZPolyReal disc x)
      ((0 : CReal) < Query.Ref.evalZPolyReal L0 x →
        (0 : CReal) < Query.Ref.evalZPolyReal L0 x + Query.Ref.evalZPolyReal L1 x * s ∧
        (0 : CReal) < Query.Ref.evalZPolyReal L0 x - Query.Ref.evalZPolyReal L1 x * s) ∧
      (Query.Ref.evalZPolyReal L0 x < (0 : CReal) →
        Query.Ref.evalZPolyReal L0 x + Query.Ref.evalZPolyReal L1 x * s < (0 : CReal) ∧
        Query.Ref.evalZPolyReal L0 x - Query.Ref.evalZPolyReal L1 x * s < (0 : CReal)) := by
    intro x hdx hNx
    have hsq : cSqrt (Query.Ref.evalZPolyReal disc x) * cSqrt (Query.Ref.evalZPolyReal disc x) =
        Query.Ref.evalZPolyReal disc x := cSqrt_mul_self hdx.1
    have hNx' := hNx; rw [hNeval x] at hNx'
    let l0 := Query.Ref.evalZPolyReal L0 x
    let l1 := Query.Ref.evalZPolyReal L1 x
    let s := cSqrt (Query.Ref.evalZPolyReal disc x)
    have hprod : (l0 + l1 * s) * (l0 - l1 * s) = l0 * l0 - l1 * l1 * (s * s) := by grind
    rw [hsq] at hprod
    refine ⟨fun hl0 => ⟨?_, ?_⟩, fun hl0 => ⟨?_, ?_⟩⟩
    · apply Classical.byContradiction; intro hle
      have h1 : l0 ≤ -(l1 * s) := by grind
      have hmul := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hl0.1)
        (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hl0.1 h1))
      have hsq2 : (-(l1 * s)) * (-(l1 * s)) = l1 * l1 * (s * s) := by grind
      rw [hsq2, hsq] at hmul; grind
    · apply Classical.byContradiction; intro hle
      have h1 : l0 ≤ l1 * s := by grind
      have hmul := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hl0.1)
        (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hl0.1 h1))
      have hsq2 : (l1 * s) * (l1 * s) = l1 * l1 * (s * s) := by grind
      rw [hsq2, hsq] at hmul; grind
    · apply Classical.byContradiction; intro hge
      have h1 : -l0 ≤ l1 * s := by grind
      have hnl0 : (0 : CReal) < -l0 := by grind
      have hmul := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hnl0.1)
        (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hnl0.1 h1))
      have hsq2 : (l1 * s) * (l1 * s) = l1 * l1 * (s * s) := by grind
      rw [hsq2, hsq] at hmul; grind
    · apply Classical.byContradiction; intro hge
      have h1 : -l0 ≤ -(l1 * s) := by grind
      have hnl0 : (0 : CReal) < -l0 := by grind
      have hmul := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hnl0.1)
        (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hnl0.1 h1))
      have hsq2 : (-(l1 * s)) * (-(l1 * s)) = l1 * l1 * (s * s) := by grind
      rw [hsq2, hsq] at hmul; grind
  have hcaseNeg : ∀ (x : CReal), (0 : CReal) < Query.Ref.evalZPolyReal disc x →
      Query.Ref.evalZPolyReal N x < (0 : CReal) →
      let s := cSqrt (Query.Ref.evalZPolyReal disc x)
      ((0 : CReal) < Query.Ref.evalZPolyReal L1 x →
        (0 : CReal) < Query.Ref.evalZPolyReal L0 x + Query.Ref.evalZPolyReal L1 x * s ∧
        Query.Ref.evalZPolyReal L0 x - Query.Ref.evalZPolyReal L1 x * s < (0 : CReal)) ∧
      (Query.Ref.evalZPolyReal L1 x < (0 : CReal) →
        Query.Ref.evalZPolyReal L0 x + Query.Ref.evalZPolyReal L1 x * s < (0 : CReal) ∧
        (0 : CReal) < Query.Ref.evalZPolyReal L0 x - Query.Ref.evalZPolyReal L1 x * s) := by
    intro x hdx hNx
    have hsq : cSqrt (Query.Ref.evalZPolyReal disc x) * cSqrt (Query.Ref.evalZPolyReal disc x) =
        Query.Ref.evalZPolyReal disc x := cSqrt_mul_self hdx.1
    have hs_pos : (0 : CReal) < cSqrt (Query.Ref.evalZPolyReal disc x) := by
      refine ⟨cSqrt_nonneg _, fun h0 => ?_⟩
      have : Query.Ref.evalZPolyReal disc x = (0 : CReal) := by rw [← hsq, ← h0]; grind
      exact hdx.2 this.symm
    have hNx' := hNx; rw [hNeval x] at hNx'
    let l0 := Query.Ref.evalZPolyReal L0 x
    let l1 := Query.Ref.evalZPolyReal L1 x
    let s := cSqrt (Query.Ref.evalZPolyReal disc x)
    refine ⟨fun hl1 => ⟨?_, ?_⟩, fun hl1 => ⟨?_, ?_⟩⟩
    · apply Classical.byContradiction; intro hle
      have hpos : (0 : CReal) < l1 * s := cReal_mul_pos hl1 hs_pos
      have h1 : l1 * s ≤ -l0 := by grind
      have hmul := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hpos.1)
        (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hpos.1 h1))
      have hsq2 : (l1 * s) * (l1 * s) = l1 * l1 * (s * s) := by grind
      rw [hsq2, hsq] at hmul; grind
    · apply Classical.byContradiction; intro hge
      have hpos : (0 : CReal) < l1 * s := cReal_mul_pos hl1 hs_pos
      have h1 : l1 * s ≤ l0 := by grind
      have hmul := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hpos.1)
        (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hpos.1 h1))
      have hsq2 : (l1 * s) * (l1 * s) = l1 * l1 * (s * s) := by grind
      rw [hsq2, hsq] at hmul; grind
    · apply Classical.byContradiction; intro hge
      have hpos : (0 : CReal) < -(l1 * s) := by
        have := cReal_mul_pos (show (0 : CReal) < -l1 by grind) hs_pos; rw [CReal.neg_mul] at this
        exact this
      have h1 : -(l1 * s) ≤ l0 := by grind
      have hmul := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hpos.1)
        (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hpos.1 h1))
      have hsq2 : (-(l1 * s)) * (-(l1 * s)) = l1 * l1 * (s * s) := by grind
      rw [hsq2, hsq] at hmul; grind
    · apply Classical.byContradiction; intro hle
      have hpos : (0 : CReal) < -(l1 * s) := by
        have := cReal_mul_pos (show (0 : CReal) < -l1 by grind) hs_pos; rw [CReal.neg_mul] at this
        exact this
      have h1 : -(l1 * s) ≤ -l0 := by grind
      have hmul := CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hpos.1)
        (CReal.mul_le_mul_of_nonneg_right h1 (CReal.le_trans hpos.1 h1))
      have hsq2 : (-(l1 * s)) * (-(l1 * s)) = l1 * l1 * (s * s) := by grind
      rw [hsq2, hsq] at hmul; grind
  by_cases hNu : (0 : CReal) < Query.Ref.evalZPolyReal N u
  · have hNv : (0 : CReal) < Query.Ref.evalZPolyReal N v := hN_same_pos.mp hNu
    have hL0_no : ∀ x : CReal, u ≤ x → x ≤ v → Query.Ref.evalZPolyReal L0 x ≠ (0 : CReal) := by
      intro x hux hxv h0
      have hNx : (0 : CReal) < Query.Ref.evalZPolyReal N x := by
        by_cases heq : u = x
        · rwa [← heq]
        · exact (evalZPolyReal_same_sign_of_no_zero N ⟨hux, heq⟩
            (fun w huw hwx => hNormNe w huw (CReal.le_trans hwx hxv))).mp hNu
      rw [hNeval x, h0] at hNx
      have hsq := CReal.sq_nonneg (Query.Ref.evalZPolyReal L1 x)
      have hprod := CReal.mul_nonneg hsq (hDiscPos x hux hxv).1
      grind
    have hL0_pos := evalZPolyReal_same_sign_of_no_zero L0 huv hL0_no
    have hL0_ne_u := hL0_no u (CReal.le_refl u) huv.1
    have hcu := hcasePos u (hDiscPos u (CReal.le_refl u) huv.1) hNu
    have hcv := hcasePos v (hDiscPos v huv.1 (CReal.le_refl v)) hNv
    by_cases hl0u : (0 : CReal) < Query.Ref.evalZPolyReal L0 u
    · have hl0v := hL0_pos.mp hl0u
      have hu' := hcu.1 hl0u; have hv' := hcv.1 hl0v
      exact ⟨⟨fun _ => hv'.1, fun _ => hu'.1⟩, ⟨fun h => by grind, fun h => by grind⟩,
             ⟨fun _ => hv'.2, fun _ => hu'.2⟩, ⟨fun h => by grind, fun h => by grind⟩⟩
    · have hl0un : Query.Ref.evalZPolyReal L0 u < (0 : CReal) := by grind
      have hl0vn : Query.Ref.evalZPolyReal L0 v < (0 : CReal) :=
        (evalZPolyReal_same_neg_of_no_zero L0 huv hL0_no).mp hl0un
      have hu' := hcu.2 hl0un; have hv' := hcv.2 hl0vn
      exact ⟨⟨fun h => by grind, fun h => by grind⟩, ⟨fun _ => hv'.1, fun _ => hu'.1⟩,
             ⟨fun h => by grind, fun h => by grind⟩, ⟨fun _ => hv'.2, fun _ => hu'.2⟩⟩
  · have hNu_neg : Query.Ref.evalZPolyReal N u < (0 : CReal) := by grind
    have hNv_neg : Query.Ref.evalZPolyReal N v < (0 : CReal) := hN_same_neg.mp hNu_neg
    have hL1_no : ∀ x : CReal, u ≤ x → x ≤ v → Query.Ref.evalZPolyReal L1 x ≠ (0 : CReal) := by
      intro x hux hxv h0
      have hNx : Query.Ref.evalZPolyReal N x < (0 : CReal) := by
        by_cases heq : u = x
        · rwa [← heq]
        · exact (evalZPolyReal_same_neg_of_no_zero N ⟨hux, heq⟩
            (fun w huw hwx => hNormNe w huw (CReal.le_trans hwx hxv))).mp hNu_neg
      rw [hNeval x, h0] at hNx
      have hsq := CReal.sq_nonneg (Query.Ref.evalZPolyReal L0 x)
      grind
    have hL1_pos := evalZPolyReal_same_sign_of_no_zero L1 huv hL1_no
    have hL1_ne_u := hL1_no u (CReal.le_refl u) huv.1
    have hcu := hcaseNeg u (hDiscPos u (CReal.le_refl u) huv.1) hNu_neg
    have hcv := hcaseNeg v (hDiscPos v huv.1 (CReal.le_refl v)) hNv_neg
    by_cases hl1u : (0 : CReal) < Query.Ref.evalZPolyReal L1 u
    · have hl1v := hL1_pos.mp hl1u
      have hu' := hcu.1 hl1u; have hv' := hcv.1 hl1v
      exact ⟨⟨fun _ => hv'.1, fun _ => hu'.1⟩, ⟨fun h => by grind, fun h => by grind⟩,
             ⟨fun h => by grind, fun h => by grind⟩, ⟨fun _ => hv'.2, fun _ => hu'.2⟩⟩
    · have hl1un : Query.Ref.evalZPolyReal L1 u < (0 : CReal) := by grind
      have hl1vn : Query.Ref.evalZPolyReal L1 v < (0 : CReal) :=
        (evalZPolyReal_same_neg_of_no_zero L1 huv hL1_no).mp hl1un
      have hu' := hcu.2 hl1un; have hv' := hcv.2 hl1vn
      exact ⟨⟨fun h => by grind, fun h => by grind⟩, ⟨fun _ => hv'.1, fun _ => hu'.1⟩,
             ⟨fun _ => hv'.2, fun _ => hu'.2⟩, ⟨fun h => by grind, fun h => by grind⟩⟩

/-- **Sylvester Resultant Controls the Quadratic Side Norm**: if `a(p) ≠ 0`, `Δ(p) > 0`, and
`Res_x(a x^2 + b x + c, G)(p) ≠ 0`, then `quadSideNorm G a b c` is nonzero at `p`. -/
public theorem quadSideNorm_ne_zero_of_resultant_ne_zero
    (a b c : FmpzPoly) (G : ParamPoly) (hG : G ≠ []) {p : CReal}
    (ha : Query.Ref.evalZPolyReal a p ≠ (0 : CReal))
    (hDisc : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) p)
    (hRes : Query.Ref.evalZPolyReal (paramResultant (quadParamPoly a b c) G) p ≠ (0 : CReal)) :
    Query.Ref.evalZPolyReal (quadSideNorm G a b c) p ≠ (0 : CReal) := by
  intro hN0
  unfold quadSideNorm at hN0
  rw [queryEvalZPolyReal_sub, queryEvalZPolyReal_mul, queryEvalZPolyReal_mul,
    queryEvalZPolyReal_mul] at hN0
  let L0 := Query.Ref.evalZPolyReal (quadReduceG a b c G).1 p
  let L1 := Query.Ref.evalZPolyReal (quadReduceG a b c G).2 p
  let s := cSqrt (Query.Ref.evalZPolyReal (quadDisc a b c) p)
  have hsq : s * s = Query.Ref.evalZPolyReal (quadDisc a b c) p := cSqrt_mul_self hDisc.1
  have hfac : (L0 + L1 * s) * (L0 - L1 * s) = (0 : CReal) := by
    calc
      (L0 + L1 * s) * (L0 - L1 * s) = L0 * L0 - L1 * L1 * (s * s) := by grind
      _ = (0 : CReal) := by rw [hsq]; exact hN0
  have hqr := quad_roots_iff_of_disc_pos a b c ha hDisc
  have ht := quad_branch_t_eq a b c ha
  have h2a_pow_ne :
      cRealPow ((2 : CReal) * Query.Ref.evalZPolyReal a p) G.length ≠ (0 : CReal) := by
    have h2a : (2 : CReal) * Query.Ref.evalZPolyReal a p ≠ (0 : CReal) := by
      intro h0
      rcases CReal.mul_eq_zero_iff.mp h0 with h2 | ha0
      · exact absurd h2 (by grind)
      · exact ha ha0
    clear hfac hN0 hqr ht
    induction G.length with
    | zero => exact CReal.one_ne_zero
    | succ k ih =>
      simp only [cRealPow]
      intro h0
      rcases CReal.mul_eq_zero_iff.mp h0 with h1 | h2
      · exact h2a h1
      · exact ih h2
  have hPne : quadParamPoly a b c ≠ [] := by simp [quadParamPoly]
  have hdeg : 1 ≤ ((quadParamPoly a b c).length - 1) + (G.length - 1) := by
    simp [quadParamPoly]; omega
  rcases CReal.mul_eq_zero_iff.mp hfac with hp | hm
  · have hrt : evalParamPoly (quadParamPoly a b c) p (quadRootPlus a b c p) = (0 : CReal) :=
      (hqr.2.2.1 (quadRootPlus a b c p)).mpr (Or.inr rfl)
    have hred := evalZPolyReal_quadReduceG a b c G hrt
    dsimp only at hred
    rw [ht.1] at hred
    have hmul0 : cRealPow ((2 : CReal) * Query.Ref.evalZPolyReal a p) G.length *
        evalParamPoly G p (quadRootPlus a b c p) = (0 : CReal) := by
      rw [hred]; exact hp
    have hG0 : evalParamPoly G p (quadRootPlus a b c p) = (0 : CReal) :=
      (CReal.mul_eq_zero_iff.mp hmul0).resolve_left h2a_pow_ne
    exact no_common_root_of_resultant_ne_zero (quadParamPoly a b c) G hPne hG hdeg hRes
      (quadRootPlus a b c p) ⟨hrt, hG0⟩
  · have hrt : evalParamPoly (quadParamPoly a b c) p (quadRootMinus a b c p) = (0 : CReal) :=
      (hqr.2.2.1 (quadRootMinus a b c p)).mpr (Or.inl rfl)
    have hred := evalZPolyReal_quadReduceG a b c G hrt
    dsimp only at hred
    rw [ht.2] at hred
    have hmul0 : cRealPow ((2 : CReal) * Query.Ref.evalZPolyReal a p) G.length *
        evalParamPoly G p (quadRootMinus a b c p) = (0 : CReal) := by
      rw [hred]; grind
    have hG0 : evalParamPoly G p (quadRootMinus a b c p) = (0 : CReal) :=
      (CReal.mul_eq_zero_iff.mp hmul0).resolve_left h2a_pow_ne
    exact no_common_root_of_resultant_ne_zero (quadParamPoly a b c) G hPne hG hdeg hRes
      (quadRootMinus a b c p) ⟨hrt, hG0⟩

/-- **Parametric Degree-2 Side-Inequality Invariance via Sylvester Resultant**:
if `a`, `quadDisc a b c`, and `paramResultant (quadParamPoly a b c) G` all lie in `barriers`,
then on any barrier-free closed interval `[u, v]` where `Δ(u) > 0`, the strict signs of
`G(p, quadRootLo)` and `G(p, quadRootHi)` (as well as `quadRootMinus` and `quadRootPlus`)
are invariant across `[u, v]`. -/
public theorem quad_side_ineq_invariant_of_resultant
    (a b c : FmpzPoly) (G : ParamPoly) (hGne : G ≠ []) (barriers : List FmpzPoly)
    (ha : a ∈ barriers) (hDisc : quadDisc a b c ∈ barriers)
    (hRes : paramResultant (quadParamPoly a b c) G ∈ barriers)
    {u v : CReal} (huv : u < v)
    (hno : ∀ x : CReal, u ≤ x → x ≤ v → ¬ PolyZeros barriers x)
    (hdu : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) u) :
    ((0 : CReal) < evalParamPoly G u (quadRootPlus a b c u) ↔
     (0 : CReal) < evalParamPoly G v (quadRootPlus a b c v)) ∧
    ((0 : CReal) < evalParamPoly G u (quadRootMinus a b c u) ↔
     (0 : CReal) < evalParamPoly G v (quadRootMinus a b c v)) ∧
    ((0 : CReal) < evalParamPoly G u (quadRootLo a b c u) ↔
     (0 : CReal) < evalParamPoly G v (quadRootLo a b c v)) ∧
    ((0 : CReal) < evalParamPoly G u (quadRootHi a b c u) ↔
     (0 : CReal) < evalParamPoly G v (quadRootHi a b c v)) := by
  have hsa := evalZPolyReal_sign_invariant_on_barrier_free ha huv hno
  have hsd := evalZPolyReal_sign_invariant_on_barrier_free hDisc huv hno
  have hdv : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) v := hsd.2.2.1.mp hdu
  have hDiscAll : ∀ x : CReal, u ≤ x → x ≤ v →
      (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) x := by
    intro x hux hxv
    by_cases heq : u = x
    · rwa [← heq]
    · exact (evalZPolyReal_same_sign_of_no_zero (quadDisc a b c) ⟨hux, heq⟩
        (fun w huw hwx h0 => hno w huw (CReal.le_trans hwx hxv) ⟨quadDisc a b c, hDisc, h0⟩)).mp hdu
  have hNormAll : ∀ x : CReal, u ≤ x → x ≤ v →
      Query.Ref.evalZPolyReal (quadSideNorm G a b c) x ≠ (0 : CReal) := by
    intro x hux hxv
    apply quadSideNorm_ne_zero_of_resultant_ne_zero a b c G hGne
    · exact fun h0 => hno x hux hxv ⟨a, ha, h0⟩
    · exact hDiscAll x hux hxv
    · exact fun h0 => hno x hux hxv ⟨paramResultant (quadParamPoly a b c) G, hRes, h0⟩
  have hbn := quad_branch_norm_sign_invariant
    (quadReduceG a b c G).1 (quadReduceG a b c G).2 (quadDisc a b c) huv hDiscAll hNormAll
  have h2a_ne_u : (2 : CReal) * Query.Ref.evalZPolyReal a u ≠ (0 : CReal) := by
    intro h0; rcases CReal.mul_eq_zero_iff.mp h0 with h2 | h1
    · exact absurd h2 (by grind)
    · exact hsa.1 h1
  have h2a_ne_v : (2 : CReal) * Query.Ref.evalZPolyReal a v ≠ (0 : CReal) := by
    intro h0; rcases CReal.mul_eq_zero_iff.mp h0 with h2 | h1
    · exact absurd h2 (by grind)
    · exact hsa.2.1 h1
  have h2a_pos_iff : (0 : CReal) < (2 : CReal) * Query.Ref.evalZPolyReal a u ↔
      (0 : CReal) < (2 : CReal) * Query.Ref.evalZPolyReal a v := by
    have ha_pos := hsa.2.2.1
    constructor <;> intro h
    · have : (0 : CReal) < Query.Ref.evalZPolyReal a u := by grind
      have := ha_pos.mp this; grind
    · have : (0 : CReal) < Query.Ref.evalZPolyReal a v := by grind
      have := ha_pos.mpr this; grind
  have hpow := cReal_same_sign_pow G.length h2a_ne_u h2a_ne_v h2a_pos_iff
  have hpow_ne_u :
      cRealPow ((2 : CReal) * Query.Ref.evalZPolyReal a u) G.length ≠ (0 : CReal) := by
    by_cases hp : (0 : CReal) < (2 : CReal) * Query.Ref.evalZPolyReal a u
    · exact (cReal_pow_pos_of_pos hp _).2.symm
    · have hn : (2 : CReal) * Query.Ref.evalZPolyReal a u < (0 : CReal) := by grind
      by_cases hm : G.length % 2 = 0
      · exact ((cReal_pow_neg_sign hn _).1 hm).2.symm
      · exact ((cReal_pow_neg_sign hn _).2 hm).2
  have hpow_ne_v :
      cRealPow ((2 : CReal) * Query.Ref.evalZPolyReal a v) G.length ≠ (0 : CReal) := by
    by_cases hp : (0 : CReal) < (2 : CReal) * Query.Ref.evalZPolyReal a v
    · exact (cReal_pow_pos_of_pos hp _).2.symm
    · have hn : (2 : CReal) * Query.Ref.evalZPolyReal a v < (0 : CReal) := by grind
      by_cases hm : G.length % 2 = 0
      · exact ((cReal_pow_neg_sign hn _).1 hm).2.symm
      · exact ((cReal_pow_neg_sign hn _).2 hm).2
  have hqru := quad_roots_iff_of_disc_pos a b c hsa.1 hdu
  have hqrv := quad_roots_iff_of_disc_pos a b c hsa.2.1 hdv
  have htu := quad_branch_t_eq a b c hsa.1
  have htv := quad_branch_t_eq a b c hsa.2.1
  have hredPu := evalZPolyReal_quadReduceG a b c G
    ((hqru.2.2.1 (quadRootPlus a b c u)).mpr (Or.inr rfl))
  have hredPv := evalZPolyReal_quadReduceG a b c G
    ((hqrv.2.2.1 (quadRootPlus a b c v)).mpr (Or.inr rfl))
  have hredMu := evalZPolyReal_quadReduceG a b c G
    ((hqru.2.2.1 (quadRootMinus a b c u)).mpr (Or.inl rfl))
  have hredMv := evalZPolyReal_quadReduceG a b c G
    ((hqrv.2.2.1 (quadRootMinus a b c v)).mpr (Or.inl rfl))
  dsimp only at hredPu hredPv hredMu hredMv
  rw [htu.1] at hredPu; rw [htv.1] at hredPv
  rw [htu.2] at hredMu; rw [htv.2] at hredMv
  have hPlus : (0 : CReal) < evalParamPoly G u (quadRootPlus a b c u) ↔
      (0 : CReal) < evalParamPoly G v (quadRootPlus a b c v) := by
    refine (cReal_mul_sign_iff hpow.1 hpow.2 hpow_ne_u hpow_ne_v ?_ ?_).1
    · rw [hredPu, hredPv]; exact hbn.1
    · rw [hredPu, hredPv]; exact hbn.2.1
  have hMinus : (0 : CReal) < evalParamPoly G u (quadRootMinus a b c u) ↔
      (0 : CReal) < evalParamPoly G v (quadRootMinus a b c v) := by
    refine (cReal_mul_sign_iff hpow.1 hpow.2 hpow_ne_u hpow_ne_v ?_ ?_).1
    · rw [hredMu, hredMv]; simpa [CReal.mul_neg, ← CReal.sub_eq_add_neg] using hbn.2.2.1
    · rw [hredMu, hredMv]; simpa [CReal.mul_neg, ← CReal.sub_eq_add_neg] using hbn.2.2.2
  refine ⟨hPlus, hMinus, ?_, ?_⟩
  · unfold quadRootLo
    by_cases hau : (0 : CReal) < Query.Ref.evalZPolyReal a u
    · have hav := hsa.2.2.1.mp hau
      simp only [hau, hav, ite_true]; exact hMinus
    · have hav : ¬ (0 : CReal) < Query.Ref.evalZPolyReal a v := fun h => hau (hsa.2.2.1.mpr h)
      simp only [hau, hav, ite_false]; exact hPlus
  · unfold quadRootHi
    by_cases hau : (0 : CReal) < Query.Ref.evalZPolyReal a u
    · have hav := hsa.2.2.1.mp hau
      simp only [hau, hav, ite_true]; exact hPlus
    · have hav : ¬ (0 : CReal) < Query.Ref.evalZPolyReal a v := fun h => hau (hsa.2.2.1.mpr h)
      simp only [hau, hav, ite_false]; exact hMinus

/-- **Unconditional `BarrierOk` for Parametric Quadratic Unique-Selection Programs**:
if `ValidAt prog p` holds iff there is a UNIQUE real root of `a(p) * x^2 + b(p) * x + c(p) = 0`
satisfying all side inequalities `G(p, x) > 0` (`G ∈ sideGs`, each `G ≠ []`) and side formula
`φ.holds p`, and `barriers` contains `a`, `quadDisc a b c`, `φ.polys`, and
`paramResultant (quadParamPoly a b c) G` for every `G ∈ sideGs`, then
`BarrierOk barriers prog` holds unconditionally! -/
public theorem barrierOk_of_quad_unique_selection
    (a b c : FmpzPoly) (sideGs : List ParamPoly) (φ : PolyBoolFormula)
    (barriers : List FmpzPoly) (prog : CReal → GExpr GTy.denote .set)
    (hGne : ∀ G ∈ sideGs, G ≠ [])
    (ha : a ∈ barriers) (hDisc : quadDisc a b c ∈ barriers)
    (hPhi : ∀ f ∈ φ.polys, f ∈ barriers)
    (hRes : ∀ G ∈ sideGs, paramResultant (quadParamPoly a b c) G ∈ barriers)
    (hChar : ∀ p : CReal, ValidAt prog p ↔
      φ.holds p ∧
      ∃ x : CReal,
        (evalParamPoly (quadParamPoly a b c) p x = (0 : CReal) ∧
         ∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p x) ∧
        (∀ y : CReal,
          (evalParamPoly (quadParamPoly a b c) p y = (0 : CReal) ∧
           ∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p y) → y = x)) :
    BarrierOk barriers prog := by
  intro u v huv hno
  have hphi_iff := polyBoolFormula_invariant_on_barrier_free φ barriers hPhi huv hno
  have hrc := quad_root_count_invariant_on_barrier_free a b c barriers ha hDisc huv hno
  have hsa := evalZPolyReal_sign_invariant_on_barrier_free ha huv hno
  have hsd := evalZPolyReal_sign_invariant_on_barrier_free hDisc huv hno
  rw [hChar u, hChar v]
  rcases hrc with hZero | hTwo
  · constructor
    · rintro ⟨_, x, ⟨hroot, _⟩, _⟩
      exact absurd hroot (hZero u (CReal.le_refl u) huv.1 x)
    · rintro ⟨_, x, ⟨hroot, _⟩, _⟩
      exact absurd hroot (hZero v huv.1 (CReal.le_refl v) x)
  · have hdu : (0 : CReal) < Query.Ref.evalZPolyReal (quadDisc a b c) u := by
      apply Classical.byContradiction; intro hle
      have hneg : Query.Ref.evalZPolyReal (quadDisc a b c) u < (0 : CReal) := by grind
      have hru := (hTwo u (CReal.le_refl u) huv.1).2 (quadRootLo a b c u)
      exact quad_no_real_root_of_disc_neg a b c hneg (quadRootLo a b c u) (hru.mpr (Or.inl rfl))
    have hlo_lt_u := (hTwo u (CReal.le_refl u) huv.1).1
    have hlo_lt_v := (hTwo v huv.1 (CReal.le_refl v)).1
    have hroots_u := (hTwo u (CReal.le_refl u) huv.1).2
    have hroots_v := (hTwo v huv.1 (CReal.le_refl v)).2
    have hLo_iff : (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootLo a b c u)) ↔
        (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootLo a b c v)) :=
      ⟨fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.1.mp (h G hG),
       fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.1.mpr (h G hG)⟩
    have hHi_iff : (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G u (quadRootHi a b c u)) ↔
        (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G v (quadRootHi a b c v)) :=
      ⟨fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.2.mp (h G hG),
       fun h G hG =>
        (quad_side_ineq_invariant_of_resultant a b c G (hGne G hG) barriers
          ha hDisc (hRes G hG) huv hno hdu).2.2.2.mpr (h G hG)⟩
    have hUniq_char : ∀ (p : CReal),
        quadRootLo a b c p < quadRootHi a b c p →
        (∀ r : CReal, evalParamPoly (quadParamPoly a b c) p r = (0 : CReal) ↔
          r = quadRootLo a b c p ∨ r = quadRootHi a b c p) →
        ((∃ x : CReal,
            (evalParamPoly (quadParamPoly a b c) p x = (0 : CReal) ∧
             ∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p x) ∧
            (∀ y : CReal,
              (evalParamPoly (quadParamPoly a b c) p y = (0 : CReal) ∧
               ∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p y) → y = x)) ↔
         ((∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p (quadRootLo a b c p)) ∧
          ¬ (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p (quadRootHi a b c p))) ∨
         (¬ (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p (quadRootLo a b c p)) ∧
          (∀ G ∈ sideGs, (0 : CReal) < evalParamPoly G p (quadRootHi a b c p)))) := by
      intro p hlt hrts
      constructor
      · rintro ⟨x, ⟨hx_rt, hx_G⟩, huniq⟩
        rcases (hrts x).mp hx_rt with rfl | rfl
        · left
          refine ⟨hx_G, fun hHi => ?_⟩
          have heq := huniq (quadRootHi a b c p) ⟨(hrts _).mpr (Or.inr rfl), hHi⟩
          exact hlt.2 heq.symm
        · right
          refine ⟨fun hLo => ?_, hx_G⟩
          have heq := huniq (quadRootLo a b c p) ⟨(hrts _).mpr (Or.inl rfl), hLo⟩
          exact hlt.2 heq
      · rintro (⟨hLo, hnHi⟩ | ⟨hnLo, hHi⟩)
        · refine ⟨quadRootLo a b c p, ⟨(hrts _).mpr (Or.inl rfl), hLo⟩, fun y ⟨hy_rt, hy_G⟩ => ?_⟩
          rcases (hrts y).mp hy_rt with rfl | rfl
          · rfl
          · exact absurd hy_G hnHi
        · refine ⟨quadRootHi a b c p, ⟨(hrts _).mpr (Or.inr rfl), hHi⟩, fun y ⟨hy_rt, hy_G⟩ => ?_⟩
          rcases (hrts y).mp hy_rt with rfl | rfl
          · exact absurd hy_G hnLo
          · rfl
    rw [hUniq_char u hlo_lt_u hroots_u, hUniq_char v hlo_lt_v hroots_v]
    constructor
    · rintro ⟨hpu, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · exact ⟨hphi_iff.mp hpu, Or.inl ⟨hLo_iff.mp h1, fun h => h2 (hHi_iff.mpr h)⟩⟩
      · exact ⟨hphi_iff.mp hpu, Or.inr ⟨fun h => h1 (hLo_iff.mpr h), hHi_iff.mp h2⟩⟩
    · rintro ⟨hpv, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · exact ⟨hphi_iff.mpr hpv, Or.inl ⟨hLo_iff.mpr h1, fun h => h2 (hHi_iff.mp h)⟩⟩
      · exact ⟨hphi_iff.mpr hpv, Or.inr ⟨fun h => h1 (hLo_iff.mp h), hHi_iff.mpr h2⟩⟩

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 queryEvalZPolyReal_zero
#assert_std3 queryEvalZPolyReal_one
#assert_std3 queryEvalZPolyReal_add
#assert_std3 queryEvalZPolyReal_sub
#assert_std3 queryEvalZPolyReal_scale
#assert_std3 queryEvalZPolyReal_pow
#assert_std3 evalParamPoly_trim
#assert_std3 evalParamPoly_add
#assert_std3 evalParamPoly_neg
#assert_std3 evalParamPoly_sub
#assert_std3 evalParamPoly_scale
#assert_std3 evalParamPoly_mul
#assert_std3 evalParamPoly_deriv_add
#assert_std3 evalParamPoly_deriv_scale
#assert_std3 evalParamPoly_deriv_mul
#assert_std3 evalZPolyReal_zPolyMatDetFn
#assert_std3 paramResultant_bezout
#assert_std3 evalParamPoly_common_root_implies_resultant_zero
#assert_std3 no_common_root_of_resultant_ne_zero
#assert_std3 no_double_root_of_paramDisc_ne_zero
#assert_std3 evalZPolyReal_sign_invariant_on_barrier_free
#assert_std3 polyBoolFormula_invariant_on_barrier_free
#assert_std3 barrierOk_of_polyBoolFormula
#assert_std3 linear_root_iff
#assert_std3 evalZPolyReal_substLinearCleared
#assert_std3 linear_side_ineq_invariant
#assert_std3 barrierOk_of_linear_family
#assert_std3 quad_no_real_root_of_disc_neg
#assert_std3 quad_roots_iff_of_disc_pos
#assert_std3 quad_root_count_invariant_on_barrier_free
#assert_std3 evalZPolyReal_quadReduceG
#assert_std3 quadSideNorm_ne_zero_of_resultant_ne_zero
#assert_std3 quad_side_ineq_invariant_of_resultant
#assert_std3 barrierOk_of_quad_unique_selection

end LeanQbe.T.Examples.BRep.Query.Proofs
