module

@[expose] public section

/-- A polynomial over GF(2), `c_0 + c_1 x + … + c_n x^n`, stored canonically as its coefficients
from `x ^ 0` up with no trailing `false`. -/
structure Poly2 where
  coeffs : List Bool
  valid : coeffs.getLast? ≠ some false
  deriving DecidableEq, Repr

namespace Poly2

/-- Coefficient of `x ^ i`, or `false` beyond the highest-order term. -/
def coeff (p : Poly2) (i : Nat) : Bool :=
  p.coeffs.getD i false

/-- Strip trailing `false` coefficients to form a canonical polynomial. -/
def ofList (coeffs : List Bool) : Poly2 :=
  if h : coeffs.getLast? = some false then
    ofList coeffs.dropLast
  else
    ⟨coeffs, h⟩
termination_by coeffs.length
decreasing_by
  cases coeffs with
  | nil => simp at h
  | cons _ _ => simp

/-- Polynomial of length at most `len` whose coefficient of `x ^ i` is `f i` for `i < len`. -/
def ofFn (len : Nat) (f : Nat → Bool) : Poly2 :=
  ofList (List.ofFn (n := len) fun i => f i)

/-- XOR sum of `f 0`, `f 1`, …, `f (n - 1)`. -/
def xorSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xorSum n f ^^ f n

/-- Coefficient of `x ^ k` in the product `a * b`: `a_0 b_k ⊕ a_1 b_{k - 1} ⊕ … ⊕ a_k b_0`. -/
def mulCoeff (a b : Poly2) (k : Nat) : Bool :=
  xorSum (k + 1) fun i => a.coeff i && b.coeff (k - i)

/-- Product of two polynomials over GF(2). -/
def mul (a b : Poly2) : Poly2 :=
  ofFn (a.coeffs.length + b.coeffs.length) (mulCoeff a b)

/-- Interpret a bitvector as a polynomial over GF(2), with the LSB as `x ^ 0`. -/
def ofBitVec {w : Nat} (v : BitVec w) : Poly2 :=
  ofFn w fun i => v.getLsbD i

/-- Extract the low `w` coefficients of a polynomial over GF(2) as a bitvector (LSB = `x ^ 0`). -/
def toBitVec (w : Nat) (p : Poly2) : BitVec w :=
  (BitVec.ofBoolListLE p.coeffs).setWidth w

end Poly2
