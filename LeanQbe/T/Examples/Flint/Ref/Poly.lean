/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic

/-!
# Pure Mathematical Reference for FLINT Polynomials, Matrices, & Mpoly (`Flint/Ref/Poly.lean`)

Zero-C0, zero-Kraken, zero-tactic, zero-theorem pure mathematical reference definitions mirroring
upstream FLINT 3 `fmpz_poly`, `fmpq_poly`, `fmpq_mat`, `fmpz_mpoly`, and `fmpz_mpoly_q`:
* `FmpzPoly := List Int` (little-endian `Z[x]`): `zPolyNormalise`, `zPolyAdd`, `zPolySub`,
  `zPolyNeg`, `zPolyScale`, `zPolyMul`, `zPolyContent`, `zPolyPrimitivePart`, `zPolyDeriv`,
  `zPolyInflate`, `evalZPoly`, `zPolyPseudoRemSpec`, `zPolyIsGcd`, `IsCyclotomic`, `zPolyResultant`
* `FmpqPoly := List Rat` (little-endian `Q[x]`): `qPolyNormalise`, `qPolyOfZPoly`, `qPolyAdd`,
  `qPolySub`, `qPolyNeg`, `qPolyMul`, `qPolyMakeMonic`, `evalQPoly`, `qPolyDivremSpec`,
  `qPolyIsGcd`, `qPolyXgcdSpec`, `qPolyInvmodSpec`
* `FmpqMat`: `hilbertEntry`, `qMatHilbert`, `qMatZero`, `qMatOne`, `qMatMul`, `qMatTrace`,
  `qMatDet` (exact Laplace cofactor expansion), `charpoly` (Faddeev-LeVerrier recurrence &
  `IsCharpoly` determinant characterization)
* `FmpzMpoly` & `FmpzMpolyQ`: lex-descending `mpolyExpCmp`, `mpolyIsCanonical`, `evalMpoly`,
  `evalMpolyQ`, `mpolyAdd`, `mpolySub`, `mpolyNeg`, `mpolyMul`, `mpolyDivremIdealSpec`,
  `mpolyQIsCanonical`, `mpolyQEquiv`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Flint.Ref

/-! ## 0. Shared Pure Helpers -/

/-- Exact rational sum `∑_{k < n} f k`. -/
def polyRatSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => polyRatSum f n + f n

/-- Build `[f 0, f 1, ..., f (n - 1)]` structurally without auxiliary imports. -/
def polyMapRangeAux {α : Type} (f : Nat → α) (start : Nat) : Nat → List α
  | 0 => []
  | k + 1 => f start :: polyMapRangeAux f (start + 1) k

/-- `[f 0, f 1, ..., f (n - 1)]`. -/
def polyMapRange {α : Type} (n : Nat) (f : Nat → α) : List α :=
  polyMapRangeAux f 0 n

/-- Last element of a list, or `d` when empty. -/
def polyLastD {α : Type} : List α → α → α
  | [], d => d
  | [x], _ => x
  | _ :: xs, d => polyLastD xs d

/-- Integer power `a ^ n` for `a : Int`, `n : Nat`. -/
def polyIntPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * polyIntPow a n

/-! ## 1. Dense Univariate Integer Polynomials (`FmpzPoly := List Int`) -/

/-- Little-endian univariate integer polynomial `[c_0, c_1, ..., c_d]` denoting `∑ c_i x^i`. -/
abbrev FmpzPoly := List Int

/-- Strip trailing zero coefficients so the leading coefficient is nonzero (or `[]` for `0`). -/
def zPolyNormalise : FmpzPoly → FmpzPoly
  | [] => []
  | c :: cs =>
    match zPolyNormalise cs with
    | [] => if c = 0 then [] else [c]
    | cs' => c :: cs'

/-- Canonical normalized invariant for `FmpzPoly`. -/
def zPolyIsNormal (p : FmpzPoly) : Prop :=
  p = zPolyNormalise p

/-- Zero polynomial `0 ∈ Z[x]`. -/
def zPolyZero : FmpzPoly := []

/-- Constant polynomial `1 ∈ Z[x]`. -/
def zPolyOne : FmpzPoly := [1]

/-- Constant integer polynomial `c ∈ Z[x]`. -/
def zPolyConst (c : Int) : FmpzPoly :=
  if c = 0 then [] else [c]

/-- Leading coefficient (`0` for the zero polynomial). -/
def zPolyLead (p : FmpzPoly) : Int :=
  polyLastD (zPolyNormalise p) 0

/-- Degree (`0` for constants and `0`; `length - 1` for normalized nonzero polynomials). -/
def zPolyDeg (p : FmpzPoly) : Nat :=
  (zPolyNormalise p).length - 1

/-- Unary negation `-p`. -/
def zPolyNeg (p : FmpzPoly) : FmpzPoly :=
  zPolyNormalise (p.map fun c => -c)

/-- Unnormalized coefficient-wise addition. -/
def zPolyAddRaw : FmpzPoly → FmpzPoly → FmpzPoly
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: zPolyAddRaw as bs

/-- Normalized addition `a + b` in `Z[x]`. -/
def zPolyAdd (a b : FmpzPoly) : FmpzPoly :=
  zPolyNormalise (zPolyAddRaw a b)

/-- Normalized subtraction `a - b` in `Z[x]`. -/
def zPolySub (a b : FmpzPoly) : FmpzPoly :=
  zPolyAdd a (zPolyNeg b)

/-- Scalar multiplication `c * p` in `Z[x]`. -/
def zPolyScale (c : Int) (p : FmpzPoly) : FmpzPoly :=
  zPolyNormalise (p.map fun x => c * x)

/-- Unnormalized schoolbook polynomial multiplication. -/
def zPolyMulRaw : FmpzPoly → FmpzPoly → FmpzPoly
  | [], _ => []
  | a :: as, b => zPolyAddRaw (b.map fun x => a * x) (0 :: zPolyMulRaw as b)

/-- Normalized polynomial multiplication `a * b` in `Z[x]`. -/
def zPolyMul (a b : FmpzPoly) : FmpzPoly :=
  zPolyNormalise (zPolyMulRaw a b)

/-- Non-negative integer content `gcd_i |c_i|` (`0` for the zero polynomial). -/
def zPolyContent (p : FmpzPoly) : Nat :=
  p.foldl (fun g c => Nat.gcd g c.natAbs) 0

/-- Primitive part with strictly positive leading coefficient (`[]` for `0`). -/
def zPolyPrimitivePart (p : FmpzPoly) : FmpzPoly :=
  let p' := zPolyNormalise p
  match p' with
  | [] => []
  | _ =>
    let c : Int := (zPolyContent p' : Int)
    let d : Int := if zPolyLead p' < 0 then -c else c
    if d = 0 then [] else zPolyNormalise (p'.map fun x => x.tdiv d)

/-- Auxiliary formal derivative starting at term index `idx`. -/
def zPolyDerivAux (idx : Nat) : FmpzPoly → FmpzPoly
  | [] => []
  | c :: cs => ((idx : Int) * c) :: zPolyDerivAux (idx + 1) cs

/-- Formal derivative `p'(x)` in `Z[x]`. -/
def zPolyDeriv : FmpzPoly → FmpzPoly
  | [] => []
  | _ :: cs => zPolyNormalise (zPolyDerivAux 1 cs)

/-- Insert `k` trailing zeros after each non-final coefficient (`p(x^n)` for `n = k + 1`). -/
def zPolyInflateAux (gap : Nat) : FmpzPoly → FmpzPoly
  | [] => []
  | [c] => [c]
  | c :: cs => c :: (List.replicate gap 0 ++ zPolyInflateAux gap cs)

/-- Polynomial inflation `p(x^n)` for `n ≥ 1`. -/
def zPolyInflate (p : FmpzPoly) (n : Nat) : FmpzPoly :=
  let p' := zPolyNormalise p
  match n with
  | 0 => []
  | 1 => p'
  | k + 1 => zPolyNormalise (zPolyInflateAux k p')

/-- Exact Horner evaluation `P(x) ∈ Q` of `p ∈ Z[x]` at `x : Rat`. -/
def evalZPoly : FmpzPoly → Rat → Rat
  | [], _ => 0
  | c :: cs, x => (c : Rat) + x * evalZPoly cs x

/-- Exact integer Horner evaluation `P(x) ∈ Z` at `x : Int`. -/
def evalZPolyInt : FmpzPoly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalZPolyInt cs x

/-- Exact divisibility `b ∣ a` in `Z[x]`. -/
def zPolyDivides (b a : FmpzPoly) : Prop :=
  ∃ q : FmpzPoly, zPolyNormalise a = zPolyMul q b

/-- Exact GCD characterization over `Z[x]` (normalized, non-negative leading coeff). -/
def zPolyIsGcd (g a b : FmpzPoly) : Prop :=
  zPolyIsNormal g ∧
  (g = [] ∨ 0 < zPolyLead g) ∧
  zPolyDivides g a ∧
  zPolyDivides g b ∧
  ∀ d : FmpzPoly, zPolyDivides d a → zPolyDivides d b → zPolyDivides d g

/-- Exact Cohen pseudo-remainder relation: `lc(b)^e * a = q * b + r` with `deg r < deg b`. -/
def zPolyPseudoRemSpec (r a b : FmpzPoly) : Prop :=
  let a' := zPolyNormalise a
  let b' := zPolyNormalise b
  b' ≠ [] ∧
  zPolyIsNormal r ∧
  (r = [] ∨ r.length < b'.length) ∧
  let e := if a'.length < b'.length then 0 else a'.length - b'.length + 1
  ∃ q : FmpzPoly, zPolyScale (polyIntPow (zPolyLead b') e) a' = zPolyAdd (zPolyMul q b') r

/-- The polynomial `x^n - 1 ∈ Z[x]` (`[]` for `n = 0`). -/
def zPolyXnMinusOne : Nat → FmpzPoly
  | 0 => []
  | k + 1 => (-1) :: (List.replicate k 0 ++ [1])

/-- Product `∏_{1 ≤ d ≤ k, d ∣ n} f d` in `Z[x]`. -/
def zPolyDivisorProdAux (f : Nat → FmpzPoly) (n : Nat) : Nat → FmpzPoly
  | 0 => zPolyOne
  | k + 1 =>
    let d := k + 1
    let rest := zPolyDivisorProdAux f n k
    if n % d = 0 then zPolyMul (f d) rest else rest

/-- Product `∏_{d ∣ n} f d` over all positive divisors `d` of `n`. -/
def zPolyDivisorProd (f : Nat → FmpzPoly) (n : Nat) : FmpzPoly :=
  zPolyDivisorProdAux f n n

/-- Defining family predicate for cyclotomic polynomials `Φ_n(x)`: `Φ_0 = 1` and
`∏_{d ∣ n} Φ_d(x) = x^n - 1` for all `n ≥ 1`. -/
def IsCyclotomicFamily (phi : Nat → FmpzPoly) : Prop :=
  phi 0 = zPolyOne ∧
  (∀ n, zPolyIsNormal (phi n)) ∧
  (∀ n, 1 ≤ n → zPolyDivisorProd phi n = zPolyXnMinusOne n)

/-- Specification predicate: `p` is the unique `n`-th cyclotomic polynomial `Φ_n(x) ∈ Z[x]`. -/
def IsCyclotomic (n : Nat) (p : FmpzPoly) : Prop :=
  ∃ phi : Nat → FmpzPoly, IsCyclotomicFamily phi ∧ phi n = p

/-! ## 2. Dense Univariate Rational Polynomials (`FmpqPoly := List Rat`) -/

/-- Little-endian univariate rational polynomial `[q_0, q_1, ..., q_d]` denoting `∑ q_i x^i`. -/
abbrev FmpqPoly := List Rat

/-- Strip trailing zero coefficients in `Q[x]`. -/
def qPolyNormalise : FmpqPoly → FmpqPoly
  | [] => []
  | c :: cs =>
    match qPolyNormalise cs with
    | [] => if c = 0 then [] else [c]
    | cs' => c :: cs'

/-- Canonical normalized invariant for `FmpqPoly`. -/
def qPolyIsNormal (p : FmpqPoly) : Prop :=
  p = qPolyNormalise p

/-- Zero polynomial `0 ∈ Q[x]`. -/
def qPolyZero : FmpqPoly := []

/-- Constant polynomial `1 ∈ Q[x]`. -/
def qPolyOne : FmpqPoly := [1]

/-- Leading coefficient (`0` for the zero polynomial). -/
def qPolyLead (p : FmpqPoly) : Rat :=
  polyLastD (qPolyNormalise p) 0

/-- Monic predicate: normalized, nonzero, and leading coefficient `= 1`. -/
def qPolyIsMonic (p : FmpqPoly) : Prop :=
  qPolyIsNormal p ∧ p ≠ [] ∧ qPolyLead p = 1

/-- Decode cleared-denominator `(coeffs, den)` (`den > 0`) to `FmpqPoly`. -/
def qPolyOfZPoly (cs : FmpzPoly) (den : Nat) : FmpqPoly :=
  qPolyNormalise (cs.map fun (c : Int) => (c : Rat) / (den : Rat))

/-- Unary negation `-p` in `Q[x]`. -/
def qPolyNeg (p : FmpqPoly) : FmpqPoly :=
  qPolyNormalise (p.map fun c => -c)

/-- Unnormalized coefficient-wise addition in `Q[x]`. -/
def qPolyAddRaw : FmpqPoly → FmpqPoly → FmpqPoly
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: qPolyAddRaw as bs

/-- Normalized addition `a + b` in `Q[x]`. -/
def qPolyAdd (a b : FmpqPoly) : FmpqPoly :=
  qPolyNormalise (qPolyAddRaw a b)

/-- Normalized subtraction `a - b` in `Q[x]`. -/
def qPolySub (a b : FmpqPoly) : FmpqPoly :=
  qPolyAdd a (qPolyNeg b)

/-- Scalar multiplication `c * p` in `Q[x]`. -/
def qPolyScale (c : Rat) (p : FmpqPoly) : FmpqPoly :=
  qPolyNormalise (p.map fun x => c * x)

/-- Unnormalized schoolbook multiplication in `Q[x]`. -/
def qPolyMulRaw : FmpqPoly → FmpqPoly → FmpqPoly
  | [], _ => []
  | a :: as, b => qPolyAddRaw (b.map fun x => a * x) (0 :: qPolyMulRaw as b)

/-- Normalized multiplication `a * b` in `Q[x]`. -/
def qPolyMul (a b : FmpqPoly) : FmpqPoly :=
  qPolyNormalise (qPolyMulRaw a b)

/-- Monic scaling `p / lc(p)` (`[]` for `0`). -/
def qPolyMakeMonic (p : FmpqPoly) : FmpqPoly :=
  let p' := qPolyNormalise p
  match p' with
  | [] => []
  | _ => qPolyScale ((1 : Rat) / qPolyLead p') p'

/-- Exact Horner evaluation `P(x) ∈ Q` of `p ∈ Q[x]` at `x : Rat`. -/
def evalQPoly : FmpqPoly → Rat → Rat
  | [], _ => 0
  | c :: cs, x => c + x * evalQPoly cs x

/-- Exact divisibility `b ∣ a` in `Q[x]`. -/
def qPolyDivides (b a : FmpqPoly) : Prop :=
  ∃ q : FmpqPoly, qPolyNormalise a = qPolyMul q b

/-- Exact Euclidean division specification `a = q * b + r` with `deg r < deg b` over `Q[x]`. -/
def qPolyDivremSpec (q r a b : FmpqPoly) : Prop :=
  let b' := qPolyNormalise b
  b' ≠ [] ∧
  qPolyIsNormal q ∧
  qPolyIsNormal r ∧
  (r = [] ∨ r.length < b'.length) ∧
  qPolyNormalise a = qPolyAdd (qPolyMul q b') r

/-- Exact monic GCD characterization over `Q[x]` (`0` iff `a = b = 0`). -/
def qPolyIsGcd (g a b : FmpqPoly) : Prop :=
  qPolyIsNormal g ∧
  ((qPolyNormalise a = [] ∧ qPolyNormalise b = [] ∧ g = []) ∨ qPolyIsMonic g) ∧
  qPolyDivides g a ∧
  qPolyDivides g b ∧
  ∀ d : FmpqPoly, qPolyDivides d a → qPolyDivides d b → qPolyDivides d g

/-- Exact Extended Euclidean specification: monic `g = gcd(a, b)` and `s * a + t * b = g`. -/
def qPolyXgcdSpec (g s t a b : FmpqPoly) : Prop :=
  qPolyIsGcd g a b ∧
  qPolyIsNormal s ∧
  qPolyIsNormal t ∧
  qPolyAdd (qPolyMul s a) (qPolyMul t b) = g

/-- Exact modular inverse specification in `Q[x]/(b)`:
`a * inv ≡ 1 (mod b)` with `deg inv < deg b`. -/
def qPolyInvmodSpec (inv a b : FmpqPoly) : Prop :=
  let b' := qPolyNormalise b
  b' ≠ [] ∧
  qPolyIsNormal inv ∧
  (inv = [] ∨ inv.length < b'.length) ∧
  ((b'.length = 1 ∧ inv = []) ∨
    (1 < b'.length ∧ ∃ q : FmpqPoly, qPolyMul a inv = qPolyAdd (qPolyMul q b') qPolyOne))

/-! ## 3. Dense Rational Matrices (`FmpqMat`), Determinant, Charpoly, & Resultant -/

/-- Dense row-major `rows × cols` rational matrix over `Q`. -/
structure FmpqMat where
  rows : Nat
  cols : Nat
  entries : List Rat
  deriving DecidableEq

/-- Well-formedness: `entries.length = rows * cols`. -/
def FmpqMat.Wf (m : FmpqMat) : Prop :=
  m.entries.length = m.rows * m.cols

/-- Row-major entry access `(i, j)` with `0` default. -/
def FmpqMat.get (m : FmpqMat) (i j : Nat) : Rat :=
  m.entries.getD (i * m.cols + j) 0

/-- Construct an `r × c` `FmpqMat` from an entry function `f i j`. -/
def FmpqMat.ofFn (r c : Nat) (f : Nat → Nat → Rat) : FmpqMat :=
  ⟨r, c, (polyMapRange r fun i => polyMapRange c fun j => f i j).flatten⟩

/-- Exact Hilbert matrix entry `H_{i,j} = 1 / (i + j + 1)`. -/
def hilbertEntry (i j : Nat) : Rat :=
  (1 : Rat) / ((i + j + 1 : Nat) : Rat)

/-- Exact `r × c` Hilbert matrix `H_{i,j} = 1 / (i + j + 1)`. -/
def qMatHilbert (r c : Nat) : FmpqMat :=
  FmpqMat.ofFn r c hilbertEntry

/-- Zero `r × c` rational matrix. -/
def qMatZero (r c : Nat) : FmpqMat :=
  FmpqMat.ofFn r c fun _ _ => 0

/-- Identity `n × n` rational matrix. -/
def qMatOne (n : Nat) : FmpqMat :=
  FmpqMat.ofFn n n fun i j => if i = j then 1 else 0

/-- Exact matrix product `a * b` (for `a.cols = b.rows`). -/
def qMatMul (a b : FmpqMat) : FmpqMat :=
  FmpqMat.ofFn a.rows b.cols fun i j =>
    polyRatSum (fun k => a.get i k * b.get k j) a.cols

/-- Exact trace `tr(m) = ∑_{i < m.rows} m_{i,i}`. -/
def qMatTrace (m : FmpqMat) : Rat :=
  polyRatSum (fun i => m.get i i) m.rows

/-- Minor entry function removing row `r` and column `c`. -/
def qMatMinorFn (f : Nat → Nat → Rat) (r c : Nat) (i j : Nat) : Rat :=
  f (if i < r then i else i + 1) (if j < c then j else j + 1)

/-- Exact Laplace cofactor determinant of an `n × n` rational matrix function. -/
def qMatDetFn : Nat → (Nat → Nat → Rat) → Rat
  | 0, _ => 1
  | n + 1, f =>
    polyRatSum
      (fun j =>
        let sign : Rat := if j % 2 = 0 then 1 else -1
        sign * f 0 j * qMatDetFn n (qMatMinorFn f 0 j))
      (n + 1)

/-- Exact determinant `det(m) ∈ Q` for a square `FmpqMat`. -/
def qMatDet (m : FmpqMat) : Rat :=
  qMatDetFn m.rows m.get

/-- Characteristic matrix `x * I - m` evaluated at `x : Rat`. -/
def qMatCharAt (m : FmpqMat) (x : Rat) : FmpqMat :=
  FmpqMat.ofFn m.rows m.cols fun i j =>
    (if i = j then x else 0) - m.get i j

/-- Faddeev-LeVerrier recurrence computing `[c_0, ..., c_{n-1}, 1]`. -/
def charpolyLoop (a : FmpqMat) (n : Nat) : Nat → FmpqMat → List Rat → List Rat
  | 0, _, cs => cs
  | rem + 1, mCur, cs =>
    let k := n - rem
    let cPrev := cs.headD 0
    let mShift := FmpqMat.ofFn n n fun i j =>
      mCur.get i j + (if i = j then cPrev else 0)
    let mNext := qMatMul a mShift
    let ck := -(qMatTrace mNext) / (k : Rat)
    charpolyLoop a n rem mNext (ck :: cs)

/-- Exact Faddeev-LeVerrier characteristic polynomial `chi_A(x) = det(xI - A) ∈ Q[x]`. -/
def charpoly (a : FmpqMat) : FmpqPoly :=
  match a.rows with
  | 0 => [1]
  | n =>
    let cLast := -(qMatTrace a)
    qPolyNormalise (charpolyLoop a n (n - 1) a [cLast, 1])

/-- Determinant-based characteristic polynomial specification: monic degree `n` agreeing with
`det(xI - A)` at all `x : Rat`. -/
def IsCharpoly (a : FmpqMat) (cp : FmpqPoly) : Prop :=
  a.Wf ∧ a.rows = a.cols ∧
  qPolyIsMonic cp ∧ cp.length = a.rows + 1 ∧
  ∀ x : Rat, evalQPoly cp x = qMatDet (qMatCharAt a x)

/-- Exact Sylvester matrix of normalized nonzero polynomials `a` (deg `m`) and `b` (deg `n`). -/
def sylvesterMat (a b : FmpzPoly) : FmpqMat :=
  let a' := zPolyNormalise a
  let b' := zPolyNormalise b
  let m := a'.length - 1
  let n := b'.length - 1
  FmpqMat.ofFn (m + n) (m + n) fun i j =>
    if i < n then
      if i ≤ j ∧ j ≤ i + m then (a'.getD (m - (j - i)) 0 : Rat) else 0
    else
      let r := i - n
      if r ≤ j ∧ j ≤ r + n then (b'.getD (n - (j - r)) 0 : Rat) else 0

/-- Exact integer resultant `Res(a, b) ∈ Z` via Sylvester matrix determinant. -/
def zPolyResultant (a b : FmpzPoly) : Int :=
  let a' := zPolyNormalise a
  let b' := zPolyNormalise b
  match a', b' with
  | [], _ => 0
  | _, [] => 0
  | [_], [_] => 1
  | [c], _ => polyIntPow c (b'.length - 1)
  | _, [d] => polyIntPow d (a'.length - 1)
  | _, _ => (qMatDet (sylvesterMat a' b')).num

/-! ## 4. Sparse Multivariate Polynomials (`FmpzMpoly`) & Rational Functions (`FmpzMpolyQ`) -/

/-- Exponent vector `[e_0, ..., e_{nvars - 1}]` (variable `0` most significant in lex order). -/
abbrev MpolyExp := List Nat

/-- Single sparse term `coeff * x^exp`. -/
structure MpolyTerm where
  coeff : Int
  exp : MpolyExp
  deriving DecidableEq

/-- Sparse multivariate integer polynomial in `Z[x_0, ..., x_{nvars - 1}]`. -/
structure FmpzMpoly where
  nvars : Nat
  terms : List MpolyTerm
  deriving DecidableEq

/-- Multivariate rational function `num / den` in `Q(x_0, ..., x_{nvars - 1})`. -/
structure FmpzMpolyQ where
  num : FmpzMpoly
  den : FmpzMpoly
  deriving DecidableEq

/-- Lexicographic exponent comparison (`ORD_LEX`, variable 0 most significant). -/
def mpolyExpCmp : MpolyExp → MpolyExp → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt else if b < a then .gt else mpolyExpCmp as bs

/-- Monomial divisibility `x^b ∣ x^a` (`b_v ≤ a_v` for all `v`). -/
def mpolyExpDivides : MpolyExp → MpolyExp → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (b ≤ a) && mpolyExpDivides as bs
  | _, _ => false

/-- Componentwise exponent addition. -/
def mpolyExpAdd : MpolyExp → MpolyExp → MpolyExp
  | a :: as, b :: bs => (a + b) :: mpolyExpAdd as bs
  | _, _ => []

/-- Componentwise exponent subtraction. -/
def mpolyExpSub : MpolyExp → MpolyExp → MpolyExp
  | a :: as, b :: bs => (a - b) :: mpolyExpSub as bs
  | _, _ => []

/-- Strictly decreasing lex order on term lists. -/
def mpolyTermsSorted : List MpolyTerm → Prop
  | [] => True
  | [_] => True
  | t1 :: t2 :: rest => mpolyExpCmp t1.exp t2.exp = .gt ∧ mpolyTermsSorted (t2 :: rest)

/-- Canonical `fmpz_mpoly_t` invariant: nonzero coeffs, matching `nvars`, lex-descending. -/
def mpolyIsCanonical (p : FmpzMpoly) : Prop :=
  (∀ t ∈ p.terms, t.coeff ≠ 0 ∧ t.exp.length = p.nvars) ∧
  mpolyTermsSorted p.terms

/-- Zero polynomial in `Z[x_0, ..., x_{nv - 1}]`. -/
def mpolyZero (nv : Nat) : FmpzMpoly :=
  ⟨nv, []⟩

/-- Constant polynomial `1` in `Z[x_0, ..., x_{nv - 1}]`. -/
def mpolyOne (nv : Nat) : FmpzMpoly :=
  ⟨nv, [⟨1, List.replicate nv 0⟩]⟩

/-- Evaluate a monomial `x^e` at point `vals : List Rat`. -/
def evalMonomial : MpolyExp → List Rat → Rat
  | [], _ => 1
  | _, [] => 1
  | e :: es, x :: xs => (x ^ e) * evalMonomial es xs

/-- Exact evaluation `P(vals) ∈ Q` of `p : FmpzMpoly` at `vals : List Rat`. -/
def evalMpoly (p : FmpzMpoly) (vals : List Rat) : Rat :=
  p.terms.foldl (fun acc t => acc + (t.coeff : Rat) * evalMonomial t.exp vals) 0

/-- Exact evaluation `(num / den)(vals) ∈ Q` of `q : FmpzMpolyQ`. -/
def evalMpolyQ (q : FmpzMpolyQ) (vals : List Rat) : Rat :=
  evalMpoly q.num vals / evalMpoly q.den vals

/-- Insert one term into a lex-descending term list, combining like monomials and dropping `0`. -/
def mpolyInsertTerm (t : MpolyTerm) : List MpolyTerm → List MpolyTerm
  | [] => if t.coeff = 0 then [] else [t]
  | h :: hs =>
    if t.coeff = 0 then h :: hs
    else
      match mpolyExpCmp t.exp h.exp with
      | .gt => t :: h :: hs
      | .eq =>
        let c := t.coeff + h.coeff
        if c = 0 then hs else ⟨c, h.exp⟩ :: hs
      | .lt => h :: mpolyInsertTerm t hs

/-- Canonicalize an arbitrary `FmpzMpoly` (sort lex-descending, combine duplicates, strip `0`). -/
def mpolyCanon (p : FmpzMpoly) : FmpzMpoly :=
  ⟨p.nvars, p.terms.foldl (fun acc t => mpolyInsertTerm t acc) []⟩

/-- Negation `-p` in `Z[x_0, ..., x_{n-1}]`. -/
def mpolyNeg (p : FmpzMpoly) : FmpzMpoly :=
  mpolyCanon ⟨p.nvars, p.terms.map fun t => ⟨-t.coeff, t.exp⟩⟩

/-- Addition `a + b` in `Z[x_0, ..., x_{n-1}]`. -/
def mpolyAdd (a b : FmpzMpoly) : FmpzMpoly :=
  mpolyCanon ⟨a.nvars, a.terms ++ b.terms⟩

/-- Subtraction `a - b` in `Z[x_0, ..., x_{n-1}]`. -/
def mpolySub (a b : FmpzMpoly) : FmpzMpoly :=
  mpolyAdd a (mpolyNeg b)

/-- Multiplication `a * b` in `Z[x_0, ..., x_{n-1}]`. -/
def mpolyMul (a b : FmpzMpoly) : FmpzMpoly :=
  let prodTerms :=
    a.terms.flatMap fun ta =>
      b.terms.map fun tb => ⟨ta.coeff * tb.coeff, mpolyExpAdd ta.exp tb.exp⟩
  mpolyCanon ⟨a.nvars, prodTerms⟩

/-- Monic predicate: canonical, nonzero, and leading coefficient `= 1`. -/
def mpolyIsMonic (p : FmpzMpoly) : Prop :=
  mpolyIsCanonical p ∧
  match p.terms with
  | t :: _ => t.coeff = 1
  | [] => False

/-- Exact multivariate division-remainder specification modulo monic generators `gens`:
`f = ∑ q_k * g_k + r`, with no term of `r` divisible by any `lt(g_k)`. -/
def mpolyDivremIdealSpec (qs : List FmpzMpoly) (r f : FmpzMpoly) (gens : List FmpzMpoly) : Prop :=
  qs.length = gens.length ∧
  r.nvars = f.nvars ∧
  mpolyIsCanonical r ∧
  (∀ q ∈ qs, q.nvars = f.nvars ∧ mpolyIsCanonical q) ∧
  (∀ t ∈ r.terms, ∀ g ∈ gens,
    match g.terms with
    | lt :: _ => mpolyExpDivides t.exp lt.exp = false
    | [] => True) ∧
  mpolyCanon f =
    (qs.zip gens).foldl (fun acc p => mpolyAdd acc (mpolyMul p.1 p.2)) r

/-- Canonical invariant for `fmpz_mpoly_q_t`: matching `nvars`, canonical `num`/`den`, nonzero `den`
with positive leading coefficient, and `num = 0 → den = 1`. -/
def mpolyQIsCanonical (x : FmpzMpolyQ) : Prop :=
  x.num.nvars = x.den.nvars ∧
  mpolyIsCanonical x.num ∧
  mpolyIsCanonical x.den ∧
  x.den.terms ≠ [] ∧
  (x.num.terms = [] → x.den = mpolyOne x.num.nvars) ∧
  (match x.den.terms with
   | t :: _ => 0 < t.coeff
   | [] => False)

/-- Fraction-field equivalence `a.num / a.den = b.num / b.den` in `Frac(Z[x_0, ..., x_{n-1}])`. -/
def mpolyQEquiv (a b : FmpzMpolyQ) : Prop :=
  a.num.nvars = b.num.nvars ∧
  mpolyMul a.num b.den = mpolyMul b.num a.den

end LeanQbe.T.Examples.Flint.Ref
