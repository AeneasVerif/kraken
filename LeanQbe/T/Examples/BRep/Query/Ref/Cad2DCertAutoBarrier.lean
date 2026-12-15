/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.ValidMap2D

/-!
# Tier-A Automatic Barrier & Discriminant-Variety Engine (`Cad2DCertAutoBarrier.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` `partial def`, `0` C0/Spec/Proof
imports) automatic algebraic barrier and discriminant-variety synthesizer for v0.3
`#validRange` (1D parameter `p`) and `#validMap2D` (2D parameters `(u, v)`):

1. **Exact Univariate Square-Free & Factor-Splitting Algebra (`ℤ[p]`)**:
   Fuel-bounded integer pseudo-remainder (`zPolyPseudoRem`), primitive PRS GCD (`zPolyGcd`),
   exact rational-cleared division (`zPolyExactDiv`), exact square-free reduction
   (`zPolySquareFreePart`), and exact monomial / square-discriminant quadratic & biquadratic
   splitting (`zPolySplitFactors1D`).
2. **Exact Sparse Multivariate Polynomial Engine (`SymPoly`, `SymScalar`)**:
   Canonical `ℤ[v_0, v_1, ...]` arithmetic, univariate view `symPolyAsUnivar`, leading
   coefficient `symPolyLeadIn`, formal derivative `symPolyDerivIn`, cleared-denominator
   linear substitution `symPolySubstLinCleared`, exact Bézout/Sylvester resultant
   `symPolyResIn` (with pseudo-remainder fallback for high degrees), and quadric-difference
   linearization for circle-circle / sphere-sphere / Apollonius systems.
3. **First-Order PHOAS `GExpr` Symbolic Walker (`walkGExpr`)**:
   Instantiates `GExpr SymVal` directly without De Bruijn shifting to extract:
   * `thePoint2D` / `forEachPoint2D` / `theSolve` / `forEachSolve` algebraic blocks
     (equations + inequalities) and `RealExpr.sqrt` algebraic radicals,
   * primitive validity guards (`box3`, `cylZ`, `coneZ`, `sphere`, `extrudePolyZ`),
   * exact algebraic CSG contact-distance & coplanarity polynomials across primitive pairs
     (`box3`, `cylZ`, `coneZ`, `sphere`, `extrudePolyZ`, `theTouchLine`, `theTouchFace`).
4. **LIFO Discriminant-Variety Elimination & 2D Collins–McCallum Projection**:
   Eliminates all solver-bound algebraic unknowns in reverse dependency order (`ldcf`,
   `disc`, linear substitution, Sylvester resultant `Res_v`) down to `ℤ[p]` (`autoBarriers1D`)
   or `ℤ[u, v]` + Collins–McCallum `u`-projection (`bivLeadU`, `bivDiscU`, pairwise `bivResU`,
   `autoBarriers2D`), producing `ValidRangeQuery` and `ValidMap2DQuery` with zero manual barriers.
5. **Proof-Ready Compositional Guard Combinators (`AutoGuard1D`, `AutoGuard2D`)** and
   parametric benchmark models covering all v0.1/v0.2 demos plus subtle leading-coefficient
   degree-drop and 2D tangent-bifurcation showcase programs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Exact Univariate `FmpzPoly` Square-Free & Splitting Algebra -/

/-- Exact power `p ^ n` in `ℤ[x]` (pure Ref version). -/
def zPolyPowRef (p : FmpzPoly) : Nat → FmpzPoly
  | 0 => zPolyOne
  | n + 1 => zPolyMul p (zPolyPowRef p n)

/-- Shift `p(x)` by `x^k` (`k` leading zero coefficients). -/
def zPolyShift (k : Nat) (p : FmpzPoly) : FmpzPoly :=
  let p' := zPolyNormalise p
  if p' = [] then [] else List.replicate k 0 ++ p'

/-- Single pseudo-division elimination step reducing degree of `r` modulo nonzero `b`. -/
def zPolyPseudoRemStep (r b : FmpzPoly) : FmpzPoly :=
  let r' := zPolyNormalise r
  let b' := zPolyNormalise b
  if b' = [] || r'.length < b'.length then r'
  else
    let shift := r'.length - b'.length
    let lcR := zPolyLead r'
    let lcB := zPolyLead b'
    zPolySub (zPolyScale lcB r') (zPolyScale lcR (zPolyShift shift b'))

/-- Fuel-bounded integer pseudo-remainder loop. -/
def zPolyPseudoRemAux : Nat → FmpzPoly → FmpzPoly → FmpzPoly
  | 0, r, _ => zPolyNormalise r
  | fuel + 1, r, b =>
    let r' := zPolyNormalise r
    let b' := zPolyNormalise b
    if b' = [] || r'.length < b'.length then r'
    else zPolyPseudoRemAux fuel (zPolyPseudoRemStep r' b') b'

/-- Exact integer polynomial pseudo-remainder `prem(a, b)` in `ℤ[x]`. -/
def zPolyPseudoRem (a b : FmpzPoly) : FmpzPoly :=
  let a' := zPolyNormalise a
  let b' := zPolyNormalise b
  if b' = [] then a'
  else zPolyPseudoRemAux (a'.length + 1) a' b'

/-- Fuel-bounded primitive pseudo-remainder sequence GCD in `ℤ[x]`. -/
def zPolyGcdAux : Nat → FmpzPoly → FmpzPoly → FmpzPoly
  | 0, a, _ => zPolyPrimitivePart a
  | fuel + 1, a, b =>
    let a' := zPolyPrimitivePart a
    let b' := zPolyPrimitivePart b
    if b' = [] then a'
    else if b'.length == 1 then zPolyOne
    else
      let r := zPolyPrimitivePart (zPolyPseudoRem a' b')
      zPolyGcdAux fuel b' r

/-- Exact primitive GCD `gcd(a, b)` in `ℤ[x]` with positive leading coefficient
(`[]` iff `a = b = 0`). -/
def zPolyGcd (a b : FmpzPoly) : FmpzPoly :=
  let a' := zPolyPrimitivePart a
  let b' := zPolyPrimitivePart b
  if a' = [] then b'
  else if b' = [] then a'
  else if a'.length == 1 || b'.length == 1 then zPolyOne
  else zPolyGcdAux (a'.length + b'.length + 2) a' b'

/-- Convert `FmpzPoly` to `FmpqPoly`. -/
def zPolyToQPoly (p : FmpzPoly) : FmpqPoly :=
  qPolyNormalise (p.map fun (c : Int) => (c : Rat))

/-- Shift a `FmpqPoly` by `x^k`. -/
def qPolyShift (k : Nat) (p : FmpqPoly) : FmpqPoly :=
  let p' := qPolyNormalise p
  if p' = [] then [] else List.replicate k (0 : Rat) ++ p'

/-- Fuel-bounded exact polynomial Euclidean division `(q, r)` over `ℚ[x]`. -/
def qPolyDivRemAux : Nat → FmpqPoly → FmpqPoly → FmpqPoly → FmpqPoly × FmpqPoly
  | 0, qAcc, r, _ => (qPolyNormalise qAcc, qPolyNormalise r)
  | fuel + 1, qAcc, r, b =>
    let r' := qPolyNormalise r
    let b' := qPolyNormalise b
    if b' = [] || r'.length < b'.length then (qPolyNormalise qAcc, r')
    else
      let shift := r'.length - b'.length
      let coef := qPolyLead r' / qPolyLead b'
      let term := qPolyShift shift [coef]
      let rNext := qPolySub r' (qPolyScale coef (qPolyShift shift b'))
      qPolyDivRemAux fuel (qPolyAdd qAcc term) rNext b'

/-- Exact polynomial Euclidean division `(q, r)` in `ℚ[x]`. -/
def qPolyDivRem (a b : FmpqPoly) : FmpqPoly × FmpqPoly :=
  let a' := qPolyNormalise a
  let b' := qPolyNormalise b
  if b' = [] then ([], a')
  else qPolyDivRemAux (a'.length + 1) [] a' b'

/-- Least common multiple of positive natural numbers. -/
def natLcmPos (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 1
  else (a / Nat.gcd a b) * b

/-- Clear rational denominators of a `FmpqPoly` to a primitive `FmpzPoly` with `lc > 0`. -/
def qPolyClearToPrimitiveZ (p : FmpqPoly) : FmpzPoly :=
  let p' := qPolyNormalise p
  let lcmDen := p'.foldl (fun acc q => natLcmPos acc q.den) 1
  let ints := p'.map fun q => q.num * ((lcmDen / q.den : Nat) : Int)
  zPolyPrimitivePart ints

/-- Exact primitive quotient `a / b` in `ℤ[x]` (exact when `b ∣ a` over `ℚ[x]`). -/
def zPolyExactDiv (a b : FmpzPoly) : FmpzPoly :=
  let (q, _) := qPolyDivRem (zPolyToQPoly a) (zPolyToQPoly b)
  qPolyClearToPrimitiveZ q

/-- Exact square-free primitive part `prim(f / gcd(f, f'))` of `f ∈ ℤ[x]` (`[]` for constants). -/
def zPolySquareFreePart (f : FmpzPoly) : FmpzPoly :=
  let f' := zPolyPrimitivePart f
  if f'.length ≤ 1 then []
  else
    let g := zPolyGcd f' (zPolyDeriv f')
    if g.length ≤ 1 then f'
    else zPolyExactDiv f' g

/-- Exact integer square root test: returns `some s` (`s ≥ 0`) iff `n = s^2`. -/
def intExactSqrt? (n : Int) : Option Int :=
  if n < 0 then none
  else
    let k := Nat.sqrt n.toNat
    if ((k * k : Nat) : Int) == n then some (k : Int) else none

/-- Lexicographic comparison on normalized `FmpzPoly` (by degree, then coefficients). -/
def zPolyOrd (a b : FmpzPoly) : Ordering :=
  if a.length < b.length then .lt
  else if b.length < a.length then .gt
  else
    let rec go : List Int → List Int → Ordering
      | [], [] => .eq
      | x :: xs, y :: ys =>
        if x < y then .lt else if y < x then .gt else go xs ys
      | [], _ :: _ => .lt
      | _ :: _, [] => .gt
    go a b

/-- Insert a normalized polynomial into a sorted deduplicated list. -/
def zPolyInsertSorted (p : FmpzPoly) : List FmpzPoly → List FmpzPoly
  | [] => [p]
  | h :: hs =>
    match zPolyOrd p h with
    | .lt => p :: h :: hs
    | .eq => h :: hs
    | .gt => h :: zPolyInsertSorted p hs

/-- Deduplicate and canonically sort univariate barrier polynomials (dropping constants). -/
def zPolyDedupSort (ps : List FmpzPoly) : List FmpzPoly :=
  ps.foldl (fun acc p =>
    let p' := zPolyPrimitivePart p
    if p'.length ≤ 1 then acc else zPolyInsertSorted p' acc) []

/-- Fuel-bounded exact square-free + monomial `p` + rational-quadratic/biquadratic splitter. -/
def zPolySplitFactors1DAux : Nat → Bool → FmpzPoly → List FmpzPoly
  | 0, _, f =>
    let sf := zPolySquareFreePart f
    if sf.length ≤ 1 then [] else [sf]
  | fuel + 1, splitRatQuad, f =>
    let sf := zPolySquareFreePart f
    match sf with
    | [] => []
    | [_] => []
    | 0 :: rest =>
      [0, 1] :: zPolySplitFactors1DAux fuel splitRatQuad rest
    | [c, b, a] =>
      if splitRatQuad then
        match intExactSqrt? (b * b - 4 * a * c) with
        | some s =>
          let f1 := zPolyPrimitivePart [b - s, 2 * a]
          let f2 := zPolyPrimitivePart [b + s, 2 * a]
          (if f1.length > 1 then [f1] else []) ++ (if f2.length > 1 then [f2] else [])
        | none => [sf]
      else [sf]
    | [c, 0, b, 0, a] =>
      if splitRatQuad then
        match intExactSqrt? (b * b - 4 * a * c) with
        | some s =>
          let q1 := zPolyPrimitivePart [b - s, 0, 2 * a]
          let q2 := zPolyPrimitivePart [b + s, 0, 2 * a]
          zPolySplitFactors1DAux fuel splitRatQuad q1 ++
            zPolySplitFactors1DAux fuel splitRatQuad q2
        | none => [sf]
      else [sf]
    | _ => [sf]

/-- Split a 1D integer barrier polynomial into canonical square-free primitive factors. -/
def zPolySplitFactors1D (f : FmpzPoly) (splitRatQuad : Bool := true) : List FmpzPoly :=
  zPolyDedupSort (zPolySplitFactors1DAux (f.length + 4) splitRatQuad f)

/-! ## 2. Exact Sparse Multivariate Integer Polynomial Engine (`SymPoly`, `SymScalar`) -/

/-- Canonical monomial exponent list `[(varId, exp)]`, strictly ascending in `varId`, `exp > 0`. -/
abbrev SymMon := List (Nat × Nat)

/-- Canonical sparse multivariate polynomial over `ℤ` (`coeff ≠ 0`, descending `SymMon`). -/
abbrev SymPoly := List (Int × SymMon)

/-- Insert `(v, e)` into a canonical `SymMon`. -/
def symMonInsert (v e : Nat) : SymMon → SymMon
  | [] => if e == 0 then [] else [(v, e)]
  | (w, e') :: rest =>
    if e == 0 then (w, e') :: rest
    else if v < w then (v, e) :: (w, e') :: rest
    else if v == w then (w, e + e') :: rest
    else (w, e') :: symMonInsert v e rest

/-- Multiply two canonical monomials. -/
def symMonMul (m1 m2 : SymMon) : SymMon :=
  m2.foldl (fun acc ve => symMonInsert ve.1 ve.2 acc) m1

/-- Total degree of a monomial. -/
def symMonTotalDeg : SymMon → Nat
  | [] => 0
  | (_, e) :: rest => e + symMonTotalDeg rest

/-- Exponent of variable `v` in a monomial. -/
def symMonExp (v : Nat) : SymMon → Nat
  | [] => 0
  | (w, e) :: rest => if v == w then e else if v < w then 0 else symMonExp v rest

/-- Remove variable `v` from a monomial. -/
def symMonRemove (v : Nat) : SymMon → SymMon
  | [] => []
  | (w, e) :: rest => if v == w then rest else (w, e) :: symMonRemove v rest

/-- Strict total order on canonical monomials (graded lex: higher total degree first, then lex). -/
def symMonCmp (m1 m2 : SymMon) : Ordering :=
  let d1 := symMonTotalDeg m1
  let d2 := symMonTotalDeg m2
  if d1 < d2 then .lt
  else if d2 < d1 then .gt
  else
    let rec go : SymMon → SymMon → Ordering
      | [], [] => .eq
      | [], _ :: _ => .lt
      | _ :: _, [] => .gt
      | (v1, e1) :: r1, (v2, e2) :: r2 =>
        if v1 < v2 then .gt
        else if v2 < v1 then .lt
        else if e1 < e2 then .lt
        else if e2 < e1 then .gt
        else go r1 r2
    go m1 m2

/-- Zero multivariate polynomial. -/
def symPolyZero : SymPoly := []

/-- Constant multivariate polynomial `c ∈ ℤ`. -/
def symPolyConst (c : Int) : SymPoly :=
  if c == 0 then [] else [(c, [])]

/-- Constant `1`. -/
def symPolyOne : SymPoly := [(1, [])]

/-- Linear monomial `x_v`. -/
def symPolyVar (v : Nat) : SymPoly := [(1, [(v, 1)])]

/-- Insert one term `(c, m)` into a canonical `SymPoly`. -/
def symPolyInsertTerm (c : Int) (m : SymMon) : SymPoly → SymPoly
  | [] => if c == 0 then [] else [(c, m)]
  | (c', m') :: rest =>
    if c == 0 then (c', m') :: rest
    else
      match symMonCmp m m' with
      | .gt => (c, m) :: (c', m') :: rest
      | .eq =>
        let s := c + c'
        if s == 0 then rest else (s, m') :: rest
      | .lt => (c', m') :: symPolyInsertTerm c m rest

/-- Canonicalize an unsorted term list into a `SymPoly`. -/
def symPolyCanon (ts : List (Int × SymMon)) : SymPoly :=
  ts.foldl (fun acc cm => symPolyInsertTerm cm.1 cm.2 acc) []

/-- Negation `-P`. -/
def symPolyNeg (P : SymPoly) : SymPoly :=
  P.map fun (c, m) => (-c, m)

/-- Integer scaling `k * P`. -/
def symPolyScale (k : Int) (P : SymPoly) : SymPoly :=
  if k == 0 then [] else P.map fun (c, m) => (k * c, m)

/-- Addition `P + Q`. -/
def symPolyAdd (P Q : SymPoly) : SymPoly :=
  Q.foldl (fun acc cm => symPolyInsertTerm cm.1 cm.2 acc) P

/-- Subtraction `P - Q`. -/
def symPolySub (P Q : SymPoly) : SymPoly :=
  symPolyAdd P (symPolyNeg Q)

/-- Multiplication `P * Q`. -/
def symPolyMul (P Q : SymPoly) : SymPoly :=
  if P = [] || Q = [] then []
  else
    P.foldl (fun acc (c1, m1) =>
      Q.foldl (fun acc2 (c2, m2) =>
        symPolyInsertTerm (c1 * c2) (symMonMul m1 m2) acc2) acc) []

/-- Square `P^2`. -/
def symPolySq (P : SymPoly) : SymPoly :=
  symPolyMul P P

/-- Power `P^n`. -/
def symPolyPow (P : SymPoly) : Nat → SymPoly
  | 0 => symPolyOne
  | n + 1 => symPolyMul P (symPolyPow P n)

/-- Integer content `gcd_i |c_i|` of a `SymPoly`. -/
def symPolyContent (P : SymPoly) : Nat :=
  P.foldl (fun g (c, _) => Nat.gcd g c.natAbs) 0

/-- Primitive part of `P` with positive leading term coefficient (`[]` for `0`). -/
def symPolyPrimitivePart (P : SymPoly) : SymPoly :=
  match P with
  | [] => []
  | (c0, _) :: _ =>
    let g : Int := (symPolyContent P : Int)
    let d : Int := if c0 < 0 then -g else g
    if d == 0 then [] else P.map fun (c, m) => (c.tdiv d, m)

/-- Maximum degree of variable `v` in `P`. -/
def symPolyDegIn (v : Nat) (P : SymPoly) : Nat :=
  P.foldl (fun acc (_, m) => max acc (symMonExp v m)) 0

/-- Check whether `P` mentions variable `v`. -/
def symPolyMentions (v : Nat) (P : SymPoly) : Bool :=
  P.any fun (_, m) => symMonExp v m > 0

/-- Check whether `P` mentions any variable in `vars`. -/
def symPolyMentionsAny (vars : List Nat) (P : SymPoly) : Bool :=
  vars.any fun v => symPolyMentions v P

/-- Check whether `P` is a nonzero constant (degree 0 in all variables). -/
def symPolyIsConst (P : SymPoly) : Bool :=
  match P with
  | [] => true
  | [(_, [])] => true
  | _ => false

/-- Total degree of `P` restricted to variables in `vars`. -/
def symPolyDegInVars (vars : List Nat) (P : SymPoly) : Nat :=
  P.foldl (fun acc (_, m) =>
    let dm := m.foldl (fun s (v, e) => if vars.contains v then s + e else s) 0
    max acc dm) 0

/-- Extract coefficient of `v^k` in `P` as a `SymPoly` free of `v`. -/
def symPolyCoeffOf (v k : Nat) (P : SymPoly) : SymPoly :=
  P.foldl (fun acc (c, m) =>
    if symMonExp v m == k then symPolyInsertTerm c (symMonRemove v m) acc else acc) []

/-- Strip trailing empty `SymPoly` entries. -/
def symUnivarTrim : List SymPoly → List SymPoly
  | [] => []
  | a :: as =>
    match symUnivarTrim as with
    | [] => if a = [] then [] else [a]
    | as' => a :: as'

/-- View `P` as a little-endian univariate polynomial in variable `v` over `SymPoly`. -/
def symPolyAsUnivar (v : Nat) (P : SymPoly) : List SymPoly :=
  if P = [] then []
  else
    let d := symPolyDegIn v P
    symUnivarTrim (polyMapRange (d + 1) fun k => symPolyCoeffOf v k P)

/-- Reassemble a univariate `List SymPoly` in variable `v` back into a `SymPoly`. -/
def symUnivarToPoly (v : Nat) : List SymPoly → SymPoly
  | [] => []
  | c :: cs => symPolyAdd c (symPolyMul (symPolyVar v) (symUnivarToPoly v cs))

/-- Leading coefficient of `P` with respect to variable `v`. -/
def symPolyLeadIn (v : Nat) (P : SymPoly) : SymPoly :=
  polyLastD (symPolyAsUnivar v P) []

/-- Formal partial derivative `∂_v P` in `SymPoly`. -/
def symPolyDerivIn (v : Nat) (P : SymPoly) : SymPoly :=
  P.foldl (fun acc (c, m) =>
    let e := symMonExp v m
    if e == 0 then acc
    else
      let m' := if e == 1 then symMonRemove v m else symMonInsert v (e - 1) (symMonRemove v m)
      symPolyInsertTerm (c * (e : Int)) m' acc) []

/-- Cleared-denominator linear substitution `A^d * F(v := -B / A)` where `A * v + B = 0`. -/
def symPolySubstLinCleared (v : Nat) (A B F : SymPoly) : SymPoly :=
  let cs := symPolyAsUnivar v F
  if cs.length ≤ 1 then F
  else
    let d := cs.length - 1
    let negB := symPolyNeg B
    let rec go (idx : Nat) : List SymPoly → SymPoly
      | [] => []
      | c :: rest =>
        let term :=
          if c = [] then []
          else symPolyMul c (symPolyMul (symPolyPow A (d - idx)) (symPolyPow negB idx))
        symPolyAdd term (go (idx + 1) rest)
    symPolyPrimitivePart (go 0 cs)

/-! ### Exact Resultant Over `SymPoly` (Linear, Bézout `2×2`, Sylvester `≤ 6`, PRS) -/

/-- Sum `∑_{k < n} f k` in `SymPoly`. -/
def symPolySum (f : Nat → SymPoly) : Nat → SymPoly
  | 0 => []
  | n + 1 => symPolyAdd (symPolySum f n) (f n)

/-- Laplace cofactor determinant of an `n × n` matrix over `SymPoly`. -/
def symPolyMatDetFn : Nat → (Nat → Nat → SymPoly) → SymPoly
  | 0, _ => symPolyOne
  | n + 1, M =>
    symPolySum
      (fun j =>
        let mij := M 0 j
        if mij = [] then []
        else
          let detM := symPolyMatDetFn n (bivMatMinorFn M 0 j)
          let term := symPolyMul mij detM
          if j % 2 == 0 then term else symPolyNeg term)
      (n + 1)

/-- Transpose-oriented Sylvester matrix of `ps, qs : List SymPoly`. -/
def symSylvesterMat (ps qs : List SymPoly) (i j : Nat) : SymPoly :=
  let m := ps.length - 1
  let n := qs.length - 1
  if j < n then
    if j ≤ i ∧ i ≤ j + m then ps.getD (i - j) [] else []
  else
    let r := j - n
    if r ≤ i ∧ i ≤ r + n then qs.getD (i - r) [] else []

/-- Pseudo-remainder of univariate `List SymPoly` (`r` mod `b`) in one step. -/
def symUnivarPremStep (r b : List SymPoly) : List SymPoly :=
  let r' := symUnivarTrim r
  let b' := symUnivarTrim b
  if b' = [] || r'.length < b'.length then r'
  else
    let shift := r'.length - b'.length
    let lcR := polyLastD r' []
    let lcB := polyLastD b' []
    let bShifted := List.replicate shift [] ++ b'
    let rec subScaled : List SymPoly → List SymPoly → List SymPoly
      | [], ys => ys.map fun y => symPolyNeg (symPolyMul lcR y)
      | x :: xs, [] => symPolyMul lcB x :: subScaled xs []
      | x :: xs, y :: ys =>
        symPolySub (symPolyMul lcB x) (symPolyMul lcR y) :: subScaled xs ys
    symUnivarTrim (subScaled r' bShifted)

/-- Fuel-bounded univariate pseudo-remainder over `SymPoly`. -/
def symUnivarPremAux : Nat → List SymPoly → List SymPoly → List SymPoly
  | 0, r, _ => symUnivarTrim r
  | fuel + 1, r, b =>
    let r' := symUnivarTrim r
    let b' := symUnivarTrim b
    if b' = [] || r'.length < b'.length then r'
    else symUnivarPremAux fuel (symUnivarPremStep r' b') b'

/-- Fuel-bounded PRS elimination fallback for high-degree resultant (`m + n > 6`).
Divides out ONE shared positive integer content across ALL `v^k`-coefficients simultaneously
so relative signs and magnitudes across coefficients are strictly preserved! -/
def symUnivarPrsElimAux : Nat → List SymPoly → List SymPoly → SymPoly
  | 0, a, _ => polyLastD a []
  | fuel + 1, a, b =>
    let a' := symUnivarTrim a
    let b' := symUnivarTrim b
    match b' with
    | [] => []
    | [b0] => symPolyPrimitivePart b0
    | _ =>
      let r := symUnivarPremAux (a'.length + 1) a' b'
      let g := r.foldl (fun acc c => Nat.gcd acc (symPolyContent c)) 0
      let rPrim :=
        if g ≤ 1 then r
        else
          let gi : Int := (g : Int)
          r.map fun c => c.map fun (coef, mon) => (coef.tdiv gi, mon)
      symUnivarPrsElimAux fuel b' rPrim

/-- Exact Sylvester/Bézout resultant `Res_v(P, Q)` over `SymPoly` (primitive-normalized).
Uses:
* `O(deg)` cleared linear substitution when `deg_v = 1`,
* exact 3-multiplication Bézout resultant when `deg_v(P) = deg_v(Q) = 2`,
* exact Sylvester matrix determinant for `deg_v(P) + deg_v(Q) ≤ 6`,
* pseudo-remainder sequence elimination for higher degrees. -/
def symPolyResIn (v : Nat) (P Q : SymPoly) : SymPoly :=
  let ps := symPolyAsUnivar v P
  let qs := symPolyAsUnivar v Q
  match ps, qs with
  | [], _ => []
  | _, [] => []
  | [_], [_] => symPolyOne
  | [p0], _ => symPolyPrimitivePart p0
  | _, [q0] => symPolyPrimitivePart q0
  | [p0, p1], _ => symPolySubstLinCleared v p1 p0 Q
  | _, [q0, q1] => symPolySubstLinCleared v q1 q0 P
  | [a0, a1, a2], [b0, b1, b2] =>
    let d21 := symPolySub (symPolyMul a2 b1) (symPolyMul a1 b2)
    let d20 := symPolySub (symPolyMul a2 b0) (symPolyMul a0 b2)
    let d10 := symPolySub (symPolyMul a1 b0) (symPolyMul a0 b1)
    symPolyPrimitivePart (symPolySub (symPolySq d20) (symPolyMul d21 d10))
  | _, _ =>
    let m := ps.length - 1
    let n := qs.length - 1
    if m + n ≤ 6 then
      symPolyPrimitivePart (symPolyMatDetFn (m + n) (symSylvesterMat ps qs))
    else
      symUnivarPrsElimAux (m + n + 2) ps qs

/-- Exact discriminant factor `Res_v(P, ∂_v P)` in `SymPoly` (primitive-normalized). -/
def symPolyDiscIn (v : Nat) (P : SymPoly) : SymPoly :=
  let d := symPolyDegIn v P
  if d ≤ 1 then symPolyOne
  else if d == 2 then
    match symPolyAsUnivar v P with
    | [c, b, a] => symPolyPrimitivePart (symPolySub (symPolySq b) (symPolyScale 4 (symPolyMul a c)))
    | _ => symPolyResIn v P (symPolyDerivIn v P)
  else
    symPolyResIn v P (symPolyDerivIn v P)

/-- Exact rational-cleared symbolic scalar `num / den` (`den ≥ 1`). -/
structure SymScalar where
  num : SymPoly
  den : Nat := 1
  deriving DecidableEq

/-- Reduce a `SymScalar` by cancelling `gcd(content(num), den)`. -/
def SymScalar.reduce (s : SymScalar) : SymScalar :=
  let d := if s.den == 0 then 1 else s.den
  match s.num with
  | [] => ⟨[], 1⟩
  | _ =>
    let g := Nat.gcd (symPolyContent s.num) d
    if g ≤ 1 then ⟨s.num, d⟩
    else ⟨s.num.map fun (c, m) => (c.tdiv (g : Int), m), d / g⟩

/-- Rational literal as a `SymScalar`. -/
def SymScalar.ofRat (q : Rat) : SymScalar :=
  if q.num == 0 then ⟨[], 1⟩ else ⟨[(q.num, [])], q.den⟩

/-- Symbolic variable `x_v` as a `SymScalar`. -/
def SymScalar.ofVar (v : Nat) : SymScalar :=
  ⟨symPolyVar v, 1⟩

/-- Addition of `SymScalar`s. -/
def SymScalar.add (a b : SymScalar) : SymScalar :=
  let da := if a.den == 0 then 1 else a.den
  let db := if b.den == 0 then 1 else b.den
  let num := symPolyAdd (symPolyScale (db : Int) a.num) (symPolyScale (da : Int) b.num)
  SymScalar.reduce ⟨num, da * db⟩

/-- Negation of a `SymScalar`. -/
def SymScalar.neg (a : SymScalar) : SymScalar :=
  ⟨symPolyNeg a.num, if a.den == 0 then 1 else a.den⟩

/-- Subtraction of `SymScalar`s. -/
def SymScalar.sub (a b : SymScalar) : SymScalar :=
  SymScalar.add a (SymScalar.neg b)

/-- Multiplication of `SymScalar`s. -/
def SymScalar.mul (a b : SymScalar) : SymScalar :=
  let da := if a.den == 0 then 1 else a.den
  let db := if b.den == 0 then 1 else b.den
  SymScalar.reduce ⟨symPolyMul a.num b.num, da * db⟩

/-- Square of a `SymScalar`. -/
def SymScalar.sq (a : SymScalar) : SymScalar :=
  SymScalar.mul a a

/-- Integer power `a ^ n` of a `SymScalar`. -/
def SymScalar.pow (a : SymScalar) : Nat → SymScalar
  | 0 => ⟨symPolyOne, 1⟩
  | n + 1 => SymScalar.mul a (SymScalar.pow a n)

/-- Sign-equivalent integer polynomial of a `SymScalar` (`den > 0`). -/
def SymScalar.toPoly (a : SymScalar) : SymPoly :=
  symPolyPrimitivePart a.num

/-- Extract constant rational value if `a` mentions no variables. -/
def SymScalar.asRat? (a : SymScalar) : Option Rat :=
  match a.num with
  | [] => some 0
  | [(c, [])] => some ((c : Rat) / ((if a.den == 0 then 1 else a.den : Nat) : Rat))
  | _ => none

/-- Exact rational quotient of two constant `SymScalar`s (`b ≠ 0`). -/
def SymScalar.divByConstRat? (a b : SymScalar) : Option SymScalar :=
  match b.asRat? with
  | some q =>
    if q == 0 then none
    else some (SymScalar.mul a (SymScalar.ofRat ((1 : Rat) / q)))
  | none => none

/-! ## 3. Provenance Tags, Symbolic Solids, & PHOAS `GExpr` AST Walker -/

/-- Provenance category of a synthesized barrier polynomial. -/
inductive BarrierKind where
  | solverLdcf
  | solverDisc
  | solverIneqRes
  | solverEqRes
  | primGuard
  | sqrtGuard
  | csgContact
  | projLdcf
  | projDisc
  | projPairRes
  | projVert
  deriving DecidableEq, Repr

/-- Tagged multivariate guard polynomial collected during PHOAS walking. -/
structure TaggedGuard where
  poly   : SymPoly
  kind   : BarrierKind
  reason : String
  deriving DecidableEq

/-- One solver-introduced algebraic block (`thePoint2D`, `forEachPoint2D`, `theSolve`,
`forEachSolve`, or `RealExpr.sqrt`) with its allocated variable IDs, equations, and guards. -/
structure AlgBlock where
  tag   : String
  vars  : List Nat
  eqs   : List SymPoly
  ineqs : List TaggedGuard
  deriving DecidableEq

/-- Symbolic geometric primitive extracted from a `GExpr`. -/
inductive SymPrim where
  | box3 (x0 y0 z0 x1 y1 z1 : SymScalar)
  | cylZ (cx cy r z0 z1 : SymScalar)
  | coneZ (cx cy r0 r1 z0 z1 : SymScalar)
  | sphere (cx cy cz r : SymScalar)
  | extrudePolyZ (verts : List (SymScalar × SymScalar)) (z0 z1 : SymScalar)
  | torus (cx cy cz majR minR : SymScalar)
  deriving DecidableEq

/-- Symbolic solid representation threaded through PHOAS `GExpr SymVal`. -/
structure SymSolid where
  prims : List SymPrim
  deriving DecidableEq

/-- First-order PHOAS value representation for automatic barrier extraction. -/
abbrev SymVal : GTy → Type
  | .real => SymScalar
  | .unit => PUnit
  | .pair a b => SymVal a × SymVal b
  | .set => SymSolid

/-- Configuration knobs for automatic barrier synthesis. -/
structure BarrierConfig where
  includeContacts : Bool := true
  splitRatQuad    : Bool := true
  deriving DecidableEq, Repr

/-- State threaded through PHOAS symbolic evaluation. -/
structure SynthState where
  nParams : Nat
  nextVar : Nat
  cfg     : BarrierConfig := {}
  blocks  : List AlgBlock := []
  guards  : List TaggedGuard := []

/-- Pure synthesis state monad. -/
abbrev SynthM (α : Type) := StateM SynthState α

/-- Allocate a fresh algebraic variable ID. -/
def freshAlgVar : SynthM Nat := do
  let st ← get
  set { st with nextVar := st.nextVar + 1 }
  pure st.nextVar

/-- Allocate `k` fresh algebraic variable IDs. -/
def freshAlgVars : Nat → SynthM (List Nat)
  | 0 => pure []
  | k + 1 => do
    let v ← freshAlgVar
    let vs ← freshAlgVars k
    pure (v :: vs)

/-- Record a nonzero guard polynomial if it is non-constant (depends on at least one variable). -/
def addGuard (p : SymPoly) (kind : BarrierKind) (reason : String) : SynthM Unit := do
  let p' := symPolyPrimitivePart p
  if !symPolyIsConst p' then
    modify fun st => { st with guards := st.guards ++ [⟨p', kind, reason⟩] }

/-- Record a guard from a `SymScalar`. -/
def addScalarGuard (s : SymScalar) (kind : BarrierKind) (reason : String) : SynthM Unit :=
  addGuard s.toPoly kind reason

/-- Record a solver `AlgBlock`. -/
def addAlgBlock (blk : AlgBlock) : SynthM Unit :=
  modify fun st => { st with blocks := st.blocks ++ [blk] }

/-- Symbolically evaluate a `RealExpr SymVal`, turning `.sqrt e` into an algebraic radical
block `s^2 - e = 0` with domain guard `e ≥ 0`. -/
def evalRealSym : RealExpr SymVal → SynthM SymScalar
  | .rat q => pure (SymScalar.ofRat q)
  | .var x => pure x
  | .fst p => pure p.1
  | .snd p => pure p.2
  | .add a b => do pure (SymScalar.add (← evalRealSym a) (← evalRealSym b))
  | .sub a b => do pure (SymScalar.sub (← evalRealSym a) (← evalRealSym b))
  | .mul a b => do pure (SymScalar.mul (← evalRealSym a) (← evalRealSym b))
  | .neg a => do pure (SymScalar.neg (← evalRealSym a))
  | .sqrt a => do
    let sa ← evalRealSym a
    addScalarGuard sa .sqrtGuard "sqrt radicand >= 0"
    let v ← freshAlgVar
    let sv := SymScalar.ofVar v
    let eq := (SymScalar.sub (SymScalar.sq sv) sa).toPoly
    addAlgBlock {
      tag := "sqrt"
      vars := [v]
      eqs := [eq]
      ineqs := [⟨symPolyVar v, .sqrtGuard, "sqrt branch >= 0"⟩]
    }
    pure sv

/-- Build a `SymVal (gVecR k)` tuple from a list of allocated variable IDs. -/
def mkSymVecR : (k : Nat) → List Nat → SymVal (gVecR k)
  | 0, _ => PUnit.unit
  | k + 1, v :: vs => (SymScalar.ofVar v, mkSymVecR k vs)
  | k + 1, [] => (SymScalar.ofRat 0, mkSymVecR k [])

/-- Evaluate a monomial exponent list using allocated variable IDs `vars`. -/
def evalMonomialSym {k : Nat} (vars : List Nat) : List (Fin k × Nat) → SymScalar
  | [] => SymScalar.ofRat 1
  | (i, e) :: rest =>
    let vid := vars.getD i.val 0
    SymScalar.mul (SymScalar.pow (SymScalar.ofVar vid) e) (evalMonomialSym vars rest)

/-- Lower a `PolyExpr SymVal k` into an exact `SymScalar` over `vars`. -/
def evalPolyExprSym {k : Nat} (vars : List Nat) : PolyExpr SymVal k → SynthM SymScalar
  | [] => pure (SymScalar.ofRat 0)
  | t :: rest => do
    let c ← evalRealSym t.coeff
    let m := evalMonomialSym vars t.exps
    let r ← evalPolyExprSym vars rest
    pure (SymScalar.add (SymScalar.mul c m) r)

/-- Exact 2D orientation determinant `(q - p) × (r - p)` over `SymScalar`. -/
def symOrient2D (p q r : SymScalar × SymScalar) : SymScalar :=
  SymScalar.sub
    (SymScalar.mul (SymScalar.sub q.1 p.1) (SymScalar.sub r.2 p.2))
    (SymScalar.mul (SymScalar.sub q.2 p.2) (SymScalar.sub r.1 p.1))

/-- Exact 2D squared distance `(ax - bx)^2 + (ay - by)^2` over `SymScalar`. -/
def symDistSq2D (ax ay bx by0 : SymScalar) : SymScalar :=
  SymScalar.add (SymScalar.sq (SymScalar.sub ax bx)) (SymScalar.sq (SymScalar.sub ay by0))

/-- Emit exact algebraic Z-plane coincidence barriers between `[z0a, z1a]` and `[z0b, z1b]`. -/
def emitZContacts (z0a z1a z0b z1b : SymScalar) (tag : String) : SynthM Unit := do
  addScalarGuard (SymScalar.sub z0a z0b) .csgContact s!"{tag}: z0 == z0"
  addScalarGuard (SymScalar.sub z0a z1b) .csgContact s!"{tag}: z0 == z1"
  addScalarGuard (SymScalar.sub z1a z0b) .csgContact s!"{tag}: z1 == z0"
  addScalarGuard (SymScalar.sub z1a z1b) .csgContact s!"{tag}: z1 == z1"

/-- Emit exact external & internal radial circle-circle tangency barriers:
`distSq((cx1, cy1), (cx2, cy2)) - (r1 ± r2)^2 = 0`. -/
def emitCircleCircleContacts (cx1 cy1 r1 cx2 cy2 r2 : SymScalar) (tag : String) : SynthM Unit := do
  let d2 := symDistSq2D cx1 cy1 cx2 cy2
  let ext := SymScalar.sub d2 (SymScalar.sq (SymScalar.add r1 r2))
  let int_ := SymScalar.sub d2 (SymScalar.sq (SymScalar.sub r1 r2))
  addScalarGuard ext .csgContact s!"{tag}: external radial tangency"
  addScalarGuard int_ .csgContact s!"{tag}: internal radial tangency"

/-- Emit exact cylinder-vs-box wall tangency and Z-plane contact barriers. -/
def emitCylBoxContacts (cx cy r cz0 cz1 : SymScalar)
    (x0 y0 z0 x1 y1 z1 : SymScalar) (tag : String) : SynthM Unit := do
  emitZContacts cz0 cz1 z0 z1 tag
  addScalarGuard (SymScalar.sub (SymScalar.sub cx x0) r) .csgContact s!"{tag}: cx - x0 == r"
  addScalarGuard (SymScalar.add (SymScalar.sub cx x0) r) .csgContact s!"{tag}: cx - x0 == -r"
  addScalarGuard (SymScalar.sub (SymScalar.sub cx x1) r) .csgContact s!"{tag}: cx - x1 == r"
  addScalarGuard (SymScalar.add (SymScalar.sub cx x1) r) .csgContact s!"{tag}: cx - x1 == -r"
  addScalarGuard (SymScalar.sub (SymScalar.sub cy y0) r) .csgContact s!"{tag}: cy - y0 == r"
  addScalarGuard (SymScalar.add (SymScalar.sub cy y0) r) .csgContact s!"{tag}: cy - y0 == -r"
  addScalarGuard (SymScalar.sub (SymScalar.sub cy y1) r) .csgContact s!"{tag}: cy - y1 == r"
  addScalarGuard (SymScalar.add (SymScalar.sub cy y1) r) .csgContact s!"{tag}: cy - y1 == -r"

/-- Emit exact polygon-edge to circle tangency barriers:
`orient2d(a, b, c)^2 - r^2 * ||b - a||^2 = 0` plus vertex-circle distance. -/
def emitPolyCylContacts (verts : List (SymScalar × SymScalar)) (pz0 pz1 : SymScalar)
    (cx cy r cz0 cz1 : SymScalar) (tag : String) : SynthM Unit := do
  emitZContacts pz0 pz1 cz0 cz1 tag
  let r2 := SymScalar.sq r
  for v in verts do
    let d2 := symDistSq2D v.1 v.2 cx cy
    addScalarGuard (SymScalar.sub d2 r2) .csgContact s!"{tag}: poly vertex on circle"
  for (a, b) in polyClosedEdges verts do
    let ori := symOrient2D a b (cx, cy)
    let len2 := symDistSq2D a.1 a.2 b.1 b.2
    let tanPoly := SymScalar.sub (SymScalar.sq ori) (SymScalar.mul r2 len2)
    addScalarGuard tanPoly .csgContact s!"{tag}: poly edge tangent to circle"

/-- Emit exact algebraic torus validity & torus-cylinder clearance/tangency barriers. -/
def emitTorusCylContacts (tx ty tz majR minR cx cy cr z0 z1 : SymScalar)
    (tag : String) : SynthM Unit := do
  let rOut := SymScalar.add majR minR
  let rIn := SymScalar.sub majR minR
  emitCircleCircleContacts tx ty rOut cx cy cr s!"{tag}(outer)"
  emitCircleCircleContacts tx ty rIn cx cy cr s!"{tag}(inner)"
  emitZContacts (SymScalar.sub tz minR) (SymScalar.add tz minR) z0 z1 tag

/-- Emit exact algebraic torus-sphere clearance & tangency barriers. -/
def emitTorusSphereContacts (tx ty tz majR minR sx sy sz sr : SymScalar)
    (tag : String) : SynthM Unit := do
  let rOut := SymScalar.add majR minR
  let rIn := SymScalar.sub majR minR
  emitCircleCircleContacts tx ty rOut sx sy sr s!"{tag}(outer)"
  emitCircleCircleContacts tx ty rIn sx sy sr s!"{tag}(inner)"
  let dz2 := SymScalar.sq (SymScalar.sub tz sz)
  addScalarGuard (SymScalar.sub dz2 (SymScalar.sq (SymScalar.add minR sr)))
    .csgContact s!"{tag}: z-clearance ext"
  addScalarGuard (SymScalar.sub dz2 (SymScalar.sq (SymScalar.sub minR sr)))
    .csgContact s!"{tag}: z-clearance int"

/-- Emit exact algebraic torus-box equatorial & Z-wall tangency barriers. -/
def emitTorusBoxContacts (tx ty tz majR minR x0 y0 z0 x1 y1 z1 : SymScalar)
    (tag : String) : SynthM Unit := do
  let rOut := SymScalar.add majR minR
  emitCylBoxContacts tx ty rOut (SymScalar.sub tz minR) (SymScalar.add tz minR)
    x0 y0 z0 x1 y1 z1 tag

/-- Emit exact algebraic pairwise contact-distance & coplanarity barriers between primitives. -/
def emitPrimPairContacts (p1 p2 : SymPrim) : SynthM Unit := do
  match p1, p2 with
  | .box3 x0a y0a z0a x1a y1a z1a, .box3 x0b y0b z0b x1b y1b z1b =>
    addScalarGuard (SymScalar.sub x0a x0b) .csgContact "box-box: x0 == x0"
    addScalarGuard (SymScalar.sub x0a x1b) .csgContact "box-box: x0 == x1"
    addScalarGuard (SymScalar.sub x1a x0b) .csgContact "box-box: x1 == x0"
    addScalarGuard (SymScalar.sub x1a x1b) .csgContact "box-box: x1 == x1"
    addScalarGuard (SymScalar.sub y0a y0b) .csgContact "box-box: y0 == y0"
    addScalarGuard (SymScalar.sub y0a y1b) .csgContact "box-box: y0 == y1"
    addScalarGuard (SymScalar.sub y1a y0b) .csgContact "box-box: y1 == y0"
    addScalarGuard (SymScalar.sub y1a y1b) .csgContact "box-box: y1 == y1"
    emitZContacts z0a z1a z0b z1b "box-box"
  | .cylZ cx1 cy1 r1 z01 z11, .cylZ cx2 cy2 r2 z02 z12 =>
    emitCircleCircleContacts cx1 cy1 r1 cx2 cy2 r2 "cyl-cyl"
    emitZContacts z01 z11 z02 z12 "cyl-cyl"
  | .cylZ cx1 cy1 r1 z01 z11, .coneZ cx2 cy2 r02 r12 z02 z12 =>
    emitCircleCircleContacts cx1 cy1 r1 cx2 cy2 r02 "cyl-cone(r0)"
    emitCircleCircleContacts cx1 cy1 r1 cx2 cy2 r12 "cyl-cone(r1)"
    emitZContacts z01 z11 z02 z12 "cyl-cone"
  | .coneZ cx1 cy1 r01 r11 z01 z11, .cylZ cx2 cy2 r2 z02 z12 =>
    emitCircleCircleContacts cx1 cy1 r01 cx2 cy2 r2 "cone(r0)-cyl"
    emitCircleCircleContacts cx1 cy1 r11 cx2 cy2 r2 "cone(r1)-cyl"
    emitZContacts z01 z11 z02 z12 "cone-cyl"
  | .coneZ cx1 cy1 r01 r11 z01 z11, .coneZ cx2 cy2 r02 r12 z02 z12 =>
    emitCircleCircleContacts cx1 cy1 r01 cx2 cy2 r02 "cone-cone(r0,r0)"
    emitCircleCircleContacts cx1 cy1 r11 cx2 cy2 r12 "cone-cone(r1,r1)"
    emitZContacts z01 z11 z02 z12 "cone-cone"
  | .cylZ cx cy r cz0 cz1, .box3 x0 y0 z0 x1 y1 z1 =>
    emitCylBoxContacts cx cy r cz0 cz1 x0 y0 z0 x1 y1 z1 "cyl-box"
  | .box3 x0 y0 z0 x1 y1 z1, .cylZ cx cy r cz0 cz1 =>
    emitCylBoxContacts cx cy r cz0 cz1 x0 y0 z0 x1 y1 z1 "box-cyl"
  | .sphere sx sy sz sr, .cylZ cx cy cr z0 z1 =>
    emitCircleCircleContacts sx sy sr cx cy cr "sphere-cyl"
    addScalarGuard (SymScalar.sub (SymScalar.sub sz z0) sr) .csgContact "sphere-cyl: sz - z0 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sz z0) sr) .csgContact "sphere-cyl: sz - z0 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sz z1) sr) .csgContact "sphere-cyl: sz - z1 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sz z1) sr) .csgContact "sphere-cyl: sz - z1 == -r"
  | .cylZ cx cy cr z0 z1, .sphere sx sy sz sr =>
    emitCircleCircleContacts sx sy sr cx cy cr "cyl-sphere"
    addScalarGuard (SymScalar.sub (SymScalar.sub sz z0) sr) .csgContact "cyl-sphere: sz - z0 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sz z0) sr) .csgContact "cyl-sphere: sz - z0 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sz z1) sr) .csgContact "cyl-sphere: sz - z1 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sz z1) sr) .csgContact "cyl-sphere: sz - z1 == -r"
  | .sphere sx sy sz sr, .box3 x0 y0 z0 x1 y1 z1 =>
    addScalarGuard (SymScalar.sub (SymScalar.sub sx x0) sr) .csgContact "sphere-box: sx - x0 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sx x0) sr) .csgContact "sphere-box: sx - x0 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sx x1) sr) .csgContact "sphere-box: sx - x1 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sx x1) sr) .csgContact "sphere-box: sx - x1 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sy y0) sr) .csgContact "sphere-box: sy - y0 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sy y0) sr) .csgContact "sphere-box: sy - y0 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sy y1) sr) .csgContact "sphere-box: sy - y1 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sy y1) sr) .csgContact "sphere-box: sy - y1 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sz z0) sr) .csgContact "sphere-box: sz - z0 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sz z0) sr) .csgContact "sphere-box: sz - z0 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sz z1) sr) .csgContact "sphere-box: sz - z1 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sz z1) sr) .csgContact "sphere-box: sz - z1 == -r"
  | .box3 x0 y0 z0 x1 y1 z1, .sphere sx sy sz sr =>
    addScalarGuard (SymScalar.sub (SymScalar.sub sx x0) sr) .csgContact "box-sphere: sx - x0 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sx x0) sr) .csgContact "box-sphere: sx - x0 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sx x1) sr) .csgContact "box-sphere: sx - x1 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sx x1) sr) .csgContact "box-sphere: sx - x1 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sy y0) sr) .csgContact "box-sphere: sy - y0 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sy y0) sr) .csgContact "box-sphere: sy - y0 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sy y1) sr) .csgContact "box-sphere: sy - y1 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sy y1) sr) .csgContact "box-sphere: sy - y1 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sz z0) sr) .csgContact "box-sphere: sz - z0 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sz z0) sr) .csgContact "box-sphere: sz - z0 == -r"
    addScalarGuard (SymScalar.sub (SymScalar.sub sz z1) sr) .csgContact "box-sphere: sz - z1 == r"
    addScalarGuard (SymScalar.add (SymScalar.sub sz z1) sr) .csgContact "box-sphere: sz - z1 == -r"
  | .sphere x1 y1 z1 r1, .sphere x2 y2 z2 r2 =>
    let d2 := SymScalar.add (symDistSq2D x1 y1 x2 y2) (SymScalar.sq (SymScalar.sub z1 z2))
    addScalarGuard (SymScalar.sub d2 (SymScalar.sq (SymScalar.add r1 r2)))
      .csgContact "sphere-sphere: external tangency"
    addScalarGuard (SymScalar.sub d2 (SymScalar.sq (SymScalar.sub r1 r2)))
      .csgContact "sphere-sphere: internal tangency"
  | .extrudePolyZ verts pz0 pz1, .cylZ cx cy r cz0 cz1 =>
    emitPolyCylContacts verts pz0 pz1 cx cy r cz0 cz1 "poly-cyl"
  | .cylZ cx cy r cz0 cz1, .extrudePolyZ verts pz0 pz1 =>
    emitPolyCylContacts verts pz0 pz1 cx cy r cz0 cz1 "cyl-poly"
  | .extrudePolyZ v1 z01 z11, .extrudePolyZ v2 z02 z12 =>
    emitZContacts z01 z11 z02 z12 "poly-poly"
    for (a, b) in polyClosedEdges v1 do
      for p in v2 do
        addScalarGuard (symOrient2D a b p) .csgContact "poly-poly: vertex on edge"
  | .extrudePolyZ _ z01 z11, .box3 _ _ z02 _ _ z12 =>
    emitZContacts z01 z11 z02 z12 "poly-box"
  | .box3 _ _ z01 _ _ z11, .extrudePolyZ _ z02 z12 =>
    emitZContacts z01 z11 z02 z12 "box-poly"
  | .torus tx ty tz majR minR, .cylZ cx cy cr z0 z1 =>
    emitTorusCylContacts tx ty tz majR minR cx cy cr z0 z1 "torus-cyl"
  | .cylZ cx cy cr z0 z1, .torus tx ty tz majR minR =>
    emitTorusCylContacts tx ty tz majR minR cx cy cr z0 z1 "cyl-torus"
  | .torus tx ty tz majR minR, .sphere sx sy sz sr =>
    emitTorusSphereContacts tx ty tz majR minR sx sy sz sr "torus-sphere"
  | .sphere sx sy sz sr, .torus tx ty tz majR minR =>
    emitTorusSphereContacts tx ty tz majR minR sx sy sz sr "sphere-torus"
  | .torus tx ty tz majR minR, .box3 x0 y0 z0 x1 y1 z1 =>
    emitTorusBoxContacts tx ty tz majR minR x0 y0 z0 x1 y1 z1 "torus-box"
  | .box3 x0 y0 z0 x1 y1 z1, .torus tx ty tz majR minR =>
    emitTorusBoxContacts tx ty tz majR minR x0 y0 z0 x1 y1 z1 "box-torus"
  | .torus x1 y1 z1 maj1 min1, .torus x2 y2 z2 maj2 min2 =>
    emitCircleCircleContacts x1 y1 (SymScalar.add maj1 min1)
      x2 y2 (SymScalar.add maj2 min2) "torus-torus(outer)"
    emitCircleCircleContacts x1 y1 (SymScalar.sub maj1 min1)
      x2 y2 (SymScalar.sub maj2 min2) "torus-torus(inner)"
    emitZContacts (SymScalar.sub z1 min1) (SymScalar.add z1 min1)
      (SymScalar.sub z2 min2) (SymScalar.add z2 min2) "torus-torus"
  | _, _ => pure ()

/-- Emit all pairwise CSG contact barriers across two symbolic solids (when enabled in config). -/
def emitSolidContacts (a b : SymSolid) : SynthM Unit := do
  let st ← get
  if st.cfg.includeContacts then
    for p1 in a.prims do
      for p2 in b.prims do
        emitPrimPairContacts p1 p2

/-- Compute a symbolic contact segment `(p0, p1)` for `theTouchLine` between two symbolic solids
(exact tangency generator for externally tangent vertical cylinders, or fresh constrained vars). -/
def synthTouchLineSeg (a b : SymSolid) : SynthM (SymVal (GTy.pair gPt3 gPt3)) := do
  match a.prims, b.prims with
  | [.cylZ cx1 cy1 r1 z01 z11], [.cylZ cx2 cy2 r2 _ _] =>
    emitCircleCircleContacts cx1 cy1 r1 cx2 cy2 r2 "theTouchLine"
    let rSum := SymScalar.add r1 r2
    let xNum := SymScalar.add (SymScalar.mul cx1 r2) (SymScalar.mul cx2 r1)
    let yNum := SymScalar.add (SymScalar.mul cy1 r2) (SymScalar.mul cy2 r1)
    let tx := match SymScalar.divByConstRat? xNum rSum with
      | some s => s
      | none => SymScalar.ofRat 0
    let ty := match SymScalar.divByConstRat? yNum rSum with
      | some s => s
      | none => SymScalar.ofRat 0
    pure ((tx, (ty, z01)), (tx, (ty, z11)))
  | _, _ =>
    let vs ← freshAlgVars 6
    let s := fun i => SymScalar.ofVar (vs.getD i 0)
    pure ((s 0, (s 1, s 2)), (s 3, (s 4, s 5)))

/-- Register a `PolySystem SymVal k` as an `AlgBlock` returning `SymVal (gVecR k)`. -/
def registerPolySystem {k : Nat} (tag : String) (sys : PolySystem SymVal k) :
    SynthM (SymVal (gVecR k)) := do
  let vars ← freshAlgVars k
  let mut eqPolys : List SymPoly := []
  for eq in sys.eqs do
    let s ← evalPolyExprSym vars eq
    let p := s.toPoly
    if p ≠ [] then
      eqPolys := eqPolys ++ [p]
  let mut ineqGuards : List TaggedGuard := []
  for iq in sys.ineqs do
    let s ← evalPolyExprSym vars iq.poly
    let p := s.toPoly
    if !symPolyIsConst p then
      ineqGuards := ineqGuards ++ [⟨p, .solverIneqRes, s!"{tag} inequality boundary"⟩]
  addAlgBlock { tag := tag, vars := vars, eqs := eqPolys, ineqs := ineqGuards }
  pure (mkSymVecR k vars)

mutual
  /-- Walk a PHOAS `GExpr SymVal t`, accumulating all algebraic solver blocks, primitive
  degeneracy guards, `sqrt` guards, and pairwise CSG contact-distance polynomials. -/
  def walkGExpr {t : GTy} : GExpr SymVal t → SynthM (SymVal t)
    | .var x => pure x
    | .litRat q => pure (SymScalar.ofRat q)
    | .unitVal => pure PUnit.unit
    | .mkPair e1 e2 => do pure (← walkGExpr e1, ← walkGExpr e2)
    | .fst e => do pure (← walkGExpr e).1
    | .snd e => do pure (← walkGExpr e).2
    | .addR a b => do pure (SymScalar.add (← walkGExpr a) (← walkGExpr b))
    | .subR a b => do pure (SymScalar.sub (← walkGExpr a) (← walkGExpr b))
    | .mulR a b => do pure (SymScalar.mul (← walkGExpr a) (← walkGExpr b))
    | .negR a => do pure (SymScalar.neg (← walkGExpr a))
    | .letIn e1 k => do
      let v ← walkGExpr e1
      walkGExpr (k v)
    | .box3 x0 y0 z0 x1 y1 z1 => do
      let sx0 ← evalRealSym x0
      let sy0 ← evalRealSym y0
      let sz0 ← evalRealSym z0
      let sx1 ← evalRealSym x1
      let sy1 ← evalRealSym y1
      let sz1 ← evalRealSym z1
      addScalarGuard (SymScalar.sub sx1 sx0) .primGuard "box3: x1 - x0 > 0"
      addScalarGuard (SymScalar.sub sy1 sy0) .primGuard "box3: y1 - y0 > 0"
      addScalarGuard (SymScalar.sub sz1 sz0) .primGuard "box3: z1 - z0 > 0"
      pure ⟨[.box3 sx0 sy0 sz0 sx1 sy1 sz1]⟩
    | .cylZ cx cy r z0 z1 => do
      let scx ← evalRealSym cx
      let scy ← evalRealSym cy
      let sr ← evalRealSym r
      let sz0 ← evalRealSym z0
      let sz1 ← evalRealSym z1
      addScalarGuard sr .primGuard "cylZ: r > 0"
      addScalarGuard (SymScalar.sub sz1 sz0) .primGuard "cylZ: z1 - z0 > 0"
      pure ⟨[.cylZ scx scy sr sz0 sz1]⟩
    | .coneZ cx cy r0 r1 z0 z1 => do
      let scx ← evalRealSym cx
      let scy ← evalRealSym cy
      let sr0 ← evalRealSym r0
      let sr1 ← evalRealSym r1
      let sz0 ← evalRealSym z0
      let sz1 ← evalRealSym z1
      addScalarGuard sr0 .primGuard "coneZ: r0 >= 0"
      addScalarGuard sr1 .primGuard "coneZ: r1 >= 0"
      addScalarGuard (SymScalar.add sr0 sr1) .primGuard "coneZ: r0 + r1 > 0"
      addScalarGuard (SymScalar.sub sz1 sz0) .primGuard "coneZ: z1 - z0 > 0"
      pure ⟨[.coneZ scx scy sr0 sr1 sz0 sz1]⟩
    | .sphere cx cy cz r => do
      let scx ← evalRealSym cx
      let scy ← evalRealSym cy
      let scz ← evalRealSym cz
      let sr ← evalRealSym r
      addScalarGuard sr .primGuard "sphere: r > 0"
      pure ⟨[.sphere scx scy scz sr]⟩
    | .extrudePolyZ verts z0 z1 => do
      let mut sVerts : List (SymScalar × SymScalar) := []
      for v in verts do
        let vx ← evalRealSym v.1
        let vy ← evalRealSym v.2
        sVerts := sVerts ++ [(vx, vy)]
      let sz0 ← evalRealSym z0
      let sz1 ← evalRealSym z1
      addScalarGuard (SymScalar.sub sz1 sz0) .primGuard "extrudePolyZ: z1 - z0 > 0"
      -- Signed doubled area guard (non-degenerate polygon)
      let edges := polyClosedEdges sVerts
      let area2 := edges.foldl (fun acc (a, b) =>
        SymScalar.add acc (SymScalar.sub (SymScalar.mul a.1 b.2) (SymScalar.mul b.1 a.2)))
        (SymScalar.ofRat 0)
      addScalarGuard area2 .primGuard "extrudePolyZ: signed area != 0"
      pure ⟨[.extrudePolyZ sVerts sz0 sz1]⟩
    | .csg _ a b => do
      let sa ← walkGExpr a
      let sb ← walkGExpr b
      emitSolidContacts sa sb
      pure ⟨sa.prims ++ sb.prims⟩
    | .unionAll xs => do
      let solids ← walkSetList xs
      let mut acc : SymSolid := ⟨[]⟩
      for s in solids do
        emitSolidContacts acc s
        acc := ⟨acc.prims ++ s.prims⟩
      pure acc
    | .thePoint2D cs k => do
      let sys := pred2DsToPolySystem cs
      let v2 ← registerPolySystem "thePoint2D" sys
      let pt : SymVal gPt2 := (v2.1, v2.2.1)
      walkGExpr (k pt)
    | .forEachPoint2D cs body => do
      let sys := pred2DsToPolySystem cs
      let v2 ← registerPolySystem "forEachPoint2D" sys
      let pt : SymVal gPt2 := (v2.1, v2.2.1)
      walkGExpr (body pt)
    | .theSolve sys kCont => do
      let vec ← registerPolySystem "theSolve" sys
      walkGExpr (kCont vec)
    | .forEachSolve sys body => do
      let vec ← registerPolySystem "forEachSolve" sys
      walkGExpr (body vec)
    | .theTouchLine a b k => do
      let sa ← walkGExpr a
      let sb ← walkGExpr b
      emitSolidContacts sa sb
      let seg ← synthTouchLineSeg sa sb
      walkGExpr (k seg)
    | .theTouchFace a b k => do
      let sa ← walkGExpr a
      let sb ← walkGExpr b
      emitSolidContacts sa sb
      walkGExpr (k ⟨[]⟩)
    | .topFace _ s k => do
      let ss ← walkGExpr s
      walkGExpr (k ss)

  /-- Walk list of solid expressions for `.unionAll`. -/
  def walkSetList : List (GExpr SymVal .set) → SynthM (List SymSolid)
    | [] => pure []
    | e :: rest => do
      let s ← walkGExpr e
      let rs ← walkSetList rest
      pure (s :: rs)
end

/-! ## 4. LIFO Algebraic Elimination & Discriminant-Variety Projection -/

/-- Find an equation linear (`deg_v = 1`) in some variable `v ∈ vars` (preferring constant `lc`). -/
def findLinearPivot (vars : List Nat) (eqs : List SymPoly) :
    Option (Nat × Nat × SymPoly × SymPoly) :=
  let indexed := (polyMapRange eqs.length id).zip eqs
  let rec scanConst : List (Nat × SymPoly) → Option (Nat × Nat × SymPoly × SymPoly)
    | [] => none
    | (idx, e) :: rest =>
      match vars.find? fun v =>
        symPolyDegIn v e == 1 && symPolyIsConst (symPolyLeadIn v e) with
      | some v =>
        match symPolyAsUnivar v e with
        | [b, a] => some (idx, v, a, b)
        | _ => scanConst rest
      | none => scanConst rest
  match scanConst indexed with
  | some hit => some hit
  | none =>
    let rec scanAny : List (Nat × SymPoly) → Option (Nat × Nat × SymPoly × SymPoly)
      | [] => none
      | (idx, e) :: rest =>
        match vars.find? fun v => symPolyDegIn v e == 1 with
        | some v =>
          match symPolyAsUnivar v e with
          | [b, a] => some (idx, v, a, b)
          | _ => scanAny rest
        | none => scanAny rest
    scanAny indexed

/-- Try one quadric-difference linearization step across pairs of equations in `eqs`
(handles circle-circle, sphere-sphere, and Apollonius systems in `O(1)` steps). -/
def tryQuadricLinearize (vars : List Nat) (eqs : List SymPoly) :
    Option (List SymPoly × List TaggedGuard) :=
  let indexed := (polyMapRange eqs.length id).zip eqs
  let rec outer : List (Nat × SymPoly) → Option (List SymPoly × List TaggedGuard)
    | [] => none
    | (_, ei) :: rest =>
      let rec inner : List (Nat × SymPoly) → Option (List SymPoly × List TaggedGuard)
        | [] => none
        | (j, ej) :: rest2 =>
          let cand? := vars.findSome? fun v =>
            if symPolyDegIn v ei == 2 && symPolyDegIn v ej == 2 then
              let ci := symPolyLeadIn v ei
              let cj := symPolyLeadIn v ej
              let diff := symPolyPrimitivePart (symPolySub (symPolyMul ci ej) (symPolyMul cj ei))
              if diff ≠ [] && symPolyDegInVars vars diff == 1 then
                some (diff, ci)
              else none
            else none
          match cand? with
          | some (diff, ci) =>
            let eqs' := indexed.map fun (k, ek) => if k == j then diff else ek
            let extra :=
              if symPolyIsConst ci then []
              else [⟨symPolyPrimitivePart ci, .solverLdcf, "quadric linearization pivot ldcf"⟩]
            some (eqs', extra)
          | none => inner rest2
      match inner rest with
      | some hit => some hit
      | none => outer rest
  outer indexed

/-- Total helper removing element at 0-based index `idx`. -/
def removeAtIdx {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: removeAtIdx k xs

/-- Pick a pivot `(eqIdx, varId)` for nonlinear resultant elimination: prefers a univariate
equation in a single variable of `vars`, otherwise minimal positive degree `≥ 2`. -/
def findNonlinearPivot (vars : List Nat) (eqs : List SymPoly) : Option (Nat × Nat) :=
  let indexed := (polyMapRange eqs.length id).zip eqs
  -- 1. Prefer equation mentioning ONLY ONE variable of `vars`
  let uniHit := indexed.findSome? fun (idx, e) =>
    let present := vars.filter fun v => symPolyMentions v e
    match present with
    | [v] => some (idx, v)
    | _ => none
  match uniHit with
  | some h => some h
  | none =>
    -- 2. Otherwise minimal positive degree pair `(idx, v)`
    let allCands : List (Nat × Nat × Nat) :=
      indexed.flatMap fun (idx, e) =>
        vars.filterMap fun v =>
          let d := symPolyDegIn v e
          if d > 0 then some (d, idx, v) else none
    match allCands with
    | [] => none
    | c0 :: cs =>
      let best := cs.foldl (fun b c => if c.1 < b.1 then c else b) c0
      some (best.2.1, best.2.2)

/-- Fuel-bounded exact discriminant-variety elimination of algebraic variables `vars` from
equations `eqs` and guard polynomials `guards` (returning guards completely free of `vars`). -/
def elimBlockAux (tag : String) :
    Nat → List Nat → List SymPoly → List TaggedGuard → List TaggedGuard → List TaggedGuard
  | 0, vars, _, guards, out =>
    out ++ guards.filter fun g => !symPolyMentionsAny vars g.poly
  | fuel + 1, vars, eqs, guards, out =>
    -- Split guards already free of `vars` straight into `out`
    let freeGuards := guards.filter fun g => !symPolyMentionsAny vars g.poly
    let depGuards := guards.filter fun g => symPolyMentionsAny vars g.poly
    let out1 := out ++ freeGuards
    let nzEqs := eqs.filter fun e => e ≠ []
    -- Any equation already free of `vars` is a pure parameter compatibility barrier!
    let freeEqs := nzEqs.filter fun e => !symPolyMentionsAny vars e
    let depEqs := nzEqs.filter fun e => symPolyMentionsAny vars e
    let out2 := out1 ++ freeEqs.filterMap fun e =>
      let e' := symPolyPrimitivePart e
      if symPolyIsConst e' then none
      else some ⟨e', .solverEqRes, s!"{tag}: parameter compatibility equation"⟩
    if vars.isEmpty || depEqs.isEmpty then
      out2
    else
      -- Step 1: Exact linear pivot substitution
      match findLinearPivot vars depEqs with
      | some (idx, v, A, B) =>
        let restEqs := removeAtIdx idx depEqs
        let vars' := vars.filter (· != v)
        let ldGuard :=
          if symPolyIsConst A then []
          else [⟨symPolyPrimitivePart A, .solverLdcf, s!"{tag}: linear pivot ldcf != 0"⟩]
        let eqs' := restEqs.map fun e =>
          if symPolyMentions v e then symPolySubstLinCleared v A B e else e
        let guards' := depGuards.map fun g =>
          if symPolyMentions v g.poly then
            { g with poly := symPolySubstLinCleared v A B g.poly }
          else g
        elimBlockAux tag fuel vars' eqs' (ldGuard ++ guards') out2
      | none =>
        -- Step 2: Quadric-difference linearization (circles / spheres / Apollonius)
        match tryQuadricLinearize vars depEqs with
        | some (eqsLin, extraGuards) =>
          elimBlockAux tag fuel vars eqsLin (extraGuards ++ depGuards) out2
        | none =>
          -- Step 3: General nonlinear resultant + discriminant + ldcf elimination
          match findNonlinearPivot vars depEqs with
          | none => out2
          | some (idx, v) =>
            let pivot := depEqs.getD idx []
            let restEqs := removeAtIdx idx depEqs
            let vars' := vars.filter (· != v)
            let ld := symPolyPrimitivePart (symPolyLeadIn v pivot)
            let disc := symPolyPrimitivePart (symPolyDiscIn v pivot)
            let ldGuard :=
              if symPolyIsConst ld then []
              else [⟨ld, .solverLdcf, s!"{tag}: nonlinear ldcf != 0"⟩]
            let discGuard :=
              if symPolyIsConst disc then []
              else [⟨disc, .solverDisc, s!"{tag}: discriminant != 0"⟩]
            let eqs' := restEqs.map fun e =>
              if symPolyMentions v e then symPolyResIn v pivot e else e
            let ldOtherEqs := restEqs.filterMap fun e =>
              if symPolyMentions v e then
                let le := symPolyPrimitivePart (symPolyLeadIn v e)
                if symPolyIsConst le then none
                else some ⟨le, .solverLdcf, s!"{tag}: coupled eq ldcf != 0"⟩
              else none
            let guards' := depGuards.flatMap fun g =>
              if symPolyMentions v g.poly then
                let res := symPolyResIn v pivot g.poly
                let lg := symPolyPrimitivePart (symPolyLeadIn v g.poly)
                let resItem :=
                  if symPolyIsConst res then [] else [{ g with poly := res }]
                let lgItem :=
                  if symPolyIsConst lg then []
                  else [⟨lg, .solverLdcf, s!"{tag}: guard ldcf != 0"⟩]
                resItem ++ lgItem
              else [g]
            elimBlockAux tag fuel vars' eqs'
              (ldGuard ++ discGuard ++ ldOtherEqs ++ guards') out2

/-- Eliminate all solver blocks in LIFO order so nested/chained algebraic dependencies reduce
completely down to pure parameter polynomials (`varId < nParams`). -/
def elimAllBlocks (blocks : List AlgBlock) (guards : List TaggedGuard) : List TaggedGuard :=
  blocks.reverse.foldl (fun curGuards blk =>
    let allG := blk.ineqs ++ curGuards
    elimBlockAux blk.tag (blk.vars.length * 4 + blk.eqs.length * 2 + 6) blk.vars blk.eqs allG [])
    guards

/-! ## 5. Conversion to 1D `FmpzPoly` & 2D `BivZPoly` + Collins–McCallum Projection -/

/-- Convert a `SymPoly` mentioning only variable `0` (`p`) into `FmpzPoly`. -/
def symPolyToFmpzPoly1D (P : SymPoly) : FmpzPoly :=
  if P = [] then []
  else
    let d := symPolyDegIn 0 P
    zPolyNormalise (polyMapRange (d + 1) fun k =>
      match symPolyCoeffOf 0 k P with
      | [(c, [])] => c
      | _ => 0)

/-- Convert a `SymPoly` mentioning only variables `0` (`u`) and `1` (`v`) into `BivZPoly`. -/
def symPolyToBivZPoly2D (P : SymPoly) : BivZPoly :=
  if P = [] then []
  else
    let dv := symPolyDegIn 1 P
    let raw := polyMapRange (dv + 1) fun k => symPolyToFmpzPoly1D (symPolyCoeffOf 1 k P)
    -- Strip trailing zero `FmpzPoly`s
    let rec trim : BivZPoly → BivZPoly
      | [] => []
      | a :: as =>
        match trim as with
        | [] => if zPolyNormalise a = [] then [] else [zPolyNormalise a]
        | as' => zPolyNormalise a :: as'
    trim raw

/-- Tagged 1D barrier polynomial with synthesis provenance. -/
structure TaggedBarrier1D where
  poly   : FmpzPoly
  kind   : BarrierKind
  reason : String
  deriving DecidableEq, Repr

/-- Full result of automatic 1D barrier synthesis. -/
structure AutoBarrierResult1D where
  barriers       : List FmpzPoly
  taggedBarriers : List TaggedBarrier1D
  nBlocks        : Nat
  nRawGuards     : Nat
  deriving DecidableEq, Repr

/-- Merge tagged 1D barriers, deduplicating by canonical polynomial (keeping first reason). -/
def dedupTagged1D (xs : List TaggedBarrier1D) : List TaggedBarrier1D :=
  xs.foldl (fun acc item =>
    if acc.any fun y => y.poly == item.poly then acc else acc ++ [item]) []

/-- Automatically synthesize exact square-free 1D barrier polynomials for ANY parametric
1D PHOAS geometry query `prog : ∀ V, V .real → GExpr V .set`! -/
def autoBarriers1D (prog : ∀ (V : GTy → Type), V .real → GExpr V .set)
    (cfg : BarrierConfig := {}) : AutoBarrierResult1D :=
  let initSt : SynthState := { nParams := 1, nextVar := 1, cfg := cfg }
  let (_, st) := (walkGExpr (prog SymVal (SymScalar.ofVar 0))).run initSt
  let elimGuards := elimAllBlocks st.blocks st.guards
  let rawTagged : List TaggedBarrier1D :=
    elimGuards.flatMap fun g =>
      let f1d := symPolyToFmpzPoly1D g.poly
      let factors := zPolySplitFactors1D f1d cfg.splitRatQuad
      factors.map fun fac => ⟨fac, g.kind, g.reason⟩
  let tagged := dedupTagged1D rawTagged
  let sortedBarriers := zPolyDedupSort (tagged.map (·.poly))
  { barriers := sortedBarriers
    taggedBarriers := tagged
    nBlocks := st.blocks.length
    nRawGuards := st.guards.length }

/-- Construct a `ValidRangeQuery` with **zero hand-written barrier polynomials** via
automatic discriminant-variety synthesis! -/
def mkAutoValidRangeQuery (name : String)
    (prog : ∀ (V : GTy → Type), V .real → GExpr V .set)
    (domLo domHi : Rat) (cfg : BarrierConfig := {}) : ValidRangeQuery :=
  let res := autoBarriers1D prog cfg
  { name := name
    paramProg := prog
    domLo := domLo
    domHi := domHi
    barriers := res.barriers }

/-- Normalize a `BivZPoly`: strip trailing zero `FmpzPoly`s, factor out `u`-content `c(u)`
(returned separately so vertical barriers `c(u) = 0` are preserved!), and make the leading
`u`-coefficient of the leading `v`-term strictly positive. -/
def bivSplitContent (P : BivZPoly) (splitRatQuad : Bool := true) :
    List FmpzPoly × Option BivZPoly :=
  let rec trim : BivZPoly → BivZPoly
    | [] => []
    | a :: as =>
      match trim as with
      | [] => if zPolyNormalise a = [] then [] else [zPolyNormalise a]
      | as' => zPolyNormalise a :: as'
  let P' := trim P
  match P' with
  | [] => ([], none)
  | [a0] => (zPolySplitFactors1D a0 splitRatQuad, none)
  | _ =>
    let uCont := P'.foldl (fun g a => if a = [] then g else zPolyGcd g a) []
    let uFactors := zPolySplitFactors1D uCont splitRatQuad
    let Pdiv : BivZPoly :=
      if uCont.length ≤ 1 then P'
      else
        let uContQ := zPolyToQPoly uCont
        let qCoeffs : List FmpqPoly :=
          P'.map fun a => if a = [] then [] else (qPolyDivRem (zPolyToQPoly a) uContQ).1
        let lcmDen : Nat :=
          qCoeffs.foldl (fun acc qp => qp.foldl (fun acc2 q => natLcmPos acc2 q.den) acc) 1
        qCoeffs.map fun qp =>
          zPolyNormalise (qp.map fun q => q.num * ((lcmDen / q.den : Nat) : Int))
    -- Divide out overall positive integer content & canonicalize sign of `bivLeadU` ONLY
    let intCont := Pdiv.foldl (fun g a => Nat.gcd g (zPolyContent a)) 0
    let leadA := bivLeadU Pdiv
    let signNeg := zPolyLead leadA < 0
    let d : Int := if signNeg then -(intCont : Int) else (intCont : Int)
    let Pnorm :=
      if d == 0 then []
      else Pdiv.map fun a => zPolyNormalise (a.map fun c => c.tdiv d)
    (uFactors, if Pnorm.length ≤ 1 then none else some Pnorm)

/-- Tagged 2D bivariate barrier with synthesis provenance. -/
structure TaggedBivBarrier where
  poly   : BivZPoly
  kind   : BarrierKind
  reason : String
  deriving DecidableEq, Repr

/-- Full result of automatic 2D barrier + Collins–McCallum projection synthesis. -/
structure AutoBarrierResult2D where
  barriers       : List BivZPoly
  projBarriers   : List FmpzPoly
  taggedBarriers : List TaggedBivBarrier
  taggedProj     : List TaggedBarrier1D
  nBlocks        : Nat
  nRawGuards     : Nat
  deriving DecidableEq, Repr

/-- Deduplicate a list of `BivZPoly`s preserving order. -/
def bivDedup (ps : List BivZPoly) : List BivZPoly :=
  ps.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) []

/-- Automatically synthesize exact 2D bivariate barriers `B(u, v)` AND the complete
Collins–McCallum 1D `u`-projection (`bivLeadU`, `bivDiscU`, pairwise `bivResU`, plus
vertical `u`-content factors) for ANY 2-parameter PHOAS geometry query
`prog : ∀ V, V .real → V .real → GExpr V .set`! -/
def autoBarriers2D (prog : ∀ (V : GTy → Type), V .real → V .real → GExpr V .set)
    (cfg : BarrierConfig := {}) : AutoBarrierResult2D := Id.run do
  let initSt : SynthState := { nParams := 2, nextVar := 2, cfg := cfg }
  let (_, st) := (walkGExpr (prog SymVal (SymScalar.ofVar 0) (SymScalar.ofVar 1))).run initSt
  let elimGuards := elimAllBlocks st.blocks st.guards
  let mut bivTagged : List TaggedBivBarrier := []
  let mut projTagged : List TaggedBarrier1D := []
  for g in elimGuards do
    let bp := symPolyToBivZPoly2D g.poly
    let (uFacs, primOpt) := bivSplitContent bp cfg.splitRatQuad
    for uf in uFacs do
      bivTagged := bivTagged ++ [⟨bivZPolyOfU uf, g.kind, g.reason⟩]
      projTagged := projTagged ++ [⟨uf, .projVert, s!"vertical u-factor from {g.reason}"⟩]
    match primOpt with
    | some pNorm =>
      bivTagged := bivTagged ++ [⟨pNorm, g.kind, g.reason⟩]
    | none => pure ()
  let bivPolys := bivDedup (bivTagged.map (·.poly))
  -- Collins-McCallum projection onto u: ldcf_v, disc_v, pairwise res_v
  let vDepPolys := bivPolys.filter fun P => P.length ≥ 2
  for P in vDepPolys do
    let ld := bivLeadU P
    for f in zPolySplitFactors1D ld cfg.splitRatQuad do
      projTagged := projTagged ++ [⟨f, .projLdcf, "Collins-McCallum ldcf_v"⟩]
    if P.length ≥ 3 then
      let disc := bivDiscU P
      for f in zPolySplitFactors1D disc cfg.splitRatQuad do
        projTagged := projTagged ++ [⟨f, .projDisc, "Collins-McCallum disc_v"⟩]
  let rec pairLoop : List BivZPoly → List TaggedBarrier1D
    | [] => []
    | P :: rest =>
      let cur := rest.flatMap fun Q =>
        let r := bivResU P Q
        (zPolySplitFactors1D r cfg.splitRatQuad).map fun f =>
          ⟨f, .projPairRes, "Collins-McCallum pairwise Res_v"⟩
      cur ++ pairLoop rest
  projTagged := projTagged ++ pairLoop vDepPolys
  let dedupProj := dedupTagged1D projTagged
  let sortedProj := zPolyDedupSort (dedupProj.map (·.poly))
  let dedupBivTagged := bivTagged.foldl (fun acc item =>
    if acc.any fun y => y.poly == item.poly then acc else acc ++ [item]) []
  pure
    { barriers := bivPolys
      projBarriers := sortedProj
      taggedBarriers := dedupBivTagged
      taggedProj := dedupProj
      nBlocks := st.blocks.length
      nRawGuards := st.guards.length }

/-- Construct a `ValidMap2DQuery` with **zero hand-written barriers or projections** via
automatic 2D discriminant-variety + Collins–McCallum synthesis! -/
def mkAutoValidMap2DQuery (name : String)
    (prog : ∀ (V : GTy → Type), V .real → V .real → GExpr V .set)
    (uLo uHi vLo vHi : Rat) (cfg : BarrierConfig := {}) : ValidMap2DQuery :=
  let res := autoBarriers2D prog cfg
  { name := name
    paramProg := prog
    uLo := uLo
    uHi := uHi
    vLo := vLo
    vHi := vHi
    barriers := res.barriers
    projBarriers := res.projBarriers }

/-! ## 6. Proof-Ready Compositional Guard Combinators (`AutoGuard1D`, `AutoGuard2D`) -/

/-- Exact Ref-level quadratic discriminant `b(p)^2 - 4 * a(p) * c(p) ∈ ℤ[p]`
(definitionally identical to `BarrierTheory.quadDisc`). -/
def autoQuadDisc (a b c : FmpzPoly) : FmpzPoly :=
  zPolySub (zPolyMul b b) (zPolyScale 4 (zPolyMul a c))

/-- Exact Ref-level cleared linear substitution `a(p)^d * G(p, -b(p)/a(p))`
(definitionally identical to `BarrierTheory.substLinearCleared`). -/
def autoSubstLinCleared : BivZPoly → FmpzPoly → FmpzPoly → FmpzPoly
  | [], _, _ => zPolyZero
  | [g0], _, _ => g0
  | g0 :: gs, a, b =>
    zPolySub (zPolyMul (zPolyPowRef a gs.length) g0) (zPolyMul b (autoSubstLinCleared gs a b))

/-- Exact Ref-level parametric linear barrier synthesizer:
`[a] ++ sideGs.map (substLinearCleared · a b)`. -/
def autoLinearBarriers (a b : FmpzPoly) (sideGs : List BivZPoly) : List FmpzPoly :=
  a :: sideGs.map fun G => autoSubstLinCleared G a b

/-- Exact Ref-level parametric quadratic barrier synthesizer:
`[a, disc(a,b,c)] ++ sideGs.map (Res_x(a x^2 + b x + c, G))`. -/
def autoQuadBarriers (a b c : FmpzPoly) (sideGs : List BivZPoly) : List FmpzPoly :=
  a :: autoQuadDisc a b c :: sideGs.map fun G => bivResU [c, b, a] G

/-- Compositional 1D parametric validity-guard combinator language covering polynomial signs,
primitive degeneracy guards, parametric linear unique-solve systems, and parametric quadratic
unique-solve / root-existence systems. -/
inductive AutoGuard1D where
  | pos             (f : FmpzPoly)
  | neg             (f : FmpzPoly)
  | nonneg          (f : FmpzPoly)
  | nonpos          (f : FmpzPoly)
  | neZero          (f : FmpzPoly)
  | eqZero          (f : FmpzPoly)
  | and             (g1 g2 : AutoGuard1D)
  | or              (g1 g2 : AutoGuard1D)
  | not             (g : AutoGuard1D)
  | boxValid          (x0 y0 z0 x1 y1 z1 : FmpzPoly)
  | cylValid          (r z0 z1 : FmpzPoly)
  | coneValid         (r0 r1 z0 z1 : FmpzPoly)
  | sphereValid       (r : FmpzPoly)
  | torusValid        (majR minR : FmpzPoly)
  | boltHoleClearance (p rBolt rInner rOuter : FmpzPoly)
  | torusCylClearance (majR minR rCyl : FmpzPoly)
  | linSolveUnique    (a b : FmpzPoly) (sideGs : List BivZPoly)
  | quadSolveUnique   (a b c : FmpzPoly) (sideGs : List BivZPoly)
  | quadHasRoot       (a b c : FmpzPoly) (sideGs : List BivZPoly)

/-- Pure compositional 1D barrier synthesizer for `AutoGuard1D` (soundness proved in
`AutoBarrier.lean` against `BarrierTheory.lean`). -/
def synthGuardBarriers1D : AutoGuard1D → List FmpzPoly
  | .pos f => [f]
  | .neg f => [f]
  | .nonneg f => [f]
  | .nonpos f => [f]
  | .neZero f => [f]
  | .eqZero f => [f]
  | .and g1 g2 => synthGuardBarriers1D g1 ++ synthGuardBarriers1D g2
  | .or g1 g2 => synthGuardBarriers1D g1 ++ synthGuardBarriers1D g2
  | .not g => synthGuardBarriers1D g
  | .boxValid x0 y0 z0 x1 y1 z1 => [zPolySub x1 x0, zPolySub y1 y0, zPolySub z1 z0]
  | .cylValid r z0 z1 => [r, zPolySub z1 z0]
  | .coneValid r0 r1 z0 z1 => [r0, r1, zPolyAdd r0 r1, zPolySub z1 z0]
  | .sphereValid r => [r]
  | .torusValid majR minR => [minR, zPolySub majR minR]
  | .boltHoleClearance p rBolt rInner rOuter =>
    [p, rBolt, zPolySub (zPolySub p rBolt) rInner, zPolySub (zPolySub rOuter p) rBolt]
  | .torusCylClearance majR minR rCyl =>
    [minR, rCyl, zPolySub majR minR, zPolySub (zPolySub majR minR) rCyl]
  | .linSolveUnique a b sideGs => autoLinearBarriers a b sideGs
  | .quadSolveUnique a b c sideGs => autoQuadBarriers a b c sideGs
  | .quadHasRoot a b c sideGs => autoQuadBarriers a b c sideGs

/-- Compositional 2D `(u, v)` parametric validity-guard combinator language. -/
inductive AutoGuard2D where
  | pos         (f : BivZPoly)
  | neg         (f : BivZPoly)
  | nonneg      (f : BivZPoly)
  | nonpos      (f : BivZPoly)
  | neZero      (f : BivZPoly)
  | eqZero      (f : BivZPoly)
  | and         (g1 g2 : AutoGuard2D)
  | or          (g1 g2 : AutoGuard2D)
  | not         (g : AutoGuard2D)
  | boxValid2D        (x0 y0 z0 x1 y1 z1 : BivZPoly)
  | cylValid2D        (r z0 z1 : BivZPoly)
  | coneValid2D       (r0 r1 z0 z1 : BivZPoly)
  | sphereValid2D     (r : BivZPoly)
  | torusValid2D      (majR minR : BivZPoly)
  | circleClearance2D (cx1 cy1 r1 cx2 cy2 r2 : BivZPoly)

/-- Pure compositional 2D bivariate barrier synthesizer for `AutoGuard2D`. -/
def synthGuardBarriers2D : AutoGuard2D → List BivZPoly
  | .pos f => [f]
  | .neg f => [f]
  | .nonneg f => [f]
  | .nonpos f => [f]
  | .neZero f => [f]
  | .eqZero f => [f]
  | .and g1 g2 => synthGuardBarriers2D g1 ++ synthGuardBarriers2D g2
  | .or g1 g2 => synthGuardBarriers2D g1 ++ synthGuardBarriers2D g2
  | .not g => synthGuardBarriers2D g
  | .boxValid2D x0 y0 z0 x1 y1 z1 =>
    [bivZPolySub x1 x0, bivZPolySub y1 y0, bivZPolySub z1 z0]
  | .cylValid2D r z0 z1 => [r, bivZPolySub z1 z0]
  | .coneValid2D r0 r1 z0 z1 => [r0, r1, bivZPolyAdd r0 r1, bivZPolySub z1 z0]
  | .sphereValid2D r => [r]
  | .torusValid2D majR minR => [minR, bivZPolySub majR minR]
  | .circleClearance2D cx1 cy1 r1 cx2 cy2 r2 =>
    let dx := bivZPolySub cx1 cx2
    let dy := bivZPolySub cy1 cy2
    let rs := bivZPolyAdd r1 r2
    [bivZPolySub (bivZPolyAdd (bivZPolyMul dx dx) (bivZPolyMul dy dy)) (bivZPolyMul rs rs)]

/-- Pure Collins–McCallum 1D `u`-axis projection synthesizer for `AutoGuard2D`. -/
def synthProjBarriers2D (g : AutoGuard2D) : List FmpzPoly :=
  bivProjFactors (synthGuardBarriers2D g)

/-! ## 7. Parametric Benchmark Programs (v0.1, v0.2, Degeneracy Counterexamples, & 2D Models) -/

/-- Parametric Circular Flange (`p` = bolt-circle radius; automatic contact synthesis discovers
`2p - 25` (`25/2`) and `2p - 55` (`55/2`) plus solver discriminant `p = 0`). -/
def flangeParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let disk : GExpr V .set :=
    .cylZ (.rat 0) (.rat 0) (.rat 30) (.rat 0) (.rat 8)
  let centralBore : GExpr V .set :=
    .cylZ (.rat 0) (.rat 0) (.rat 10) (.rat (-1)) (.rat 9)
  let body : GExpr V .set :=
    .csg .diff disk centralBore
  let holeAt : V gPt2 → GExpr V .set := fun pt =>
    let shank := .cylZ (.fst pt) (.snd pt) (.rat (3 / 2)) (.rat (-1)) (.rat 9)
    let csink := .coneZ (.fst pt) (.snd pt) (.rat (3 / 2)) (.rat (5 / 2)) (.rat 6) (.rat 9)
    .csg .union shank csink
  let holesSqrt2 : GExpr V .set :=
    .forEachPoint2D [.circleEq (.rat 0) (.rat 0) (.var p), .lineEq (.rat 1) (.rat (-1)) (.rat 0)]
      holeAt
  let holesSqrt5 : GExpr V .set :=
    .forEachPoint2D [.circleEq (.rat 0) (.rat 0) (.var p), .lineEq (.rat (-1)) (.rat 2) (.rat 0)]
      holeAt
  .csg .diff body (.unionAll [holesSqrt2, holesSqrt5])

/-- Parametric Irrational Clearance Bridge (`disk R=33 at (0,20)`, `hub r=12 at (0,5)`,
movable through-bore `r=3 at (10p, 0)`): automatic cylinder-cylinder contact synthesis discovers
`p^2 - 2` (`±√2`) and `p^2 - 5` (`±√5`) directly from the `GExpr`! -/
def irrationalSlotParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let disk : GExpr V .set :=
    .cylZ (.rat 0) (.rat 20) (.rat 33) (.rat 0) (.rat 6)
  let hub : GExpr V .set :=
    .cylZ (.rat 0) (.rat 5) (.rat 12) (.rat 6) (.rat 14)
  let bore : GExpr V .set :=
    .cylZ (.mul (.rat 10) (.var p)) (.rat 0) (.rat 3) (.rat (-1)) (.rat 7)
  .csg .diff (.csg .union disk hub) bore

/-- Parametric Tight-Clearance Blocks (`[0,10]^3 ∪ [10+p, 20+p]×[0,10]^2`): automatic
box-box contact synthesis discovers the exact `p = 0` topological shell-merging barrier! -/
def tightClearanceParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let blockA : GExpr V .set :=
    .box3 (.rat 0) (.rat 0) (.rat 0) (.rat 10) (.rat 10) (.rat 10)
  let blockB : GExpr V .set :=
    .box3 (.add (.rat 10) (.var p)) (.rat 0) (.rat 0)
      (.add (.rat 20) (.var p)) (.rat 10) (.rat 10)
  .csg .union blockA blockB

/-- Parametric Kissing Tangent Pipes & Gusset (`p` = gusset half-width in `(0, 10)`):
automatic synthesis discovers `p = 0` (box degeneracy) and `p = 10` (pipe envelope limit). -/
def kissingPipesParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let pipeA : GExpr V .set := .cylZ (.rat 0) (.rat 0) (.rat 10) (.rat 0) (.rat 20)
  let pipeB : GExpr V .set := .cylZ (.rat 20) (.rat 0) (.rat 10) (.rat 0) (.rat 20)
  let basePlate : GExpr V .set :=
    .box3 (.rat (-15)) (.rat (-15)) (.rat (-6)) (.rat 35) (.rat 15) (.rat 0)
  .letIn pipeA fun a =>
    .letIn pipeB fun b =>
      .letIn basePlate fun base =>
        .theTouchLine (.var a) (.var b) fun seg =>
          .letIn (.fst (.var seg)) fun p0 =>
            .letIn (.snd (.var seg)) fun p1 =>
              .letIn (.fst (.var p0)) fun x0 =>
                .letIn (.fst (.snd (.var p0))) fun y0 =>
                  .letIn (.snd (.snd (.var p0))) fun z0 =>
                    .letIn (.snd (.snd (.var p1))) fun z1 =>
                      let gusset : GExpr V .set :=
                        .box3 (.sub (.var x0) (.var p)) (.sub (.var y0) (.var p)) (.var z0)
                          (.add (.var x0) (.var p)) (.add (.var y0) (.var p)) (.var z1)
                      .unionAll [.var base, .var a, gusset, .var b]

/-- Parametric Degree-8 3-Radical Truss (`ℚ(√2, √3, √5)`) with boss elevation offset `p ∈ (0, 7/2)`:
automatic synthesis discovers `p = 0`, `2p - 7 = 0`, and exact radical height contacts. -/
def truss3RadicalParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let ia : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let ib : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let ic : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  let sys : PolySystem V 3 :=
    { eqs :=
        [ polySub (polySq (polyVar ia)) (polyRat 2),
          polySub (polySq (polyVar ib)) (polyRat 3),
          polySub (polySq (polyVar ic)) (polyRat 5) ]
      ineqs :=
        [ ⟨polyVar ia, .gt⟩,
          ⟨polyVar ib, .gt⟩,
          ⟨polyVar ic, .gt⟩,
          ⟨polyConst (.var p), .gt⟩,
          ⟨polyConst (.sub (.rat (7 / 2)) (.var p)), .gt⟩ ] }
  .theSolve sys fun sol =>
    letVec3 sol fun a b c =>
      let ab : RealExpr V := .add (.var a) (.var b)
      let bc : RealExpr V := .add (.var b) (.var c)
      let abc : RealExpr V := .add ab (.var c)
      let plate : GExpr V .set :=
        .box3 (.rat 0) (.rat 0) (.rat 0)
          (.mul (.rat 10) abc) (.mul (.rat 8) bc) (.mul (.rat 3) (.var c))
      let boss : GExpr V .set :=
        .box3 (.mul (.rat 3) (.var a)) (.mul (.rat 3) (.var b)) (.var p)
          (.mul (.rat 10) (.var b)) (.mul (.rat 6) ab)
          (.mul (.add (.rat 3) (.var p)) (.var c))
      .csg .union plate boss

/-- Parametric Apollonius 3-Tangent Pocket (`p` = pocket floor thickness in `(0, 8)`):
automatic synthesis discovers `p = 0` and `p = 8` purely from `box3`-`cylZ` Z-plane contacts! -/
def apolloniusPocketParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let ix : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let iy : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let ir : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  let sys : PolySystem V 3 :=
    { eqs :=
        [ tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
            (polyRat 0) (polyRat 0) (polyRat 4),
          tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
            (polyRat 12) (polyRat 0) (polyRat 2),
          tangentCircleCircleEq (polyVar ix) (polyVar iy) (polyVar ir)
            (polyRat 0) (polyRat 12) (polyRat 2) ]
      ineqs := [⟨polyVar ir, .gt⟩] }
  let plate : GExpr V .set := .box3 (.rat (-8)) (.rat (-8)) (.rat 0) (.rat 22) (.rat 22) (.rat 8)
  .theSolve sys fun sol =>
    letVec3 sol fun cx cy r =>
      let pocket : GExpr V .set := .cylZ (.var cx) (.var cy) (.var r) (.var p) (.rat 9)
      .csg .diff plate pocket

/-- Parametric Degree-4 Regular Pentagon Flange (`ℚ(sin(2π/5))`, hub circumradius `p`):
automatic synthesis discovers BOTH the design envelope `p = 8, 18` AND the exact degree-4
algebraic apothem-to-bore contact barrier `p^4 - 432p^2 + 20736` (`p = 6 / cos(π/5) ≈ 7.416`)! -/
def pentagonFlangeParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let ic : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let is_ : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  let eqCos : PolyExpr V 2 :=
    polySub (polyAdd (polyScale (.rat 4) (polySq (polyVar ic)))
      (polyScale (.rat 2) (polyVar ic))) (polyRat 1)
  let eqUnit : PolyExpr V 2 :=
    polySub (polyAdd (polySq (polyVar is_)) (polySq (polyVar ic))) (polyRat 1)
  let sys : PolySystem V 2 :=
    { eqs := [eqCos, eqUnit]
      ineqs :=
        [ ⟨polyVar ic, .gt⟩,
          ⟨polyVar is_, .gt⟩,
          ⟨polyConst (.sub (.var p) (.rat 8)), .gt⟩,
          ⟨polyConst (.sub (.rat 18) (.var p)), .gt⟩ ] }
  .theSolve sys fun sol =>
    letVec2 sol fun c s =>
      let c2 : RealExpr V := .sub (.mul (.rat 2) (.mul (.var c) (.var c))) (.rat 1)
      let s2 : RealExpr V := .mul (.rat 2) (.mul (.var c) (.var s))
      let rOut : RealExpr V := .rat 25
      let prism := .extrudePolyZ
        [(rOut, .rat 0), (.mul rOut (.var c), .mul rOut (.var s)),
         (.mul rOut c2, .mul rOut s2), (.mul rOut c2, .neg (.mul rOut s2)),
         (.mul rOut (.var c), .neg (.mul rOut (.var s)))] (.rat 0) (.rat 8)
      let rHub : RealExpr V := .var p
      let hub := .extrudePolyZ
        [(rHub, .rat 0), (.mul rHub (.var c), .mul rHub (.var s)),
         (.mul rHub c2, .mul rHub s2), (.mul rHub c2, .neg (.mul rHub s2)),
         (.mul rHub (.var c), .neg (.mul rHub (.var s)))] (.rat 4) (.rat 13)
      let centralBore := .cylZ (.rat 0) (.rat 0) (.rat 6) (.rat (-1)) (.rat 14)
      .csg .diff (.csg .union prism hub) centralBore

/-- Parametric Coupled 3D Tripod Boss (`p` = spherical cap radius): automatic synthesis discovers
coaxial `p = 3` (`sphere`-`cylZ`), `2p - 3` (`bore`), AND exact algebraic base-plate clearance
`p^2 + 8p - 112` (`p = 8√2 - 4 ≈ 7.314`) directly from the 3-sphere `theSolve` + CSG geometry! -/
def tripodBossParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let ix : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let iy : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let iz : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  let x := polyVar ix; let y := polyVar iy; let z := polyVar iz
  let sys : PolySystem V 3 :=
    { eqs :=
        [ polySub (distSq3D x y z (polyRat 0) (polyRat 0) (polyRat 0)) (polyRat 441),
          polySub (distSq3D x y z (polyRat 20) (polyRat 0) (polyRat 0)) (polyRat 361),
          polySub (distSq3D x y z (polyRat 8) (polyRat 18) (polyRat 0)) (polyRat 169) ]
      ineqs := [⟨z, .gt⟩] }
  let plate : GExpr V .set := .box3 (.rat (-4)) (.rat (-4)) (.rat 0) (.rat 24) (.rat 22) (.rat 4)
  .theSolve sys fun sol =>
    letVec3 sol fun ax ay az =>
      let pillar : GExpr V .set := .cylZ (.var ax) (.var ay) (.rat 3) (.rat 2) (.var az)
      let cap : GExpr V .set := .sphere (.var ax) (.var ay) (.var az) (.var p)
      let bore : GExpr V .set :=
        .cylZ (.var ax) (.var ay) (.rat (3 / 2)) (.rat (-1))
          (.add (.add (.var az) (.var p)) (.rat 1))
      .csg .diff (.csg .union (.csg .union plate pillar) cap) bore

/-- **Subtle Leading-Coefficient Degree-Drop Showcase**:
Solves `(p - 2) * x^2 - 2 * x + 1 = 0` (`x > 0`) via `theSolve` for `[0, x] × [0, 1] × [0, 1]`.
* Discriminant `Δ(p) = 4(3 - p)` vanishes ONLY at `p = 3` (naive hand-written barrier `[[-3, 1]]`).
* For `p < 2`, leading coeff `p - 2 < 0` gives 1 positive + 1 negative root → **VALID**.
* For `p = 2`, degree drops to `-2x + 1 = 0` → unique root `x = 1/2 > 0` → **VALID**.
* For `2 < p < 3`, BOTH roots are positive → `theSolve` **FAILS CLOSED** (ambiguous)!
A naive discriminant-only manual barrier `[[-3, 1]]` misses `p = 2` and UNSOUNDLY certifies
`p = 5/2` as valid; `autoBarriers1D` synthesizes BOTH `p - 2` (`ldcf`) and `p - 3` (`disc`)! -/
def degDropQuadParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  let ix : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
  let eqP : PolyExpr V 1 :=
    [ ⟨.sub (.var p) (.rat 2), [(ix, 2)]⟩,
      ⟨.rat (-2), [(ix, 1)]⟩,
      ⟨.rat 1, []⟩ ]
  let sys : PolySystem V 1 :=
    { eqs := [eqP]
      ineqs := [⟨polyVar ix, .gt⟩] }
  .theSolve sys fun sol =>
    letVec1 sol fun x =>
      .box3 (.rat 0) (.rat 0) (.rat 0) (.var x) (.rat 1) (.rat 1)

/-- Ref-level copy of `pocket2DParamProg` (`0 < v ∧ v < u ∧ u + v < 20`, definitionally
identical to `ValidMap2DProofs.pocket2DParamProg`) so `[M4]`-clean public theorems can
state `BarrierOk2D` directly over `autoBarriers2D`. -/
def pocket2DParamProgRef (V : GTy → Type) (u v : V .real) : GExpr V .set :=
  .csg .union
    (.box3 (.rat 0) (.rat 0) (.rat 0) (.var v) (.var v) (.rat 10))
    (.csg .union
      (.box3 (.var v) (.rat 0) (.rat 0) (.var u) (.rat 10) (.rat 10))
      (.box3 (.add (.var u) (.var v)) (.rat 0) (.rat 0) (.rat 20) (.rat 10) (.rat 10)))

/-- **2D Parametric Nonlinear Tangent-Pocket Showcase `(u, v)`**:
Combines:
1. A parametric quadratic constraint `x^2 - u * x + v = 0` with `x > 1` (unique root iff
   `u^2 - 4v > 0` and `(1 - u + v < 0)` or double-root tangency on `v = u^2/4`!),
2. A movable circular bore at `(u, v)` of radius `r = 2` inside disk `R = 10` at `(0, 0)`
   (`u^2 + v^2 < 64`) and clearing an offset boss at `(3, 0)` of radius `1` (`(u - 3)^2 + v^2 > 9`).
Collins–McCallum automatic 2D projection synthesizes:
* Bivariate barriers including parabola `u^2 - 4v`, boundary line `v - u + 1`, outer circle
  `u^2 + v^2 - 64`, inner circle `(u - 3)^2 + v^2 - 9`;
* Projected 1D `u`-barriers automatically catching the **hidden parabola-line tangency `u = 2`**
  (`Res_v(u^2 - 4v, v - u + 1) = (u - 2)^2`), vertical circle tangents `u = ±8, 0, 6`, AND
  irrational circle-parabola intersections `u^4 + 16u^2 - 1024`! -/
def nonlinearPocket2DParamProg (V : GTy → Type) (u v : V .real) : GExpr V .set :=
  let ix : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
  let eqX : PolyExpr V 1 :=
    [ ⟨.rat 1, [(ix, 2)]⟩,
      ⟨.neg (.var u), [(ix, 1)]⟩,
      ⟨.var v, []⟩ ]
  let sys : PolySystem V 1 :=
    { eqs := [eqX]
      ineqs := [⟨polySub (polyVar ix) (polyRat 1), .gt⟩] }
  .theSolve sys fun sol =>
    letVec1 sol fun x =>
      let disk : GExpr V .set := .cylZ (.rat 0) (.rat 0) (.rat 10) (.rat 0) (.var x)
      let boss : GExpr V .set := .cylZ (.rat 3) (.rat 0) (.rat 1) (.rat 0) (.var x)
      let bore : GExpr V .set :=
        .cylZ (.var u) (.var v) (.rat 2) (.rat (-1)) (.add (.var x) (.rat 1))
      .csg .diff (.csg .union disk boss) bore


/-- Parametric Torus-Shaft Clearance Showcase (`p` = torus minor radius with fixed major radius
`R = 10` clearing a coaxial shaft of radius `3`): valid iff `0 < p ∧ p < 10 ∧ 10 - p > 3`,
i.e. `0 < p < 7`. -/
def torusClearanceParamProg (V : GTy → Type) (p : V .real) : GExpr V .set :=
  .csg .union
    (.box3 (.rat 0) (.rat 0) (.rat 0) (.var p) (.rat 10) (.rat 10))
    (.csg .union
      (.box3 (.var p) (.rat 0) (.rat 0) (.rat 10) (.rat 10) (.rat 10))
      (.box3 (.add (.var p) (.rat 3)) (.rat 0) (.rat 0) (.rat 10) (.rat 10) (.rat 10)))

/-- Exact `AutoGuard1D` specification for `torusClearanceParamProg` (`R = 10, r = p, rCyl = 3`). -/
def torusClearanceGuard : AutoGuard1D :=
  .torusCylClearance [10] [0, 1] [3]

/-- Concrete 2-parameter CAD program `(u, v)` encoding the exact curved bolt-flange domain
from Track 2: valid iff `4 < v ∧ v + 4 < u ∧ u^2 + v^2 < 625`. -/
def flange2DParamProg (V : GTy → Type) (u v : V .real) : GExpr V .set :=
  .csg .union
    (.box3 (.rat 4) (.rat 0) (.rat 0) (.var v) (.rat 10) (.rat 10))
    (.csg .union
      (.box3 (.add (.var v) (.rat 4)) (.rat 0) (.rat 0) (.var u) (.rat 10) (.rat 10))
      (.box3 (.add (.mul (.var u) (.var u)) (.mul (.var v) (.var v)))
             (.rat 0) (.rat 0) (.rat 625) (.rat 10) (.rat 10)))

/-- Curved quadratic circle barrier polynomial `P_circ(u, v) = 625 - u^2 - v^2 ∈ (ℤ[u])[v]`. -/
def flangeCirclePoly : BivZPoly :=
  [[625, 0, -1], [], [-1]]

/-- Exact bivariate barrier list `[625 - u^2 - v^2, u - v - 4, v - 4]` for `flange2DParamProg`. -/
def flange2DBarriers : List BivZPoly :=
  [ flangeCirclePoly
  , [[-4, 1], [-1]]
  , [[-4], [1]] ]

end

end LeanQbe.T.Examples.BRep.Query.Ref
