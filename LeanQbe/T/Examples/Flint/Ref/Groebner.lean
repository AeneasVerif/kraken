/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca

/-!
# Pure Mathematical Reference for Multivariate Gröbner Bases (`Flint/Ref/Groebner.lean`)

Zero-Mathlib, theorem-free (`0` tactics, `0` C0/Kraken/Spec/Proof imports) reference model of
multivariate polynomial ideals over `ℚ[x_0, ..., x_{n-1}]` represented via primitive/scaled
`FmpzMpoly` (reusing `Ref/Poly.lean` and `Ref/Ca.lean`):
* `MonomialOrder` (`lex`, `grlex`, `grevlex`) with `.lex` definitionally equal to `mpolyExpCmp`
* `gbScale`, `gbMulTerm`, `gbLinearComb`, and `InIdealQ` (integer-scaled ideal membership in
  `ℚ[x_0, ..., x_{n-1}]`, avoiding rational-coefficient polynomial overhead)
* `mpolyIsReduced` and `mpolyDivremIdealQSpec` (non-monic cofactor pseudo-division generalizing
  `mpolyDivremIdealSpec` from monic generators to arbitrary nonzero generators)
* `mpolySPoly`, `StandardRep`, `IsGroebnerBasis` (`⟨LT(G)⟩ = ⟨LT(I)⟩`), and Buchberger pair
  certificates
* Proof-carrying certificate structures (`IdealMemCert`, `NullstellensatzCert` via the
  Rabinowitsch trick `1 ∈ ⟨G, 1 - y·f⟩`, and `GroebnerBasisCert`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Monomial Orders & Exponent Operations -/

/-- Supported multivariate monomial orders (`lex` matches `Ref/Poly.lean:mpolyExpCmp`). -/
inductive MonomialOrder where
  | lex
  | grlex
  | grevlex
  deriving DecidableEq, Repr

/-- Total degree `∑_i e_i` of an exponent vector. -/
def mpolyExpTotalDeg (e : MpolyExp) : Nat :=
  e.foldl (· + ·) 0

/-- Reverse-lexicographic tiebreaker (`grevlex`): the *last* differing coordinate decides, with
the *smaller* exponent winning (so `x_0 > x_1 > ... > x_{n-1}` is preserved). -/
def mpolyExpCmpRevAux : MpolyExp → MpolyExp → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match mpolyExpCmpRevAux as bs with
    | .eq => if a < b then .gt else if b < a then .lt else .eq
    | ord => ord

/-- Compare two exponent vectors under monomial order `ord`. -/
def MonomialOrder.cmp (ord : MonomialOrder) (a b : MpolyExp) : Ordering :=
  match ord with
  | .lex => mpolyExpCmp a b
  | .grlex =>
    let da := mpolyExpTotalDeg a
    let db := mpolyExpTotalDeg b
    if da < db then .lt else if db < da then .gt else mpolyExpCmp a b
  | .grevlex =>
    let da := mpolyExpTotalDeg a
    let db := mpolyExpTotalDeg b
    if da < db then .lt else if db < da then .gt else mpolyExpCmpRevAux a b

/-- Componentwise least common multiple `lcm(x^a, x^b) = x^{max(a, b)}`. -/
def mpolyExpLcm : MpolyExp → MpolyExp → MpolyExp
  | a :: as, b :: bs => Nat.max a b :: mpolyExpLcm as bs
  | _, _ => []

/-- True iff `x^a` and `x^b` are coprime (`∀ i, a_i = 0 ∨ b_i = 0`; Buchberger's 1st criterion). -/
def mpolyExpDisjoint : MpolyExp → MpolyExp → Bool
  | [], [] => true
  | a :: as, b :: bs => (decide (a = 0) || decide (b = 0)) && mpolyExpDisjoint as bs
  | _, _ => false

/-- Append a fresh variable coordinate `0` (embedding `ℤ[x_0,…,x_{n-1}] ↪ ℤ[x_0,…,x_n]`). -/
def mpolyLiftExp (e : MpolyExp) : MpolyExp :=
  e ++ [0]

/-! ## 2. Scaling, Term Products, & Ideal Membership in `ℚ[x_0, ..., x_{n-1}]` -/

/-- Exact integer scalar multiplication `c * p` (canonicalized). -/
def gbScale (c : Int) (p : FmpzMpoly) : FmpzMpoly :=
  mpolyCanon ⟨p.nvars, p.terms.map fun t => ⟨c * t.coeff, t.exp⟩⟩

/-- Exact term multiplication `(c * x^e) * p` (canonicalized). -/
def gbMulTerm (c : Int) (e : MpolyExp) (p : FmpzMpoly) : FmpzMpoly :=
  mpolyCanon ⟨p.nvars, p.terms.map fun t => ⟨c * t.coeff, mpolyExpAdd e t.exp⟩⟩

/-- Leading term `lt(p)` of a canonical polynomial (`none` iff `p = 0`). -/
def gbLeadTerm (p : FmpzMpoly) : Option MpolyTerm :=
  p.terms.head?

/-- Exact polynomial linear combination `∑_i q_i * g_i` in `ℤ[x_0, ..., x_{nv-1}]`. -/
def gbLinearComb (nv : Nat) (qs gs : List FmpzMpoly) : FmpzMpoly :=
  (qs.zip gs).foldl (fun acc p => mpolyAdd acc (mpolyMul p.1 p.2)) (mpolyZero nv)

/-- Exact ideal membership `f ∈ ⟨G⟩ ⊆ ℚ[x_0, ..., x_{n-1}]`, witnessed by a positive integer
denominator-clearing scale `d > 0` and integer polynomial cofactors `qs` satisfying
`d · f = ∑ q_i · g_i`. -/
def InIdealQ (G : List FmpzMpoly) (f : FmpzMpoly) : Prop :=
  ∃ (d : Int) (qs : List FmpzMpoly),
    0 < d ∧
    qs.length = G.length ∧
    (∀ q ∈ qs, q.nvars = f.nvars ∧ mpolyIsCanonical q) ∧
    gbScale d f = gbLinearComb f.nvars qs G

/-- Ideal containment `⟨F⟩ ⊆ ⟨G⟩` over `ℚ[x_0, ..., x_{n-1}]`. -/
def IdealSubsetQ (F G : List FmpzMpoly) : Prop :=
  ∀ f ∈ F, InIdealQ G f

/-- Ideal equality `⟨F⟩ = ⟨G⟩` over `ℚ[x_0, ..., x_{n-1}]`. -/
def IdealEquivQ (F G : List FmpzMpoly) : Prop :=
  IdealSubsetQ F G ∧ IdealSubsetQ G F

/-! ## 3. Non-Monic Cofactor Division, S-Polynomials, & Gröbner Bases -/

/-- Reducedness predicate: no term of `r` is divisible by the leading monomial of any nonzero
generator `g ∈ G`. -/
def mpolyIsReduced (G : List FmpzMpoly) (r : FmpzMpoly) : Prop :=
  ∀ t ∈ r.terms, ∀ g ∈ G,
    match g.terms with
    | lt :: _ => mpolyExpDivides t.exp lt.exp = false
    | [] => True

/-- General non-monic multivariate division-remainder specification modulo `G`:
`d · f = ∑ q_i · g_i + r` with `d > 0` and `r` reduced modulo `G`.
Strictly generalizes `Ref/Poly.lean:mpolyDivremIdealSpec` (the `d = 1`, monic case). -/
def mpolyDivremIdealQSpec (d : Int) (qs : List FmpzMpoly) (r f : FmpzMpoly)
    (G : List FmpzMpoly) : Prop :=
  0 < d ∧
  qs.length = G.length ∧
  r.nvars = f.nvars ∧
  mpolyIsCanonical r ∧
  (∀ q ∈ qs, q.nvars = f.nvars ∧ mpolyIsCanonical q) ∧
  mpolyIsReduced G r ∧
  gbScale d f = mpolyAdd (gbLinearComb f.nvars qs G) r

/-- Exact integer S-polynomial `S(g, h) = c_h · x^{γ - α} · g - c_g · x^{γ - β} · h` where
`lt(g) = c_g x^α`, `lt(h) = c_h x^β`, and `γ = lcm(α, β)`. Returns `0` if either input is `0`. -/
def mpolySPoly (g h : FmpzMpoly) : FmpzMpoly :=
  match g.terms, h.terms with
  | ltg :: _, lth :: _ =>
    let γ := mpolyExpLcm ltg.exp lth.exp
    let t1 := gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) g
    let t2 := gbMulTerm ltg.coeff (mpolyExpSub γ lth.exp) h
    mpolySub t1 t2
  | _, _ => mpolyZero g.nvars

/-- Upper bound `lm(p) ≤ bound` (vacuously true when `p = 0`). -/
def mpolyLeadLe (bound : MpolyExp) (p : FmpzMpoly) : Prop :=
  match p.terms with
  | [] => True
  | lt :: _ => mpolyExpCmp lt.exp bound ≠ .gt

/-- Standard representation of `f` modulo `G` with leading-monomial bound `bound`:
`d · f = ∑ q_i · g_i` (`d > 0`) and every nonzero summand satisfies `lm(q_i · g_i) ≤ bound`. -/
def StandardRep (G : List FmpzMpoly) (bound : MpolyExp) (f : FmpzMpoly) : Prop :=
  ∃ (d : Int) (qs : List FmpzMpoly),
    0 < d ∧
    qs.length = G.length ∧
    (∀ q ∈ qs, q.nvars = f.nvars ∧ mpolyIsCanonical q) ∧
    gbScale d f = gbLinearComb f.nvars qs G ∧
    (∀ p ∈ qs.zip G, mpolyLeadLe bound (mpolyMul p.1 p.2))

/-- Canonical Gröbner basis predicate over `ℚ[x_0, ..., x_{nv-1}]` (`⟨LT(G)⟩ = ⟨LT(I)⟩`):
every generator is canonical with `nv` variables, and every nonzero polynomial `f ∈ ⟨G⟩` has its
leading monomial divisible by the leading monomial of some `g ∈ G`. -/
def IsGroebnerBasis (G : List FmpzMpoly) (nv : Nat) : Prop :=
  (∀ g ∈ G, g.nvars = nv ∧ mpolyIsCanonical g) ∧
  (∀ f : FmpzMpoly, f.nvars = nv → mpolyIsCanonical f → InIdealQ G f →
    ∀ ltf : MpolyTerm, f.terms.head? = some ltf →
      ∃ g ∈ G, ∃ ltg : MpolyTerm,
        g.terms.head? = some ltg ∧ mpolyExpDivides ltf.exp ltg.exp = true)

/-! ## 4. Proof-Carrying Certificates (Ideal Membership, Nullstellensatz, & Gröbner Basis) -/

/-- Certificate witnessing `f ∈ ⟨G⟩ ⊆ ℚ[x_0, ..., x_{n-1}]`. -/
structure IdealMemCert where
  scale : Int
  cofactors : List FmpzMpoly

/-- Validity of an `IdealMemCert` for `f ∈ ⟨G⟩`. -/
def IdealMemCert.Valid (G : List FmpzMpoly) (f : FmpzMpoly) (c : IdealMemCert) : Prop :=
  0 < c.scale ∧
  c.cofactors.length = G.length ∧
  (∀ q ∈ c.cofactors, q.nvars = f.nvars ∧ mpolyIsCanonical q) ∧
  gbScale c.scale f = gbLinearComb f.nvars c.cofactors G

/-- Embed `p ∈ ℤ[x_0,…,x_{n-1}]` into `ℤ[x_0,…,x_n]` by appending exponent `0`. -/
def mpolyLiftVar (p : FmpzMpoly) : FmpzMpoly :=
  ⟨p.nvars + 1, p.terms.map fun t => ⟨t.coeff, mpolyLiftExp t.exp⟩⟩

/-- Rabinowitsch polynomial `1 - x_n · mpolyLiftVar f` in `ℤ[x_0,…,x_n]`. -/
def mpolyRabinowitsch (f : FmpzMpoly) : FmpzMpoly :=
  let yExp : MpolyExp := List.replicate f.nvars 0 ++ [1]
  let yMulF : FmpzMpoly := gbMulTerm 1 yExp (mpolyLiftVar f)
  mpolySub (mpolyOne (f.nvars + 1)) yMulF

/-- Proof-carrying Hilbert Nullstellensatz / radical-membership certificate witnessing
`d · 1 = q_rab · (1 - x_n · f) + ∑ q_i · g_i` (`d > 0`), which unconditionally proves
`(∀ g ∈ G, evalMpolyC g v = 0) → evalMpolyC f v = 0`. -/
structure NullstellensatzCert where
  scale : Int
  qRab : FmpzMpoly
  cofactors : List FmpzMpoly

/-- Validity of a `NullstellensatzCert` for `f ∈ √⟨G⟩`. -/
def NullstellensatzCert.Valid (G : List FmpzMpoly) (f : FmpzMpoly)
    (c : NullstellensatzCert) : Prop :=
  0 < c.scale ∧
  c.qRab.nvars = f.nvars + 1 ∧ mpolyIsCanonical c.qRab ∧
  c.cofactors.length = G.length ∧
  (∀ q ∈ c.cofactors, q.nvars = f.nvars + 1 ∧ mpolyIsCanonical q) ∧
  gbScale c.scale (mpolyOne (f.nvars + 1)) =
    gbLinearComb (f.nvars + 1) (c.qRab :: c.cofactors)
      (mpolyRabinowitsch f :: G.map mpolyLiftVar)

/-- Proof-carrying certificate for a Buchberger pair `(g_i, g_j)` (`S(g_i, g_j)` has a standard
representation modulo `G` bounded strictly below `lcm(lm(g_i), lm(g_j))`). -/
structure SPolyCert where
  idxI : Nat
  idxJ : Nat
  scale : Int
  cofactors : List FmpzMpoly

/-- Validity of an `SPolyCert` for pair `(i, j)` in `G`: `d · S(g_i, g_j) = ∑ q_k · g_k`
with every nonzero `q_k · g_k` having `lm(q_k · g_k) < lcm(lm(g_i), lm(g_j))`. -/
def SPolyCert.Valid (G : List FmpzMpoly) (nv : Nat) (c : SPolyCert) : Prop :=
  match G[c.idxI]?, G[c.idxJ]? with
  | some gi, some gj =>
    match gi.terms, gj.terms with
    | lti :: _, ltj :: _ =>
      let γ := mpolyExpLcm lti.exp ltj.exp
      0 < c.scale ∧
      c.cofactors.length = G.length ∧
      (∀ q ∈ c.cofactors, q.nvars = nv ∧ mpolyIsCanonical q) ∧
      gbScale c.scale (mpolySPoly gi gj) = gbLinearComb nv c.cofactors G ∧
      (∀ p ∈ c.cofactors.zip G,
        match (mpolyMul p.1 p.2).terms with
        | [] => True
        | lt :: _ => mpolyExpCmp lt.exp γ = .lt)
    | _, _ => True
  | _, _ => False

end

end LeanQbe.T.Examples.Flint.Ref
