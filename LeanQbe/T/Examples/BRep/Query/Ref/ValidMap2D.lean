/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics

/-!
# Pure Mathematical Reference for 2D Parameterized Validity Maps (`BRep/Query/Ref/ValidMap2D.lean`)

Zero-Mathlib, `[P-Ref]`-pure (`0` theorems, `0` tactics, `0` `partial def`, `0` C0/Spec/Proof
imports) reference specification for `#validMap2D` 2-parameter CAD validity regions:
1. Bivariate integer polynomials `BivZPoly := List FmpzPoly` denoting
   `P(u, v) = ∑_i a_i(u) * v^i ∈ (ℤ[u])[v]`, exact evaluation (`evalBivZPolyReal`,
   `evalBivZPolyRat`), ring arithmetic, formal `v`-derivative (`bivZPolyDerivV`), and
   coordinate transpose (`bivTranspose`).
2. Pure CAD projection helpers onto `u ∈ ℤ[u]`: leading coefficient (`bivLeadU`),
   Sylvester resultant (`bivResU`), discriminant (`bivDiscU`), and pairwise projection
   collection (`bivProjFactors`).
3. 2-parameter CAD query descriptor `ValidMap2DQuery`, exact point-set validity
   `ValidAt2D`, bivariate zero locus `BivPolyZeros`, and 2D barrier invariance
   contract `BarrierOk2D`.
4. Certified cylindrical 2D cell-decomposition structures `ValidMap2DCell`,
   `ValidMap2DFiber`, and `ValidMap2DCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Ref

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Bivariate Integer Polynomials (`BivZPoly := List FmpzPoly`) -/

/-- Bivariate integer polynomial `P(u, v) = ∑_{i=0}^d a_i(u) * v^i ∈ (ℤ[u])[v]`,
little-endian in `v` with each coefficient `a_i ∈ ℤ[u]` little-endian in `u`. -/
abbrev BivZPoly := List FmpzPoly

/-- Exact Horner evaluation of `P(u, v)` over `CReal`. -/
def evalBivZPolyReal : BivZPoly → CReal → CReal → CReal
  | [], _, _ => (0 : CReal)
  | a :: as, u, v => evalZPolyReal a u + v * evalBivZPolyReal as u v

/-- Exact Horner evaluation of `P(u, v)` over `Rat`. -/
def evalBivZPolyRat : BivZPoly → Rat → Rat → Rat
  | [], _, _ => 0
  | a :: as, u, v => evalZPoly a u + v * evalBivZPolyRat as u v

/-- Zero bivariate polynomial `0 ∈ (ℤ[u])[v]`. -/
def bivZPolyZero : BivZPoly := []

/-- Constant bivariate polynomial `1 ∈ (ℤ[u])[v]`. -/
def bivZPolyOne : BivZPoly := [zPolyOne]

/-- Lift a univariate polynomial `f(u) ∈ ℤ[u]` to `BivZPoly` (constant in `v`). -/
def bivZPolyOfU (f : FmpzPoly) : BivZPoly := [f]

/-- Lift a univariate polynomial `g(v) ∈ ℤ[v]` to `BivZPoly` (constant in `u`). -/
def bivZPolyOfV (g : FmpzPoly) : BivZPoly :=
  g.map zPolyConst

/-- Constant bivariate polynomial `c ∈ ℤ`. -/
def bivZPolyConst (c : Int) : BivZPoly :=
  [zPolyConst c]

/-- Coordinate monomial `u` in `(ℤ[u])[v]`. -/
def bivVarU : BivZPoly := [[0, 1]]

/-- Coordinate monomial `v` in `(ℤ[u])[v]`. -/
def bivVarV : BivZPoly := [[], [1]]

/-- Coefficient-wise addition `P(u, v) + Q(u, v)`. -/
def bivZPolyAdd : BivZPoly → BivZPoly → BivZPoly
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => zPolyAdd a b :: bivZPolyAdd as bs

/-- Unary negation `-P(u, v)`. -/
def bivZPolyNeg (P : BivZPoly) : BivZPoly :=
  P.map zPolyNeg

/-- Subtraction `P(u, v) - Q(u, v)`. -/
def bivZPolySub (P Q : BivZPoly) : BivZPoly :=
  bivZPolyAdd P (bivZPolyNeg Q)

/-- Scale `P(u, v)` by `c(u) ∈ ℤ[u]`. -/
def bivZPolyScaleU (c : FmpzPoly) (P : BivZPoly) : BivZPoly :=
  P.map (zPolyMul c)

/-- Schoolbook multiplication `P(u, v) * Q(u, v)`. -/
def bivZPolyMul : BivZPoly → BivZPoly → BivZPoly
  | [], _ => []
  | a :: as, Q => bivZPolyAdd (bivZPolyScaleU a Q) (zPolyZero :: bivZPolyMul as Q)

/-- Auxiliary formal `v`-derivative starting at exponent `idx`. -/
def bivZPolyDerivVAux (idx : Nat) : BivZPoly → BivZPoly
  | [] => []
  | a :: as => zPolyScale (idx : Int) a :: bivZPolyDerivVAux (idx + 1) as

/-- Formal partial derivative `∂_v P(u, v)` in `(ℤ[u])[v]`. -/
def bivZPolyDerivV : BivZPoly → BivZPoly
  | [] => []
  | _ :: as => bivZPolyDerivVAux 1 as

/-- Maximum length of `u`-coefficient lists across all `v`-terms of `P`. -/
def bivMaxULen : BivZPoly → Nat
  | [] => 0
  | a :: as => max a.length (bivMaxULen as)

/-- Extract the coefficient of `u^k` across all `v`-terms as a polynomial in `v`. -/
def bivExtractUCoeff (k : Nat) : BivZPoly → FmpzPoly
  | [] => []
  | a :: as => a.getD k 0 :: bivExtractUCoeff k as

/-- Transpose `P(u, v)` to `P^T(v, u) ∈ (ℤ[v])[u]` so horizontal slices become vertical slices. -/
def bivTranspose (P : BivZPoly) : BivZPoly :=
  polyMapRange (bivMaxULen P) fun k => bivExtractUCoeff k P

/-! ## 2. Pure CAD Projection Helpers Onto `u` (`bivLeadU`, `bivResU`, `bivDiscU`) -/

/-- Leading coefficient in `v` as a polynomial in `u` (`[]` if `P = []`). -/
def bivLeadU (P : BivZPoly) : FmpzPoly :=
  polyLastD P zPolyZero

/-- Finite sum `∑_{k < n} f k` in `ℤ[u]`. -/
def bivZPolySum (f : Nat → FmpzPoly) : Nat → FmpzPoly
  | 0 => zPolyZero
  | n + 1 => zPolyAdd (bivZPolySum f n) (f n)

/-- Matrix minor deleting row `r` and column `c`. -/
def bivMatMinorFn {α : Type} (M : Nat → Nat → α) (r c : Nat) (i j : Nat) : α :=
  M (if i < r then i else i + 1) (if j < c then j else j + 1)

/-- Laplace cofactor determinant of an `n × n` matrix over `ℤ[u]`. -/
def bivZPolyMatDetFn : Nat → (Nat → Nat → FmpzPoly) → FmpzPoly
  | 0, _ => zPolyOne
  | n + 1, M =>
    bivZPolySum
      (fun j =>
        let detM := bivZPolyMatDetFn n (bivMatMinorFn M 0 j)
        let term := zPolyMul (M 0 j) detM
        if j % 2 = 0 then term else zPolyNeg term)
      (n + 1)

/-- Transpose-oriented Sylvester matrix of `P(u, v)` and `Q(u, v)` with respect to `v`. -/
def bivSylvesterMat (P Q : BivZPoly) (i j : Nat) : FmpzPoly :=
  let m := P.length - 1
  let n := Q.length - 1
  if j < n then
    if j ≤ i ∧ i ≤ j + m then P.getD (i - j) zPolyZero else zPolyZero
  else
    let r := j - n
    if r ≤ i ∧ i ≤ r + n then Q.getD (i - r) zPolyZero else zPolyZero

/-- Exact Sylvester resultant `Res_v(P, Q) ∈ ℤ[u]` projecting common roots onto the `u`-axis. -/
def bivResU (P Q : BivZPoly) : FmpzPoly :=
  match P, Q with
  | [], _ => zPolyZero
  | _, [] => zPolyZero
  | [_], [_] => zPolyOne
  | _, _ =>
    let m := P.length - 1
    let n := Q.length - 1
    bivZPolyMatDetFn (m + n) (bivSylvesterMat P Q)

/-- Exact discriminant projection factor `Res_v(P, ∂_v P) ∈ ℤ[u]`. -/
def bivDiscU (P : BivZPoly) : FmpzPoly :=
  bivResU P (bivZPolyDerivV P)

/-- Collect pairwise resultants `Res_v(P, Q)` across a list of bivariate barriers. -/
def bivPairwiseResU : List BivZPoly → List FmpzPoly
  | [] => []
  | p :: ps => (ps.map (bivResU p)) ++ bivPairwiseResU ps

/-- Standard Collins/McCallum CAD projection factors onto `u`:
leading coefficients `bivLeadU`, discriminants `bivDiscU`, and pairwise resultants `bivResU`. -/
def bivProjFactors (barriers : List BivZPoly) : List FmpzPoly :=
  barriers.map bivLeadU ++ barriers.map bivDiscU ++ bivPairwiseResU barriers

/-! ## 3. 2D Parameterized Validity-Map Query & Semantics -/

/-- `(u, v)` is a real zero of at least one bivariate barrier polynomial in `polys`. -/
def BivPolyZeros (polys : List BivZPoly) (u v : CReal) : Prop :=
  ∃ f ∈ polys, evalBivZPolyReal f u v = (0 : CReal)

/-- 2-parameter CAD validity query over rational rectangle `[uLo, uHi] × [vLo, vHi]`
with explicit bivariate barriers and projected 1D `u`-axis barriers. -/
structure ValidMap2DQuery where
  name         : String
  paramProg    : ∀ (V : GTy → Type), V .real → V .real → GExpr V .set
  uLo          : Rat
  uHi          : Rat
  vLo          : Rat
  vHi          : Rat
  barriers     : List BivZPoly
  projBarriers : List FmpzPoly

/-- 2-parameter program `prog` is valid at `(u, v) ∈ ℝ²` iff it succeeds and produces
a 3D solid with non-empty 3D interior. -/
def ValidAt2D (prog : CReal → CReal → GExpr GTy.denote .set) (u v : CReal) : Prop :=
  wp (prog u v) (fun S => ∃ x : Pt3, Interior S x)

/-- 2D validity domain predicate (alias of `ValidAt2D`). -/
def ValidDomain2D (prog : CReal → CReal → GExpr GTy.denote .set) : CReal → CReal → Prop :=
  ValidAt2D prog

/-- 2D barrier soundness contract: `ValidAt2D prog` is truth-invariant across every closed
axis-aligned rectangle `[u0, u1] × [v0, v1]` disjoint from `BivPolyZeros barriers`. -/
def BarrierOk2D (barriers : List BivZPoly)
    (prog : CReal → CReal → GExpr GTy.denote .set) : Prop :=
  ∀ u0 u1 v0 v1 : CReal, u0 ≤ u1 → v0 ≤ v1 →
    (∀ u v : CReal, u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 → ¬ BivPolyZeros barriers u v) →
    ∀ u v u' v' : CReal,
      u0 ≤ u → u ≤ u1 → v0 ≤ v → v ≤ v1 →
      u0 ≤ u' → u' ≤ u1 → v0 ≤ v' → v' ≤ v1 →
      (ValidAt2D prog u v ↔ ValidAt2D prog u' v')

/-! ## 4. Certified Cylindrical 2D Cell-Decomposition Structures -/

/-- Single certified 2D open/closed cylindrical cell `[uLo, uHi] × [vLo, vHi]` with
interior rational sample `(uSample, vSample)` and certified validity status `valid`. -/
structure ValidMap2DCell where
  uLo     : Rat
  uHi     : Rat
  vLo     : Rat
  vHi     : Rat
  uSample : Rat
  vSample : Rat
  valid   : Bool
  deriving DecidableEq, Repr

/-- Single vertical fiber slab `[uLo, uHi]` with sample `uSample` and stacked 2D cells. -/
structure ValidMap2DFiber where
  uLo     : Rat
  uHi     : Rat
  uSample : Rat
  cells   : List ValidMap2DCell
  deriving DecidableEq, Repr

/-- Complete certified cylindrical 2D validity-map decomposition of
`[domULo, domUHi] × [domVLo, domVHi]`. -/
structure ValidMap2DCert where
  domULo : Rat
  domUHi : Rat
  domVLo : Rat
  domVHi : Rat
  fibers : List ValidMap2DFiber
  deriving DecidableEq, Repr

/-- Open-interior membership `(u, v) ∈ (c.uLo, c.uHi) × (c.vLo, c.vHi)`. -/
def ValidMap2DCell.ContainsOpen (c : ValidMap2DCell) (u v : CReal) : Prop :=
  CReal.ofRat c.uLo < u ∧ u < CReal.ofRat c.uHi ∧
  CReal.ofRat c.vLo < v ∧ v < CReal.ofRat c.vHi

/-- Closed membership `(u, v) ∈ [c.uLo, c.uHi] × [c.vLo, c.vHi]`. -/
def ValidMap2DCell.ContainsClosed (c : ValidMap2DCell) (u v : CReal) : Prop :=
  CReal.ofRat c.uLo ≤ u ∧ u ≤ CReal.ofRat c.uHi ∧
  CReal.ofRat c.vLo ≤ v ∧ v ≤ CReal.ofRat c.vHi

/-- Strict rational sample interior condition for a `ValidMap2DCell`. -/
def ValidMap2DCell.SampleInside (c : ValidMap2DCell) : Prop :=
  c.uLo < c.uSample ∧ c.uSample < c.uHi ∧
  c.vLo < c.vSample ∧ c.vSample < c.vHi

/-- Barrier-free open interior condition for a `ValidMap2DCell`. -/
def ValidMap2DCell.BarrierFreeOpen (barriers : List BivZPoly) (c : ValidMap2DCell) : Prop :=
  ∀ u v : CReal, c.ContainsOpen u v → ¬ BivPolyZeros barriers u v

/-- Sample validity matches `c.valid` (`true ↔ ValidAt2D prog uSample vSample`). -/
def ValidMap2DCell.SampleCertified (prog : CReal → CReal → GExpr GTy.denote .set)
    (c : ValidMap2DCell) : Prop :=
  (c.valid = true) ↔ ValidAt2D prog (CReal.ofRat c.uSample) (CReal.ofRat c.vSample)

/-- Full cell certification predicate: valid interior sample, barrier-free open box, and
sample validity matching `c.valid`. -/
def ValidMap2DCell.Certified (barriers : List BivZPoly)
    (prog : CReal → CReal → GExpr GTy.denote .set) (c : ValidMap2DCell) : Prop :=
  c.SampleInside ∧ c.BarrierFreeOpen barriers ∧ c.SampleCertified prog

/-- Full fiber certification predicate: strict `u` bounds matching every cell, `projBarriers`
nonzero on the open slab `(f.uLo, f.uHi)`, and every cell certified. -/
def ValidMap2DFiber.Certified (barriers : List BivZPoly) (projBarriers : List FmpzPoly)
    (prog : CReal → CReal → GExpr GTy.denote .set) (f : ValidMap2DFiber) : Prop :=
  f.uLo < f.uSample ∧ f.uSample < f.uHi ∧
  (∀ u : CReal, CReal.ofRat f.uLo < u → u < CReal.ofRat f.uHi → ¬ PolyZeros projBarriers u) ∧
  (∀ c ∈ f.cells, c.uLo = f.uLo ∧ c.uHi = f.uHi ∧ c.Certified barriers prog)

/-- Complete 2D validity-map certificate invariant: every fiber is certified and every
non-boundary point in the domain covered by some cell gets its exact `ValidAt2D` truth value. -/
def ValidMap2DCert.Certified (barriers : List BivZPoly) (projBarriers : List FmpzPoly)
    (prog : CReal → CReal → GExpr GTy.denote .set) (cert : ValidMap2DCert) : Prop :=
  cert.domULo < cert.domUHi ∧ cert.domVLo < cert.domVHi ∧
  ∀ f ∈ cert.fibers,
    cert.domULo ≤ f.uLo ∧ f.uHi ≤ cert.domUHi ∧
    f.Certified barriers projBarriers prog

/-- Flatten all 2D cells across all fibers of a `ValidMap2DCert`. -/
def ValidMap2DCert.allCells (cert : ValidMap2DCert) : List ValidMap2DCell :=
  cert.fibers.flatMap (·.cells)

end

end LeanQbe.T.Examples.BRep.Query.Ref
