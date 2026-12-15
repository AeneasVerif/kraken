/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.BRep.Ref.Set3

/-!
# Pure Mathematical Reference Model for 2D Line+Conic DCEL Arrangements over `Qqbar²`
  (`BRep/Ref/Dcel2D.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`) for verified 2D Line+Conic DCEL arrangements and total coplanar
Boolean cap-merging:
1. 2D point-set semantics (`Pt2`, `Set2`, `SetEq2`, `set2Op`, `orient2dReal`) and exact
   algebraic-real coordinate predicate (`IsAlgReal`, `IsQqbarPt2`).
2. Exact algebraic 2D Line & Conic (`Line2D`, `Conic2D`: $ax^2 + bxy + cy^2 + dx + ey + f = 0$,
   covering lines, circles, ellipses, parabolas, hyperbolas, stereographic arcs, and tilted-plane
   cylinder/cone/sphere cap cross-sections) plus explicit degree-$\le 4$ Sylvester resultant
   `conicResultantYPoly`.
3. Pure mathematical 2D DCEL arrangement (`Dcel2D`, vertices, twin half-edges, `next`/`prev` cycles,
   face-loop hierarchy with outer CCW + inner CW hole loops), planar Euler-Poincaré formula
   (`V - E + F = 1 + C`), exact real signed-area & Jordan winding classification (`signedArea2Real`,
   `loopWindingReal`, `inDcelFace`), and total coplanar Boolean overlay & cap-merge specification
   (`dcelBoolKeep`, `dcelOverlaySet2`, `dcelMergedSet2`, `dcelSeamSplice`).
4. Pure-GPR C0 LP64 certificate models (`Dcel2DHeModel`, `Dcel2DCycleModel`, `Dcel2DStarEntryModel`,
   `Dcel2DEulerModel`, `Dcel2DMergeEntryModel`) and exact validity predicates (`Dcel2DTwinsOk`,
   `Dcel2DCyclesOk`, `Dcel2DCyclicOrderOk`, `Dcel2DEulerOk`, `Dcel2DCoplanarMergeOk`,
   `Dcel2DAllOk`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. 2D Point-Set Semantics & `Qqbar²` Algebraic Coordinates -/

abbrev Pt2 : Type := CReal × CReal
abbrev Set2 : Type := Pt2 → Prop

/-- Extensional equality of 2D point sets over `CReal²`. -/
def SetEq2 (S T : Set2) : Prop :=
  ∀ p : Pt2, S p ↔ T p

/-- Exact 2D set-theoretic Boolean operation (`UNION`, `INTERSECTION`, `DIFFERENCE`). -/
def set2Op : BoolOp → Set2 → Set2 → Set2
  | .union, A, B => fun p => A p ∨ B p
  | .inter, A, B => fun p => A p ∧ B p
  | .diff,  A, B => fun p => A p ∧ ¬ B p

/-- Exact 2D signed orientation determinant `(b - a) × (c - a)` over `CReal`. -/
noncomputable def orient2dReal (a b c : Pt2) : CReal :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Exact squared Euclidean distance in `CReal²`. -/
noncomputable def distSq2 (a b : Pt2) : CReal :=
  (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2)

/-- Horner evaluation of an integer polynomial `p : FmpzPoly` at `x : CReal`. -/
noncomputable def evalZPolyCReal2 : FmpzPoly → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: cs, x => CReal.ofRat (c : Rat) + x * evalZPolyCReal2 cs x

/-- Real algebraic number witness (`x ∈ Qqbar ∩ ℝ`): root of a nonzero integer polynomial. -/
def IsAlgReal (x : CReal) : Prop :=
  ∃ p : FmpzPoly, p ≠ [] ∧ polyLastD p 0 ≠ 0 ∧ evalZPolyCReal2 p x = (0 : CReal)

/-- Exact `Qqbar²` 2D vertex coordinate predicate. -/
def IsQqbarPt2 (p : Pt2) : Prop :=
  IsAlgReal p.1 ∧ IsAlgReal p.2

/-! ## 2. Exact Algebraic 2D Lines, General Conics, & Sylvester Resultant -/

/-- Exact 2D line `a * x + b * y + c = 0` over `CReal`. -/
structure Line2D where
  a : CReal
  b : CReal
  c : CReal

noncomputable def Line2D.eval (L : Line2D) (p : Pt2) : CReal :=
  L.a * p.1 + L.b * p.2 + L.c

def Line2D.NonDeg (L : Line2D) : Prop :=
  L.a ≠ (0 : CReal) ∨ L.b ≠ (0 : CReal)

/-- Parametric 2D ray/line point `p0 + t * dir`. -/
noncomputable def lineParamPt (p0 dir : Pt2) (t : CReal) : Pt2 :=
  (p0.1 + t * dir.1, p0.2 + t * dir.2)

/-- General algebraic 2D conic `a*x² + b*x*y + c*y² + d*x + e*y + f = 0` over `CReal`.
Covers lines (`a=b=c=0`), circles, ellipses, parabolas, hyperbolas, stereographic arcs,
and arbitrary tilted-plane cross-sections of cylinders, cones, and spheres. -/
structure Conic2D where
  a : CReal
  b : CReal
  c : CReal
  d : CReal
  e : CReal
  f : CReal

noncomputable def Conic2D.eval (Q : Conic2D) (p : Pt2) : CReal :=
  Q.a * p.1 * p.1 + Q.b * p.1 * p.2 + Q.c * p.2 * p.2 +
  Q.d * p.1 + Q.e * p.2 + Q.f

/-- Conic discriminant `Δ_Q = b² - 4ac` (`< 0` ellipse/circle, `= 0` parabola, `> 0` hyperbola). -/
noncomputable def Conic2D.disc (Q : Conic2D) : CReal :=
  Q.b * Q.b - (4 : CReal) * Q.a * Q.c

/-- Homogeneous 3×3 symmetric conic matrix determinant `4acf + bde - ae² - cd² - b²f`
(scaled by `4`; nonzero iff conic is non-degenerate / irreducible). -/
noncomputable def Conic2D.det3 (Q : Conic2D) : CReal :=
  (4 : CReal) * Q.a * Q.c * Q.f + Q.b * Q.d * Q.e -
  Q.a * Q.e * Q.e - Q.c * Q.d * Q.d - Q.b * Q.b * Q.f

def Conic2D.IsQuadratic (Q : Conic2D) : Prop :=
  Q.a ≠ (0 : CReal) ∨ Q.b ≠ (0 : CReal) ∨ Q.c ≠ (0 : CReal)

/-- Embed a `Line2D` as a degree-1 `Conic2D`. -/
noncomputable def Conic2D.ofLine (L : Line2D) : Conic2D :=
  ⟨0, 0, 0, L.a, L.b, L.c⟩

/-- Exact circle `(x - cx)² + (y - cy)² - r² = 0`. -/
noncomputable def Conic2D.circle (cx cy r : CReal) : Conic2D :=
  ⟨1, 0, 1, -((2 : CReal) * cx), -((2 : CReal) * cy), cx * cx + cy * cy - r * r⟩

/-- Exact axis-aligned ellipse `ry²*(x - cx)² + rx²*(y - cy)² - rx²*ry² = 0`
(e.g., tilted-plane cross-section of a circular cylinder or cone!). -/
noncomputable def Conic2D.ellipse (cx cy rx ry : CReal) : Conic2D :=
  let rx2 := rx * rx
  let ry2 := ry * ry
  ⟨ry2, 0, rx2, -((2 : CReal) * ry2 * cx), -((2 : CReal) * rx2 * cy),
   ry2 * cx * cx + rx2 * cy * cy - rx2 * ry2⟩

/-- Exact parabola `y - k * x² = 0` (tilted-plane cone cross-section parallel to generator). -/
noncomputable def Conic2D.parabola (k : CReal) : Conic2D :=
  ⟨-k, 0, 0, 0, 1, 0⟩

/-- Exact hyperbola `rx²*(y - cy)² - ry²*(x - cx)² + rx²*ry² = 0` (steep cone cross-section). -/
noncomputable def Conic2D.hyperbola (cx cy rx ry : CReal) : Conic2D :=
  let rx2 := rx * rx
  let ry2 := ry * ry
  ⟨-ry2, 0, rx2, (2 : CReal) * ry2 * cx, -((2 : CReal) * rx2 * cy),
   rx2 * cy * cy - ry2 * cx * cx + rx2 * ry2⟩

/-- Exact stereographic rational parameterization of a circle `(cx, cy, r)` at parameter `t`:
`(cx + r*(1 - t²)/(1 + t²), cy + r*(2t)/(1 + t²))`. -/
noncomputable def stereoCirclePt (cx cy r t : CReal) : Pt2 :=
  let den := (1 : CReal) + t * t
  (cx + r * ((1 : CReal) - t * t) / den, cy + r * ((2 : CReal) * t) / den)

/-- Exact tilted-plane 2D cross-section conic obtained by restricting a 3D quadric
`qxx*X² + qyy*Y² + qzz*Z² + qxy*XY + qxz*XZ + qyz*YZ + qx*X + qy*Y + qz*Z + q0 = 0`
to an affine plane `P(u, v) = O + u*U + v*V`. -/
noncomputable def Conic2D.ofPlaneCylinder (r cosTilt : CReal) : Conic2D :=
  -- Right cylinder `X² + Y² = r²` sliced by plane `Z = tan(θ)*X`:
  -- in-plane orthonormal coordinates `(u, v)` satisfy `(cosTilt*u)² + v² = r²`.
  ⟨cosTilt * cosTilt, 0, 1, 0, 0, -(r * r)⟩

/-- Quadratic coefficients `(A, B, C)` of `Q(p0 + t * dir) = A*t² + B*t + C`. -/
noncomputable def lineConicQuadA (Q : Conic2D) (dir : Pt2) : CReal :=
  Q.a * dir.1 * dir.1 + Q.b * dir.1 * dir.2 + Q.c * dir.2 * dir.2

noncomputable def lineConicQuadB (Q : Conic2D) (p0 dir : Pt2) : CReal :=
  (2 : CReal) * Q.a * p0.1 * dir.1 + Q.b * (p0.1 * dir.2 + p0.2 * dir.1) +
  (2 : CReal) * Q.c * p0.2 * dir.2 + Q.d * dir.1 + Q.e * dir.2

noncomputable def lineConicQuadC (Q : Conic2D) (p0 : Pt2) : CReal :=
  Q.eval p0

/-- Exact discriminant `Δ = B² - 4AC` of line-conic intersection `Q(p0 + t*dir) = 0`. -/
noncomputable def lineConicDisc (Q : Conic2D) (p0 dir : Pt2) : CReal :=
  let A := lineConicQuadA Q dir
  let B := lineConicQuadB Q p0 dir
  let C := lineConicQuadC Q p0
  B * B - (4 : CReal) * A * C

/-- Univariate real polynomial operations (little-endian `List CReal`) for exact Sylvester
resultant construction in `x`. -/
noncomputable def evalRPoly : List CReal → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: cs, x => c + x * evalRPoly cs x

/-- Pairwise distinctness of a list `xs`. -/
def ListPairwiseNe {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ ListPairwiseNe xs

noncomputable def rPolyAdd : List CReal → List CReal → List CReal
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: rPolyAdd as bs

noncomputable def rPolyNeg (p : List CReal) : List CReal :=
  p.map (- ·)

noncomputable def rPolySub (a b : List CReal) : List CReal :=
  rPolyAdd a (rPolyNeg b)

noncomputable def rPolyScale (c : CReal) (p : List CReal) : List CReal :=
  p.map (c * ·)

noncomputable def rPolyMul : List CReal → List CReal → List CReal
  | [], _ => []
  | a :: as, b => rPolyAdd (rPolyScale a b) ((0 : CReal) :: rPolyMul as b)

/-- View conic `Q(x, y) = A*y² + B(x)*y + C(x)` as quadratic in `y` with `x`-polynomial coeffs. -/
noncomputable def conicYCoeffB (Q : Conic2D) : List CReal := [Q.e, Q.b]
noncomputable def conicYCoeffC (Q : Conic2D) : List CReal := [Q.f, Q.d, Q.a]

/-- Explicit 2×2-quadratic Bézout/Sylvester minor polynomials in `x` eliminating `y` from `Q1, Q2`:
`M_AC(x) = c1*C2(x) - c2*C1(x)`, `M_AB(x) = c1*B2(x) - c2*B1(x)`,
`M_BC(x) = B1(x)*C2(x) - B2(x)*C1(x)`. -/
noncomputable def conicMinorAC (Q1 Q2 : Conic2D) : List CReal :=
  rPolySub (rPolyScale Q1.c (conicYCoeffC Q2)) (rPolyScale Q2.c (conicYCoeffC Q1))

noncomputable def conicMinorAB (Q1 Q2 : Conic2D) : List CReal :=
  rPolySub (rPolyScale Q1.c (conicYCoeffB Q2)) (rPolyScale Q2.c (conicYCoeffB Q1))

noncomputable def conicMinorBC (Q1 Q2 : Conic2D) : List CReal :=
  rPolySub (rPolyMul (conicYCoeffB Q1) (conicYCoeffC Q2))
           (rPolyMul (conicYCoeffB Q2) (conicYCoeffC Q1))

/-- Exact `y`-eliminated Sylvester resultant `Res_y(Q1, Q2)(x) = M_AC(x)² - M_AB(x)*M_BC(x)`
(explicit length-5, degree-`≤ 4` polynomial in `x` over `CReal`!). -/
noncomputable def conicResultantYPoly (Q1 Q2 : Conic2D) : List CReal :=
  let mac := conicMinorAC Q1 Q2
  let mab := conicMinorAB Q1 Q2
  let mbc := conicMinorBC Q1 Q2
  rPolySub (rPolyMul mac mac) (rPolyMul mab mbc)

/-- Unified 2D algebraic curve (Line or Conic). -/
inductive Curve2D where
  | line (L : Line2D)
  | conic (Q : Conic2D)

noncomputable def Curve2D.eval : Curve2D → Pt2 → CReal
  | .line L, p => L.eval p
  | .conic Q, p => Q.eval p

noncomputable def Curve2D.toConic : Curve2D → Conic2D
  | .line L => Conic2D.ofLine L
  | .conic Q => Q

/-- Strictly increasing parameter subdivision breakpoints `t_0 < t_1 < ... < t_k`. -/
def StrictlySortedReal : List CReal → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySortedReal (b :: rest)

/-- Exact open sub-interval `(a, b)` between consecutive breakpoints of a subdivision. -/
def InSubdivOpenInterval (pts : List CReal) (i : Nat) (t : CReal) : Prop :=
  ∃ (hi : i + 1 < pts.length),
    pts[i]'(Nat.lt_of_succ_lt hi) < t ∧ t < pts[i + 1]'hi

/-! ## 3. Pure Mathematical 2D DCEL Arrangement, Euler Formula, Winding, & Overlay -/

/-- Pure mathematical DCEL half-edge connecting `vFrom -> vTo` along `curveId`. -/
structure Dcel2DHalfEdge where
  vFrom   : Nat
  vTo     : Nat
  twin    : Nat
  next    : Nat
  prev    : Nat
  face    : Nat
  curveId : Nat
  active  : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical DCEL face with outer CCW cycle, inner CW hole cycles, and overlay flags. -/
structure Dcel2DFace where
  outerCycle  : Nat
  holes       : List Nat
  isUnbounded : Bool
  inA         : Bool
  inB         : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical 2D Line+Conic DCEL arrangement over `CReal²`. -/
structure Dcel2D where
  verts       : List Pt2
  curves      : List Curve2D
  hes         : List Dcel2DHalfEdge
  faces       : List Dcel2DFace
  nComponents : Nat

/-- Planar Euler-Poincaré formula `V - E + F = 1 + C` over `Int` (for `2*E = nHe`). -/
def planarEulerHolds (V E F C : Nat) : Prop :=
  (V : Int) - (E : Int) + (F : Int) = 1 + (C : Int)

/-- Planar DCEL cycle-count identity `nCycles = (F - 1) + C`. -/
def planarCycleCountHolds (nCycles F C : Nat) : Prop :=
  1 ≤ F ∧ nCycles = (F - 1) + C

/-- Exact real twice-signed shoelace area `∑ (x_i y_{i+1} - x_{i+1} y_i)` of a closed 2D loop. -/
noncomputable def signedArea2RealAux (pts : List Pt2) : Nat → CReal
  | 0 => (0 : CReal)
  | n + 1 =>
    let p := pts.getD n (0, 0)
    let q := pts.getD (if n + 1 < pts.length then n + 1 else 0) (0, 0)
    signedArea2RealAux pts n + (p.1 * q.2 - q.1 * p.2)

noncomputable def signedArea2Real (pts : List Pt2) : CReal :=
  signedArea2RealAux pts pts.length

/-- Exact Dan Sunday winding-number step of directed edge `a -> b` around `p` over `CReal`. -/
noncomputable def windingStepReal (p a b : Pt2) : Int :=
  open Classical in
  let o := orient2dReal a b p
  if a.2 ≤ p.2 then
    if p.2 < b.2 ∧ (0 : CReal) < o then 1 else 0
  else
    if b.2 ≤ p.2 ∧ o < (0 : CReal) then -1 else 0

/-- Exact Jordan winding number of a closed 2D polygon loop around `p` over `CReal`. -/
noncomputable def loopWindingRealAux (p : Pt2) (pts : List Pt2) : Nat → Int
  | 0 => 0
  | n + 1 =>
    let a := pts.getD n (0, 0)
    let b := pts.getD (if n + 1 < pts.length then n + 1 else 0) (0, 0)
    loopWindingRealAux p pts n + windingStepReal p a b

noncomputable def loopWindingReal (p : Pt2) (pts : List Pt2) : Int :=
  if pts.length < 2 then 0 else loopWindingRealAux p pts pts.length

/-- Exact Jordan point-in-face membership: `p` winds `+1` around the outer CCW loop and `0`
around every inner CW hole loop. -/
noncomputable def inDcelFace (p : Pt2) (outerPts : List Pt2) (holePts : List (List Pt2)) : Prop :=
  loopWindingReal p outerPts = 1 ∧
  ∀ h ∈ holePts, loopWindingReal p h = 0

/-- Coplanar Boolean survival truth table for overlay faces (`UNION`, `INTERSECTION`, `DIFF`). -/
def dcelBoolKeep : BoolOp → Bool → Bool → Bool
  | .union, inA, inB => inA || inB
  | .inter, inA, inB => inA && inB
  | .diff,  inA, inB => inA && !inB

/-- Convert numeric C0 Boolean op tag (`0=UNION, 1=INTER, 2=DIFF`) to `BoolOp`. -/
def boolOpOfNat (op : Nat) : BoolOp :=
  match op with
  | 0 => .union
  | 1 => .inter
  | _ => .diff

/-- 2D point-set denotation of a Boolean overlay over a face-partitioned arrangement. -/
def dcelOverlaySet2 (op : BoolOp) (faces : List Dcel2DFace) (faceRegion : Nat → Set2) : Set2 :=
  fun p => ∃ (f : Nat) (hf : f < faces.length),
    dcelBoolKeep op (faces[f]'hf).inA (faces[f]'hf).inB = true ∧ faceRegion f p

/-- 2D point-set denotation of one merged coplanar face group `targetId`. -/
def dcelMergedGroupSet2 (faces : List Dcel2DFace) (mergedId : Nat → Nat)
    (faceRegion : Nat → Set2) (targetId : Nat) : Set2 :=
  fun p => ∃ (f : Nat), f < faces.length ∧
    mergedId f = targetId ∧ faceRegion f p

/-- Total 2D point-set denotation after coplanar cap-merging (union of surviving merged groups). -/
def dcelMergedSet2 (op : BoolOp) (faces : List Dcel2DFace) (mergedId : Nat → Nat)
    (faceRegion : Nat → Set2) : Set2 :=
  fun p => ∃ (target : Nat) (ht : target < faces.length),
    dcelBoolKeep op (faces[target]'ht).inA (faces[target]'ht).inB = true ∧
    dcelMergedGroupSet2 faces mergedId faceRegion target p

/-- Combinatorial DCEL splice removing a shared interior twin seam `(e, tw)` during coplanar
cap-merging: rewires `prev e -> next tw` and `prev tw -> next e`, deactivates `(e, tw)`, and
merges `face tw` into `face e`. -/
def dcelSeamSpliceHe (hes : List Dcel2DHalfEdge) (e tw fKeep fDrop : Nat)
    (idx : Nat) (h : Dcel2DHalfEdge) : Dcel2DHalfEdge :=
  let d : Dcel2DHalfEdge := default
  let he := hes.getD e d
  let htw := hes.getD tw d
  if idx = e ∨ idx = tw then
    { h with active := false }
  else
    let newNext :=
      if idx = he.prev then htw.next
      else if idx = htw.prev then he.next
      else h.next
    let newPrev :=
      if idx = htw.next then he.prev
      else if idx = he.next then htw.prev
      else h.prev
    let newFace := if h.face = fDrop then fKeep else h.face
    { h with next := newNext, prev := newPrev, face := newFace }

def dcelSeamSplice (hes : List Dcel2DHalfEdge) (e tw fKeep fDrop : Nat) :
    List Dcel2DHalfEdge :=
  (List.range hes.length).map fun idx =>
    dcelSeamSpliceHe hes e tw fKeep fDrop idx (hes.getD idx default)

/-- Signed 1-chain boundary flux of a half-edge on directed vertex pair `(a, b)`. -/
def dcelBoundaryFlux (vFrom vTo a b : Nat) : Int :=
  (if vFrom == a && vTo == b then (1 : Int) else 0) -
  (if vFrom == b && vTo == a then (1 : Int) else 0)

/-! ## 4. Pure-GPR C0 LP64 Certificate Models & Predicates (`Dcel2DCert`) -/

def dcel2dMaxCount : Nat := 0x0FFFFFFF
def dcel2dTangentBound : Int := 1048576

def dcel2dHeActiveFlag : BitVec 32 := 1#32
def dcel2dHeConicFlag : BitVec 32 := 2#32
def dcel2dHeOuterFlag : BitVec 32 := 4#32
def dcel2dHeMergedSeamFlag : BitVec 32 := 8#32

def dcel2dCycHasConicFlag : BitVec 32 := 1#32
def dcel2dCycUnboundedFlag : BitVec 32 := 2#32

/-- Pure model of 32-byte LP64 `BrepDcel2DHe`. -/
structure Dcel2DHeModel where
  vFrom   : Nat
  vTo     : Nat
  twin    : Nat
  next    : Nat
  prev    : Nat
  faceId  : Nat
  curveId : Nat
  flags   : BitVec 32
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of 32-byte LP64 `BrepDcel2DCycle`.
`enclosedFace` is own `faceId` for CCW outer / unbounded cycles, and the adjacent enclosed
`faceId` across the hole boundary (matching `hes[hes[repHe].twin].faceId`) for CW hole cycles. -/
structure Dcel2DCycleModel where
  faceId       : Nat
  repHe        : Nat
  cycleLen     : Nat
  orient       : Nat
  enclosedFace : Nat
  flags        : BitVec 32
  heOffset     : Nat
  compId       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of 64-byte LP64 `BrepDcel2DStarEntry`. -/
structure Dcel2DStarEntryModel where
  vertId    : Nat
  heId      : Nat
  starFirst : Nat
  starDeg   : Nat
  tx        : Int
  ty        : Int
  kappa     : Int
  pad       : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of 64-byte LP64 `BrepDcel2DEuler`. -/
structure Dcel2DEulerModel where
  nVerts      : Nat
  nHe         : Nat
  nFaces      : Nat
  nCycles     : Nat
  nComponents : Nat
  pad0        : Nat
  pad1        : Nat
  pad2        : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of 32-byte LP64 `BrepDcel2DMergeEntry`. -/
structure Dcel2DMergeEntryModel where
  faceId       : Nat
  inA          : Nat
  inB          : Nat
  kept         : Nat
  mergedFaceId : Nat
  isUnbounded  : Nat
  surfId       : Nat
  orientBit    : Nat
  deriving DecidableEq, Repr, Inhabited

def dcel2dTangentBounded (tx ty kappa : Int) : Prop :=
  -dcel2dTangentBound ≤ tx ∧ tx ≤ dcel2dTangentBound ∧
  -dcel2dTangentBound ≤ ty ∧ ty ≤ dcel2dTangentBound ∧
  (tx ≠ 0 ∨ ty ≠ 0) ∧
  -dcel2dTangentBound ≤ kappa ∧ kappa ≤ dcel2dTangentBound

/-- Half-plane rank (`0` for angle in `[0, π)`, `1` for angle in `[π, 2π)`). -/
def dcel2dHalfPlane (tx ty : Int) : Nat :=
  if 0 < ty ∨ (ty = 0 ∧ 0 < tx) then 0 else 1

/-- Exact strict CCW cyclic angle comparator with curvature tie-breaker for tangent conics. -/
def dcel2dAngleLt (a b : Dcel2DStarEntryModel) : Prop :=
  let ha := dcel2dHalfPlane a.tx a.ty
  let hb := dcel2dHalfPlane b.tx b.ty
  ha < hb ∨
  (ha = hb ∧
    (0 < a.tx * b.ty - a.ty * b.tx ∨
     (a.tx * b.ty - a.ty * b.tx = 0 ∧ a.kappa < b.kappa)))

/-- Helper: `step`-fold application of `hes[cur].next`. -/
def dcel2dNextIter (hes : List Dcel2DHeModel) : Nat → Nat → Nat
  | 0, cur => cur
  | k + 1, cur => dcel2dNextIter hes k (hes.getD cur default).next

/-- Helper: true iff at least one half-edge in the first `k` steps from `start` is a conic arc. -/
def dcel2dCycleHasConic (hes : List Dcel2DHeModel) : Nat → Nat → Prop
  | 0, _ => False
  | k + 1, cur =>
    ((hes.getD cur default).flags &&& dcel2dHeConicFlag) ≠ 0#32 ∨
    dcel2dCycleHasConic hes k (hes.getD cur default).next

/-- Exact 1-cycle walk validity certified by `brep_dcel2d_check_one_cycle`:
walks `cyc.cycleLen` steps from `cyc.repHe` along `next`, checking in-bounds, `faceId` constancy,
strict canonical minimality (`cur > repHe` for steps `1 .. len-1`), `HE_OUTER_CYCLE` parity
matching `cyc.orient = 1`, exact closure at step `len`, conic-arc witness whenever `cycleLen = 2`,
and exact `CYC_HAS_CONIC` flag consistency. -/
def Dcel2DOneCycleOk (hes : List Dcel2DHeModel) (cyc : Dcel2DCycleModel) : Prop :=
  cyc.repHe < hes.length ∧
  2 ≤ cyc.cycleLen ∧ cyc.cycleLen ≤ hes.length ∧
  cyc.orient ≤ 1 ∧
  (∀ s : Nat, s < cyc.cycleLen →
    let cur := dcel2dNextIter hes s cyc.repHe
    cur < hes.length ∧
    (hes.getD cur default).faceId = cyc.faceId ∧
    (0 < s → cyc.repHe < cur) ∧
    (((hes.getD cur default).flags &&& dcel2dHeOuterFlag) ≠ 0#32 ↔ cyc.orient = 1) ∧
    (hes.getD cur default).next < hes.length) ∧
  dcel2dNextIter hes cyc.cycleLen cyc.repHe = cyc.repHe ∧
  (cyc.cycleLen = 2 → dcel2dCycleHasConic hes cyc.cycleLen cyc.repHe) ∧
  ((cyc.flags &&& dcel2dCycHasConicFlag) ≠ 0#32 ↔
    dcel2dCycleHasConic hes cyc.cycleLen cyc.repHe)

/-- Exact twin-involution & `next`/`prev` bijection predicate (`brep_dcel2d_check_twins`). -/
def Dcel2DTwinsOk (hes : List Dcel2DHeModel) (nVerts nFaces : Nat) : Prop :=
  0 < hes.length ∧ hes.length ≤ dcel2dMaxCount ∧ hes.length % 2 = 0 ∧
  0 < nVerts ∧ nVerts ≤ dcel2dMaxCount ∧
  0 < nFaces ∧ nFaces ≤ dcel2dMaxCount ∧
  ∀ (e : Nat) (he : e < hes.length),
    let h := hes[e]'he
    h.vFrom < nVerts ∧ h.vTo < nVerts ∧ h.vFrom ≠ h.vTo ∧ h.faceId < nFaces ∧
    (h.flags &&& dcel2dHeActiveFlag) ≠ 0#32 ∧
    ∃ (htw : h.twin < hes.length) (hnx : h.next < hes.length) (hpr : h.prev < hes.length),
      let tw := hes[h.twin]'htw
      let nx := hes[h.next]'hnx
      let pr := hes[h.prev]'hpr
      h.twin ≠ e ∧ tw.twin = e ∧ tw.vFrom = h.vTo ∧ tw.vTo = h.vFrom ∧
      tw.curveId = h.curveId ∧
      (tw.flags &&& 11#32) = (h.flags &&& 11#32) ∧
      h.next ≠ e ∧ h.prev ≠ e ∧ nx.prev = e ∧ pr.next = e ∧
      nx.vFrom = h.vTo ∧ nx.faceId = h.faceId ∧ pr.faceId = h.faceId

/-- Sum of `cycleLen` over a list of `Dcel2DCycleModel`. -/
def dcel2dCycleLenSum (cycles : List Dcel2DCycleModel) : Nat :=
  cycles.foldl (fun acc c => acc + c.cycleLen) 0

/-- Exact cycle-partition & hole-nesting validity certified by `brep_dcel2d_check_cycles`. -/
def Dcel2DCyclesOk (hes : List Dcel2DHeModel) (cycles : List Dcel2DCycleModel)
    (nFaces nComp : Nat) : Prop :=
  0 < hes.length ∧ hes.length ≤ dcel2dMaxCount ∧
  0 < cycles.length ∧ cycles.length ≤ dcel2dMaxCount ∧
  0 < nFaces ∧ nFaces ≤ dcel2dMaxCount ∧
  0 < nComp ∧ nComp ≤ dcel2dMaxCount ∧
  dcel2dCycleLenSum cycles = hes.length ∧
  (∀ (c : Nat) (hc : c < cycles.length),
    let cyc := cycles[c]'hc
    cyc.faceId < nFaces ∧
    cyc.compId < nComp ∧
    cyc.heOffset = dcel2dCycleLenSum (cycles.take c) ∧
    (cyc.orient = 1 ∧ cyc.enclosedFace = cyc.faceId ∧
      (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∨
     cyc.orient = 0 ∧ cyc.enclosedFace < nFaces ∧
      ((cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 ∧ cyc.enclosedFace = cyc.faceId ∨
       (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 ∧ cyc.enclosedFace ≠ cyc.faceId ∧
         ∃ (hrep : cyc.repHe < hes.length) (htw : (hes[cyc.repHe]'hrep).twin < hes.length),
           (hes[(hes[cyc.repHe]'hrep).twin]'htw).faceId = cyc.enclosedFace)) ∧
    Dcel2DOneCycleOk hes cyc) ∧
  (∀ (c : Nat) (hc : c + 1 < cycles.length),
    (cycles[c]'(Nat.lt_of_succ_lt hc)).repHe < (cycles[c + 1]'hc).repHe)

/-- Exact single-vertex CCW star slice validity (`brep_dcel2d_check_vertex_star`). -/
def Dcel2DVertexStarOk (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (pos deg v : Nat) : Prop :=
  0 < deg ∧ pos + deg ≤ stars.length ∧
  ∀ (k : Nat), k < deg →
    let st := stars.getD (pos + k) default
    st.vertId = v ∧ st.starFirst = pos ∧ st.starDeg = deg ∧
    dcel2dTangentBounded st.tx st.ty st.kappa ∧
    st.heId < hes.length ∧
    (hes.getD st.heId default).vFrom = v ∧
    (0 < k →
      let st0 := stars.getD pos default
      let stPrev := stars.getD (pos + k - 1) default
      st.heId ≠ st0.heId ∧ dcel2dAngleLt stPrev st) ∧
    let nxtIdx := if k + 1 < deg then pos + k + 1 else pos
    let nxtHe := (stars.getD nxtIdx default).heId
    nxtHe < hes.length ∧
    (hes.getD st.heId default).prev = (hes.getD nxtHe default).twin

/-- Exact vertex-star partition covering vertices `0 .. nVerts - 1` and all `nHe` half-edges. -/
def Dcel2DStarPartitionFrom (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (nVerts : Nat) : Nat → Nat → Nat → Prop
  | 0, pos, v => pos = stars.length ∧ v = nVerts
  | fuel + 1, pos, v =>
    if hpos : pos < stars.length then
      v < nVerts ∧
      let deg := (stars[pos]'hpos).starDeg
      Dcel2DVertexStarOk hes stars pos deg v ∧
      Dcel2DStarPartitionFrom hes stars nVerts fuel (pos + deg) (v + 1)
    else pos = stars.length ∧ v = nVerts

/-- Full cyclic-order validity certified by `brep_dcel2d_check_cyclic_order`. -/
def Dcel2DCyclicOrderOk (hes : List Dcel2DHeModel) (stars : List Dcel2DStarEntryModel)
    (nVerts : Nat) : Prop :=
  0 < hes.length ∧ hes.length ≤ dcel2dMaxCount ∧
  stars.length = hes.length ∧
  0 < nVerts ∧ nVerts ≤ dcel2dMaxCount ∧
  Dcel2DStarPartitionFrom hes stars nVerts hes.length 0 0

/-- Count of cycles with `orient = targetOrient`. -/
def dcel2dCountOrient (cycles : List Dcel2DCycleModel) (targetOrient : Nat) : Nat :=
  (cycles.filter fun c => c.orient == targetOrient).length

/-- Full planar Euler-Poincaré & component-cycle validity (`brep_dcel2d_check_euler_components`). -/
def Dcel2DEulerOk (eu : Dcel2DEulerModel) (cycles : List Dcel2DCycleModel) : Prop :=
  0 < eu.nVerts ∧ eu.nVerts ≤ dcel2dMaxCount ∧
  0 < eu.nHe ∧ eu.nHe ≤ dcel2dMaxCount ∧ eu.nHe % 2 = 0 ∧
  0 < eu.nFaces ∧ eu.nFaces ≤ dcel2dMaxCount ∧
  0 < eu.nComponents ∧ eu.nComponents ≤ eu.nVerts ∧
  cycles.length = eu.nCycles ∧
  eu.nVerts + eu.nFaces = 1 + eu.nComponents + eu.nHe / 2 ∧
  eu.nCycles = (eu.nFaces - 1) + eu.nComponents ∧
  (∀ (c : Nat) (hc : c < cycles.length),
    (cycles[c]'hc).faceId < eu.nFaces ∧
    (cycles[c]'hc).compId < eu.nComponents ∧
    (cycles[c]'hc).orient ≤ 1) ∧
  dcel2dCountOrient cycles 1 = eu.nFaces - 1 ∧
  dcel2dCountOrient cycles 0 = eu.nComponents

/-- Expected Boolean survival bit `{0, 1}` matching `dcelBoolKeep (boolOpOfNat op)`. -/
def dcel2dExpectedKeep (op inA inB : Nat) : Nat :=
  (dcelBoolKeep (boolOpOfNat op) (inA == 1) (inB == 1)).toNat

/-- Count of unbounded faces (`isUnbounded = 1`). -/
def dcel2dCountUnbounded (faces : List Dcel2DMergeEntryModel) : Nat :=
  (faces.filter fun f => f.isUnbounded == 1).length

/-- Full coplanar Boolean overlay & seam-cancellation validity (`check_coplanar_merge`). -/
def Dcel2DCoplanarMergeOk (faces : List Dcel2DMergeEntryModel) (hes : List Dcel2DHeModel)
    (op : Nat) : Prop :=
  op ≤ 2 ∧
  0 < faces.length ∧ faces.length ≤ dcel2dMaxCount ∧
  0 < hes.length ∧ hes.length ≤ dcel2dMaxCount ∧
  (∃ h0 : 0 < faces.length,
    let f0 := faces[0]'h0
    f0.orientBit ≤ 1 ∧
    ∀ (f : Nat) (hf : f < faces.length),
      let fe := faces[f]'hf
      fe.faceId = f ∧
      fe.surfId = f0.surfId ∧
      fe.orientBit = f0.orientBit ∧
      fe.inA ≤ 1 ∧ fe.inB ≤ 1 ∧ fe.kept ≤ 1 ∧ fe.isUnbounded ≤ 1 ∧
      fe.mergedFaceId < faces.length ∧
      (fe.isUnbounded = 1 → fe.inA = 0 ∧ fe.inB = 0 ∧ fe.kept = 0) ∧
      fe.kept = dcel2dExpectedKeep op fe.inA fe.inB ∧
      (fe.kept = 0 → fe.mergedFaceId = f) ∧
      (fe.kept = 1 →
        ∃ (hm : fe.mergedFaceId < faces.length),
          (faces[fe.mergedFaceId]'hm).kept = 1 ∧
          (faces[fe.mergedFaceId]'hm).mergedFaceId = fe.mergedFaceId)) ∧
  dcel2dCountUnbounded faces = 1 ∧
  ∀ (e : Nat) (he : e < hes.length),
    let h := hes[e]'he
    ∃ (htw : h.twin < hes.length) (hfa : h.faceId < faces.length)
      (hfb : (hes[h.twin]'htw).faceId < faces.length),
      let tw := hes[h.twin]'htw
      let fa := faces[h.faceId]'hfa
      let fb := faces[tw.faceId]'hfb
      let seam := (h.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32
      let twSeam := (tw.flags &&& dcel2dHeMergedSeamFlag) ≠ 0#32
      (seam ↔ twSeam) ∧
      (seam ↔ h.faceId ≠ tw.faceId ∧ fa.kept = 1 ∧ fb.kept = 1 ∧
        fa.mergedFaceId = fb.mergedFaceId)

/-- Count of cycles marked `BREP_DCEL2D_CYC_UNBOUNDED`. -/
def dcel2dCountUnbCycles (cycles : List Dcel2DCycleModel) : Nat :=
  (cycles.filter fun c => (c.flags &&& dcel2dCycUnboundedFlag) != 0#32).length

/-- Cross-table linkage between `cycles[]` and `faces[]` (`brep_dcel2d_check_face_cycles`):
binds `faces[cyc.faceId].isUnbounded` to `cyc.orient` / `CYC_UNBOUNDED` and enforces strictly
increasing `faceId` across all `n_faces - 1` CCW outer cycles (proving an exact 1-to-1 bijection
between bounded faces and CCW outer cycles, eliminating phantom faces and orientation swaps). -/
def Dcel2DFaceCyclesOk (cycles : List Dcel2DCycleModel)
    (faces : List Dcel2DMergeEntryModel) : Prop :=
  0 < cycles.length ∧ cycles.length ≤ dcel2dMaxCount ∧
  0 < faces.length ∧ faces.length ≤ dcel2dMaxCount ∧
  (∀ (c : Nat) (hc : c < cycles.length),
    let cyc := cycles[c]'hc
    ∃ (hf : cyc.faceId < faces.length),
      let fUnb := (faces[cyc.faceId]'hf).isUnbounded
      cyc.orient ≤ 1 ∧ fUnb ≤ 1 ∧
      (cyc.orient = 1 →
        fUnb = 0 ∧ (cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32) ∧
      (cyc.orient = 0 →
        ((cyc.flags &&& dcel2dCycUnboundedFlag) ≠ 0#32 → fUnb = 1) ∧
        ((cyc.flags &&& dcel2dCycUnboundedFlag) = 0#32 → fUnb = 0))) ∧
  (∀ (c1 c2 : Nat) (h1 : c1 < cycles.length) (h2 : c2 < cycles.length),
    c1 < c2 → (cycles[c1]'h1).orient = 1 → (cycles[c2]'h2).orient = 1 →
    (cycles[c1]'h1).faceId < (cycles[c2]'h2).faceId) ∧
  dcel2dCountOrient cycles 1 + 1 = faces.length ∧
  0 < dcel2dCountUnbCycles cycles

/-- Composite end-to-end 2D Line+Conic DCEL & coplanar cap-merge certificate predicate
(`brep_dcel2d_check_all`). -/
def Dcel2DAllOk (eu : Dcel2DEulerModel) (hes : List Dcel2DHeModel)
    (cycles : List Dcel2DCycleModel) (stars : List Dcel2DStarEntryModel)
    (faces : List Dcel2DMergeEntryModel) (op : Nat) : Prop :=
  Dcel2DEulerOk eu cycles ∧
  hes.length = eu.nHe ∧
  stars.length = eu.nHe ∧
  faces.length = eu.nFaces ∧
  Dcel2DTwinsOk hes eu.nVerts eu.nFaces ∧
  Dcel2DCyclesOk hes cycles eu.nFaces eu.nComponents ∧
  Dcel2DCyclicOrderOk hes stars eu.nVerts ∧
  Dcel2DCoplanarMergeOk faces hes op ∧
  Dcel2DFaceCyclesOk cycles faces

end

end LeanQbe.T.Examples.BRep.Ref
