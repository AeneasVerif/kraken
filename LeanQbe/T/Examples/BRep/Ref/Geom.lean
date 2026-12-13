/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.BRep.Ref.Set3

/-!
# Pure B-Rep Geometry, Two-Layer Sheet Topology, & `Represents B S` (`BRep/Ref/Geom.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems, `0` C0/Spec/Proof imports)
for the CAS-Coordinator-signed-off `Set3` + `Represents B S` specification:
* Positive-weight rational Bézier patches (`RatBezierPatchRef`, `evalPatch`)
* Exact single real primitive number field `NumFieldRef` = `ℚ(θ)`
* Exact implicit surfaces (`SurfRef`) with algebraic patch-implicit compatibility
* Two-layer pseudo-manifold sheet complex (`BRepRef`, `WatertightSheets`)
* Moment-curve signed ray winding `SignedWinding` and `Represents B S` (with universal
  generic-ray soundness + existence).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Exact Single Real Primitive Number Field `ℚ(θ)` -/

/-- Canonical single real primitive number field `ℚ(θ)` defined by monic irreducible `minPoly`
and its distinguished real root `theta : CReal`. For pure `ℚ` (`deg = 1`), `theta = 0` and
`minPoly = [0, 1]`. -/
structure NumFieldRef where
  minPoly : List Rat
  theta   : CReal

/-- Evaluate a polynomial `a(z) ∈ ℚ[z]` at `x : CReal` via Horner's rule. -/
def evalRatPolyCReal : List Rat → CReal → CReal
  | [], _ => (0 : CReal)
  | c :: cs, x => CReal.ofRat c + x * evalRatPolyCReal cs x

def evalNumFieldElem (F : NumFieldRef) (coeffs : List Rat) : CReal :=
  evalRatPolyCReal coeffs F.theta

/-! ## 2. Exact Positive-Weight Rational Bézier Patches -/

/-- Binomial coefficient `choose n k` for `0 ≤ k ≤ n`. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- `CReal` natural power. -/
def cPow (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * cPow x n

/-- Bernstein basis polynomial `B_{i,n}(t) = C(n, i) * t^i * (1 - t)^(n - i)`. -/
def bernstein (n i : Nat) (t : CReal) : CReal :=
  CReal.ofRat (Int.ofNat (binomNat n i)) * cPow t i * cPow ((1 : CReal) - t) (n - i)

/-- Weighted 3D control point `(P_x, P_y, P_z, W)` over `CReal` (with `W > 0`). -/
structure CtrlPt4 where
  x : CReal
  y : CReal
  z : CReal
  w : CReal

/-- Tensor-product rational Bézier patch of bidegree `(degU, degV)` on `[0, 1]²`. -/
structure RatBezierPatch where
  degU : Nat
  degV : Nat
  ctrl : Nat → Nat → CtrlPt4

def RatBezierPatch.PosWeights (P : RatBezierPatch) : Prop :=
  ∀ i j, i ≤ P.degU → j ≤ P.degV → (0 : CReal) < (P.ctrl i j).w

/-- Finite sum `∑_{i=0}^{n} f i` in `CReal`. -/
def sumUpTo (f : Nat → CReal) : Nat → CReal
  | 0 => f 0
  | n + 1 => sumUpTo f n + f (n + 1)

def RatBezierPatch.evalDen (P : RatBezierPatch) (u v : CReal) : CReal :=
  sumUpTo (fun i =>
    sumUpTo (fun j =>
      bernstein P.degU i u * bernstein P.degV j v * (P.ctrl i j).w) P.degV) P.degU

def RatBezierPatch.evalNumX (P : RatBezierPatch) (u v : CReal) : CReal :=
  sumUpTo (fun i =>
    sumUpTo (fun j =>
      bernstein P.degU i u * bernstein P.degV j v * (P.ctrl i j).w * (P.ctrl i j).x) P.degV) P.degU

def RatBezierPatch.evalNumY (P : RatBezierPatch) (u v : CReal) : CReal :=
  sumUpTo (fun i =>
    sumUpTo (fun j =>
      bernstein P.degU i u * bernstein P.degV j v * (P.ctrl i j).w * (P.ctrl i j).y) P.degV) P.degU

def RatBezierPatch.evalNumZ (P : RatBezierPatch) (u v : CReal) : CReal :=
  sumUpTo (fun i =>
    sumUpTo (fun j =>
      bernstein P.degU i u * bernstein P.degV j v * (P.ctrl i j).w * (P.ctrl i j).z) P.degV) P.degU

/-- Exact evaluation `S(u, v) ∈ CReal³` of a rational Bézier patch. -/
noncomputable def RatBezierPatch.eval (P : RatBezierPatch) (u v : CReal) : Pt3 :=
  let d := P.evalDen u v
  (P.evalNumX u v / d, P.evalNumY u v / d, P.evalNumZ u v / d)

/-- All control points of `P` lie inside rational outer box `box`. -/
def RatBezierPatch.CtrlInBox (P : RatBezierPatch) (box : Box3Rat) : Prop :=
  ∀ i j, i ≤ P.degU → j ≤ P.degV →
    let c := P.ctrl i j
    InBox3 (c.x, c.y, c.z) box

/-- Pure-`ℚ` stereographic `(1, 1, 2)` 90° circular arc in the XY plane:
`(X, Y, W) = (1 - t², 2t, 1 + t²)` on `t ∈ [0, 1]` (zero `√2`!). -/
def stereoArc90Ctrl (r : CReal) (i : Nat) : CtrlPt4 :=
  match i with
  | 0 => { x := r, y := 0, z := 0, w := 1 }
  | 1 => { x := r, y := r, z := 0, w := 1 }
  | _ => { x := 0, y := r, z := 0, w := 2 }

/-! ## 3. Exact Surfaces, Two-Layer Pseudo-Manifold Sheets, & `Represents B S` -/

/-- Exact trimmed face model: supporting surface zero-set + rational chart + UV membership. -/
structure TrimmedFaceRef where
  patch     : RatBezierPatch
  implEval  : Pt3 → CReal
  inUvDom   : CReal → CReal → Prop
  outNormal : Pt3 → Pt3

def TrimmedFaceRef.PointSet (f : TrimmedFaceRef) : Set3 :=
  fun p => ∃ u v : CReal, (0 : CReal) ≤ u ∧ u ≤ 1 ∧ (0 : CReal) ≤ v ∧ v ≤ 1 ∧
    f.inUvDom u v ∧ f.patch.eval u v = p

/-- Half-edge in a strict combinatorial 2-manifold sheet
(with optional `radialNext` for knife edges). -/
structure HalfEdgeRef where
  srcVert    : Nat    -- TopoVert index in sheet
  dstVert    : Nat    -- TopoVert index in sheet
  geomVertS  : Nat    -- Global GeomVert index
  geomVertD  : Nat    -- Global GeomVert index
  topoEdge   : Nat    -- Strict degree-2 TopoEdge index
  geomCurve  : Nat    -- Global GeomCurve index (shared across knife-edge sheets)
  faceIdx    : Nat
  twin       : Nat    -- Opposite half-edge on same TopoEdge
  next       : Nat    -- Next half-edge in UV loop
  prev       : Nat    -- Prev half-edge in UV loop
  isPoleEdge : Bool   -- True for UV_POLE_EDGE (collapses to 0D GeomVert in 3D)
  deriving DecidableEq, Repr

/-- One connected orientable manifold sheet of a B-Rep solid. -/
structure SheetRef where
  numTopoVerts : Nat
  numTopoEdges : Nat
  numInnerRings : Nat
  halfEdges    : List HalfEdgeRef
  faces        : List TrimmedFaceRef

/-- Full two-layer pseudo-manifold B-Rep complex. -/
structure BRepRef where
  geomVerts : List Pt3
  sheets    : List SheetRef

/-- Combinatorial Euler characteristic of a single manifold sheet. -/
def SheetRef.eulerChar (s : SheetRef) : Int :=
  Int.ofNat s.numTopoVerts - Int.ofNat s.numTopoEdges +
    Int.ofNat s.faces.length - Int.ofNat s.numInnerRings

/-- Strict 2-manifold pairing, per-edge degree-2 uniqueness, cycle/index/geomVert/pole soundness,
bounded `n_he ≤ 0x1FFFFFFF`, non-pole count linkage, & even Euler–Poincaré per sheet (holds
unconditionally on pinch vertices and knife edges!). -/
def SheetRef.IsWatertight (s : SheetRef) : Prop :=
  let n := s.halfEdges.length
  let d : HalfEdgeRef := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩
  0 < n ∧ n ≤ 0x1FFFFFFF ∧ 0 < s.numTopoVerts ∧ 0 < s.numTopoEdges ∧ 0 < s.faces.length ∧
  (s.halfEdges.filter fun h => !h.isPoleEdge).length = 2 * s.numTopoEdges ∧
  (∀ i : Nat, i < n →
    let h := s.halfEdges.getD i d
    h.srcVert < s.numTopoVerts ∧ h.dstVert < s.numTopoVerts ∧
    h.topoEdge < s.numTopoEdges ∧ h.faceIdx < s.faces.length ∧
    h.next < n ∧ h.prev < n ∧ h.next ≠ i ∧ h.prev ≠ i ∧
    let hn := s.halfEdges.getD h.next d
    let hp := s.halfEdges.getD h.prev d
    hn.prev = i ∧ hp.next = i ∧
    hn.srcVert = h.dstVert ∧ hn.geomVertS = h.geomVertD ∧ hn.faceIdx = h.faceIdx ∧
    (h.isPoleEdge = true → h.geomVertS = h.geomVertD) ∧
    (h.isPoleEdge = false →
      h.twin < n ∧ h.twin ≠ i ∧
      let tw := s.halfEdges.getD h.twin d
      tw.isPoleEdge = false ∧
      tw.twin = i ∧ tw.srcVert = h.dstVert ∧ tw.dstVert = h.srcVert ∧
      tw.geomVertS = h.geomVertD ∧ tw.geomVertD = h.geomVertS ∧
      tw.topoEdge = h.topoEdge ∧ tw.geomCurve = h.geomCurve ∧
      (∀ j : Nat, j < n → j ≠ i → j ≠ h.twin →
        let hj := s.halfEdges.getD j d
        hj.isPoleEdge = false → hj.topoEdge ≠ h.topoEdge))) ∧
  s.eulerChar ≤ 2 ∧ s.eulerChar % 2 = 0

def WatertightSheets (B : BRepRef) : Prop :=
  ∀ s ∈ B.sheets, s.IsWatertight

/-- Geometric boundary union of all trimmed faces across all sheets. -/
def GeomBoundary (B : BRepRef) : Set3 :=
  fun p => ∃ s ∈ B.sheets, ∃ f ∈ s.faces, f.PointSet p

/-- Deterministic rational moment-curve ray direction `d_k = (1, k, k²)` (`k ≥ 1`). -/
def momentRayDir (k : Nat) : Pt3 :=
  let kf : CReal := CReal.ofRat (Int.ofNat (k + 1))
  ((1 : CReal), kf, kf * kf)

/-- Abstract signed oriented ray-winding oracle predicate parameterized by a generic-ray
witness `SignedWindingRel B p k w` (filled concretely by `BoolSpec` ray-crossing sum). -/
def RepresentsWith (SignedWindingRel : BRepRef → Pt3 → Nat → Int → Prop)
    (B : BRepRef) (S : Set3) : Prop :=
  WatertightSheets B ∧
  IsRegularClosed S ∧
  SetEq3 (GeomBoundary B) (Boundary S) ∧
  (∀ p : Pt3, ¬ GeomBoundary B p →
    (∀ k w, SignedWindingRel B p k w → (w = 1 ↔ Interior S p)) ∧
    (∃ k w, SignedWindingRel B p k w))

end

end LeanQbe.T.Examples.BRep.Ref
