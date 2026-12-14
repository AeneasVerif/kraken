/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Reference Model for Phase-2 Minkowski Offset, Tangency & Bounds Certificates
  (`BRep/Ref/MinkowskiCert.lean`)

Models exact integer/rational geometric certificates for analytical Minkowski rounding,
filleting, morphological dilation/erosion/opening/closing, and thin-wall shelling:
* `OffsetPlaneGeom`: exact outward parallel offset plane at Euclidean distance `r = rNum / rDen`
  satisfying `(d1 - d0)^2 * rDen^2 = rNum^2 * ||N||^2`, `d1 > d0`, `||N||^2 > 0`.
* `CylEdgeGeom`: exact cylinder-to-plane seam incidence & `G^1` outward tangency around edge axis
  `(A, D)` with foot orthogonality `(P - A) · D = 0`, exact radial distance
  `||P - A||^2 * rDen^2 = rNum^2`, and outward radial alignment `(P - A) × N = 0`,
  `(P - A) · N > 0`.
* `SphereCornerGeom`: exact sphere-to-plane corner seam incidence & `G^1` outward tangency around
  corner vertex `V` (`a`) with `||P - V||^2 * rDen^2 = rNum^2`, `(P - V) × N = 0`,
  `(P - V) · N > 0`.
* `MinkBoundsGeom`: exact non-empty AABB monotonicity across `DILATE` (`0`), `ERODE` (`1`),
  `OPEN_CLOSE` (`2`), and `SHELL_CAVITY` (`3`, wall clearance `>= r` on all 6 faces).

Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports, zero Mathlib).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-- Exact 3D integer vector in `ℤ³`. -/
structure Vec3Z where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr, Inhabited

/-- Coordinate projection along axis `0 = X`, `1 = Y`, `2 = Z`. -/
def Vec3Z.axis (v : Vec3Z) : Nat → Int
  | 0 => v.x
  | 1 => v.y
  | _ => v.z

/-- Exact vector subtraction `u - v` in `ℤ³`. -/
def vec3Sub (u v : Vec3Z) : Vec3Z :=
  ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Exact vector addition `u + v` in `ℤ³`. -/
def vec3Add (u v : Vec3Z) : Vec3Z :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Exact scalar multiplication `t • v` in `ℤ³`. -/
def vec3Scale (t : Int) (v : Vec3Z) : Vec3Z :=
  ⟨t * v.x, t * v.y, t * v.z⟩

/-- Exact Euclidean dot product `u · v` in `ℤ`. -/
def vec3Dot (u v : Vec3Z) : Int :=
  u.x * v.x + u.y * v.y + u.z * v.z

/-- Exact squared Euclidean norm `||v||²` in `ℤ`. -/
def vec3NormSq (v : Vec3Z) : Int :=
  vec3Dot v v

/-- Exact 3D cross product `u × v` in `ℤ³`. -/
def vec3Cross (u v : Vec3Z) : Vec3Z :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Origin / zero vector in `ℤ³`. -/
def vec3Zero : Vec3Z :=
  ⟨0, 0, 0⟩

/-- Overflow-safe coordinate bound `2^14 = 16384` so all 4th-degree identities stay strictly
inside signed `i64` (`< 2^62`). -/
def minkCoordBound : Int := 16384

/-- Overflow-safe AABB coordinate/radius bound `2^60` so all `lo ± r`, `hi ± r` stay strictly
inside signed `i64` (`<= 2^61`). -/
def minkAabbBound : Int := 1152921504606846976

/-- Coordinate guard `|v| ≤ 16384`. -/
def inMinkCoord (v : Int) : Prop :=
  -minkCoordBound ≤ v ∧ v ≤ minkCoordBound

/-- Positive rational radius component guard `1 ≤ v ≤ 16384`. -/
def inMinkPosRadius (v : Int) : Prop :=
  1 ≤ v ∧ v ≤ minkCoordBound

/-- Vector guard `|v.x|, |v.y|, |v.z| ≤ 16384`. -/
def vec3InBound (v : Vec3Z) : Prop :=
  inMinkCoord v.x ∧ inMinkCoord v.y ∧ inMinkCoord v.z

/-- AABB coordinate guard `|v| ≤ 2^60`. -/
def inMinkAabbCoord (v : Int) : Prop :=
  -minkAabbBound ≤ v ∧ v ≤ minkAabbBound

/-- AABB radius/clearance guard `1 ≤ r ≤ 2^60`. -/
def inMinkAabbRadius (v : Int) : Prop :=
  1 ≤ v ∧ v ≤ minkAabbBound

/-- One 128-byte `BrepMinkOffsetCert` record (`kind`: `0 = OFFSET_PLANE`, `1 = CYL_EDGE`,
`2 = SPHERE_CORNER`). For `SPHERE_CORNER`, `a` stores the corner vertex `V`. -/
structure MinkOffsetCertModel where
  kind  : Nat
  flags : Nat
  rNum  : Int
  rDen  : Int
  d0    : Int
  d1    : Int
  n     : Vec3Z
  a     : Vec3Z
  d     : Vec3Z
  p     : Vec3Z
  deriving DecidableEq, Repr, Inhabited

/-- One 112-byte `BrepMinkBoundsCert` record (`op`: `0 = DILATE`, `1 = ERODE`,
`2 = OPEN_CLOSE`, `3 = SHELL_CAVITY`). -/
structure MinkBoundsCertModel where
  loA : Vec3Z
  hiA : Vec3Z
  loB : Vec3Z
  hiB : Vec3Z
  r   : Int
  op  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure geometric predicate for an outward offset plane (`N · X = d0` shifted to `N · X = d1`
by exact positive Euclidean distance `rNum / rDen`). -/
def OffsetPlaneGeom (c : MinkOffsetCertModel) : Prop :=
  0 < c.rNum ∧ 0 < c.rDen ∧
  0 < vec3NormSq c.n ∧
  c.d0 < c.d1 ∧
  (c.d1 - c.d0) * (c.d1 - c.d0) * (c.rDen * c.rDen) =
    (c.rNum * c.rNum) * vec3NormSq c.n

/-- Pure geometric predicate for a cylinder-edge seam contact point `P` with axis foot `A`,
non-zero axis direction `D`, exact radius `rNum / rDen`, and `G^1` outward tangency to `N`. -/
def CylEdgeGeom (c : MinkOffsetCertModel) : Prop :=
  let u := vec3Sub c.p c.a
  0 < c.rNum ∧ 0 < c.rDen ∧
  0 < vec3NormSq c.d ∧
  0 < vec3NormSq c.n ∧
  vec3Dot u c.d = 0 ∧
  vec3NormSq u * (c.rDen * c.rDen) = c.rNum * c.rNum ∧
  vec3Cross u c.n = vec3Zero ∧
  0 < vec3Dot u c.n

/-- Pure geometric predicate for a sphere-corner seam contact point `P` around vertex `V = a`
with exact radius `rNum / rDen` and `G^1` outward tangency to `N`. -/
def SphereCornerGeom (c : MinkOffsetCertModel) : Prop :=
  let u := vec3Sub c.p c.a
  0 < c.rNum ∧ 0 < c.rDen ∧
  0 < vec3NormSq c.n ∧
  vec3NormSq u * (c.rDen * c.rDen) = c.rNum * c.rNum ∧
  vec3Cross u c.n = vec3Zero ∧
  0 < vec3Dot u c.n

/-- Tagged pure geometric predicate for one Minkowski offset/seam certificate. -/
def MinkOffsetCertGeom (c : MinkOffsetCertModel) : Prop :=
  (c.kind = 0 ∧ OffsetPlaneGeom c) ∨
  (c.kind = 1 ∧ CylEdgeGeom c) ∨
  (c.kind = 2 ∧ SphereCornerGeom c)

/-- Bounded certificate predicate matching `brep_mink_check_offset_plane`. -/
def OffsetPlaneCertOk (c : MinkOffsetCertModel) : Prop :=
  inMinkPosRadius c.rNum ∧ inMinkPosRadius c.rDen ∧
  vec3InBound c.n ∧ inMinkCoord c.d0 ∧ inMinkCoord c.d1 ∧
  OffsetPlaneGeom c

/-- Bounded certificate predicate matching `brep_mink_check_cyl_edge`. -/
def CylEdgeCertOk (c : MinkOffsetCertModel) : Prop :=
  inMinkPosRadius c.rNum ∧ inMinkPosRadius c.rDen ∧
  vec3InBound c.a ∧ vec3InBound c.d ∧ vec3InBound c.p ∧ vec3InBound c.n ∧
  CylEdgeGeom c

/-- Bounded certificate predicate matching `brep_mink_check_sphere_corner`. -/
def SphereCornerCertOk (c : MinkOffsetCertModel) : Prop :=
  inMinkPosRadius c.rNum ∧ inMinkPosRadius c.rDen ∧
  vec3InBound c.a ∧ vec3InBound c.p ∧ vec3InBound c.n ∧
  SphereCornerGeom c

/-- Tagged bounded certificate predicate for one entry of `brep_check_minkowski_offset`. -/
def MinkOffsetCertOk (c : MinkOffsetCertModel) : Prop :=
  (c.kind = 0 ∧ OffsetPlaneCertOk c) ∨
  (c.kind = 1 ∧ CylEdgeCertOk c) ∨
  (c.kind = 2 ∧ SphereCornerCertOk c)

/-- Array-level bounded certificate predicate matching `brep_check_minkowski_offset`. -/
def MinkOffsetArrayOk (certs : List MinkOffsetCertModel) : Prop :=
  0 < certs.length ∧
  ∀ (i : Nat) (hi : i < certs.length), MinkOffsetCertOk (certs[i]'hi)

/-- Per-axis exact morphological monotonicity predicate for `op ∈ {0, 1, 2, 3}`. -/
def MinkBoundsAxisGeom (op : Nat) (la ha lb hb r : Int) : Prop :=
  la < ha ∧ lb < hb ∧ 0 < r ∧
  ((op = 0 ∧ lb = la - r ∧ hb = ha + r) ∨
   (op = 1 ∧ lb = la + r ∧ hb = ha - r) ∨
   (op = 2 ∧ lb = la ∧ hb = ha) ∨
   (op = 3 ∧ la + r ≤ lb ∧ hb + r ≤ ha))

/-- Pure 3-axis morphological AABB monotonicity predicate. -/
def MinkBoundsGeom (b : MinkBoundsCertModel) : Prop :=
  b.op ≤ 3 ∧
  ∀ k, k < 3 →
    MinkBoundsAxisGeom b.op (b.loA.axis k) (b.hiA.axis k)
      (b.loB.axis k) (b.hiB.axis k) b.r

/-- Bounded AABB monotonicity predicate matching `brep_mink_check_bounds_monotone`. -/
def MinkBoundsCertOk (b : MinkBoundsCertModel) : Prop :=
  b.op ≤ 3 ∧ inMinkAabbRadius b.r ∧
  (∀ k, k < 3 →
    inMinkAabbCoord (b.loA.axis k) ∧ inMinkAabbCoord (b.hiA.axis k) ∧
    inMinkAabbCoord (b.loB.axis k) ∧ inMinkAabbCoord (b.hiB.axis k)) ∧
  MinkBoundsGeom b

end

end LeanQbe.T.Examples.BRep.Ref
