/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.ProfilesCert
public import LeanQbe.T.Examples.BRep.Ref.MinkowskiCert

/-!
# Pure `ℝ³` `Set3` Semantics for Superpowers: Transforms, Mirror, PolarArray, Minkowski, & 2D HLR
  (`BRep/Ref/SuperpowersSet3.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value defs `noncomputable def`) upgrading local
Superpowers certificate checkers (`ProfilesCert`, `MinkowskiCert`, `Tier0`/`CertCheckV2` BVH ray
exclusion) to exact `ℝ³` (`CReal³`) point-set semantics:
* `Pt3Real`, `Mat3Real`, orthogonal/Householder linear algebra, rigid affine image
  `TransformSet3`, plane reflection `MirrorSet3` / `MirrorSet3Gen`, and `k`-fold cyclic
  `PolarArraySet3`.
* Exact Minkowski morphological dilation `MinkDilateSet3` (`S ⊕ B_r`), erosion `MinkErodeSet3`
  (`S ⊖ B_r`), opening/closing, and regularized thin-wall `ShellSet3` (`S \ (S ⊖ B_t)`), plus
  geometric certificate bridges for `MinkOffsetCertModel` and `MinkBoundsCertModel`.
* Exact zero-OCCT analytical 2D hidden-line visibility `HlrVisible2D`, forward open ray
  `OpenForwardRay3`, and division-free Kay-Kajiya slab / order-key ray-box exclusion predicates
  (`Box3RatRayDisjointCert`, `IvBox3RayDisjointCert`, `IvBox3KeyAxisMissCert`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. `CReal³` Vector & `3×3` Matrix Primitives -/

abbrev Pt3Real : Type := Pt3
abbrev Interior3 : Set3 → Set3 := Interior
abbrev Closure3 : Set3 → Set3 := Closure
abbrev Boundary3 : Set3 → Set3 := Boundary

/-- Exact `3×3` matrix over `CReal` in row-major fields `r_{ij}`. -/
structure Mat3Real where
  r00 : CReal
  r01 : CReal
  r02 : CReal
  r10 : CReal
  r11 : CReal
  r12 : CReal
  r20 : CReal
  r21 : CReal
  r22 : CReal

/-- Origin `(0, 0, 0)` in `CReal³`. -/
noncomputable def pt3Zero : Pt3Real :=
  ((0 : CReal), (0 : CReal), (0 : CReal))

/-- Vector addition `p + q` in `CReal³`. -/
noncomputable def pt3Add (p q : Pt3Real) : Pt3Real :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

/-- Vector subtraction `p - q` in `CReal³`. -/
noncomputable def pt3Sub (p q : Pt3Real) : Pt3Real :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)

/-- Vector negation `-p` in `CReal³`. -/
noncomputable def pt3Neg (p : Pt3Real) : Pt3Real :=
  (-p.1, -p.2.1, -p.2.2)

/-- Scalar multiplication `s • p` in `CReal³`. -/
noncomputable def pt3Scale (s : CReal) (p : Pt3Real) : Pt3Real :=
  (s * p.1, s * p.2.1, s * p.2.2)

/-- Exact Euclidean dot product `p · q` in `CReal`. -/
noncomputable def pt3Dot (p q : Pt3Real) : CReal :=
  p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

/-- Exact squared Euclidean norm `‖p‖²` in `CReal`. -/
noncomputable def pt3NormSq (p : Pt3Real) : CReal :=
  pt3Dot p p

/-- Exact 3D cross product `p × q` in `CReal³`. -/
noncomputable def pt3Cross (p q : Pt3Real) : Pt3Real :=
  (p.2.1 * q.2.2 - p.2.2 * q.2.1,
   p.2.2 * q.1 - p.1 * q.2.2,
   p.1 * q.2.1 - p.2.1 * q.1)

/-- Embed an integer `ProfVec3` into `CReal³`. -/
noncomputable def pt3OfProfVec3 (v : ProfVec3) : Pt3Real :=
  (CReal.ofRat (v.x : Rat), CReal.ofRat (v.y : Rat), CReal.ofRat (v.z : Rat))

/-- Embed an integer `Vec3Z` into `CReal³`. -/
noncomputable def pt3OfVec3Z (v : Vec3Z) : Pt3Real :=
  (CReal.ofRat (v.x : Rat), CReal.ofRat (v.y : Rat), CReal.ofRat (v.z : Rat))

/-- `3×3` identity matrix `I`. -/
noncomputable def mat3Id : Mat3Real :=
  { r00 := 1, r01 := 0, r02 := 0
    r10 := 0, r11 := 1, r12 := 0
    r20 := 0, r21 := 0, r22 := 1 }

/-- Transpose `R^T` of a `3×3` matrix. -/
noncomputable def mat3Transpose (R : Mat3Real) : Mat3Real :=
  { r00 := R.r00, r01 := R.r10, r02 := R.r20
    r10 := R.r01, r11 := R.r11, r12 := R.r21
    r20 := R.r02, r21 := R.r12, r22 := R.r22 }

/-- Scalar multiple `s • R` of a `3×3` matrix. -/
noncomputable def mat3Scale (s : CReal) (R : Mat3Real) : Mat3Real :=
  { r00 := s * R.r00, r01 := s * R.r01, r02 := s * R.r02
    r10 := s * R.r10, r11 := s * R.r11, r12 := s * R.r12
    r20 := s * R.r20, r21 := s * R.r21, r22 := s * R.r22 }

/-- Matrix-vector product `R * p` in `CReal³`. -/
noncomputable def mat3MulVec (R : Mat3Real) (p : Pt3Real) : Pt3Real :=
  (R.r00 * p.1 + R.r01 * p.2.1 + R.r02 * p.2.2,
   R.r10 * p.1 + R.r11 * p.2.1 + R.r12 * p.2.2,
   R.r20 * p.1 + R.r21 * p.2.1 + R.r22 * p.2.2)

/-- `3×3` matrix product `A * B`. -/
noncomputable def mat3Mul (A B : Mat3Real) : Mat3Real :=
  { r00 := A.r00 * B.r00 + A.r01 * B.r10 + A.r02 * B.r20
    r01 := A.r00 * B.r01 + A.r01 * B.r11 + A.r02 * B.r21
    r02 := A.r00 * B.r02 + A.r01 * B.r12 + A.r02 * B.r22
    r10 := A.r10 * B.r00 + A.r11 * B.r10 + A.r12 * B.r20
    r11 := A.r10 * B.r01 + A.r11 * B.r11 + A.r12 * B.r21
    r12 := A.r10 * B.r02 + A.r11 * B.r12 + A.r12 * B.r22
    r20 := A.r20 * B.r00 + A.r21 * B.r10 + A.r22 * B.r20
    r21 := A.r20 * B.r01 + A.r21 * B.r11 + A.r22 * B.r21
    r22 := A.r20 * B.r02 + A.r21 * B.r12 + A.r22 * B.r22 }

/-- Natural-number matrix power `R^k` (`R^0 = I`). -/
noncomputable def mat3Pow (R : Mat3Real) : Nat → Mat3Real
  | 0 => mat3Id
  | k + 1 => mat3Mul R (mat3Pow R k)

/-- Exact `3×3` determinant `det(R)`. -/
noncomputable def mat3Det (R : Mat3Real) : CReal :=
  R.r00 * (R.r11 * R.r22 - R.r12 * R.r21) -
  R.r01 * (R.r10 * R.r22 - R.r12 * R.r20) +
  R.r02 * (R.r10 * R.r21 - R.r11 * R.r20)

/-- Classical adjugate matrix `adj(R)` (transpose of cofactors; `R * adj(R) = det(R) • I`). -/
noncomputable def mat3Adj (R : Mat3Real) : Mat3Real :=
  { r00 := R.r11 * R.r22 - R.r12 * R.r21
    r01 := -(R.r01 * R.r22 - R.r02 * R.r21)
    r02 := R.r01 * R.r12 - R.r02 * R.r11
    r10 := -(R.r10 * R.r22 - R.r12 * R.r20)
    r11 := R.r00 * R.r22 - R.r02 * R.r20
    r12 := -(R.r00 * R.r12 - R.r02 * R.r10)
    r20 := R.r10 * R.r21 - R.r11 * R.r20
    r21 := -(R.r00 * R.r21 - R.r01 * R.r20)
    r22 := R.r00 * R.r11 - R.r01 * R.r10 }

/-- Embed a `ProfBasis3` as the column matrix `[u | v | w]` over `CReal`. -/
noncomputable def mat3OfBasisCols (b : ProfBasis3) : Mat3Real :=
  { r00 := CReal.ofRat (b.u.x : Rat), r01 := CReal.ofRat (b.v.x : Rat),
    r02 := CReal.ofRat (b.w.x : Rat)
    r10 := CReal.ofRat (b.u.y : Rat), r11 := CReal.ofRat (b.v.y : Rat),
    r12 := CReal.ofRat (b.w.y : Rat)
    r20 := CReal.ofRat (b.u.z : Rat), r21 := CReal.ofRat (b.v.z : Rat),
    r22 := CReal.ofRat (b.w.z : Rat) }

/-- Signed-permutation restoration matrix `diag(1, -1, 1)` (`(u, v, w) ↦ (u, -v, w)`). -/
noncomputable def mat3NegV : Mat3Real :=
  { r00 := 1, r01 := 0, r02 := 0
    r10 := 0, r11 := -1, r12 := 0
    r20 := 0, r21 := 0, r22 := 1 }

/-- Signed-permutation restoration matrix `diag(1, 1, -1)` (`(u, v, w) ↦ (u, v, -w)`). -/
noncomputable def mat3NegW : Mat3Real :=
  { r00 := 1, r01 := 0, r02 := 0
    r10 := 0, r11 := 1, r12 := 0
    r20 := 0, r21 := 0, r22 := -1 }

/-- Signed-permutation restoration matrix swapping `u` and `v` (`(u, v, w) ↦ (v, u, w)`). -/
noncomputable def mat3SwapUV : Mat3Real :=
  { r00 := 0, r01 := 1, r02 := 0
    r10 := 1, r11 := 0, r12 := 0
    r20 := 0, r21 := 0, r22 := 1 }

/-- Unit-normal Householder reflection matrix `I - 2 n n^T` (exact when `‖n‖² = 1`). -/
noncomputable def householderMat3 (n : Pt3Real) : Mat3Real :=
  let s : CReal := (2 : CReal)
  { r00 := 1 - s * n.1 * n.1,     r01 := -(s * n.1 * n.2.1),   r02 := -(s * n.1 * n.2.2)
    r10 := -(s * n.2.1 * n.1),    r11 := 1 - s * n.2.1 * n.2.1, r12 := -(s * n.2.1 * n.2.2)
    r20 := -(s * n.2.2 * n.1),    r21 := -(s * n.2.2 * n.2.1), r22 := 1 - s * n.2.2 * n.2.2 }

/-- General non-zero-normal Householder reflection matrix `I - (2 / ‖n‖²) n n^T` (exact for any
`n` with `‖n‖² ≠ 0`, requiring zero `sqrt`). -/
noncomputable def householderMat3Gen (n : Pt3Real) : Mat3Real :=
  let s : CReal := (2 : CReal) / pt3NormSq n
  { r00 := 1 - s * n.1 * n.1,     r01 := -(s * n.1 * n.2.1),   r02 := -(s * n.1 * n.2.2)
    r10 := -(s * n.2.1 * n.1),    r11 := 1 - s * n.2.1 * n.2.1, r12 := -(s * n.2.1 * n.2.2)
    r20 := -(s * n.2.2 * n.1),    r21 := -(s * n.2.2 * n.2.1), r22 := 1 - s * n.2.2 * n.2.2 }

/-- Rigid affine map `p ↦ R p + t`. -/
noncomputable def affineApply3 (R : Mat3Real) (t p : Pt3Real) : Pt3Real :=
  pt3Add (mat3MulVec R p) t

/-- Inverse rigid affine map `p ↦ R^T (p - t)` for orthogonal `R`. -/
noncomputable def affineInvApply3 (R : Mat3Real) (t p : Pt3Real) : Pt3Real :=
  mat3MulVec (mat3Transpose R) (pt3Sub p t)

/-- Pointwise Householder plane reflection across `n · x = d` (for unit normal `‖n‖² = 1`). -/
noncomputable def mirrorPt3 (n : Pt3Real) (d : CReal) (p : Pt3Real) : Pt3Real :=
  affineApply3 (householderMat3 n) (pt3Scale ((2 : CReal) * d) n) p

/-- Pointwise Householder plane reflection across `n · x = d` (for any non-zero normal `n`). -/
noncomputable def mirrorPt3Gen (n : Pt3Real) (d : CReal) (p : Pt3Real) : Pt3Real :=
  affineApply3 (householderMat3Gen n) (pt3Scale (((2 : CReal) * d) / pt3NormSq n) n) p

/-- Orthogonal `3×3` matrix predicate `R^T R = I` (implies `R R^T = I` and `det(R) = ±1`). -/
def IsOrthogonal3 (R : Mat3Real) : Prop :=
  mat3Mul (mat3Transpose R) R = mat3Id

/-- Proper rotation predicate (`R ∈ SO(3)`): `R^T R = I ∧ det(R) = +1`. -/
def IsProperRotation3 (R : Mat3Real) : Prop :=
  IsOrthogonal3 R ∧ mat3Det R = (1 : CReal)

/-! ## 2. Exact `Set3` Semantics: Transforms, Mirror, & PolarArray -/

/-- Exact rigid affine image `{ R q + t | q ∈ S }` in `ℝ³`. -/
def TransformSet3 (R : Mat3Real) (t : Pt3Real) (S : Set3) : Set3 :=
  fun p => ∃ q : Pt3Real, S q ∧ affineApply3 R t q = p

/-- Exact Householder plane reflection across `n · p = d` (for unit normal `‖n‖² = 1`). -/
def MirrorSet3 (n : Pt3Real) (d : CReal) (S : Set3) : Set3 :=
  TransformSet3 (householderMat3 n) (pt3Scale ((2 : CReal) * d) n) S

/-- Exact Householder plane reflection across `n · p = d` for any unnormalized non-zero normal `n`
(used directly by integer-normal `ProfilesCert.MirrorFrameCertModel`). -/
def MirrorSet3Gen (n : Pt3Real) (d : CReal) (S : Set3) : Set3 :=
  TransformSet3 (householderMat3Gen n) (pt3Scale (((2 : CReal) * d) / pt3NormSq n) n) S

/-- Translation offset `c - Rstep^j c` for rotating around center `c` by step `j`. -/
noncomputable def polarStepOffset (c : Pt3Real) (Rstep : Mat3Real) (j : Nat) : Pt3Real :=
  pt3Sub c (mat3MulVec (mat3Pow Rstep j) c)

/-- Single rotated copy `Rstep^j (S - c) + c` at step index `j`. -/
def polarStepSet3 (c : Pt3Real) (Rstep : Mat3Real) (j : Nat) (S : Set3) : Set3 :=
  TransformSet3 (mat3Pow Rstep j) (polarStepOffset c Rstep j) S

/-- Finite `k`-fold polar array union `⋃_{j=0}^{k-1} (c + Rstep^j (S - c))` about `(axis, c)`. -/
def PolarArraySet3 (axis : Pt3Real) (c : Pt3Real) (k : Nat) (Rstep : Mat3Real)
    (S : Set3) : Set3 :=
  let _ := axis
  fun p => ∃ j : Nat, j < k ∧ polarStepSet3 c Rstep j S p

/-- Iterated regularized CSG union `RegUnion` of the first `k` polar copies. -/
def polarArrayRegUnion (c : Pt3Real) (Rstep : Mat3Real) (S : Set3) : Nat → Set3
  | 0 => fun _ => False
  | k + 1 => RegUnion (polarArrayRegUnion c Rstep S k) (polarStepSet3 c Rstep k S)

/-! ## 3. Exact `Set3` Semantics: Minkowski Dilation, Erosion, Rounding, & Thin-Wall Shelling -/

/-- Exact closed Euclidean Minkowski dilation `S ⊕ B_r = { p | ∃ q ∈ S, ‖p - q‖² ≤ r² }`. -/
def MinkDilateSet3 (S : Set3) (r : CReal) : Set3 :=
  fun p => ∃ q : Pt3Real, S q ∧ distSq p q ≤ r * r

/-- Exact Minkowski erosion `S ⊖ B_r = { p | ∀ v, ‖v‖² ≤ r² → p + v ∈ S }`. -/
def MinkErodeSet3 (S : Set3) (r : CReal) : Set3 :=
  fun p => ∀ v : Pt3Real, pt3NormSq v ≤ r * r → S (pt3Add p v)

/-- Morphological opening `(S ⊖ B_r) ⊕ B_r`. -/
def MinkOpenSet3 (S : Set3) (r : CReal) : Set3 :=
  MinkDilateSet3 (MinkErodeSet3 S r) r

/-- Morphological closing `(S ⊕ B_r) ⊖ B_r`. -/
def MinkCloseSet3 (S : Set3) (r : CReal) : Set3 :=
  MinkErodeSet3 (MinkDilateSet3 S r) r

/-- Exact regularized thin-wall shell `S \ (S ⊖ B_t)` of wall thickness `t`. -/
def ShellSet3 (S : Set3) (t : CReal) : Set3 :=
  RegDiff S (MinkErodeSet3 S t)

/-- Closed half-space `{ p | n · p ≤ d }` in `CReal³`. -/
def HalfSpace3 (n : Pt3Real) (d : CReal) : Set3 :=
  fun p => pt3Dot n p ≤ d

/-- Plane `{ p | n · p = d }` in `CReal³`. -/
def Plane3 (n : Pt3Real) (d : CReal) : Set3 :=
  fun p => pt3Dot n p = d

/-- Closed Euclidean ball `{ p | ‖p - c‖² ≤ r² }` in `CReal³`. -/
def ClosedBall3 (c : Pt3Real) (r : CReal) : Set3 :=
  fun p => distSq p c ≤ r * r

/-- Infinite closed cylinder tube `{ p | ∃ t, ‖p - (a + t•dir)‖² ≤ r² }` around axis `(a, dir)`. -/
def CylTube3 (a dir : Pt3Real) (r : CReal) : Set3 :=
  fun p => ∃ t : CReal, distSq p (pt3Add a (pt3Scale t dir)) ≤ r * r

/-- Exact rational radius `rNum / rDen` of a `MinkOffsetCertModel` embedded into `CReal`. -/
noncomputable def minkCertRadiusReal (c : MinkOffsetCertModel) : CReal :=
  CReal.ofRat ((c.rNum : Rat) / (c.rDen : Rat))

/-- Exact `Box3Rat` of the input AABB `[loA, hiA]` of a `MinkBoundsCertModel`. -/
noncomputable def minkBoundsBoxA (b : MinkBoundsCertModel) : Box3Rat :=
  { xmin := (b.loA.x : Rat), xmax := (b.hiA.x : Rat)
    ymin := (b.loA.y : Rat), ymax := (b.hiA.y : Rat)
    zmin := (b.loA.z : Rat), zmax := (b.hiA.z : Rat) }

/-- Exact `Box3Rat` of the output/cavity AABB `[loB, hiB]` of a `MinkBoundsCertModel`. -/
noncomputable def minkBoundsBoxB (b : MinkBoundsCertModel) : Box3Rat :=
  { xmin := (b.loB.x : Rat), xmax := (b.hiB.x : Rat)
    ymin := (b.loB.y : Rat), ymax := (b.hiB.y : Rat)
    zmin := (b.loB.z : Rat), zmax := (b.hiB.z : Rat) }

/-- Orthogonal projection of `p` onto the plane `n · x = d0` (well-defined when `‖n‖² ≠ 0`). -/
noncomputable def planeFootProj3 (n : Pt3Real) (d0 : CReal) (p : Pt3Real) : Pt3Real :=
  pt3Sub p (pt3Scale ((pt3Dot n p - d0) / pt3NormSq n) n)

/-- Point-level witness decomposition tying a candidate rounded solid `C` to base solid `A` and
verified `MinkOffsetCertModel` certificates (`kind = 0` offset slab, `kind = 1` cylindrical edge
blend, `kind = 2` spherical corner blend). -/
def MinkCertCoversPoint (certs : List MinkOffsetCertModel) (A : Set3) (p : Pt3Real) : Prop :=
  A p ∨
  ∃ (i : Nat) (hi : i < certs.length),
    let c := certs[i]'hi
    (c.kind = 0 ∧
      let n := pt3OfVec3Z c.n
      let d0 := CReal.ofRat (c.d0 : Rat)
      let d1 := CReal.ofRat (c.d1 : Rat)
      d0 ≤ pt3Dot n p ∧ pt3Dot n p ≤ d1 ∧ A (planeFootProj3 n d0 p)) ∨
    (c.kind = 1 ∧
      ∃ t : CReal,
        let foot := pt3Add (pt3OfVec3Z c.a) (pt3Scale t (pt3OfVec3Z c.d))
        A foot ∧ distSq p foot ≤ distSq (pt3OfVec3Z c.p) (pt3OfVec3Z c.a)) ∨
    (c.kind = 2 ∧
      A (pt3OfVec3Z c.a) ∧
      distSq p (pt3OfVec3Z c.a) ≤ distSq (pt3OfVec3Z c.p) (pt3OfVec3Z c.a))

/-! ## 4. Exact Zero-OCCT Analytical 2D HLR & Ray-Box Exclusion Predicates -/

/-- Parametric forward ray point `p + t • d` in `CReal³`. -/
noncomputable def rayPoint3 (p d : Pt3Real) (t : CReal) : Pt3Real :=
  pt3Add p (pt3Scale t d)

/-- Open forward ray `{ p + t • d | t > 0 }` in `CReal³`. -/
def OpenForwardRay3 (p d : Pt3Real) : Set3 :=
  fun q => ∃ t : CReal, (0 : CReal) < t ∧ rayPoint3 p d t = q

/-- Exact analytical 2D hidden-line visibility along view direction `d`: `p` lies on `∂S` and no
strictly forward ray point `p + t • d` (`t > 0`) hits `Int(S)`. -/
def HlrVisible2D (S : Set3) (d : Pt3Real) (p : Pt3Real) : Prop :=
  Boundary3 S p ∧ ∀ t : CReal, (0 : CReal) < t → ¬ Interior3 S (rayPoint3 p d t)

/-- 1D open-forward-ray miss certificate: for all `t > 0`, `pa + t * da ∉ [lo, hi]`. -/
def RayAxisMissPos1D (pa da lo hi : CReal) : Prop :=
  (hi < pa ∧ (0 : CReal) ≤ da) ∨
  (hi ≤ pa ∧ (0 : CReal) < da) ∨
  (pa < lo ∧ da ≤ (0 : CReal)) ∨
  (pa ≤ lo ∧ da < (0 : CReal))

/-- 1D slab pre-entry certificate at parameter `t0`: for all `t ≤ t0`, `pa + t * da ∉ [lo, hi]`. -/
def RayAxisBeforeAt1D (pa da lo hi t0 : CReal) : Prop :=
  ((0 : CReal) < da ∧ pa + t0 * da < lo) ∨
  (da < (0 : CReal) ∧ hi < pa + t0 * da)

/-- 1D slab post-exit certificate at parameter `t0`: for all `t ≥ t0`, `pa + t * da ∉ [lo, hi]`. -/
def RayAxisAfterAt1D (pa da lo hi t0 : CReal) : Prop :=
  ((0 : CReal) < da ∧ hi < pa + t0 * da) ∨
  (da < (0 : CReal) ∧ pa + t0 * da < lo)

/-- Division-free Kay-Kajiya 3D slab / axis ray-box exclusion certificate for `Box3Rat`. -/
def Box3RatRayDisjointCert (b : Box3Rat) (p d : Pt3Real) : Prop :=
  RayAxisMissPos1D p.1 d.1 (CReal.ofRat b.xmin) (CReal.ofRat b.xmax) ∨
  RayAxisMissPos1D p.2.1 d.2.1 (CReal.ofRat b.ymin) (CReal.ofRat b.ymax) ∨
  RayAxisMissPos1D p.2.2 d.2.2 (CReal.ofRat b.zmin) (CReal.ofRat b.zmax) ∨
  ∃ t0 : CReal,
    (RayAxisBeforeAt1D p.1 d.1 (CReal.ofRat b.xmin) (CReal.ofRat b.xmax) t0 ∨
     RayAxisBeforeAt1D p.2.1 d.2.1 (CReal.ofRat b.ymin) (CReal.ofRat b.ymax) t0 ∨
     RayAxisBeforeAt1D p.2.2 d.2.2 (CReal.ofRat b.zmin) (CReal.ofRat b.zmax) t0) ∧
    (RayAxisAfterAt1D p.1 d.1 (CReal.ofRat b.xmin) (CReal.ofRat b.xmax) t0 ∨
     RayAxisAfterAt1D p.2.1 d.2.1 (CReal.ofRat b.ymin) (CReal.ofRat b.ymax) t0 ∨
     RayAxisAfterAt1D p.2.2 d.2.2 (CReal.ofRat b.zmin) (CReal.ofRat b.zmax) t0)

/-- Verified `IvBox3Keys` order-key AABB ray-box exclusion certificate. -/
def IvBox3RayDisjointCert (b : IvBox3Keys) (p d : Pt3Real) : Prop :=
  b.Wf ∧ Box3RatRayDisjointCert b.toBox3Rat p d

/-- Pure `u64` IEEE-754 order-key separating-axis ray-box exclusion when ray origin `p` is
enclosed in `bP` (zero rational decoding required at runtime). -/
def IvBox3KeyAxisMissCert (b bP : IvBox3Keys) (d : Pt3Real) : Prop :=
  b.Wf ∧ bP.Wf ∧
  ((b.xmax_k < bP.xmin_k ∧ (0 : CReal) ≤ d.1) ∨
   (b.xmax_k ≤ bP.xmin_k ∧ (0 : CReal) < d.1) ∨
   (bP.xmax_k < b.xmin_k ∧ d.1 ≤ (0 : CReal)) ∨
   (bP.xmax_k ≤ b.xmin_k ∧ d.1 < (0 : CReal)) ∨
   (b.ymax_k < bP.ymin_k ∧ (0 : CReal) ≤ d.2.1) ∨
   (b.ymax_k ≤ bP.ymin_k ∧ (0 : CReal) < d.2.1) ∨
   (bP.ymax_k < b.ymin_k ∧ d.2.1 ≤ (0 : CReal)) ∨
   (bP.ymax_k ≤ b.ymin_k ∧ d.2.1 < (0 : CReal)) ∨
   (b.zmax_k < bP.zmin_k ∧ (0 : CReal) ≤ d.2.2) ∨
   (b.zmax_k ≤ bP.zmin_k ∧ (0 : CReal) < d.2.2) ∨
   (bP.zmax_k < b.zmin_k ∧ d.2.2 ≤ (0 : CReal)) ∨
   (bP.zmax_k ≤ b.zmin_k ∧ d.2.2 < (0 : CReal)))

end

end LeanQbe.T.Examples.BRep.Ref
