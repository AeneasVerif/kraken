/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.SuperpowersSet3
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes

/-!
# Pure Mathematical Reference Model & Arch-Free `Spec.XFree` Contracts for Phase 6 Wave P6-1
  `XformProd` (`BRep/Spec/XformProd.lean`)

Zero-Mathlib, `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports, `0` cross-subsystem
`Spec` imports, `0` blanket `public section`, `100%` `@[expose]`, all `CReal`/`Rat` value
definitions marked `noncomputable def`):
1. `namespace LeanQbe.T.Examples.BRep.Ref`: exact scaled orthogonal/Householder matrix models
   (`XformMat3Model`), Cayley/Quaternion/Householder generators, exact homogeneous vertices,
   outward planes + `TopoName` lineage, closed 2-manifold half-edges (`det = -1` reversal + linear
   & polar array builders), and `CReal³` / `Set3` / `BRepRef` bridge definitions.
2. `namespace LeanQbe.T.Examples.BRep.Spec`: exit-insensitive (`Spec.XFree`) separation-logic
   contracts for all `17` pure-GPR dual-arch (`Amd64` + `Arm64`) functions in
   `BRep/Src/XformProd.lean` (`11` exported public API + `6` internal helpers).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Exact Overflow Bounds & Constants -/

/-- Maximum flat array element count (`< 2^28`, stride `64`/`128` stays `<< 2^64`). -/
def xformMaxCount : Nat := 0x0FFFFFFF

/-- Maximum array copy count (`4096 = 2^12`). -/
def xformMaxCopies : Nat := 4096

/-- Symmetric coordinate, normal, matrix-entry, and translation bound `2^18 = 262,144`. -/
def xformCoordBound : Int := 262144

/-- Cayley `(p, q)` and mirror-plane normal bound `2^8 = 256`. -/
def xformCayleyBound : Int := 256

/-- General 3D-axis Cayley quaternion component bound `2^7 = 128` (`s ≤ 4·128² = 2^16`). -/
def xformQuatBound : Int := 128

/-- Maximum mirror-plane squared normal length `2^16 = 65,536`. -/
def xformMirrorNormSqBound : Int := 65536

/-- Symmetric plane offset bound `2^26 = 67,108,864` when `1 < s ≤ 2^18` (`s²·|d| ≤ 2^62`). -/
def xformPlaneD26Bound : Int := 67108864

/-- Symmetric plane offset bound `2^38 = 274,877,906,944` when `s = 1`. -/
def xformPlaneD38Bound : Int := 274877906944

/-- Symmetric bound `|v| ≤ 2^18`. -/
def xformInCoordBound (v : Int) : Prop :=
  -xformCoordBound ≤ v ∧ v ≤ xformCoordBound

/-- Symmetric bound `|v| ≤ 2^26`. -/
def xformInPlaneD26Bound (v : Int) : Prop :=
  -xformPlaneD26Bound ≤ v ∧ v ≤ xformPlaneD26Bound

/-- Symmetric bound `|v| ≤ 2^38`. -/
def xformInPlaneD38Bound (v : Int) : Prop :=
  -xformPlaneD38Bound ≤ v ∧ v ≤ xformPlaneD38Bound

/-! ## 2. LP64 Struct Models -/

/-- Exact 128-byte `BrepXformMat3` model representing `x ↦ (M x + t) / s`. -/
structure XformMat3Model where
  m00     : Int
  m01     : Int
  m02     : Int
  m10     : Int
  m11     : Int
  m12     : Int
  m20     : Int
  m21     : Int
  m22     : Int
  s       : Int
  tx      : Int
  ty      : Int
  tz      : Int
  detSign : Int
  pad0    : Int
  pad1    : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 32-byte homogeneous rational 3D vertex `BrepXformVert` (`(x/w, y/w, z/w)`). -/
structure XformVertModel where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte outward plane & `TopoName` lineage record `BrepXformPlane`. -/
structure XformPlaneModel where
  a          : Int
  b          : Int
  c          : Int
  d          : Int
  scale      : Int
  instanceId : Nat
  srcFaceId  : Nat
  mirrorFlip : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 64-byte closed 2-manifold half-edge `BrepXformHe`. -/
structure XformHeModel where
  v0    : Nat
  v1    : Nat
  twin  : Nat
  next  : Nat
  prev  : Nat
  face  : Nat
  edge  : Nat
  flags : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## 3. Exact Integer Matrix Classification, Generators, & Composition -/

/-- Exact integer determinant `det(M)`. -/
def XformMat3Model.detInt (M : XformMat3Model) : Int :=
  M.m00 * (M.m11 * M.m22 - M.m12 * M.m21) -
  M.m01 * (M.m10 * M.m22 - M.m12 * M.m20) +
  M.m02 * (M.m10 * M.m21 - M.m11 * M.m20)

/-- Overflow-safe entry, scale, and translation bounds on `XformMat3Model`. -/
def XformMat3Model.Bounded (M : XformMat3Model) : Prop :=
  1 ≤ M.s ∧ M.s ≤ xformCoordBound ∧
  xformInCoordBound M.m00 ∧ xformInCoordBound M.m01 ∧ xformInCoordBound M.m02 ∧
  xformInCoordBound M.m10 ∧ xformInCoordBound M.m11 ∧ xformInCoordBound M.m12 ∧
  xformInCoordBound M.m20 ∧ xformInCoordBound M.m21 ∧ xformInCoordBound M.m22 ∧
  xformInCoordBound M.tx ∧ xformInCoordBound M.ty ∧ xformInCoordBound M.tz

/-- Exact integer column orthogonality `M^T M = s² I` (6 independent symmetric entries). -/
def XformMat3Model.OrthoCols (M : XformMat3Model) : Prop :=
  M.m00 * M.m00 + M.m10 * M.m10 + M.m20 * M.m20 = M.s * M.s ∧
  M.m01 * M.m01 + M.m11 * M.m11 + M.m21 * M.m21 = M.s * M.s ∧
  M.m02 * M.m02 + M.m12 * M.m12 + M.m22 * M.m22 = M.s * M.s ∧
  M.m00 * M.m01 + M.m10 * M.m11 + M.m20 * M.m21 = 0 ∧
  M.m00 * M.m02 + M.m10 * M.m12 + M.m20 * M.m22 = 0 ∧
  M.m01 * M.m02 + M.m11 * M.m12 + M.m21 * M.m22 = 0

/-- Validated proper rigid motion (`M^T M = s² I ∧ det(M) = +s³`). -/
def XformOrthoRigid (M : XformMat3Model) : Prop :=
  M.Bounded ∧ M.OrthoCols ∧ M.detInt = M.s * M.s * M.s

/-- Validated improper mirror/reflection (`M^T M = s² I ∧ det(M) = -s³`). -/
def XformOrthoMirror (M : XformMat3Model) : Prop :=
  M.Bounded ∧ M.OrthoCols ∧ M.detInt = -(M.s * M.s * M.s)

/-- Validated scaled orthogonal transform (either rigid `det = +s³` or mirror `det = -s³`). -/
def XformOrthoOk (M : XformMat3Model) : Prop :=
  XformOrthoRigid M ∨ XformOrthoMirror M

/-- Exact Z-axis Cayley rotation about center `(cx, cy, cz)` with rational half-angle `t = p/q`. -/
def xformMakeCayleyRotZ (p q cx cy cz : Int) : XformMat3Model :=
  let s  := p * p + q * q
  let cn := q * q - p * p
  let sn := 2 * p * q
  let tx := s * cx - (cn * cx - sn * cy)
  let ty := s * cy - (sn * cx + cn * cy)
  let _  := cz
  { m00 := cn, m01 := -sn, m02 := 0
    m10 := sn, m11 := cn,  m12 := 0
    m20 := 0,  m21 := 0,   m22 := s
    s := s, tx := tx, ty := ty, tz := 0
    detSign := 1, pad0 := 0, pad1 := 0 }

/-- Input validity predicate for `brep_xform_make_cayley_rot_z`. -/
def XformCayleyRotZValid (p q cx cy cz : Int) : Prop :=
  -xformCayleyBound ≤ p ∧ p ≤ xformCayleyBound ∧
  1 ≤ q ∧ q ≤ xformCayleyBound ∧
  xformInCoordBound cx ∧ xformInCoordBound cy ∧ xformInCoordBound cz ∧
  xformInCoordBound (xformMakeCayleyRotZ p q cx cy cz).tx ∧
  xformInCoordBound (xformMakeCayleyRotZ p q cx cy cz).ty

/-- Exact 3D Euler-Rodrigues / Cayley quaternion `SO(3)` rotation matrix (`s = w²+x²+y²+z²`). -/
def xformMakeCayleyQuat (w x y z : Int) : XformMat3Model :=
  let ww := w * w
  let xx := x * x
  let yy := y * y
  let zz := z * z
  { m00 := ww + xx - yy - zz, m01 := 2 * (x * y - w * z), m02 := 2 * (x * z + w * y)
    m10 := 2 * (x * y + w * z), m11 := ww - xx + yy - zz, m12 := 2 * (y * z - w * x)
    m20 := 2 * (x * z - w * y), m21 := 2 * (y * z + w * x), m22 := ww - xx - yy + zz
    s := ww + xx + yy + zz, tx := 0, ty := 0, tz := 0
    detSign := 1, pad0 := 0, pad1 := 0 }

/-- Input validity predicate for `brep_xform_make_cayley_quat`. -/
def XformCayleyQuatValid (w x y z : Int) : Prop :=
  -xformQuatBound ≤ w ∧ w ≤ xformQuatBound ∧
  -xformQuatBound ≤ x ∧ x ≤ xformQuatBound ∧
  -xformQuatBound ≤ y ∧ y ≤ xformQuatBound ∧
  -xformQuatBound ≤ z ∧ z ≤ xformQuatBound ∧
  0 < w * w + x * x + y * y + z * z

/-- Exact Householder reflection across `nx·x + ny·y + nz·z = d` (`M = n²I - 2nn^T`, `t = 2dn`). -/
def xformMakeMirrorPlane (nx ny nz d : Int) : XformMat3Model :=
  let n2 := nx * nx + ny * ny + nz * nz
  { m00 := n2 - 2 * nx * nx, m01 := -(2 * nx * ny),     m02 := -(2 * nx * nz)
    m10 := -(2 * ny * nx),   m11 := n2 - 2 * ny * ny,   m12 := -(2 * ny * nz)
    m20 := -(2 * nz * nx),   m21 := -(2 * nz * ny),     m22 := n2 - 2 * nz * nz
    s := n2, tx := 2 * d * nx, ty := 2 * d * ny, tz := 2 * d * nz
    detSign := -1, pad0 := 0, pad1 := 0 }

/-- Input validity predicate for `brep_xform_make_mirror_plane`. -/
def XformMirrorPlaneValid (nx ny nz d : Int) : Prop :=
  -xformCayleyBound ≤ nx ∧ nx ≤ xformCayleyBound ∧
  -xformCayleyBound ≤ ny ∧ ny ≤ xformCayleyBound ∧
  -xformCayleyBound ≤ nz ∧ nz ≤ xformCayleyBound ∧
  0 < nx * nx + ny * ny + nz * nz ∧
  nx * nx + ny * ny + nz * nz ≤ xformMirrorNormSqBound ∧
  xformInCoordBound d ∧
  xformInCoordBound (2 * d * nx) ∧
  xformInCoordBound (2 * d * ny) ∧
  xformInCoordBound (2 * d * nz)

/-- Exact integer affine composition `a ∘ b`: `M = A B`, `s = a.s · b.s`, `t = A b.t + b.s a.t`. -/
def xformComposeMat (a b : XformMat3Model) (detSign : Int) : XformMat3Model :=
  { m00 := a.m00 * b.m00 + a.m01 * b.m10 + a.m02 * b.m20
    m01 := a.m00 * b.m01 + a.m01 * b.m11 + a.m02 * b.m21
    m02 := a.m00 * b.m02 + a.m01 * b.m12 + a.m02 * b.m22
    m10 := a.m10 * b.m00 + a.m11 * b.m10 + a.m12 * b.m20
    m11 := a.m10 * b.m01 + a.m11 * b.m11 + a.m12 * b.m21
    m12 := a.m10 * b.m02 + a.m11 * b.m12 + a.m12 * b.m22
    m20 := a.m20 * b.m00 + a.m21 * b.m10 + a.m22 * b.m20
    m21 := a.m20 * b.m01 + a.m21 * b.m11 + a.m22 * b.m21
    m22 := a.m20 * b.m02 + a.m21 * b.m12 + a.m22 * b.m22
    s   := a.s * b.s
    tx  := a.m00 * b.tx + a.m01 * b.ty + a.m02 * b.tz + b.s * a.tx
    ty  := a.m10 * b.tx + a.m11 * b.ty + a.m12 * b.tz + b.s * a.ty
    tz  := a.m20 * b.tx + a.m21 * b.ty + a.m22 * b.tz + b.s * a.tz
    detSign := detSign, pad0 := 0, pad1 := 0 }

/-- Composition validity: both inputs orthogonal and composed scale/entries/translation bounded. -/
def XformComposeValid (a b : XformMat3Model) : Prop :=
  XformOrthoOk a ∧ XformOrthoOk b ∧ (xformComposeMat a b 1).Bounded

/-! ## 4. Vertex, Plane, & Closed Half-Edge Shell Transformation Models -/

/-- Validated normalized integer-grid input vertex (`|x,y,z| ≤ 2^18`, `w = 1`). -/
def XformVertWf (v : XformVertModel) : Prop :=
  xformInCoordBound v.x ∧ xformInCoordBound v.y ∧ xformInCoordBound v.z ∧ v.w = 1

/-- Validated array of input vertices. -/
def XformVertsWf (vs : List XformVertModel) : Prop :=
  vs.length ≤ xformMaxCount ∧ ∀ (i : Nat) (hi : i < vs.length), XformVertWf (vs[i]'hi)

/-- Validated normalized input plane (`|a,b,c| ≤ 2^18`, non-zero normal, `scale = 1`, `d`
bounded). -/
def XformPlaneWf (scaled : Bool) (pl : XformPlaneModel) : Prop :=
  xformInCoordBound pl.a ∧ xformInCoordBound pl.b ∧ xformInCoordBound pl.c ∧
  (pl.a ≠ 0 ∨ pl.b ≠ 0 ∨ pl.c ≠ 0) ∧
  (if scaled then xformInPlaneD26Bound pl.d else xformInPlaneD38Bound pl.d) ∧
  pl.scale = 1

/-- Validated array of input planes. -/
def XformPlanesWf (scaled : Bool) (pls : List XformPlaneModel) : Prop :=
  pls.length ≤ xformMaxCount ∧ ∀ (i : Nat) (hi : i < pls.length), XformPlaneWf scaled (pls[i]'hi)

/-- Apply exact scaled affine transform `M` to vertex `v`: `(M v + t, s)`. -/
def xformApplyVert (M : XformMat3Model) (v : XformVertModel) : XformVertModel :=
  { x := M.m00 * v.x + M.m01 * v.y + M.m02 * v.z + M.tx
    y := M.m10 * v.x + M.m11 * v.y + M.m12 * v.z + M.ty
    z := M.m20 * v.x + M.m21 * v.y + M.m22 * v.z + M.tz
    w := M.s }

/-- Apply exact scaled affine transform `M` to outward plane `pl` with `TopoName` lineage tags. -/
def xformApplyPlane (M : XformMat3Model) (instId mirFlip : Nat)
    (pl : XformPlaneModel) : XformPlaneModel :=
  let na := M.m00 * pl.a + M.m01 * pl.b + M.m02 * pl.c
  let nb := M.m10 * pl.a + M.m11 * pl.b + M.m12 * pl.c
  let nc := M.m20 * pl.a + M.m21 * pl.b + M.m22 * pl.c
  { a := na, b := nb, c := nc
    d := M.s * M.s * pl.d - (na * M.tx + nb * M.ty + nc * M.tz)
    scale := M.s
    instanceId := instId
    srcFaceId := pl.srcFaceId
    mirrorFlip := mirFlip }

/-- Apply pure integer shift `(sx, sy, sz)` to vertex `v`. -/
def xformShiftVert (sx sy sz : Int) (v : XformVertModel) : XformVertModel :=
  { x := v.x + sx, y := v.y + sy, z := v.z + sz, w := 1 }

/-- Apply pure integer shift `(sx, sy, sz)` to plane `pl` with `TopoName` instance tag `instId`. -/
def xformShiftPlane (sx sy sz : Int) (instId : Nat) (pl : XformPlaneModel) : XformPlaneModel :=
  { a := pl.a, b := pl.b, c := pl.c
    d := pl.d - (pl.a * sx + pl.b * sy + pl.c * sz)
    scale := 1
    instanceId := instId
    srcFaceId := pl.srcFaceId
    mirrorFlip := 0 }

/-- Closed watertight 2-manifold half-edge table predicate (`XformShellWatertight`). -/
def XformShellWatertight (hes : List XformHeModel) (nVerts nFaces nEdges : Nat) : Prop :=
  0 < hes.length ∧ hes.length ≤ xformMaxCount ∧
  0 < nVerts ∧ nVerts ≤ xformMaxCount ∧
  0 < nFaces ∧ nFaces ≤ xformMaxCount ∧
  0 < nEdges ∧ nEdges ≤ xformMaxCount ∧
  ∀ (i : Nat) (hi : i < hes.length),
    let h := hes[i]'hi
    h.v0 < nVerts ∧ h.v1 < nVerts ∧ h.v0 ≠ h.v1 ∧
    h.face < nFaces ∧ h.edge < nEdges ∧
    ∃ (htw : h.twin < hes.length) (hnx : h.next < hes.length) (hpv : h.prev < hes.length),
      h.twin ≠ i ∧ h.next ≠ i ∧ h.prev ≠ i ∧
      (hes[h.twin]'htw).twin = i ∧
      (hes[h.twin]'htw).v0 = h.v1 ∧
      (hes[h.twin]'htw).v1 = h.v0 ∧
      (hes[h.twin]'htw).edge = h.edge ∧
      (hes[h.next]'hnx).prev = i ∧
      (hes[h.prev]'hpv).next = i ∧
      (hes[h.next]'hnx).v0 = h.v1 ∧
      (hes[h.next]'hnx).face = h.face

/-- Emit one transformed half-edge shifted by `(vOff, fOff, heOff, eOff)`, reversing every
face cycle (`v0 ↔ v1`, `next ↔ prev`) when `mirror = true` (`det = -s³`). -/
def xformEmitHe (vOff fOff heOff eOff : Nat) (mirror : Bool) (h : XformHeModel) : XformHeModel :=
  if mirror then
    { v0 := h.v1 + vOff, v1 := h.v0 + vOff
      twin := h.twin + heOff, next := h.prev + heOff, prev := h.next + heOff
      face := h.face + fOff, edge := h.edge + eOff, flags := 1 }
  else
    { v0 := h.v0 + vOff, v1 := h.v1 + vOff
      twin := h.twin + heOff, next := h.next + heOff, prev := h.prev + heOff
      face := h.face + fOff, edge := h.edge + eOff, flags := 0 }

/-- Emit one copy `copyIdx` of half-edge table `hes` for shell strides `(nV, nF, nE)`. -/
def xformEmitHeCopy (hes : List XformHeModel) (nV nF nE copyIdx : Nat)
    (mirror : Bool) : List XformHeModel :=
  hes.map (xformEmitHe (copyIdx * nV) (copyIdx * nF) (copyIdx * hes.length) (copyIdx * nE) mirror)

/-- Linear-array output vertices across copies `0 .. nCopies - 1`. -/
def xformLinearArrayVerts (vs : List XformVertModel) (dx dy dz : Int) :
    Nat → List XformVertModel
  | 0 => []
  | k + 1 =>
      xformLinearArrayVerts vs dx dy dz k ++
      vs.map (xformShiftVert ((k : Int) * dx) ((k : Int) * dy) ((k : Int) * dz))

/-- Linear-array output planes across copies `0 .. nCopies - 1`. -/
def xformLinearArrayPlanes (pls : List XformPlaneModel) (dx dy dz : Int) :
    Nat → List XformPlaneModel
  | 0 => []
  | k + 1 =>
      xformLinearArrayPlanes pls dx dy dz k ++
      pls.map (xformShiftPlane ((k : Int) * dx) ((k : Int) * dy) ((k : Int) * dz) k)

/-- Disjoint-ID arrayed half-edges across copies `0 .. nCopies - 1` (shared by linear & polar). -/
def xformArrayHes (hes : List XformHeModel) (nV nF nE : Nat) : Nat → List XformHeModel
  | 0 => []
  | k + 1 => xformArrayHes hes nV nF nE k ++ xformEmitHeCopy hes nV nF nE k false

/-- Polar-array output vertices across `mats[0 .. k - 1]`. -/
def xformPolarArrayVerts (vs : List XformVertModel) :
    List XformMat3Model → List XformVertModel
  | [] => []
  | m :: ms => vs.map (xformApplyVert m) ++ xformPolarArrayVerts vs ms

/-- Polar-array output planes across `mats[0 .. n - 1]` starting at instance index `idx`. -/
def xformPolarArrayPlanes (pls : List XformPlaneModel) (idx : Nat) :
    List XformMat3Model → List XformPlaneModel
  | [] => []
  | m :: ms => pls.map (xformApplyPlane m idx 0) ++ xformPolarArrayPlanes pls (idx + 1) ms

/-- Linear-array step & copy-count validity predicate. -/
def XformLinearArrayStepValid (dx dy dz : Int) (nCopies : Nat) : Prop :=
  1 ≤ nCopies ∧ nCopies ≤ xformMaxCopies ∧
  xformInCoordBound dx ∧ xformInCoordBound dy ∧ xformInCoordBound dz ∧
  (1 < nCopies → dx ≠ 0 ∨ dy ≠ 0 ∨ dz ≠ 0) ∧
  xformInCoordBound (((nCopies - 1 : Nat) : Int) * dx) ∧
  xformInCoordBound (((nCopies - 1 : Nat) : Int) * dy) ∧
  xformInCoordBound (((nCopies - 1 : Nat) : Int) * dz)

/-- Polar-array matrix list validity: `1 ≤ n ≤ xformMaxCopies` and every matrix is proper rigid. -/
def XformPolarMatsValid (mats : List XformMat3Model) : Prop :=
  1 ≤ mats.length ∧ mats.length ≤ xformMaxCopies ∧
  ∀ (k : Nat) (hk : k < mats.length), XformOrthoRigid (mats[k]'hk)

/-- True iff at least one matrix in `mats` has `s ≠ 1`. -/
def xformAnyScaled (mats : List XformMat3Model) : Bool :=
  mats.any fun m => decide (m.s ≠ 1)

/-! ## 5. Exact `CReal³` / `Set3` & `BRepRef` / `WatertightSheets` Semantics -/

/-- Real `3×3` matrix `Q = (1 / s) • M` over `CReal`. -/
noncomputable def xformMat3ToReal (M : XformMat3Model) : Mat3Real :=
  let sR : CReal := CReal.ofRat (M.s : Rat)
  { r00 := CReal.ofRat (M.m00 : Rat) / sR
    r01 := CReal.ofRat (M.m01 : Rat) / sR
    r02 := CReal.ofRat (M.m02 : Rat) / sR
    r10 := CReal.ofRat (M.m10 : Rat) / sR
    r11 := CReal.ofRat (M.m11 : Rat) / sR
    r12 := CReal.ofRat (M.m12 : Rat) / sR
    r20 := CReal.ofRat (M.m20 : Rat) / sR
    r21 := CReal.ofRat (M.m21 : Rat) / sR
    r22 := CReal.ofRat (M.m22 : Rat) / sR }

/-- Real translation vector `τ = (1 / s) • t` over `CReal³`. -/
noncomputable def xformTransToReal (M : XformMat3Model) : Pt3Real :=
  let sR : CReal := CReal.ofRat (M.s : Rat)
  (CReal.ofRat (M.tx : Rat) / sR,
   CReal.ofRat (M.ty : Rat) / sR,
   CReal.ofRat (M.tz : Rat) / sR)

/-- Exact real affine action `x ↦ (M / s) x + (t / s)` over `CReal³`. -/
noncomputable def xformApplyReal (M : XformMat3Model) (p : Pt3Real) : Pt3Real :=
  affineApply3 (xformMat3ToReal M) (xformTransToReal M) p

/-- Exact real point `(x/w, y/w, z/w) ∈ CReal³` denoted by a homogeneous `XformVertModel`. -/
noncomputable def xformVertToReal (v : XformVertModel) : Pt3Real :=
  let wR : CReal := CReal.ofRat (v.w : Rat)
  (CReal.ofRat (v.x : Rat) / wR,
   CReal.ofRat (v.y : Rat) / wR,
   CReal.ofRat (v.z : Rat) / wR)

/-- Exact real plane evaluation `a·(scale·x) + b·(scale·y) + c·(scale·z) + d` over `CReal`. -/
noncomputable def xformPlaneEvalReal (pl : XformPlaneModel) (p : Pt3Real) : CReal :=
  let sc : CReal := CReal.ofRat (pl.scale : Rat)
  CReal.ofRat (pl.a : Rat) * (sc * p.1) +
  CReal.ofRat (pl.b : Rat) * (sc * p.2.1) +
  CReal.ofRat (pl.c : Rat) * (sc * p.2.2) +
  CReal.ofRat (pl.d : Rat)

/-- Exact closed half-space `Set3` denoted by `XformPlaneModel` (`eval ≤ 0`). -/
def XformHalfSpaceSet3 (pl : XformPlaneModel) : Set3 :=
  fun p => xformPlaneEvalReal pl p ≤ (0 : CReal)

/-- Exact finite `nCopies`-fold linear array union `⋃_{k=0}^{n-1} (S + k·step)` in `Set3`. -/
def LinearArraySet3 (step : Pt3Real) (nCopies : Nat) (S : Set3) : Set3 :=
  fun p => ∃ k : Nat, k < nCopies ∧
    TransformSet3 mat3Id (pt3Scale (CReal.ofRat (Int.ofNat k)) step) S p

/-- Exact finite polar array union `⋃_{k < mats.length} T_{mats[k]}(S)` in `Set3`. -/
def PolarMatsArraySet3 (mats : List XformMat3Model) (S : Set3) : Set3 :=
  fun p => ∃ (k : Nat) (hk : k < mats.length),
    TransformSet3 (xformMat3ToReal (mats[k]'hk)) (xformTransToReal (mats[k]'hk)) S p

/-- Affine transform of a weighted Bézier control point `CtrlPt4`. -/
noncomputable def xformCtrlPt4 (R : Mat3Real) (t : Pt3Real) (c : CtrlPt4) : CtrlPt4 :=
  let p' := affineApply3 R t (c.x, c.y, c.z)
  { x := p'.1, y := p'.2.1, z := p'.2.2, w := c.w }

/-- Affine transform of a `RatBezierPatch` (preserves degree and positive weights). -/
noncomputable def xformRatBezierPatch (R : Mat3Real) (t : Pt3Real)
    (P : RatBezierPatch) : RatBezierPatch :=
  { degU := P.degU, degV := P.degV, ctrl := fun i j => xformCtrlPt4 R t (P.ctrl i j) }

/-- Affine transform of a `TrimmedFaceRef`. -/
noncomputable def xformTrimmedFaceRef (R : Mat3Real) (t : Pt3Real)
    (f : TrimmedFaceRef) : TrimmedFaceRef :=
  { patch := xformRatBezierPatch R t f.patch
    implEval := fun p => f.implEval (affineInvApply3 R t p)
    inUvDom := f.inUvDom
    outNormal := fun p => mat3MulVec R (f.outNormal (affineInvApply3 R t p)) }

/-- Reverse a `HalfEdgeRef` cycle for `det = -1` mirror (`src ↔ dst`, `next ↔ prev`). -/
def mirrorHalfEdgeRef (h : HalfEdgeRef) : HalfEdgeRef :=
  { h with
    srcVert := h.dstVert
    dstVert := h.srcVert
    geomVertS := h.geomVertD
    geomVertD := h.geomVertS
    next := h.prev
    prev := h.next }

/-- Transform a `SheetRef` under `(R, t)` with optional `det = -1` half-edge reversal. -/
noncomputable def xformSheetRef (R : Mat3Real) (t : Pt3Real) (mirror : Bool)
    (s : SheetRef) : SheetRef :=
  { numTopoVerts := s.numTopoVerts
    numTopoEdges := s.numTopoEdges
    numInnerRings := s.numInnerRings
    halfEdges := if mirror then s.halfEdges.map mirrorHalfEdgeRef else s.halfEdges
    faces := s.faces.map (xformTrimmedFaceRef R t) }

/-- Transform a full `BRepRef` under `(R, t)` with optional `det = -1` half-edge reversal. -/
noncomputable def xformBRepRef (R : Mat3Real) (t : Pt3Real) (mirror : Bool)
    (B : BRepRef) : BRepRef :=
  { geomVerts := B.geomVerts.map (affineApply3 R t)
    sheets := B.sheets.map (xformSheetRef R t mirror) }

/-- Shift `geomVertS`/`geomVertD` of a `HalfEdgeRef` by `gvOff` for multi-copy arrays. -/
def shiftHalfEdgeRefGeomVert (gvOff : Nat) (h : HalfEdgeRef) : HalfEdgeRef :=
  { h with geomVertS := h.geomVertS + gvOff, geomVertD := h.geomVertD + gvOff }

/-- Transform & shift a `SheetRef` for copy `copyIdx` in a multi-copy `BRepRef` array. -/
noncomputable def xformArraySheetRef (R : Mat3Real) (t : Pt3Real) (gvOff : Nat)
    (s : SheetRef) : SheetRef :=
  { numTopoVerts := s.numTopoVerts
    numTopoEdges := s.numTopoEdges
    numInnerRings := s.numInnerRings
    halfEdges := s.halfEdges.map (shiftHalfEdgeRefGeomVert gvOff)
    faces := s.faces.map (xformTrimmedFaceRef R t) }

/-- Linear-array `BRepRef` with `nCopies` translated watertight copies. -/
noncomputable def linearArrayBRepRef (step : Pt3Real) (B : BRepRef) : Nat → BRepRef
  | 0 => { geomVerts := [], sheets := [] }
  | k + 1 =>
      let prev := linearArrayBRepRef step B k
      let tk := pt3Scale (CReal.ofRat (Int.ofNat k)) step
      { geomVerts := prev.geomVerts ++ B.geomVerts.map (affineApply3 mat3Id tk)
        sheets :=
          prev.sheets ++ B.sheets.map (xformArraySheetRef mat3Id tk (k * B.geomVerts.length)) }

/-- Polar-array `BRepRef` with `mats.length` rotated watertight copies. -/
noncomputable def polarArrayBRepRef (B : BRepRef) (idx : Nat) : List XformMat3Model → BRepRef
  | [] => { geomVerts := [], sheets := [] }
  | m :: ms =>
      let rest := polarArrayBRepRef B (idx + 1) ms
      let R := xformMat3ToReal m
      let t := xformTransToReal m
      { geomVerts := B.geomVerts.map (affineApply3 R t) ++ rest.geomVerts
        sheets := B.sheets.map (xformArraySheetRef R t (idx * B.geomVerts.length)) ++ rest.sheets }

end

end LeanQbe.T.Examples.BRep.Ref

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range, Read-Only, & Separation-Logic Heap Predicates -/

/-- Exact signed 64-bit two's-complement representability (`[-2^63, 2^63 - 1]`). -/
@[expose] public def xformInI64Range (v : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63

/-- All 16 `i64` fields of an `XformMat3Model` lie in signed 64-bit range. -/
@[expose] public def XformMat3InI64 (M : XformMat3Model) : Prop :=
  xformInI64Range M.m00 ∧ xformInI64Range M.m01 ∧ xformInI64Range M.m02 ∧
  xformInI64Range M.m10 ∧ xformInI64Range M.m11 ∧ xformInI64Range M.m12 ∧
  xformInI64Range M.m20 ∧ xformInI64Range M.m21 ∧ xformInI64Range M.m22 ∧
  xformInI64Range M.s ∧ xformInI64Range M.tx ∧ xformInI64Range M.ty ∧
  xformInI64Range M.tz ∧ xformInI64Range M.detSign ∧
  xformInI64Range M.pad0 ∧ xformInI64Range M.pad1

/-- Word list encoding a 128-byte `BrepXformMat3`. -/
@[expose] public def xformMat3Words (M : XformMat3Model) : List (BitVec 64) :=
  [ BitVec.ofInt 64 M.m00, BitVec.ofInt 64 M.m01, BitVec.ofInt 64 M.m02
  , BitVec.ofInt 64 M.m10, BitVec.ofInt 64 M.m11, BitVec.ofInt 64 M.m12
  , BitVec.ofInt 64 M.m20, BitVec.ofInt 64 M.m21, BitVec.ofInt 64 M.m22
  , BitVec.ofInt 64 M.s, BitVec.ofInt 64 M.tx, BitVec.ofInt 64 M.ty
  , BitVec.ofInt 64 M.tz, BitVec.ofInt 64 M.detSign
  , BitVec.ofInt 64 M.pad0, BitVec.ofInt 64 M.pad1 ]

/-- Read-only 128-byte `BrepXformMat3` at `p`. -/
@[expose] public def XformMat3RoAt (p : BitVec 64) (M : XformMat3Model) (m : Mem 64) : Prop :=
  XformMat3InI64 M ∧
  loadVal m i64 p = some (BitVec.ofInt 64 M.m00) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 M.m01) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 M.m02) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 M.m10) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 M.m11) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 M.m12) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 M.m20) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofInt 64 M.m21) ∧
  loadVal m i64 (p + 64#64) = some (BitVec.ofInt 64 M.m22) ∧
  loadVal m i64 (p + 72#64) = some (BitVec.ofInt 64 M.s) ∧
  loadVal m i64 (p + 80#64) = some (BitVec.ofInt 64 M.tx) ∧
  loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 M.ty) ∧
  loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 M.tz) ∧
  loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 M.detSign) ∧
  loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 M.pad0) ∧
  loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 M.pad1)

/-- Contiguous read-only array of `BrepXformMat3` records (stride `128`). -/
@[expose] public def XformMat3RoArrayAt (base : BitVec 64) (mats : List XformMat3Model)
    (m : Mem 64) : Prop :=
  mats.length < 2 ^ 56 ∧
  ∀ (i : Nat) (hi : i < mats.length),
    XformMat3RoAt (base + BitVec.ofNat 64 (128 * i)) (mats[i]'hi) m

/-- Owned separation-logic 128-byte `BrepXformMat3` at `p`. -/
@[expose] public def XformMat3At (p : BitVec 64) (M : XformMat3Model) : Mem 64 → Prop :=
  fun m => XformMat3InI64 M ∧ array64 p (xformMat3Words M) m

/-- Writable uninitialized 128-byte `BrepXformMat3` slot at `p`. -/
@[expose] public def XformMat3Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 16 ∧ array64 p ws m

/-- Read-only 32-byte `BrepXformVert` at `p`. -/
@[expose] public def XformVertRoAt (p : BitVec 64) (v : XformVertModel) (m : Mem 64) : Prop :=
  xformInI64Range v.x ∧ xformInI64Range v.y ∧ xformInI64Range v.z ∧ xformInI64Range v.w ∧
  loadVal m i64 p = some (BitVec.ofInt 64 v.x) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 v.y) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 v.z) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 v.w)

/-- Contiguous read-only array of `BrepXformVert` records (stride `32`). -/
@[expose] public def XformVertRoArrayAt (base : BitVec 64) (vs : List XformVertModel)
    (m : Mem 64) : Prop :=
  vs.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < vs.length),
    XformVertRoAt (base + BitVec.ofNat 64 (32 * i)) (vs[i]'hi) m

/-- Owned separation-logic 32-byte `BrepXformVert` at `p`. -/
@[expose] public def XformVertAt (p : BitVec 64) (v : XformVertModel) : Mem 64 → Prop :=
  fun m =>
    xformInI64Range v.x ∧ xformInI64Range v.y ∧ xformInI64Range v.z ∧ xformInI64Range v.w ∧
    array64 p [BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y,
               BitVec.ofInt 64 v.z, BitVec.ofInt 64 v.w] m

/-- Writable uninitialized 32-byte `BrepXformVert` slot at `p`. -/
@[expose] public def XformVertSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m

/-- Owned contiguous array of `BrepXformVert` records (stride `32`). -/
@[expose] public def XformVertArrayAt (p : BitVec 64) : List XformVertModel → Mem 64 → Prop
  | [] => emp
  | v :: rest => XformVertAt p v ⋆ XformVertArrayAt (p + 32#64) rest

/-- Owned contiguous writable array of `n` `BrepXformVert` slots (stride `32`). -/
@[expose] public def XformVertSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => XformVertSlot p ⋆ XformVertSlots (p + 32#64) n

/-- Read-only 64-byte `BrepXformPlane` at `p`. -/
@[expose] public def XformPlaneRoAt (p : BitVec 64) (pl : XformPlaneModel) (m : Mem 64) : Prop :=
  xformInI64Range pl.a ∧ xformInI64Range pl.b ∧ xformInI64Range pl.c ∧
  xformInI64Range pl.d ∧ xformInI64Range pl.scale ∧
  pl.instanceId < 2 ^ 64 ∧ pl.srcFaceId < 2 ^ 64 ∧ pl.mirrorFlip < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 pl.a) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 pl.b) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 pl.c) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 pl.d) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 pl.scale) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 pl.instanceId) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 pl.srcFaceId) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 pl.mirrorFlip)

/-- Contiguous read-only array of `BrepXformPlane` records (stride `64`). -/
@[expose] public def XformPlaneRoArrayAt (base : BitVec 64) (pls : List XformPlaneModel)
    (m : Mem 64) : Prop :=
  pls.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < pls.length),
    XformPlaneRoAt (base + BitVec.ofNat 64 (64 * i)) (pls[i]'hi) m

/-- Owned separation-logic 64-byte `BrepXformPlane` at `p`. -/
@[expose] public def XformPlaneAt (p : BitVec 64) (pl : XformPlaneModel) : Mem 64 → Prop :=
  fun m =>
    xformInI64Range pl.a ∧ xformInI64Range pl.b ∧ xformInI64Range pl.c ∧
    xformInI64Range pl.d ∧ xformInI64Range pl.scale ∧
    pl.instanceId < 2 ^ 64 ∧ pl.srcFaceId < 2 ^ 64 ∧ pl.mirrorFlip < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofInt 64 pl.a, BitVec.ofInt 64 pl.b
      , BitVec.ofInt 64 pl.c, BitVec.ofInt 64 pl.d
      , BitVec.ofInt 64 pl.scale, BitVec.ofNat 64 pl.instanceId
      , BitVec.ofNat 64 pl.srcFaceId, BitVec.ofNat 64 pl.mirrorFlip ] m

/-- Writable uninitialized 64-byte `BrepXformPlane` slot at `p`. -/
@[expose] public def XformPlaneSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous array of `BrepXformPlane` records (stride `64`). -/
@[expose] public def XformPlaneArrayAt (p : BitVec 64) : List XformPlaneModel → Mem 64 → Prop
  | [] => emp
  | pl :: rest => XformPlaneAt p pl ⋆ XformPlaneArrayAt (p + 64#64) rest

/-- Owned contiguous writable array of `n` `BrepXformPlane` slots (stride `64`). -/
@[expose] public def XformPlaneSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => XformPlaneSlot p ⋆ XformPlaneSlots (p + 64#64) n

/-- Read-only 64-byte `BrepXformHe` at `p`. -/
@[expose] public def XformHeRoAt (p : BitVec 64) (h : XformHeModel) (m : Mem 64) : Prop :=
  h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
  h.prev < 2 ^ 64 ∧ h.face < 2 ^ 64 ∧ h.edge < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 h.v0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 h.v1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.twin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.next) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.prev) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.face) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.edge) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.flags)

/-- Contiguous read-only array of `BrepXformHe` records (stride `64`). -/
@[expose] public def XformHeRoArrayAt (base : BitVec 64) (hes : List XformHeModel)
    (m : Mem 64) : Prop :=
  hes.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < hes.length),
    XformHeRoAt (base + BitVec.ofNat 64 (64 * i)) (hes[i]'hi) m

/-- Owned separation-logic 64-byte `BrepXformHe` at `p`. -/
@[expose] public def XformHeAt (p : BitVec 64) (h : XformHeModel) : Mem 64 → Prop :=
  fun m =>
    h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
    h.prev < 2 ^ 64 ∧ h.face < 2 ^ 64 ∧ h.edge < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧
    array64 p
      [ BitVec.ofNat 64 h.v0, BitVec.ofNat 64 h.v1
      , BitVec.ofNat 64 h.twin, BitVec.ofNat 64 h.next
      , BitVec.ofNat 64 h.prev, BitVec.ofNat 64 h.face
      , BitVec.ofNat 64 h.edge, BitVec.ofNat 64 h.flags ] m

/-- Writable uninitialized 64-byte `BrepXformHe` slot at `p`. -/
@[expose] public def XformHeSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m

/-- Owned contiguous array of `BrepXformHe` records (stride `64`). -/
@[expose] public def XformHeArrayAt (p : BitVec 64) : List XformHeModel → Mem 64 → Prop
  | [] => emp
  | h :: rest => XformHeAt p h ⋆ XformHeArrayAt (p + 64#64) rest

/-- Owned contiguous writable array of `n` `BrepXformHe` slots (stride `64`). -/
@[expose] public def XformHeSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => XformHeSlot p ⋆ XformHeSlots (p + 64#64) n

/-- Read-only 64-byte `BrepXformShellIn` header pointing to `verts`, `planes`, `hes`. -/
@[expose] public def XformShellInRoAt (p : BitVec 64)
    (verts : List XformVertModel) (planes : List XformPlaneModel)
    (hes : List XformHeModel) (nEdges : Nat) (m : Mem 64) : Prop :=
  ∃ (vPtr pPtr hPtr : BitVec 64) (pad : Nat),
    nEdges < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    loadVal m i64 p = some vPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 verts.length) ∧
    loadVal m i64 (p + 16#64) = some pPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 planes.length) ∧
    loadVal m i64 (p + 32#64) = some hPtr ∧
    loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 hes.length) ∧
    loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 nEdges) ∧
    loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 pad) ∧
    XformVertRoArrayAt vPtr verts m ∧
    XformPlaneRoArrayAt pPtr planes m ∧
    XformHeRoArrayAt hPtr hes m

/-- Owned 96-byte `BrepXformShellOut` header at `p`. -/
@[expose] public def XformShellOutAt (p vPtr pPtr hPtr : BitVec 64)
    (capV nV capF nF capH nH nE : Nat) (detSign : Int) (pad : Nat) : Mem 64 → Prop :=
  fun m =>
    capV < 2 ^ 64 ∧ nV < 2 ^ 64 ∧ capF < 2 ^ 64 ∧ nF < 2 ^ 64 ∧
    capH < 2 ^ 64 ∧ nH < 2 ^ 64 ∧ nE < 2 ^ 64 ∧ xformInI64Range detSign ∧ pad < 2 ^ 64 ∧
    array64 p
      [ vPtr, BitVec.ofNat 64 capV, BitVec.ofNat 64 nV
      , pPtr, BitVec.ofNat 64 capF, BitVec.ofNat 64 nF
      , hPtr, BitVec.ofNat 64 capH, BitVec.ofNat 64 nH
      , BitVec.ofNat 64 nE, BitVec.ofInt 64 detSign, BitVec.ofNat 64 pad ] m

/-! ## 2. Phase 6 Wave P6-1 `XformProd` `Spec.XFree` Contracts (`17` Functions) -/

/-- Helper 1: `brep_xform_mat_det_sign(mat) -> {0, 1, 2}` (`1=rigid`, `2=mirror`, `0=invalid`). -/
@[expose] public def brepXformMatDetSignSpec : Spec [i64] [i64] :=
  fun (matPtr, ()) m Q _ =>
    ∃ (mat : XformMat3Model),
      XformMat3RoAt matPtr mat m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
        (rc = 1#64 ↔ XformOrthoRigid mat) →
        (rc = 2#64 ↔ XformOrthoMirror mat) →
        (rc = 0#64 ↔ ¬ XformOrthoOk mat) →
        Q (rc, ()) m

/-- 1. `brep_xform_check_ortho_mat(mat, det_sign_out) -> {1, 6}`. -/
@[expose] public def brepXformCheckOrthoMatSpec : Spec [i64, i64] [i64] :=
  fun (matPtr, detPtr, ()) m Q _ =>
    ∃ (mat : XformMat3Model) (oldDet : BitVec 64) (R : Mem 64 → Prop),
      (cell64 detPtr oldDet ⋆ R) m ∧
      (∀ mR, R mR → XformMat3RoAt matPtr mat mR) ∧
      ∀ (rc : BitVec 64) (ds : Int) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ XformOrthoOk mat) →
        (XformOrthoRigid mat → ds = 1) →
        (XformOrthoMirror mat → ds = -1) →
        (¬ XformOrthoOk mat → ds = 0) →
        (cell64 detPtr (BitVec.ofInt 64 ds) ⋆ R) m' →
        Q (rc, ()) m'

/-- 2. `brep_xform_make_cayley_rot_z(p, q, cx, cy, cz, out) -> {1, 6}`. -/
@[expose] public def brepXformMakeCayleyRotZSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pBv, qBv, cxBv, cyBv, czBv, outPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (XformMat3Slot outPtr ⋆ R) m ∧
      let p := pBv.toInt; let q := qBv.toInt
      let cx := cxBv.toInt; let cy := cyBv.toInt; let cz := czBv.toInt
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ XformCayleyRotZValid p q cx cy cz) →
        (rc = 1#64 → (XformMat3At outPtr (xformMakeCayleyRotZ p q cx cy cz) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- 3. `brep_xform_make_cayley_quat(w, x, y, z, out) -> {1, 6}`. -/
@[expose] public def brepXformMakeCayleyQuatSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (wBv, xBv, yBv, zBv, outPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (XformMat3Slot outPtr ⋆ R) m ∧
      let w := wBv.toInt; let x := xBv.toInt; let y := yBv.toInt; let z := zBv.toInt
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ XformCayleyQuatValid w x y z) →
        (rc = 1#64 → (XformMat3At outPtr (xformMakeCayleyQuat w x y z) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- 4. `brep_xform_make_mirror_plane(nx, ny, nz, d, out) -> {1, 6}`. -/
@[expose] public def brepXformMakeMirrorPlaneSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (nxBv, nyBv, nzBv, dBv, outPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (XformMat3Slot outPtr ⋆ R) m ∧
      let nx := nxBv.toInt; let ny := nyBv.toInt; let nz := nzBv.toInt; let d := dBv.toInt
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ XformMirrorPlaneValid nx ny nz d) →
        (rc = 1#64 → (XformMat3At outPtr (xformMakeMirrorPlane nx ny nz d) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- 5. `brep_xform_compose_mat(a, b, out) -> {1, 6}`. -/
@[expose] public def brepXformComposeMatSpec : Spec [i64, i64, i64] [i64] :=
  fun (aPtr, bPtr, outPtr, ()) m Q _ =>
    ∃ (a b : XformMat3Model) (R : Mem 64 → Prop),
      (XformMat3Slot outPtr ⋆ R) m ∧
      (∀ mR, R mR → XformMat3RoAt aPtr a mR ∧ XformMat3RoAt bPtr b mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ XformComposeValid a b) →
        (rc = 1#64 →
          ∃ ds : Int,
            ((XformOrthoRigid a ∧ XformOrthoRigid b ∨ XformOrthoMirror a ∧ XformOrthoMirror b) →
              ds = 1) ∧
            ((XformOrthoRigid a ∧ XformOrthoMirror b ∨ XformOrthoMirror a ∧ XformOrthoRigid b) →
              ds = -1) ∧
            (XformMat3At outPtr (xformComposeMat a b ds) ⋆ R) m') →
        (rc = 6#64 → m' = m) →
        Q (rc, ()) m'

/-- Helper 2: `brep_xform_check_verts_wf(verts, n_verts) -> {1, 6}`. -/
@[expose] public def brepXformCheckVertsWfSpec : Spec [i64, i64] [i64] :=
  fun (vPtr, nVBv, ()) m Q _ =>
    ∃ (vs : List XformVertModel),
      nVBv = BitVec.ofNat 64 vs.length ∧
      XformVertRoArrayAt vPtr vs m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ XformVertsWf vs) →
        Q (rc, ()) m

/-- Helper 3: `brep_xform_check_planes_wf(planes, n_faces, scaled) -> {1, 6}`. -/
@[expose] public def brepXformCheckPlanesWfSpec : Spec [i64, i64, i64] [i64] :=
  fun (pPtr, nFBv, scBv, ()) m Q _ =>
    ∃ (pls : List XformPlaneModel),
      nFBv = BitVec.ofNat 64 pls.length ∧
      XformPlaneRoArrayAt pPtr pls m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ XformPlanesWf (decide (scBv ≠ 0#64)) pls) →
        Q (rc, ()) m

/-- 6. `brep_xform_apply_points(mat, src, n_verts, dst, cap) -> {1, 5, 6}`. -/
@[expose] public def brepXformApplyPointsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (matPtr, srcPtr, nVBv, dstPtr, capBv, ()) m Q _ =>
    ∃ (mat : XformMat3Model) (vs : List XformVertModel) (R : Mem 64 → Prop),
      nVBv = BitVec.ofNat 64 vs.length ∧
      capBv.toNat < 2 ^ 58 ∧
      (XformVertSlots dstPtr capBv.toNat ⋆ R) m ∧
      (∀ mR, R mR → XformMat3RoAt matPtr mat mR ∧ XformVertRoArrayAt srcPtr vs mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ (XformOrthoOk mat ∧ XformVertsWf vs ∧ vs.length ≤ capBv.toNat)) →
        (rc = 1#64 →
          (XformVertArrayAt dstPtr (vs.map (xformApplyVert mat)) ⋆
           XformVertSlots (dstPtr + BitVec.ofNat 64 (32 * vs.length)) (capBv.toNat - vs.length) ⋆
           R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 7. `brep_xform_apply_planes(mat, src, n_faces, dst, cap, instance_id) -> {1, 5, 6}`. -/
@[expose] public def brepXformApplyPlanesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (matPtr, srcPtr, nFBv, dstPtr, capBv, instBv, ()) m Q _ =>
    ∃ (mat : XformMat3Model) (pls : List XformPlaneModel) (R : Mem 64 → Prop),
      nFBv = BitVec.ofNat 64 pls.length ∧
      capBv.toNat < 2 ^ 57 ∧
      (XformPlaneSlots dstPtr capBv.toNat ⋆ R) m ∧
      (∀ mR, R mR → XformMat3RoAt matPtr mat mR ∧ XformPlaneRoArrayAt srcPtr pls mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (XformOrthoOk mat ∧ XformPlanesWf (decide (mat.s ≠ 1)) pls ∧
           pls.length ≤ capBv.toNat)) →
        (rc = 1#64 →
          ∃ mir : Nat,
            (XformOrthoRigid mat → mir = 0) ∧
            (XformOrthoMirror mat → mir = 1) ∧
            (XformPlaneArrayAt dstPtr (pls.map (xformApplyPlane mat instBv.toNat mir)) ⋆
             XformPlaneSlots (dstPtr + BitVec.ofNat 64 (64 * pls.length))
               (capBv.toNat - pls.length) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 8. `brep_xform_check_shell_watertight(hes, n_he, n_verts, n_faces, n_edges) -> {1, 6}`. -/
@[expose] public def brepXformCheckShellWatertightSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (hePtr, nHeBv, nVBv, nFBv, nEBv, ()) m Q _ =>
    ∃ (hes : List XformHeModel),
      nHeBv = BitVec.ofNat 64 hes.length ∧
      XformHeRoArrayAt hePtr hes m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ XformShellWatertight hes nVBv.toNat nFBv.toNat nEBv.toNat) →
        Q (rc, ()) m

/-- Helper 4: `brep_xform_emit_he_copy(src, dst, copy_idx, mirror_flag) -> 1`. -/
@[expose] public def brepXformEmitHeCopySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (srcPtr, dstPtr, copyBv, mirBv, ()) m Q _ =>
    ∃ (vs : List XformVertModel) (pls : List XformPlaneModel)
      (hes : List XformHeModel) (nEdges : Nat) (R : Mem 64 → Prop),
      XformShellWatertight hes vs.length pls.length nEdges ∧
      (copyBv.toNat + 1) * vs.length < 2 ^ 64 ∧
      (copyBv.toNat + 1) * pls.length < 2 ^ 64 ∧
      (copyBv.toNat + 1) * hes.length < 2 ^ 64 ∧
      (copyBv.toNat + 1) * nEdges < 2 ^ 64 ∧
      (XformHeSlots dstPtr hes.length ⋆ R) m ∧
      (∀ mR, R mR → XformShellInRoAt srcPtr vs pls hes nEdges mR) ∧
      ∀ (m' : Mem 64),
        (XformHeArrayAt dstPtr
          (xformEmitHeCopy hes vs.length pls.length nEdges copyBv.toNat (decide (mirBv ≠ 0#64))) ⋆
         R) m' →
        Q (1#64, ()) m'

/-- 9. `brep_xform_produce_shell(src, mat, instance_id, out) -> {1, 5, 6}`. -/
@[expose] public def brepXformProduceShellSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (srcPtr, matPtr, instBv, outPtr, ()) m Q _ =>
    ∃ (vs : List XformVertModel) (pls : List XformPlaneModel)
      (hes : List XformHeModel) (nEdges : Nat) (mat : XformMat3Model)
      (vOutPtr pOutPtr hOutPtr : BitVec 64)
      (capV nV0 capF nF0 capH nH0 nE0 pad0 : Nat) (ds0 : Int) (R : Mem 64 → Prop),
      capV < 2 ^ 58 ∧ capF < 2 ^ 57 ∧ capH < 2 ^ 57 ∧
      (XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0 nE0 ds0 pad0 ⋆
       XformVertSlots vOutPtr capV ⋆
       XformPlaneSlots pOutPtr capF ⋆
       XformHeSlots hOutPtr capH ⋆ R) m ∧
      (∀ mR, R mR → XformShellInRoAt srcPtr vs pls hes nEdges mR ∧ XformMat3RoAt matPtr mat mR) ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (XformOrthoOk mat ∧
           XformShellWatertight hes vs.length pls.length nEdges ∧
           vs.length ≤ capV ∧ pls.length ≤ capF ∧ hes.length ≤ capH ∧
           XformVertsWf vs ∧ XformPlanesWf (decide (mat.s ≠ 1)) pls)) →
        (rc = 1#64 →
          ∃ (mir : Bool) (ds : Int),
            (XformOrthoRigid mat → mir = false ∧ ds = 1) ∧
            (XformOrthoMirror mat → mir = true ∧ ds = -1) ∧
            (XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV vs.length capF pls.length
              capH hes.length nEdges ds pad0 ⋆
             XformVertArrayAt vOutPtr (vs.map (xformApplyVert mat)) ⋆
             XformVertSlots (vOutPtr + BitVec.ofNat 64 (32 * vs.length)) (capV - vs.length) ⋆
             XformPlaneArrayAt pOutPtr
               (pls.map (xformApplyPlane mat instBv.toNat (if mir then 1 else 0))) ⋆
             XformPlaneSlots (pOutPtr + BitVec.ofNat 64 (64 * pls.length)) (capF - pls.length) ⋆
             XformHeArrayAt hOutPtr (xformEmitHeCopy hes vs.length pls.length nEdges 0 mir) ⋆
             XformHeSlots (hOutPtr + BitVec.ofNat 64 (64 * hes.length)) (capH - hes.length) ⋆
             R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- Helper 5: `brep_xform_shift_copy_verts(src, n_verts, dst, sx, sy, sz) -> 1`. -/
@[expose] public def brepXformShiftCopyVertsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, nVBv, dstPtr, sxBv, syBv, szBv, ()) m Q _ =>
    ∃ (vs : List XformVertModel) (R : Mem 64 → Prop),
      nVBv = BitVec.ofNat 64 vs.length ∧
      XformVertsWf vs ∧
      xformInCoordBound sxBv.toInt ∧ xformInCoordBound syBv.toInt ∧
      xformInCoordBound szBv.toInt ∧
      (XformVertSlots dstPtr vs.length ⋆ R) m ∧
      (∀ mR, R mR → XformVertRoArrayAt srcPtr vs mR) ∧
      ∀ (m' : Mem 64),
        (XformVertArrayAt dstPtr
          (vs.map (xformShiftVert sxBv.toInt syBv.toInt szBv.toInt)) ⋆ R) m' →
        Q (1#64, ()) m'

/-- Helper 6: `brep_xform_shift_copy_planes(src, dst, copy_idx, dx, dy, dz) -> 1`. -/
@[expose] public def brepXformShiftCopyPlanesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, dstPtr, copyBv, dxBv, dyBv, dzBv, ()) m Q _ =>
    ∃ (vs : List XformVertModel) (pls : List XformPlaneModel)
      (hes : List XformHeModel) (nEdges : Nat) (R : Mem 64 → Prop),
      XformPlanesWf false pls ∧
      copyBv.toNat < xformMaxCopies ∧
      xformInCoordBound dxBv.toInt ∧ xformInCoordBound dyBv.toInt ∧
      xformInCoordBound dzBv.toInt ∧
      xformInCoordBound ((copyBv.toNat : Int) * dxBv.toInt) ∧
      xformInCoordBound ((copyBv.toNat : Int) * dyBv.toInt) ∧
      xformInCoordBound ((copyBv.toNat : Int) * dzBv.toInt) ∧
      (XformPlaneSlots dstPtr pls.length ⋆ R) m ∧
      (∀ mR, R mR → XformShellInRoAt srcPtr vs pls hes nEdges mR) ∧
      ∀ (m' : Mem 64),
        (XformPlaneArrayAt dstPtr
          (pls.map (xformShiftPlane ((copyBv.toNat : Int) * dxBv.toInt)
            ((copyBv.toNat : Int) * dyBv.toInt) ((copyBv.toNat : Int) * dzBv.toInt)
            copyBv.toNat)) ⋆ R) m' →
        Q (1#64, ()) m'

/-- 10. `brep_xform_produce_linear_array(src, dx, dy, dz, n_copies, out) -> {1, 5, 6}`. -/
@[expose] public def brepXformProduceLinearArraySpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (srcPtr, dxBv, dyBv, dzBv, nCpBv, outPtr, ()) m Q _ =>
    ∃ (vs : List XformVertModel) (pls : List XformPlaneModel)
      (hes : List XformHeModel) (nEdges : Nat)
      (vOutPtr pOutPtr hOutPtr : BitVec 64)
      (capV nV0 capF nF0 capH nH0 nE0 pad0 : Nat) (ds0 : Int) (R : Mem 64 → Prop),
      capV < 2 ^ 58 ∧ capF < 2 ^ 57 ∧ capH < 2 ^ 57 ∧
      (XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0 nE0 ds0 pad0 ⋆
       XformVertSlots vOutPtr capV ⋆
       XformPlaneSlots pOutPtr capF ⋆
       XformHeSlots hOutPtr capH ⋆ R) m ∧
      (∀ mR, R mR → XformShellInRoAt srcPtr vs pls hes nEdges mR) ∧
      let dx := dxBv.toInt; let dy := dyBv.toInt; let dz := dzBv.toInt
      let nc := nCpBv.toNat
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (XformLinearArrayStepValid dx dy dz nc ∧
           XformShellWatertight hes vs.length pls.length nEdges ∧
           nc * vs.length ≤ xformMaxCount ∧ nc * pls.length ≤ xformMaxCount ∧
           nc * hes.length ≤ xformMaxCount ∧ nc * nEdges ≤ xformMaxCount ∧
           nc * vs.length ≤ capV ∧ nc * pls.length ≤ capF ∧ nc * hes.length ≤ capH ∧
           XformVertsWf vs ∧ XformPlanesWf false pls)) →
        (rc = 1#64 →
          (XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV (nc * vs.length)
            capF (nc * pls.length) capH (nc * hes.length) (nc * nEdges) 1 pad0 ⋆
           XformVertArrayAt vOutPtr (xformLinearArrayVerts vs dx dy dz nc) ⋆
           XformVertSlots (vOutPtr + BitVec.ofNat 64 (32 * (nc * vs.length)))
             (capV - nc * vs.length) ⋆
           XformPlaneArrayAt pOutPtr (xformLinearArrayPlanes pls dx dy dz nc) ⋆
           XformPlaneSlots (pOutPtr + BitVec.ofNat 64 (64 * (nc * pls.length)))
             (capF - nc * pls.length) ⋆
           XformHeArrayAt hOutPtr (xformArrayHes hes vs.length pls.length nEdges nc) ⋆
           XformHeSlots (hOutPtr + BitVec.ofNat 64 (64 * (nc * hes.length)))
             (capH - nc * hes.length) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- 11. `brep_xform_produce_polar_array(src, mats, n_copies, out) -> {1, 5, 6}`. -/
@[expose] public def brepXformProducePolarArraySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (srcPtr, matsPtr, nCpBv, outPtr, ()) m Q _ =>
    ∃ (vs : List XformVertModel) (pls : List XformPlaneModel)
      (hes : List XformHeModel) (nEdges : Nat) (mats : List XformMat3Model)
      (vOutPtr pOutPtr hOutPtr : BitVec 64)
      (capV nV0 capF nF0 capH nH0 nE0 pad0 : Nat) (ds0 : Int) (R : Mem 64 → Prop),
      nCpBv = BitVec.ofNat 64 mats.length ∧
      capV < 2 ^ 58 ∧ capF < 2 ^ 57 ∧ capH < 2 ^ 57 ∧
      (XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV nV0 capF nF0 capH nH0 nE0 ds0 pad0 ⋆
       XformVertSlots vOutPtr capV ⋆
       XformPlaneSlots pOutPtr capF ⋆
       XformHeSlots hOutPtr capH ⋆ R) m ∧
      (∀ mR, R mR →
        XformShellInRoAt srcPtr vs pls hes nEdges mR ∧ XformMat3RoArrayAt matsPtr mats mR) ∧
      let nc := mats.length
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔
          (XformPolarMatsValid mats ∧
           XformShellWatertight hes vs.length pls.length nEdges ∧
           nc * vs.length ≤ xformMaxCount ∧ nc * pls.length ≤ xformMaxCount ∧
           nc * hes.length ≤ xformMaxCount ∧ nc * nEdges ≤ xformMaxCount ∧
           nc * vs.length ≤ capV ∧ nc * pls.length ≤ capF ∧ nc * hes.length ≤ capH ∧
           XformVertsWf vs ∧ XformPlanesWf (xformAnyScaled mats) pls)) →
        (rc = 1#64 →
          (XformShellOutAt outPtr vOutPtr pOutPtr hOutPtr capV (nc * vs.length)
            capF (nc * pls.length) capH (nc * hes.length) (nc * nEdges) 1 pad0 ⋆
           XformVertArrayAt vOutPtr (xformPolarArrayVerts vs mats) ⋆
           XformVertSlots (vOutPtr + BitVec.ofNat 64 (32 * (nc * vs.length)))
             (capV - nc * vs.length) ⋆
           XformPlaneArrayAt pOutPtr (xformPolarArrayPlanes pls 0 mats) ⋆
           XformPlaneSlots (pOutPtr + BitVec.ofNat 64 (64 * (nc * pls.length)))
             (capF - nc * pls.length) ⋆
           XformHeArrayAt hOutPtr (xformArrayHes hes vs.length pls.length nEdges nc) ⋆
           XformHeSlots (hOutPtr + BitVec.ofNat 64 (64 * (nc * hes.length)))
             (capH - nc * hes.length) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) →
        Q (rc, ()) m'

/-- Full canonical specification table for all `17` `brepXformProd_fns`. -/
@[expose] public def brepXformProdSpecs : List SpecEntry :=
  [ ⟨"brep_xform_mat_det_sign", [i64], [i64], brepXformMatDetSignSpec, false⟩
  , ⟨"brep_xform_check_ortho_mat", [i64, i64], [i64], brepXformCheckOrthoMatSpec, false⟩
  , ⟨"brep_xform_make_cayley_rot_z", [i64, i64, i64, i64, i64, i64], [i64],
      brepXformMakeCayleyRotZSpec, false⟩
  , ⟨"brep_xform_make_cayley_quat", [i64, i64, i64, i64, i64], [i64],
      brepXformMakeCayleyQuatSpec, false⟩
  , ⟨"brep_xform_make_mirror_plane", [i64, i64, i64, i64, i64], [i64],
      brepXformMakeMirrorPlaneSpec, false⟩
  , ⟨"brep_xform_compose_mat", [i64, i64, i64], [i64], brepXformComposeMatSpec, false⟩
  , ⟨"brep_xform_check_verts_wf", [i64, i64], [i64], brepXformCheckVertsWfSpec, false⟩
  , ⟨"brep_xform_check_planes_wf", [i64, i64, i64], [i64], brepXformCheckPlanesWfSpec, false⟩
  , ⟨"brep_xform_apply_points", [i64, i64, i64, i64, i64], [i64],
      brepXformApplyPointsSpec, false⟩
  , ⟨"brep_xform_apply_planes", [i64, i64, i64, i64, i64, i64], [i64],
      brepXformApplyPlanesSpec, false⟩
  , ⟨"brep_xform_check_shell_watertight", [i64, i64, i64, i64, i64], [i64],
      brepXformCheckShellWatertightSpec, false⟩
  , ⟨"brep_xform_emit_he_copy", [i64, i64, i64, i64], [i64], brepXformEmitHeCopySpec, false⟩
  , ⟨"brep_xform_produce_shell", [i64, i64, i64, i64], [i64], brepXformProduceShellSpec, false⟩
  , ⟨"brep_xform_shift_copy_verts", [i64, i64, i64, i64, i64, i64], [i64],
      brepXformShiftCopyVertsSpec, false⟩
  , ⟨"brep_xform_shift_copy_planes", [i64, i64, i64, i64, i64, i64], [i64],
      brepXformShiftCopyPlanesSpec, false⟩
  , ⟨"brep_xform_produce_linear_array", [i64, i64, i64, i64, i64, i64], [i64],
      brepXformProduceLinearArraySpec, false⟩
  , ⟨"brep_xform_produce_polar_array", [i64, i64, i64, i64], [i64],
      brepXformProducePolarArraySpec, false⟩
  ]

end LeanQbe.T.Examples.BRep.Spec
