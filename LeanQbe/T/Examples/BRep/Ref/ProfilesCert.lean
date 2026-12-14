/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Reference Model for Phase-2 Profiles, Mirror & Edge-TNP Certificates
  (`BRep/Ref/ProfilesCert.lean`)

Models exact integer certificate semantics for `brep_profiles.{h,c}` and Dune 3D edge-level TNP
(`R02` `m_edges`):
* `Arc2DCertModel` & `Arc2DCertOk`: exact equal-radius positive-radius 2D circular arc incidence
  (`EntityArc2D`) with overflow-free coordinate bounds (`<= 2^20`) and orientation bit
  `ccw in {0, 1}`.
* `RevolveProfilePtModel` & `RevolveProfileOk`: `GroupLathe` / `GroupRevolve` closed profile in the
  closed half-plane `0 <= r <= 2^20`, `|z| <= 2^20`, with positive radial extent and strictly
  non-degenerate consecutive & closing edges.
* `ProfVec3`, `ProfBasis3`, `MirrorFrameCertModel`, & `MirrorFrameCertOk`: `GroupMirror` (`det = -1`
  Householder reflection) frame handedness inversion (`det(raw) = -det(in) < 0`) and restored
  right-handed output frame (`det(out) = det(in) > 0`) paired with loop winding reversal.
* `EdgeLineageKey`, `EdgeLineageEntryModel`, `edgeKeyCmp`, `EdgeTableSorted`, & `EdgeLineageOk`:
  Dune 3D `R02` edge-level TNP provenance with unordered face-pair canonicalization
  `{faceA, faceB} -> (min, max)`, orientation-flip invariance (ignoring `orientBit`), strict
  lexicographic total ordering, and sequential kept-edge indexing.

Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports, zero Mathlib).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-! ## 1. Overflow-Safe Coordinate Bounds -/

/-- Exact coordinate bound `2^20` for 2D circular arc certificates (`r^2 <= 2^43 << 2^63`). -/
def profArcCoordBound : Int := 1048576

/-- Exact coordinate bound `2^20` for lathe/revolve profile points (`(r, z)` half-plane). -/
def profRevCoordBound : Int := 1048576

/-- Exact component bound `2^12` for 3x3 mirror frames (`|det| <= 3 * 2^37 < 2^39 << 2^63`). -/
def profMirrorCoordBound : Int := 4096

/-! ## 2. Exact 2D Circular Arc (`EntityArc2D` / `BrepArc2DCert`) -/

/-- Pure mathematical model of one 64-byte `BrepArc2DCert` record. -/
structure Arc2DCertModel where
  cx  : Int
  cy  : Int
  sx  : Int
  sy  : Int
  ex  : Int
  ey  : Int
  ccw : Int
  pad : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact squared Euclidean distance `(px - cx)^2 + (py - cy)^2` over `Int`. -/
def arcSqDist (px py cx cy : Int) : Int :=
  (px - cx) * (px - cx) + (py - cy) * (py - cy)

/-- Overflow-safe 2D arc coordinate bound `|v| <= 2^20`. -/
def arcCoordBounded (v : Int) : Prop :=
  -profArcCoordBound ≤ v ∧ v ≤ profArcCoordBound

/-- Complete mathematical validity of a `BrepArc2DCert` (`EntityArc2D`). -/
def Arc2DCertOk (a : Arc2DCertModel) : Prop :=
  arcCoordBounded a.cx ∧ arcCoordBounded a.cy ∧
  arcCoordBounded a.sx ∧ arcCoordBounded a.sy ∧
  arcCoordBounded a.ex ∧ arcCoordBounded a.ey ∧
  0 ≤ a.ccw ∧ a.ccw ≤ 1 ∧
  0 < arcSqDist a.sx a.sy a.cx a.cy ∧
  arcSqDist a.sx a.sy a.cx a.cy = arcSqDist a.ex a.ey a.cx a.cy

/-! ## 3. Exact Lathe / Revolve Profile Bounds (`BrepRevolveProfilePt`) -/

/-- Pure mathematical model of one 16-byte `BrepRevolveProfilePt` `(r, z)` vertex. -/
structure RevolveProfilePtModel where
  r : Int
  z : Int
  deriving DecidableEq, Repr, Inhabited

/-- Half-plane confinement `0 <= r <= 2^20` and `|z| <= 2^20`. -/
def revolvePtBounded (p : RevolveProfilePtModel) : Prop :=
  0 ≤ p.r ∧ p.r ≤ profRevCoordBound ∧
  -profRevCoordBound ≤ p.z ∧ p.z ≤ profRevCoordBound

/-- Complete mathematical validity of a `GroupLathe` / `GroupRevolve` closed profile loop. -/
def RevolveProfileOk (pts : List RevolveProfilePtModel) (sweepFlag : Int) : Prop :=
  3 ≤ pts.length ∧
  0 ≤ sweepFlag ∧ sweepFlag ≤ 1 ∧
  (∀ (i : Nat) (hi : i < pts.length), revolvePtBounded (pts[i]'hi)) ∧
  (∃ (i : Nat) (hi : i < pts.length), 0 < (pts[i]'hi).r) ∧
  (∀ (i : Nat) (hi : i + 1 < pts.length),
    (pts[i]'(Nat.lt_of_succ_lt hi)).r ≠ (pts[i + 1]'hi).r ∨
    (pts[i]'(Nat.lt_of_succ_lt hi)).z ≠ (pts[i + 1]'hi).z) ∧
  (∀ (h0 : 0 < pts.length) (hl : pts.length - 1 < pts.length),
    (pts[pts.length - 1]'hl).r ≠ (pts[0]'h0).r ∨
    (pts[pts.length - 1]'hl).z ≠ (pts[0]'h0).z)

/-! ## 4. Exact `GroupMirror` (`det = -1`) Householder Reflection (`BrepMirrorFrameCert`) -/

/-- Exact integer 3D vector for mirror plane normals and frame bases. -/
structure ProfVec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact integer 3x3 frame basis `(u, v, w)` (`BrepBasis3I64`). -/
structure ProfBasis3 where
  u : ProfVec3
  v : ProfVec3
  w : ProfVec3
  deriving DecidableEq, Repr, Inhabited

/-- Exact integer 3D dot product `a · b`. -/
def profVec3Dot (a b : ProfVec3) : Int :=
  a.x * b.x + a.y * b.y + a.z * b.z

/-- Exact integer squared Euclidean norm `||a||^2`. -/
def profVec3NormSq (a : ProfVec3) : Int :=
  profVec3Dot a a

/-- Overflow-safe component bound `|x|, |y|, |z| <= 2^12`. -/
def profVec3Bounded (v : ProfVec3) : Prop :=
  -profMirrorCoordBound ≤ v.x ∧ v.x ≤ profMirrorCoordBound ∧
  -profMirrorCoordBound ≤ v.y ∧ v.y ≤ profMirrorCoordBound ∧
  -profMirrorCoordBound ≤ v.z ∧ v.z ≤ profMirrorCoordBound

/-- Overflow-safe 3x3 basis component bound `|c[i]| <= 2^12` for all 9 entries. -/
def profBasis3Bounded (b : ProfBasis3) : Prop :=
  profVec3Bounded b.u ∧ profVec3Bounded b.v ∧ profVec3Bounded b.w

/-- Flat 9-element indexing of `ProfBasis3` matching `BrepBasis3I64.c[0..8]`. -/
def profBasis3Coord (b : ProfBasis3) (i : Nat) : Int :=
  match i with
  | 0 => b.u.x
  | 1 => b.u.y
  | 2 => b.u.z
  | 3 => b.v.x
  | 4 => b.v.y
  | 5 => b.v.z
  | 6 => b.w.x
  | 7 => b.w.y
  | 8 => b.w.z
  | _ => 0

/-- Exact 3x3 determinant `det(u, v, w)` over `Int`. -/
def profBasis3Det (b : ProfBasis3) : Int :=
  b.u.x * (b.v.y * b.w.z - b.v.z * b.w.y) -
  b.u.y * (b.v.x * b.w.z - b.v.z * b.w.x) +
  b.u.z * (b.v.x * b.w.y - b.v.y * b.w.x)

/-- Component-wise negation `-v` of a 3D integer vector. -/
def profVec3Neg (v : ProfVec3) : ProfVec3 :=
  { x := -v.x, y := -v.y, z := -v.z }

/-- Scalar multiplication `s * v` of a 3D integer vector. -/
def profVec3Scale (s : Int) (v : ProfVec3) : ProfVec3 :=
  { x := s * v.x, y := s * v.y, z := s * v.z }

/-- Cleared-denominator integer Householder reflection `H_n(v) = ||n||^2 * v - 2 * (n · v) * n`. -/
def profHouseholderScaled (n v : ProfVec3) : ProfVec3 :=
  let n2 := profVec3NormSq n
  let nv := profVec3Dot n v
  { x := n2 * v.x - 2 * nv * n.x
    y := n2 * v.y - 2 * nv * n.y
    z := n2 * v.z - 2 * nv * n.z }

/-- Exact cleared-denominator Householder reflection relation `||n||^2 * r = H_n(v)`. -/
def profVec3HouseholderEq (n v r : ProfVec3) : Prop :=
  profVec3Scale (profVec3NormSq n) r = profHouseholderScaled n v

/-- Select basis vector `k in {0, 1, 2}` (`u`, `v`, `w`) from `ProfBasis3`. -/
def profBasis3Vec (b : ProfBasis3) (k : Nat) : ProfVec3 :=
  match k with
  | 0 => b.u
  | 1 => b.v
  | 2 => b.w
  | _ => { x := 0, y := 0, z := 0 }

/-- Exact Householder reflection across plane normal `n` on all three basis vectors `(u, v, w)`. -/
def profBasis3HouseholderEq (n : ProfVec3) (inB rawB : ProfBasis3) : Prop :=
  profVec3HouseholderEq n inB.u rawB.u ∧
  profVec3HouseholderEq n inB.v rawB.v ∧
  profVec3HouseholderEq n inB.w rawB.w

/-- Negate second tangent vector `(u, v, w) ↦ (u, -v, w)` to restore right-handed orientation. -/
def profBasis3NegV (b : ProfBasis3) : ProfBasis3 :=
  { u := b.u, v := profVec3Neg b.v, w := b.w }

/-- Negate normal vector `(u, v, w) ↦ (u, v, -w)` to restore right-handed orientation. -/
def profBasis3NegW (b : ProfBasis3) : ProfBasis3 :=
  { u := b.u, v := b.v, w := profVec3Neg b.w }

/-- Swap tangent vectors `(u, v, w) ↦ (v, u, w)` to restore right-handed orientation. -/
def profBasis3SwapUV (b : ProfBasis3) : ProfBasis3 :=
  { u := b.v, v := b.u, w := b.w }

/-- Exact right-handed signed-permutation restoration of a reflected frame `rawB`:
`(raw.u, -raw.v, raw.w)`, `(raw.u, raw.v, -raw.w)`, or `(raw.v, raw.u, raw.w)`. -/
def profBasis3RestoredFrom (rawB outB : ProfBasis3) : Prop :=
  outB = profBasis3NegV rawB ∨
  outB = profBasis3NegW rawB ∨
  outB = profBasis3SwapUV rawB

/-- Pure mathematical model of one 256-byte `BrepMirrorFrameCert` record. -/
structure MirrorFrameCertModel where
  normal       : ProfVec3
  loopReversed : Int
  inBasis      : ProfBasis3
  rawBasis     : ProfBasis3
  outBasis     : ProfBasis3
  pad          : Int
  deriving DecidableEq, Repr, Inhabited

/-- Complete mathematical validity of a `GroupMirror` (`det = -1`) reflection certificate. -/
def MirrorFrameCertOk (m : MirrorFrameCertModel) : Prop :=
  profVec3Bounded m.normal ∧
  0 < profVec3NormSq m.normal ∧
  m.loopReversed = 1 ∧
  profBasis3Bounded m.inBasis ∧
  profBasis3Bounded m.rawBasis ∧
  profBasis3Bounded m.outBasis ∧
  profBasis3HouseholderEq m.normal m.inBasis m.rawBasis ∧
  profBasis3RestoredFrom m.rawBasis m.outBasis ∧
  0 < profBasis3Det m.inBasis ∧
  profBasis3Det m.rawBasis = -profBasis3Det m.inBasis ∧
  profBasis3Det m.outBasis = profBasis3Det m.inBasis

/-! ## 5. Edge-Level TNP (`R02` — Dune 3D `m_edges` / `BrepEdgeLineageEntry`) -/

/-- Algebraic edge provenance key, decoupled from transient `edgeIdx`, `kept`, and `orientBit`. -/
structure EdgeLineageKey where
  entityKind     : Nat
  creatorFeature : Nat
  faceA          : Nat
  faceB          : Nat
  edgeRank       : Nat
  orientBit      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Canonical smaller bounding face index `min(faceA, faceB)`. -/
def edgeFaceLo (k : EdgeLineageKey) : Nat := min k.faceA k.faceB

/-- Canonical larger bounding face index `max(faceA, faceB)`. -/
def edgeFaceHi (k : EdgeLineageKey) : Nat := max k.faceA k.faceB

/-- Swap `faceA` and `faceB` on an edge provenance key. -/
def edgeKeySwapFaces (k : EdgeLineageKey) : EdgeLineageKey :=
  { k with faceA := k.faceB, faceB := k.faceA }

/-- Replace `orientBit` on an edge provenance key (models orientation flip under mirroring/TNP). -/
def edgeKeyWithOrient (k : EdgeLineageKey) (ori : Nat) : EdgeLineageKey :=
  { k with orientBit := ori }

/-- Canonical provenance key equality modulo unordered face-pair symmetry `{faceA, faceB}` and
orientation-bit flip (`orientBit` deliberately excluded to prevent twin-edge collisions). -/
def edgeKeyCanonEq (a b : EdgeLineageKey) : Prop :=
  a.entityKind = b.entityKind ∧
  a.creatorFeature = b.creatorFeature ∧
  edgeFaceLo a = edgeFaceLo b ∧
  edgeFaceHi a = edgeFaceHi b ∧
  a.edgeRank = b.edgeRank

/-- Pure mathematical model of one 32-byte `BrepEdgeLineageEntry` record. -/
structure EdgeLineageEntryModel where
  key     : EdgeLineageKey
  edgeIdx : Nat
  kept    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 3-way comparison on `Nat` (`0` = `<`, `1` = `=`, `2` = `>`). -/
def profNatCmp3 (a b : Nat) : Nat :=
  if a < b then 0 else if a > b then 2 else 1

/-- Lexicographic 3-way comparator on canonicalized `EdgeLineageKey`:
`(entityKind, creatorFeature, min(faceA, faceB), max(faceA, faceB), edgeRank)`
(invariant under both unordered face-pair swap and `orientBit` flip). -/
def edgeKeyCmp (a b : EdgeLineageKey) : Nat :=
  let c0 := profNatCmp3 a.entityKind b.entityKind
  if c0 != 1 then c0 else
  let c1 := profNatCmp3 a.creatorFeature b.creatorFeature
  if c1 != 1 then c1 else
  let c2 := profNatCmp3 (edgeFaceLo a) (edgeFaceLo b)
  if c2 != 1 then c2 else
  let c3 := profNatCmp3 (edgeFaceHi a) (edgeFaceHi b)
  if c3 != 1 then c3 else
  profNatCmp3 a.edgeRank b.edgeRank

/-- Strict total order on canonicalized edge provenance keys induced by `edgeKeyCmp`. -/
def edgeKeyLt (a b : EdgeLineageKey) : Prop :=
  edgeKeyCmp a b = 0

/-- Strict sortedness of an edge lineage array by canonicalized `EdgeLineageKey`. -/
def EdgeTableSorted (entries : List EdgeLineageEntryModel) : Prop :=
  ∀ (i j : Nat) (hi : i < entries.length) (hj : j < entries.length),
    i < j → edgeKeyLt (entries[i]'hi).key (entries[j]'hj).key

/-- Complete mathematical validity of a Dune 3D `R02` edge-level TNP lineage table. -/
def EdgeLineageOk (entries : List EdgeLineageEntryModel) (expectedFeature : Nat) : Prop :=
  0 < entries.length ∧
  expectedFeature < 2 ^ 32 ∧
  (∀ (i : Nat) (hi : i < entries.length),
    let e := entries[i]'hi
    e.key.entityKind = 1 ∧
    e.key.creatorFeature ≤ expectedFeature ∧
    e.key.faceA ≠ e.key.faceB ∧
    e.key.orientBit ≤ 1 ∧
    e.kept ≤ 1 ∧
    (e.kept = 1 → e.edgeIdx = ((entries.take i).filter fun x => x.kept == 1).length)) ∧
  EdgeTableSorted entries

end

end LeanQbe.T.Examples.BRep.Ref
