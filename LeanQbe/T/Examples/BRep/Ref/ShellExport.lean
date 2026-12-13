/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.Tier0

/-!
# Pure Mathematical Reference Model for Stage 2b Shell Export & Watertight Mesh Certification
  (`BRep/Ref/ShellExport.lean`)

Models the final CAD export guards for SolveSpace (`SShell` / `SMesh`), Dune 3D
(`dune3d::face::Faces` / binary STL), and FreeCAD (`TopoShape`):
* `ExportLoopValid`: SolveSpace's `>= 2`-arc closed-loop split rule (`>= 3` segments for
  planar pure-`LINE` loops, `>= 2` segments for curved/non-planar loops).
* `TriMeshWatertight`: zero degenerate triangles, all vertex indices in bounds, and a
  strictly involutive opposite-orientation twin pairing over all `3 * n_tris` directed edges
  (certifying **0 naked edges** and consistent manifold triangle orientation).
* `FaceTrisJacobianAligned`: every exported UV triangle on a face has exact `orient2dDetInt`
  sign matching the face-level Jacobian orientation (preventing concave torus/cylinder flips).

Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports, zero Mathlib).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-- Logical descriptor of one 16-byte `BrepExportLoop`. -/
structure ExportLoopModel where
  surfKind : Nat   -- 1 = PLANE (BREP_SURF_KIND_PLANE), >= 2 = curved; 0 invalid
  nSegs    : Nat   -- number of trimming curve segments in loop
  isOuter  : Nat   -- 1 = outer CCW loop, 0 = inner CW hole loop
  flags    : Nat   -- bit 0 = has contracted pole edge
  deriving DecidableEq, Repr, Inhabited

/-- SolveSpace `>= 2`-arc closed-loop split validity (and `>= 3` for planar polygon loops),
matching `BREP_SURF_KIND_PLANE = 1` (`Header.lean` / `UvArrange.lean`; `0` rejected). -/
def exportLoopValid (lp : ExportLoopModel) : Prop :=
  lp.isOuter ≤ 1 ∧ lp.surfKind ≠ 0 ∧
  if lp.surfKind = 1 then 3 ≤ lp.nSegs else 2 ≤ lp.nSegs

/-- One indexed triangle `(v0, v1, v2)` in an exported CAD mesh. -/
structure TriIdxModel where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Source vertex index of directed half-edge `e` (`t = e / 3`, `k = e % 3`). -/
def triHeSrc (t : TriIdxModel) (k : Nat) : Nat :=
  match k with
  | 0 => t.v0
  | 1 => t.v1
  | _ => t.v2

/-- Destination vertex index of directed half-edge `e` (`t = e / 3`, `k = e % 3`). -/
def triHeDst (t : TriIdxModel) (k : Nat) : Nat :=
  match k with
  | 0 => t.v1
  | 1 => t.v2
  | _ => t.v0

/-- Opposite (3rd) vertex index of directed half-edge `e` (`t = e / 3`, `k = e % 3`). -/
def triHeOther (t : TriIdxModel) (k : Nat) : Nat :=
  match k with
  | 0 => t.v2
  | 1 => t.v0
  | _ => t.v1

/-- Watertight oriented 2-manifold triangle mesh invariant (non-empty, bounded `3 * n_tris < 2^32`,
0 naked edges, 0 degenerate tris, no self-twin tris, no back-to-back zero-volume pancakes, and
unique directed half-edges `(src -> dst)` guaranteeing strict topological degree 2 per undirected
edge and excluding 4-incident non-manifold edges and `T ∪ (-T)` zero-volume double-shells). -/
def TriMeshWatertight (nVerts : Nat) (tris : List TriIdxModel) (twins : List Nat) : Prop :=
  0 < tris.length ∧ tris.length ≤ 0x15555555 ∧ 3 ≤ nVerts ∧
  twins.length = 3 * tris.length ∧
  (∀ (t : Nat) (ht : t < tris.length),
    let tr := tris[t]'ht
    tr.v0 < nVerts ∧ tr.v1 < nVerts ∧ tr.v2 < nVerts ∧
    tr.v0 ≠ tr.v1 ∧ tr.v1 ≠ tr.v2 ∧ tr.v2 ≠ tr.v0) ∧
  (∀ (e : Nat), e < 3 * tris.length →
    let tw := twins.getD e 0
    tw < 3 * tris.length ∧
    tw ≠ e ∧
    tw / 3 ≠ e / 3 ∧
    twins.getD tw 0 = e ∧
    triHeSrc (tris.getD (tw / 3) default) (tw % 3) =
      triHeDst (tris.getD (e / 3) default) (e % 3) ∧
    triHeDst (tris.getD (tw / 3) default) (tw % 3) =
      triHeSrc (tris.getD (e / 3) default) (e % 3) ∧
    triHeOther (tris.getD (tw / 3) default) (tw % 3) ≠
      triHeOther (tris.getD (e / 3) default) (e % 3) ∧
    (∀ (j : Nat), j < 3 * tris.length → j ≠ e →
      ¬ (triHeSrc (tris.getD (j / 3) default) (j % 3) =
           triHeSrc (tris.getD (e / 3) default) (e % 3) ∧
         triHeDst (tris.getD (j / 3) default) (j % 3) =
           triHeDst (tris.getD (e / 3) default) (e % 3))))

/-- One 48-byte quantized 2D UV triangle (`6 × i64`) for exact Jacobian winding check. -/
structure UvTriModel where
  u0 : Int
  v0 : Int
  u1 : Int
  v1 : Int
  u2 : Int
  v2 : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact face-level Jacobian orientation check for all UV triangles on a face
(non-empty, runtime-checked `|coord| < 2^60` eliminating overflow UB, matching `wantSign`). -/
def UvTrisJacobianAligned (wantSign : Int) (uvTris : List UvTriModel) : Prop :=
  0 < uvTris.length ∧
  (wantSign = 1 ∨ wantSign = -1) ∧
  ∀ (t : Nat) (ht : t < uvTris.length),
    let ut := uvTris[t]'ht
    Int.natAbs ut.u0 < 2 ^ 60 ∧ Int.natAbs ut.v0 < 2 ^ 60 ∧
    Int.natAbs ut.u1 < 2 ^ 60 ∧ Int.natAbs ut.v1 < 2 ^ 60 ∧
    Int.natAbs ut.u2 < 2 ^ 60 ∧ Int.natAbs ut.v2 < 2 ^ 60 ∧
    intSign (orient2dDetInt ut.u0 ut.v0 ut.u1 ut.v1 ut.u2 ut.v2) = wantSign

end

end LeanQbe.T.Examples.BRep.Ref
