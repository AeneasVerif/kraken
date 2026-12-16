/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3

/-!
# Pure Mathematical Reference Model for Verified Total 3D Polyhedral BSP/Nef Booleans
  (`BRep/Ref/Bsp3D.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value definitions marked `noncomputable def`) for
Phase 5a verified total 3D polyhedral BSP/Nef Boolean production:
1. Exact integer/homogeneous 3D points `Pt3Int` and planes `Plane3D` (`a*x + b*y + c*z + d = 0`)
   with overflow-safe coordinate/offset bounds (`|a,b,c,x,y,z| <= 2^18`, `|d| <= 2^38`) and exact
   `CReal` / `Set3` open half-space & hyperplane denotations (`evalPlaneReal`, `PlaneZeroSet`,
   `PlaneNegOpen`, `PlanePosOpen`).
2. Algebraic `BspTree` (`leaf` | `node`) with total recursive regularized CSG Boolean producer
   operations (`bspComplement`, `bspUnion`, `bspInter`, `bspDiff`, `bspApplyOp`, `bspPrune`) and
   exact Requicha regularized `Set3` denotation `BspTree.toSet3 := Regularize BspTree.InOpenSet`.
3. Flat LP64 C0 topological-DAG models (`Bsp3DOp`, `Bsp3DNodeModel`, `Bsp3DVertModel`,
   `Bsp3DPolyModel`), acyclicity predicate `Bsp3DFlatWf`, deterministic point-in-tree classifier
   `bsp3dEvalFlat`, and linear-space DAG grafting + bottom-up plane-coincidence pruning models.
4. Exact convex-polygon plane classification (`PlaneSide`, `classifyPoly`), coplanar normal
   tie-breaking rule (`coplanarFilterRule`, `bsp3dKeepPolyA`, `bsp3dKeepPolyB`), oriented 2-chain
   boundary flux cancellation (`bspBoundaryFlux`), and exact `CReal` Sutherland-Hodgman polygon
   splitting (`planeEdgeSplitPt`, `shSplitPoly`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Exact 3D Planes, Overflow Bounds, & `Set3` Half-Space Denotations -/

/-- Maximum flat array element count (`< 2^28`, stride `64` stays `< 2^34 << 2^64`). -/
def bsp3dMaxCount : Nat := 0x0FFFFFFF

/-- Exact symmetric coordinate & normal component bound `2^18 = 262,144`. -/
def bsp3dCoordBound : Int := 262144

/-- Exact symmetric plane offset bound `2^38 = 274,877,906,944`.
Guarantees `|a*x + b*y + c*z + d| <= 3*2^36 + 2^38 = 7*2^36 < 2^39 << 2^63`. -/
def bsp3dPlaneDBound : Int := 274877906944

/-- Exact integer 3D grid / scaled vertex coordinate. -/
structure Pt3Int where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact integer 3D plane `a * x + b * y + c * z + d = 0` with outward normal `(a, b, c)`.
Convention: `eval < 0` is the BACK/INSIDE half-space (`neg` child), `eval > 0` is FRONT/OUTSIDE
(`pos` child). -/
structure Plane3D where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr, Inhabited

/-- Non-degenerate plane predicate: normal vector `(a, b, c) ≠ (0, 0, 0)`. -/
def Plane3D.NonZero (pl : Plane3D) : Prop :=
  pl.a ≠ 0 ∨ pl.b ≠ 0 ∨ pl.c ≠ 0

/-- Exact opposite-orientation plane `(-a, -b, -c, -d)`. -/
def Plane3D.negate (pl : Plane3D) : Plane3D :=
  ⟨-pl.a, -pl.b, -pl.c, -pl.d⟩

/-- Exact coordinate bound `|x|, |y|, |z| ≤ 2^18`. -/
def Pt3Int.Bounded (p : Pt3Int) : Prop :=
  -bsp3dCoordBound ≤ p.x ∧ p.x ≤ bsp3dCoordBound ∧
  -bsp3dCoordBound ≤ p.y ∧ p.y ≤ bsp3dCoordBound ∧
  -bsp3dCoordBound ≤ p.z ∧ p.z ≤ bsp3dCoordBound

/-- Exact plane coefficient bound `|a|, |b|, |c| ≤ 2^18`, `|d| ≤ 2^38`, non-zero normal. -/
def Plane3D.Bounded (pl : Plane3D) : Prop :=
  -bsp3dCoordBound ≤ pl.a ∧ pl.a ≤ bsp3dCoordBound ∧
  -bsp3dCoordBound ≤ pl.b ∧ pl.b ≤ bsp3dCoordBound ∧
  -bsp3dCoordBound ≤ pl.c ∧ pl.c ≤ bsp3dCoordBound ∧
  -bsp3dPlaneDBound ≤ pl.d ∧ pl.d ≤ bsp3dPlaneDBound ∧
  pl.NonZero

/-- Exact integer plane evaluation `a*x + b*y + c*z + d`. -/
def evalPlaneInt (p : Pt3Int) (pl : Plane3D) : Int :=
  pl.a * p.x + pl.b * p.y + pl.c * p.z + pl.d

/-- Exact integer sign function returning `-1`, `0`, or `+1`. -/
def bspIntSign (v : Int) : Int :=
  if v < 0 then -1 else if 0 < v then 1 else 0

/-- Exact integer 3D dot product of two plane normals. -/
def planeNormalDot (p q : Plane3D) : Int :=
  p.a * q.a + p.b * q.b + p.c * q.c

/-- Embed an integer 3D point into `Pt3 = CReal³`. -/
noncomputable def pt3OfInt (p : Pt3Int) : Pt3 :=
  (CReal.ofRat (p.x : Rat), CReal.ofRat (p.y : Rat), CReal.ofRat (p.z : Rat))

/-- Exact `CReal` evaluation of integer plane `pl` at `p : Pt3`. -/
noncomputable def evalPlaneReal (p : Pt3) (pl : Plane3D) : CReal :=
  CReal.ofRat (pl.a : Rat) * p.1 +
  CReal.ofRat (pl.b : Rat) * p.2.1 +
  CReal.ofRat (pl.c : Rat) * p.2.2 +
  CReal.ofRat (pl.d : Rat)

/-- Exact zero-set hyperplane `{p ∈ ℝ³ | pl(p) = 0}`. -/
def PlaneZeroSet (pl : Plane3D) : Set3 :=
  fun p => evalPlaneReal p pl = (0 : CReal)

/-- Exact open negative (inside/back) half-space `{p ∈ ℝ³ | pl(p) < 0}`. -/
def PlaneNegOpen (pl : Plane3D) : Set3 :=
  fun p => evalPlaneReal p pl < (0 : CReal)

/-- Exact open positive (outside/front) half-space `{p ∈ ℝ³ | 0 < pl(p)}`. -/
def PlanePosOpen (pl : Plane3D) : Set3 :=
  fun p => (0 : CReal) < evalPlaneReal p pl

/-! ## 2. Algebraic `BspTree` & Total Regularized Boolean Producer Operations -/

/-- Algebraic 3D Binary Space Partitioning tree.
`leaf true` = universal solid `ℝ³`; `leaf false` = empty solid `∅`;
`node pl neg pos` partitions `ℝ³` along `pl` into `neg` (`pl < 0`) and `pos` (`pl > 0`). -/
inductive BspTree where
  | leaf (solid : Bool)
  | node (pl : Plane3D) (neg pos : BspTree)
  deriving DecidableEq, Repr, Inhabited

/-- All splitting planes in a `BspTree` have non-zero normal vectors. -/
def BspTree.AllNonZero : BspTree → Prop
  | .leaf _ => True
  | .node pl neg pos => pl.NonZero ∧ neg.AllNonZero ∧ pos.AllNonZero

/-- Closed empty-interior union of all splitting hyperplanes appearing in `t`. -/
def BspTree.planesSet : BspTree → Set3
  | .leaf _ => fun _ => False
  | .node pl neg pos => fun p => PlaneZeroSet pl p ∨ neg.planesSet p ∨ pos.planesSet p

/-- Open-cell point membership of a `BspTree` over `Pt3 = CReal³`
(points strictly off splitting planes along their root-to-leaf path). -/
def BspTree.InOpenSet : BspTree → Set3
  | .leaf b => fun _ => b = true
  | .node pl neg pos => fun p =>
      (evalPlaneReal p pl < (0 : CReal) ∧ neg.InOpenSet p) ∨
      ((0 : CReal) < evalPlaneReal p pl ∧ pos.InOpenSet p)

/-- Exact Requicha regularized solid denotation `Closure (Interior t.InOpenSet)` over `Set3`. -/
def BspTree.toSet3 (t : BspTree) : Set3 :=
  Regularize t.InOpenSet

/-- Exact Boolean truth table for `BoolOp` (`UNION`, `INTER`, `DIFF`). -/
def bspBoolOp : BoolOp → Bool → Bool → Bool
  | .union, a, b => a || b
  | .inter, a, b => a && b
  | .diff,  a, b => a && !b

/-- Total recursive BSP tree complement (`leaf b -> leaf !b`). -/
def bspComplement : BspTree → BspTree
  | .leaf b => .leaf (!b)
  | .node pl neg pos => .node pl (bspComplement neg) (bspComplement pos)

/-- Total recursive BSP tree regularized union `A ∪* B`. -/
def bspUnion : BspTree → BspTree → BspTree
  | .leaf true,  _ => .leaf true
  | .leaf false, b => b
  | .node pl neg pos, b => .node pl (bspUnion neg b) (bspUnion pos b)

/-- Total recursive BSP tree regularized intersection `A ∩* B`. -/
def bspInter : BspTree → BspTree → BspTree
  | .leaf true,  b => b
  | .leaf false, _ => .leaf false
  | .node pl neg pos, b => .node pl (bspInter neg b) (bspInter pos b)

/-- Total recursive BSP tree regularized difference `A \* B`. -/
def bspDiff : BspTree → BspTree → BspTree
  | .leaf true,  b => bspComplement b
  | .leaf false, _ => .leaf false
  | .node pl neg pos, b => .node pl (bspDiff neg b) (bspDiff pos b)

/-- Unified total regularized BSP Boolean producer `bspApplyOp op A B`. -/
def bspApplyOp : BoolOp → BspTree → BspTree → BspTree
  | .union, a, b => bspUnion a b
  | .inter, a, b => bspInter a b
  | .diff,  a, b => bspDiff a b

/-- Bottom-up redundant-leaf pruning (`node pl (leaf b) (leaf b) -> leaf b`). -/
def bspPrune : BspTree → BspTree
  | .leaf b => .leaf b
  | .node pl neg pos =>
      match bspPrune neg, bspPrune pos with
      | .leaf b1, .leaf b2 => if b1 == b2 then .leaf b1 else .node pl (.leaf b1) (.leaf b2)
      | n', p' => .node pl n' p'

/-- Integer-point BSP classification (`0 = OUT`, `1 = IN`, `2 = ON_BOUNDARY`). -/
def bspTreeEvalInt : BspTree → Pt3Int → Nat
  | .leaf b, _ => if b then 1 else 0
  | .node pl neg pos, p =>
      let v := evalPlaneInt p pl
      if v < 0 then bspTreeEvalInt neg p
      else if 0 < v then bspTreeEvalInt pos p
      else 2

/-! ## 3. Flat LP64 C0 Topological-DAG Models (`Bsp3DNodeModel`, `Bsp3DPolyModel`, `Bsp3DOp`) -/

/-- Numeric C0 Boolean op tag matching `BREP_OP_*` (`0=UNION, 1=INTER, 2=DIFF`). -/
abbrev Bsp3DOp : Type := BoolOp

/-- Decode numeric C0 opcode (`0=UNION, 1=INTER, 2=DIFF`) to `Bsp3DOp`. -/
def bsp3dOpOfNat (op : Nat) : Bsp3DOp :=
  match op with
  | 0 => .union
  | 1 => .inter
  | _ => .diff

/-- Point-in-solid classification constants matching `BREP_CLASS_*`. -/
def bspClassOut : Nat := 0
def bspClassIn : Nat := 1
def bspClassOnBnd : Nat := 2

/-- Pure model of 64-byte LP64 `BrepBsp3DNode` (8 × 64-bit words, stride 64). -/
structure Bsp3DNodeModel where
  a        : Int
  b        : Int
  c        : Int
  d        : Int
  isLeaf   : Nat
  solid    : Nat
  childNeg : Nat
  childPos : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Extract the supporting `Plane3D` of a flat BSP node. -/
def Bsp3DNodeModel.plane (nd : Bsp3DNodeModel) : Plane3D :=
  ⟨nd.a, nd.b, nd.c, nd.d⟩

/-- Pure model of 32-byte LP64 `BrepBsp3DVert` (4 × 64-bit words, stride 32). -/
structure Bsp3DVertModel where
  x   : Int
  y   : Int
  z   : Int
  pad : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Extract integer point `Pt3Int` from a `Bsp3DVertModel`. -/
def Bsp3DVertModel.pt (v : Bsp3DVertModel) : Pt3Int :=
  ⟨v.x, v.y, v.z⟩

/-- Pure model of 64-byte LP64 `BrepBsp3DPoly` (8 × 64-bit words, stride 64). -/
structure Bsp3DPolyModel where
  a        : Int
  b        : Int
  c        : Int
  d        : Int
  vStart   : Nat
  vCount   : Nat
  srcSolid : Nat
  faceId   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Extract the supporting `Plane3D` of a `Bsp3DPolyModel`. -/
def Bsp3DPolyModel.plane (poly : Bsp3DPolyModel) : Plane3D :=
  ⟨poly.a, poly.b, poly.c, poly.d⟩

/-- Negate the plane normal & offset of a `Bsp3DPolyModel` (used for cavity walls in `DIFF`). -/
def Bsp3DPolyModel.flipPlane (poly : Bsp3DPolyModel) : Bsp3DPolyModel :=
  { poly with a := -poly.a, b := -poly.b, c := -poly.c, d := -poly.d }

/-- Single flat node validity at index `i` inside an `nNodes`-element topological DAG. -/
def Bsp3DNodeWf (nNodes i : Nat) (nd : Bsp3DNodeModel) : Prop :=
  (nd.isLeaf = 1 ∧ nd.solid ≤ 1 ∧ nd.childNeg = 0 ∧ nd.childPos = 0) ∨
  (nd.isLeaf = 0 ∧ nd.solid = 0 ∧
    i < nd.childNeg ∧ nd.childNeg < nNodes ∧
    i < nd.childPos ∧ nd.childPos < nNodes ∧
    nd.plane.Bounded)

/-- Full flat BSP tree / topological DAG well-formedness certified by `brep_bsp3d_check_tree_wf`.
Enforces non-empty bounded length, strict topological acyclicity (`childNeg > i`, `childPos > i`),
valid leaf tags (`0`/`1`), and non-zero bounded splitting planes. -/
def Bsp3DFlatWf (nodes : List Bsp3DNodeModel) : Prop :=
  0 < nodes.length ∧ nodes.length ≤ bsp3dMaxCount ∧
  ∀ (i : Nat) (hi : i < nodes.length), Bsp3DNodeWf nodes.length i (nodes[i]'hi)

/-- Fuel-bounded decoding of a flat topological-DAG `Bsp3DNodeModel[]` into algebraic `BspTree`.
For well-formed trees (`Bsp3DFlatWf`), `fuel = nodes.length` is exact from any index `idx`. -/
def flatToBspTreeAux (nodes : List Bsp3DNodeModel) : Nat → Nat → BspTree
  | 0, _ => .leaf false
  | fuel + 1, idx =>
      let nd := nodes.getD idx default
      if nd.isLeaf = 1 then
        .leaf (nd.solid == 1)
      else
        .node nd.plane
          (flatToBspTreeAux nodes fuel nd.childNeg)
          (flatToBspTreeAux nodes fuel nd.childPos)

/-- Canonical algebraic `BspTree` denoted by flat DAG `nodes` rooted at `idx` (default root `0`). -/
def flatToBspTree (nodes : List Bsp3DNodeModel) (idx : Nat := 0) : BspTree :=
  flatToBspTreeAux nodes nodes.length idx

/-- Single-node complement transformation (`brep_bsp3d_complement`). -/
def bsp3dCompNode (nd : Bsp3DNodeModel) : Bsp3DNodeModel :=
  if nd.isLeaf == 1 then { nd with solid := 1 - nd.solid } else nd

/-- Flat-array complement transformation (`brep_bsp3d_complement`). -/
def bsp3dCompNodes (nodes : List Bsp3DNodeModel) : List Bsp3DNodeModel :=
  nodes.map bsp3dCompNode

/-- Shift a node of `B` by `+ nA`, optionally complementing leaves when `op = 2` (`DIFF`). -/
def bsp3dShiftNodeB (nA op : Nat) (nd : Bsp3DNodeModel) : Bsp3DNodeModel :=
  if nd.isLeaf == 1 then
    { nd with solid := if op == 2 then 1 - nd.solid else nd.solid, childNeg := 0, childPos := 0 }
  else
    { nd with childNeg := nA + nd.childNeg, childPos := nA + nd.childPos }

/-- Decide whether a leaf of `A` with value `aSolid` is replaced by `B` (or `¬B`) under `op`. -/
def bsp3dShouldGraftB (op aSolid : Nat) : Bool :=
  if op == 0 then aSolid == 0 else aSolid == 1

/-- Linear-space `O(|A| + |B|)` topological-DAG graft for `bsp3d_boolean_merge` (Phase 1). -/
def bsp3dGraftNodes (a b : List Bsp3DNodeModel) (op : Nat) : List Bsp3DNodeModel :=
  let b0 := bsp3dShiftNodeB a.length op (b.getD 0 default)
  let partA := a.map fun nd =>
    if nd.isLeaf == 1 && bsp3dShouldGraftB op nd.solid then b0 else nd
  let partB := b.map (bsp3dShiftNodeB a.length op)
  partA ++ partB

/-- Exact same-plane check `(a1,b1,c1,d1) = (a2,b2,c2,d2)`. -/
def planeSame (p q : Plane3D) : Bool :=
  p.a == q.a && p.b == q.b && p.c == q.c && p.d == q.d

/-- Exact opposite-plane check `(a1,b1,c1,d1) = (-a2,-b2,-c2,-d2)`. -/
def planeOpp (p q : Plane3D) : Bool :=
  p.a == -q.a && p.b == -q.b && p.c == -q.c && p.d == -q.d

/-- One bottom-up pruning step at index `i` (`brep_bsp3d_prune_inplace`):
short-circuits direct identical/opposite-plane children and collapses identical leaf pairs. -/
def bsp3dPruneStep (nodes : List Bsp3DNodeModel) (i : Nat) : List Bsp3DNodeModel :=
  let nd := nodes.getD i default
  if nd.isLeaf == 1 then nodes
  else
    let cneg0 := nd.childNeg
    let cpos0 := nd.childPos
    let nNeg := nodes.getD cneg0 default
    let cneg1 :=
      if nNeg.isLeaf == 0 then
        if planeSame nNeg.plane nd.plane then nNeg.childNeg
        else if planeOpp nNeg.plane nd.plane then nNeg.childPos
        else cneg0
      else cneg0
    let nPos := nodes.getD cpos0 default
    let cpos1 :=
      if nPos.isLeaf == 0 then
        if planeSame nPos.plane nd.plane then nPos.childPos
        else if planeOpp nPos.plane nd.plane then nPos.childNeg
        else cpos0
      else cpos0
    let finNeg := nodes.getD cneg1 default
    let finPos := nodes.getD cpos1 default
    let nd' :=
      if finNeg.isLeaf == 1 && finPos.isLeaf == 1 && finNeg.solid == finPos.solid then
        { a := 0, b := 0, c := 0, d := 0, isLeaf := 1, solid := finNeg.solid,
          childNeg := 0, childPos := 0 }
      else
        { nd with childNeg := cneg1, childPos := cpos1 }
    nodes.set i nd'

/-- Bottom-up pruning pass from `rem - 1` down to `0`. -/
def bsp3dPruneDown : List Bsp3DNodeModel → Nat → List Bsp3DNodeModel
  | nodes, 0 => nodes
  | nodes, rem + 1 => bsp3dPruneDown (bsp3dPruneStep nodes rem) rem

/-- Full in-place bottom-up DAG pruner matching `brep_bsp3d_prune_inplace`. -/
def bsp3dPruneNodes (nodes : List Bsp3DNodeModel) : List Bsp3DNodeModel :=
  bsp3dPruneDown nodes nodes.length

/-- Output node count returned by `brep_bsp3d_prune_inplace` (`1` if root collapsed to leaf). -/
def bsp3dPrunedCount (nodes : List Bsp3DNodeModel) : Nat :=
  let pr := bsp3dPruneNodes nodes
  if (pr.getD 0 default).isLeaf == 1 then 1 else pr.length

/-- Full flat-array BSP Boolean producer matching `brep_bsp3d_boolean_merge`. -/
def bsp3dMergeNodes (a b : List Bsp3DNodeModel) (op : Nat) : List Bsp3DNodeModel :=
  let pr := bsp3dPruneNodes (bsp3dGraftNodes a b op)
  if (pr.getD 0 default).isLeaf == 1 then pr.take 1 else pr

/-! ## 4. Convex Polygon Classification, Coplanar Tie-Breaking, Flux, & Sutherland-Hodgman -/

/-- Exact polygon-vs-plane classification outcome matching `brep_bsp3d_classify_poly`. -/
inductive PlaneSide where
  | back         -- 0: all vertices ≤ 0, ≥ 1 vertex < 0
  | front        -- 1: all vertices ≥ 0, ≥ 1 vertex > 0
  | coplanarSame -- 2: all vertices = 0, normal dot > 0
  | coplanarOpp  -- 3: all vertices = 0, normal dot < 0
  | spanning     -- 4: ≥ 1 vertex < 0 and ≥ 1 vertex > 0
  | invalid      -- 6: out-of-bounds / degenerate normal / inconsistent zero dot
  deriving DecidableEq, Repr, Inhabited

/-- Numeric C0 encoding of `PlaneSide`. -/
def PlaneSide.toNat : PlaneSide → Nat
  | .back         => 0
  | .front        => 1
  | .coplanarSame => 2
  | .coplanarOpp  => 3
  | .spanning     => 4
  | .invalid      => 6

/-- Check whether a `Bsp3DPolyModel` has a valid vertex slice and bounded non-zero plane. -/
def Bsp3DPolyWf (verts : List Bsp3DVertModel) (poly : Bsp3DPolyModel) : Prop :=
  verts.length ≤ bsp3dMaxCount ∧
  3 ≤ poly.vCount ∧
  poly.vStart ≤ verts.length ∧
  poly.vCount ≤ verts.length - poly.vStart ∧
  poly.plane.Bounded ∧
  ∀ (k : Nat), k < poly.vCount →
    (verts.getD (poly.vStart + k) default).pt.Bounded

/-- Pure convex-polygon vs plane classifier over integer vertices (`brep_bsp3d_classify_poly`). -/
def classifyPolyAux (verts : List Bsp3DVertModel) (vStart : Nat) (pl : Plane3D) :
    Nat → Bool → Bool → Bool × Bool
  | 0, hasNeg, hasPos => (hasNeg, hasPos)
  | k + 1, hasNeg, hasPos =>
      let v := evalPlaneInt (verts.getD (vStart + k) default).pt pl
      classifyPolyAux verts vStart pl k (hasNeg || decide (v < 0)) (hasPos || decide (0 < v))

/-- Pure polygon-vs-plane classification model (`classifyPoly`). -/
def classifyPoly (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel) (pl : Plane3D) :
    PlaneSide :=
  let (hasNeg, hasPos) := classifyPolyAux verts poly.vStart pl poly.vCount false false
  if hasNeg && hasPos then .spanning
  else if hasNeg then .back
  else if hasPos then .front
  else
    let dot := planeNormalDot poly.plane pl
    if 0 < dot then .coplanarSame
    else if dot < 0 then .coplanarOpp
    else .invalid

/-- Single-sided polygon classification in a flat BSP DAG (`probeSign = 0` probes `-ε*n_F`,
`probeSign = 1` probes `+ε*n_F`; returns `0=OUT, 1=IN, 2=SPLIT_NEEDED, 6=ERR`). -/
def classifyPolySidedAux (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel)
    (tree : List Bsp3DNodeModel) (probeSign : Nat) : Nat → Nat → Nat
  | 0, _ => 6
  | fuel + 1, idx =>
      let nd := tree.getD idx default
      if nd.isLeaf == 1 then nd.solid
      else
        match classifyPoly poly verts nd.plane with
        | .back => classifyPolySidedAux poly verts tree probeSign fuel nd.childNeg
        | .front => classifyPolySidedAux poly verts tree probeSign fuel nd.childPos
        | .coplanarSame =>
            let nxt := if probeSign == 0 then nd.childNeg else nd.childPos
            classifyPolySidedAux poly verts tree probeSign fuel nxt
        | .coplanarOpp =>
            let nxt := if probeSign == 0 then nd.childPos else nd.childNeg
            classifyPolySidedAux poly verts tree probeSign fuel nxt
        | .spanning => 2
        | .invalid => 6

/-- Single-sided polygon classification from root `0` of flat tree `tree`. -/
def classifyPolySided (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel)
    (tree : List Bsp3DNodeModel) (probeSign : Nat) : Nat :=
  classifyPolySidedAux poly verts tree probeSign tree.length 0

/-- Exact coplanar tie-breaking survival rule for a face of solid `A` (`srcSolid = 0`) given
membership `(inBNeg, inBPos)` of solid `B` on the inside (`-ε*n`) and outside (`+ε*n`) sides. -/
def bsp3dKeepPolyA : BoolOp → Bool → Bool → Bool
  | .union, _,     inBPos => !inBPos
  | .inter, inBNeg, _     => inBNeg
  | .diff,  inBNeg, _     => !inBNeg

/-- Exact coplanar tie-breaking survival rule for a face of solid `B` (`srcSolid = 1`) given
membership `(inANeg, inAPos)` of solid `A` on the inside (`-ε*n`) and outside (`+ε*n`) sides.
(Drops all coplanar overlaps with `A` because `A` breaks ties; keeps `DIFF` walls strictly inside
`A` with flipped outward normal!) -/
def bsp3dKeepPolyB : BoolOp → Bool → Bool → Bool
  | .union, inANeg, inAPos => !inANeg && !inAPos
  | .inter, inANeg, inAPos => inANeg && inAPos
  | .diff,  inANeg, inAPos => inANeg && inAPos

/-- Unified coplanar tie-breaking filter rule (`srcSolid = 0` for `A`, `1` for `B`). -/
def coplanarFilterRule (op : BoolOp) (srcSolid : Nat) (otherNeg otherPos : Bool) : Bool :=
  if srcSolid == 0 then bsp3dKeepPolyA op otherNeg otherPos
  else bsp3dKeepPolyB op otherNeg otherPos

/-- Full polygon-in-tree classification (`0=DISCARD, 1=KEEP, 2=SPLIT_NEEDED, 6=ERR`). -/
def classifyPolyInTree (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel)
    (tree : List Bsp3DNodeModel) (op : Nat) : Nat :=
  if poly.srcSolid == 0 then
    if op == 0 then
      let sp := classifyPolySided poly verts tree 1
      if sp == 0 then 1 else if sp == 1 then 0 else sp
    else if op == 1 then
      let sn := classifyPolySided poly verts tree 0
      if sn == 1 then 1 else if sn == 0 then 0 else sn
    else
      let sn := classifyPolySided poly verts tree 0
      if sn == 0 then 1 else if sn == 1 then 0 else sn
  else
    let sn := classifyPolySided poly verts tree 0
    if sn >= 2 then sn
    else
      let sp := classifyPolySided poly verts tree 1
      if sp >= 2 then sp
      else if op == 0 then
        if sn == 0 && sp == 0 then 1 else 0
      else
        if sn == 1 && sp == 1 then 1 else 0

/-- Exact oriented 2-chain boundary flux of a solid transitioning from `inNeg` (side `-ε*n`) to
`inPos` (side `+ε*n`): `+1` (outward `+n`), `-1` (outward `-n`), `0` (no boundary). -/
def bspBoundaryFlux (inNeg inPos : Bool) : Int :=
  (if inNeg then (1 : Int) else 0) - (if inPos then (1 : Int) else 0)

/-- Oriented boundary flux contributed by solid `A`'s faces under `coplanarFilterRule`. -/
def bspFluxContribA (op : BoolOp) (aNeg aPos bNeg bPos : Bool) : Int :=
  if aNeg && !aPos then
    if bsp3dKeepPolyA op bNeg bPos then 1 else 0
  else if !aNeg && aPos then
    if bsp3dKeepPolyA op bPos bNeg then -1 else 0
  else 0

/-- Oriented boundary flux contributed by solid `B`'s faces under `coplanarFilterRule`
(including normal flip `-1` on `DIFF`). -/
def bspFluxContribB (op : BoolOp) (aNeg aPos bNeg bPos : Bool) : Int :=
  let sgn : Int := if op == .diff then -1 else 1
  if bNeg && !bPos then
    if bsp3dKeepPolyB op aNeg aPos then sgn else 0
  else if !bNeg && bPos then
    if bsp3dKeepPolyB op aPos aNeg then -sgn else 0
  else 0

/-- Exact `CReal` intersection parameter `t = pl(p) / (pl(p) - pl(q))` of segment `p -> q`
crossing plane `pl`. -/
noncomputable def planeEdgeSplitParam (pl : Plane3D) (p q : Pt3) : CReal :=
  let dp := evalPlaneReal p pl
  let dq := evalPlaneReal q pl
  dp / (dp - dq)

/-- Exact `CReal` intersection point of segment `p -> q` with plane `pl`. -/
noncomputable def planeEdgeSplitPt (pl : Plane3D) (p q : Pt3) : Pt3 :=
  let t := planeEdgeSplitParam pl p q
  (p.1 + t * (q.1 - p.1), p.2.1 + t * (q.2.1 - p.2.1), p.2.2 + t * (q.2.2 - p.2.2))

/-- Exact Sutherland-Hodgman directed edge clip to closed negative half-space `pl(x) ≤ 0`. -/
noncomputable def shClipEdgeNeg (pl : Plane3D) (p q : Pt3) : List Pt3 :=
  open Classical in
  let pIn := evalPlaneReal p pl ≤ (0 : CReal)
  let qIn := evalPlaneReal q pl ≤ (0 : CReal)
  if pIn then
    if qIn then [q] else [planeEdgeSplitPt pl p q]
  else
    if qIn then [planeEdgeSplitPt pl p q, q] else []

/-- Exact Sutherland-Hodgman directed edge clip to closed positive half-space `0 ≤ pl(x)`. -/
noncomputable def shClipEdgePos (pl : Plane3D) (p q : Pt3) : List Pt3 :=
  open Classical in
  let pIn := (0 : CReal) ≤ evalPlaneReal p pl
  let qIn := (0 : CReal) ≤ evalPlaneReal q pl
  if pIn then
    if qIn then [q] else [planeEdgeSplitPt pl p q]
  else
    if qIn then [planeEdgeSplitPt pl p q, q] else []

/-- Exact cyclic edge list of a closed polygon loop `pts` with fallback vertex `dflt`. -/
def polyClosedEdges {α : Type} (dflt : α) (pts : List α) : List (α × α) :=
  (List.range pts.length).map fun i =>
    (pts.getD i dflt, pts.getD (if i + 1 < pts.length then i + 1 else 0) dflt)

/-- Exact Sutherland-Hodgman convex polygon splitter against plane `pl` over `CReal³`.
Returns `(negHalfPoly, posHalfPoly)`. -/
noncomputable def shSplitPoly (pl : Plane3D) (pts : List Pt3) : List Pt3 × List Pt3 :=
  let edges := polyClosedEdges ((0 : CReal), (0 : CReal), (0 : CReal)) pts
  (edges.flatMap (fun e => shClipEdgeNeg pl e.1 e.2),
   edges.flatMap (fun e => shClipEdgePos pl e.1 e.2))

/-- Exact 1-chain directed edge flux of a directed edge `(u, v)` on reference pair `(a, b)`. -/
def shDirectedEdgeFlux {α : Type} [DecidableEq α] (u v a b : α) : Int :=
  (if u = a ∧ v = b then (1 : Int) else 0) - (if u = b ∧ v = a then (1 : Int) else 0)

/-- Exact output face list written by `brep_bsp3d_filter_faces` (for well-formed inputs). -/
def bsp3dFilterKeptPolys (polys : List Bsp3DPolyModel) (verts : List Bsp3DVertModel)
    (tree : List Bsp3DNodeModel) (op : Nat) : List Bsp3DPolyModel :=
  polys.filterMap fun p =>
    if classifyPolyInTree p verts tree op == 1 then
      some (if op == 2 && p.srcSolid == 1 then p.flipPlane else p)
    else none

/-- Exact count of `SPLIT_NEEDED` polygons encountered by `brep_bsp3d_filter_faces`. -/
def bsp3dFilterSplitCount (polys : List Bsp3DPolyModel) (verts : List Bsp3DVertModel)
    (tree : List Bsp3DNodeModel) (op : Nat) : Nat :=
  (polys.filter fun p => classifyPolyInTree p verts tree op == 2).length

end

end LeanQbe.T.Examples.BRep.Ref
