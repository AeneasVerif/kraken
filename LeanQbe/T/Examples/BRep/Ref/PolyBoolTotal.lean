/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Bsp3D

/-!
# Pure Mathematical Reference Model for Total Exact Polyhedral B-Rep Booleans
  (`BRep/Ref/PolyBoolTotal.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems/lemmas, `0` C0/Spec/Proof
imports, `100%` `@[expose]`, all `CReal`/`Rat` value definitions marked `noncomputable def`) for
Track `T1` (`NativeBRepPolyBoolTotal`), closing all three polyhedral Boolean gaps:
1. Arbitrary-precision base-`2^32` multi-limb integers (`pbtLimbBase`, `pbtLimbsVal`, `PbtNumModel`,
   `PbtArenaState`) and homogeneous 3D rational geometry (`HomPt3`, `HomPlane3`) with ZERO `2^18`
   coordinate cap and exact `CReal³` denotations (`homPtToPt3`, `evalHomPlaneInt`,
   `evalHomPlaneReal`).
2. Exact homogeneous edge-plane intersection (`homEdgeIsect`) with `W* = |e1|*W0 + |e0|*W1 > 0`
   and `eval(P*, H) = 0` identically in `ℤ`, plus total arbitrary-precision Sutherland-Hodgman
   polygon splitting (`pbtShSplitHom`) and iterative worklist BSP filtering (`pbtWorkWeight`,
   `pbtFilterWorkStep`, `pbtFilterPolyInBsp`) with ZERO `SPLIT_NEEDED` exits.
3. Exact homogeneous 2D coplanar seam cancellation (`PbtDirEdgeModel`, `pbtCancelSeams`,
   `pbtEdgeChainFlux`), exact arbitrary-precision dihedral cyclic ordering (`pbtDihedralLt`,
   `pbtPairPinchEdge`), and cellular multi-shell extraction (`PbtCellHeModel`, `PbtCellManifoldOk`,
   `pbtExtractShells`) decomposing non-manifold edge/vertex pinches into disjoint-interior
   watertight 2-manifold closed shells.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Base-`2^32` Arbitrary-Precision Multi-Limb Integers & Homogeneous `ℚ³` Geometry -/

/-- Maximum flat array/limb count (`< 2^28`). -/
def pbtMaxCount : Nat := 0x0FFFFFFF

/-- Limb radix `B = 2^32 = 4,294,967,296`. -/
def pbtLimbBase : Nat := 4294967296

/-- Exact unsigned value of a little-endian base-`2^32` limb list. -/
def pbtLimbsVal : List Nat → Nat
  | [] => 0
  | w :: ws => w + pbtLimbBase * pbtLimbsVal ws

/-- Signed arbitrary-precision base-`2^32` integer descriptor (mirrors 32-byte `BrepPbtNum`). -/
structure PbtNumModel where
  off : Nat
  len : Nat
  neg : Nat
  pad : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Canonical validity of a `PbtNumModel` inside committed limb table `limbs`. -/
def PbtNumWf (limbs : List Nat) (n : PbtNumModel) : Prop :=
  n.off ≤ limbs.length ∧
  n.len ≤ limbs.length - n.off ∧
  n.neg ≤ 1 ∧
  (n.len = 0 → n.neg = 0) ∧
  (∀ k, k < n.len → limbs.getD (n.off + k) 0 < pbtLimbBase) ∧
  (0 < n.len → 0 < limbs.getD (n.off + n.len - 1) 0)

/-- Extract the active limb slice of `n` from `limbs`. -/
def pbtNumSlice (limbs : List Nat) (n : PbtNumModel) : List Nat :=
  (limbs.drop n.off).take n.len

/-- Exact signed `Int` denoted by `n` inside limb table `limbs`. -/
def pbtNumVal (limbs : List Nat) (n : PbtNumModel) : Int :=
  let mag : Int := (pbtLimbsVal (pbtNumSlice limbs n) : Int)
  if n.neg = 1 then -mag else mag

/-- Monotonic limb-arena state (`limbs.length = cap`, prefix `0..len-1` committed). -/
structure PbtArenaState where
  limbs : List Nat
  len   : Nat
  cap   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `PbtArenaState`. -/
def PbtArenaState.Wf (st : PbtArenaState) : Prop :=
  st.len ≤ st.cap ∧ st.cap ≤ pbtMaxCount ∧ st.limbs.length = st.cap ∧
  ∀ i, i < st.len → st.limbs.getD i 0 < pbtLimbBase

/-- Monotonic arena extension: committed prefix `0..s1.len-1` is preserved verbatim. -/
def PbtArenaState.Extends (s1 s2 : PbtArenaState) : Prop :=
  s1.cap = s2.cap ∧ s1.len ≤ s2.len ∧
  ∀ i, i < s1.len → s2.limbs.getD i 0 = s1.limbs.getD i 0

/-- Exact `Int` sign function returning `-1`, `0`, or `+1`. -/
def pbtIntSign (z : Int) : Int :=
  if z < 0 then -1 else if 0 < z then 1 else 0

/-- Exact mathematical homogeneous 3D rational point `(X, Y, Z, W)` for `(X/W, Y/W, Z/W)`. -/
structure HomPt3 where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq, Repr, Inhabited

/-- Valid homogeneous 3D rational point: strictly positive denominator `W > 0`. -/
def HomPt3.Valid (p : HomPt3) : Prop :=
  0 < p.w

/-- Exact homogeneous 3D rational point equality `X1*W2 = X2*W1 ∧ Y1*W2 = Y2*W1 ∧ Z1*W2 = Z2*W1`. -/
def homPtEq (p q : HomPt3) : Bool :=
  p.x * q.w == q.x * p.w && p.y * q.w == q.y * p.w && p.z * q.w == q.z * p.w

/-- Exact mathematical homogeneous 3D oriented plane `A*x + B*y + C*z + D = 0`. -/
structure HomPlane3 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr, Inhabited

/-- Non-degenerate homogeneous plane: `(A, B, C) ≠ (0, 0, 0)`. -/
def HomPlane3.NonZero (pl : HomPlane3) : Prop :=
  pl.a ≠ 0 ∨ pl.b ≠ 0 ∨ pl.c ≠ 0

/-- Negated homogeneous plane `(-A, -B, -C, -D)`. -/
def HomPlane3.negate (pl : HomPlane3) : HomPlane3 :=
  ⟨-pl.a, -pl.b, -pl.c, -pl.d⟩

/-- Exact arbitrary-precision homogeneous plane evaluation `A*X + B*Y + C*Z + D*W ∈ ℤ`. -/
def evalHomPlaneInt (p : HomPt3) (pl : HomPlane3) : Int :=
  pl.a * p.x + pl.b * p.y + pl.c * p.z + pl.d * p.w

/-- Exact arbitrary-precision normal dot product `A1*A2 + B1*B2 + C1*C2 ∈ ℤ`. -/
def homPlaneDot (p q : HomPlane3) : Int :=
  p.a * q.a + p.b * q.b + p.c * q.c

/-- Embed a homogeneous rational point `p` (`W > 0`) into `Pt3 = CReal³`. -/
noncomputable def homPtToPt3 (p : HomPt3) : Pt3 :=
  let rw : CReal := CReal.ofRat (p.w : Rat)
  (CReal.ofRat (p.x : Rat) / rw,
   CReal.ofRat (p.y : Rat) / rw,
   CReal.ofRat (p.z : Rat) / rw)

/-- Alias for exact `CReal³` rational point denotation of a homogeneous point. -/
noncomputable abbrev PbtHomPtVal (p : HomPt3) : Pt3 := homPtToPt3 p

/-- Exact unsigned 4-coordinate GCD `gcd(gcd(gcd(|w|, |x|), |y|), |z|)` of a homogeneous point. -/
def pbtHomPtGcd (p : HomPt3) : Nat :=
  Nat.gcd (Nat.gcd (Nat.gcd p.w.natAbs p.x.natAbs) p.y.natAbs) p.z.natAbs

/-- Exact homogeneous GCD reduction dividing `(x, y, z, w)` by `pbtHomPtGcd p` (`w > 0`). -/
def pbtReduceHomPt (p : HomPt3) : HomPt3 :=
  let g := pbtHomPtGcd p
  if g ≤ 1 then p
  else ⟨p.x / (g : Int), p.y / (g : Int), p.z / (g : Int), p.w / (g : Int)⟩

/-- Exact arena limb headroom sufficient for `brep_pbt_bi_divrem_mag` / `brep_pbt_bi_divexact`. -/
def pbtDivArenaBound (alen blen : Nat) : Nat :=
  alen + blen + 1

/-- Exact Euclidean potential `Nat.log2(a * b) + 1 + [a < b]` strictly decreasing every step. -/
def pbtGcdStepsBound (a b : Nat) : Nat :=
  if b = 0 then 0 else Nat.log2 (a * b) + 1 + (if a < b then 1 else 0)

/-- Exact arena limb headroom sufficient for total `brep_pbt_bi_gcd` (zero artificial iter cap). -/
def pbtGcdArenaBound (alen blen : Nat) : Nat :=
  (32 * (alen + blen) + 2) * (2 * max alen blen + 1) + 2

/-- Exact arena limb headroom sufficient for total `brep_pbt_reduce_hom_pt` at max limb len. -/
def pbtReduceHomPtArenaBound (maxLimbs : Nat) : Nat :=
  3 * pbtGcdArenaBound maxLimbs maxLimbs + 4 * pbtDivArenaBound maxLimbs maxLimbs

/-- Embed a `HomPlane3` as an arbitrary-precision `Plane3D` (same `(a,b,c,d)` integers!). -/
def HomPlane3.toPlane3D (pl : HomPlane3) : Plane3D :=
  ⟨pl.a, pl.b, pl.c, pl.d⟩

/-- Exact `CReal` evaluation of homogeneous plane `pl` at `p : Pt3`. -/
noncomputable def evalHomPlaneReal (p : Pt3) (pl : HomPlane3) : CReal :=
  CReal.ofRat (pl.a : Rat) * p.1 +
  CReal.ofRat (pl.b : Rat) * p.2.1 +
  CReal.ofRat (pl.c : Rat) * p.2.2 +
  CReal.ofRat (pl.d : Rat)

/-- Exact zero-set hyperplane `{p ∈ ℝ³ | pl(p) = 0}`. -/
def HomPlaneZeroSet (pl : HomPlane3) : Set3 :=
  fun p => evalHomPlaneReal p pl = (0 : CReal)

/-! ## 2. Exact Homogeneous Edge Intersection & Total Sutherland-Hodgman Polygon Splitting -/

/-- Exact arbitrary-precision homogeneous intersection of straddling edge `p0 -> p1` with plane
where `e0 = evalHomPlaneInt p0 pl`, `e1 = evalHomPlaneInt p1 pl`, `e0 * e1 < 0`:
`s0 = |e1| > 0`, `s1 = |e0| > 0`, `P* = s0 * P0 + s1 * P1`, `W* = s0 * W0 + s1 * W1 > 0`. -/
def homEdgeIsect (p0 p1 : HomPt3) (e0 e1 : Int) : HomPt3 :=
  let s0 : Int := (e1.natAbs : Int)
  let s1 : Int := (e0.natAbs : Int)
  ⟨s0 * p0.x + s1 * p1.x,
   s0 * p0.y + s1 * p1.y,
   s0 * p0.z + s1 * p1.z,
   s0 * p0.w + s1 * p1.w⟩

/-- Exact `CReal` convex combination parameter `t = (|e0|*W1) / (|e1|*W0 + |e0|*W1)` of
`homEdgeIsect p0 p1 e0 e1` along segment `p0 -> p1`. -/
noncomputable def homEdgeIsectParam (p0 p1 : HomPt3) (e0 e1 : Int) : CReal :=
  let s0 : CReal := CReal.ofRat ((e1.natAbs : Int) : Rat)
  let s1 : CReal := CReal.ofRat ((e0.natAbs : Int) : Rat)
  let w0 : CReal := CReal.ofRat (p0.w : Rat)
  let w1 : CReal := CReal.ofRat (p1.w : Rat)
  (s1 * w1) / (s0 * w0 + s1 * w1)

/-- Single-edge emission for negative closed half-space (`eval ≤ 0`) in homogeneous SH split,
immediately applying exact mid-BSP homogeneous GCD reduction `pbtReduceHomPt`. -/
def pbtShEmitEdgeNeg (pl : HomPlane3) (p0 p1 : HomPt3) : List HomPt3 :=
  let e0 := evalHomPlaneInt p0 pl
  let e1 := evalHomPlaneInt p1 pl
  let v0 := if e0 ≤ 0 then [p0] else []
  let vc := if (e0 < 0 && 0 < e1) || (0 < e0 && e1 < 0)
    then [pbtReduceHomPt (homEdgeIsect p0 p1 e0 e1)] else []
  v0 ++ vc

/-- Single-edge emission for positive closed half-space (`eval ≥ 0`) in homogeneous SH split,
immediately applying exact mid-BSP homogeneous GCD reduction `pbtReduceHomPt`. -/
def pbtShEmitEdgePos (pl : HomPlane3) (p0 p1 : HomPt3) : List HomPt3 :=
  let e0 := evalHomPlaneInt p0 pl
  let e1 := evalHomPlaneInt p1 pl
  let v0 := if 0 ≤ e0 then [p0] else []
  let vc := if (e0 < 0 && 0 < e1) || (0 < e0 && e1 < 0)
    then [pbtReduceHomPt (homEdgeIsect p0 p1 e0 e1)] else []
  v0 ++ vc

/-- Split classification outcome for `brep_pbt_sh_split_poly_hom`. -/
inductive PbtSplitKind where
  | coplanar -- 0: all vertices on plane
  | back     -- 1: all ≤ 0, ≥ 1 < 0
  | front    -- 2: all ≥ 0, ≥ 1 > 0
  | both     -- 3: straddling (≥ 1 < 0 and ≥ 1 > 0)
  deriving DecidableEq, Repr, Inhabited

/-- Numeric C0 return code for `PbtSplitKind`. -/
def PbtSplitKind.toNat : PbtSplitKind → Nat
  | .coplanar => 0
  | .back     => 1
  | .front    => 2
  | .both     => 3

/-- Pure total homogeneous Sutherland-Hodgman polygon splitter against `pl`. -/
def pbtShSplitHom (pl : HomPlane3) (pts : List HomPt3) :
    PbtSplitKind × List HomPt3 × List HomPt3 :=
  let hasNeg := pts.any fun p => decide (evalHomPlaneInt p pl < 0)
  let hasPos := pts.any fun p => decide (0 < evalHomPlaneInt p pl)
  if !hasNeg && !hasPos then
    (.coplanar, [], [])
  else if !hasPos then
    (.back, pts, [])
  else if !hasNeg then
    (.front, [], pts)
  else
    let edges := polyClosedEdges default pts
    let negPts := edges.flatMap fun e => pbtShEmitEdgeNeg pl e.1 e.2
    let posPts := edges.flatMap fun e => pbtShEmitEdgePos pl e.1 e.2
    (.both, negPts, posPts)

/-! ## 3. Flat Homogeneous BSP Tree, Iterative Worklist Filter, & LP64 Struct Models -/

/-- Pure LP64 model of 128-byte `BrepPbtHomPt` (4 × `BrepPbtNum`). -/
structure PbtHomPtModel where
  x : PbtNumModel
  y : PbtNumModel
  z : PbtNumModel
  w : PbtNumModel
  deriving DecidableEq, Repr, Inhabited

/-- Decode a `PbtHomPtModel` in `limbs` to exact mathematical `HomPt3`. -/
def PbtHomPtModel.toHomPt3 (limbs : List Nat) (p : PbtHomPtModel) : HomPt3 :=
  ⟨pbtNumVal limbs p.x, pbtNumVal limbs p.y, pbtNumVal limbs p.z, pbtNumVal limbs p.w⟩

/-- Canonical limb well-formedness of a `PbtHomPtModel` (note: `W > 0` checked separately). -/
def PbtHomPtWf (limbs : List Nat) (p : PbtHomPtModel) : Prop :=
  PbtNumWf limbs p.x ∧ PbtNumWf limbs p.y ∧ PbtNumWf limbs p.z ∧ PbtNumWf limbs p.w

/-- Valid positive-denominator homogeneous point (`PbtHomPtWf` + `W > 0`). -/
def PbtHomPtValid (limbs : List Nat) (p : PbtHomPtModel) : Prop :=
  PbtHomPtWf limbs p ∧ 0 < p.w.len ∧ p.w.neg = 0

/-- Pure LP64 model of 128-byte `BrepPbtHomPlane` (4 × `BrepPbtNum`). -/
structure PbtHomPlaneModel where
  a : PbtNumModel
  b : PbtNumModel
  c : PbtNumModel
  d : PbtNumModel
  deriving DecidableEq, Repr, Inhabited

/-- Decode a `PbtHomPlaneModel` in `limbs` to exact mathematical `HomPlane3`. -/
def PbtHomPlaneModel.toHomPlane3 (limbs : List Nat) (pl : PbtHomPlaneModel) : HomPlane3 :=
  ⟨pbtNumVal limbs pl.a, pbtNumVal limbs pl.b, pbtNumVal limbs pl.c, pbtNumVal limbs pl.d⟩

/-- Canonical limb well-formedness of a `PbtHomPlaneModel`. -/
def PbtHomPlaneWf (limbs : List Nat) (pl : PbtHomPlaneModel) : Prop :=
  PbtNumWf limbs pl.a ∧ PbtNumWf limbs pl.b ∧ PbtNumWf limbs pl.c ∧ PbtNumWf limbs pl.d

/-- Valid non-degenerate homogeneous plane (`PbtHomPlaneWf` + `(A, B, C) ≠ (0, 0, 0)`). -/
def PbtHomPlaneValid (limbs : List Nat) (pl : PbtHomPlaneModel) : Prop :=
  PbtHomPlaneWf limbs pl ∧ (0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len)

/-- Pure LP64 model of 64-byte `BrepPbtBspNode`. -/
structure PbtBspNodeModel where
  isLeaf   : Nat
  solid    : Nat
  planeId  : Nat
  childNeg : Nat
  childPos : Nat
  pad0     : Nat := 0
  pad1     : Nat := 0
  pad2     : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Pure LP64 model of 64-byte `BrepPbtPoly`. -/
structure PbtPolyModel where
  planeId  : Nat
  vStart   : Nat
  vCount   : Nat
  srcSolid : Nat
  faceId   : Nat
  flipped  : Nat
  pad0     : Nat := 0
  pad1     : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Pure LP64 model of 64-byte `BrepPbtWorkItem`. -/
structure PbtWorkItemModel where
  planeId  : Nat
  vStart   : Nat
  vCount   : Nat
  srcSolid : Nat
  faceId   : Nat
  flipped  : Nat
  nodeIdx  : Nat
  stage    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Single flat homogeneous BSP node well-formedness (`brep_pbt_check_bsp_wf`). -/
def PbtBspNodeWf (nNodes nPlanes i : Nat) (planes : List PbtHomPlaneModel)
    (nd : PbtBspNodeModel) : Prop :=
  (nd.isLeaf = 1 ∧ nd.solid ≤ 1 ∧ nd.planeId = 0 ∧ nd.childNeg = 0 ∧ nd.childPos = 0) ∨
  (nd.isLeaf = 0 ∧ nd.solid = 0 ∧
    nd.planeId < nPlanes ∧
    i < nd.childNeg ∧ nd.childNeg < nNodes ∧
    i < nd.childPos ∧ nd.childPos < nNodes ∧
    let pl := planes.getD nd.planeId default
    0 < pl.a.len ∨ 0 < pl.b.len ∨ 0 < pl.c.len)

/-- Full flat homogeneous BSP DAG well-formedness certified by `brep_pbt_check_bsp_wf`. -/
def PbtBspFlatWf (nodes : List PbtBspNodeModel) (planes : List PbtHomPlaneModel) : Prop :=
  0 < nodes.length ∧ nodes.length ≤ pbtMaxCount ∧
  planes.length ≤ pbtMaxCount ∧
  ∀ (i : Nat) (hi : i < nodes.length),
    PbtBspNodeWf nodes.length planes.length i planes (nodes[i]'hi)

/-- Decode a flat homogeneous BSP DAG into algebraic `BspTree` (using exact arbitrary-precision
`Plane3D`s — ZERO `2^18` coordinate cap!). -/
def pbtFlatToBspTreeAux (nodes : List PbtBspNodeModel) (planes : List HomPlane3) :
    Nat → Nat → BspTree
  | 0, _ => .leaf false
  | fuel + 1, idx =>
      let nd := nodes.getD idx default
      if nd.isLeaf = 1 then
        .leaf (nd.solid == 1)
      else
        .node (planes.getD nd.planeId default).toPlane3D
          (pbtFlatToBspTreeAux nodes planes fuel nd.childNeg)
          (pbtFlatToBspTreeAux nodes planes fuel nd.childPos)

/-- Canonical algebraic `BspTree` denoted by flat homogeneous DAG `(nodes, planes)` at `idx`. -/
def pbtFlatToBspTree (nodes : List PbtBspNodeModel) (planes : List HomPlane3)
    (idx : Nat := 0) : BspTree :=
  pbtFlatToBspTreeAux nodes planes nodes.length idx

/-- Pure mathematical homogeneous polygon (supporting plane, vertex list, source, flip flag). -/
structure HomPoly3 where
  plane    : HomPlane3
  verts    : List HomPt3
  srcSolid : Nat
  faceId   : Nat
  flipped  : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Exact `Nat` termination weight for a worklist item `(nodeIdx, stage)` in an `nNodes`-node
topological DAG: strictly decreases on EVERY pop/split/stage-transition step! -/
def pbtWorkItemWeight (nNodes nodeIdx stage : Nat) : Nat :=
  let base := 3 ^ (nNodes - nodeIdx)
  if stage = 0 then base * (3 ^ nNodes + 1) else base

/-- Total termination weight of a worklist stack. -/
def pbtWorkStackWeight (nNodes : Nat) (stk : List (HomPoly3 × Nat × Nat)) : Nat :=
  (stk.map fun item => pbtWorkItemWeight nNodes item.2.1 item.2.2).foldl (· + ·) 0

/-- Pure mathematical total worklist BSP face filter (exact mirror of `brep_pbt_filter_poly_in_bsp`,
ZERO `SPLIT_NEEDED`, ZERO recursion!). Fuel = `pbtWorkStackWeight` proves unconditional totality. -/
def pbtFilterWorkAux (nodes : List PbtBspNodeModel) (planes : List HomPlane3) (op : Nat) :
    Nat → List (HomPoly3 × Nat × Nat) → List HomPoly3 → List HomPoly3
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, (cur, idx, stg) :: rest, acc =>
      let nd := nodes.getD idx default
      if nd.isLeaf == 1 then
        if cur.srcSolid == 0 then
          let keep := if op == 1 then nd.solid == 1 else nd.solid == 0
          let acc' := if keep then acc ++ [cur] else acc
          pbtFilterWorkAux nodes planes op fuel rest acc'
        else
          let want := if op == 0 then 0 else 1
          if nd.solid == want then
            if stg == 0 then
              pbtFilterWorkAux nodes planes op fuel ((cur, 0, 1) :: rest) acc
            else
              let cur' := if op == 2 then { cur with flipped := !cur.flipped } else cur
              pbtFilterWorkAux nodes planes op fuel rest (acc ++ [cur'])
          else
            pbtFilterWorkAux nodes planes op fuel rest acc
      else
        let splPl := planes.getD nd.planeId default
        match pbtShSplitHom splPl cur.verts with
        | (.back, negVs, _) =>
            let pNeg := { cur with verts := negVs }
            pbtFilterWorkAux nodes planes op fuel ((pNeg, nd.childNeg, stg) :: rest) acc
        | (.front, _, posVs) =>
            let pPos := { cur with verts := posVs }
            pbtFilterWorkAux nodes planes op fuel ((pPos, nd.childPos, stg) :: rest) acc
        | (.both, negVs, posVs) =>
            let pNeg := { cur with verts := negVs }
            let pPos := { cur with verts := posVs }
            pbtFilterWorkAux nodes planes op fuel
              ((pNeg, nd.childNeg, stg) :: (pPos, nd.childPos, stg) :: rest) acc
        | (.coplanar, _, _) =>
            let ds := homPlaneDot cur.plane splPl
            let probePos := if cur.srcSolid == 0 then (op == 0) else (stg == 1)
            let goPos := if 0 < ds then probePos else !probePos
            let nxt := if goPos then nd.childPos else nd.childNeg
            pbtFilterWorkAux nodes planes op fuel ((cur, nxt, stg) :: rest) acc

/-- Canonical total arbitrary-precision BSP face filter over `HomPoly3`. -/
def pbtFilterPolyInBsp (nodes : List PbtBspNodeModel) (planes : List HomPlane3)
    (op : Nat) (poly : HomPoly3) : List HomPoly3 :=
  let init := [(poly, 0, 0)]
  pbtFilterWorkAux nodes planes op (pbtWorkStackWeight nodes.length init + 1) init []

/-! ## 4. Coplanar Homogeneous Seam Cancellation, Dihedral Pinch Pairing, & Cellular Shells -/

/-- Pure LP64 model of 32-byte `BrepPbtDirEdge`. -/
structure PbtDirEdgeModel where
  v0        : Nat
  v1        : Nat
  faceId    : Nat
  cancelled : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact 1-chain directed edge flux of a list of active (non-cancelled) homogeneous directed edges
measured on reference pair `(a, b) ∈ (HomPt3)²` using exact homogeneous equality `homPtEq`. -/
def pbtEdgeListFlux (verts : List HomPt3) (edges : List PbtDirEdgeModel) (a b : HomPt3) : Int :=
  edges.foldl (fun acc e =>
    if e.cancelled ≠ 0 then acc
    else
      let u := verts.getD e.v0 default
      let v := verts.getD e.v1 default
      let fwd : Int := if homPtEq u a && homPtEq v b then 1 else 0
      let bwd : Int := if homPtEq u b && homPtEq v a then 1 else 0
      acc + fwd - bwd) 0

/-- Exact 1-to-1 opposite directed seam cancellation pass
(mirrors `brep_pbt_cancel_coplanar_seams`). -/
def pbtCancelSeamsPair (verts : List HomPt3) (edges : List PbtDirEdgeModel)
    (i j : Nat) : List PbtDirEdgeModel :=
  let ei := edges.getD i default
  let ej := edges.getD j default
  if ei.cancelled == 0 && ej.cancelled == 0 &&
     homPtEq (verts.getD ei.v0 default) (verts.getD ej.v1 default) &&
     homPtEq (verts.getD ei.v1 default) (verts.getD ej.v0 default) then
    (edges.set i { ei with cancelled := 1 }).set j { ej with cancelled := 1 }
  else
    edges

/-- Half-plane tag for exact CCW dihedral ordering around edge direction `+d`:
`0` for upper half-plane (`wv > 0 ∨ (wv = 0 ∧ wu > 0)`), `1` for lower half-plane. -/
def pbtHalfPlane (wu wv : Int) : Nat :=
  if 0 < wv || (wv == 0 && 0 < wu) then 0 else 1

/-- Exact arbitrary-precision strict CCW dihedral comparator (`a < b` around `+d`). -/
def pbtDihedralLt (au av bu bv : Int) : Bool :=
  let ha := pbtHalfPlane au av
  let hb := pbtHalfPlane bu bv
  if ha < hb then true
  else if hb < ha then false
  else decide (av * bu < au * bv)

/-- Pure LP64 model of 80-byte `BrepPbtPinchHe` (inward-to-face `(wu, wv)` + `heId` + `dir`). -/
structure PbtPinchHeModel where
  wu   : PbtNumModel
  wv   : PbtNumModel
  heId : Nat
  dir  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Decoded mathematical pinch half-edge with exact arbitrary-precision `(wu, wv)`. -/
structure PbtPinchItem where
  wu   : Int
  wv   : Int
  heId : Nat
  dir  : Nat -- 0 = FWD, 1 = BWD
  deriving DecidableEq, Repr, Inhabited

/-- Exact interior-bounding dihedral twin pairing of a sorted alternating cyclic list of `2k`
incident half-edges (`start = 0` if `dir[0] = 1`, else `start = 1`, pairing
`BWD -> next CCW FWD`). -/
def pbtDihedralTwinPairs (sorted : List PbtPinchItem) : List (Nat × Nat) :=
  let deg := sorted.length
  let start := if (sorted.getD 0 default).dir == 1 then 0 else 1
  (List.range (deg / 2)).map fun k =>
    let i0 := (start + 2 * k) % deg
    let i1 := (start + 2 * k + 1) % deg
    ((sorted.getD i0 default).heId, (sorted.getD i1 default).heId)

/-- Pure LP64 model of 64-byte `BrepPbtCellHe` (`brep_pbt_extract_cellular_shells`). -/
structure PbtCellHeModel where
  faceId : Nat
  v0     : Nat
  v1     : Nat
  twin   : Nat
  next   : Nat
  prev   : Nat
  pad0   : Nat := 0
  pad1   : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Exact watertight cellular 2-manifold involution & closed face-loop validity predicate
(`∂C = 0`, `twin[twin[h]] = h`, `twin[h] ≠ h`, opposite vertices, bijective `next`/`prev`). -/
def PbtCellManifoldOk (hes : List PbtCellHeModel) (nFaces : Nat) : Prop :=
  (hes.length = 0 ∧ nFaces = 0) ∨
  (0 < hes.length ∧ 0 < nFaces ∧ hes.length ≤ pbtMaxCount ∧ nFaces ≤ pbtMaxCount ∧
    ∀ (h : Nat) (hh : h < hes.length),
      let e := hes[h]'hh
      e.faceId < nFaces ∧
      ∃ (htw : e.twin < hes.length) (hnx : e.next < hes.length) (hpv : e.prev < hes.length),
        e.twin ≠ h ∧
        (hes[e.twin]'htw).twin = h ∧
        (hes[e.twin]'htw).v0 = e.v1 ∧
        (hes[e.twin]'htw).v1 = e.v0 ∧
        (hes[e.next]'hnx).prev = h ∧
        (hes[e.prev]'hpv).next = h ∧
        (hes[e.next]'hnx).faceId = e.faceId ∧
        (hes[e.next]'hnx).v0 = e.v1)

/-- Partition predicate certified by `brep_pbt_extract_cellular_shells`: every face has a shell id
`< nShells`, and every twin-adjacent pair of half-edges lies in the SAME watertight closed shell. -/
def PbtShellPartitionOk (hes : List PbtCellHeModel) (nFaces nShells : Nat)
    (faceShell : List Nat) : Prop :=
  faceShell.length = nFaces ∧
  (nFaces = 0 → nShells = 0) ∧
  (∀ f, f < nFaces → faceShell.getD f nFaces < nShells) ∧
  (∀ (h : Nat) (hh : h < hes.length),
    let e := hes[h]'hh
    let tw := hes.getD e.twin default
    faceShell.getD e.faceId nFaces = faceShell.getD tw.faceId nFaces)

/-- Pure mathematical polyhedral solid representation: a closed BSP tree + its exact boundary
homogeneous polygons + watertight cellular multi-shell partition. -/
structure PolySolidRep where
  bspNodes  : List PbtBspNodeModel
  bspPlanes : List HomPlane3
  faces     : List HomPoly3
  cellHes   : List PbtCellHeModel
  faceShell : List Nat
  nShells   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact Requicha regularized `Set3` denotation of a `PolySolidRep`. -/
def PolySolidSet3 (S : PolySolidRep) : Set3 :=
  (pbtFlatToBspTree S.bspNodes S.bspPlanes 0).toSet3

/-! ## 5. Arbitrary-Depth Polyhedral Shell Nesting Forest & Parity-Depth Boolean Semantics -/

/-- Maximum shell count supported by `brep_pbt_build_nesting_tree` / `eval_nested_bool_mask`. -/
def pbtNestMaxShells : Nat := 1024

/-- Root sentinel for `parent[i]` (`UINT64_MAX = 2^64 - 1`). -/
def pbtNoParent : Nat := 0xFFFFFFFFFFFFFFFF

/-- Exact strict-ancestor count `#{a < n | contains[a * n + k] = 1}` for shell `k`. -/
def pbtNestingAncestorCount (n : Nat) (contains : List Nat) (k : Nat) : Nat :=
  (List.range n).foldl (fun acc a =>
    if contains.getD (a * n + k) 0 == 1 then acc + 1 else acc) 0

/-- Exact input validity predicate certified iff `brep_pbt_build_nesting_tree` returns `BREP_OK`:
* `n ≤ pbtNestMaxShells`
* `volSign.length = n` with every entry in `{+1, -1}`
* `contains.length = n * n` with every entry in `{0, 1}`
* Irreflexive, asymmetric, transitive, tree-ordered (ancestors of any node are linearly ordered)
* Alternating volume-sign parity `volSign[k] = (-1)^depth[k]` at ALL depths `d ≥ 0`. -/
def PbtNestingInputValid (n : Nat) (volSign : List Int) (contains : List Nat) : Prop :=
  n ≤ pbtNestMaxShells ∧
  volSign.length = n ∧
  contains.length = n * n ∧
  (∀ i, i < n → volSign.getD i 0 = 1 ∨ volSign.getD i 0 = -1) ∧
  (∀ i j, i < n → j < n → contains.getD (i * n + j) 0 ≤ 1) ∧
  (∀ i, i < n → contains.getD (i * n + i) 0 = 0) ∧
  (∀ i j, i < n → j < n →
    contains.getD (i * n + j) 0 = 1 → contains.getD (j * n + i) 0 = 0) ∧
  (∀ i j k, i < n → j < n → k < n →
    contains.getD (i * n + j) 0 = 1 → contains.getD (j * n + k) 0 = 1 →
    contains.getD (i * n + k) 0 = 1) ∧
  (∀ i j k, i < n → j < n → k < n →
    contains.getD (i * n + k) 0 = 1 → contains.getD (j * n + k) 0 = 1 → i ≠ j →
    contains.getD (i * n + j) 0 = 1 ∨ contains.getD (j * n + i) 0 = 1) ∧
  (∀ k, k < n →
    volSign.getD k 0 =
      if pbtNestingAncestorCount n contains k % 2 = 0 then 1 else -1)

/-- Pure mathematical depth array produced by `brep_pbt_build_nesting_tree`. -/
def pbtBuildNestingDepth (n : Nat) (contains : List Nat) : List Nat :=
  (List.range n).map (pbtNestingAncestorCount n contains)

/-- Pure mathematical immediate parent of shell `k` (unique `a < n` with `contains[a,k]=1` and
`depth[a] + 1 = depth[k]`, or `pbtNoParent` when `depth[k] = 0`). -/
def pbtBuildNestingParentAt (n : Nat) (contains : List Nat) (k : Nat) : Nat :=
  let dk := pbtNestingAncestorCount n contains k
  if dk = 0 then pbtNoParent
  else
    (List.range n).foldl (fun par a =>
      if contains.getD (a * n + k) 0 == 1 &&
         pbtNestingAncestorCount n contains a + 1 == dk then a else par) pbtNoParent

/-- Pure mathematical parent array produced by `brep_pbt_build_nesting_tree`. -/
def pbtBuildNestingParent (n : Nat) (contains : List Nat) : List Nat :=
  (List.range n).map (pbtBuildNestingParentAt n contains)

/-- Well-formedness of an arbitrary-depth nesting forest `(parent, depth)` of `n` shells
(implies strict acyclicity because `depth[parent[i]] + 1 = depth[i]`). -/
def PbtNestingForestWf (n : Nat) (parent depth : List Nat) : Prop :=
  n ≤ pbtNestMaxShells ∧
  parent.length = n ∧
  depth.length = n ∧
  ∀ i, i < n →
    depth.getD i 0 < n ∧
    ((parent.getD i 0 = pbtNoParent ∧ depth.getD i 0 = 0) ∨
     (parent.getD i 0 < n ∧
      depth.getD (parent.getD i 0) 0 + 1 = depth.getD i 0))

/-- Iterated parent walk (`k` steps upward from `i`, returning `none` upon hitting a root). -/
def pbtParentIter (parent : List Nat) : Nat → Nat → Option Nat
  | 0, i => some i
  | k + 1, i =>
      let p := parent.getD i pbtNoParent
      if p = pbtNoParent then none else pbtParentIter parent k p

/-- Consistency of a point/cell membership bitvector `inSh` with nesting forest `(parent, depth)`:
each entry is in `{0, 1}`, upward-closed along `parent`, and at most one active shell per depth
(equivalently, active shells form a single root-to-node chain of arbitrary length `L ≥ 0`). -/
def PbtShellMemConsistent (n : Nat) (parent depth inSh : List Nat) : Prop :=
  inSh.length = n ∧
  (∀ i, i < n → inSh.getD i 0 ≤ 1) ∧
  (∀ i, i < n → parent.getD i 0 < n → inSh.getD i 0 = 1 →
    inSh.getD (parent.getD i 0) 0 = 1) ∧
  (∀ i j, i < n → j < n → i < j →
    inSh.getD i 0 = 1 → inSh.getD j 0 = 1 →
    depth.getD i 0 ≠ depth.getD j 0)

/-- Full validity of a `BrepPbtNestForestView` (`PbtNestingForestWf` + `PbtShellMemConsistent`). -/
def PbtNestForestViewValid (n : Nat) (parent depth inSh : List Nat) : Prop :=
  PbtNestingForestWf n parent depth ∧ PbtShellMemConsistent n parent depth inSh

/-- Number of active even-depth shells in `(depth, inSh)`. -/
def pbtForestCountEven (n : Nat) (depth inSh : List Nat) : Nat :=
  (List.range n).foldl (fun acc i =>
    if inSh.getD i 0 == 1 && depth.getD i 0 % 2 == 0 then acc + 1 else acc) 0

/-- Number of active odd-depth shells in `(depth, inSh)`. -/
def pbtForestCountOdd (n : Nat) (depth inSh : List Nat) : Nat :=
  (List.range n).foldl (fun acc i =>
    if inSh.getD i 0 == 1 && depth.getD i 0 % 2 == 1 then acc + 1 else acc) 0

/-- Parity-depth solid membership (`even_count - odd_count`, provably in `{0, 1}` when valid). -/
def pbtForestParityMem (n : Nat) (depth inSh : List Nat) : Nat :=
  pbtForestCountEven n depth inSh - pbtForestCountOdd n depth inSh

/-- Exact Boolean truth table on `{0, 1}` for `op ∈ {0=UNION, 1=INTER, 2=DIFF}`. -/
def pbtBoolOpNat (op a b : Nat) : Nat :=
  if op = 0 then (if a = 1 ∨ b = 1 then 1 else 0)
  else if op = 1 then (if a = 1 ∧ b = 1 then 1 else 0)
  else (if a = 1 ∧ b = 0 then 1 else 0)

/-- Exact propositional Boolean truth table for `op : BoolOp`. -/
def pbtBoolOpProp : BoolOp → Prop → Prop → Prop
  | .union, a, b => a ∨ b
  | .inter, a, b => a ∧ b
  | .diff,  a, b => a ∧ ¬ b

/-- Convert numeric C0 op tag (`0/1/2`) to `BoolOp`. -/
def pbtOpToBoolOp (op : Nat) : BoolOp :=
  if op = 0 then .union else if op = 1 then .inter else .diff

/-- Per-shell survival/flip/membership bitmask for solid `A`:
bit 0 = survive_A, bit 1 = depth_A[i] % 2, bit 2 = in_shell_A[i]. -/
def pbtNestedShellFlagA (op inB depI inShI : Nat) : Nat :=
  let survA := if op = 1 then inB else 1 - inB
  survA + 2 * (depI % 2) + 4 * inShI

/-- Per-shell survival/flip/membership bitmask for solid `B`:
bit 0 = survive_B, bit 1 = (depth_B[j] + [op=DIFF]) % 2, bit 2 = in_shell_B[j]. -/
def pbtNestedShellFlagB (op inA depJ inShJ : Nat) : Nat :=
  let survB := if op = 0 then 1 - inA else inA
  let flpB := if op = 2 then 1 - (depJ % 2) else depJ % 2
  survB + 2 * flpB + 4 * inShJ

/-- Pure LP64 model of 48-byte `BrepPbtNestedBoolOut`. -/
structure PbtNestedBoolOutModel where
  inSolidA       : Nat
  inSolidB       : Nat
  inResult       : Nat
  surviveAAtCell : Nat
  surviveBAtCell : Nat
  flipBOp        : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Exact mathematical output of `brep_pbt_eval_nested_bool_mask` for valid inputs. -/
def pbtEvalNestedBoolOut (op inA inB : Nat) : PbtNestedBoolOutModel :=
  { inSolidA := inA
  , inSolidB := inB
  , inResult := pbtBoolOpNat op inA inB
  , surviveAAtCell := if op = 1 then inB else 1 - inB
  , surviveBAtCell := if op = 0 then 1 - inA else inA
  , flipBOp := if op = 2 then 1 else 0 }

/-- Exact recursive inclusion-exclusion set semantics of subtree rooted at shell `r` at arbitrary
depth `d ≥ 0`: `Subtree(r) = S_r \ ⋃_{parent(c) = r} Subtree(c)`. -/
def NestedSubtreeSet3 (parent : List Nat) (shells : List Set3) : Nat → Nat → Set3
  | 0, _ => fun _ => False
  | fuel + 1, r => fun p =>
      (shells.getD r (fun _ => False)) p ∧
      ∀ c, c < parent.length → parent.getD c pbtNoParent = r →
        ¬ NestedSubtreeSet3 parent shells fuel c p

/-- Exact recursive inclusion-exclusion set semantics of an entire arbitrary-depth nesting forest:
`⋃_{root r} NestedSubtreeSet3(r)`. -/
def NestedForestSet3 (parent : List Nat) (shells : List Set3) : Set3 :=
  fun p => ∃ r, r < parent.length ∧ parent.getD r pbtNoParent = pbtNoParent ∧
    NestedSubtreeSet3 parent shells parent.length r p

/-- Geometric realization hypothesis connecting a valid nesting forest `(parent, depth)` with a
finite family of regular closed sets `shells` (`S_j ⊂ int(S_i)` for parent `i`, mutually disjoint
siblings at the same parent, including roots). -/
def PbtNestedShellGeom (n : Nat) (parent depth : List Nat) (shells : List Set3) : Prop :=
  PbtNestingForestWf n parent depth ∧
  shells.length = n ∧
  (∀ i, i < n → IsRegularClosed (shells.getD i (fun _ => False))) ∧
  (∀ i, i < n → parent.getD i pbtNoParent < n →
    ∀ p : Pt3, (shells.getD i (fun _ => False)) p →
      Interior (shells.getD (parent.getD i pbtNoParent) (fun _ => False)) p) ∧
  (∀ i j, i < n → j < n → i ≠ j →
    parent.getD i pbtNoParent = parent.getD j pbtNoParent →
    ∀ p : Pt3, (shells.getD i (fun _ => False)) p →
      ¬ (shells.getD j (fun _ => False)) p)

/-- Point-membership indicator `in_shell(p)` for a list of `Set3` shells (classical prop -> 0/1). -/
noncomputable def pbtPointShellMem (shells : List Set3) (p : Pt3) : List Nat :=
  shells.map fun S => @ite Nat (S p) (Classical.propDecidable (S p)) 1 0

/-- Parity-depth set denotation computed directly by `brep_pbt_eval_forest_parity` on `shells`. -/
noncomputable def pbtParitySet3 (n : Nat) (depth : List Nat) (shells : List Set3) : Set3 :=
  fun p => pbtForestParityMem n depth (pbtPointShellMem shells p) = 1

/-- Regularized solid denotation of an arbitrary-depth nested polyhedral solid. -/
def NestedSolidRegSet3 (parent : List Nat) (shells : List Set3) : Set3 :=
  Regularize (NestedForestSet3 parent shells)

end

end LeanQbe.T.Examples.BRep.Ref
