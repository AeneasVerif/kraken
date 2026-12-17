/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core

/-!
  LeanQbe.T.Examples.Clipper2.Ref.EnginePolyTree: Faithful pure Lean 4 reference models of
  Clipper2's PolyTree containment, post-splice tree reconstruction, and bounded `Union`
  fixpoint cleanup loop:
  1. `Path2ContainsPath1` (`clipper.engine.cpp:705-778`, `clipper.h:799-868`):
     exact `2x` doubled coordinates, `scanned > 8` early-exit vertex scan, edge-midpoint-first
     majority voting, and doubled bounding-box midpoint fallback.
  2. `RebuildPostSpliceTree` (`clipper.engine.cpp:4819-4916`):
     zero-area filtering, descending `|area2|` sort, tightest strictly larger opposite-orientation
     parent assignment, depth computation, and depth-parity sign check (`clipper.engine.h:904-914`).
  3. Bounded `Union` fixpoint cleanup (`clipper.engine.h:794-953`):
     raw-equality convergence loop, `PathsCanonicallyEqual`, and `PolyTree` rebuild gating.

  Strictly `[P-Ref]`-clean: `0` theorems/lemmas, `0` `termination_by`, `0` `pub .eq_def`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. `Path2ContainsPath1` (Exact `2x` Doubled Coords + Majority Voting) -/

/-- Exact `2x` doubled integer coordinates (safe across `±MAX_COORD`). -/
def doublePt (p : Point64) : Point64 :=
  ⟨2 * p.x, 2 * p.y, p.z⟩

/-- Exact doubled edge midpoint `a + b` (2× true midpoint, zero rounding). -/
def edgeMidpoint2 (a b : Point64) : Point64 :=
  ⟨a.x + b.x, a.y + b.y, 0⟩

/-- Exact doubled bounding-box midpoint `(left + right, top + bottom)` of a non-empty path. -/
def bboxMid2 (p : Path64) : Option Point64 :=
  match getBoundsPath p with
  | none => none
  | some b => some ⟨b.left + b.right, b.top + b.bottom, 0⟩

/-- Cyclic consecutive vertex pairs `(v_i, v_{(i + 1) % n})` of a path list. -/
def cyclicPairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => (a :: rest).zip (rest ++ [a])

/-- Cyclic left-rotation of a `List` by `k` positions. -/
def rotateList {α : Type} (l : List α) (k : Nat) : List α :=
  if l.isEmpty then []
  else
    let r := k % l.length
    l.drop r ++ l.take r

/-- Cyclic left-rotation of a `Path64` by `k` positions. -/
def rotateArray (p : Path64) (k : Nat) : Path64 :=
  (rotateList p.toList k).toArray

/-- Count `(inside_cnt, outside_cnt)` over query points against polygon `p2d`. -/
def countPipInOut (p2d : Path64) (pts : List Point64) : Nat × Nat :=
  pts.foldl (fun (acc : Nat × Nat) pt =>
    match pointInPolygon64 pt p2d with
    | .isInside  => (acc.1 + 1, acc.2)
    | .isOutside => (acc.1, acc.2 + 1)
    | .isOn      => acc) (0, 0)

/-- Exact doubled edge-midpoint list for a closed `Path64`. -/
def edgeMidpoints2 (p1 : Path64) : List Point64 :=
  (cyclicPairs p1.toList).map fun e => edgeMidpoint2 e.1 e.2

/--
  Edge-midpoint majority vote followed by bounding-box midpoint fallback in exact `2x`
  doubled coordinates (`clipper.h:831-867`).
-/
def resolveByMidpoints2 (p1 p2d : Path64) : Bool :=
  let (edgesIn, edgesOut) := countPipInOut p2d (edgeMidpoints2 p1)
  if edgesIn != edgesOut then
    decide (edgesIn > edgesOut)
  else
    match bboxMid2 p1 with
    | none => false
    | some bm => pointInPolygon64 bm p2d == .isInside

/--
  Full-scan exact `2x` `Path2ContainsPath1` (unconditional for `p1.size ≤ 8`, and exact
  order-independent reference for all non-crossing contours).
-/
def path2ContainsPath1Small (p1 p2 : Path64) : Bool :=
  let p2d := p2.map doublePt
  let (inCnt, outCnt) := countPipInOut p2d (p1.toList.map doublePt)
  if inCnt != outCnt then
    decide (inCnt > outCnt)
  else
    resolveByMidpoints2 p1 p2d

/--
  Vertex scan with Clipper2's `scanned > 8` early-exit threshold
  (`clipper.engine.cpp:709-726`, `clipper.h:803-820`), structurally recursive on `List`.
-/
def pipVertexScanEarly (p2d : Path64) :
    List Point64 → Nat → Nat → Nat → Option Bool × Nat × Nat
  | [], _, inCnt, outCnt => (none, inCnt, outCnt)
  | pt :: rest, scanned, inCnt, outCnt =>
    let sc := scanned + 1
    match pointInPolygon64 (doublePt pt) p2d with
    | .isOutside =>
      let oc := outCnt + 1
      if sc > 8 && oc > 1 && inCnt == 0 then (some false, inCnt, oc)
      else pipVertexScanEarly p2d rest sc inCnt oc
    | .isInside =>
      let ic := inCnt + 1
      if sc > 8 && ic > 1 && outCnt == 0 then (some true, ic, outCnt)
      else pipVertexScanEarly p2d rest sc ic outCnt
    | .isOn =>
      pipVertexScanEarly p2d rest sc inCnt outCnt

/--
  General exact `2x` `Path2ContainsPath1` with `scanned > 8` early exit matching
  `clipper.engine.cpp:705-731` and `clipper.h:799-868`.
-/
def path2ContainsPath1Exact (p1 p2 : Path64) : Bool :=
  let p2d := p2.map doublePt
  let (early, inCnt, outCnt) := pipVertexScanEarly p2d p1.toList 0 0 0
  match early with
  | some ans => ans
  | none =>
    if inCnt != outCnt then
      decide (inCnt > outCnt)
    else
      resolveByMidpoints2 p1 p2d

/-! ## 2. `RebuildPostSpliceTree` (Descending `|area2|` + Opposite-Orientation Forest) -/

/-- Closed contour entry carrying exact doubled signed area and hole orientation flag. -/
structure ContourNode where
  path   : Path64
  area2  : Int
  isHole : Bool := decide (area2 < 0)
  deriving Inhabited

/-- Strict descending `|area2|` comparator. -/
def absAreaGt (a b : ContourNode) : Bool :=
  decide (a.area2.natAbs > b.area2.natAbs)

/-- Insert `c` into a list sorted descending by `|area2|` (stable on equal magnitudes). -/
def insertByAbsAreaDesc (c : ContourNode) : List ContourNode → List ContourNode
  | [] => [c]
  | x :: xs =>
    if absAreaGt c x then c :: x :: xs
    else x :: insertByAbsAreaDesc c xs

/-- Structurally recursive stable descending sort by `|area2|`. -/
def sortByAbsAreaDesc : List ContourNode → List ContourNode
  | [] => []
  | c :: cs => insertByAbsAreaDesc c (sortByAbsAreaDesc cs)

/--
  Reverse scan over `0 ≤ j < rem` for the tightest strictly larger, opposite-orientation
  enclosing parent of `cur` (`clipper.engine.cpp:4901-4913`).
-/
def findParentIdxAux (contains : Path64 → Path64 → Bool)
    (sorted : Array ContourNode) (cur : ContourNode) : Nat → Option Nat
  | 0 => none
  | j + 1 =>
    if h : j < sorted.size then
      let cand := sorted[j]
      if cand.area2.natAbs > cur.area2.natAbs &&
         cand.isHole != cur.isHole &&
         contains cur.path cand.path then
        some j
      else
        findParentIdxAux contains sorted cur j
    else
      findParentIdxAux contains sorted cur j

/-- Find the tightest strictly larger opposite-orientation parent index `j < i` for `sorted[i]`. -/
def findParentIdx (contains : Path64 → Path64 → Bool)
    (sorted : Array ContourNode) (i : Nat) : Option Nat :=
  if h : i < sorted.size then
    findParentIdxAux contains sorted sorted[i] i
  else none

/--
  Faithful pure model of `ClipperBase::RebuildPostSpliceTree` (`clipper.engine.cpp:4819-4916`):
  drops zero-area contours, sorts remaining contours descending by exact `|area2|`,
  and assigns each node `i` its tightest strictly larger opposite-orientation enclosing
  parent `j < i` (or `none` for root contours).
-/
def rebuildPostSpliceTree (contains : Path64 → Path64 → Bool)
    (cs : List ContourNode) : Array (ContourNode × Option Nat) :=
  let nonzero := cs.filter fun c => c.area2 != 0
  let sorted := (sortByAbsAreaDesc nonzero).toArray
  Array.ofFn (n := sorted.size) fun idx =>
    (sorted[idx.val], findParentIdx contains sorted idx.val)

/-- Depth of node `i` in a parent-indexed tree (`0` for root, `1 + depth parent` for child). -/
def nodeDepth (tree : Array (ContourNode × Option Nat)) (i : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if h : i < tree.size then
      match tree[i].2 with
      | none => 0
      | some p => 1 + nodeDepth tree p fuel
    else 0

/-- Exact sum of `area2` across a list of `ContourNode` values. -/
def sumContourArea2 : List ContourNode → Int
  | [] => 0
  | c :: cs => c.area2 + sumContourArea2 cs

/--
  Depth-parity orientation check matching `tree_signs_ok` in `Clipper64::Execute`
  (`clipper.engine.h:904-914`): even `nodeDepth` (outer) has `isHole = false`,
  odd `nodeDepth` (hole) has `isHole = true`.
-/
def treeSignsOk (tree : Array (ContourNode × Option Nat)) : Bool :=
  (List.range tree.size).all fun i =>
    if h : i < tree.size then
      tree[i].1.isHole == decide (nodeDepth tree i tree.size % 2 = 1)
    else true

/-! ## 3. Bounded `Union` Fixpoint Loop & `PolyTree` Cleanup Gating -/

/-- Lexicographic order on 2D integer pairs (`std::pair<int64_t, int64_t>::operator<`). -/
def pair2DLt (a b : Int × Int) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- Structural search for the first index of the lexicographically minimal 2D point. -/
def minPt2DIdxAux : List (Int × Int) → Nat → Nat → (Int × Int) → Nat
  | [], _, bestIdx, _ => bestIdx
  | p :: rest, curIdx, bestIdx, bestVal =>
    if pair2DLt p bestVal then minPt2DIdxAux rest (curIdx + 1) curIdx p
    else minPt2DIdxAux rest (curIdx + 1) bestIdx bestVal

/-- Canonical cyclic rotation of a `Path64` starting at its first lexicographical minimum. -/
def canonPath2D (p : Path64) : List (Int × Int) :=
  let pts := p.toList.map fun pt => (pt.x, pt.y)
  match pts with
  | [] => []
  | p0 :: rest =>
    let idx := minPt2DIdxAux rest 1 0 p0
    rotateList pts idx

/-- Lexicographic order on canonical 2D point lists (`std::vector::operator<`). -/
def canonPathLt : List (Int × Int) → List (Int × Int) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then canonPathLt as bs else pair2DLt a b

/-- Insert a canonical path into lexicographically sorted order. -/
def insertCanonPath (p : List (Int × Int)) :
    List (List (Int × Int)) → List (List (Int × Int))
  | [] => [p]
  | q :: qs => if canonPathLt p q then p :: q :: qs else q :: insertCanonPath p qs

/-- Sort canonical paths lexicographically. -/
def sortCanonPaths : List (List (Int × Int)) → List (List (Int × Int))
  | [] => []
  | p :: ps => insertCanonPath p (sortCanonPaths ps)

/--
  Faithful model of `Clipper64::PathsCanonicallyEqual` (`clipper.engine.h:794-814`):
  compares contour lists modulo cyclic rotation of each contour and contour permutation.
-/
def pathsCanonicallyEqual (a b : List Path64) : Bool :=
  if a.length != b.length then false
  else
    let canon (ps : List Path64) :=
      sortCanonPaths ((ps.filter fun p => !p.isEmpty).map canonPath2D)
    canon a == canon b

/-- Exact 2D raw equality on `List Path64` matching C++ `Paths64::operator==` (ignores `z`). -/
def pathsRawEqual (a b : List Path64) : Bool :=
  a.map (fun p => p.toList.map fun pt => (pt.x, pt.y)) ==
  b.map (fun p => p.toList.map fun pt => (pt.x, pt.y))

/--
  Bounded `Union` fixpoint loop (`fp_iter < fuel`, `clipper.engine.h:862-877` & `918-933`),
  structurally recursive on `fuel`, returning `(final, converged)`.
-/
def unionFixpointStep {α : Type} (unionStep : α → α) (eqRaw : α → α → Bool) :
    Nat → α → α × Bool
  | 0, cur => (cur, false)
  | fuel + 1, cur =>
    let next := unionStep cur
    if eqRaw cur next then (cur, true)
    else unionFixpointStep unionStep eqRaw fuel next

/--
  Gated `PolyTree` `Union` cleanup (`clipper.engine.h:915-948`), returning
  `(result, shouldRebuildTree)`:
  - when `treeSignsOk = true` and `!needsCleanup orig`, runs zero `unionStep` iterations
    and returns `(orig, false)` (preserving `PolyTree` order verbatim);
  - otherwise runs `unionFixpointStep` and requests a `PolyTree` rebuild iff
    `!treeSignsOk || !eqCanon orig final`.
-/
def unionWithCleanupGate {α : Type} (unionStep : α → α) (eqRaw eqCanon : α → α → Bool)
    (needsCleanup : α → Bool) (treeSignsOk : Bool) (maxIter : Nat) (orig : α) : α × Bool :=
  if treeSignsOk && !needsCleanup orig then
    (orig, false)
  else
    let (final, _) := unionFixpointStep unionStep eqRaw maxIter orig
    (final, !treeSignsOk || !eqCanon orig final)

end

end LeanQbe.T.Examples.Clipper2.Ref
