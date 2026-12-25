/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreRobust
public import LeanQbe.T.Examples.Clipper2.Ref.Engine
public import LeanQbe.T.Examples.Clipper2.Ref.EnginePolyTree

/-!
  LeanQbe.T.Examples.Clipper2.Ref.EngineBoundary: Pure rational boundary-integrity models for
  Clipper2 exact Boolean operations, snap-rounding hot-pixel splitting, and `PolyTree` ↔ `Paths64`
  winding equivalence:
  1. Two-channel exact-`ℚ` scanbeam sweep (`boolSlabSweepQ`, `boolSlabEmitQ`, `boolEdgesExactQ`,
     `boolOpExactQ`) covering `union`, `intersection`, `difference`, `xor`, and `noClip`.
  2. Boundary integrity (`EdgesProperlyCrossQ`, `EdgeHasTJunctionQ`, `NoCrossingOrTJunctionQ`)
     and Hershberger–Hobby snap-rounding hot-pixel splitting (`hotPixelSplitEdge`,
     `hotPixelSplitEdges`) via exact `L_∞` `1/2`-tube parameter intersection.
  3. `PolyTree` total half-unit winding (`treeTotalWind2`) over `rebuildPostSpliceTree`.

  Strictly `[P-Ref]`-clean: `0` theorems/lemmas, `0` `termination_by`, `0` `pub .eq_def`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Exact-`ℚ` Two-Channel Boolean Scanbeam Operations -/

/--
  Left-to-right two-channel cumulative winding sweep across sorted crossing x-coordinates in
  one scanbeam slab `(yLo, yHi)`, tracking independent `(wSubj, wClip)` counts and emitting
  upward `(pLo → pHi)` on `false → true` and downward `(pHi → pLo)` on `true → false`
  transitions of `boolOp ct (fillPred fr wSubj) (fillPred fr wClip)`.
-/
def boolSlabSweepQ (ct : ClipType) (fr : FillRule)
    (upS dnS upC dnC : List DirectedEdgeQ) (yLo yHi yMid : Rat)
    (wSPrev wCPrev : Int) : List Rat → List DirectedEdgeQ
  | [] => []
  | xm :: rest =>
    let dwSUp : Int := (upS.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
    let dwSDn : Int := (dnS.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
    let dwCUp : Int := (upC.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
    let dwCDn : Int := (dnC.countP fun e => decide (xAtYQ e.a e.b yMid = xm))
    let wSCurr := wSPrev + dwSUp - dwSDn
    let wCCurr := wCPrev + dwCUp - dwCDn
    let inL := boolOp ct (fillPred fr wSPrev) (fillPred fr wCPrev)
    let inR := boolOp ct (fillPred fr wSCurr) (fillPred fr wCCurr)
    let emitted :=
      match (upS ++ dnS ++ upC ++ dnC).find? fun e => decide (xAtYQ e.a e.b yMid = xm) with
      | none => []
      | some e =>
        let pLo : PtQ := ⟨xAtYQ e.a e.b yLo, yLo⟩
        let pHi : PtQ := ⟨xAtYQ e.a e.b yHi, yHi⟩
        if !inL && inR then [{ a := pLo, b := pHi }]
        else if inL && !inR then [{ a := pHi, b := pLo }]
        else []
    emitted ++ boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid wSCurr wCCurr rest

/-- Emit canonical bridge-free edges in scanbeam slab `(yLo, yHi)` for `(esSubj, esClip)`. -/
def boolSlabEmitQ (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) (yLo yHi : Rat) : List DirectedEdgeQ :=
  let yMid := (yLo + yHi) / 2
  let upS := esSubj.filter fun e => decide (e.a.y ≤ yLo ∧ yHi ≤ e.b.y)
  let dnS := esSubj.filter fun e => decide (e.b.y ≤ yLo ∧ yHi ≤ e.a.y)
  let upC := esClip.filter fun e => decide (e.a.y ≤ yLo ∧ yHi ≤ e.b.y)
  let dnC := esClip.filter fun e => decide (e.b.y ≤ yLo ∧ yHi ≤ e.a.y)
  let all := upS ++ dnS ++ upC ++ dnC
  let xs := sortDedup (fun a b => decide (a < b)) (all.map fun e => xAtYQ e.a e.b yMid)
  boolSlabSweepQ ct fr upS dnS upC dnC yLo yHi yMid 0 0 xs

/--
  Exact-`ℚ` scanbeam Boolean operation on directed edge lists `(esSubj, esClip)`, covering
  `ClipType.union`, `ClipType.intersection`, `ClipType.difference`, `ClipType.xor`, and `noClip`.
-/
def boolEdgesExactQ (ct : ClipType) (fr : FillRule)
    (esSubj esClip : List DirectedEdgeQ) : List DirectedEdgeQ :=
  let slabs := scanSlabsQ (scanYsQ (esSubj ++ esClip))
  sortDedup edgeQLt (slabs.flatMap fun (yLo, yHi) => boolSlabEmitQ ct fr esSubj esClip yLo yHi)

/-- Exact-`ℚ` Boolean operation on `Array PathQ` subject and clip contours. -/
def boolOpExactQ (ct : ClipType) (fr : FillRule)
    (subj clip : Array PathQ) : List DirectedEdgeQ :=
  boolEdgesExactQ ct fr (pathsQToEdges subj) (pathsQToEdges clip)

/-! ## 2. Boundary Integrity & Snap-Rounding Hot-Pixel Splitting -/

/-- Exact predicate: two edges share a point strictly in both open interiors. -/
def EdgesProperlyCrossQ (e1 e2 : DirectedEdgeQ) : Prop :=
  ∃ p : PtQ, ptStrictOnSegQ p e1.a e1.b = true ∧ ptStrictOnSegQ p e2.a e2.b = true

/-- Exact predicate: an endpoint of `e2` lies strictly in the open interior of `e1`. -/
def EdgeHasTJunctionQ (e1 e2 : DirectedEdgeQ) : Prop :=
  ptStrictOnSegQ e2.a e1.a e1.b = true ∨ ptStrictOnSegQ e2.b e1.a e1.b = true

/--
  Boundary integrity predicate: no zero-length edges, no duplicate or opposing bridges,
  no proper interior crossings, and no T-junctions.
-/
def NoCrossingOrTJunctionQ (es : List DirectedEdgeQ) : Prop :=
  (∀ e ∈ es, e.a ≠ e.b) ∧
  (∀ e1 ∈ es, ∀ e2 ∈ es, canonSegQ e1 = canonSegQ e2 → e1 = e2) ∧
  (∀ e1 ∈ es, ∀ e2 ∈ es, e1 ≠ e2 →
    ∀ p : PtQ, ptStrictOnSegQ p e1.a e1.b = true → ptOnClosedSegQ p e2.a e2.b = false) ∧
  (∀ e1 ∈ es, ∀ e2 ∈ es, e1 ≠ e2 → ¬EdgesProperlyCrossQ e1 e2 ∧ ¬EdgeHasTJunctionQ e1 e2)

/-- Convert an integer grid point `Point64` to exact rational `PtQ`. -/
def point64ToPtQ (p : Point64) : PtQ :=
  ⟨(p.x : Rat), (p.y : Rat)⟩

/-- Exact squared Euclidean distance between two `PtQ` points. -/
def distSqPtQ (a b : PtQ) : Rat :=
  (b.x - a.x) * (b.x - a.x) + (b.y - a.y) * (b.y - a.y)

/-- Exact `L_1` distance between two `PtQ` points. -/
def l1DistQ (a b : PtQ) : Rat :=
  ratAbs (a.x - b.x) + ratAbs (a.y - b.y)

/-- Exact `L_∞` distance between two `PtQ` points. -/
def lInfDistQ (a b : PtQ) : Rat :=
  max (ratAbs (a.x - b.x)) (ratAbs (a.y - b.y))

/-- Affine linear interpolation `(1 - t) * a + t * b` in `PtQ`. -/
def bndLerpPtQ (a b : PtQ) (t : Rat) : PtQ :=
  ⟨(1 - t) * a.x + t * b.x, (1 - t) * a.y + t * b.y⟩

/-- Exact 1D Liang–Barsky parameter interval `[tLo, tHi]` for `|p - (a + t*(b - a))| ≤ δ`. -/
def axisTubeIntervalQ (a b p δ : Rat) : Option (Rat × Rat) :=
  let d := b - a
  if d == 0 then
    if ratAbs (p - a) ≤ δ then some (0, 1) else none
  else if d > 0 then
    some ((p - δ - a) / d, (p + δ - a) / d)
  else
    some ((p + δ - a) / d, (p - δ - a) / d)

/-- Exact witness `t ∈ [0, 1]` where `bndLerpPtQ a b t` is within `L_∞` distance `δ` of `p`. -/
def tubeParamQ (a b p : PtQ) (δ : Rat) : Option Rat :=
  match axisTubeIntervalQ a.x b.x p.x δ, axisTubeIntervalQ a.y b.y p.y δ with
  | some (tx0, tx1), some (ty0, ty1) =>
    let tLo := max 0 (max tx0 ty0)
    let tHi := min 1 (min tx1 ty1)
    if tLo ≤ tHi then some tLo else none
  | _, _ => none

/-- Decidable test: `p` lies inside the `L_∞` `δ`-tube of segment `[a, b]`. -/
def inLInfTubeQ (a b p : PtQ) (δ : Rat) : Bool :=
  (tubeParamQ a b p δ).isSome

/-- Exact `L_∞` `δ`-tube predicate for segment `[a, b]`. -/
def InLInfTubePropQ (a b p : PtQ) (δ : Rat) : Prop :=
  ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ lInfDistQ p (bndLerpPtQ a b t) ≤ δ

/-- Orthogonal projection parameter `((p - a) · (b - a)) / ‖b - a‖²` along `[a, b]`. -/
def projParamQ (a b p : PtQ) : Rat :=
  let dx := b.x - a.x
  let dy := b.y - a.y
  let lenSq := dx * dx + dy * dy
  if lenSq == 0 then 0
  else ((p.x - a.x) * dx + (p.y - a.y) * dy) / lenSq

/--
  Snap-rounding hot-pixel splitting for a single edge `e`: splits `[e.a, e.b]` at every hot pixel
  `h ∈ H` whose integer center lies in the `L_∞` `1/2`-tube of `e` (excluding endpoints), ordered
  along `e` by `projParamQ` (ties broken by `ptQLt`).
-/
def hotPixelSplitEdge (e : DirectedEdgeQ) (H : List Point64) : List DirectedEdgeQ :=
  if e.a == e.b then []
  else
    let hPts := H.map point64ToPtQ
    let hits := hPts.filter fun h =>
      h != e.a && h != e.b && inLInfTubeQ e.a e.b h ((1 : Rat) / 2)
    let ltH (p1 p2 : PtQ) : Bool :=
      let t1 := projParamQ e.a e.b p1
      let t2 := projParamQ e.a e.b p2
      if t1 != t2 then decide (t1 < t2) else ptQLt p1 p2
    let sorted := sortDedup ltH hits
    chainPtsQ (e.a :: sorted ++ [e.b])

/-- Apply snap-rounding hot-pixel splitting across all directed edges in `es`. -/
def hotPixelSplitEdges (es : List DirectedEdgeQ) (H : List Point64) : List DirectedEdgeQ :=
  es.flatMap fun e => hotPixelSplitEdge e H

/-! ## 3. `PolyTree` ↔ `Paths64` Winding Semantics -/

/--
  Total exact half-unit winding number of all contours in a `PolyTree` array (as produced by
  `rebuildPostSpliceTree`) at `q2 / 2`.
-/
def treeTotalWind2 (tree : Array (ContourNode × Option Nat)) (q2 : Point64) : Int :=
  (tree.toList.map fun entry => ringWind2 entry.1.path.toList q2).sum

end

end LeanQbe.T.Examples.Clipper2.Ref
