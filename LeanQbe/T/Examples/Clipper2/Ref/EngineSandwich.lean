/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Engine

/-!
  LeanQbe.T.Examples.Clipper2.Ref.EngineSandwich: Pure rational geometric primitives for the
  `K`-pass snap-and-union erosion/dilation sandwich, one-sided Hausdorff boundary inclusion,
  and linear perimeter-weighted area error bound.
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` `termination_by`, `0` `pub .eq_def`,
  structural recursion only, `0` C0/Spec/Proof imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-! ## 1. Pure Rational Distance, Linear Interpolation, and Segment Clearance -/

/-- Exact squared Euclidean distance between two rational points (zero square roots). -/
def ptQDistSq (a b : PtQ) : Rat :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y)

/-- Exact `L_∞` (Chebyshev) distance between two rational points. -/
def ptQLinfDist (a b : PtQ) : Rat :=
  max (ratAbs (a.x - b.x)) (ratAbs (a.y - b.y))

/-- Predicate: `b` lies within `L_∞` distance `δ` of `a` (`|b.x - a.x| ≤ δ ∧ |b.y - a.y| ≤ δ`). -/
def PtQWithinLinf (a b : PtQ) (δ : Rat) : Prop :=
  ratAbs (b.x - a.x) ≤ δ ∧ ratAbs (b.y - a.y) ≤ δ

/-- Exact rational linear interpolation along segment `[a, b]` (`a + t * (b - a)`). -/
def ptQLerp (a b : PtQ) (t : Rat) : PtQ :=
  ⟨a.x + t * (b.x - a.x), a.y + t * (b.y - a.y)⟩

/-- Predicate: `p` lies on the closed segment `[a, b]` (`p = ptQLerp a b t` for `t ∈ [0, 1]`). -/
def OnClosedSegQ (p a b : PtQ) : Prop :=
  ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ p = ptQLerp a b t

/--
  Pure rational squared-distance clearance from closed segment `[a, b]`:
  every point `ptQLerp a b t` (`0 ≤ t ≤ 1`) has squared distance strictly greater than `rSq`
  from `q` (zero square roots!).
-/
def PtQDistSqGtSeg (q a b : PtQ) (rSq : Rat) : Prop :=
  ∀ t : Rat, 0 ≤ t → t ≤ 1 → rSq < ptQDistSq q (ptQLerp a b t)

/-! ## 2. Closed-Ring Edge Conversion, Area, and `L_1` Perimeter -/

/-- Structural tail helper emitting `[(prev, next), ..., (last, first)]`. -/
def ringToEdgesAuxQ (first : PtQ) : PtQ → List PtQ → List DirectedEdgeQ
  | prev, [] => [{ a := prev, b := first }]
  | prev, next :: rest => { a := prev, b := next } :: ringToEdgesAuxQ first next rest

/-- Convert a closed vertex ring `[v0, v1, ..., v_{n-1}]` into directed edges. -/
def ringToEdgesQ : List PtQ → List DirectedEdgeQ
  | [] => []
  | [_] => []
  | v0 :: v1 :: rest => { a := v0, b := v1 } :: ringToEdgesAuxQ v0 v1 rest

/-- Flatten a list of closed rational loops into directed edges. -/
def loopsToEdgesQ (loops : List (List PtQ)) : List DirectedEdgeQ :=
  loops.flatMap ringToEdgesQ

/-- Chain consecutive vertices `a → mids... → b` into directed edges. -/
def chainEdgesQ : PtQ → List PtQ → PtQ → List DirectedEdgeQ
  | a, [], b => [{ a := a, b := b }]
  | a, p :: rest, b => { a := a, b := p } :: chainEdgesQ p rest b

/-- Exact rational shoelace doubled area of a closed ring `ring`. -/
def ringArea2Q (ring : List PtQ) : Rat :=
  totalArea2EdgesQ (ringToEdgesQ ring)

/-- Exact `L_1` length `|dx| + |dy|` of a directed rational edge. -/
def edgeL1LenQ (e : DirectedEdgeQ) : Rat :=
  ratAbs (e.b.x - e.a.x) + ratAbs (e.b.y - e.a.y)

/-- Exact `L_1` perimeter of a closed ring `ring` (sum of `|dx| + |dy|` over all edges). -/
def ringL1PerimQ (ring : List PtQ) : Rat :=
  (ringToEdgesQ ring).foldl (fun acc e => acc + edgeL1LenQ e) 0

/-! ## 3. Subdivision, Vertex Snapping, and `K`-Pass Snap-and-Union Chain -/

/-- Monotone rational subdivision of edge `a → b` by inserting intermediate vertices `mids`. -/
inductive SubdivEdgeQ : PtQ → PtQ → List PtQ → Prop where
  | nil (a b : PtQ) : SubdivEdgeQ a b []
  | cons (a b p : PtQ) (t : Rat) (rest : List PtQ)
      (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : p = ptQLerp a b t)
      (hrest : SubdivEdgeQ p b rest) :
      SubdivEdgeQ a b (p :: rest)

/-- Tail helper for closed-ring edge subdivision closing back to `first`. -/
inductive SubdivRingAuxQ (first : PtQ) : PtQ → List PtQ → List PtQ → Prop where
  | last (prev : PtQ) (mids : List PtQ)
      (hsub : SubdivEdgeQ prev first mids) :
      SubdivRingAuxQ first prev [] (prev :: mids)
  | step (prev next : PtQ) (rest mids subRest : List PtQ)
      (hsub : SubdivEdgeQ prev next mids)
      (hrest : SubdivRingAuxQ first next rest subRest) :
      SubdivRingAuxQ first prev (next :: rest) (prev :: (mids ++ subRest))

/-- `sub` is obtained by subdividing each edge of closed ring `ring` along its segments. -/
inductive SubdivRingQ : List PtQ → List PtQ → Prop where
  | nil : SubdivRingQ [] []
  | single (v : PtQ) : SubdivRingQ [v] [v]
  | ring (v0 v1 : PtQ) (rest mids subRest : List PtQ)
      (hsub : SubdivEdgeQ v0 v1 mids)
      (hrest : SubdivRingAuxQ v0 v1 rest subRest) :
      SubdivRingQ (v0 :: v1 :: rest) (v0 :: (mids ++ subRest))

/-- Pointwise `L_∞ ≤ δ` perturbation of two equal-length closed rings. -/
inductive RingWithinLinfQ (δ : Rat) : List PtQ → List PtQ → Prop where
  | nil : RingWithinLinfQ δ [] []
  | cons (v v' : PtQ) (rest rest' : List PtQ)
      (hpt : PtQWithinLinf v v' δ) (hrest : RingWithinLinfQ δ rest rest') :
      RingWithinLinfQ δ (v :: rest) (v' :: rest')

/--
  Single snap step on closed loops: every loop in `loops'` is obtained from a subdivided
  version of the corresponding loop in `loops` by moving every vertex `v ↦ v'` by at most `δ`
  in both `x` and `y` (`PtQWithinLinf v v' δ`, Euclidean squared shift `≤ 2 * δ^2`).
-/
inductive SnapStepQ (δ : Rat) : List (List PtQ) → List (List PtQ) → Prop where
  | nil : SnapStepQ δ [] []
  | cons (r sub r' : List PtQ) (rest rest' : List (List PtQ))
      (hsub : SubdivRingQ r sub) (hpert : RingWithinLinfQ δ sub r')
      (hrest : SnapStepQ δ rest rest') :
      SnapStepQ δ (r :: rest) (r' :: rest')

/-- Every edge of `es` lies on a closed segment of some edge in `env`. -/
def EdgesOnEnvelopeQ (es env : List DirectedEdgeQ) : Prop :=
  ∀ e ∈ es, ∃ e0 ∈ env, OnClosedSegQ e.a e0.a e0.b ∧ OnClosedSegQ e.b e0.a e0.b

/--
  Internal `K`-pass snap-and-exact-union state relation tracking both the canonical
  `unionEdgesExactQ` output `esOut` and the closed-loop edge envelope `env` (retaining
  horizontal boundary segments omitted by the vertical-slab sweep).
-/
inductive SnapUnionStateQ (fr : FillRule) (δ : Rat) :
    Nat → List DirectedEdgeQ → List DirectedEdgeQ → List DirectedEdgeQ → Prop where
  | pass1 (loops0 loops0' : List (List PtQ))
      (hsnap : SnapStepQ δ loops0 loops0') :
      SnapUnionStateQ fr δ 1
        (loopsToEdgesQ loops0)
        (unionEdgesExactQ fr (loopsToEdgesQ loops0'))
        (loopsToEdgesQ loops0')
  | step (k : Nat) (es0 esK envK : List DirectedEdgeQ)
      (loopsK loopsK' : List (List PtQ))
      (hprev : SnapUnionStateQ fr δ k es0 esK envK)
      (hwind : ∀ q : PtQ,
        totalWindingEdgesQ (loopsToEdgesQ loopsK) q = totalWindingEdgesQ esK q)
      (henv : EdgesOnEnvelopeQ (loopsToEdgesQ loopsK) envK)
      (hsnap : SnapStepQ δ loopsK loopsK') :
      SnapUnionStateQ fr δ (k + 1)
        es0
        (unionEdgesExactQ .nonZero (loopsToEdgesQ loopsK'))
        (loopsToEdgesQ loopsK')

/--
  `K`-pass snap-and-exact-union chain (`K ≥ 1`), modeling Clipper2's `fp_iter < K`
  snap-fixpoint loop: pass 0 subdivides closed loops, snaps vertices by `≤ δ` per axis,
  and applies `unionEdgesExactQ fr`; each cleanup pass `j ≥ 1` re-threads closed loops on
  the previous boundary envelope, snaps by `≤ δ`, and applies `unionEdgesExactQ .nonZero`.
-/
def SnapUnionChainQ (fr : FillRule) (δ : Rat) (k : Nat)
    (es0 esK : List DirectedEdgeQ) : Prop :=
  ∃ envK : List DirectedEdgeQ, SnapUnionStateQ fr δ k es0 esK envK

end

end LeanQbe.T.Examples.Clipper2.Ref
