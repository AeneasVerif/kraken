/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.BRep.Ref.Tier0

/-!
# Pure Mathematical Reference Model for 2D UV Winding & Ray-Plane Exact Predicates
  (`BRep/Ref/PointInFace.lean`)

Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports, zero Mathlib).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-- Exact collinear closed-segment containment predicate in `ℤ²`. -/
def segContains2D (px py x1 y1 x2 y2 : Int) : Bool :=
  orient2dDetInt x1 y1 x2 y2 px py == 0 &&
  decide (min x1 x2 ≤ px) && decide (px ≤ max x1 x2) &&
  decide (min y1 y2 ≤ py) && decide (py ≤ max y1 y2)

/-- Exact signed winding-number contribution of directed edge
`(x1, y1) -> (x2, y2)` around `(px, py)`. -/
def windingStep2D (px py x1 y1 x2 y2 : Int) : Int :=
  let o := intSign (orient2dDetInt x1 y1 x2 y2 px py)
  if y1 ≤ py then
    if y2 > py ∧ o > 0 then 1 else 0
  else
    if y2 ≤ py ∧ o < 0 then -1 else 0

/-- True iff `(px, py)` lies on any closed edge of the polygon `(xs, ys)`. -/
def polyOnBoundary2D (px py : Int) (xs ys : List Int) : Bool :=
  let n := xs.length
  if n < 3 then false
  else (List.range n).any fun i =>
    let j := if i + 1 < n then i + 1 else 0
    segContains2D px py (xs.getD i 0) (ys.getD i 0) (xs.getD j 0) (ys.getD j 0)

/-- Exact Dan Sunday winding number of closed integer polygon `(xs, ys)` around `(px, py)`. -/
def polyWinding2D (px py : Int) (xs ys : List Int) : Int :=
  let n := xs.length
  if n < 3 then 0
  else (List.range n).foldl (fun wn i =>
    let j := if i + 1 < n then i + 1 else 0
    wn + windingStep2D px py (xs.getD i 0) (ys.getD i 0) (xs.getD j 0) (ys.getD j 0)) 0

/-- Exact 3-way point-in-polygon classification (`0 = OUTSIDE`, `1 = INSIDE`, `2 = ON_BOUNDARY`). -/
def polyClassify2D (px py : Int) (xs ys : List Int) : Nat :=
  if xs.length < 3 then 0
  else if polyOnBoundary2D px py xs ys then 2
  else if polyWinding2D px py xs ys != 0 then 1
  else 0

end

end LeanQbe.T.Examples.BRep.Ref
