/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull

/-!
# Arch-Free `Spec.XFree` Contracts for Exact 2D Constraints & Sturm Root Isolation
  (`BRep/Query/Spec/ConstraintsSolve.lean`)

Exit-insensitive (`Spec.XFree`), unbudgeted (`st.Wf`-only) separation-logic contracts and pure
mathematical reference models for all `9` pure-GPR exact rational functions in
`BRep/Query/Src/ConstraintsSolve.lean`:
1. `bq_quad_sgn_rat`: exact sign `{-1, 0, +1}` of `a + b * √d`.
2. `bq_solve_line_line_rat`: exact Cramer intersection of two rational 2D lines.
3. `bq_solve_line_circle_rat`: exact line-circle intersection (`0/1/2` points).
4. `bq_solve_circle_circle_rat`: exact circle-circle intersection via radical axis.
5. `bq_eval_line_sgn_quad_rat`: exact sign of `a*x + b*y + c` at a quadratic-extension point.
6. `bq_poly_eval_rat`: exact Horner evaluation `evalQPoly` in `ℚ[x]`.
7. `bq_poly_neg_rem_rat`: in-place exact negated Euclidean remainder `qPolyNegRem`.
8. `bq_sturm_variations_rat`: exact Sturm sign-variation count `qSturmVarList` (+ invalid view
   `BREP_ERR_CERT_FAIL` rejection).
9. `bq_iso_bisect_step_rat`: exact certified midpoint bisection step `isoBisectStepRat`.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. Pure Mathematical Reference Models -/

/-- Exact sign `(-1, 0, +1)` of a rational number `q : Rat`. -/
@[expose] public def ratSgn (q : Rat) : Int :=
  if q < 0 then -1 else if 0 < q then 1 else 0

/-- Exact sign `(-1, 0, +1)` of `a + b * √d` for rational `a, b, d` (valid when `0 ≤ d`). -/
@[expose] public def quadSgnRat (a b d : Rat) : Int :=
  let sa := ratSgn a
  if d ≤ 0 ∨ b = 0 then sa
  else
    let sb := ratSgn b
    if sa = 0 ∨ sa = sb then sb
    else
      let diff := a * a - b * b * d
      if diff = 0 then 0
      else if diff < 0 then sb
      else sa

/-- Exact quadratic-extension 2D point `(x0 + x1*√rad, y0 + y1*√rad)`. -/
public structure QuadPt2Rat where
  x0  : Rat
  x1  : Rat
  y0  : Rat
  y1  : Rat
  rad : Rat
  deriving DecidableEq

/-- Conjugate quadratic-extension 2D point `(x0 - x1*√rad, y0 - y1*√rad)`. -/
@[expose] public def QuadPt2Rat.conj (pt : QuadPt2Rat) : QuadPt2Rat :=
  ⟨pt.x0, -pt.x1, pt.y0, -pt.y1, pt.rad⟩

/-- Exact `CReal × CReal` denotation of `(x0 + x1*√rad, y0 + y1*√rad)` (for `0 ≤ rad`). -/
@[expose] public def QuadPt2CReal (pt : QuadPt2Rat) : CReal × CReal :=
  let s := cSqrt (CReal.ofRat pt.rad)
  (CReal.ofRat pt.x0 + CReal.ofRat pt.x1 * s,
   CReal.ofRat pt.y0 + CReal.ofRat pt.y1 * s)

/-- Exact intersection output of line-circle or circle-circle (`0`, `1`, or `2` points). -/
public inductive QuadPairRat where
  | empty : QuadPairRat
  | one (x y : Rat) : QuadPairRat
  | two (base : QuadPt2Rat) : QuadPairRat
  deriving DecidableEq

/-- Exact `CReal × CReal` point set denoted by a `QuadPairRat`. -/
@[expose] public def QuadPairCRealSet : QuadPairRat → (CReal × CReal → Prop)
  | .empty => fun _ => False
  | .one x y => fun p => p = (CReal.ofRat x, CReal.ofRat y)
  | .two base => fun p => p = QuadPt2CReal base ∨ p = QuadPt2CReal base.conj

/-- Pure reference Cramer line-line intersection (`none` iff `a1*b2 - a2*b1 = 0`). -/
@[expose] public def lineLineSolRat (a1 b1 c1 a2 b2 c2 : Rat) : Option (Rat × Rat) :=
  let det := a1 * b2 - a2 * b1
  if det = 0 then none
  else some ((b1 * c2 - b2 * c1) / det, (c1 * a2 - c2 * a1) / det)

/-- Pure reference line-circle intersection (`none` iff degenerate line `a = 0 ∧ b = 0`). -/
@[expose] public def lineCircleSolRat (a b c cx cy r2 : Rat) : Option QuadPairRat :=
  if a = 0 ∧ b = 0 then none
  else if r2 < 0 then some .empty
  else
    let n := a * a + b * b
    let cv := a * cx + b * cy + c
    let delta := n * r2 - cv * cv
    if delta < 0 then some .empty
    else
      let xf := cx - a * cv / n
      let yf := cy - b * cv / n
      if delta = 0 then some (.one xf yf)
      else some (.two ⟨xf, -b / n, yf, a / n, delta⟩)

/-- Pure reference circle-circle intersection (`none` iff concentric `cx1 = cx2 ∧ cy1 = cy2`). -/
@[expose] public def circleCircleSolRat (cx1 cy1 r21 cx2 cy2 r22 : Rat) : Option QuadPairRat :=
  let ra := (2 : Rat) * (cx2 - cx1)
  let rb := (2 : Rat) * (cy2 - cy1)
  if ra = 0 ∧ rb = 0 then none
  else if r21 < 0 ∨ r22 < 0 then some .empty
  else
    let rc := (cx1 * cx1 + cy1 * cy1 - r21) - (cx2 * cx2 + cy2 * cy2 - r22)
    lineCircleSolRat ra rb rc cx1 cy1 r21

/-- Pure reference sign of `a*x + b*y + c` at `pt = (x0 + x1*√rad, y0 + y1*√rad)`. -/
@[expose] public def evalLineSgnQuadRat (pt : QuadPt2Rat) (a b c : Rat) : Int :=
  quadSgnRat (a * pt.x0 + b * pt.y0 + c) (a * pt.x1 + b * pt.y1) pt.rad

/-- Exact sign `(-1, 0, +1)` of `evalQPoly P x`. -/
@[expose] public def qPolySgnRat (P : FmpqPoly) (x : Rat) : Int :=
  ratSgn (evalQPoly P x)

/-- Single Euclidean polynomial reduction step in `ℚ[x]` (for normalized nonzero `b`). -/
@[expose] public def qPolyRemStep (r b : FmpqPoly) : FmpqPoly :=
  if r.length < b.length then r
  else
    let shift := r.length - b.length
    let qTerm := qPolyLead r / qPolyLead b
    let subtrahend := List.replicate shift 0 ++ b.map (fun c => qTerm * c)
    qPolySub r subtrahend

/-- Fuel-bounded Euclidean reduction loop in `ℚ[x]`. -/
@[expose] public def qPolyRemAux (b : FmpqPoly) : Nat → FmpqPoly → FmpqPoly
  | 0, r => r
  | fuel + 1, r =>
    if r.length < b.length then r
    else qPolyRemAux b fuel (qPolyRemStep r b)

/-- Exact Euclidean remainder `rem(a, b)` in `ℚ[x]` (`[]` if `qPolyNormalise b = []`). -/
@[expose] public def qPolyRem (a b : FmpqPoly) : FmpqPoly :=
  let b' := qPolyNormalise b
  let a' := qPolyNormalise a
  if b' = [] then []
  else qPolyRemAux b' a'.length a'

/-- Exact negated Euclidean remainder `-rem(a, b)` in `ℚ[x]`. -/
@[expose] public def qPolyNegRem (a b : FmpqPoly) : FmpqPoly :=
  qPolyNeg (qPolyRem a b)

/-- Sturm sign-variation count `V(x)` of rational polynomial chain `S` at `x : Rat`. -/
@[expose] public def qSturmVarList (S : List FmpqPoly) (x : Rat) : Nat :=
  sturmVarAux 0 (S.map fun P => qPolySgnRat P x)

/-- Outcome of one certified midpoint bisection step `bq_iso_bisect_step_rat`. -/
public inductive IsoBisectRes where
  | degenerate : IsoBisectRes
  | exactRoot (r : Rat) : IsoBisectRes
  | narrowed (lo' hi' : Rat) : IsoBisectRes
  deriving DecidableEq

/-- Pure reference step for `bq_iso_bisect_step_rat`. -/
@[expose] public def isoBisectStepRat (P : FmpqPoly) (lo hi : Rat) : IsoBisectRes :=
  if hi ≤ lo then .degenerate
  else
    let vlo := evalQPoly P lo
    if vlo = 0 then .exactRoot lo
    else
      let vhi := evalQPoly P hi
      if vhi = 0 then .exactRoot hi
      else if ratSgn vlo = ratSgn vhi then .degenerate
      else
        let mid := (lo + hi) / (2 : Rat)
        let vmid := evalQPoly P mid
        if vmid = 0 then .exactRoot mid
        else if ratSgn vmid = ratSgn vlo then .narrowed mid hi
        else .narrowed lo mid

/-! ## 2. FrameCalc Heap Predicates (`bq_constraints_solve_types.h`) -/

/-- 48-byte `BqLineRat { a@0, b@16, c@32 }` denoting `a*x + b*y + c = 0`. -/
@[expose] public def LineRatAt (st : PoolState) (p : BitVec 64) (a b c : Rat) :
    Mem 64 → Prop :=
  BigRat.AtRat st p a ⋆ BigRat.AtRat st (p + 16#64) b ⋆ BigRat.AtRat st (p + 32#64) c

/-- 48-byte `BqCircleRat { cx@0, cy@16, r2@32 }` denoting `(x - cx)^2 + (y - cy)^2 = r2`. -/
@[expose] public def CircleRatAt (st : PoolState) (p : BitVec 64) (cx cy r2 : Rat) :
    Mem 64 → Prop :=
  BigRat.AtRat st p cx ⋆ BigRat.AtRat st (p + 16#64) cy ⋆ BigRat.AtRat st (p + 32#64) r2

/-- 32-byte `BqPt2Rat { x@0, y@16 }` denoting rational 2D point `(x, y)`. -/
@[expose] public def Pt2RatAt (st : PoolState) (p : BitVec 64) (x y : Rat) :
    Mem 64 → Prop :=
  BigRat.AtRat st p x ⋆ BigRat.AtRat st (p + 16#64) y

/-- Writable 32-byte `BqPt2Rat` output slot. -/
@[expose] public def Pt2RatSlot (p : BitVec 64) : Mem 64 → Prop :=
  BigRat.Slot p ⋆ BigRat.Slot (p + 16#64)

/-- 80-byte `BqQuadPt2Rat { x0@0, x1@16, y0@32, y1@48, rad@64 }`. -/
@[expose] public def QuadPt2RatAt (st : PoolState) (p : BitVec 64) (pt : QuadPt2Rat) :
    Mem 64 → Prop :=
  BigRat.AtRat st p pt.x0 ⋆
  BigRat.AtRat st (p + 16#64) pt.x1 ⋆
  BigRat.AtRat st (p + 32#64) pt.y0 ⋆
  BigRat.AtRat st (p + 48#64) pt.y1 ⋆
  BigRat.AtRat st (p + 64#64) pt.rad

/-- Writable 80-byte `BqQuadPt2Rat` output slot. -/
@[expose] public def QuadPt2RatSlot (p : BitVec 64) : Mem 64 → Prop :=
  BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
  BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64)

/-- 88-byte `BqQuadPairOut { count@0, base@8 }` denoting `QuadPairRat`. -/
@[expose] public def QuadPairOutAt (st : PoolState) (p : BitVec 64) :
    QuadPairRat → Mem 64 → Prop
  | .empty => cell64 p 0#64 ⋆ QuadPt2RatSlot (p + 8#64)
  | .one x y => cell64 p 1#64 ⋆ QuadPt2RatAt st (p + 8#64) ⟨x, 0, y, 0, 0⟩
  | .two base => cell64 p 2#64 ⋆ QuadPt2RatAt st (p + 8#64) base

/-- Writable 88-byte `BqQuadPairOut` output slot. -/
@[expose] public def QuadPairOutSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ w : BitVec 64, (cell64 p w ⋆ QuadPt2RatSlot (p + 8#64)) m

/-- Contiguous strided table of rational polynomial rows, each occupying `stride` `BigRat` slots
(`16 * stride` bytes), with `poly.length ≤ stride` canonical coefficients followed by padding. -/
@[expose] public def SturmChainRowsAt (st : PoolState) (stride : Nat) (p : BitVec 64) :
    List FmpqPoly → Mem 64 → Prop
  | [] => emp
  | poly :: rest =>
    fun m =>
      poly.length ≤ stride ∧
      (BigRatArrayAt st p poly ⋆
       BigRatSlotsAt (p + BitVec.ofNat 64 (16 * poly.length)) (stride - poly.length) ⋆
       SturmChainRowsAt st stride (p + BitVec.ofNat 64 (16 * stride)) rest) m

/-- Well-formed 32-byte `BqSturmChainView { coeffs@0, lens@8, n_polys@16, stride@24 }`. -/
@[expose] public def SturmChainViewAt (st : PoolState) (p : BitVec 64)
    (polys : List FmpqPoly) (stride : Nat) : Mem 64 → Prop :=
  fun m => ∃ (cPtr lPtr : BitVec 64),
    polys.length < 2 ^ 56 ∧
    stride < 2 ^ 56 ∧
    polys.length * stride < 2 ^ 56 ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) lPtr ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 polys.length) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 stride) ⋆
     array64 lPtr (polys.map fun poly => BitVec.ofNat 64 poly.length) ⋆
     SturmChainRowsAt st stride cPtr polys) m

/-- Malformed 32-byte `BqSturmChainView` where at least one `lens[j] > stride`. -/
@[expose] public def SturmChainViewInvalidAt (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (cPtr lPtr : BitVec 64) (lens : List (BitVec 64)) (stride : Nat),
    lens.length < 2 ^ 56 ∧
    stride < 2 ^ 56 ∧
    (∃ w ∈ lens, stride < w.toNat) ∧
    (cell64 p cPtr ⋆
     cell64 (p + 8#64) lPtr ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 lens.length) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 stride) ⋆
     array64 lPtr lens) m

/-! ## 3. Exit-Insensitive (`Spec.XFree`) Contracts (`1`–`9`) -/

/-- `bq_quad_sgn_rat(pool, sgn_out, a, b, d, scr) -> {0, 1, 3}`: exact sign of `a + b * √d`. -/
@[expose] public def bqQuadSgnRatSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, sgnPtr, aPtr, bPtr, dPtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (oldSgn : BitVec 64) (a b d : Rat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ cell64 sgnPtr oldSgn ⋆
       BigRat.AtRat st aPtr a ⋆ BigRat.AtRat st bPtr b ⋆ BigRat.AtRat st dPtr d ⋆
       BigRatSlotsAt scrPtr 4 ⋆ R) m ∧
      ∀ (rc sgnOut : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc = 3#64 ↔ d < 0) →
        (rc = 1#64 → sgnOut = BitVec.ofInt 64 (quadSgnRat a b d) →
          (BiPool.At poolPtr st' ⋆ cell64 sgnPtr sgnOut ⋆
           BigRat.AtRat st' aPtr a ⋆ BigRat.AtRat st' bPtr b ⋆ BigRat.AtRat st' dPtr d ⋆
           BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (BiPool.At poolPtr st' ⋆ cell64 sgnPtr oldSgn ⋆
           BigRat.AtRat st' aPtr a ⋆ BigRat.AtRat st' bPtr b ⋆ BigRat.AtRat st' dPtr d ⋆
           BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (rc, ()) m')

/-- `bq_solve_line_line_rat(pool, out, l1, l2, scr) -> {0, 1, 3}`: exact Cramer line-line solve. -/
@[expose] public def bqSolveLineLineRatSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, l1Ptr, l2Ptr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (a1 b1 c1 a2 b2 c2 : Rat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ Pt2RatSlot outPtr ⋆
       LineRatAt st l1Ptr a1 b1 c1 ⋆ LineRatAt st l2Ptr a2 b2 c2 ⋆
       BigRatSlotsAt scrPtr 4 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc ≠ 0#64 → (rc = 3#64 ↔ lineLineSolRat a1 b1 c1 a2 b2 c2 = none)) →
        (rc = 1#64 → ∀ x y : Rat, lineLineSolRat a1 b1 c1 a2 b2 c2 = some (x, y) →
          (BiPool.At poolPtr st' ⋆ Pt2RatAt st' outPtr x y ⋆
           LineRatAt st' l1Ptr a1 b1 c1 ⋆ LineRatAt st' l2Ptr a2 b2 c2 ⋆
           BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (BiPool.At poolPtr st' ⋆ Pt2RatSlot outPtr ⋆
           LineRatAt st' l1Ptr a1 b1 c1 ⋆ LineRatAt st' l2Ptr a2 b2 c2 ⋆
           BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (rc, ()) m')

/-- `bq_solve_line_circle_rat(pool, out, line, circ, scr) -> {0, 1, 3}`:
exact line-circle intersection (`0`, `1`, or `2` points). -/
@[expose] public def bqSolveLineCircleRatSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, linePtr, circPtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (a b c cx cy r2 : Rat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ QuadPairOutSlot outPtr ⋆
       LineRatAt st linePtr a b c ⋆ CircleRatAt st circPtr cx cy r2 ⋆
       BigRatSlotsAt scrPtr 8 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc = 3#64 ↔ lineCircleSolRat a b c cx cy r2 = none) →
        (rc = 1#64 → ∀ res : QuadPairRat, lineCircleSolRat a b c cx cy r2 = some res →
          (BiPool.At poolPtr st' ⋆ QuadPairOutAt st' outPtr res ⋆
           LineRatAt st' linePtr a b c ⋆ CircleRatAt st' circPtr cx cy r2 ⋆
           BigRatSlotsAt scrPtr 8 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (BiPool.At poolPtr st' ⋆ QuadPairOutSlot outPtr ⋆
           LineRatAt st' linePtr a b c ⋆ CircleRatAt st' circPtr cx cy r2 ⋆
           BigRatSlotsAt scrPtr 8 ⋆ R) m' →
          Q (rc, ()) m')

/-- `bq_solve_circle_circle_rat(pool, out, c1, c2, scr) -> {0, 1, 3}`:
exact circle-circle intersection via radical axis reduction. -/
@[expose] public def bqSolveCircleCircleRatSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, c1Ptr, c2Ptr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (cx1 cy1 r21 cx2 cy2 r22 : Rat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ QuadPairOutSlot outPtr ⋆
       CircleRatAt st c1Ptr cx1 cy1 r21 ⋆ CircleRatAt st c2Ptr cx2 cy2 r22 ⋆
       BigRatSlotsAt scrPtr 14 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc ≠ 0#64 → (rc = 3#64 ↔ circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 = none)) →
        (rc = 1#64 → ∀ res : QuadPairRat,
          circleCircleSolRat cx1 cy1 r21 cx2 cy2 r22 = some res →
          (BiPool.At poolPtr st' ⋆ QuadPairOutAt st' outPtr res ⋆
           CircleRatAt st' c1Ptr cx1 cy1 r21 ⋆ CircleRatAt st' c2Ptr cx2 cy2 r22 ⋆
           BigRatSlotsAt scrPtr 14 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (BiPool.At poolPtr st' ⋆ QuadPairOutSlot outPtr ⋆
           CircleRatAt st' c1Ptr cx1 cy1 r21 ⋆ CircleRatAt st' c2Ptr cx2 cy2 r22 ⋆
           BigRatSlotsAt scrPtr 14 ⋆ R) m' →
          Q (rc, ()) m')

/-- `bq_eval_line_sgn_quad_rat(pool, sgn_out, pt, line, scr) -> {0, 1, 3}`:
exact sign of `a*x + b*y + c` at quadratic-extension point `pt`. -/
@[expose] public def bqEvalLineSgnQuadRatSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, sgnPtr, ptPtr, linePtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (oldSgn : BitVec 64) (pt : QuadPt2Rat) (a b c : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ cell64 sgnPtr oldSgn ⋆
       QuadPt2RatAt st ptPtr pt ⋆ LineRatAt st linePtr a b c ⋆
       BigRatSlotsAt scrPtr 8 ⋆ R) m ∧
      ∀ (rc sgnOut : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc = 3#64 ↔ pt.rad < 0) →
        (rc = 1#64 → sgnOut = BitVec.ofInt 64 (evalLineSgnQuadRat pt a b c) →
          (BiPool.At poolPtr st' ⋆ cell64 sgnPtr sgnOut ⋆
           QuadPt2RatAt st' ptPtr pt ⋆ LineRatAt st' linePtr a b c ⋆
           BigRatSlotsAt scrPtr 8 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc ≠ 1#64 →
          (BiPool.At poolPtr st' ⋆ cell64 sgnPtr oldSgn ⋆
           QuadPt2RatAt st' ptPtr pt ⋆ LineRatAt st' linePtr a b c ⋆
           BigRatSlotsAt scrPtr 8 ⋆ R) m' →
          Q (rc, ()) m')

/-- `bq_poly_eval_rat(pool, out, coeffs, len, x, scr) -> {0, 1}`: exact Horner evaluation. -/
@[expose] public def bqPolyEvalRatSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, outPtr, coeffsPtr, len, xPtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (coeffs : FmpqPoly) (x : Rat) (R : Mem 64 → Prop),
      st.Wf ∧ coeffs.length = len.toNat ∧ coeffs.length < 2 ^ 56 ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot outPtr ⋆
       BigRatArrayAt st coeffsPtr coeffs ⋆ BigRat.AtRat st xPtr x ⋆
       BigRatSlotsAt scrPtr 2 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' outPtr (evalQPoly coeffs x) ⋆
           BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRat.AtRat st' xPtr x ⋆
           BigRatSlotsAt scrPtr 2 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.Slot outPtr ⋆
           BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRat.AtRat st' xPtr x ⋆
           BigRatSlotsAt scrPtr 2 ⋆ R) m' →
          Q (0#64, ()) m')

/-- `bq_poly_neg_rem_rat(pool, r_buf, r_len_io, b_buf, b_len, scr) -> {0, 1, 3}`:
in-place exact negated Euclidean remainder `-rem(A, B)` in `ℚ[x]`. -/
@[expose] public def bqPolyNegRemRatSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, rBufPtr, rLenPtr, bBufPtr, bLen, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (A B : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ A.length < 2 ^ 56 ∧ B.length = bLen.toNat ∧ B.length < 2 ^ 56 ∧
      (BiPool.At poolPtr st ⋆ BigRatArrayAt st rBufPtr A ⋆
       cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
       BigRatArrayAt st bBufPtr B ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m ∧
      let rem := qPolyNegRem A B
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc = 3#64 ↔ B = [] ∨ polyLastD B 0 = 0) →
        (rc = 1#64 → rem.length ≤ A.length →
          (BiPool.At poolPtr st' ⋆ BigRatArrayAt st' rBufPtr rem ⋆
           BigRatSlotsAt (rBufPtr + BitVec.ofNat 64 (16 * rem.length)) (A.length - rem.length) ⋆
           cell64 rLenPtr (BitVec.ofNat 64 rem.length) ⋆
           BigRatArrayAt st' bBufPtr B ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 3#64 →
          (BiPool.At poolPtr st' ⋆ BigRatArrayAt st' rBufPtr A ⋆
           cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
           BigRatArrayAt st' bBufPtr B ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (3#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ BigRatSlotsAt rBufPtr A.length ⋆
           cell64 rLenPtr (BitVec.ofNat 64 A.length) ⋆
           BigRatArrayAt st' bBufPtr B ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (0#64, ()) m')

/-- Valid-view mode of `bq_sturm_variations_rat`: returns exact `qSturmVarList polys x` or OOM. -/
@[expose] public def bqSturmVariationsRatValidSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, varPtr, chainPtr, xPtr, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (oldVar : BitVec 64) (polys : List FmpqPoly) (stride : Nat)
      (x : Rat) (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ cell64 varPtr oldVar ⋆
       SturmChainViewAt st chainPtr polys stride ⋆
       BigRat.AtRat st xPtr x ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆
           cell64 varPtr (BitVec.ofNat 64 (qSturmVarList polys x)) ⋆
           SturmChainViewAt st' chainPtr polys stride ⋆
           BigRat.AtRat st' xPtr x ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ cell64 varPtr oldVar ⋆
           SturmChainViewAt st' chainPtr polys stride ⋆
           BigRat.AtRat st' xPtr x ⋆ BigRatSlotsAt scrPtr 4 ⋆ R) m' →
          Q (0#64, ()) m')

/-- Malformed-view mode of `bq_sturm_variations_rat`: rejects `∃ k, lens[k] > stride` with
`BREP_ERR_CERT_FAIL` (`6#64`) without mutating memory. -/
@[expose] public def bqSturmVariationsRatInvalidSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (_poolPtr, _varPtr, chainPtr, _xPtr, _scrPtr, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (SturmChainViewInvalidAt chainPtr ⋆ R) m ∧
      Q (6#64, ()) m

/-- Dual-mode `bq_sturm_variations_rat(pool, var_out, chain, x, scr) -> {0, 1, 6}`. -/
@[expose] public def bqSturmVariationsRatSpec :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  bqSturmVariationsRatValidSpec.or bqSturmVariationsRatInvalidSpec

/-- `bq_iso_bisect_step_rat(pool, lo_io, hi_io, coeffs, len, scr) -> {0, 1, 2, 3}`:
exact certified midpoint bisection step with exact-root endpoint snap (`BQ_ISO_EXACT_ROOT = 2`). -/
@[expose] public def bqIsoBisectStepRatSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (poolPtr, loPtr, hiPtr, coeffsPtr, len, scrPtr, ()) m Q _ =>
    ∃ (st : PoolState) (lo hi : Rat) (coeffs : FmpqPoly) (R : Mem 64 → Prop),
      st.Wf ∧ coeffs.length = len.toNat ∧ coeffs.length < 2 ^ 56 ∧
      (BiPool.At poolPtr st ⋆ BigRat.AtRat st loPtr lo ⋆ BigRat.AtRat st hiPtr hi ⋆
       BigRatArrayAt st coeffsPtr coeffs ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m ∧
      let step := isoBisectStepRat coeffs lo hi
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) → st'.Wf → st.Extends st' →
        (rc ≠ 0#64 →
          match step with
          | .narrowed _ _ => rc = 1#64
          | .exactRoot _ => rc = 2#64
          | .degenerate => rc = 3#64) →
        (rc = 1#64 → ∀ lo' hi' : Rat, step = .narrowed lo' hi' →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' loPtr lo' ⋆ BigRat.AtRat st' hiPtr hi' ⋆
           BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 2#64 → ∀ r : Rat, step = .exactRoot r →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' loPtr r ⋆ BigRat.AtRat st' hiPtr r ⋆
           BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
          Q (2#64, ()) m') ∧
        ((rc = 0#64 ∨ rc = 3#64) →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' loPtr lo ⋆ BigRat.AtRat st' hiPtr hi ⋆
           BigRatArrayAt st' coeffsPtr coeffs ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
          Q (rc, ()) m')

/-! ## 4. Canonical `SpecEntry` Tables (`bqConstraintsSolveSpecs`) -/

/-- Exact `9`-row local `SpecEntry` table aligned 1-to-1 with `bqConstraintsSolveLocal_fns`. -/
@[expose] public def bqConstraintsSolveLocalSpecs : List SpecEntry :=
  [ { name := "bq_quad_sgn_rat", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqQuadSgnRatSpec }
  , { name := "bq_solve_line_line_rat", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqSolveLineLineRatSpec }
  , { name := "bq_solve_line_circle_rat", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqSolveLineCircleRatSpec }
  , { name := "bq_solve_circle_circle_rat", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqSolveCircleCircleRatSpec }
  , { name := "bq_eval_line_sgn_quad_rat", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqEvalLineSgnQuadRatSpec }
  , { name := "bq_poly_eval_rat", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqPolyEvalRatSpec }
  , { name := "bq_poly_neg_rem_rat", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqPolyNegRemRatSpec }
  , { name := "bq_sturm_variations_rat", as := [i64, i64, i64, i64, i64], rs := [i64],
      spec := bqSturmVariationsRatSpec }
  , { name := "bq_iso_bisect_step_rat", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := bqIsoBisectStepRatSpec }
  ]

/-- Closed `49`-row `SpecEntry` table aligned 1-to-1 with `bqConstraintsSolveMod.fns`. -/
@[expose] public def bqConstraintsSolveSpecs : List SpecEntry :=
  fmpqMatBigNumOomSpecs ++ bqConstraintsSolveLocalSpecs

/-- Closed `49`-row canonical `Env` for `bqConstraintsSolveMod`. -/
@[expose] public def bqConstraintsSolveEnv : Env :=
  Env.ofTable bqConstraintsSolveSpecs

end LeanQbe.T.Examples.BRep.Query.Spec
