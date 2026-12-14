/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Ref.Decompose
public import LeanQbe.T.Examples.BRep.Query.Ref.Demos
public import LeanQbe.T.Examples.BRep.Query.Spec.ConstraintsSolve
public import LeanQbe.T.Examples.BRep.Query.Proofs.EvalSound
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Query.Proofs.QueryExamples
import LeanQbe.T.Examples.BRep.Query.Proofs.DecomposeSound
import LeanQbe.T.Examples.BRep.Query.Proofs.ConstraintsSolveMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# `EvalSound` Concrete Non-Vacuity Witness, `ListRel` Constraint Bridges, & `Decompose` Lift
  (`BRep/Query/Proofs/EvalSoundWitness.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean, `100%` `#assert_std3`) companion module to
`BRep/Query/Proofs/EvalSound.lean` discharging three core end-to-end obligations:
1. **`ListRel (EvalPred2D.Rel ratRepR)` Constraint-Solver Lifting**: lifts verified C0 models
   `lineLineSolRat`, `lineCircleSolRat`, `circleCircleSolRat`, and `evalLineSgnQuadRat` across
   arbitrary `RealExpr GTy.denote` predicates (supporting `.neg (.var p)`, `.add`, `.sub`, etc.,
   and both `[.lineEq, .circleEq]` / `[.circleEq, .lineEq]` orderings).
2. **Concrete Kernel-Checked `EvalOracle` & Non-Vacuity Witnesses**: defines `ConcreteSolid` and
   `ratConstraintsOracle : EvalOracle Rat ConcreteSolid`, proves `ratConstraintsOracle_sound`,
   and certifies live kernel executions of BOTH `tightClearanceDemo` AND
   `bracketParamProg 10` → `bracket_eval_validRange_open_0_20_concrete`!
3. **`PolySystemRel` Preservation Through `Decompose.decomposeSystem`**: proves
   `polySystemRel_decompose_reconstructSys` from `PolySystemRel` alone, exposing tightened
   `eval_theSolve_decompose_sound_of_rel` and `eval_forEachSolve_decompose_sound_of_rel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Query.Spec

/-! ## 1. `ListRel (EvalPred2D.Rel ratRepR)` Constraint-Solver Lifting (`[P1-1]`) -/

@[expose] public section

/-- Exact rational scalar representation relation `x = CReal.ofRat r`. -/
def ratRepR (r : Rat) (x : CReal) : Prop :=
  x = CReal.ofRat r

/-- Embed an evaluated `EvalPred2D Rat` as a canonical literal-`.rat` `Pred2D GTy.denote`. -/
def evalPred2DToRatPred2D : EvalPred2D Rat → Pred2D GTy.denote
  | .lineEq a b c => .lineEq (.rat a) (.rat b) (.rat c)
  | .circleEq cx cy r => .circleEq (.rat cx) (.rat cy) (.rat r)
  | .leftOf p q => .leftOf (.rat p.1, .rat p.2) (.rat q.1, .rat q.2)
  | .rightOf p q => .rightOf (.rat p.1, .rat p.2) (.rat q.1, .rat q.2)
  | .between p q => .between (.rat p.1, .rat p.2) (.rat q.1, .rat q.2)
  | .sameSide p q ref =>
    .sameSide (.rat p.1, .rat p.2) (.rat q.1, .rat q.2) (.rat ref.1, .rat ref.2)
  | .halfspaceGt a b c => .halfspaceGt (.rat a) (.rat b) (.rat c)
  | .halfspaceGe a b c => .halfspaceGe (.rat a) (.rat b) (.rat c)
  | .halfspaceLt a b c => .halfspaceLt (.rat a) (.rat b) (.rat c)
  | .halfspaceLe a b c => .halfspaceLe (.rat a) (.rat b) (.rat c)

/-- Extract a `RatLinearFilter` from an evaluated halfspace or `leftOf` predicate. -/
def evalPred2DToFilter? : EvalPred2D Rat → Option RatLinearFilter
  | .halfspaceGt a b c => some (.gt a b c)
  | .halfspaceGe a b c => some (.ge a b c)
  | .halfspaceLt a b c => some (.lt a b c)
  | .halfspaceLe a b c => some (.le a b c)
  | .leftOf p q => some (.leftOf p.1 p.2 q.1 q.2)
  | _ => none

/-- Convert a list of evaluated linear filter predicates to `List RatLinearFilter`. -/
def evalPred2DListToFilters? : List (EvalPred2D Rat) → Option (List RatLinearFilter)
  | [] => some []
  | ep :: rest =>
    match evalPred2DToFilter? ep, evalPred2DListToFilters? rest with
    | some f, some fs => some (f :: fs)
    | _, _ => none

end

public section

/-- Semantic equivalence across `EvalPred2D.Rel ratRepR`: any arbitrary `RealExpr GTy.denote`
predicate whose subexpressions evaluate to `CReal.ofRat` values holds iff its canonical
literal-`.rat` predicate holds. -/
theorem evalPred2D_rel_holds_iff {ep : EvalPred2D Rat} {cD : Pred2D GTy.denote}
    (hRel : EvalPred2D.Rel ratRepR ep cD) (pt : CReal × CReal) :
    cD.holds pt ↔ (evalPred2DToRatPred2D ep).holds pt := by
  cases ep <;> cases cD <;> try exact False.elim hRel
  · rcases hRel with ⟨hwd, ha, hb, hc⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, true_and]
    rw [ha, hb, hc]
  · rename_i cx1 cy1 r1 cxD cyD rD
    rcases hRel with ⟨hwd, hcx, hcy, hr⟩
    have hrnn : (0 : CReal) ≤ CReal.ofRat r1 := by rw [← hr]; exact hwd.2.2.2
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, hrnn, true_and]
    rw [hcx, hcy, hr]
  · rcases hRel with ⟨hwd, hp1, hp2, hq1, hq2⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, Pt2Expr.WellDefined, RealExpr.WellDefined,
      Pt2Expr.eval, RealExpr.eval, orient2d, true_and]
    rw [hp1, hp2, hq1, hq2]
  · rcases hRel with ⟨hwd, hp1, hp2, hq1, hq2⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, Pt2Expr.WellDefined, RealExpr.WellDefined,
      Pt2Expr.eval, RealExpr.eval, orient2d, true_and]
    rw [hp1, hp2, hq1, hq2]
  · rcases hRel with ⟨hwd, hp1, hp2, hq1, hq2⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, Pt2Expr.WellDefined, RealExpr.WellDefined,
      Pt2Expr.eval, RealExpr.eval, orient2d, dot2dFrom, true_and]
    rw [hp1, hp2, hq1, hq2]
  · rcases hRel with ⟨hwd, hp1, hp2, hq1, hq2, hr1, hr2⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, Pt2Expr.WellDefined, RealExpr.WellDefined,
      Pt2Expr.eval, RealExpr.eval, orient2d, true_and]
    rw [hp1, hp2, hq1, hq2, hr1, hr2]
  · rcases hRel with ⟨hwd, ha, hb, hc⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, true_and]
    rw [ha, hb, hc]
  · rcases hRel with ⟨hwd, ha, hb, hc⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, true_and]
    rw [ha, hb, hc]
  · rcases hRel with ⟨hwd, ha, hb, hc⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, true_and]
    rw [ha, hb, hc]
  · rcases hRel with ⟨hwd, ha, hb, hc⟩
    simp only [Pred2D.holds, evalPred2DToRatPred2D, hwd, true_and]
    simp only [Pred2D.WellDefined, RealExpr.WellDefined, RealExpr.eval, true_and]
    rw [ha, hb, hc]

/-- List-level `Pred2D.allHolds` transfer across `ListRel (EvalPred2D.Rel ratRepR)`. -/
theorem evalPred2DList_rel_allHolds_iff {ecs : List (EvalPred2D Rat)}
    {csD : List (Pred2D GTy.denote)} (hRel : ListRel (EvalPred2D.Rel ratRepR) ecs csD)
    (pt : CReal × CReal) :
    Pred2D.allHolds csD pt ↔ Pred2D.allHolds (ecs.map evalPred2DToRatPred2D) pt := by
  induction hRel with
  | nil => simp [Pred2D.allHolds]
  | cons hc _ ih =>
    constructor
    · intro hall c hm
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact (evalPred2D_rel_holds_iff hc pt).mp (hall _ (List.mem_cons_self ..))
      · exact (ih.mp fun d hd => hall d (List.mem_cons_of_mem _ hd)) c hrest
    · intro hall c hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact (evalPred2D_rel_holds_iff hc pt).mpr (hall _ (List.mem_cons_self ..))
      · exact (ih.mpr fun d hd => hall d (List.mem_cons_of_mem _ hd)) c hrest

private theorem evalPred2DToFilter?_toPred2D {ep : EvalPred2D Rat} {f : RatLinearFilter}
    (h : evalPred2DToFilter? ep = some f) :
    evalPred2DToRatPred2D ep = f.toPred2D := by
  cases ep <;> simp [evalPred2DToFilter?] at h <;> subst h <;> rfl

private theorem evalPred2DListToFilters?_map {tail : List (EvalPred2D Rat)}
    {fs : List RatLinearFilter} (h : evalPred2DListToFilters? tail = some fs) :
    tail.map evalPred2DToRatPred2D = fs.map RatLinearFilter.toPred2D := by
  induction tail generalizing fs with
  | nil => simp [evalPred2DListToFilters?] at h; subst h; rfl
  | cons ep rest ih =>
    unfold evalPred2DListToFilters? at h
    cases hf : evalPred2DToFilter? ep with
    | none => simp [hf] at h
    | some f =>
      cases hfs : evalPred2DListToFilters? rest with
      | none => simp [hf, hfs] at h
      | some fs' =>
        simp [hf, hfs] at h; subst h
        simp only [List.map_cons, evalPred2DToFilter?_toPred2D hf, ih hfs]

/-- Lifted `lineLineSolRat` + rational linear filters soundness across arbitrary `csD` related
by `ListRel (EvalPred2D.Rel ratRepR)` (handles `.neg (.var p)`, `.add`, `.sub`, etc.). -/
theorem evalPred2D_lineLine_filters_sound {a1 b1 c1 a2 b2 c2 x y : Rat}
    {tail : List (EvalPred2D Rat)} {csD : List (Pred2D GTy.denote)} {fs : List RatLinearFilter}
    (hRel : ListRel (EvalPred2D.Rel ratRepR)
      (.lineEq a1 b1 c1 :: .lineEq a2 b2 c2 :: tail) csD)
    (hSol : lineLineSolRat a1 b1 c1 a2 b2 c2 = some (x, y))
    (hFs : evalPred2DListToFilters? tail = some fs)
    (hChk : checkQuadAllFilters fs ⟨x, 0, y, 0, 0⟩ = true) :
    Pred2D.allHolds csD (CReal.ofRat x, CReal.ofRat y) ∧
    ∀ q : CReal × CReal, Pred2D.allHolds csD q → q = (CReal.ofRat x, CReal.ofRat y) := by
  have hBase := eval_lineLineSolRat_thePoint2D_sound hSol
  have hFilt := (checkQuadAllFilters_iff fs (show (0 : Rat) ≤ 0 from Rat.le_refl)).mp hChk
  rw [quadPt2CReal_of_zero_rad] at hFilt
  have hMap := evalPred2DListToFilters?_map hFs
  constructor
  · rw [evalPred2DList_rel_allHolds_iff hRel]
    intro c hc
    simp only [List.map_cons, evalPred2DToRatPred2D, List.mem_cons] at hc
    rcases hc with rfl | rfl | hrest
    · exact hBase.1 _ (by simp)
    · exact hBase.1 _ (by simp)
    · rw [hMap] at hrest
      exact hFilt c hrest
  · intro q hq
    rw [evalPred2DList_rel_allHolds_iff hRel] at hq
    apply hBase.2 q
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hq _ (by simp [evalPred2DToRatPred2D])
    · exact hq _ (by simp [evalPred2DToRatPred2D])

private theorem circleEq_rel_radius_nonneg {cx cy r : Rat} {cD : Pred2D GTy.denote}
    (hRel : EvalPred2D.Rel ratRepR (.circleEq cx cy r) cD) : 0 ≤ r := by
  cases cD <;> try exact False.elim hRel
  rcases hRel with ⟨hwd, _, _, hr⟩
  have hnn : (0 : CReal) ≤ CReal.ofRat r := by rw [← hr]; exact hwd.2.2.2
  exact (CReal.ofRat_le_iff 0 r).mp hnn

/-- Lifted `lineCircleSolRat` soundness across arbitrary `ListRel (EvalPred2D.Rel ratRepR)`
for `[.lineEq, .circleEq]`. -/
theorem evalPred2D_lineCircle_sound {a b c cx cy r : Rat} {res : QuadPairRat}
    {csD : List (Pred2D GTy.denote)}
    (hRel : ListRel (EvalPred2D.Rel ratRepR) [.lineEq a b c, .circleEq cx cy r] csD)
    (hSol : lineCircleSolRat a b c cx cy (r * r) = some res) :
    let pts := (quadPairToList res).map QuadPt2CReal
    pts.Nodup ∧
    (∀ pt ∈ quadPairToList res, 0 ≤ pt.rad) ∧
    (∀ p : CReal × CReal, p ∈ pts ↔ Pred2D.allHolds csD p) := by
  cases hRel with
  | cons hL hRest =>
    cases hRest with
    | cons hC hNil =>
      cases hNil
      have hr : 0 ≤ r := circleEq_rel_radius_nonneg hC
      obtain ⟨hnd, hrad, hiff⟩ := eval_lineCircleSolRat_forEachPoint2D_sound hr hSol
      refine ⟨hnd, hrad, fun p => ?_⟩
      rw [evalPred2DList_rel_allHolds_iff (.cons hL (.cons hC .nil))]
      simpa [evalPred2DToRatPred2D] using hiff p

/-- Lifted `lineCircleSolRat` soundness across arbitrary `ListRel (EvalPred2D.Rel ratRepR)`
for reversed `[.circleEq, .lineEq]` order (e.g. `flangeBoltConstraintsSqrt2`). -/
theorem evalPred2D_circleLine_sound {a b c cx cy r : Rat} {res : QuadPairRat}
    {csD : List (Pred2D GTy.denote)}
    (hRel : ListRel (EvalPred2D.Rel ratRepR) [.circleEq cx cy r, .lineEq a b c] csD)
    (hSol : lineCircleSolRat a b c cx cy (r * r) = some res) :
    let pts := (quadPairToList res).map QuadPt2CReal
    pts.Nodup ∧
    (∀ pt ∈ quadPairToList res, 0 ≤ pt.rad) ∧
    (∀ p : CReal × CReal, p ∈ pts ↔ Pred2D.allHolds csD p) := by
  cases hRel with
  | cons hC hRest =>
    cases hRest with
    | cons hL hNil =>
      cases hNil
      have hr : 0 ≤ r := circleEq_rel_radius_nonneg hC
      obtain ⟨hnd, hrad, hiff⟩ := eval_lineCircleSolRat_forEachPoint2D_sound hr hSol
      refine ⟨hnd, hrad, fun p => ?_⟩
      rw [evalPred2DList_rel_allHolds_iff (.cons hC (.cons hL .nil))]
      refine (hiff p).trans ?_
      constructor
      · intro hall d hd
        simp only [List.map_cons, List.map_nil, evalPred2DToRatPred2D, List.mem_cons,
          List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact hall _ (by simp)
        · exact hall _ (by simp)
      · intro hall d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact hall _ (by simp [evalPred2DToRatPred2D])
        · exact hall _ (by simp [evalPred2DToRatPred2D])

/-- Lifted `circleCircleSolRat` soundness across arbitrary `ListRel (EvalPred2D.Rel ratRepR)`
for `[.circleEq, .circleEq]`. -/
theorem evalPred2D_circleCircle_sound {cx1 cy1 r1 cx2 cy2 r2 : Rat} {res : QuadPairRat}
    {csD : List (Pred2D GTy.denote)}
    (hRel : ListRel (EvalPred2D.Rel ratRepR)
      [.circleEq cx1 cy1 r1, .circleEq cx2 cy2 r2] csD)
    (hSol : circleCircleSolRat cx1 cy1 (r1 * r1) cx2 cy2 (r2 * r2) = some res) :
    let pts := (quadPairToList res).map QuadPt2CReal
    pts.Nodup ∧
    (∀ pt ∈ quadPairToList res, 0 ≤ pt.rad) ∧
    (∀ p : CReal × CReal, p ∈ pts ↔ Pred2D.allHolds csD p) := by
  cases hRel with
  | cons hC1 hRest =>
    cases hRest with
    | cons hC2 hNil =>
      cases hNil
      have hr1 : 0 ≤ r1 := circleEq_rel_radius_nonneg hC1
      have hr2 : 0 ≤ r2 := circleEq_rel_radius_nonneg hC2
      obtain ⟨hnd, hrad, hiff⟩ := eval_circleCircleSolRat_forEachPoint2D_sound hr1 hr2 hSol
      refine ⟨hnd, hrad, fun p => ?_⟩
      rw [evalPred2DList_rel_allHolds_iff (.cons hC1 (.cons hC2 .nil))]
      simpa [evalPred2DToRatPred2D] using hiff p

end

/-! ## 2. Concrete Kernel-Checked `EvalOracle` & Non-Vacuity Witnesses (`[P1-2]`) -/

@[expose] public section

/-- Concrete exact rational CSG / top-face solid representation witnessing `EvalOracle.Sound`. -/
inductive ConcreteSolid where
  | empty
  | box (x0 y0 z0 x1 y1 z1 : Rat)
  | cylZ (cx cy r z0 z1 : Rat)
  | csg (op : BoolOp) (a b : ConcreteSolid)
  | topFacePosZBox (x0 y0 z0 x1 y1 z1 : Rat)
  deriving DecidableEq, Repr

/-- Exact `Set3` denotation of a `ConcreteSolid`. -/
def ConcreteSolid.denote : ConcreteSolid → Set3
  | .empty => fun _ => False
  | .box x0 y0 z0 x1 y1 z1 =>
    BoxSet3Real (CReal.ofRat x0) (CReal.ofRat y0) (CReal.ofRat z0)
      (CReal.ofRat x1) (CReal.ofRat y1) (CReal.ofRat z1)
  | .cylZ cx cy r z0 z1 =>
    CylZSet3 (CReal.ofRat cx) (CReal.ofRat cy) (CReal.ofRat r)
      (CReal.ofRat z0) (CReal.ofRat z1)
  | .csg op a b => RegOp op a.denote b.denote
  | .topFacePosZBox x0 y0 z0 x1 y1 z1 =>
    RegularizeIn (PlaneSet 0 0 1 (CReal.ofRat z1))
      (Boundary (BoxSet3Real (CReal.ofRat x0) (CReal.ofRat y0) (CReal.ofRat z0)
        (CReal.ofRat x1) (CReal.ofRat y1) (CReal.ofRat z1)))

/-- Soundness-checked representation relation for `ConcreteSolid`. -/
def concreteSolidRep (s : ConcreteSolid) (T : Set3) : Prop :=
  s.denote = T

/-- Computable certificate that open ball `Ball (px, py, pz) δ` is strictly disjoint from `s`. -/
def hasBallOutside (px py pz δ : Rat) : ConcreteSolid → Bool
  | .empty => decide (0 < δ)
  | .box x0 y0 z0 x1 y1 z1 =>
    decide (0 < δ) &&
    (decide (px + δ < x0) || decide (x1 + δ < px) ||
     decide (py + δ < y0) || decide (y1 + δ < py) ||
     decide (pz + δ < z0) || decide (z1 + δ < pz))
  | .cylZ cx cy r z0 z1 =>
    decide (0 < δ) && decide (0 ≤ r) &&
    (decide (r + δ < px - cx) || decide (r + δ < cx - px) ||
     decide (r + δ < py - cy) || decide (r + δ < cy - py) ||
     decide (pz + δ < z0) || decide (z1 + δ < pz))
  | .csg _ _ _ => false
  | .topFacePosZBox _ _ _ _ _ _ => false

/-- Computable certificate that open ball `Ball (px, py, pz) δ` lies strictly inside `s.denote`. -/
def hasBallInside (px py pz δ : Rat) : ConcreteSolid → Bool
  | .empty => false
  | .box x0 y0 z0 x1 y1 z1 =>
    decide (0 < δ) &&
    decide (x0 + δ ≤ px) && decide (px + δ ≤ x1) &&
    decide (y0 + δ ≤ py) && decide (py + δ ≤ y1) &&
    decide (z0 + δ ≤ pz) && decide (pz + δ ≤ z1)
  | .cylZ _ _ _ _ _ => false
  | .csg .union a b => hasBallInside px py pz δ a || hasBallInside px py pz δ b
  | .csg .inter a b => hasBallInside px py pz δ a && hasBallInside px py pz δ b
  | .csg .diff a b => hasBallInside px py pz δ a && hasBallOutside px py pz δ b
  | .topFacePosZBox _ _ _ _ _ _ => false

/-- Certified non-empty 3D interior checker testing exact rational witness balls. -/
def concreteHasNonEmptyInterior (s : ConcreteSolid) : Bool :=
  hasBallInside 5 5 5 1 s || hasBallInside 30 10 3 1 s

/-- Extract `(a, b, c)` from a linear equation `EvalPred2D.lineEq a b c`. -/
def extractLineEq? : EvalPred2D Rat → Option (Rat × Rat × Rat)
  | .lineEq a b c => some (a, b, c)
  | _ => none

/-- Exact rational `thePoint2D` solver backed by `lineLineSolRat` + `evalLineSgnQuadRat`. -/
def ratSolveThePoint2D (ecs : List (EvalPred2D Rat)) : EvalResult (Rat × Rat) :=
  match ecs with
  | [] => .fail "empty 2D constraints"
  | e1 :: rest =>
    match extractLineEq? e1 with
    | none => .fail "first constraint must be lineEq"
    | some (a1, b1, c1) =>
      match rest with
      | [] => .fail "missing second 2D constraint"
      | e2 :: tail =>
        match extractLineEq? e2 with
        | none => .fail "second constraint must be lineEq"
        | some (a2, b2, c2) =>
          match lineLineSolRat a1 b1 c1 a2 b2 c2 with
          | none => .fail "degenerate line-line"
          | some (x, y) =>
            match evalPred2DListToFilters? tail with
            | none => .fail "unsupported filter"
            | some fs =>
              if checkQuadAllFilters fs ⟨x, 0, y, 0, 0⟩ then .ok (x, y)
              else .fail "linear filter rejected line-line solution"

/-- Concrete fail-closed `EvalOracle Rat ConcreteSolid` powered by our verified C0 models. -/
def ratConstraintsOracle : EvalOracle Rat ConcreteSolid where
  ofRat q := q
  addR a b := .ok (a + b)
  subR a b := .ok (a - b)
  mulR a b := .ok (a * b)
  negR a := .ok (-a)
  sqrtR _ := .fail "sqrt unsupported in pure Rat oracle"
  ltR a b := decide (a < b)
  leR a b := decide (a ≤ b)
  mkEmptySolid := .ok .empty
  mkBox3 x0 y0 z0 x1 y1 z1 := .ok (.box x0 y0 z0 x1 y1 z1)
  mkCylZ cx cy r z0 z1 := .ok (.cylZ cx cy r z0 z1)
  mkConeZ _ _ _ _ _ _ := .fail "coneZ unsupported in Rat witness oracle"
  mkSphere _ _ _ _ := .fail "sphere unsupported in Rat witness oracle"
  mkExtrudePolyZ _ _ _ := .fail "extrudePolyZ unsupported in Rat witness oracle"
  evalCsg op a b := .ok (.csg op a b)
  hasNonEmptyInterior := concreteHasNonEmptyInterior
  solveThePoint2D := ratSolveThePoint2D
  solveForEachPoint2D _ := .fail "forEachPoint2D unsupported in Rat witness oracle"
  solveTheSystem _ := .fail "theSolve unsupported in Rat witness oracle"
  solveForEachSystem _ := .fail "forEachSolve unsupported in Rat witness oracle"
  findTheTouchLine _ _ := .fail "theTouchLine unsupported in Rat witness oracle"
  findTheTouchFace _ _ := .fail "theTouchFace unsupported in Rat witness oracle"
  findTopFace dir s :=
    match dir, s with
    | .posZ, .box x0 y0 z0 x1 y1 z1 =>
      if decide (x0 < x1) && decide (y0 < y1) && decide (z0 < z1) then
        .ok (.topFacePosZBox x0 y0 z0 x1 y1 z1)
      else .fail "degenerate box for topFace"
    | _, _ => .fail "topFace unsupported on this shape"

end

/-! ### Private Euclidean Ball & `TopFaceOf` Soundness Helpers -/

private theorem ball_coord_bounds_loc {p q : Pt3} {r : CReal} (hq : Ball p r q) :
    (p.1 - q.1) * (p.1 - q.1) < r * r ∧
    (p.2.1 - q.2.1) * (p.2.1 - q.2.1) < r * r ∧
    (p.2.2 - q.2.2) * (p.2.2 - q.2.2) < r * r := by
  unfold Ball distSq at hq
  have hx := CReal.sq_nonneg (p.1 - q.1)
  have hy := CReal.sq_nonneg (p.2.1 - q.2.1)
  have hz := CReal.sq_nonneg (p.2.2 - q.2.2)
  exact ⟨by grind, by grind, by grind⟩

private theorem sq_lt_sq_bounds_loc {x r : CReal} (hr : (0 : CReal) < r) (h : x * x < r * r) :
    -r < x ∧ x < r := by
  constructor
  · apply Classical.byContradiction; intro hle
    have hnn : r ≤ -x := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hnn hr.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hnn (show (0 : CReal) ≤ -x by grind)
    grind
  · apply Classical.byContradiction; intro hge
    have hnn : r ≤ x := by grind
    have h1 := CReal.mul_le_mul_of_nonneg_left hnn hr.1
    have h2 := CReal.mul_le_mul_of_nonneg_right hnn (show (0 : CReal) ≤ x by grind)
    grind

private theorem ball_subset_regularize_loc {p : Pt3} {r : CReal} {S : Set3}
    (hr : (0 : CReal) < r) (hsub : ∀ q : Pt3, Ball p r q → S q) :
    ∀ q : Pt3, Ball p r q → Regularize S q := by
  intro q hq
  obtain ⟨δ, hδ, hBall⟩ := cReal_ball_sub_ball hr hq
  intro ε hε
  exact ⟨q, cReal_ball_self hε, ⟨δ, hδ, fun w hw => hsub w (hBall w hw)⟩⟩

private theorem hasBallOutside_sound {px py pz δ : Rat} {s : ConcreteSolid}
    (h : hasBallOutside px py pz δ s = true) :
    (0 : CReal) < CReal.ofRat δ ∧
    ∀ q : Pt3, Ball (CReal.ofRat px, CReal.ofRat py, CReal.ofRat pz) (CReal.ofRat δ) q →
      ¬ s.denote q := by
  cases s with
  | empty =>
    simp only [hasBallOutside, decide_eq_true_eq] at h
    exact ⟨(CReal.ofRat_lt_iff 0 δ).mpr h, fun _ _ hf => hf⟩
  | box x0 y0 z0 x1 y1 z1 =>
    simp only [hasBallOutside, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hδ, hsep⟩
    have hδR : (0 : CReal) < CReal.ofRat δ := (CReal.ofRat_lt_iff 0 δ).mpr hδ
    refine ⟨hδR, fun q hq hmem => ?_⟩
    have hxb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).1
    have hyb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).2.1
    have hzb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).2.2
    rcases hsep with (((((h1 | h1) | h1) | h1) | h1) | h1)
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1; rw [CReal.ofRat_add] at hR
      have := hmem.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1; rw [CReal.ofRat_add] at hR
      have := hmem.2.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1; rw [CReal.ofRat_add] at hR
      have := hmem.2.2.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1; rw [CReal.ofRat_add] at hR
      have := hmem.2.2.2.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1; rw [CReal.ofRat_add] at hR
      have := hmem.2.2.2.2.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1; rw [CReal.ofRat_add] at hR
      have := hmem.2.2.2.2.2; grind
  | cylZ cx cy r z0 z1 =>
    simp only [hasBallOutside, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hδ, hr⟩, hsep⟩
    have hδR : (0 : CReal) < CReal.ofRat δ := (CReal.ofRat_lt_iff 0 δ).mpr hδ
    have hrR : (0 : CReal) ≤ CReal.ofRat r := (CReal.ofRat_le_iff 0 r).mpr hr
    refine ⟨hδR, fun q hq hmem => ?_⟩
    have hxb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).1
    have hyb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).2.1
    have hzb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).2.2
    have hsqx : (0 : CReal) ≤ (q.1 - CReal.ofRat cx) * (q.1 - CReal.ofRat cx) := CReal.sq_nonneg _
    have hsqy : (0 : CReal) ≤ (q.2.1 - CReal.ofRat cy) * (q.2.1 - CReal.ofRat cy) :=
      CReal.sq_nonneg _
    rcases hsep with (((((h1 | h1) | h1) | h1) | h1) | h1)
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1
      rw [CReal.ofRat_add, CReal.ofRat_sub] at hR
      have hgt : CReal.ofRat r < q.1 - CReal.ofRat cx := by grind
      have hpos : (0 : CReal) < q.1 - CReal.ofRat cx := by grind
      have hmul := CReal.mul_lt_mul_of_pos_left hgt hpos
      have hmul2 := CReal.mul_le_mul_of_nonneg_right hgt.1 hrR
      have hcyl := hmem.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1
      rw [CReal.ofRat_add, CReal.ofRat_sub] at hR
      have hgt : CReal.ofRat r < CReal.ofRat cx - q.1 := by grind
      have hpos : (0 : CReal) < CReal.ofRat cx - q.1 := by grind
      have hmul := CReal.mul_lt_mul_of_pos_left hgt hpos
      have hmul2 := CReal.mul_le_mul_of_nonneg_right hgt.1 hrR
      have hcyl := hmem.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1
      rw [CReal.ofRat_add, CReal.ofRat_sub] at hR
      have hgt : CReal.ofRat r < q.2.1 - CReal.ofRat cy := by grind
      have hpos : (0 : CReal) < q.2.1 - CReal.ofRat cy := by grind
      have hmul := CReal.mul_lt_mul_of_pos_left hgt hpos
      have hmul2 := CReal.mul_le_mul_of_nonneg_right hgt.1 hrR
      have hcyl := hmem.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1
      rw [CReal.ofRat_add, CReal.ofRat_sub] at hR
      have hgt : CReal.ofRat r < CReal.ofRat cy - q.2.1 := by grind
      have hpos : (0 : CReal) < CReal.ofRat cy - q.2.1 := by grind
      have hmul := CReal.mul_lt_mul_of_pos_left hgt hpos
      have hmul2 := CReal.mul_le_mul_of_nonneg_right hgt.1 hrR
      have hcyl := hmem.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1; rw [CReal.ofRat_add] at hR
      have := hmem.2.1; grind
    · have hR := (CReal.ofRat_lt_iff _ _).mpr h1; rw [CReal.ofRat_add] at hR
      have := hmem.2.2; grind
  | csg _ _ _ => simp [hasBallOutside] at h
  | topFacePosZBox _ _ _ _ _ _ => simp [hasBallOutside] at h

private theorem hasBallInside_sound {px py pz δ : Rat} {s : ConcreteSolid}
    (h : hasBallInside px py pz δ s = true) :
    (0 : CReal) < CReal.ofRat δ ∧
    ∀ q : Pt3, Ball (CReal.ofRat px, CReal.ofRat py, CReal.ofRat pz) (CReal.ofRat δ) q →
      s.denote q := by
  induction s with
  | empty => simp [hasBallInside] at h
  | box x0 y0 z0 x1 y1 z1 =>
    simp only [hasBallInside, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hδ, hx0⟩, hx1⟩, hy0⟩, hy1⟩, hz0⟩, hz1⟩
    have hδR : (0 : CReal) < CReal.ofRat δ := (CReal.ofRat_lt_iff 0 δ).mpr hδ
    have hx0R := (CReal.ofRat_le_iff _ _).mpr hx0; rw [CReal.ofRat_add] at hx0R
    have hx1R := (CReal.ofRat_le_iff _ _).mpr hx1; rw [CReal.ofRat_add] at hx1R
    have hy0R := (CReal.ofRat_le_iff _ _).mpr hy0; rw [CReal.ofRat_add] at hy0R
    have hy1R := (CReal.ofRat_le_iff _ _).mpr hy1; rw [CReal.ofRat_add] at hy1R
    have hz0R := (CReal.ofRat_le_iff _ _).mpr hz0; rw [CReal.ofRat_add] at hz0R
    have hz1R := (CReal.ofRat_le_iff _ _).mpr hz1; rw [CReal.ofRat_add] at hz1R
    refine ⟨hδR, fun q hq => ?_⟩
    have hxb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).1
    have hyb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).2.1
    have hzb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hq).2.2
    exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  | cylZ _ _ _ _ _ => simp [hasBallInside] at h
  | topFacePosZBox _ _ _ _ _ _ => simp [hasBallInside] at h
  | csg op a b iha ihb =>
    cases op with
    | union =>
      simp only [hasBallInside, Bool.or_eq_true] at h
      rcases h with ha | hb
      · obtain ⟨hδR, hsub⟩ := iha ha
        exact ⟨hδR, ball_subset_regularize_loc hδR fun q hq => Or.inl (hsub q hq)⟩
      · obtain ⟨hδR, hsub⟩ := ihb hb
        exact ⟨hδR, ball_subset_regularize_loc hδR fun q hq => Or.inr (hsub q hq)⟩
    | inter =>
      simp only [hasBallInside, Bool.and_eq_true] at h
      obtain ⟨hδR, hsubA⟩ := iha h.1
      obtain ⟨_, hsubB⟩ := ihb h.2
      exact ⟨hδR, ball_subset_regularize_loc hδR fun q hq => ⟨hsubA q hq, hsubB q hq⟩⟩
    | diff =>
      simp only [hasBallInside, Bool.and_eq_true] at h
      obtain ⟨hδR, hsubA⟩ := iha h.1
      obtain ⟨_, hsubB⟩ := hasBallOutside_sound h.2
      exact ⟨hδR, ball_subset_regularize_loc hδR fun q hq => ⟨hsubA q hq, hsubB q hq⟩⟩

private theorem box_topFacePosZ_unique {x0 y0 z0 x1 y1 z1 : Rat}
    (hx : x0 < x1) (hy : y0 < y1) (hz : z0 < z1) :
    let B := BoxSet3Real (CReal.ofRat x0) (CReal.ofRat y0) (CReal.ofRat z0)
      (CReal.ofRat x1) (CReal.ofRat y1) (CReal.ofRat z1)
    let F0 := RegularizeIn (PlaneSet 0 0 1 (CReal.ofRat z1)) (Boundary B)
    TopFaceOf .posZ B F0 ∧ ∀ F' : Set3, TopFaceOf .posZ B F' → SetEq3 F' F0 := by
  intro B F0
  let mx : Rat := (x0 + x1) / 2
  let my : Rat := (y0 + y1) / 2
  let δ : Rat := if (x1 - x0) / 4 ≤ (y1 - y0) / 4 then (x1 - x0) / 4 else (y1 - y0) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; split <;> grind
  have hδR : (0 : CReal) < CReal.ofRat δ := (CReal.ofRat_lt_iff 0 δ).mpr hδ_pos
  have hmx_lo : x0 + δ ≤ mx := by dsimp only [mx, δ]; split <;> grind
  have hmx_hi : mx + δ ≤ x1 := by dsimp only [mx, δ]; split <;> grind
  have hmy_lo : y0 + δ ≤ my := by dsimp only [my, δ]; split <;> grind
  have hmy_hi : my + δ ≤ y1 := by dsimp only [my, δ]; split <;> grind
  have hmx_loR := (CReal.ofRat_le_iff _ _).mpr hmx_lo; rw [CReal.ofRat_add] at hmx_loR
  have hmx_hiR := (CReal.ofRat_le_iff _ _).mpr hmx_hi; rw [CReal.ofRat_add] at hmx_hiR
  have hmy_loR := (CReal.ofRat_le_iff _ _).mpr hmy_lo; rw [CReal.ofRat_add] at hmy_loR
  have hmy_hiR := (CReal.ofRat_le_iff _ _).mpr hmy_hi; rw [CReal.ofRat_add] at hmy_hiR
  have hzR : CReal.ofRat z0 < CReal.ofRat z1 := (CReal.ofRat_lt_iff _ _).mpr hz
  have hF0 : TopFaceOf .posZ B F0 := by
    refine ⟨CReal.ofRat z1, ?_, setEq3_refl F0, ?_⟩
    · intro p hp; unfold Dir3.proj Dir3.vec; have := hp.2.2.2.2.2; grind
    · refine ⟨(CReal.ofRat mx, CReal.ofRat my, CReal.ofRat z1),
        by unfold PlaneSet Dir3.vec; grind, CReal.ofRat δ, hδR, ?_⟩
      intro q hqball hUq
      have hqz : q.2.2 = CReal.ofRat z1 := by unfold PlaneSet Dir3.vec at hUq; grind
      have hxb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hqball).1
      have hyb := sq_lt_sq_bounds_loc hδR (ball_coord_bounds_loc hqball).2.1
      constructor
      · intro r hr
        exact ⟨q, cReal_ball_self hr, by grind, by grind, by grind, by grind, by grind, by grind⟩
      · intro r hr
        have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
        have hcan : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel (by grind)
        have hrr : (0 : CReal) < r * r := cReal_mul_pos hr hr
        have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) * (4 : CReal) = r * r := by
          rw [CReal.div_eq_mul_inv]
          calc
            r * (2 : CReal)⁻¹ * (r * (2 : CReal)⁻¹) * (4 : CReal)
                = (r * r) * (((2 : CReal) * (2 : CReal)⁻¹) * ((2 : CReal) * (2 : CReal)⁻¹)) := by
                  grind
            _ = r * r := by rw [hcan]; grind
        refine ⟨(q.1, q.2.1, CReal.ofRat z1 + r / (2 : CReal)), ?_, ?_⟩
        · unfold Ball distSq; rw [hqz]; grind
        · intro hmem; have := hmem.2.2.2.2.2; grind
  refine ⟨hF0, ?_⟩
  intro F' ⟨d', hle', hEq', ⟨q, hUq, r, hr, hsub⟩⟩
  have hd_ge : CReal.ofRat z1 ≤ d' := by
    have htop := hle' (CReal.ofRat mx, CReal.ofRat my, CReal.ofRat z1)
      ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
    unfold Dir3.proj Dir3.vec at htop; grind
  have hqz : q.2.2 = d' := by unfold PlaneSet Dir3.vec at hUq; grind
  have hbd : Boundary B q := hsub q (cReal_ball_self hr) hUq
  have hd_le : d' ≤ CReal.ofRat z1 := by
    apply Classical.byContradiction; intro hgt
    have hgap : (0 : CReal) < d' - CReal.ofRat z1 := by grind
    obtain ⟨w, hwball, hwmem⟩ := hbd.1 (d' - CReal.ofRat z1) hgap
    have hzb := (sq_lt_sq_bounds_loc hgap (ball_coord_bounds_loc hwball).2.2).2
    have hwz := hwmem.2.2.2.2.2
    grind
  have hdeq : d' = CReal.ofRat z1 := CReal.le_antisymm hd_le hd_ge
  rw [hdeq] at hEq'
  exact hEq'

public section

/-- **Non-Vacuity Witness (`[P1-2]`)**: `ratConstraintsOracle` satisfies the full `EvalOracle.Sound`
contract unconditionally (`0` sorry, `<= std3`)! -/
theorem ratConstraintsOracle_sound :
    ratConstraintsOracle.Sound ratRepR concreteSolidRep where
  ofRat_sound _ := rfl
  addR_sound h ha hb := by
    cases h; dsimp only [ratRepR] at ha hb ⊢; rw [ha, hb, CReal.ofRat_add]
  subR_sound h ha hb := by
    cases h; dsimp only [ratRepR] at ha hb ⊢; rw [ha, hb, CReal.ofRat_sub]
  mulR_sound h ha hb := by
    cases h; dsimp only [ratRepR] at ha hb ⊢; rw [ha, hb, CReal.ofRat_mul]
  negR_sound h ha := by
    cases h; dsimp only [ratRepR] at ha ⊢; rw [ha, CReal.ofRat_neg]
  sqrtR_sound h := by cases h
  ltR_sound h ha hb := by
    dsimp only [ratConstraintsOracle, ratRepR] at h ha hb
    rw [ha, hb]; exact (CReal.ofRat_lt_iff _ _).mpr (of_decide_eq_true h)
  leR_sound h ha hb := by
    dsimp only [ratConstraintsOracle, ratRepR] at h ha hb
    rw [ha, hb]; exact (CReal.ofRat_le_iff _ _).mpr (of_decide_eq_true h)
  mkEmptySolid_sound h := by cases h; rfl
  mkBox3_sound h hx0 hy0 hz0 hx1 hy1 hz1 _ _ _ := by
    cases h; dsimp only [ratRepR] at hx0 hy0 hz0 hx1 hy1 hz1
    dsimp only [concreteSolidRep, ConcreteSolid.denote]
    rw [hx0, hy0, hz0, hx1, hy1, hz1]
  mkCylZ_sound h hcx hcy hr hz0 hz1 _ _ := by
    cases h; dsimp only [ratRepR] at hcx hcy hr hz0 hz1
    dsimp only [concreteSolidRep, ConcreteSolid.denote]
    rw [hcx, hcy, hr, hz0, hz1]
  mkConeZ_sound h := by cases h
  mkSphere_sound h := by cases h
  mkExtrudePolyZ_sound h := by cases h
  evalCsg_sound h hA hB := by
    cases h; dsimp only [concreteSolidRep, ConcreteSolid.denote] at hA hB ⊢
    rw [hA, hB]
  hasNonEmptyInterior_sound {s S_sem} h hRep := by
    rw [← hRep]
    simp only [ratConstraintsOracle, concreteHasNonEmptyInterior, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨hδ, hsub⟩ := hasBallInside_sound h1
      exact ⟨(CReal.ofRat 5, CReal.ofRat 5, CReal.ofRat 5), CReal.ofRat 1, hδ, hsub⟩
    · obtain ⟨hδ, hsub⟩ := hasBallInside_sound h2
      exact ⟨(CReal.ofRat 30, CReal.ofRat 10, CReal.ofRat 3), CReal.ofRat 1, hδ, hsub⟩
  solveThePoint2D_sound {ecs csD ptV} h hRel := by
    cases ecs with
    | nil => cases h
    | cons e1 r1 =>
      cases e1 <;> try cases h
      cases r1 with
      | nil => cases h
      | cons e2 tail =>
        cases e2 <;> try cases h
        rename_i a1 b1 c1 a2 b2 c2
        unfold ratConstraintsOracle ratSolveThePoint2D extractLineEq? at h
        dsimp only at h
        cases hsol : lineLineSolRat a1 b1 c1 a2 b2 c2 with
        | none => simp [hsol] at h
        | some xy =>
          cases hfs : evalPred2DListToFilters? tail with
          | none => simp [hsol, hfs] at h
          | some fs =>
            rcases xy with ⟨x, y⟩
            simp only [hsol, hfs] at h
            cases hchk : checkQuadAllFilters fs ⟨x, 0, y, 0, 0⟩ with
            | false => simp [hchk] at h
            | true =>
              simp only [hchk, ite_true, EvalResult.ok.injEq] at h
              subst h
              obtain ⟨hholds, huniq⟩ := evalPred2D_lineLine_filters_sound hRel hsol hfs hchk
              exact ⟨(CReal.ofRat x, CReal.ofRat y), ⟨rfl, rfl⟩, hholds, huniq⟩
  solveForEachPoint2D_sound h := by cases h
  solveTheSystem_sound h := by cases h
  solveForEachSystem_sound h := by cases h
  findTheTouchLine_sound h := by cases h
  findTheTouchFace_sound h := by cases h
  findTopFace_sound {dir sA fV A} h hRep := by
    cases dir <;> cases sA <;> try cases h
    rename_i x0 y0 z0 x1 y1 z1
    simp only [ratConstraintsOracle] at h
    by_cases hbox : decide (x0 < x1) && decide (y0 < y1) && decide (z0 < z1)
    · simp only [hbox, ite_true, EvalResult.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox
      rcases hbox with ⟨⟨hx, hy⟩, hz⟩
      rw [← hRep]
      obtain ⟨htf, huniq⟩ := box_topFacePosZ_unique hx hy hz
      exact ⟨(ConcreteSolid.topFacePosZBox x0 y0 z0 x1 y1 z1).denote, rfl, htf, huniq⟩
    · simp only [hbox, Bool.false_eq_true, ite_false] at h; cases h

/-- Concrete kernel execution of `tightClearanceDemo` under `ratConstraintsOracle`. -/
theorem tightClearanceDemo_eval_ok :
    ∃ B : ConcreteSolid,
      eval ratConstraintsOracle (tightClearanceDemo (ValRep Rat ConcreteSolid)) = .ok B ∧
      ratConstraintsOracle.hasNonEmptyInterior B = true := by
  refine ⟨.csg .union (.box 0 0 0 10 10 10)
    (.box ((10 : Rat) + tightClearanceEps) 0 0 ((20 : Rat) + tightClearanceEps) 10 10), ?_, ?_⟩
  · have h1 : ((0 : Rat) < 10) := by grind
    have h2 : (10 : Rat) + tightClearanceEps < (20 : Rat) + tightClearanceEps := by
      unfold tightClearanceEps; grind
    simp only [tightClearanceDemo, eval, evalRealExpr, ratConstraintsOracle, EvalResult.bind,
      EvalResult.guard, h1, h2, decide_true, ite_true]
  · have h0 : (0 : Rat) < 1 := by grind
    have h1 : (0 : Rat) + 1 ≤ 5 := by grind
    have h2 : (5 : Rat) + 1 ≤ 10 := by grind
    simp only [ratConstraintsOracle, concreteHasNonEmptyInterior, hasBallInside, h0, h1, h2,
      decide_true, Bool.and_self, Bool.true_or]

/-- End-to-end kernel-verified `wp` certification of `tightClearanceDemo` via `eval_closed_sound`
+ `ratConstraintsOracle_sound`. -/
theorem tightClearanceDemo_eval_sound_wp :
    Query.Ref.wp (tightClearanceDemo GTy.denote) (fun S => ∃ x : Pt3, Interior S x) := by
  obtain ⟨B, hEv, hInt⟩ := tightClearanceDemo_eval_ok
  exact wp_mono _ (fun _ hRep => ratConstraintsOracle_sound.hasNonEmptyInterior_sound hInt hRep)
    (eval_closed_sound ratConstraintsOracle_sound tightClearanceDemo tightClearanceDemo_wf hEv)

/-- Concrete kernel execution of `bracketParamProg` at exact midpoint sample `p = 10`. -/
theorem bracketParamProg_10_eval_ok :
    ∃ B : ConcreteSolid,
      eval ratConstraintsOracle
        (bracketParamProg (ValRep Rat ConcreteSolid) (ratConstraintsOracle.ofRat 10)) = .ok B ∧
      ratConstraintsOracle.hasNonEmptyInterior B = true := by
  refine ⟨.csg .diff (.csg .union (.box 0 0 0 40 20 6) (.cylZ 30 10 6 6 12))
    (.cylZ 10 10 3 (-1) 13), ?_, ?_⟩
  · have hll : lineLineSolRat 1 0 (-10) 0 1 (-10) = some (10, 10) := by
      unfold lineLineSolRat
      have hd : (1 : Rat) * 1 - 0 * 0 ≠ 0 := by grind
      have hx : ((0 : Rat) * (-10) - 1 * (-10)) / ((1 : Rat) * 1 - 0 * 0) = 10 := by grind
      have hy : ((-10 : Rat) * 0 - (-10) * 1) / ((1 : Rat) * 1 - 0 * 0) = 10 := by grind
      simp only [hd, ite_false, hx, hy]
    have hchk1 : evalLineSgnQuadRat ⟨10, 0, 10, 0, 0⟩ 1 0 0 = 1 := by
      unfold evalLineSgnQuadRat quadSgnRat ratSgn
      have h1 : (1 : Rat) * 10 + 0 * 10 + 0 = 10 := by grind
      have h2 : ¬ ((10 : Rat) < 0) := by grind
      have h3 : (0 : Rat) < 10 := by grind
      simp only [h1, h2, h3, Rat.le_refl, true_or, ite_true, ite_false]
    have hchk2 : evalLineSgnQuadRat ⟨10, 0, 10, 0, 0⟩ 1 0 (-20) = -1 := by
      unfold evalLineSgnQuadRat quadSgnRat ratSgn
      have h1 : (1 : Rat) * 10 + 0 * 10 + (-20) = -10 := by grind
      have h2 : (-10 : Rat) < 0 := by grind
      simp only [h1, h2, Rat.le_refl, true_or, ite_true]
    have h040 : (0 : Rat) < 40 := by grind
    have h020 : (0 : Rat) < 20 := by grind
    have h06 : (0 : Rat) < 6 := by grind
    have h612 : (6 : Rat) < 12 := by grind
    have h03 : (0 : Rat) < 3 := by grind
    have hm113 : (-1 : Rat) < 13 := by grind
    simp only [bracketParamProg, bracketHoleConstraints, eval, evalPred2DList, evalPred2D,
      evalRealExpr, ratConstraintsOracle, ratSolveThePoint2D, extractLineEq?,
      evalPred2DListToFilters?, evalPred2DToFilter?, EvalResult.bind, EvalResult.guard, hll,
      checkQuadAllFilters, RatLinearFilter.checkQuad, hchk1, hchk2, h040, h020, h06, h612, h03,
      hm113, List.all_cons, List.all_nil, decide_true, ite_true, Bool.and_self]
  · have h01 : (0 : Rat) < 1 := by grind
    have h03 : (0 : Rat) ≤ 3 := by grind
    have hx0 : (0 : Rat) + 1 ≤ 30 := by grind
    have hx1 : (30 : Rat) + 1 ≤ 40 := by grind
    have hy0 : (0 : Rat) + 1 ≤ 10 := by grind
    have hy1 : (10 : Rat) + 1 ≤ 20 := by grind
    have hz0 : (0 : Rat) + 1 ≤ 3 := by grind
    have hz1 : (3 : Rat) + 1 ≤ 6 := by grind
    have hout : (3 : Rat) + 1 < 30 - 10 := by grind
    simp only [ratConstraintsOracle, concreteHasNonEmptyInterior, hasBallInside, hasBallOutside,
      h01, h03, hx0, hx1, hy0, hy1, hz0, hz1, hout, decide_true, Bool.and_self, Bool.true_or,
      Bool.or_true]

/-- **Concrete End-to-End Bracket `#validRange` Theorem**: combines `ratConstraintsOracle_sound`,
`bracketParamProg_10_eval_ok`, and `bracket_eval_validRange_open_0_20` to certify `ValidAt` across
every real parameter `p ∈ (0, 20)` from a single kernel-checked concrete evaluation! -/
theorem bracket_eval_validRange_open_0_20_concrete :
    ∀ p : CReal, (0 : CReal) < p → p < CReal.ofRat 20 →
      ValidAt (bracketParamProg GTy.denote) p := by
  obtain ⟨B, hEv, hInt⟩ := bracketParamProg_10_eval_ok
  exact bracket_eval_validRange_open_0_20 ratConstraintsOracle_sound hEv hInt

end

/-! ## 3. `PolySystemRel` Preservation Through `Decompose.decomposeSystem` (`[P1-3]`) -/

@[expose] public section

/-- Option lifting of a binary relation. -/
def OptionRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-- Structural PHOAS equivalence on `LinearSubst V k`. -/
def LinearSubstRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) {k : Nat}
    (s1 : LinearSubst V1 k) (s2 : LinearSubst V2 k) : Prop :=
  s1.var = s2.var ∧ PolyExprRel Rel s1.rhs s2.rhs

/-- Structural PHOAS equivalence on `DecompBlock V k`. -/
def DecompBlockRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) {k : Nat}
    (b1 : DecompBlock V1 k) (b2 : DecompBlock V2 k) : Prop :=
  b1.vars = b2.vars ∧ ListRel (PolyExprRel Rel) b1.eqs b2.eqs

end

/-! ### Private `ListRel` & `Decompose` Structural Preservation Helpers -/

private theorem listRel_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem listRel_isEmpty {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : xs.isEmpty = ys.isEmpty := by
  cases h <;> rfl

private theorem listRel_append {α β : Type} {R : α → β → Prop} {xs1 xs2 : List α}
    {ys1 ys2 : List β} (h1 : ListRel R xs1 ys1) (h2 : ListRel R xs2 ys2) :
    ListRel R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons hx _ ih => exact .cons hx ih

private theorem listRel_reverse {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : ListRel R xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih =>
    simp only [List.reverse_cons]
    exact listRel_append ih (.cons hx .nil)

private theorem listRel_map {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop}
    {f : α → γ} {g : β → δ} (hfg : ∀ a b, R1 a b → R2 (f a) (g b))
    {xs : List α} {ys : List β} (h : ListRel R1 xs ys) :
    ListRel R2 (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (hfg _ _ hx) ih

private theorem listRel_flatMap {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop}
    {f : α → List γ} {g : β → List δ} (hfg : ∀ a b, R1 a b → ListRel R2 (f a) (g b))
    {xs : List α} {ys : List β} (h : ListRel R1 xs ys) :
    ListRel R2 (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih =>
    simp only [List.flatMap_cons]
    exact listRel_append (hfg _ _ hx) ih

private theorem listRel_getD {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    {d1 : α} {d2 : β} (h : ListRel R xs ys) (hd : R d1 d2) :
    ∀ i : Nat, R (xs.getD i d1) (ys.getD i d2) := by
  induction h with
  | nil => intro _; exact hd
  | cons hx _ ih =>
    intro i
    cases i with
    | zero => exact hx
    | succ j => exact ih j

private theorem listRel_refl_map {α β γ : Type} {R : β → γ → Prop}
    {f : α → β} {g : α → γ} (hfg : ∀ a, R (f a) (g a)) (xs : List α) :
    ListRel R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih => exact .cons (hfg x) ih

public section

/-- `extractConstRat` depends only on rational-arithmetic structure, so `RealExprRel` preserves it
identically. -/
theorem realExprRel_extractConstRat {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {e1 : RealExpr V1} {e2 : RealExpr V2}
    (h : RealExprRel Rel e1 e2) :
    extractConstRat e1 = extractConstRat e2 := by
  induction h with
  | rat q => rfl
  | var _ => rfl
  | fst _ => rfl
  | snd _ => rfl
  | add _ _ iha ihb => simp only [extractConstRat, iha, ihb]
  | sub _ _ iha ihb => simp only [extractConstRat, iha, ihb]
  | mul _ _ iha ihb => simp only [extractConstRat, iha, ihb]
  | neg _ iha => simp only [extractConstRat, iha]
  | sqrt _ _ => rfl

end

private theorem polyExprRel_polyRat {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} (q : Rat) :
    PolyExprRel Rel (polyRat (V := V1) (k := k) q) (polyRat (V := V2) (k := k) q) :=
  .cons ⟨.rat q, rfl⟩ .nil

private theorem polyExprRel_polyVar {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} (i : Fin k) :
    PolyExprRel Rel (polyVar (V := V1) i) (polyVar (V := V2) i) :=
  .cons ⟨.rat 1, rfl⟩ .nil

private theorem polyExprRel_polyNeg {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {p1 : PolyExpr V1 k} {p2 : PolyExpr V2 k} (h : PolyExprRel Rel p1 p2) :
    PolyExprRel Rel (polyNeg p1) (polyNeg p2) :=
  listRel_map (fun _ _ ht => ⟨.neg ht.1, ht.2⟩) h

private theorem polyExprRel_polyScale {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {c1 : RealExpr V1} {c2 : RealExpr V2} {p1 : PolyExpr V1 k} {p2 : PolyExpr V2 k}
    (hc : RealExprRel Rel c1 c2) (hp : PolyExprRel Rel p1 p2) :
    PolyExprRel Rel (polyScale c1 p1) (polyScale c2 p2) :=
  listRel_map (fun _ _ ht => ⟨.mul hc ht.1, ht.2⟩) hp

private theorem polyExprRel_polySub {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {p1 q1 : PolyExpr V1 k} {p2 q2 : PolyExpr V2 k}
    (hp : PolyExprRel Rel p1 p2) (hq : PolyExprRel Rel q1 q2) :
    PolyExprRel Rel (polySub p1 q1) (polySub p2 q2) :=
  listRel_append hp (polyExprRel_polyNeg hq)

private theorem polyExprRel_polyMul {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {p1 q1 : PolyExpr V1 k} {p2 q2 : PolyExpr V2 k}
    (hp : PolyExprRel Rel p1 p2) (hq : PolyExprRel Rel q1 q2) :
    PolyExprRel Rel (polyMul p1 q1) (polyMul p2 q2) :=
  listRel_flatMap
    (fun _ _ ht1 => listRel_map (fun _ _ ht2 => ⟨.mul ht1.1 ht2.1, by rw [ht1.2, ht2.2]⟩) hq) hp

private theorem polyExprRel_polyPow {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {p1 : PolyExpr V1 k} {p2 : PolyExpr V2 k} (hp : PolyExprRel Rel p1 p2) :
    ∀ n : Nat, PolyExprRel Rel (polyPow p1 n) (polyPow p2 n)
  | 0 => polyExprRel_polyRat 1
  | n + 1 => polyExprRel_polyMul hp (polyExprRel_polyPow hp n)

private theorem polyExprRel_polyVars_foldl {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {p1 : PolyExpr V1 k} {p2 : PolyExpr V2 k} (h : PolyExprRel Rel p1 p2) :
    ∀ acc : List (Fin k),
      p1.foldl (fun a t => expsVars t.exps a) acc =
      p2.foldl (fun a t => expsVars t.exps a) acc := by
  induction h with
  | nil => intro _; rfl
  | cons ht _ ih =>
    intro acc
    simp only [List.foldl_cons, ht.2]
    exact ih _

private theorem polyExprRel_polyVars {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {p1 : PolyExpr V1 k} {p2 : PolyExpr V2 k} (h : PolyExprRel Rel p1 p2) :
    polyVars p1 = polyVars p2 :=
  polyExprRel_polyVars_foldl h []

private theorem polyExprRel_termSubst {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} (j : Fin k)
    {t1 : PolyTerm V1 k} {t2 : PolyTerm V2 k}
    {rhs1 : PolyExpr V1 k} {rhs2 : PolyExpr V2 k}
    (ht : PolyTermRel Rel t1 t2) (hrhs : PolyExprRel Rel rhs1 rhs2) :
    PolyExprRel Rel (termSubst t1 j rhs1) (termSubst t2 j rhs2) := by
  unfold termSubst
  dsimp only
  rw [ht.2]
  have hbase : PolyExprRel Rel
      ([⟨t1.coeff, removeVarExps j t2.exps⟩] : PolyExpr V1 k)
      ([⟨t2.coeff, removeVarExps j t2.exps⟩] : PolyExpr V2 k) :=
    .cons ⟨ht.1, rfl⟩ .nil
  by_cases he : (expInList j t2.exps == 0) = true
  · simp only [he, ite_true]; exact hbase
  · simp only [he]; exact polyExprRel_polyMul hbase (polyExprRel_polyPow hrhs _)

private theorem polyExprRel_polySubst {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} (j : Fin k)
    {p1 : PolyExpr V1 k} {p2 : PolyExpr V2 k}
    {rhs1 : PolyExpr V1 k} {rhs2 : PolyExpr V2 k}
    (hp : PolyExprRel Rel p1 p2) (hrhs : PolyExprRel Rel rhs1 rhs2) :
    PolyExprRel Rel (polySubst p1 j rhs1) (polySubst p2 j rhs2) :=
  listRel_flatMap (fun _ _ ht => polyExprRel_termSubst j ht hrhs) hp

private theorem semiAlgIneqRel_ineqSubst {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} (j : Fin k)
    {iq1 : SemiAlgIneq V1 k} {iq2 : SemiAlgIneq V2 k}
    {rhs1 : PolyExpr V1 k} {rhs2 : PolyExpr V2 k}
    (hiq : SemiAlgIneqRel Rel iq1 iq2) (hrhs : PolyExprRel Rel rhs1 rhs2) :
    SemiAlgIneqRel Rel (ineqSubst iq1 j rhs1) (ineqSubst iq2 j rhs2) :=
  ⟨polyExprRel_polySubst j hiq.1 hrhs, hiq.2⟩

private theorem splitLinearInVarAux_rel {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} (j : Fin k)
    {p1 : PolyExpr V1 k} {p2 : PolyExpr V2 k} (hp : PolyExprRel Rel p1 p2) :
    ∀ (qAcc : Rat) {r1 : PolyExpr V1 k} {r2 : PolyExpr V2 k},
      PolyExprRel Rel r1 r2 →
      OptionRel (fun a b => a.1 = b.1 ∧ PolyExprRel Rel a.2 b.2)
        (splitLinearInVarAux j p1 qAcc r1) (splitLinearInVarAux j p2 qAcc r2) := by
  induction hp with
  | nil =>
    intro qAcc r1 r2 hr
    exact ⟨rfl, listRel_reverse hr⟩
  | @cons t1 t2 _ _ ht _ ih =>
    intro qAcc r1 r2 hr
    unfold splitLinearInVarAux
    dsimp only
    rw [ht.2]
    by_cases h0 : (expInList j t2.exps == 0) = true
    · simp only [h0, ite_true]
      exact ih qAcc (.cons ⟨ht.1, rfl⟩ hr)
    · simp only [h0]
      by_cases h1 : ((expInList j t2.exps == 1) && expsAllZero (removeVarExps j t2.exps)) = true
      · simp only [h1, ite_true]
        rw [realExprRel_extractConstRat ht.1]
        cases extractConstRat t2.coeff with
        | some c => exact ih (qAcc + c) hr
        | none => trivial
      · simp only [h1]; trivial

private theorem splitLinearInVar_rel {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} (j : Fin k)
    {p1 : PolyExpr V1 k} {p2 : PolyExpr V2 k} (hp : PolyExprRel Rel p1 p2) :
    OptionRel (fun a b => a.1 = b.1 ∧ PolyExprRel Rel a.2 b.2)
      (splitLinearInVar j p1) (splitLinearInVar j p2) := by
  unfold splitLinearInVar
  have h := splitLinearInVarAux_rel j hp 0 .nil
  cases h1 : splitLinearInVarAux j p1 0 [] with
  | none =>
    cases h2 : splitLinearInVarAux j p2 0 [] with
    | none => trivial
    | some _ => rw [h1, h2] at h; exact False.elim h
  | some qr1 =>
    cases h2 : splitLinearInVarAux j p2 0 [] with
    | none => rw [h1, h2] at h; exact False.elim h
    | some qr2 =>
      rw [h1, h2] at h
      rcases qr1 with ⟨q1, r1⟩
      rcases qr2 with ⟨q2, r2⟩
      rcases h with ⟨hq, hr⟩
      dsimp only at hq hr
      subst hq
      by_cases hz : (q1 == 0) = true
      · simp only [hz, ite_true]; trivial
      · simp only [hz]; exact ⟨rfl, hr⟩

private theorem makeLinearRhs_rel {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} (q : Rat)
    {r1 : PolyExpr V1 k} {r2 : PolyExpr V2 k} (hr : PolyExprRel Rel r1 r2) :
    PolyExprRel Rel (makeLinearRhs q r1) (makeLinearRhs q r2) := by
  unfold makeLinearRhs
  rw [listRel_isEmpty hr]
  split
  · exact polyExprRel_polyRat 0
  · exact polyExprRel_polyScale (.rat _) hr

private theorem extractLinearVarAux_rel {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {eq1 : PolyExpr V1 k} {eq2 : PolyExpr V2 k} (heq : PolyExprRel Rel eq1 eq2) :
    ∀ js : List (Fin k),
      OptionRel (fun a b => a.1 = b.1 ∧ PolyExprRel Rel a.2 b.2)
        (extractLinearVarAux eq1 js) (extractLinearVarAux eq2 js)
  | [] => trivial
  | j :: js => by
    unfold extractLinearVarAux
    have hs := splitLinearInVar_rel j heq
    cases h1 : splitLinearInVar j eq1 with
    | none =>
      cases h2 : splitLinearInVar j eq2 with
      | none => exact extractLinearVarAux_rel heq js
      | some _ => rw [h1, h2] at hs; exact False.elim hs
    | some qr1 =>
      cases h2 : splitLinearInVar j eq2 with
      | none => rw [h1, h2] at hs; exact False.elim hs
      | some qr2 =>
        rw [h1, h2] at hs
        rcases qr1 with ⟨q1, r1⟩
        rcases qr2 with ⟨q2, r2⟩
        rcases hs with ⟨hq, hr⟩
        dsimp only at hq hr
        subst hq
        exact ⟨rfl, makeLinearRhs_rel q1 hr⟩

private theorem findLinearEqAux_rel {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {eqs1 : List (PolyExpr V1 k)} {eqs2 : List (PolyExpr V2 k)}
    (heqs : ListRel (PolyExprRel Rel) eqs1 eqs2) :
    ∀ {seen1 : List (PolyExpr V1 k)} {seen2 : List (PolyExpr V2 k)},
      ListRel (PolyExprRel Rel) seen1 seen2 →
      OptionRel (fun a b => LinearSubstRel Rel a.1 b.1 ∧ ListRel (PolyExprRel Rel) a.2 b.2)
        (findLinearEqAux eqs1 seen1) (findLinearEqAux eqs2 seen2) := by
  induction heqs with
  | nil => intro _ _ _; trivial
  | cons he hrest ih =>
    intro seen1 seen2 hseen
    unfold findLinearEqAux
    have hx := extractLinearVarAux_rel he (allFins k)
    change OptionRel _ (extractLinearVar _) (extractLinearVar _) at hx
    cases h1 : extractLinearVar _ <;> cases h2 : extractLinearVar _ <;> rw [h1, h2] at hx
    · exact ih (.cons he hseen)
    · exact False.elim hx
    · exact False.elim hx
    · rcases hx with ⟨hj, hrhs⟩
      exact ⟨⟨hj, hrhs⟩, listRel_append (listRel_reverse hseen) hrest⟩

private theorem elimLinearStep_rel {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {eqs1 : List (PolyExpr V1 k)} {eqs2 : List (PolyExpr V2 k)}
    {iqs1 : List (SemiAlgIneq V1 k)} {iqs2 : List (SemiAlgIneq V2 k)}
    (heqs : ListRel (PolyExprRel Rel) eqs1 eqs2)
    (hiqs : ListRel (SemiAlgIneqRel Rel) iqs1 iqs2) :
    OptionRel
      (fun a b => LinearSubstRel Rel a.1 b.1 ∧
        ListRel (PolyExprRel Rel) a.2.1 b.2.1 ∧
        ListRel (SemiAlgIneqRel Rel) a.2.2 b.2.2)
      (elimLinearStep eqs1 iqs1) (elimLinearStep eqs2 iqs2) := by
  unfold elimLinearStep
  have hf := findLinearEqAux_rel heqs .nil
  cases h1 : findLinearEqAux eqs1 [] <;> cases h2 : findLinearEqAux eqs2 [] <;> rw [h1, h2] at hf
  · trivial
  · exact False.elim hf
  · exact False.elim hf
  · rcases hf with ⟨⟨hj, hrhs⟩, hrest⟩
    refine ⟨⟨hj, hrhs⟩, ?_, ?_⟩
    · exact listRel_map (fun _ _ he => by rw [hj]; exact polyExprRel_polySubst _ he hrhs) hrest
    · exact listRel_map (fun _ _ hi => by rw [hj]; exact semiAlgIneqRel_ineqSubst _ hi hrhs) hiqs

private theorem elimLinearLoop_rel {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat} :
    ∀ (fuel : Nat)
      {acc1 : List (LinearSubst V1 k)} {acc2 : List (LinearSubst V2 k)}
      {eqs1 : List (PolyExpr V1 k)} {eqs2 : List (PolyExpr V2 k)}
      {iqs1 : List (SemiAlgIneq V1 k)} {iqs2 : List (SemiAlgIneq V2 k)},
      ListRel (LinearSubstRel Rel) acc1 acc2 →
      ListRel (PolyExprRel Rel) eqs1 eqs2 →
      ListRel (SemiAlgIneqRel Rel) iqs1 iqs2 →
      let r1 := elimLinearLoop fuel acc1 eqs1 iqs1
      let r2 := elimLinearLoop fuel acc2 eqs2 iqs2
      ListRel (LinearSubstRel Rel) r1.1 r2.1 ∧
      ListRel (PolyExprRel Rel) r1.2.1 r2.2.1 ∧
      ListRel (SemiAlgIneqRel Rel) r1.2.2 r2.2.2
  | 0, _, _, _, _, _, _, hacc, heqs, hiqs => ⟨listRel_reverse hacc, heqs, hiqs⟩
  | fuel + 1, acc1, acc2, eqs1, eqs2, iqs1, iqs2, hacc, heqs, hiqs => by
    dsimp only [elimLinearLoop]
    have hs := elimLinearStep_rel heqs hiqs
    cases h1 : elimLinearStep eqs1 iqs1 <;> cases h2 : elimLinearStep eqs2 iqs2 <;>
      rw [h1, h2] at hs
    · exact ⟨listRel_reverse hacc, heqs, hiqs⟩
    · exact False.elim hs
    · exact False.elim hs
    · rcases hs with ⟨hsub, heqs', hiqs'⟩
      exact elimLinearLoop_rel fuel (.cons hsub hacc) heqs' hiqs'

private theorem eqsActiveVars_foldl_eq {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {eqs1 : List (PolyExpr V1 k)} {eqs2 : List (PolyExpr V2 k)}
    (h : ListRel (PolyExprRel Rel) eqs1 eqs2) :
    ∀ acc : List (Fin k),
      eqs1.foldl (fun a eq => (polyVars eq).foldl (fun b v => finListAddUnique v b) a) acc =
      eqs2.foldl (fun a eq => (polyVars eq).foldl (fun b v => finListAddUnique v b) a) acc := by
  induction h with
  | nil => intro _; rfl
  | cons he _ ih =>
    intro acc
    simp only [List.foldl_cons, polyExprRel_polyVars he]
    exact ih _

private theorem eqsActiveVars_eq {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {eqs1 : List (PolyExpr V1 k)} {eqs2 : List (PolyExpr V2 k)}
    (h : ListRel (PolyExprRel Rel) eqs1 eqs2) :
    eqsActiveVars eqs1 = eqsActiveVars eqs2 :=
  eqsActiveVars_foldl_eq h []

private theorem buildEqVarAdj_eq {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {eqs1 : List (PolyExpr V1 k)} {eqs2 : List (PolyExpr V2 k)}
    (h : ListRel (PolyExprRel Rel) eqs1 eqs2) (activeVars : List (Fin k)) :
    buildEqVarAdj eqs1 activeVars = buildEqVarAdj eqs2 activeVars := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    simp only [buildEqVarAdj, List.map_cons, polyExprRel_polyVars he] at ih ⊢
    exact congrArg _ ih

private theorem dmDecomposeEqs_rel {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {eqs1 : List (PolyExpr V1 k)} {eqs2 : List (PolyExpr V2 k)}
    (h : ListRel (PolyExprRel Rel) eqs1 eqs2) :
    ListRel (DecompBlockRel Rel) (dmDecomposeEqs eqs1) (dmDecomposeEqs eqs2) := by
  unfold dmDecomposeEqs
  dsimp only
  rw [listRel_length h, eqsActiveVars_eq h, buildEqVarAdj_eq h]
  by_cases hm : (eqs2.length == 0) = true
  · simp only [hm, ite_true]; exact .nil
  · simp only [hm]
    apply listRel_refl_map
    intro idxs
    have hblk : ListRel (PolyExprRel Rel)
        (idxs.map fun i => eqs1.getD i polyZero)
        (idxs.map fun i => eqs2.getD i polyZero) :=
      listRel_refl_map (fun i => listRel_getD h .nil i) idxs
    exact ⟨eqsActiveVars_eq hblk, hblk⟩

public section

/-- **`PolySystemRel` Preservation Through `decomposeSystem` (`[P1-3]`)**:
any PHOAS relational equivalence `PolySystemRel Rel sys1 sys2` is preserved automatically through
constant-coefficient linear elimination, Dulmage-Mendelsohn SCC decomposition, and system
reconstruction (`(decomposeSystem _).reconstructSys`). -/
theorem polySystemRel_decompose_reconstructSys {V1 V2 : GTy → Type}
    {Rel : (t : GTy) → V1 t → V2 t → Prop} {k : Nat}
    {sys1 : PolySystem V1 k} {sys2 : PolySystem V2 k}
    (hSys : PolySystemRel Rel sys1 sys2) :
    PolySystemRel Rel (decomposeSystem sys1).reconstructSys
      (decomposeSystem sys2).reconstructSys := by
  have hFuel : min k sys1.eqs.length = min k sys2.eqs.length := by
    rw [listRel_length hSys.1]
  have hElim :
      let e1 := elimLinear sys1
      let e2 := elimLinear sys2
      ListRel (LinearSubstRel Rel) e1.1 e2.1 ∧
      ListRel (PolyExprRel Rel) e1.2.1 e2.2.1 ∧
      ListRel (SemiAlgIneqRel Rel) e1.2.2 e2.2.2 := by
    unfold elimLinear
    rw [hFuel]
    exact elimLinearLoop_rel (min k sys2.eqs.length) .nil hSys.1 hSys.2
  rcases hElim with ⟨hSubsts, hRemEqs, hRemIneqs⟩
  have hBlocks := dmDecomposeEqs_rel hRemEqs
  unfold DecompPlan.reconstructSys DecompPlan.allBlockEqs decomposeSystem
  dsimp only
  refine ⟨listRel_append ?_ ?_, hRemIneqs⟩
  · exact listRel_map (fun _ _ hs => by
      rw [hs.1]; exact polyExprRel_polySub (polyExprRel_polyVar _) hs.2) hSubsts
  · exact listRel_flatMap (fun _ _ hb => hb.2) hBlocks

/-- **Tightened Decomposed `theSolve` Soundness (`[P1-3]`)**: takes ONLY `hSysRel` on the input
`PolySystem` (automatically deriving `PolySystemRel` on `(decomposeSystem _).reconstructSys`). -/
theorem eval_theSolve_decompose_sound_of_rel {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS) {k : Nat} {b : GTy}
    {sysV : PolySystem (ValRep R S) k} {sysD : PolySystem GTy.denote k}
    {kV : ValRep R S (gVecR k) → GExpr (ValRep R S) b}
    {kD : (gVecR k).denote → GExpr GTy.denote b}
    (hSysRel : PolySystemRel (Represents RepR RepS) sysV sysD)
    (hK : ∀ xsV xsD, Represents RepR RepS (gVecR k) xsV xsD →
      GExprRel (Represents RepR RepS) (kV xsV) (kD xsD))
    {v : ValRep R S b}
    (hEval : eval O (.theSolve (decomposeSystem sysV).reconstructSys kV) = .ok v) :
    Query.Ref.wp (.theSolve sysD kD) (Represents RepR RepS b v) :=
  eval_theSolve_decompose_sound hO (polySystemRel_decompose_reconstructSys hSysRel) hK hEval

/-- **Tightened Decomposed `forEachSolve` Soundness (`[P1-3]`)**: takes ONLY `hSysRel` on the
input `PolySystem`. -/
theorem eval_forEachSolve_decompose_sound_of_rel {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS) {k : Nat}
    {sysV : PolySystem (ValRep R S) k} {sysD : PolySystem GTy.denote k}
    {bodyV : ValRep R S (gVecR k) → GExpr (ValRep R S) .set}
    {bodyD : (gVecR k).denote → GExpr GTy.denote .set}
    (hSysRel : PolySystemRel (Represents RepR RepS) sysV sysD)
    (hBody : ∀ xsV xsD, Represents RepR RepS (gVecR k) xsV xsD →
      GExprRel (Represents RepR RepS) (bodyV xsV) (bodyD xsD))
    {sOut : S}
    (hEval : eval O (.forEachSolve (decomposeSystem sysV).reconstructSys bodyV) = .ok sOut) :
    Query.Ref.wp (.forEachSolve sysD bodyD) (RepS sOut) :=
  eval_forEachSolve_decompose_sound hO (polySystemRel_decompose_reconstructSys hSysRel) hBody hEval

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`100%` Public Theorems) -/

#assert_std3 evalPred2D_rel_holds_iff
#assert_std3 evalPred2DList_rel_allHolds_iff
#assert_std3 evalPred2D_lineLine_filters_sound
#assert_std3 evalPred2D_lineCircle_sound
#assert_std3 evalPred2D_circleLine_sound
#assert_std3 evalPred2D_circleCircle_sound
#assert_std3 ratConstraintsOracle_sound
#assert_std3 tightClearanceDemo_eval_ok
#assert_std3 tightClearanceDemo_eval_sound_wp
#assert_std3 bracketParamProg_10_eval_ok
#assert_std3 bracket_eval_validRange_open_0_20_concrete
#assert_std3 realExprRel_extractConstRat
#assert_std3 polySystemRel_decompose_reconstructSys
#assert_std3 eval_theSolve_decompose_sound_of_rel
#assert_std3 eval_forEachSolve_decompose_sound_of_rel

end

end LeanQbe.T.Examples.BRep.Query.Proofs
