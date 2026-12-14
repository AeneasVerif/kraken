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
public import LeanQbe.T.Examples.BRep.Query.Proofs.ValidRangeBridge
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
# Certified v0.2 PHOAS Geometry Evaluator Soundness (`BRep/Query/Proofs/EvalSound.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean, `100%` `#assert_std3`) end-to-end soundness
linking a purely computational v0.2 PHOAS evaluator `eval : EvalOracle R S →
GExpr (ValRep R S) t → EvalResult (ValRep R S t)` to:
* Pure point-set weakest-precondition semantics `wp` / `Wp` in `Query/Ref/Semantics.lean` (v0.2,
  covering all `25` `GExpr` constructors including `theSolve` and `forEachSolve` over `gVecR k`
  and `PolySystem`),
* Verified linear-elimination + Dulmage-Mendelsohn decomposition soundness in
  `Query/Proofs/DecomposeSound.lean` (`wp_theSolve_decompose_iff`, `wp_forEachSolve_decompose_iff`),
* Verified C0 exact 2D constraint & Sturm root-isolation kernels in
  `Query/Spec/ConstraintsSolve.lean` + `Query/Proofs/ConstraintsSolveMath.lean`
  (`lineLineSolRat`, `lineCircleSolRat`, `circleCircleSolRat`, `evalLineSgnQuadRat`), and
* Certified `#validRange` cell-wide lifting in `Query/Proofs/ValidRangeBridge.lean`.

## Sections
1. Concrete value representations (`ValRep`, `EvalResult`, `EvalPred2D`, `EvalPolySystem`)
   and semantic representation relation `Represents`.
2. Chlipala-style PHOAS relational well-formedness (`RealExprRel`, `Pred2DRel`, `PolySystemRel`,
   `GExprRel`, `ClosedGExprWf`, `ParamGExprWf`) requiring zero parametricity axioms.
3. Unified v0.2 exact backend oracle `EvalOracle R S` + `EvalOracle.Sound` (including
   `solveTheSystem` and `solveForEachSystem`).
4. Total structural evaluator `eval` across all `25` v0.2 `GExpr` constructors.
5. Master soundness theorems (`eval_sound`, `eval_sound_Wp`, `eval_closed_sound`,
   `eval_param_sound`, `eval_param_rat_validAt`, `eval_theSolve_decompose_sound`,
   `eval_forEachSolve_decompose_sound`).
6. `#validRange` cell-wide soundness corollaries (`eval_validRange_cell_{empty,left,mid,right}`).
7. Verified C0 `ConstraintsSolve` backend bridges (`lineLineSolRat`, `lineCircleSolRat`,
   `circleCircleSolRat`, `evalLineSgnQuadRat` halfspace/orientation filtering).
8. Canonical demo `Wf` proofs (all `4` v0.1 demos + v0.2 `theSolve` linear-2D demo) and
   end-to-end `bracket_eval_validRange_open_0_20` corollary.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Query.Spec

/-! ## 1. Value Representations (`ValRep`, `EvalResult`, `EvalPred2D`, `EvalPolySystem`) -/

@[expose] public section

/-- Total fail-closed evaluation result (`ok v` on certified success, `fail msg` on refusal). -/
inductive EvalResult (α : Type) where
  | ok (val : α)
  | fail (msg : String)
  deriving DecidableEq, Repr

/-- Monadic bind for `EvalResult` (keeps `eval` total and easy to invert in proofs). -/
def EvalResult.bind {α β : Type} : EvalResult α → (α → EvalResult β) → EvalResult β
  | .ok v, f => f v
  | .fail msg, _ => .fail msg

/-- Guard helper failing closed with `msg` when `cond = false`. -/
def EvalResult.guard (cond : Bool) (msg : String) : EvalResult PUnit :=
  if cond then .ok PUnit.unit else .fail msg

/-- Concrete computational variable representation for first-order `GTy`, parametric over
an exact scalar representation `R` (e.g. `Rat`, `Q(√d)`, `BqAlg`) and a B-Rep solid
representation `S`. -/
abbrev ValRep (R S : Type) : GTy → Type
  | .real => R
  | .unit => PUnit
  | .pair a b => ValRep R S a × ValRep R S b
  | .set => S

/-- Semantic representation relation linking concrete evaluated values `ValRep R S t` to
exact mathematical denotations `t.denote` (`CReal`, `PUnit`, `×`, `Set3`). -/
def Represents {R S : Type} (RepR : R → CReal → Prop) (RepS : S → Set3 → Prop) :
    (t : GTy) → ValRep R S t → t.denote → Prop
  | .real, r, x => RepR r x
  | .unit, _, _ => True
  | .pair a b, (v1, v2), (d1, d2) =>
    Represents RepR RepS a v1 d1 ∧ Represents RepR RepS b v2 d2
  | .set, b, set3 => RepS b set3

/-- Evaluated 2D point representation `R × R`. -/
abbrev EvalPt2 (R : Type) : Type := R × R

/-- Evaluated 3D point representation `R × R × R`. -/
abbrev EvalPt3 (R : Type) : Type := R × R × R

/-- Zero-Mathlib pairwise list relation (`List.Forall₂` equivalent). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Evaluated 2D algebraic predicate whose scalar subexpressions have been resolved to `R`. -/
inductive EvalPred2D (R : Type) : Type where
  | lineEq (a b c : R)
  | circleEq (cx cy r : R)
  | leftOf (p q : EvalPt2 R)
  | rightOf (p q : EvalPt2 R)
  | between (p q : EvalPt2 R)
  | sameSide (p q ref : EvalPt2 R)
  | halfspaceGt (a b c : R)
  | halfspaceGe (a b c : R)
  | halfspaceLt (a b c : R)
  | halfspaceLe (a b c : R)

/-- Semantic relation linking an evaluated `EvalPred2D R` to a `Pred2D GTy.denote`. -/
def EvalPred2D.Rel {R : Type} (RepR : R → CReal → Prop) :
    EvalPred2D R → Pred2D GTy.denote → Prop
  | .lineEq a b c, .lineEq aD bD cD =>
    (Pred2D.lineEq aD bD cD).WellDefined ∧
    RepR a aD.eval ∧ RepR b bD.eval ∧ RepR c cD.eval
  | .circleEq cx cy r, .circleEq cxD cyD rD =>
    (Pred2D.circleEq cxD cyD rD).WellDefined ∧
    RepR cx cxD.eval ∧ RepR cy cyD.eval ∧ RepR r rD.eval
  | .leftOf p q, .leftOf pD qD =>
    (Pred2D.leftOf pD qD).WellDefined ∧
    RepR p.1 pD.1.eval ∧ RepR p.2 pD.2.eval ∧
    RepR q.1 qD.1.eval ∧ RepR q.2 qD.2.eval
  | .rightOf p q, .rightOf pD qD =>
    (Pred2D.rightOf pD qD).WellDefined ∧
    RepR p.1 pD.1.eval ∧ RepR p.2 pD.2.eval ∧
    RepR q.1 qD.1.eval ∧ RepR q.2 qD.2.eval
  | .between p q, .between pD qD =>
    (Pred2D.between pD qD).WellDefined ∧
    RepR p.1 pD.1.eval ∧ RepR p.2 pD.2.eval ∧
    RepR q.1 qD.1.eval ∧ RepR q.2 qD.2.eval
  | .sameSide p q ref, .sameSide pD qD refD =>
    (Pred2D.sameSide pD qD refD).WellDefined ∧
    RepR p.1 pD.1.eval ∧ RepR p.2 pD.2.eval ∧
    RepR q.1 qD.1.eval ∧ RepR q.2 qD.2.eval ∧
    RepR ref.1 refD.1.eval ∧ RepR ref.2 refD.2.eval
  | .halfspaceGt a b c, .halfspaceGt aD bD cD =>
    (Pred2D.halfspaceGt aD bD cD).WellDefined ∧
    RepR a aD.eval ∧ RepR b bD.eval ∧ RepR c cD.eval
  | .halfspaceGe a b c, .halfspaceGe aD bD cD =>
    (Pred2D.halfspaceGe aD bD cD).WellDefined ∧
    RepR a aD.eval ∧ RepR b bD.eval ∧ RepR c cD.eval
  | .halfspaceLt a b c, .halfspaceLt aD bD cD =>
    (Pred2D.halfspaceLt aD bD cD).WellDefined ∧
    RepR a aD.eval ∧ RepR b bD.eval ∧ RepR c cD.eval
  | .halfspaceLe a b c, .halfspaceLe aD bD cD =>
    (Pred2D.halfspaceLe aD bD cD).WellDefined ∧
    RepR a aD.eval ∧ RepR b bD.eval ∧ RepR c cD.eval
  | _, _ => False

/-- Evaluated v0.2 polynomial term with resolved scalar coefficient `R`. -/
structure EvalPolyTerm (R : Type) (k : Nat) where
  coeff : R
  exps  : List (Fin k × Nat)

/-- Evaluated v0.2 multivariate polynomial expression over `k` unknowns. -/
abbrev EvalPolyExpr (R : Type) (k : Nat) : Type := List (EvalPolyTerm R k)

/-- Evaluated v0.2 semi-algebraic inequality over `k` unknowns. -/
structure EvalSemiAlgIneq (R : Type) (k : Nat) where
  poly : EvalPolyExpr R k
  kind : IneqKind

/-- Evaluated v0.2 general 0-D semi-algebraic polynomial system over `k` unknowns. -/
structure EvalPolySystem (R : Type) (k : Nat) where
  eqs   : List (EvalPolyExpr R k)
  ineqs : List (EvalSemiAlgIneq R k)

/-- Semantic relation linking `EvalPolyTerm R k` to `PolyTerm GTy.denote k`. -/
def EvalPolyTerm.Rel {R : Type} (RepR : R → CReal → Prop) {k : Nat}
    (et : EvalPolyTerm R k) (tD : PolyTerm GTy.denote k) : Prop :=
  tD.WellDefined ∧ RepR et.coeff tD.coeff.eval ∧ et.exps = tD.exps

/-- Semantic relation linking `EvalPolyExpr R k` to `PolyExpr GTy.denote k`. -/
def EvalPolyExpr.Rel {R : Type} (RepR : R → CReal → Prop) {k : Nat}
    (ep : EvalPolyExpr R k) (pD : PolyExpr GTy.denote k) : Prop :=
  ListRel (EvalPolyTerm.Rel RepR) ep pD

/-- Semantic relation linking `EvalSemiAlgIneq R k` to `SemiAlgIneq GTy.denote k`. -/
def EvalSemiAlgIneq.Rel {R : Type} (RepR : R → CReal → Prop) {k : Nat}
    (eiq : EvalSemiAlgIneq R k) (iqD : SemiAlgIneq GTy.denote k) : Prop :=
  EvalPolyExpr.Rel RepR eiq.poly iqD.poly ∧ eiq.kind = iqD.kind

/-- Semantic relation linking `EvalPolySystem R k` to `PolySystem GTy.denote k`. -/
def EvalPolySystem.Rel {R : Type} (RepR : R → CReal → Prop) {k : Nat}
    (esys : EvalPolySystem R k) (sysD : PolySystem GTy.denote k) : Prop :=
  ListRel (EvalPolyExpr.Rel RepR) esys.eqs sysD.eqs ∧
  ListRel (EvalSemiAlgIneq.Rel RepR) esys.ineqs sysD.ineqs

/-! ## 2. PHOAS Relational Well-Formedness (`RealExprRel`, `Pred2DRel`, `PolySystemRel`) -/

/-- Structural equivalence between `RealExpr V1` and `RealExpr V2` under a value relation `Rel`. -/
inductive RealExprRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) :
    RealExpr V1 → RealExpr V2 → Prop where
  | rat (q : Rat) : RealExprRel Rel (.rat q) (.rat q)
  | var {x1 : V1 .real} {x2 : V2 .real} : Rel .real x1 x2 → RealExprRel Rel (.var x1) (.var x2)
  | fst {b : GTy} {p1 : V1 (GTy.pair .real b)} {p2 : V2 (GTy.pair .real b)} :
      Rel (GTy.pair .real b) p1 p2 → RealExprRel Rel (.fst p1) (.fst p2)
  | snd {a : GTy} {p1 : V1 (GTy.pair a .real)} {p2 : V2 (GTy.pair a .real)} :
      Rel (GTy.pair a .real) p1 p2 → RealExprRel Rel (.snd p1) (.snd p2)
  | add {a1 a2 b1 b2} :
      RealExprRel Rel a1 a2 → RealExprRel Rel b1 b2 → RealExprRel Rel (.add a1 b1) (.add a2 b2)
  | sub {a1 a2 b1 b2} :
      RealExprRel Rel a1 a2 → RealExprRel Rel b1 b2 → RealExprRel Rel (.sub a1 b1) (.sub a2 b2)
  | mul {a1 a2 b1 b2} :
      RealExprRel Rel a1 a2 → RealExprRel Rel b1 b2 → RealExprRel Rel (.mul a1 b1) (.mul a2 b2)
  | neg {a1 a2} : RealExprRel Rel a1 a2 → RealExprRel Rel (.neg a1) (.neg a2)
  | sqrt {a1 a2} : RealExprRel Rel a1 a2 → RealExprRel Rel (.sqrt a1) (.sqrt a2)

/-- Structural equivalence for 2D point expressions. -/
def Pt2ExprRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop)
    (p1 : Pt2Expr V1) (p2 : Pt2Expr V2) : Prop :=
  RealExprRel Rel p1.1 p2.1 ∧ RealExprRel Rel p1.2 p2.2

/-- Structural equivalence for 2D algebraic predicates. -/
inductive Pred2DRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) :
    Pred2D V1 → Pred2D V2 → Prop where
  | lineEq {a1 a2 b1 b2 c1 c2} :
      RealExprRel Rel a1 a2 → RealExprRel Rel b1 b2 → RealExprRel Rel c1 c2 →
      Pred2DRel Rel (.lineEq a1 b1 c1) (.lineEq a2 b2 c2)
  | circleEq {cx1 cx2 cy1 cy2 r1 r2} :
      RealExprRel Rel cx1 cx2 → RealExprRel Rel cy1 cy2 → RealExprRel Rel r1 r2 →
      Pred2DRel Rel (.circleEq cx1 cy1 r1) (.circleEq cx2 cy2 r2)
  | leftOf {p1 p2 q1 q2} :
      Pt2ExprRel Rel p1 p2 → Pt2ExprRel Rel q1 q2 →
      Pred2DRel Rel (.leftOf p1 q1) (.leftOf p2 q2)
  | rightOf {p1 p2 q1 q2} :
      Pt2ExprRel Rel p1 p2 → Pt2ExprRel Rel q1 q2 →
      Pred2DRel Rel (.rightOf p1 q1) (.rightOf p2 q2)
  | between {p1 p2 q1 q2} :
      Pt2ExprRel Rel p1 p2 → Pt2ExprRel Rel q1 q2 →
      Pred2DRel Rel (.between p1 q1) (.between p2 q2)
  | sameSide {p1 p2 q1 q2 r1 r2} :
      Pt2ExprRel Rel p1 p2 → Pt2ExprRel Rel q1 q2 → Pt2ExprRel Rel r1 r2 →
      Pred2DRel Rel (.sameSide p1 q1 r1) (.sameSide p2 q2 r2)
  | halfspaceGt {a1 a2 b1 b2 c1 c2} :
      RealExprRel Rel a1 a2 → RealExprRel Rel b1 b2 → RealExprRel Rel c1 c2 →
      Pred2DRel Rel (.halfspaceGt a1 b1 c1) (.halfspaceGt a2 b2 c2)
  | halfspaceGe {a1 a2 b1 b2 c1 c2} :
      RealExprRel Rel a1 a2 → RealExprRel Rel b1 b2 → RealExprRel Rel c1 c2 →
      Pred2DRel Rel (.halfspaceGe a1 b1 c1) (.halfspaceGe a2 b2 c2)
  | halfspaceLt {a1 a2 b1 b2 c1 c2} :
      RealExprRel Rel a1 a2 → RealExprRel Rel b1 b2 → RealExprRel Rel c1 c2 →
      Pred2DRel Rel (.halfspaceLt a1 b1 c1) (.halfspaceLt a2 b2 c2)
  | halfspaceLe {a1 a2 b1 b2 c1 c2} :
      RealExprRel Rel a1 a2 → RealExprRel Rel b1 b2 → RealExprRel Rel c1 c2 →
      Pred2DRel Rel (.halfspaceLe a1 b1 c1) (.halfspaceLe a2 b2 c2)

/-- Structural PHOAS equivalence on `PolyTerm`, `PolyExpr`, `SemiAlgIneq`, and `PolySystem`. -/
def PolyTermRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) {k : Nat}
    (t1 : PolyTerm V1 k) (t2 : PolyTerm V2 k) : Prop :=
  RealExprRel Rel t1.coeff t2.coeff ∧ t1.exps = t2.exps

def PolyExprRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) {k : Nat}
    (p1 : PolyExpr V1 k) (p2 : PolyExpr V2 k) : Prop :=
  ListRel (PolyTermRel Rel) p1 p2

def SemiAlgIneqRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) {k : Nat}
    (iq1 : SemiAlgIneq V1 k) (iq2 : SemiAlgIneq V2 k) : Prop :=
  PolyExprRel Rel iq1.poly iq2.poly ∧ iq1.kind = iq2.kind

def PolySystemRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) {k : Nat}
    (s1 : PolySystem V1 k) (s2 : PolySystem V2 k) : Prop :=
  ListRel (PolyExprRel Rel) s1.eqs s2.eqs ∧
  ListRel (SemiAlgIneqRel Rel) s1.ineqs s2.ineqs

mutual
  /-- Chlipala-style PHOAS relational equivalence across ALL `25` v0.2 `GExpr` constructors.
  Eliminates any need for a parametricity axiom while staying 100% strictly positive. -/
  inductive GExprRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) :
      {t : GTy} → GExpr V1 t → GExpr V2 t → Prop where
    | var {t : GTy} {x1 : V1 t} {x2 : V2 t} :
        Rel t x1 x2 → GExprRel Rel (.var x1) (.var x2)
    | litRat (q : Rat) : GExprRel Rel (.litRat q) (.litRat q)
    | unitVal : GExprRel Rel .unitVal .unitVal
    | mkPair {a b : GTy} {e11 : GExpr V1 a} {e21 : GExpr V2 a}
        {f11 : GExpr V1 b} {f21 : GExpr V2 b} :
        GExprRel Rel e11 e21 → GExprRel Rel f11 f21 →
        GExprRel Rel (.mkPair e11 f11) (.mkPair e21 f21)
    | fst {a b : GTy} {e1 : GExpr V1 (GTy.pair a b)} {e2 : GExpr V2 (GTy.pair a b)} :
        GExprRel Rel e1 e2 → GExprRel Rel (.fst e1) (.fst e2)
    | snd {a b : GTy} {e1 : GExpr V1 (GTy.pair a b)} {e2 : GExpr V2 (GTy.pair a b)} :
        GExprRel Rel e1 e2 → GExprRel Rel (.snd e1) (.snd e2)
    | addR {a1 a2 b1 b2} :
        GExprRel Rel a1 a2 → GExprRel Rel b1 b2 → GExprRel Rel (.addR a1 b1) (.addR a2 b2)
    | subR {a1 a2 b1 b2} :
        GExprRel Rel a1 a2 → GExprRel Rel b1 b2 → GExprRel Rel (.subR a1 b1) (.subR a2 b2)
    | mulR {a1 a2 b1 b2} :
        GExprRel Rel a1 a2 → GExprRel Rel b1 b2 → GExprRel Rel (.mulR a1 b1) (.mulR a2 b2)
    | negR {a1 a2} : GExprRel Rel a1 a2 → GExprRel Rel (.negR a1) (.negR a2)
    | letIn {a b : GTy} {e1 : GExpr V1 a} {e2 : GExpr V2 a}
        {k1 : V1 a → GExpr V1 b} {k2 : V2 a → GExpr V2 b} :
        GExprRel Rel e1 e2 →
        (∀ v1 v2, Rel a v1 v2 → GExprRel Rel (k1 v1) (k2 v2)) →
        GExprRel Rel (.letIn e1 k1) (.letIn e2 k2)
    | box3 {x01 y01 z01 x11 y11 z11 x02 y02 z02 x12 y12 z12} :
        RealExprRel Rel x01 x02 → RealExprRel Rel y01 y02 → RealExprRel Rel z01 z02 →
        RealExprRel Rel x11 x12 → RealExprRel Rel y11 y12 → RealExprRel Rel z11 z12 →
        GExprRel Rel (.box3 x01 y01 z01 x11 y11 z11) (.box3 x02 y02 z02 x12 y12 z12)
    | cylZ {cx1 cy1 r1 z01 z11 cx2 cy2 r2 z02 z12} :
        RealExprRel Rel cx1 cx2 → RealExprRel Rel cy1 cy2 → RealExprRel Rel r1 r2 →
        RealExprRel Rel z01 z02 → RealExprRel Rel z11 z12 →
        GExprRel Rel (.cylZ cx1 cy1 r1 z01 z11) (.cylZ cx2 cy2 r2 z02 z12)
    | coneZ {cx1 cy1 r01 r11 z01 z11 cx2 cy2 r02 r12 z02 z12} :
        RealExprRel Rel cx1 cx2 → RealExprRel Rel cy1 cy2 →
        RealExprRel Rel r01 r02 → RealExprRel Rel r11 r12 →
        RealExprRel Rel z01 z02 → RealExprRel Rel z11 z12 →
        GExprRel Rel (.coneZ cx1 cy1 r01 r11 z01 z11) (.coneZ cx2 cy2 r02 r12 z02 z12)
    | sphere {cx1 cy1 cz1 r1 cx2 cy2 cz2 r2} :
        RealExprRel Rel cx1 cx2 → RealExprRel Rel cy1 cy2 →
        RealExprRel Rel cz1 cz2 → RealExprRel Rel r1 r2 →
        GExprRel Rel (.sphere cx1 cy1 cz1 r1) (.sphere cx2 cy2 cz2 r2)
    | extrudePolyZ {vs1 vs2 z01 z11 z02 z12} :
        ListRel (Pt2ExprRel Rel) vs1 vs2 →
        RealExprRel Rel z01 z02 → RealExprRel Rel z11 z12 →
        GExprRel Rel (.extrudePolyZ vs1 z01 z11) (.extrudePolyZ vs2 z02 z12)
    | csg {op : BoolOp} {a1 a2 b1 b2} :
        GExprRel Rel a1 a2 → GExprRel Rel b1 b2 →
        GExprRel Rel (.csg op a1 b1) (.csg op a2 b2)
    | unionAll {xs1 xs2} :
        GExprListRel Rel xs1 xs2 → GExprRel Rel (.unionAll xs1) (.unionAll xs2)
    | thePoint2D {b : GTy} {cs1 cs2} {k1 : V1 gPt2 → GExpr V1 b} {k2 : V2 gPt2 → GExpr V2 b} :
        ListRel (Pred2DRel Rel) cs1 cs2 →
        (∀ p1 p2, Rel gPt2 p1 p2 → GExprRel Rel (k1 p1) (k2 p2)) →
        GExprRel Rel (.thePoint2D cs1 k1) (.thePoint2D cs2 k2)
    | forEachPoint2D {cs1 cs2} {body1 : V1 gPt2 → GExpr V1 .set}
        {body2 : V2 gPt2 → GExpr V2 .set} :
        ListRel (Pred2DRel Rel) cs1 cs2 →
        (∀ p1 p2, Rel gPt2 p1 p2 → GExprRel Rel (body1 p1) (body2 p2)) →
        GExprRel Rel (.forEachPoint2D cs1 body1) (.forEachPoint2D cs2 body2)
    | theSolve {k : Nat} {b : GTy} {sys1 : PolySystem V1 k} {sys2 : PolySystem V2 k}
        {k1 : V1 (gVecR k) → GExpr V1 b} {k2 : V2 (gVecR k) → GExpr V2 b} :
        PolySystemRel Rel sys1 sys2 →
        (∀ xs1 xs2, Rel (gVecR k) xs1 xs2 → GExprRel Rel (k1 xs1) (k2 xs2)) →
        GExprRel Rel (.theSolve sys1 k1) (.theSolve sys2 k2)
    | forEachSolve {k : Nat} {sys1 : PolySystem V1 k} {sys2 : PolySystem V2 k}
        {body1 : V1 (gVecR k) → GExpr V1 .set} {body2 : V2 (gVecR k) → GExpr V2 .set} :
        PolySystemRel Rel sys1 sys2 →
        (∀ xs1 xs2, Rel (gVecR k) xs1 xs2 → GExprRel Rel (body1 xs1) (body2 xs2)) →
        GExprRel Rel (.forEachSolve sys1 body1) (.forEachSolve sys2 body2)
    | theTouchLine {c : GTy} {a1 a2 b1 b2}
        {k1 : V1 gLineSeg → GExpr V1 c} {k2 : V2 gLineSeg → GExpr V2 c} :
        GExprRel Rel a1 a2 → GExprRel Rel b1 b2 →
        (∀ seg1 seg2, Rel gLineSeg seg1 seg2 → GExprRel Rel (k1 seg1) (k2 seg2)) →
        GExprRel Rel (.theTouchLine a1 b1 k1) (.theTouchLine a2 b2 k2)
    | theTouchFace {c : GTy} {a1 a2 b1 b2}
        {k1 : V1 .set → GExpr V1 c} {k2 : V2 .set → GExpr V2 c} :
        GExprRel Rel a1 a2 → GExprRel Rel b1 b2 →
        (∀ f1 f2, Rel .set f1 f2 → GExprRel Rel (k1 f1) (k2 f2)) →
        GExprRel Rel (.theTouchFace a1 b1 k1) (.theTouchFace a2 b2 k2)
    | topFace {c : GTy} {dir : Dir3} {s1 s2}
        {k1 : V1 .set → GExpr V1 c} {k2 : V2 .set → GExpr V2 c} :
        GExprRel Rel s1 s2 →
        (∀ f1 f2, Rel .set f1 f2 → GExprRel Rel (k1 f1) (k2 f2)) →
        GExprRel Rel (.topFace dir s1 k1) (.topFace dir s2 k2)

  /-- Mutual list lift of `GExprRel` for `.unionAll`. -/
  inductive GExprListRel {V1 V2 : GTy → Type} (Rel : (t : GTy) → V1 t → V2 t → Prop) :
      List (GExpr V1 .set) → List (GExpr V2 .set) → Prop where
    | nil : GExprListRel Rel [] []
    | cons {e1 e2 rest1 rest2} :
        GExprRel Rel e1 e2 → GExprListRel Rel rest1 rest2 →
        GExprListRel Rel (e1 :: rest1) (e2 :: rest2)
end

/-- Parametricity well-formedness for a closed PHOAS program `prog : ClosedGExpr t`. -/
def ClosedGExprWf {t : GTy} (prog : ClosedGExpr t) : Prop :=
  ∀ (V1 V2 : GTy → Type) (Rel : (u : GTy) → V1 u → V2 u → Prop),
    GExprRel Rel (prog V1) (prog V2)

/-- Parametricity well-formedness for a 1-parameter PHOAS program `prog : ParamGExpr a b`. -/
def ParamGExprWf {a b : GTy} (prog : ParamGExpr a b) : Prop :=
  ∀ (V1 V2 : GTy → Type) (Rel : (u : GTy) → V1 u → V2 u → Prop) (v1 : V1 a) (v2 : V2 a),
    Rel a v1 v2 → GExprRel Rel (prog V1 v1) (prog V2 v2)

/-! ## 3. Unified v0.2 Exact Backend Oracle (`EvalOracle` & `EvalOracle.Sound`) -/

/-- Abstract certified exact computational backend for v0.2 PHOAS geometry queries, parametric
over scalar representation `R` (e.g. `Rat`, `Q(√d)`, `BqAlg`) and B-Rep solid representation `S`. -/
structure EvalOracle (R S : Type) where
  -- Exact scalar arithmetic & predicates
  ofRat : Rat → R
  addR  : R → R → EvalResult R
  subR  : R → R → EvalResult R
  mulR  : R → R → EvalResult R
  negR  : R → EvalResult R
  sqrtR : R → EvalResult R
  ltR   : R → R → Bool
  leR   : R → R → Bool
  -- Exact 3D primitive solid & CSG builders
  mkEmptySolid   : EvalResult S
  mkBox3         : R → R → R → R → R → R → EvalResult S
  mkCylZ         : R → R → R → R → R → EvalResult S
  mkConeZ        : R → R → R → R → R → R → EvalResult S
  mkSphere       : R → R → R → R → EvalResult S
  mkExtrudePolyZ : List (EvalPt2 R) → R → R → EvalResult S
  evalCsg        : BoolOp → S → S → EvalResult S
  -- Certified non-empty 3D interior predicate (for `#validRange`)
  hasNonEmptyInterior : S → Bool
  -- Exact v0.1 2D algebraic constraint solvers
  solveThePoint2D     : List (EvalPred2D R) → EvalResult (EvalPt2 R)
  solveForEachPoint2D : List (EvalPred2D R) → EvalResult (List (EvalPt2 R))
  -- Exact v0.2 general 0-D semi-algebraic polynomial system solvers (RUR + Sturm + BqAlg)
  solveTheSystem     : {k : Nat} → EvalPolySystem R k → EvalResult (ValRep R S (gVecR k))
  solveForEachSystem : {k : Nat} → EvalPolySystem R k → EvalResult (List (ValRep R S (gVecR k)))
  -- Exact subspace topological contact & extreme-face queries
  findTheTouchLine : S → S → EvalResult (EvalPt3 R × EvalPt3 R)
  findTheTouchFace : S → S → EvalResult S
  findTopFace      : Dir3 → S → EvalResult S

/-- Exact semantic soundness contract for a v0.2 `EvalOracle R S` relative to scalar
representation `RepR : R → CReal → Prop` and solid representation `RepS : S → Set3 → Prop`. -/
structure EvalOracle.Sound {R S : Type} (O : EvalOracle R S)
    (RepR : R → CReal → Prop) (RepS : S → Set3 → Prop) : Prop where
  ofRat_sound : ∀ q : Rat, RepR (O.ofRat q) (CReal.ofRat q)
  addR_sound : ∀ {a b r x y}, O.addR a b = .ok r → RepR a x → RepR b y → RepR r (x + y)
  subR_sound : ∀ {a b r x y}, O.subR a b = .ok r → RepR a x → RepR b y → RepR r (x - y)
  mulR_sound : ∀ {a b r x y}, O.mulR a b = .ok r → RepR a x → RepR b y → RepR r (x * y)
  negR_sound : ∀ {a r x}, O.negR a = .ok r → RepR a x → RepR r (-x)
  sqrtR_sound : ∀ {a r x}, O.sqrtR a = .ok r → RepR a x → (0 : CReal) ≤ x ∧ RepR r (cSqrt x)
  ltR_sound : ∀ {a b x y}, O.ltR a b = true → RepR a x → RepR b y → x < y
  leR_sound : ∀ {a b x y}, O.leR a b = true → RepR a x → RepR b y → x ≤ y
  mkEmptySolid_sound : ∀ {s}, O.mkEmptySolid = .ok s → RepS s (fun _ => False)
  mkBox3_sound : ∀ {x0 y0 z0 x1 y1 z1 s rx0 ry0 rz0 rx1 ry1 rz1},
    O.mkBox3 x0 y0 z0 x1 y1 z1 = .ok s →
    RepR x0 rx0 → RepR y0 ry0 → RepR z0 rz0 →
    RepR x1 rx1 → RepR y1 ry1 → RepR z1 rz1 →
    rx0 < rx1 → ry0 < ry1 → rz0 < rz1 →
    RepS s (BoxSet3Real rx0 ry0 rz0 rx1 ry1 rz1)
  mkCylZ_sound : ∀ {cx cy r z0 z1 s rcx rcy rr rz0 rz1},
    O.mkCylZ cx cy r z0 z1 = .ok s →
    RepR cx rcx → RepR cy rcy → RepR r rr → RepR z0 rz0 → RepR z1 rz1 →
    (0 : CReal) < rr → rz0 < rz1 →
    RepS s (CylZSet3 rcx rcy rr rz0 rz1)
  mkConeZ_sound : ∀ {cx cy r0 r1 z0 z1 s rcx rcy rr0 rr1 rz0 rz1},
    O.mkConeZ cx cy r0 r1 z0 z1 = .ok s →
    RepR cx rcx → RepR cy rcy → RepR r0 rr0 → RepR r1 rr1 → RepR z0 rz0 → RepR z1 rz1 →
    (0 : CReal) ≤ rr0 → (0 : CReal) ≤ rr1 → (0 : CReal) < rr0 + rr1 → rz0 < rz1 →
    RepS s (ConeZSet3 rcx rcy rr0 rr1 rz0 rz1)
  mkSphere_sound : ∀ {cx cy cz r s rcx rcy rcz rr},
    O.mkSphere cx cy cz r = .ok s →
    RepR cx rcx → RepR cy rcy → RepR cz rcz → RepR r rr →
    (0 : CReal) < rr →
    RepS s (SphereSet3 rcx rcy rcz rr)
  mkExtrudePolyZ_sound : ∀ {vs z0 z1 s rvs rz0 rz1},
    O.mkExtrudePolyZ vs z0 z1 = .ok s →
    ListRel (fun pv pd => RepR pv.1 pd.1 ∧ RepR pv.2 pd.2) vs rvs →
    3 ≤ rvs.length → RepR z0 rz0 → RepR z1 rz1 → rz0 < rz1 →
    RepS s (ExtrudePolyZSet3 rvs rz0 rz1)
  evalCsg_sound : ∀ {op sA sB sC A B},
    O.evalCsg op sA sB = .ok sC → RepS sA A → RepS sB B → RepS sC (RegOp op A B)
  hasNonEmptyInterior_sound : ∀ {s S_sem},
    O.hasNonEmptyInterior s = true → RepS s S_sem → ∃ x : Pt3, Interior S_sem x
  solveThePoint2D_sound : ∀ {ecs csD ptV},
    O.solveThePoint2D ecs = .ok ptV →
    ListRel (EvalPred2D.Rel RepR) ecs csD →
    ∃ ptD : CReal × CReal,
      (RepR ptV.1 ptD.1 ∧ RepR ptV.2 ptD.2) ∧
      Pred2D.allHolds csD ptD ∧
      (∀ q : CReal × CReal, Pred2D.allHolds csD q → q = ptD)
  solveForEachPoint2D_sound : ∀ {ecs csD ptsV},
    O.solveForEachPoint2D ecs = .ok ptsV →
    ListRel (EvalPred2D.Rel RepR) ecs csD →
    ∃ ptsD : List (CReal × CReal),
      ListRel (fun pv pd => RepR pv.1 pd.1 ∧ RepR pv.2 pd.2) ptsV ptsD ∧
      ptsD.Nodup ∧
      (∀ p : CReal × CReal, p ∈ ptsD ↔ Pred2D.allHolds csD p)
  solveTheSystem_sound : ∀ {k : Nat} {esys : EvalPolySystem R k} {sysD : PolySystem GTy.denote k}
    {xsV : ValRep R S (gVecR k)},
    O.solveTheSystem esys = .ok xsV →
    EvalPolySystem.Rel RepR esys sysD →
    ∃ xsD : (gVecR k).denote,
      Represents RepR RepS (gVecR k) xsV xsD ∧
      sysD.holds xsD ∧
      (∀ ys : (gVecR k).denote, sysD.holds ys → ys = xsD)
  solveForEachSystem_sound : ∀ {k : Nat} {esys : EvalPolySystem R k}
    {sysD : PolySystem GTy.denote k} {solsV : List (ValRep R S (gVecR k))},
    O.solveForEachSystem esys = .ok solsV →
    EvalPolySystem.Rel RepR esys sysD →
    ∃ solsD : List (gVecR k).denote,
      ListRel (Represents RepR RepS (gVecR k)) solsV solsD ∧
      solsD.Nodup ∧
      (∀ xs : (gVecR k).denote, xs ∈ solsD ↔ sysD.holds xs)
  findTheTouchLine_sound : ∀ {sA sB segV A B},
    O.findTheTouchLine sA sB = .ok segV → RepS sA A → RepS sB B →
    ∃ segD : Pt3 × Pt3,
      Represents RepR RepS gLineSeg segV segD ∧
      TouchLineOf A B segD ∧
      (∀ seg' : Pt3 × Pt3, TouchLineOf A B seg' → seg' = segD)
  findTheTouchFace_sound : ∀ {sA sB fV A B},
    O.findTheTouchFace sA sB = .ok fV → RepS sA A → RepS sB B →
    ∃ F : Set3,
      RepS fV F ∧
      TouchFaceOf A B F ∧
      (∀ F' : Set3, TouchFaceOf A B F' → SetEq3 F' F)
  findTopFace_sound : ∀ {dir sA fV A},
    O.findTopFace dir sA = .ok fV → RepS sA A →
    ∃ F : Set3,
      RepS fV F ∧
      TopFaceOf dir A F ∧
      (∀ F' : Set3, TopFaceOf dir A F' → SetEq3 F' F)

/-! ## 4. Total Certified v0.2 PHOAS Evaluator (`evalRealExpr`, `evalPolySystem`, `eval`) -/

/-- Evaluate a `RealExpr (ValRep R S)` into `EvalResult R`. -/
def evalRealExpr {R S : Type} (O : EvalOracle R S) : RealExpr (ValRep R S) → EvalResult R
  | .rat q => .ok (O.ofRat q)
  | .var x => .ok x
  | .fst p => .ok p.1
  | .snd p => .ok p.2
  | .add a b => (evalRealExpr O a).bind fun ra => (evalRealExpr O b).bind fun rb => O.addR ra rb
  | .sub a b => (evalRealExpr O a).bind fun ra => (evalRealExpr O b).bind fun rb => O.subR ra rb
  | .mul a b => (evalRealExpr O a).bind fun ra => (evalRealExpr O b).bind fun rb => O.mulR ra rb
  | .neg a => (evalRealExpr O a).bind fun ra => O.negR ra
  | .sqrt a => (evalRealExpr O a).bind fun ra => O.sqrtR ra

/-- Evaluate a 2D point expression. -/
def evalPt2Expr {R S : Type} (O : EvalOracle R S) (p : Pt2Expr (ValRep R S)) :
    EvalResult (EvalPt2 R) :=
  (evalRealExpr O p.1).bind fun rx => (evalRealExpr O p.2).bind fun ry => .ok (rx, ry)

/-- Evaluate a list of 2D point expressions. -/
def evalPt2ExprList {R S : Type} (O : EvalOracle R S) :
    List (Pt2Expr (ValRep R S)) → EvalResult (List (EvalPt2 R))
  | [] => .ok []
  | p :: ps => (evalPt2Expr O p).bind fun rp => (evalPt2ExprList O ps).bind fun rps =>
      .ok (rp :: rps)

/-- Evaluate a `Pred2D (ValRep R S)` into `EvalResult (EvalPred2D R)` (checking `r ≥ 0` on
circles). -/
def evalPred2D {R S : Type} (O : EvalOracle R S) :
    Pred2D (ValRep R S) → EvalResult (EvalPred2D R)
  | .lineEq a b c =>
    (evalRealExpr O a).bind fun ra =>
    (evalRealExpr O b).bind fun rb =>
    (evalRealExpr O c).bind fun rc => .ok (.lineEq ra rb rc)
  | .circleEq cx cy r =>
    (evalRealExpr O cx).bind fun rcx =>
    (evalRealExpr O cy).bind fun rcy =>
    (evalRealExpr O r).bind fun rr =>
    (EvalResult.guard (O.leR (O.ofRat 0) rr) "circle radius < 0").bind fun _ =>
      .ok (.circleEq rcx rcy rr)
  | .leftOf p q =>
    (evalPt2Expr O p).bind fun rp => (evalPt2Expr O q).bind fun rq => .ok (.leftOf rp rq)
  | .rightOf p q =>
    (evalPt2Expr O p).bind fun rp => (evalPt2Expr O q).bind fun rq => .ok (.rightOf rp rq)
  | .between p q =>
    (evalPt2Expr O p).bind fun rp => (evalPt2Expr O q).bind fun rq => .ok (.between rp rq)
  | .sameSide p q ref =>
    (evalPt2Expr O p).bind fun rp =>
    (evalPt2Expr O q).bind fun rq =>
    (evalPt2Expr O ref).bind fun rref => .ok (.sameSide rp rq rref)
  | .halfspaceGt a b c =>
    (evalRealExpr O a).bind fun ra =>
    (evalRealExpr O b).bind fun rb =>
    (evalRealExpr O c).bind fun rc => .ok (.halfspaceGt ra rb rc)
  | .halfspaceGe a b c =>
    (evalRealExpr O a).bind fun ra =>
    (evalRealExpr O b).bind fun rb =>
    (evalRealExpr O c).bind fun rc => .ok (.halfspaceGe ra rb rc)
  | .halfspaceLt a b c =>
    (evalRealExpr O a).bind fun ra =>
    (evalRealExpr O b).bind fun rb =>
    (evalRealExpr O c).bind fun rc => .ok (.halfspaceLt ra rb rc)
  | .halfspaceLe a b c =>
    (evalRealExpr O a).bind fun ra =>
    (evalRealExpr O b).bind fun rb =>
    (evalRealExpr O c).bind fun rc => .ok (.halfspaceLe ra rb rc)

/-- Evaluate a list of 2D predicates in order. -/
def evalPred2DList {R S : Type} (O : EvalOracle R S) :
    List (Pred2D (ValRep R S)) → EvalResult (List (EvalPred2D R))
  | [] => .ok []
  | c :: cs => (evalPred2D O c).bind fun ec => (evalPred2DList O cs).bind fun ecs =>
      .ok (ec :: ecs)

/-- Evaluate all scalar coefficients inside a v0.2 `PolyExpr (ValRep R S) k`. -/
def evalPolyExpr {R S : Type} (O : EvalOracle R S) {k : Nat} :
    PolyExpr (ValRep R S) k → EvalResult (EvalPolyExpr R k)
  | [] => .ok []
  | t :: ts =>
    (evalRealExpr O t.coeff).bind fun rc =>
    (evalPolyExpr O ts).bind fun rts =>
      .ok (⟨rc, t.exps⟩ :: rts)

/-- Evaluate a list of v0.2 `PolyExpr`s. -/
def evalPolyExprList {R S : Type} (O : EvalOracle R S) {k : Nat} :
    List (PolyExpr (ValRep R S) k) → EvalResult (List (EvalPolyExpr R k))
  | [] => .ok []
  | p :: ps =>
    (evalPolyExpr O p).bind fun ep => (evalPolyExprList O ps).bind fun eps => .ok (ep :: eps)

/-- Evaluate a list of v0.2 `SemiAlgIneq`s. -/
def evalSemiAlgIneqList {R S : Type} (O : EvalOracle R S) {k : Nat} :
    List (SemiAlgIneq (ValRep R S) k) → EvalResult (List (EvalSemiAlgIneq R k))
  | [] => .ok []
  | iq :: iqs =>
    (evalPolyExpr O iq.poly).bind fun ep =>
    (evalSemiAlgIneqList O iqs).bind fun eiqs =>
      .ok (⟨ep, iq.kind⟩ :: eiqs)

/-- Evaluate all scalar coefficients inside a v0.2 `PolySystem (ValRep R S) k`. -/
def evalPolySystem {R S : Type} (O : EvalOracle R S) {k : Nat}
    (sys : PolySystem (ValRep R S) k) : EvalResult (EvalPolySystem R k) :=
  (evalPolyExprList O sys.eqs).bind fun eqs =>
  (evalSemiAlgIneqList O sys.ineqs).bind fun ineqs =>
    .ok ⟨eqs, ineqs⟩

/-- Iterated regularized union matching `regUnionList` definitionally. -/
def evalUnionList {R S : Type} (O : EvalOracle R S) : List S → EvalResult S
  | [] => O.mkEmptySolid
  | s :: rest => (evalUnionList O rest).bind fun sRest => O.evalCsg .union s sRest

/-- Sequence a fallible evaluator across a finite list (structural recursion outside `mutual`). -/
def mapEvalResult {α β : Type} (f : α → EvalResult β) : List α → EvalResult (List β)
  | [] => .ok []
  | x :: xs => (f x).bind fun y => (mapEvalResult f xs).bind fun ys => .ok (y :: ys)

mutual
  /-- Total fail-closed exact PHOAS evaluator covering all `25` v0.2 `GExpr` constructors. -/
  def eval {R S : Type} (O : EvalOracle R S) :
      {t : GTy} → GExpr (ValRep R S) t → EvalResult (ValRep R S t)
    | _, .var x => .ok x
    | _, .litRat q => .ok (O.ofRat q)
    | _, .unitVal => .ok PUnit.unit
    | _, .mkPair e1 e2 =>
      (eval O e1).bind fun v1 => (eval O e2).bind fun v2 => .ok (v1, v2)
    | _, .fst e => (eval O e).bind fun p => .ok p.1
    | _, .snd e => (eval O e).bind fun p => .ok p.2
    | _, .addR a b => (eval O a).bind fun ra => (eval O b).bind fun rb => O.addR ra rb
    | _, .subR a b => (eval O a).bind fun ra => (eval O b).bind fun rb => O.subR ra rb
    | _, .mulR a b => (eval O a).bind fun ra => (eval O b).bind fun rb => O.mulR ra rb
    | _, .negR a => (eval O a).bind fun ra => O.negR ra
    | _, .letIn e1 k => (eval O e1).bind fun v => eval O (k v)
    | _, .box3 x0 y0 z0 x1 y1 z1 =>
      (evalRealExpr O x0).bind fun rx0 =>
      (evalRealExpr O y0).bind fun ry0 =>
      (evalRealExpr O z0).bind fun rz0 =>
      (evalRealExpr O x1).bind fun rx1 =>
      (evalRealExpr O y1).bind fun ry1 =>
      (evalRealExpr O z1).bind fun rz1 =>
      (EvalResult.guard (O.ltR rx0 rx1) "box3 x0 >= x1").bind fun _ =>
      (EvalResult.guard (O.ltR ry0 ry1) "box3 y0 >= y1").bind fun _ =>
      (EvalResult.guard (O.ltR rz0 rz1) "box3 z0 >= z1").bind fun _ =>
        O.mkBox3 rx0 ry0 rz0 rx1 ry1 rz1
    | _, .cylZ cx cy r z0 z1 =>
      (evalRealExpr O cx).bind fun rcx =>
      (evalRealExpr O cy).bind fun rcy =>
      (evalRealExpr O r).bind fun rr =>
      (evalRealExpr O z0).bind fun rz0 =>
      (evalRealExpr O z1).bind fun rz1 =>
      (EvalResult.guard (O.ltR (O.ofRat 0) rr) "cylZ r <= 0").bind fun _ =>
      (EvalResult.guard (O.ltR rz0 rz1) "cylZ z0 >= z1").bind fun _ =>
        O.mkCylZ rcx rcy rr rz0 rz1
    | _, .coneZ cx cy r0 r1 z0 z1 =>
      (evalRealExpr O cx).bind fun rcx =>
      (evalRealExpr O cy).bind fun rcy =>
      (evalRealExpr O r0).bind fun rr0 =>
      (evalRealExpr O r1).bind fun rr1 =>
      (evalRealExpr O z0).bind fun rz0 =>
      (evalRealExpr O z1).bind fun rz1 =>
      (O.addR rr0 rr1).bind fun rSum =>
      (EvalResult.guard (O.leR (O.ofRat 0) rr0) "coneZ r0 < 0").bind fun _ =>
      (EvalResult.guard (O.leR (O.ofRat 0) rr1) "coneZ r1 < 0").bind fun _ =>
      (EvalResult.guard (O.ltR (O.ofRat 0) rSum) "coneZ r0 + r1 <= 0").bind fun _ =>
      (EvalResult.guard (O.ltR rz0 rz1) "coneZ z0 >= z1").bind fun _ =>
        O.mkConeZ rcx rcy rr0 rr1 rz0 rz1
    | _, .sphere cx cy cz r =>
      (evalRealExpr O cx).bind fun rcx =>
      (evalRealExpr O cy).bind fun rcy =>
      (evalRealExpr O cz).bind fun rcz =>
      (evalRealExpr O r).bind fun rr =>
      (EvalResult.guard (O.ltR (O.ofRat 0) rr) "sphere r <= 0").bind fun _ =>
        O.mkSphere rcx rcy rcz rr
    | _, .extrudePolyZ verts z0 z1 =>
      (evalPt2ExprList O verts).bind fun rvs =>
      (evalRealExpr O z0).bind fun rz0 =>
      (evalRealExpr O z1).bind fun rz1 =>
      (EvalResult.guard (decide (3 ≤ verts.length)) "extrudePolyZ < 3 verts").bind fun _ =>
      (EvalResult.guard (O.ltR rz0 rz1) "extrudePolyZ z0 >= z1").bind fun _ =>
        O.mkExtrudePolyZ rvs rz0 rz1
    | _, .csg op a b =>
      (eval O a).bind fun sA => (eval O b).bind fun sB => O.evalCsg op sA sB
    | _, .unionAll xs =>
      (evalSetList O xs).bind fun ss => evalUnionList O ss
    | _, .thePoint2D cs k =>
      (evalPred2DList O cs).bind fun ecs =>
      (O.solveThePoint2D ecs).bind fun pt => eval O (k pt)
    | _, .forEachPoint2D cs body =>
      (evalPred2DList O cs).bind fun ecs =>
      (O.solveForEachPoint2D ecs).bind fun pts =>
      (mapEvalResult (fun p => eval O (body p)) pts).bind fun ss => evalUnionList O ss
    | _, .theSolve sys kCont =>
      (evalPolySystem O sys).bind fun esys =>
      (O.solveTheSystem esys).bind fun xs => eval O (kCont xs)
    | _, .forEachSolve sys body =>
      (evalPolySystem O sys).bind fun esys =>
      (O.solveForEachSystem esys).bind fun sols =>
      (mapEvalResult (fun xs => eval O (body xs)) sols).bind fun ss => evalUnionList O ss
    | _, .theTouchLine a b k =>
      (eval O a).bind fun sA =>
      (eval O b).bind fun sB =>
      (O.findTheTouchLine sA sB).bind fun seg => eval O (k seg)
    | _, .theTouchFace a b k =>
      (eval O a).bind fun sA =>
      (eval O b).bind fun sB =>
      (O.findTheTouchFace sA sB).bind fun f => eval O (k f)
    | _, .topFace dir s k =>
      (eval O s).bind fun sA =>
      (O.findTopFace dir sA).bind fun f => eval O (k f)

  /-- Evaluate a list of solid sub-expressions for `.unionAll`. -/
  def evalSetList {R S : Type} (O : EvalOracle R S) :
      List (GExpr (ValRep R S) .set) → EvalResult (List S)
    | [] => .ok []
    | e :: rest =>
      (eval O e).bind fun s => (evalSetList O rest).bind fun ss => .ok (s :: ss)
end

end

/-! ## 5. Structural Soundness Proofs (`eval_sound`, `eval_sound_Wp`, & Decomposition Bridges) -/

private theorem evalResult_bind_ok_iff {α β : Type} {x : EvalResult α} {f : α → EvalResult β}
    {v : β} :
    x.bind f = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | ok a =>
    constructor
    · intro h; exact ⟨a, rfl, h⟩
    · rintro ⟨a', ha, hf⟩; cases ha; exact hf
  | fail msg =>
    constructor
    · intro h; cases h
    · rintro ⟨_, ha, _⟩; cases ha

private theorem evalResult_guard_ok_iff {c : Bool} {msg : String} {u : PUnit} :
    EvalResult.guard c msg = .ok u ↔ c = true := by
  unfold EvalResult.guard
  cases c <;> simp

public section

/-- Soundness of `evalRealExpr`: success certifies both `WellDefined` and `RepR`. -/
theorem evalRealExpr_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {eV : RealExpr (ValRep R S)} {eD : RealExpr GTy.denote}
    (hRel : RealExprRel (Represents RepR RepS) eV eD)
    {rv : R} (hEval : evalRealExpr O eV = .ok rv) :
    eD.WellDefined ∧ RepR rv eD.eval := by
  induction hRel generalizing rv with
  | rat q => cases hEval; exact ⟨trivial, hO.ofRat_sound q⟩
  | var h => cases hEval; exact ⟨trivial, h⟩
  | fst h => cases hEval; exact ⟨trivial, h.1⟩
  | snd h => cases hEval; exact ⟨trivial, h.2⟩
  | add _ _ iha ihb =>
    obtain ⟨ra, ha, hrest⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rb, hb, hab⟩ := evalResult_bind_ok_iff.mp hrest
    obtain ⟨hwa, hra⟩ := iha ha
    obtain ⟨hwb, hrb⟩ := ihb hb
    exact ⟨⟨hwa, hwb⟩, hO.addR_sound hab hra hrb⟩
  | sub _ _ iha ihb =>
    obtain ⟨ra, ha, hrest⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rb, hb, hab⟩ := evalResult_bind_ok_iff.mp hrest
    obtain ⟨hwa, hra⟩ := iha ha
    obtain ⟨hwb, hrb⟩ := ihb hb
    exact ⟨⟨hwa, hwb⟩, hO.subR_sound hab hra hrb⟩
  | mul _ _ iha ihb =>
    obtain ⟨ra, ha, hrest⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rb, hb, hab⟩ := evalResult_bind_ok_iff.mp hrest
    obtain ⟨hwa, hra⟩ := iha ha
    obtain ⟨hwb, hrb⟩ := ihb hb
    exact ⟨⟨hwa, hwb⟩, hO.mulR_sound hab hra hrb⟩
  | neg _ iha =>
    obtain ⟨ra, ha, hneg⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨hwa, hra⟩ := iha ha
    exact ⟨hwa, hO.negR_sound hneg hra⟩
  | sqrt _ iha =>
    obtain ⟨ra, ha, hsq⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨hwa, hra⟩ := iha ha
    obtain ⟨hnn, hrr⟩ := hO.sqrtR_sound hsq hra
    exact ⟨⟨hwa, hnn⟩, hrr⟩

private theorem evalPt2Expr_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {pV : Pt2Expr (ValRep R S)} {pD : Pt2Expr GTy.denote}
    (hRel : Pt2ExprRel (Represents RepR RepS) pV pD)
    {rp : EvalPt2 R} (hEval : evalPt2Expr O pV = .ok rp) :
    pD.WellDefined ∧ RepR rp.1 pD.eval.1 ∧ RepR rp.2 pD.eval.2 := by
  obtain ⟨rx, hx, hrest⟩ := evalResult_bind_ok_iff.mp hEval
  obtain ⟨ry, hy, hok⟩ := evalResult_bind_ok_iff.mp hrest
  cases hok
  obtain ⟨hwx, hrx⟩ := evalRealExpr_sound hO hRel.1 hx
  obtain ⟨hwy, hry⟩ := evalRealExpr_sound hO hRel.2 hy
  exact ⟨⟨hwx, hwy⟩, hrx, hry⟩

private theorem evalPt2ExprList_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {vsV : List (Pt2Expr (ValRep R S))} {vsD : List (Pt2Expr GTy.denote)}
    (hRel : ListRel (Pt2ExprRel (Represents RepR RepS)) vsV vsD)
    {rvs : List (EvalPt2 R)} (hEval : evalPt2ExprList O vsV = .ok rvs) :
    vsV.length = vsD.length ∧
    (∀ v ∈ vsD, v.WellDefined) ∧
    ListRel (fun pv pd => RepR pv.1 pd.1 ∧ RepR pv.2 pd.2) rvs (vsD.map Pt2Expr.eval) := by
  induction hRel generalizing rvs with
  | nil => cases hEval; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, .nil⟩
  | cons hp _ ih =>
    obtain ⟨rp, hrp, hrest⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rps, hrps, hok⟩ := evalResult_bind_ok_iff.mp hrest
    cases hok
    obtain ⟨hwp, hpx, hpy⟩ := evalPt2Expr_sound hO hp hrp
    obtain ⟨hlen, hwall, hfor⟩ := ih hrps
    refine ⟨by simp [hlen], ?_, .cons ⟨hpx, hpy⟩ hfor⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact hwp
    · exact hwall v hmem

private theorem evalPred2D_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {cV : Pred2D (ValRep R S)} {cD : Pred2D GTy.denote}
    (hRel : Pred2DRel (Represents RepR RepS) cV cD)
    {ec : EvalPred2D R} (hEval : evalPred2D O cV = .ok ec) :
    EvalPred2D.Rel RepR ec cD := by
  cases hRel with
  | lineEq ha hb hc =>
    obtain ⟨ra, hra, h1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rb, hrb, h2⟩ := evalResult_bind_ok_iff.mp h1
    obtain ⟨rc, hrc, h3⟩ := evalResult_bind_ok_iff.mp h2
    cases h3
    obtain ⟨hwa, ha'⟩ := evalRealExpr_sound hO ha hra
    obtain ⟨hwb, hb'⟩ := evalRealExpr_sound hO hb hrb
    obtain ⟨hwc, hc'⟩ := evalRealExpr_sound hO hc hrc
    exact ⟨⟨hwa, hwb, hwc⟩, ha', hb', hc'⟩
  | circleEq hcx hcy hr =>
    obtain ⟨rcx, h1, r1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rcy, h2, r2⟩ := evalResult_bind_ok_iff.mp r1
    obtain ⟨rr, h3, r3⟩ := evalResult_bind_ok_iff.mp r2
    obtain ⟨_, hg, h4⟩ := evalResult_bind_ok_iff.mp r3
    cases h4
    obtain ⟨hwcx, hcx'⟩ := evalRealExpr_sound hO hcx h1
    obtain ⟨hwcy, hcy'⟩ := evalRealExpr_sound hO hcy h2
    obtain ⟨hwr, hr'⟩ := evalRealExpr_sound hO hr h3
    have hnn : (0 : CReal) ≤ _ :=
      hO.leR_sound (evalResult_guard_ok_iff.mp hg) (hO.ofRat_sound 0) hr'
    exact ⟨⟨hwcx, hwcy, hwr, hnn⟩, hcx', hcy', hr'⟩
  | leftOf hp hq =>
    obtain ⟨rp, h1, r1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rq, h2, r2⟩ := evalResult_bind_ok_iff.mp r1
    cases r2
    obtain ⟨hwp, hpx, hpy⟩ := evalPt2Expr_sound hO hp h1
    obtain ⟨hwq, hqx, hqy⟩ := evalPt2Expr_sound hO hq h2
    exact ⟨⟨hwp, hwq⟩, hpx, hpy, hqx, hqy⟩
  | rightOf hp hq =>
    obtain ⟨rp, h1, r1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rq, h2, r2⟩ := evalResult_bind_ok_iff.mp r1
    cases r2
    obtain ⟨hwp, hpx, hpy⟩ := evalPt2Expr_sound hO hp h1
    obtain ⟨hwq, hqx, hqy⟩ := evalPt2Expr_sound hO hq h2
    exact ⟨⟨hwp, hwq⟩, hpx, hpy, hqx, hqy⟩
  | between hp hq =>
    obtain ⟨rp, h1, r1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rq, h2, r2⟩ := evalResult_bind_ok_iff.mp r1
    cases r2
    obtain ⟨hwp, hpx, hpy⟩ := evalPt2Expr_sound hO hp h1
    obtain ⟨hwq, hqx, hqy⟩ := evalPt2Expr_sound hO hq h2
    exact ⟨⟨hwp, hwq⟩, hpx, hpy, hqx, hqy⟩
  | sameSide hp hq href =>
    obtain ⟨rp, h1, r1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rq, h2, r2⟩ := evalResult_bind_ok_iff.mp r1
    obtain ⟨rref, h3, r3⟩ := evalResult_bind_ok_iff.mp r2
    cases r3
    obtain ⟨hwp, hpx, hpy⟩ := evalPt2Expr_sound hO hp h1
    obtain ⟨hwq, hqx, hqy⟩ := evalPt2Expr_sound hO hq h2
    obtain ⟨hwref, hrefx, hrefy⟩ := evalPt2Expr_sound hO href h3
    exact ⟨⟨hwp, hwq, hwref⟩, hpx, hpy, hqx, hqy, hrefx, hrefy⟩
  | halfspaceGt ha hb hc =>
    obtain ⟨ra, hra, h1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rb, hrb, h2⟩ := evalResult_bind_ok_iff.mp h1
    obtain ⟨rc, hrc, h3⟩ := evalResult_bind_ok_iff.mp h2
    cases h3
    obtain ⟨hwa, ha'⟩ := evalRealExpr_sound hO ha hra
    obtain ⟨hwb, hb'⟩ := evalRealExpr_sound hO hb hrb
    obtain ⟨hwc, hc'⟩ := evalRealExpr_sound hO hc hrc
    exact ⟨⟨hwa, hwb, hwc⟩, ha', hb', hc'⟩
  | halfspaceGe ha hb hc =>
    obtain ⟨ra, hra, h1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rb, hrb, h2⟩ := evalResult_bind_ok_iff.mp h1
    obtain ⟨rc, hrc, h3⟩ := evalResult_bind_ok_iff.mp h2
    cases h3
    obtain ⟨hwa, ha'⟩ := evalRealExpr_sound hO ha hra
    obtain ⟨hwb, hb'⟩ := evalRealExpr_sound hO hb hrb
    obtain ⟨hwc, hc'⟩ := evalRealExpr_sound hO hc hrc
    exact ⟨⟨hwa, hwb, hwc⟩, ha', hb', hc'⟩
  | halfspaceLt ha hb hc =>
    obtain ⟨ra, hra, h1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rb, hrb, h2⟩ := evalResult_bind_ok_iff.mp h1
    obtain ⟨rc, hrc, h3⟩ := evalResult_bind_ok_iff.mp h2
    cases h3
    obtain ⟨hwa, ha'⟩ := evalRealExpr_sound hO ha hra
    obtain ⟨hwb, hb'⟩ := evalRealExpr_sound hO hb hrb
    obtain ⟨hwc, hc'⟩ := evalRealExpr_sound hO hc hrc
    exact ⟨⟨hwa, hwb, hwc⟩, ha', hb', hc'⟩
  | halfspaceLe ha hb hc =>
    obtain ⟨ra, hra, h1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rb, hrb, h2⟩ := evalResult_bind_ok_iff.mp h1
    obtain ⟨rc, hrc, h3⟩ := evalResult_bind_ok_iff.mp h2
    cases h3
    obtain ⟨hwa, ha'⟩ := evalRealExpr_sound hO ha hra
    obtain ⟨hwb, hb'⟩ := evalRealExpr_sound hO hb hrb
    obtain ⟨hwc, hc'⟩ := evalRealExpr_sound hO hc hrc
    exact ⟨⟨hwa, hwb, hwc⟩, ha', hb', hc'⟩

private theorem evalPred2DList_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {csV : List (Pred2D (ValRep R S))} {csD : List (Pred2D GTy.denote)}
    (hRel : ListRel (Pred2DRel (Represents RepR RepS)) csV csD)
    {ecs : List (EvalPred2D R)} (hEval : evalPred2DList O csV = .ok ecs) :
    ListRel (EvalPred2D.Rel RepR) ecs csD := by
  induction hRel generalizing ecs with
  | nil => cases hEval; exact .nil
  | cons hc _ ih =>
    obtain ⟨ec, hec, h1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨ecs', hecs', h2⟩ := evalResult_bind_ok_iff.mp h1
    cases h2
    exact .cons (evalPred2D_sound hO hc hec) (ih hecs')

/-- Soundness of v0.2 `evalPolyExpr`. -/
theorem evalPolyExpr_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS) {k : Nat}
    {pV : PolyExpr (ValRep R S) k} {pD : PolyExpr GTy.denote k}
    (hRel : PolyExprRel (Represents RepR RepS) pV pD)
    {ep : EvalPolyExpr R k} (hEval : evalPolyExpr O pV = .ok ep) :
    EvalPolyExpr.Rel RepR ep pD := by
  induction hRel generalizing ep with
  | nil => cases hEval; exact .nil
  | cons ht _ ih =>
    obtain ⟨rc, hrc, r1⟩ := evalResult_bind_ok_iff.mp hEval
    obtain ⟨rts, hrts, hok⟩ := evalResult_bind_ok_iff.mp r1
    cases hok
    obtain ⟨hwc, hrc'⟩ := evalRealExpr_sound hO ht.1 hrc
    exact .cons ⟨hwc, hrc', ht.2⟩ (ih hrts)

private theorem evalPolyExprList_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS) {k : Nat} :
    ∀ {psV : List (PolyExpr (ValRep R S) k)} {psD : List (PolyExpr GTy.denote k)}
      {eps : List (EvalPolyExpr R k)},
      ListRel (PolyExprRel (Represents RepR RepS)) psV psD →
      evalPolyExprList O psV = .ok eps →
      ListRel (EvalPolyExpr.Rel RepR) eps psD
  | _, _, _, .nil, h => by cases h; exact .nil
  | _, _, _, .cons hp hr, h => by
    obtain ⟨ep, hep, r1⟩ := evalResult_bind_ok_iff.mp h
    obtain ⟨eps', heps', hok⟩ := evalResult_bind_ok_iff.mp r1
    cases hok
    exact .cons (evalPolyExpr_sound hO hp hep) (evalPolyExprList_sound hO hr heps')

private theorem evalSemiAlgIneqList_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS) {k : Nat} :
    ∀ {iqsV : List (SemiAlgIneq (ValRep R S) k)} {iqsD : List (SemiAlgIneq GTy.denote k)}
      {eiqs : List (EvalSemiAlgIneq R k)},
      ListRel (SemiAlgIneqRel (Represents RepR RepS)) iqsV iqsD →
      evalSemiAlgIneqList O iqsV = .ok eiqs →
      ListRel (EvalSemiAlgIneq.Rel RepR) eiqs iqsD
  | _, _, _, .nil, h => by cases h; exact .nil
  | _, _, _, .cons hiq hr, h => by
    obtain ⟨ep, hep, r1⟩ := evalResult_bind_ok_iff.mp h
    obtain ⟨eiqs', heiqs', hok⟩ := evalResult_bind_ok_iff.mp r1
    cases hok
    exact .cons ⟨evalPolyExpr_sound hO hiq.1 hep, hiq.2⟩ (evalSemiAlgIneqList_sound hO hr heiqs')

/-- Soundness of v0.2 `evalPolySystem`. -/
theorem evalPolySystem_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS) {k : Nat}
    {sysV : PolySystem (ValRep R S) k} {sysD : PolySystem GTy.denote k}
    (hRel : PolySystemRel (Represents RepR RepS) sysV sysD)
    {esys : EvalPolySystem R k} (hEval : evalPolySystem O sysV = .ok esys) :
    EvalPolySystem.Rel RepR esys sysD := by
  obtain ⟨eqs, heqs, r1⟩ := evalResult_bind_ok_iff.mp hEval
  obtain ⟨ineqs, hineqs, hok⟩ := evalResult_bind_ok_iff.mp r1
  cases hok
  exact ⟨evalPolyExprList_sound hO hRel.1 heqs, evalSemiAlgIneqList_sound hO hRel.2 hineqs⟩

private theorem evalUnionList_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {ss : List S} {sets : List Set3}
    (hFor : ListRel RepS ss sets)
    {sOut : S} (hU : evalUnionList O ss = .ok sOut) :
    RepS sOut (regUnionList sets) := by
  induction hFor generalizing sOut with
  | nil => exact hO.mkEmptySolid_sound hU
  | cons hs _ ih =>
    obtain ⟨sRest, hRest, hCsg⟩ := evalResult_bind_ok_iff.mp hU
    exact hO.evalCsg_sound hCsg hs (ih hRest)

private theorem seqWp_mono_loc {α β : Type} {step : α → (β → Prop) → Prop}
    (hstep : ∀ x {R1 R2 : β → Prop}, (∀ y, R1 y → R2 y) → step x R1 → step x R2) :
    ∀ (xs : List α) {Q1 Q2 : List β → Prop},
      (∀ ys, Q1 ys → Q2 ys) → seqWp step xs Q1 → seqWp step xs Q2
  | [], _, _, himpl, h => himpl [] h
  | x :: xs, _, _, himpl, h =>
    hstep x (fun y hy => seqWp_mono_loc hstep xs (fun ys hys => himpl (y :: ys) hys) hy) h

private theorem seqWp_of_mapEvalResult {α β γ : Type}
    {RelA : α → β → Prop} {RelB : γ → Set3 → Prop}
    {f : α → EvalResult γ} {bodyD : β → GExpr GTy.denote .set}
    (hStep : ∀ a b c, RelA a b → f a = .ok c → Query.Ref.wp (bodyD b) (RelB c))
    {xs : List α} {ys : List β} (hXY : ListRel RelA xs ys)
    {cs : List γ} (hMap : mapEvalResult f xs = .ok cs) :
    seqWp (fun b Q => Query.Ref.wp (bodyD b) Q) ys (fun sets => ListRel RelB cs sets) := by
  induction hXY generalizing cs with
  | nil => cases hMap; exact .nil
  | cons hab _ ih =>
    obtain ⟨c, hc, h1⟩ := evalResult_bind_ok_iff.mp hMap
    obtain ⟨cs', hcs', h2⟩ := evalResult_bind_ok_iff.mp h1
    cases h2
    exact wp_mono _ (fun S0 hS0 =>
      seqWp_mono_loc (fun p _ _ himpl h => wp_mono (bodyD p) himpl h) _
        (fun sets hsets => .cons hS0 hsets) (ih hcs')) (hStep _ _ c hab hc)

private theorem wpSetList_mono_loc :
    ∀ (xs : List (GExpr GTy.denote .set)) {Q1 Q2 : List Set3 → Prop},
      (∀ ys, Q1 ys → Q2 ys) → wpSetList xs Q1 → wpSetList xs Q2
  | [], _, _, himpl, h => himpl [] h
  | e :: rest, _, _, himpl, h =>
    wp_mono e (fun S hS => wpSetList_mono_loc rest (fun Ss hSs => himpl (S :: Ss) hSs) hS) h

mutual
  private theorem eval_sound_aux {R S : Type} {O : EvalOracle R S}
      {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
      (hO : O.Sound RepR RepS) :
      ∀ {t : GTy} {eV : GExpr (ValRep R S) t} {eD : GExpr GTy.denote t},
        GExprRel (Represents RepR RepS) eV eD →
        ∀ {v : ValRep R S t}, eval O eV = .ok v →
          Query.Ref.wp eD (Represents RepR RepS t v)
    | _, _, _, .var h, _, hEval => by cases hEval; exact h
    | _, _, _, .litRat q, _, hEval => by cases hEval; exact hO.ofRat_sound q
    | _, _, _, .unitVal, _, hEval => by cases hEval; exact trivial
    | _, _, _, .mkPair h1 h2, _, hEval => by
      obtain ⟨v1, hv1, hrest⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨v2, hv2, hok⟩ := evalResult_bind_ok_iff.mp hrest
      cases hok
      have hw1 := eval_sound_aux hO h1 hv1
      have hw2 := eval_sound_aux hO h2 hv2
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun d1 hd1 => wp_mono _ (fun d2 hd2 => ⟨hd1, hd2⟩) hw2) hw1
    | _, _, _, .fst h, _, hEval => by
      obtain ⟨p, hp, hok⟩ := evalResult_bind_ok_iff.mp hEval
      cases hok; dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun d hd => hd.1) (eval_sound_aux hO h hp)
    | _, _, _, .snd h, _, hEval => by
      obtain ⟨p, hp, hok⟩ := evalResult_bind_ok_iff.mp hEval
      cases hok; dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun d hd => hd.2) (eval_sound_aux hO h hp)
    | _, _, _, .addR h1 h2, _, hEval => by
      obtain ⟨ra, ha, hrest⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨rb, hb, hab⟩ := evalResult_bind_ok_iff.mp hrest
      have hw1 := eval_sound_aux hO h1 ha
      have hw2 := eval_sound_aux hO h2 hb
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun x hx => wp_mono _ (fun y hy => hO.addR_sound hab hx hy) hw2) hw1
    | _, _, _, .subR h1 h2, _, hEval => by
      obtain ⟨ra, ha, hrest⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨rb, hb, hab⟩ := evalResult_bind_ok_iff.mp hrest
      have hw1 := eval_sound_aux hO h1 ha
      have hw2 := eval_sound_aux hO h2 hb
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun x hx => wp_mono _ (fun y hy => hO.subR_sound hab hx hy) hw2) hw1
    | _, _, _, .mulR h1 h2, _, hEval => by
      obtain ⟨ra, ha, hrest⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨rb, hb, hab⟩ := evalResult_bind_ok_iff.mp hrest
      have hw1 := eval_sound_aux hO h1 ha
      have hw2 := eval_sound_aux hO h2 hb
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun x hx => wp_mono _ (fun y hy => hO.mulR_sound hab hx hy) hw2) hw1
    | _, _, _, .negR h, _, hEval => by
      obtain ⟨ra, ha, hneg⟩ := evalResult_bind_ok_iff.mp hEval
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun x hx => hO.negR_sound hneg hx) (eval_sound_aux hO h ha)
    | _, _, _, .letIn h1 hk, _, hEval => by
      obtain ⟨v1, hv1, hv2⟩ := evalResult_bind_ok_iff.mp hEval
      have hw1 := eval_sound_aux hO h1 hv1
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun d1 hd1 => eval_sound_aux hO (hk v1 d1 hd1) hv2) hw1
    | _, _, _, .box3 hx0 hy0 hz0 hx1 hy1 hz1, _, hEval => by
      obtain ⟨rx0, ex0, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨ry0, ey0, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨rz0, ez0, r3⟩ := evalResult_bind_ok_iff.mp r2
      obtain ⟨rx1, ex1, r4⟩ := evalResult_bind_ok_iff.mp r3
      obtain ⟨ry1, ey1, r5⟩ := evalResult_bind_ok_iff.mp r4
      obtain ⟨rz1, ez1, r6⟩ := evalResult_bind_ok_iff.mp r5
      obtain ⟨_, gx, r7⟩ := evalResult_bind_ok_iff.mp r6
      obtain ⟨_, gy, r8⟩ := evalResult_bind_ok_iff.mp r7
      obtain ⟨_, gz, hmk⟩ := evalResult_bind_ok_iff.mp r8
      obtain ⟨hwx0, hrx0⟩ := evalRealExpr_sound hO hx0 ex0
      obtain ⟨hwy0, hry0⟩ := evalRealExpr_sound hO hy0 ey0
      obtain ⟨hwz0, hrz0⟩ := evalRealExpr_sound hO hz0 ez0
      obtain ⟨hwx1, hrx1⟩ := evalRealExpr_sound hO hx1 ex1
      obtain ⟨hwy1, hry1⟩ := evalRealExpr_sound hO hy1 ey1
      obtain ⟨hwz1, hrz1⟩ := evalRealExpr_sound hO hz1 ez1
      have hltx := hO.ltR_sound (evalResult_guard_ok_iff.mp gx) hrx0 hrx1
      have hlty := hO.ltR_sound (evalResult_guard_ok_iff.mp gy) hry0 hry1
      have hltz := hO.ltR_sound (evalResult_guard_ok_iff.mp gz) hrz0 hrz1
      exact ⟨hwx0, hwy0, hwz0, hwx1, hwy1, hwz1, hltx, hlty, hltz,
        hO.mkBox3_sound hmk hrx0 hry0 hrz0 hrx1 hry1 hrz1 hltx hlty hltz⟩
    | _, _, _, .cylZ hcx hcy hr hz0 hz1, _, hEval => by
      obtain ⟨rcx, ecx, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨rcy, ecy, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨rr, er, r3⟩ := evalResult_bind_ok_iff.mp r2
      obtain ⟨rz0, ez0, r4⟩ := evalResult_bind_ok_iff.mp r3
      obtain ⟨rz1, ez1, r5⟩ := evalResult_bind_ok_iff.mp r4
      obtain ⟨_, gr, r6⟩ := evalResult_bind_ok_iff.mp r5
      obtain ⟨_, gz, hmk⟩ := evalResult_bind_ok_iff.mp r6
      obtain ⟨hwcx, hrcx⟩ := evalRealExpr_sound hO hcx ecx
      obtain ⟨hwcy, hrcy⟩ := evalRealExpr_sound hO hcy ecy
      obtain ⟨hwr, hrr⟩ := evalRealExpr_sound hO hr er
      obtain ⟨hwz0, hrz0⟩ := evalRealExpr_sound hO hz0 ez0
      obtain ⟨hwz1, hrz1⟩ := evalRealExpr_sound hO hz1 ez1
      have hposr := hO.ltR_sound (evalResult_guard_ok_iff.mp gr) (hO.ofRat_sound 0) hrr
      have hltz := hO.ltR_sound (evalResult_guard_ok_iff.mp gz) hrz0 hrz1
      exact ⟨hwcx, hwcy, hwr, hwz0, hwz1, hposr, hltz,
        hO.mkCylZ_sound hmk hrcx hrcy hrr hrz0 hrz1 hposr hltz⟩
    | _, _, _, .coneZ hcx hcy hr0 hr1 hz0 hz1, _, hEval => by
      obtain ⟨rcx, ecx, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨rcy, ecy, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨rr0, er0, r3⟩ := evalResult_bind_ok_iff.mp r2
      obtain ⟨rr1, er1, r4⟩ := evalResult_bind_ok_iff.mp r3
      obtain ⟨rz0, ez0, r5⟩ := evalResult_bind_ok_iff.mp r4
      obtain ⟨rz1, ez1, r6⟩ := evalResult_bind_ok_iff.mp r5
      obtain ⟨rSum, eSum, r7⟩ := evalResult_bind_ok_iff.mp r6
      obtain ⟨_, gr0, r8⟩ := evalResult_bind_ok_iff.mp r7
      obtain ⟨_, gr1, r9⟩ := evalResult_bind_ok_iff.mp r8
      obtain ⟨_, gSum, r10⟩ := evalResult_bind_ok_iff.mp r9
      obtain ⟨_, gz, hmk⟩ := evalResult_bind_ok_iff.mp r10
      obtain ⟨hwcx, hrcx⟩ := evalRealExpr_sound hO hcx ecx
      obtain ⟨hwcy, hrcy⟩ := evalRealExpr_sound hO hcy ecy
      obtain ⟨hwr0, hrr0⟩ := evalRealExpr_sound hO hr0 er0
      obtain ⟨hwr1, hrr1⟩ := evalRealExpr_sound hO hr1 er1
      obtain ⟨hwz0, hrz0⟩ := evalRealExpr_sound hO hz0 ez0
      obtain ⟨hwz1, hrz1⟩ := evalRealExpr_sound hO hz1 ez1
      have hrSum := hO.addR_sound eSum hrr0 hrr1
      have hnn0 := hO.leR_sound (evalResult_guard_ok_iff.mp gr0) (hO.ofRat_sound 0) hrr0
      have hnn1 := hO.leR_sound (evalResult_guard_ok_iff.mp gr1) (hO.ofRat_sound 0) hrr1
      have hposS := hO.ltR_sound (evalResult_guard_ok_iff.mp gSum) (hO.ofRat_sound 0) hrSum
      have hltz := hO.ltR_sound (evalResult_guard_ok_iff.mp gz) hrz0 hrz1
      exact ⟨hwcx, hwcy, hwr0, hwr1, hwz0, hwz1, hnn0, hnn1, hposS, hltz,
        hO.mkConeZ_sound hmk hrcx hrcy hrr0 hrr1 hrz0 hrz1 hnn0 hnn1 hposS hltz⟩
    | _, _, _, .sphere hcx hcy hcz hr, _, hEval => by
      obtain ⟨rcx, ecx, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨rcy, ecy, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨rcz, ecz, r3⟩ := evalResult_bind_ok_iff.mp r2
      obtain ⟨rr, er, r4⟩ := evalResult_bind_ok_iff.mp r3
      obtain ⟨_, gr, hmk⟩ := evalResult_bind_ok_iff.mp r4
      obtain ⟨hwcx, hrcx⟩ := evalRealExpr_sound hO hcx ecx
      obtain ⟨hwcy, hrcy⟩ := evalRealExpr_sound hO hcy ecy
      obtain ⟨hwcz, hrcz⟩ := evalRealExpr_sound hO hcz ecz
      obtain ⟨hwr, hrr⟩ := evalRealExpr_sound hO hr er
      have hposr := hO.ltR_sound (evalResult_guard_ok_iff.mp gr) (hO.ofRat_sound 0) hrr
      exact ⟨hwcx, hwcy, hwcz, hwr, hposr, hO.mkSphere_sound hmk hrcx hrcy hrcz hrr hposr⟩
    | _, _, _, @GExprRel.extrudePolyZ _ _ _ _ vs2 _ _ _ _ hvs hz0 hz1, _, hEval => by
      obtain ⟨rvs, evs, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨rz0, ez0, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨rz1, ez1, r3⟩ := evalResult_bind_ok_iff.mp r2
      obtain ⟨_, gLen, r4⟩ := evalResult_bind_ok_iff.mp r3
      obtain ⟨_, gz, hmk⟩ := evalResult_bind_ok_iff.mp r4
      obtain ⟨hlenEq, hwall, hfor⟩ := evalPt2ExprList_sound hO hvs evs
      obtain ⟨hwz0, hrz0⟩ := evalRealExpr_sound hO hz0 ez0
      obtain ⟨hwz1, hrz1⟩ := evalRealExpr_sound hO hz1 ez1
      have hge3 : 3 ≤ vs2.length := by
        have h3 := of_decide_eq_true (evalResult_guard_ok_iff.mp gLen); omega
      have hltz := hO.ltR_sound (evalResult_guard_ok_iff.mp gz) hrz0 hrz1
      exact ⟨hwall, hge3, hwz0, hwz1, hltz,
        hO.mkExtrudePolyZ_sound hmk hfor (by simp [hge3]) hrz0 hrz1 hltz⟩
    | _, _, _, .csg h1 h2, _, hEval => by
      obtain ⟨sA, hA, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨sB, hB, hC⟩ := evalResult_bind_ok_iff.mp r1
      have hwA := eval_sound_aux hO h1 hA
      have hwB := eval_sound_aux hO h2 hB
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun A hRA => wp_mono _ (fun B hRB => hO.evalCsg_sound hC hRA hRB) hwB) hwA
    | _, _, _, .unionAll hxs, _, hEval => by
      obtain ⟨ss, hss, hU⟩ := evalResult_bind_ok_iff.mp hEval
      dsimp only [Query.Ref.wp]
      exact wpSetList_mono_loc _ (fun sets hFor => evalUnionList_sound hO hFor hU)
        (evalSetList_sound_aux hO hxs hss)
    | _, _, _, .thePoint2D hcs hk, _, hEval => by
      obtain ⟨ecs, hecs, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨ptV, hpt, hkEval⟩ := evalResult_bind_ok_iff.mp r1
      have hEcsRel := evalPred2DList_sound hO hcs hecs
      obtain ⟨ptD, hptRep, hHolds, hUniq⟩ := hO.solveThePoint2D_sound hpt hEcsRel
      exact ⟨ptD, hHolds, hUniq, eval_sound_aux hO (hk ptV ptD hptRep) hkEval⟩
    | _, _, _, @GExprRel.forEachPoint2D _ _ _ _ _ _ body2 hcs hbody, _, hEval => by
      obtain ⟨ecs, hecs, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨ptsV, hpts, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨ss, hss, hU⟩ := evalResult_bind_ok_iff.mp r2
      have hEcsRel := evalPred2DList_sound hO hcs hecs
      obtain ⟨ptsD, hPtsRel, hNodup, hMem⟩ := hO.solveForEachPoint2D_sound hpts hEcsRel
      refine ⟨ptsD, hNodup, hMem, ?_⟩
      have hSeq := seqWp_of_mapEvalResult (RelA := Represents RepR RepS gPt2) (RelB := RepS)
        (fun pV pD s hRep hEv => eval_sound_aux hO (hbody pV pD hRep) hEv) hPtsRel hss
      exact seqWp_mono_loc (step := fun p Q => Query.Ref.wp (body2 p) Q)
        (fun p _ _ himpl h => wp_mono (body2 p) himpl h) ptsD
        (fun sets hFor => evalUnionList_sound hO hFor hU) hSeq
    | _, _, _, .theSolve hsys hk, _, hEval => by
      obtain ⟨esys, hesys, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨xsV, hxs, hkEval⟩ := evalResult_bind_ok_iff.mp r1
      have hEsysRel := evalPolySystem_sound hO hsys hesys
      obtain ⟨xsD, hxsRep, hHolds, hUniq⟩ := hO.solveTheSystem_sound hxs hEsysRel
      exact ⟨xsD, hHolds, hUniq, eval_sound_aux hO (hk xsV xsD hxsRep) hkEval⟩
    | _, _, _, @GExprRel.forEachSolve _ _ _ k _ _ _ body2 hsys hbody, _, hEval => by
      obtain ⟨esys, hesys, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨solsV, hsols, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨ss, hss, hU⟩ := evalResult_bind_ok_iff.mp r2
      have hEsysRel := evalPolySystem_sound hO hsys hesys
      obtain ⟨solsD, hSolsRel, hNodup, hMem⟩ := hO.solveForEachSystem_sound hsols hEsysRel
      refine ⟨solsD, hNodup, hMem, ?_⟩
      have hSeq := seqWp_of_mapEvalResult (RelA := Represents RepR RepS (gVecR k)) (RelB := RepS)
        (fun xsV xsD s hRep hEv => eval_sound_aux hO (hbody xsV xsD hRep) hEv) hSolsRel hss
      exact seqWp_mono_loc (step := fun xs Q => Query.Ref.wp (body2 xs) Q)
        (fun xs _ _ himpl h => wp_mono (body2 xs) himpl h) solsD
        (fun sets hFor => evalUnionList_sound hO hFor hU) hSeq
    | _, _, _, .theTouchLine ha hb hk, _, hEval => by
      obtain ⟨sA, hA, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨sB, hB, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨segV, hSeg, hkEval⟩ := evalResult_bind_ok_iff.mp r2
      have hwA := eval_sound_aux hO ha hA
      have hwB := eval_sound_aux hO hb hB
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun A hRA => wp_mono _ (fun B hRB =>
        let ⟨segD, hSegRep, hTL, hUniq⟩ := hO.findTheTouchLine_sound hSeg hRA hRB
        ⟨segD, hTL, hUniq, eval_sound_aux hO (hk segV segD hSegRep) hkEval⟩) hwB) hwA
    | _, _, _, .theTouchFace ha hb hk, _, hEval => by
      obtain ⟨sA, hA, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨sB, hB, r2⟩ := evalResult_bind_ok_iff.mp r1
      obtain ⟨fV, hF, hkEval⟩ := evalResult_bind_ok_iff.mp r2
      have hwA := eval_sound_aux hO ha hA
      have hwB := eval_sound_aux hO hb hB
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun A hRA => wp_mono _ (fun B hRB =>
        let ⟨F, hFRep, hTF, hUniq⟩ := hO.findTheTouchFace_sound hF hRA hRB
        ⟨F, hTF, hUniq, eval_sound_aux hO (hk fV F hFRep) hkEval⟩) hwB) hwA
    | _, _, _, .topFace hs hk, _, hEval => by
      obtain ⟨sA, hA, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨fV, hF, hkEval⟩ := evalResult_bind_ok_iff.mp r1
      have hwA := eval_sound_aux hO hs hA
      dsimp only [Query.Ref.wp]
      exact wp_mono _ (fun A hRA =>
        let ⟨F, hFRep, hTF, hUniq⟩ := hO.findTopFace_sound hF hRA
        ⟨F, hTF, hUniq, eval_sound_aux hO (hk fV F hFRep) hkEval⟩) hwA

  private theorem evalSetList_sound_aux {R S : Type} {O : EvalOracle R S}
      {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
      (hO : O.Sound RepR RepS) :
      ∀ {xsV : List (GExpr (ValRep R S) .set)} {xsD : List (GExpr GTy.denote .set)},
        GExprListRel (Represents RepR RepS) xsV xsD →
        ∀ {ss : List S}, evalSetList O xsV = .ok ss →
          wpSetList xsD (fun sets => ListRel RepS ss sets)
    | _, _, .nil, _, hEval => by cases hEval; exact .nil
    | _, _, .cons he hrest, _, hEval => by
      obtain ⟨s, hs, r1⟩ := evalResult_bind_ok_iff.mp hEval
      obtain ⟨ss', hss', hok⟩ := evalResult_bind_ok_iff.mp r1
      cases hok
      have hwe := eval_sound_aux hO he hs
      have hwrest := evalSetList_sound_aux hO hrest hss'
      exact wp_mono _ (fun S0 hS0 =>
        wpSetList_mono_loc _ (fun Ss hSs => .cons hS0 hSs) hwrest) hwe
end

/-- **Master v0.2 Structural Soundness Theorem**: if `eval O eV = .ok v` for a well-formed PHOAS
term pair `(eV, eD)`, then `wp eD (Represents RepR RepS t v)` holds over `CReal` / `Set3`. -/
theorem eval_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {t : GTy} {eV : GExpr (ValRep R S) t} {eD : GExpr GTy.denote t}
    (hRel : GExprRel (Represents RepR RepS) eV eD)
    {v : ValRep R S t} (hEval : eval O eV = .ok v) :
    Query.Ref.wp eD (Represents RepR RepS t v) :=
  eval_sound_aux hO hRel hEval

/-- Strictly-positive inductive `Wp` corollary of `eval_sound`. -/
theorem eval_sound_Wp {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {t : GTy} {eV : GExpr (ValRep R S) t} {eD : GExpr GTy.denote t}
    (hRel : GExprRel (Represents RepR RepS) eV eD)
    {v : ValRep R S t} (hEval : eval O eV = .ok v) :
    Wp eD (Represents RepR RepS t v) :=
  (wp_iff_Wp eD _).mp (eval_sound hO hRel hEval)

/-- Closed-program soundness: `eval O (prog _) = .ok v → wp (prog GTy.denote) (Represents v)`. -/
theorem eval_closed_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {t : GTy} (prog : ClosedGExpr t) (hWf : ClosedGExprWf prog)
    {v : ValRep R S t} (hEval : eval O (prog (ValRep R S)) = .ok v) :
    Query.Ref.wp (prog GTy.denote) (Represents RepR RepS t v) :=
  eval_sound hO (hWf (ValRep R S) GTy.denote (Represents RepR RepS)) hEval

/-- Parametric-program soundness: `eval O (prog _ pV) = .ok B → wp (prog GTy.denote pD) (RepS B)`
for any scalar witness `RepR pV pD`. -/
theorem eval_param_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    (prog : ParamGExpr .real .set) (hWf : ParamGExprWf prog)
    {pV : R} {pD : CReal} (hp : RepR pV pD)
    {B : S} (hEval : eval O (prog (ValRep R S) pV) = .ok B) :
    Query.Ref.wp (prog GTy.denote pD) (RepS B) :=
  eval_sound hO (hWf (ValRep R S) GTy.denote (Represents RepR RepS) pV pD hp) hEval

/-- Rational-sample validity certification: evaluating `prog` at rational sample `q` to a solid
`B` passing `hasNonEmptyInterior` certifies `ValidAt (prog GTy.denote) (CReal.ofRat q)`. -/
theorem eval_param_rat_validAt {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    (prog : ParamGExpr .real .set) (hWf : ParamGExprWf prog)
    (q : Rat) {B : S}
    (hEval : eval O (prog (ValRep R S) (O.ofRat q)) = .ok B)
    (hInt : O.hasNonEmptyInterior B = true) :
    ValidAt (prog GTy.denote) (CReal.ofRat q) :=
  wp_mono _ (fun _S_sem hRep => hO.hasNonEmptyInterior_sound hInt hRep)
    (eval_param_sound hO prog hWf (hO.ofRat_sound q) hEval)

/-- **Decomposed `theSolve` Soundness** (bridging `eval` + `DecomposeSound`): evaluating
`theSolve` on `(decomposeSystem sys).reconstructSys` certifies `wp (.theSolve sysD kD)`. -/
theorem eval_theSolve_decompose_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS) {k : Nat} {b : GTy}
    {sysV : PolySystem (ValRep R S) k} {sysD : PolySystem GTy.denote k}
    {kV : ValRep R S (gVecR k) → GExpr (ValRep R S) b}
    {kD : (gVecR k).denote → GExpr GTy.denote b}
    (hDecompRel : PolySystemRel (Represents RepR RepS)
      (decomposeSystem sysV).reconstructSys (decomposeSystem sysD).reconstructSys)
    (hK : ∀ xsV xsD, Represents RepR RepS (gVecR k) xsV xsD →
      GExprRel (Represents RepR RepS) (kV xsV) (kD xsD))
    {v : ValRep R S b}
    (hEval : eval O (.theSolve (decomposeSystem sysV).reconstructSys kV) = .ok v) :
    Query.Ref.wp (.theSolve sysD kD) (Represents RepR RepS b v) :=
  (wp_theSolve_decompose_iff sysD kD _).mpr (eval_sound hO (.theSolve hDecompRel hK) hEval)

/-- **Decomposed `forEachSolve` Soundness** (bridging `eval` + `DecomposeSound`): evaluating
`forEachSolve` on `(decomposeSystem sys).reconstructSys` certifies `wp (.forEachSolve sysD)`. -/
theorem eval_forEachSolve_decompose_sound {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS) {k : Nat}
    {sysV : PolySystem (ValRep R S) k} {sysD : PolySystem GTy.denote k}
    {bodyV : ValRep R S (gVecR k) → GExpr (ValRep R S) .set}
    {bodyD : (gVecR k).denote → GExpr GTy.denote .set}
    (hDecompRel : PolySystemRel (Represents RepR RepS)
      (decomposeSystem sysV).reconstructSys (decomposeSystem sysD).reconstructSys)
    (hBody : ∀ xsV xsD, Represents RepR RepS (gVecR k) xsV xsD →
      GExprRel (Represents RepR RepS) (bodyV xsV) (bodyD xsD))
    {sOut : S}
    (hEval : eval O (.forEachSolve (decomposeSystem sysV).reconstructSys bodyV) = .ok sOut) :
    Query.Ref.wp (.forEachSolve sysD bodyD) (RepS sOut) :=
  (wp_forEachSolve_decompose_iff sysD bodyD _).mpr
    (eval_sound hO (.forEachSolve hDecompRel hBody) hEval)

/-! ## 6. `#validRange` Cell-Wide Soundness Corollaries (`eval_param_sound` + `ValidRangeBridge`) -/

/-- **0-Root Cell Soundness**: a single certified evaluation at any rational `q` certifies
`ValidAt (prog GTy.denote) p` for EVERY real parameter `p : CReal`. -/
theorem eval_validRange_cell_empty {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    (polys : List FmpzPoly) (prog : ParamGExpr .real .set) (hWf : ParamGExprWf prog)
    (hB : BarrierOk polys (prog GTy.denote))
    (hPart : RealRootPartition (polyProdList polys) [] [])
    (q : Rat) {B : S}
    (hEval : eval O (prog (ValRep R S) (O.ofRat q)) = .ok B)
    (hInt : O.hasNonEmptyInterior B = true) :
    ∀ p : CReal, ValidAt (prog GTy.denote) p := by
  have hqValid := eval_param_rat_validAt hO prog hWf q hEval hInt
  intro p
  exact (validRange_cell_iff_empty polys (prog GTy.denote) hB hPart q p).mpr hqValid

/-- **Leftmost Cell Soundness `(-∞, roots[0])`**: certified evaluation at `q ≤ (ivals[0]).1`
certifies `ValidAt` across the entire open ray `(-∞, roots[0])`. -/
theorem eval_validRange_cell_left {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    (polys : List FmpzPoly) (prog : ParamGExpr .real .set) (hWf : ParamGExprWf prog)
    (hB : BarrierOk polys (prog GTy.denote))
    {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition (polyProdList polys) ivals roots)
    (h0 : 0 < ivals.length)
    (q : Rat) (hq : q ≤ (ivals[0]'h0).1) {B : S}
    (hEval : eval O (prog (ValRep R S) (O.ofRat q)) = .ok B)
    (hInt : O.hasNonEmptyInterior B = true) :
    ∀ p : CReal, p < roots[0]'(hPart.len_eq ▸ h0) → ValidAt (prog GTy.denote) p := by
  have hqValid := eval_param_rat_validAt hO prog hWf q hEval hInt
  intro p hp
  exact (validRange_cell_iff_left polys (prog GTy.denote) hB hPart h0 q hq p hp).mpr hqValid

/-- **Interior Bounded Cell Soundness `(roots[i], roots[i+1])`**: certified evaluation at any
rational sample `(ivals[i]).2 ≤ q ≤ (ivals[i+1]).1` certifies `ValidAt` across the whole cell. -/
theorem eval_validRange_cell_mid {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    (polys : List FmpzPoly) (prog : ParamGExpr .real .set) (hWf : ParamGExprWf prog)
    (hB : BarrierOk polys (prog GTy.denote))
    {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition (polyProdList polys) ivals roots)
    {i : Nat} (hi0 : i < ivals.length) (hi1 : i + 1 < ivals.length)
    (q : Rat) (hqLo : (ivals[i]'hi0).2 ≤ q) (hqHi : q ≤ (ivals[i + 1]'hi1).1) {B : S}
    (hEval : eval O (prog (ValRep R S) (O.ofRat q)) = .ok B)
    (hInt : O.hasNonEmptyInterior B = true) :
    ∀ p : CReal,
      roots[i]'(hPart.len_eq ▸ hi0) < p →
      p < roots[i + 1]'(hPart.len_eq ▸ hi1) →
      ValidAt (prog GTy.denote) p := by
  have hqValid := eval_param_rat_validAt hO prog hWf q hEval hInt
  intro p hlo hhi
  exact (validRange_cell_iff_mid polys (prog GTy.denote) hB hPart hi0 hi1 q hqLo hqHi p hlo hhi).mpr
    hqValid

/-- **Interior Midpoint Specialization**: automatically evaluates at the canonical midpoint
`((ivals[i]).2 + (ivals[i+1]).1) / 2` between adjacent isolating brackets. -/
theorem eval_validRange_cell_mid_midpoint {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    (polys : List FmpzPoly) (prog : ParamGExpr .real .set) (hWf : ParamGExprWf prog)
    (hB : BarrierOk polys (prog GTy.denote))
    {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition (polyProdList polys) ivals roots)
    {i : Nat} (hi0 : i < ivals.length) (hi1 : i + 1 < ivals.length)
    {B : S}
    (hEval : eval O (prog (ValRep R S)
      (O.ofRat (((ivals[i]'hi0).2 + (ivals[i + 1]'hi1).1) / 2))) = .ok B)
    (hInt : O.hasNonEmptyInterior B = true) :
    ∀ p : CReal,
      roots[i]'(hPart.len_eq ▸ hi0) < p →
      p < roots[i + 1]'(hPart.len_eq ▸ hi1) →
      ValidAt (prog GTy.denote) p := by
  have hsep := hPart.disjoint_asc i (i + 1) hi0 hi1 (Nat.lt_succ_self i)
  exact eval_validRange_cell_mid hO polys prog hWf hB hPart hi0 hi1
    (((ivals[i]'hi0).2 + (ivals[i + 1]'hi1).1) / 2) (by grind) (by grind) hEval hInt

/-- **Rightmost Cell Soundness `(roots[last], +∞)`**: certified evaluation at `q ≥ (ivals[last]).2`
certifies `ValidAt` across the entire open ray `(roots[last], +∞)`. -/
theorem eval_validRange_cell_right {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    (polys : List FmpzPoly) (prog : ParamGExpr .real .set) (hWf : ParamGExprWf prog)
    (hB : BarrierOk polys (prog GTy.denote))
    {ivals : List (Rat × Rat)} {roots : List CReal}
    (hPart : RealRootPartition (polyProdList polys) ivals roots)
    (hpos : 0 < ivals.length)
    (q : Rat) (hq : (ivals[ivals.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).2 ≤ q) {B : S}
    (hEval : eval O (prog (ValRep R S) (O.ofRat q)) = .ok B)
    (hInt : O.hasNonEmptyInterior B = true) :
    ∀ p : CReal,
      roots[roots.length - 1]'(Nat.sub_lt (hPart.len_eq ▸ hpos) Nat.zero_lt_one) < p →
      ValidAt (prog GTy.denote) p := by
  have hqValid := eval_param_rat_validAt hO prog hWf q hEval hInt
  intro p hp
  exact (validRange_cell_iff_right polys (prog GTy.denote) hB hPart hpos q hq p hp).mpr hqValid

end

/-! ## 7. Verified C0 `ConstraintsSolve` Backend Bridges (`lineLine`, `lineCircle`, `circle`) -/

@[expose] public section

/-- Enumerate the `0`, `1`, or `2` quadratic-extension points encoded by `QuadPairRat`. -/
def quadPairToList : QuadPairRat → List QuadPt2Rat
  | .empty => []
  | .one x y => [⟨x, 0, y, 0, 0⟩]
  | .two base => [base, base.conj]

/-- Rational halfspace / orientation filter decidable via verified `bq_eval_line_sgn_quad_rat`. -/
inductive RatLinearFilter where
  | gt (a b c : Rat)
  | ge (a b c : Rat)
  | lt (a b c : Rat)
  | le (a b c : Rat)
  | leftOf (px py qx qy : Rat)
  deriving DecidableEq

/-- Semantic `Pred2D GTy.denote` corresponding to a `RatLinearFilter`. -/
def RatLinearFilter.toPred2D : RatLinearFilter → Pred2D GTy.denote
  | .gt a b c => .halfspaceGt (.rat a) (.rat b) (.rat c)
  | .ge a b c => .halfspaceGe (.rat a) (.rat b) (.rat c)
  | .lt a b c => .halfspaceLt (.rat a) (.rat b) (.rat c)
  | .le a b c => .halfspaceLe (.rat a) (.rat b) (.rat c)
  | .leftOf px py qx qy => .leftOf (.rat px, .rat py) (.rat qx, .rat qy)

/-- Exact Boolean filter evaluated by `bq_eval_line_sgn_quad_rat` (`evalLineSgnQuadRat`). -/
def RatLinearFilter.checkQuad (f : RatLinearFilter) (pt : QuadPt2Rat) : Bool :=
  match f with
  | .gt a b c => decide (evalLineSgnQuadRat pt a b c = 1)
  | .ge a b c => decide (evalLineSgnQuadRat pt a b c ≠ -1)
  | .lt a b c => decide (evalLineSgnQuadRat pt a b c = -1)
  | .le a b c => decide (evalLineSgnQuadRat pt a b c ≠ 1)
  | .leftOf px py qx qy =>
    decide (evalLineSgnQuadRat pt (py - qy) (qx - px) (px * qy - py * qx) = 1)

/-- Check all rational linear filters simultaneously on a quadratic-extension point. -/
def checkQuadAllFilters (fs : List RatLinearFilter) (pt : QuadPt2Rat) : Bool :=
  fs.all (fun f => f.checkQuad pt)

end

public section

theorem quadPt2CReal_of_zero_rad (x y : Rat) :
    QuadPt2CReal ⟨x, 0, y, 0, 0⟩ = (CReal.ofRat x, CReal.ofRat y) := by
  unfold QuadPt2CReal
  simp only [CReal.ofRat_zero, CReal.zero_mul, CReal.add_zero]

theorem quadPairToList_mem_iff (res : QuadPairRat) (p : CReal × CReal) :
    p ∈ (quadPairToList res).map QuadPt2CReal ↔ QuadPairCRealSet res p := by
  cases res with
  | empty => simp [quadPairToList, QuadPairCRealSet]
  | one x y =>
    simp only [quadPairToList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, QuadPairCRealSet, quadPt2CReal_of_zero_rad]
  | two base =>
    simp [quadPairToList, QuadPairCRealSet]

/-- Verified C0 `bq_solve_line_line_rat` (`lineLineSolRat`) discharges `solveThePoint2D_sound`. -/
theorem eval_lineLineSolRat_thePoint2D_sound {a1 b1 c1 a2 b2 c2 x y : Rat}
    (hsol : lineLineSolRat a1 b1 c1 a2 b2 c2 = some (x, y)) :
    let cs : List (Pred2D GTy.denote) :=
      [.lineEq (.rat a1) (.rat b1) (.rat c1), .lineEq (.rat a2) (.rat b2) (.rat c2)]
    Pred2D.allHolds cs (CReal.ofRat x, CReal.ofRat y) ∧
    ∀ q : CReal × CReal, Pred2D.allHolds cs q → q = (CReal.ofRat x, CReal.ofRat y) := by
  intro cs
  have hiff := lineLineSolRat_pred2D_iff hsol
  constructor
  · intro c hc
    have hboth := (hiff (CReal.ofRat x, CReal.ofRat y)).mpr rfl
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  · intro q hq
    exact (hiff q).mp ⟨hq _ (by simp [cs]), hq _ (by simp [cs])⟩

/-- Verified C0 `bq_solve_line_circle_rat` (`lineCircleSolRat`) discharges
`solveForEachPoint2D_sound` with certified `Nodup` and non-negative radicands. -/
theorem eval_lineCircleSolRat_forEachPoint2D_sound {a b c cx cy r : Rat} {res : QuadPairRat}
    (hr : 0 ≤ r) (hsol : lineCircleSolRat a b c cx cy (r * r) = some res) :
    let cs : List (Pred2D GTy.denote) :=
      [.lineEq (.rat a) (.rat b) (.rat c), .circleEq (.rat cx) (.rat cy) (.rat r)]
    let pts := (quadPairToList res).map QuadPt2CReal
    pts.Nodup ∧
    (∀ pt ∈ quadPairToList res, 0 ≤ pt.rad) ∧
    (∀ p : CReal × CReal, p ∈ pts ↔ Pred2D.allHolds cs p) := by
  intro cs pts
  have hiff := lineCircleSolRat_pred2D_iff hr hsol
  refine ⟨?_, ?_, ?_⟩
  · cases res with
    | empty => simp [pts, quadPairToList]
    | one x y => simp [pts, quadPairToList]
    | two base =>
      have hne := (lineCircleSolRat_rad_pos hsol).2
      simp [pts, quadPairToList, hne]
  · cases res with
    | empty => intro _ h; cases h
    | one x y => intro pt h; simp [quadPairToList] at h; subst h; exact Rat.le_refl
    | two base =>
      have hpos := (lineCircleSolRat_rad_pos hsol).1
      intro pt h; simp [quadPairToList] at h
      rcases h with rfl | rfl
      · exact Rat.le_of_lt hpos
      · exact Rat.le_of_lt hpos
  · intro p
    rw [quadPairToList_mem_iff, hiff]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    · intro hall
      exact ⟨hall _ (by simp [cs]), hall _ (by simp [cs])⟩

/-- Verified C0 `bq_solve_circle_circle_rat` (`circleCircleSolRat`) discharges
`solveForEachPoint2D_sound` with certified `Nodup` and non-negative radicands. -/
theorem eval_circleCircleSolRat_forEachPoint2D_sound {cx1 cy1 r1 cx2 cy2 r2 : Rat}
    {res : QuadPairRat} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hsol : circleCircleSolRat cx1 cy1 (r1 * r1) cx2 cy2 (r2 * r2) = some res) :
    let cs : List (Pred2D GTy.denote) :=
      [.circleEq (.rat cx1) (.rat cy1) (.rat r1), .circleEq (.rat cx2) (.rat cy2) (.rat r2)]
    let pts := (quadPairToList res).map QuadPt2CReal
    pts.Nodup ∧
    (∀ pt ∈ quadPairToList res, 0 ≤ pt.rad) ∧
    (∀ p : CReal × CReal, p ∈ pts ↔ Pred2D.allHolds cs p) := by
  intro cs pts
  have hiff := circleCircleSolRat_pred2D_iff hr1 hr2 hsol
  refine ⟨?_, ?_, ?_⟩
  · cases res with
    | empty => simp [pts, quadPairToList]
    | one x y => simp [pts, quadPairToList]
    | two base =>
      have hne := (circleCircleSolRat_rad_pos hsol).2
      simp [pts, quadPairToList, hne]
  · cases res with
    | empty => intro _ h; cases h
    | one x y => intro pt h; simp [quadPairToList] at h; subst h; exact Rat.le_refl
    | two base =>
      have hpos := (circleCircleSolRat_rad_pos hsol).1
      intro pt h; simp [quadPairToList] at h
      rcases h with rfl | rfl
      · exact Rat.le_of_lt hpos
      · exact Rat.le_of_lt hpos
  · intro p
    rw [quadPairToList_mem_iff, hiff]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    · intro hall
      exact ⟨hall _ (by simp [cs]), hall _ (by simp [cs])⟩

/-- Single rational halfspace / `leftOf` filter certified by `bq_eval_line_sgn_quad_rat`. -/
theorem ratLinearFilter_checkQuad_iff (f : RatLinearFilter) {pt : QuadPt2Rat}
    (hrad : 0 ≤ pt.rad) :
    f.checkQuad pt = true ↔ f.toPred2D.holds (QuadPt2CReal pt) := by
  cases f with
  | gt a b c =>
    simpa [RatLinearFilter.checkQuad, RatLinearFilter.toPred2D] using
      evalLineSgnQuadRat_halfspaceGt_iff hrad a b c
  | ge a b c =>
    simpa [RatLinearFilter.checkQuad, RatLinearFilter.toPred2D] using
      evalLineSgnQuadRat_halfspaceGe_iff hrad a b c
  | lt a b c =>
    simpa [RatLinearFilter.checkQuad, RatLinearFilter.toPred2D] using
      evalLineSgnQuadRat_halfspaceLt_iff hrad a b c
  | le a b c =>
    simpa [RatLinearFilter.checkQuad, RatLinearFilter.toPred2D] using
      evalLineSgnQuadRat_halfspaceLe_iff hrad a b c
  | leftOf px py qx qy =>
    simpa [RatLinearFilter.checkQuad, RatLinearFilter.toPred2D] using
      evalLineSgnQuadRat_leftOf_iff hrad px py qx qy

/-- Conjunction of rational linear filters certified by `bq_eval_line_sgn_quad_rat`. -/
theorem checkQuadAllFilters_iff (fs : List RatLinearFilter) {pt : QuadPt2Rat}
    (hrad : 0 ≤ pt.rad) :
    checkQuadAllFilters fs pt = true ↔
      Pred2D.allHolds (fs.map RatLinearFilter.toPred2D) (QuadPt2CReal pt) := by
  unfold checkQuadAllFilters Pred2D.allHolds
  rw [List.all_eq_true]
  constructor
  · intro hall c hc
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
    exact (ratLinearFilter_checkQuad_iff f hrad).mp (hall f hf)
  · intro hall f hf
    exact (ratLinearFilter_checkQuad_iff f hrad).mpr
      (hall f.toPred2D (List.mem_map.mpr ⟨f, hf, rfl⟩))

/-- Filtering a certified quadratic candidate list by `checkQuadAllFilters` preserves `Nodup` and
decides exact membership in `csBase ++ fs.map toPred2D`. -/
theorem filterQuadPts_sound {csBase : List (Pred2D GTy.denote)} {cands : List QuadPt2Rat}
    (fs : List RatLinearFilter)
    (hNd : (cands.map QuadPt2CReal).Nodup)
    (hRad : ∀ pt ∈ cands, 0 ≤ pt.rad)
    (hBase : ∀ p : CReal × CReal, p ∈ cands.map QuadPt2CReal ↔ Pred2D.allHolds csBase p) :
    let kept := cands.filter (checkQuadAllFilters fs)
    let csAll := csBase ++ fs.map RatLinearFilter.toPred2D
    (kept.map QuadPt2CReal).Nodup ∧
    (∀ p : CReal × CReal, p ∈ kept.map QuadPt2CReal ↔ Pred2D.allHolds csAll p) := by
  intro kept csAll
  have hsub : ∀ {l : List QuadPt2Rat}, (l.map QuadPt2CReal).Nodup →
      ((l.filter (checkQuadAllFilters fs)).map QuadPt2CReal).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.filter_cons]
      cases hcx : checkQuadAllFilters fs x
      · exact ih hnd.2
      · simp only [ite_true, List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
        obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
        exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, heq⟩
  refine ⟨hsub hNd, ?_⟩
  intro p
  constructor
  · intro hp
    obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hmem, hchk⟩ := List.mem_filter.mp hpt
    have h1 := (hBase (QuadPt2CReal pt)).mp (List.mem_map.mpr ⟨pt, hmem, rfl⟩)
    have h2 := (checkQuadAllFilters_iff fs (hRad pt hmem)).mp hchk
    intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact h1 c hc1
    · exact h2 c hc2
  · intro hall
    have h1 : Pred2D.allHolds csBase p := fun c hc => hall c (List.mem_append.mpr (Or.inl hc))
    have h2 : Pred2D.allHolds (fs.map RatLinearFilter.toPred2D) p :=
      fun c hc => hall c (List.mem_append.mpr (Or.inr hc))
    obtain ⟨pt, hmem, rfl⟩ := List.mem_map.mp ((hBase p).mpr h1)
    have hchk := (checkQuadAllFilters_iff fs (hRad pt hmem)).mpr h2
    exact List.mem_map.mpr ⟨pt, List.mem_filter.mpr ⟨hmem, hchk⟩, rfl⟩

/-- When `cands.filter (checkQuadAllFilters fs) = [pt]`, `QuadPt2CReal pt` is certified as the
unique exact solution of `csBase ++ fs.map toPred2D` (discharging `thePoint2D`!). -/
theorem filterQuadPts_unique_sound {csBase : List (Pred2D GTy.denote)} {cands : List QuadPt2Rat}
    {pt : QuadPt2Rat} (fs : List RatLinearFilter)
    (hNd : (cands.map QuadPt2CReal).Nodup)
    (hRad : ∀ q ∈ cands, 0 ≤ q.rad)
    (hBase : ∀ p : CReal × CReal, p ∈ cands.map QuadPt2CReal ↔ Pred2D.allHolds csBase p)
    (hOne : cands.filter (checkQuadAllFilters fs) = [pt]) :
    let csAll := csBase ++ fs.map RatLinearFilter.toPred2D
    Pred2D.allHolds csAll (QuadPt2CReal pt) ∧
    ∀ q : CReal × CReal, Pred2D.allHolds csAll q → q = QuadPt2CReal pt := by
  intro csAll
  have hmem := (filterQuadPts_sound fs hNd hRad hBase).2
  rw [hOne] at hmem
  constructor
  · exact (hmem (QuadPt2CReal pt)).mp (by simp)
  · intro q hq
    have h := (hmem q).mpr hq
    simpa using h

/-! ## 8. Canonical Demo Well-Formedness & End-to-End `#validRange` Corollary -/

/-- `bracketParamProg` satisfies `ParamGExprWf` unconditionally. -/
theorem bracketParamProg_wf : ParamGExprWf bracketParamProg := by
  intro V1 V2 Rel p1 p2 hp
  unfold bracketParamProg bracketHoleConstraints
  refine .thePoint2D ?_ ?_
  · exact .cons (.lineEq (.rat _) (.rat _) (.neg (.var hp)))
      (.cons (.lineEq (.rat _) (.rat _) (.rat _))
      (.cons (.halfspaceGt (.rat _) (.rat _) (.rat _))
      (.cons (.halfspaceLt (.rat _) (.rat _) (.rat _)) .nil)))
  · intro hole1 hole2 hhole
    refine .letIn (.box3 (.rat _) (.rat _) (.rat _) (.rat _) (.rat _) (.rat _)) ?_
    intro pl1 pl2 hpl
    refine .topFace (.var hpl) ?_
    intro tf1 tf2 _
    exact .csg (.csg (.var hpl) (.cylZ (.rat _) (.rat _) (.rat _) (.rat _) (.rat _)))
      (.cylZ (.fst hhole) (.snd hhole) (.rat _) (.rat _) (.rat _))

/-- `bracketDemo` satisfies `ClosedGExprWf` unconditionally. -/
theorem bracketDemo_wf : ClosedGExprWf bracketDemo := by
  intro V1 V2 Rel
  exact .letIn (.litRat 10) (fun p1 p2 hp => bracketParamProg_wf V1 V2 Rel p1 p2 hp)

/-- `flangeDemo` satisfies `ClosedGExprWf` unconditionally. -/
theorem flangeDemo_wf : ClosedGExprWf flangeDemo := by
  intro V1 V2 Rel
  unfold flangeDemo flangeBoltConstraintsSqrt2 flangeBoltConstraintsSqrt5 countersunkHoleAt
  refine .csg (.csg (.cylZ (.rat _) (.rat _) (.rat _) (.rat _) (.rat _))
      (.cylZ (.rat _) (.rat _) (.rat _) (.rat _) (.rat _)))
    (.unionAll (.cons ?_ (.cons ?_ .nil)))
  · refine .forEachPoint2D (.cons (.circleEq (.rat _) (.rat _) (.rat _))
      (.cons (.lineEq (.rat _) (.rat _) (.rat _)) .nil)) ?_
    intro pt1 pt2 hpt
    exact .csg (.cylZ (.fst hpt) (.snd hpt) (.rat _) (.rat _) (.rat _))
      (.coneZ (.fst hpt) (.snd hpt) (.rat _) (.rat _) (.rat _) (.rat _))
  · refine .forEachPoint2D (.cons (.circleEq (.rat _) (.rat _) (.rat _))
      (.cons (.lineEq (.rat _) (.rat _) (.rat _)) .nil)) ?_
    intro pt1 pt2 hpt
    exact .csg (.cylZ (.fst hpt) (.snd hpt) (.rat _) (.rat _) (.rat _))
      (.coneZ (.fst hpt) (.snd hpt) (.rat _) (.rat _) (.rat _) (.rat _))

/-- `kissingPipesDemo` satisfies `ClosedGExprWf` unconditionally. -/
theorem kissingPipesDemo_wf : ClosedGExprWf kissingPipesDemo := by
  intro V1 V2 Rel
  unfold kissingPipesDemo
  refine .letIn (.cylZ (.rat _) (.rat _) (.rat _) (.rat _) (.rat _)) fun a1 a2 ha =>
    .letIn (.cylZ (.rat _) (.rat _) (.rat _) (.rat _) (.rat _)) fun b1 b2 hb =>
    .letIn (.box3 (.rat _) (.rat _) (.rat _) (.rat _) (.rat _) (.rat _)) fun bs1 bs2 hbs =>
    .theTouchLine (.var ha) (.var hb) fun seg1 seg2 hseg =>
    .theTouchFace (.var ha) (.var hbs) fun _ _ _ =>
    .letIn (.fst (.var hseg)) fun p01 p02 hp0 =>
    .letIn (.snd (.var hseg)) fun p11 p12 hp1 =>
    .letIn (.fst (.var hp0)) fun x01 x02 hx0 =>
    .letIn (.fst (.snd (.var hp0))) fun y01 y02 hy0 =>
    .letIn (.snd (.snd (.var hp0))) fun z01 z02 hz0 =>
    .letIn (.snd (.snd (.var hp1))) fun z11 z12 hz1 =>
    .unionAll (.cons (.var hbs) (.cons (.var ha) (.cons
      (.box3 (.sub (.var hx0) (.rat _)) (.sub (.var hy0) (.rat _)) (.var hz0)
             (.add (.var hx0) (.rat _)) (.add (.var hy0) (.rat _)) (.var hz1))
      (.cons (.var hb) .nil))))

/-- `tightClearanceDemo` satisfies `ClosedGExprWf` unconditionally. -/
theorem tightClearanceDemo_wf : ClosedGExprWf tightClearanceDemo := by
  intro V1 V2 Rel
  unfold tightClearanceDemo
  exact .csg (.box3 (.rat _) (.rat _) (.rat _) (.rat _) (.rat _) (.rat _))
    (.box3 (.rat _) (.rat _) (.rat _) (.rat _) (.rat _) (.rat _))

/-- Canonical v0.2 `theSolve` linear-2D demo placing a cylinder at `(x, y)` solving
`x - 3 = 0 ∧ y - 4 = 0`. -/
@[expose] def v02Linear2DSolveDemo : ClosedGExpr .set := fun V =>
  let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
  let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
  let sys : PolySystem V 2 :=
    { eqs := [polySub (polyVar ix) (polyRat 3), polySub (polyVar iy) (polyRat 4)]
      ineqs := [] }
  .theSolve sys fun v =>
    letVec2 v fun x y =>
      .cylZ (.var x) (.var y) (.rat 1) (.rat 0) (.rat 5)

/-- `v02Linear2DSolveDemo` satisfies `ClosedGExprWf` unconditionally. -/
theorem v02Linear2DSolveDemo_wf : ClosedGExprWf v02Linear2DSolveDemo := by
  intro V1 V2 Rel
  unfold v02Linear2DSolveDemo
  refine .theSolve ?_ ?_
  · refine ⟨?_, .nil⟩
    exact .cons (.cons ⟨.rat _, rfl⟩ (.cons ⟨.neg (.rat _), rfl⟩ .nil))
      (.cons (.cons ⟨.rat _, rfl⟩ (.cons ⟨.neg (.rat _), rfl⟩ .nil)) .nil)
  · intro v1 v2 hv
    unfold letVec2
    refine .letIn (.fst (.var hv)) fun x1 x2 hx =>
      .letIn (.fst (.snd (.var hv))) fun y1 y2 hy =>
        .cylZ (.var hx) (.var hy) (.rat _) (.rat _) (.rat _)

/-- **End-to-End Bracket `#validRange` Corollary**: any sound `EvalOracle` certifying
`bracketParamProg` at the single midpoint sample `q = 10` proves `ValidAt` across every real
parameter `p ∈ (0, 20)`. -/
theorem bracket_eval_validRange_open_0_20 {R S : Type} {O : EvalOracle R S}
    {RepR : R → CReal → Prop} {RepS : S → Set3 → Prop}
    (hO : O.Sound RepR RepS)
    {B : S}
    (hEval : eval O (bracketParamProg (ValRep R S) (O.ofRat 10)) = .ok B)
    (hInt : O.hasNonEmptyInterior B = true) :
    ∀ p : CReal, (0 : CReal) < p → p < CReal.ofRat 20 →
      ValidAt (bracketParamProg GTy.denote) p :=
  eval_validRange_cell_mid hO bracketValidRange.barriers bracketParamProg bracketParamProg_wf
    bracket_barrier_ok_via_ivt bracket_realRootPartition (i := 0) (by decide) (by decide)
    (10 : Rat) (by decide) (by decide) hEval hInt

/-! ## 9. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 evalRealExpr_sound
#assert_std3 evalPolyExpr_sound
#assert_std3 evalPolySystem_sound
#assert_std3 eval_sound
#assert_std3 eval_sound_Wp
#assert_std3 eval_closed_sound
#assert_std3 eval_param_sound
#assert_std3 eval_param_rat_validAt
#assert_std3 eval_theSolve_decompose_sound
#assert_std3 eval_forEachSolve_decompose_sound
#assert_std3 eval_validRange_cell_empty
#assert_std3 eval_validRange_cell_left
#assert_std3 eval_validRange_cell_mid
#assert_std3 eval_validRange_cell_mid_midpoint
#assert_std3 eval_validRange_cell_right
#assert_std3 quadPt2CReal_of_zero_rad
#assert_std3 quadPairToList_mem_iff
#assert_std3 eval_lineLineSolRat_thePoint2D_sound
#assert_std3 eval_lineCircleSolRat_forEachPoint2D_sound
#assert_std3 eval_circleCircleSolRat_forEachPoint2D_sound
#assert_std3 ratLinearFilter_checkQuad_iff
#assert_std3 checkQuadAllFilters_iff
#assert_std3 filterQuadPts_sound
#assert_std3 filterQuadPts_unique_sound
#assert_std3 bracketParamProg_wf
#assert_std3 bracketDemo_wf
#assert_std3 flangeDemo_wf
#assert_std3 kissingPipesDemo_wf
#assert_std3 tightClearanceDemo_wf
#assert_std3 v02Linear2DSolveDemo_wf
#assert_std3 bracket_eval_validRange_open_0_20

end

end LeanQbe.T.Examples.BRep.Query.Proofs
