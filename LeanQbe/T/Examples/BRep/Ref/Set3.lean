/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real

/-!
# Pure Point-Set Semantics Over `ℝ³` (`BRep/Ref/Set3.lean`)

Zero-Mathlib, `[P-Ref]`-pure mathematical definitions (`0` theorems, `0` C0/Spec/Proof imports)
for Requicha's regularized solid modeling semantics over constructive Cauchy reals `CReal`:
* `Pt3 := CReal × CReal × CReal`, `Set3 := Pt3 → Prop`
* Polynomial squared distance `distSq`, open `Ball`, `Interior`, `Closure`, `Boundary`
* `Regularize S := Closure (Interior S)`, `IsRegularClosed`, `IsClosed`, `EmptyInterior`
* Regularized CSG Booleans `BoolOp`, `RegUnion`, `RegInter`, `RegDiff`, `RegOp`
* Axis-aligned rational boxes `Box3Rat`, `InBox3`, `BoxSet3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

abbrev Pt3 : Type := CReal × CReal × CReal
abbrev Set3 : Type := Pt3 → Prop

/-- Polynomial squared Euclidean distance on `CReal³` (no `sqrt` needed). -/
def distSq (p q : Pt3) : CReal :=
  let dx := p.1 - q.1
  let dy := p.2.1 - q.2.1
  let dz := p.2.2 - q.2.2
  dx * dx + dy * dy + dz * dz

/-- Open Euclidean ball of radius `r > 0` around `p`. -/
def Ball (p : Pt3) (r : CReal) : Set3 :=
  fun q => distSq p q < r * r

def Interior (S : Set3) : Set3 :=
  fun p => ∃ r : CReal, (0 : CReal) < r ∧ ∀ q : Pt3, Ball p r q → S q

def Closure (S : Set3) : Set3 :=
  fun p => ∀ r : CReal, (0 : CReal) < r → ∃ q : Pt3, Ball p r q ∧ S q

def Boundary (S : Set3) : Set3 :=
  fun p => Closure S p ∧ Closure (fun q => ¬ S q) p

def SetEq3 (S T : Set3) : Prop :=
  ∀ p : Pt3, S p ↔ T p

def SetDisjoint3 (S T : Set3) : Prop :=
  ∀ p : Pt3, S p → ¬ T p

def IsClosed3 (S : Set3) : Prop :=
  ∀ p : Pt3, Closure S p → S p

def EmptyInterior3 (K : Set3) : Prop :=
  ∀ p : Pt3, ¬ Interior K p

def Regularize (S : Set3) : Set3 :=
  Closure (Interior S)

def IsRegularClosed (S : Set3) : Prop :=
  ∀ p : Pt3, S p ↔ Regularize S p

/-- Exact regularized CSG Boolean operation tags (matching `BREP_OP_*`). -/
inductive BoolOp where
  | union
  | inter
  | diff
  deriving DecidableEq, Repr

def RegUnion (A B : Set3) : Set3 :=
  Regularize (fun p => A p ∨ B p)

def RegInter (A B : Set3) : Set3 :=
  Regularize (fun p => A p ∧ B p)

def RegDiff (A B : Set3) : Set3 :=
  Regularize (fun p => A p ∧ ¬ B p)

def RegOp : BoolOp → Set3 → Set3 → Set3
  | .union, A, B => RegUnion A B
  | .inter, A, B => RegInter A B
  | .diff,  A, B => RegDiff A B

/-- Exact closed rational axis-aligned bounding box in `ℝ³`. -/
structure Box3Rat where
  xmin : Rat
  xmax : Rat
  ymin : Rat
  ymax : Rat
  zmin : Rat
  zmax : Rat
  deriving DecidableEq, Repr

def Box3Rat.Wf (b : Box3Rat) : Prop :=
  b.xmin ≤ b.xmax ∧ b.ymin ≤ b.ymax ∧ b.zmin ≤ b.zmax

def InBox3 (p : Pt3) (b : Box3Rat) : Prop :=
  CReal.ofRat b.xmin ≤ p.1 ∧ p.1 ≤ CReal.ofRat b.xmax ∧
  CReal.ofRat b.ymin ≤ p.2.1 ∧ p.2.1 ≤ CReal.ofRat b.ymax ∧
  CReal.ofRat b.zmin ≤ p.2.2 ∧ p.2.2 ≤ CReal.ofRat b.zmax

def BoxSet3 (b : Box3Rat) : Set3 :=
  fun p => InBox3 p b

def Box3Rat.union (a b : Box3Rat) : Box3Rat :=
  { xmin := min a.xmin b.xmin
    xmax := max a.xmax b.xmax
    ymin := min a.ymin b.ymin
    ymax := max a.ymax b.ymax
    zmin := min a.zmin b.zmin
    zmax := max a.zmax b.zmax }

def Box3Rat.overlaps (a b : Box3Rat) : Bool :=
  decide (a.xmin ≤ b.xmax ∧ b.xmin ≤ a.xmax ∧
          a.ymin ≤ b.ymax ∧ b.ymin ≤ a.ymax ∧
          a.zmin ≤ b.zmax ∧ b.zmin ≤ a.zmax)

end

end LeanQbe.T.Examples.BRep.Ref
