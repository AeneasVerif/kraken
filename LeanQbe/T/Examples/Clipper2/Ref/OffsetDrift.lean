/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.Offset

/-!
  LeanQbe.T.Examples.Clipper2.Ref.OffsetDrift: Faithful pure reference model of the
  multi-step iterative rotation loop in `ClipperOffset::DoRound`
  (`CPP/Clipper2Lib/src/clipper.offset.cpp:691-729`), separating exact rational
  rotation `R^k v0` from IEEE-754 binary64 iterated rotation and emitted `Point64`
  arc vertices.
  Strictly `[P-Ref]`-clean (`0` theorems/lemmas, structural recursion only, `0` C0/Spec/Proof
  imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Ref

@[expose] public section

/-- Single exact rational 2D rotation step `R(c, s) v = (v.x * c - v.y * s, v.x * s + v.y * c)`. -/
def rotExactVec (c s : Rat) (v : VecQ) : VecQ :=
  ⟨v.x * c - v.y * s, v.x * s + v.y * c⟩

/-- Exact `k`-step iterated rational rotation `R(c, s)^k v0` (structural recursion on `k`). -/
def rotExactIter (c s : Rat) : Nat → VecQ → VecQ
  | 0, v => v
  | k + 1, v => rotExactVec c s (rotExactIter c s k v)

/--
  Single IEEE-754 binary64 rotation step matching `ClipperOffset::DoRound`
  (`clipper.offset.cpp:719-720`):
  `offsetVec = PointD(offsetVec.x * step_cos_ - step_sin_ * offsetVec.y,
                      offsetVec.x * step_sin_ + offsetVec.y * step_cos_)`.
-/
def rotF64Step (rn : Rat → Rat) (c s : Rat) (v : VecQ) : VecQ :=
  ⟨fsub64 rn (fmul64 rn v.x c) (fmul64 rn v.y s),
   fadd64 rn (fmul64 rn v.x s) (fmul64 rn v.y c)⟩

/-- `k`-step IEEE-754 binary64 iterated rotation matching the `DoRound` loop. -/
def rotF64Iter (rn : Rat → Rat) (c s : Rat) : Nat → VecQ → VecQ
  | 0, v => v
  | k + 1, v => rotF64Step rn c s (rotF64Iter rn c s k v)

/-- Structural loop emitting `DoRound` `Point64` arc vertices for remaining steps `rem`. -/
def doRoundArcPtsF64Aux (rn : Rat → Rat) (center : PointI64) (c s : Rat) :
    Nat → VecQ → List Point64
  | 0, v => [doRoundStepPtF64 rn center v]
  | k + 1, v =>
    doRoundStepPtF64 rn center v ::
      doRoundArcPtsF64Aux rn center c s k (rotF64Step rn c s v)

/--
  Full multi-step `DoRound` IEEE-754 arc vertex emitter (`clipper.offset.cpp:711-726`):
  emits `roundPtToPoint64 (fadd64 rn (rn center.x) v_i.x) (fadd64 rn (rn center.y) v_i.y) center.z`
  for `i = 0 .. steps` (where `v_{i+1} = rotF64Step rn c s v_i`), matching `Ref.Offset`'s
  `doRoundStepPtF64` and `roundPtToPoint64` conventions.
-/
def doRoundArcPtsF64 (rn : Rat → Rat) (center : PointI64) (c s : Rat)
    (v0 : VecQ) (steps : Nat) : List Point64 :=
  doRoundArcPtsF64Aux rn center c s steps v0

end

end LeanQbe.T.Examples.Clipper2.Ref
