/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import LeanQbe.T.Arm64.BlockLayout

/-!
# `Lean.ToExpr ArmBrCond` Instance for Staged `Arm64` `BlockLayout` Certificates
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Build.Arm64

open LeanQbe.T.Arm64

public meta section

instance : Lean.ToExpr ArmBrCond where
  toTypeExpr := Lean.mkConst ``ArmBrCond
  toExpr
    | .cond c => Lean.mkApp (Lean.mkConst ``ArmBrCond.cond) (Lean.toExpr c)
    | .cbz w r => Lean.mkApp2 (Lean.mkConst ``ArmBrCond.cbz) (Lean.toExpr w) (Lean.toExpr r)
    | .cbnz w r => Lean.mkApp2 (Lean.mkConst ``ArmBrCond.cbnz) (Lean.toExpr w) (Lean.toExpr r)
    | .tbz w r b =>
      Lean.mkApp3 (Lean.mkConst ``ArmBrCond.tbz) (Lean.toExpr w) (Lean.toExpr r) (Lean.toExpr b)
    | .tbnz w r b =>
      Lean.mkApp3 (Lean.mkConst ``ArmBrCond.tbnz) (Lean.toExpr w) (Lean.toExpr r) (Lean.toExpr b)

end

end LeanQbe.T.Examples.Kissat.Build.Arm64
