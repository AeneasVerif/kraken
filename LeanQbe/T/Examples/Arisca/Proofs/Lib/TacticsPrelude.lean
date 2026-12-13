/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
public meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ARiSCA FrameCalc V2.8 Tactic Prelude (`Arisca.Proofs.Lib.TacticsPrelude`)

Private-import tactic stack for ARiSCA WP proof modules re-exporting `ProofPrelude` alongside
`FrameCalc`, `Std.C0`, `C0Stepper`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp}`, `C0Grind`, and
scoped `c0_omega`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Lib

open LeanQbe.T

scoped macro "c0_omega" : tactic =>
  `(tactic| c0_grind [FC.C0Stepper.normIdx_toNat_OfNat])

end LeanQbe.T.Examples.Arisca.Proofs.Lib
