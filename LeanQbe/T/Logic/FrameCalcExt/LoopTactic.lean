/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
public import LeanQbe.T.Logic.FrameCalcExt.LoopTacticSyntax
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.FrameCalc.Std.Loop

/-!
# In-Session Loop & Join Tactics (`FrameCalcExt.LoopTactic`)

Public re-export facade for loop/join WP combinator lemmas (`LoopTacticLemmas`) and tactic
syntax/entrypoints (`LoopTacticSyntax`, delegating to `LoopTacticTactics`).
-/
