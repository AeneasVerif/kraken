/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
public import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
public import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Structural Sub-AST Extractor & `maxRecDepth`-Free Projection Helpers (`FrameCalcExt.SubExpr`)

Public re-export facade for pure projection lemmas (`SubExprLemmas`) and command/tactic
syntax/entrypoints (`SubExprSyntax`, delegating to `SubExprTactics`).
-/
