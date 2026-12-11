/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
public import LeanQbe.T.Logic.FrameCalcExt.StateLensSyntax
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Opaque N-Slice Workspace `StateLens` & Context Boxing (`FrameCalcExt.StateLens`)

Public re-export facade for pure workspace lens definitions/theorems (`StateLensLemmas`) and
tactic/command syntax/entrypoints (`StateLensSyntax`, delegating to `StateLensTactics`).
-/
