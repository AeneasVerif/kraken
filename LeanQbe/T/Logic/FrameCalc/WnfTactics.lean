/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.WnfAttr
public meta import LeanQbe.T.Logic.FrameCalc.WnfAttr
public import LeanQbe.T.Logic.FrameCalc.WnfLemmas
public import LeanQbe.T.Logic.FrameCalc.WnfSyntax
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
public meta import LeanQbe.T.Logic.FrameCalc.WnfTacticsCore

/-!
# `wnf`: Declarative Simpset + Bounded Interval/`Grind` Word Normal Form Tactic

Public re-export facade for `WnfAttr`, pure declarative `@[wnf*]` theorems (`WnfLemmas`),
tactic syntax/entrypoints (`WnfSyntax`), and internal `meta` interval/discharger routines
(`WnfTacticsCore`, imported via `public meta import` so non-`meta` proof closures do not
deserialize compiled IR).
-/
