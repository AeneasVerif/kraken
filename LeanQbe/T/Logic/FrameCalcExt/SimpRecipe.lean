/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipeSyntax

/-!
# Zero-Quotation Declarative Simp-Set & Tactic-Recipe Facade (`FrameCalcExt.SimpRecipe`)

Public zero-`meta` re-export facade for FrameCalc V2.9's declarative simp sets (`fc_simp_set!`,
`fsimp`, `fleaf`) and parameterized tactic recipes (`fc_recipe!`, `fc_grind_recipe!`, `frecipe`).
Has zero `LeanQbe` dependencies so both `FrameCalc` hubs and standalone pure proof modules
(such as `Frontend/Hare/Wf.lean` or `Examples/Crypto/CtKit.lean`) can import it directly without
dragging in `FrameCalc` or compiled IR.
-/
