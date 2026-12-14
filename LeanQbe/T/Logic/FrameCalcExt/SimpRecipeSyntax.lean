/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalcExt.SimpRecipeTactics

/-!
# Zero-Quotation Simp-Set & Recipe Syntax & Entrypoints (`FrameCalcExt.SimpRecipeSyntax`)

Syntax declarations and thin `@[command_elab]` / `@[tactic]` / `@[grind_tactic]` entrypoints for:
* `fc_simp_set!` (`local` / `scoped` / global) + `fsimp` / `fleaf` (in both `by` and `sym =>`)
* `fc_recipe!` / `fc_grind_recipe!` (`local` / `scoped` / global) + `frecipe` (`by` and `sym =>`)

Delegates all elaboration logic to `LeanQbe.T.Logic.FrameCalcExt.SimpRecipeTactics` (imported via
`public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

declare_syntax_cat fcSimpOpt
syntax "(" &"maxSteps" " := " num ")" : fcSimpOpt
syntax "(" &"decide" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"zeta" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"zetaDelta" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"failIfUnchanged" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"beta" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"eta" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"iota" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"proj" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"singlePass" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"dsimpAll" " := " (&"true" <|> &"false") ")" : fcSimpOpt
syntax "(" &"dsimp" " := " "[" ident,* "]" ")" : fcSimpOpt
syntax "(" &"unfold" " := " "[" ident,* "]" ")" : fcSimpOpt
syntax "(" &"guard" " := " term ")" : fcSimpOpt

declare_syntax_cat fcSimpItem
syntax ("↓" <|> "↑")? (unicode("← ", "<- "))? ident : fcSimpItem

declare_syntax_cat fcRecipeBracketItem
syntax "*" : fcRecipeBracketItem
syntax "-" ident : fcRecipeBracketItem
syntax ("↓" <|> "↑")? (unicode("← ", "<- "))? term : fcRecipeBracketItem

declare_syntax_cat fcRecipeArg
syntax ident : fcRecipeArg
syntax "_" : fcRecipeArg
syntax num : fcRecipeArg
syntax str : fcRecipeArg
syntax "(" term ")" : fcRecipeArg
syntax "⟨" Lean.Parser.Tactic.rcasesPatLo,* "⟩" : fcRecipeArg
syntax "at " (ident <|> "*") (" ⊢")? : fcRecipeArg
syntax "[" fcRecipeBracketItem,* "]" : fcRecipeArg

/-- Declare a zero-quotation named simp/leaf set stored in a `SimpleScopedEnvExtension`. -/
syntax (name := fcSimpSetCmd)
  (Lean.Parser.Command.docComment)? "fc_simp_set! " ident (" extends " ident,+)?
  (ppSpace fcSimpOpt)* " := " "[" fcSimpItem,* "]" : command
syntax (name := fcSimpSetLocalCmd)
  (Lean.Parser.Command.docComment)? "local " "fc_simp_set! " ident (" extends " ident,+)?
  (ppSpace fcSimpOpt)* " := " "[" fcSimpItem,* "]" : command
syntax (name := fcSimpSetScopedCmd)
  (Lean.Parser.Command.docComment)? "scoped " "fc_simp_set! " ident (" extends " ident,+)?
  (ppSpace fcSimpOpt)* " := " "[" fcSimpItem,* "]" : command

/-- Simplify using registered `fc_simp_set!` set(s) plus optional inline lemmas/config/`*`. -/
syntax (name := tacFsimp)
  "fsimp" (ppSpace fcSimpOpt)*
  (ppSpace "[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),*,? "]")?
  (ppSpace Lean.Parser.Tactic.location)? : tactic
syntax (name := grindFsimp)
  "fsimp" (ppSpace fcSimpOpt)*
  (ppSpace "[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),*,? "]")?
  (ppSpace Lean.Parser.Tactic.location)? : grind

/-- Run optional `(guard := ...)` / `(unfold := ...)` / `dsimp` pre-passes + `fsimp` + fast leaf
closers (`assumption` / `rfl` / `True` / `And.intro`). -/
syntax (name := tacFleaf)
  "fleaf" (ppSpace fcSimpOpt)*
  (ppSpace "[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),*,? "]")?
  (ppSpace Lean.Parser.Tactic.location)? : tactic
syntax (name := grindFleaf)
  "fleaf" (ppSpace fcSimpOpt)*
  (ppSpace "[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),*,? "]")?
  (ppSpace Lean.Parser.Tactic.location)? : grind

/-- Declare a zero-quotation parameterized tactic recipe stored in a `SimpleScopedEnvExtension`. -/
syntax (name := fcRecipeCmd)
  (Lean.Parser.Command.docComment)? "fc_recipe! " ident (ppSpace "(" ident* ")")?
  " := " str : command
syntax (name := fcRecipeLocalCmd)
  (Lean.Parser.Command.docComment)? "local " "fc_recipe! " ident (ppSpace "(" ident* ")")?
  " := " str : command
syntax (name := fcRecipeScopedCmd)
  (Lean.Parser.Command.docComment)? "scoped " "fc_recipe! " ident (ppSpace "(" ident* ")")?
  " := " str : command

/-- Declare a zero-quotation parameterized `sym =>` (`grind`) tactic recipe. -/
syntax (name := fcGrindRecipeCmd)
  (Lean.Parser.Command.docComment)? "fc_grind_recipe! " ident (ppSpace "(" ident* ")")?
  " := " str : command
syntax (name := fcGrindRecipeLocalCmd)
  (Lean.Parser.Command.docComment)? "local " "fc_grind_recipe! " ident (ppSpace "(" ident* ")")?
  " := " str : command
syntax (name := fcGrindRecipeScopedCmd)
  (Lean.Parser.Command.docComment)? "scoped " "fc_grind_recipe! " ident (ppSpace "(" ident* ")")?
  " := " str : command

/-- Execute a registered `fc_recipe!` (or `fc_grind_recipe!` inside `sym =>`). -/
syntax (name := tacFrecipe)
  "frecipe " ident (ppSpace colGt fcRecipeArg)* : tactic
syntax (name := grindFrecipe)
  "frecipe " ident (ppSpace colGt fcRecipeArg)* : grind

end

meta section

open Lean Elab Tactic Command
open Lean.Elab.Tactic.Grind (GrindTactic)

private def dispatchFcSimpSet (kind : AttributeKind) (off : Nat) (stx : Syntax) :
    CommandElabM Unit := do
  let idStx : Ident := ⟨stx[off + 1]⟩
  let baseOpt := stx[off + 2]
  let baseStxs : Array Ident :=
    if baseOpt.isNone then #[] else baseOpt[1].getSepArgs.map (⟨·⟩)
  let optStxs := stx[off + 3].getArgs
  let itemStxs := stx[off + 6].getSepArgs
  elabFcSimpSetImpl kind idStx baseStxs optStxs itemStxs

@[command_elab fcSimpSetCmd] public def elabFcSimpSet : CommandElab :=
  dispatchFcSimpSet .global 1
@[command_elab fcSimpSetLocalCmd] public def elabFcSimpSetLocal : CommandElab :=
  dispatchFcSimpSet .local 2
@[command_elab fcSimpSetScopedCmd] public def elabFcSimpSetScoped : CommandElab :=
  dispatchFcSimpSet .scoped 2

@[tactic tacFsimp] public def evalTacFsimp : Tactic := fun stx =>
  evalTacFsimpImpl stx[1].getArgs stx[2] stx[3]
@[grind_tactic grindFsimp] public def evalGrindFsimp : GrindTactic := fun stx =>
  evalGrindFsimpImpl stx[1].getArgs stx[2] stx[3]

@[tactic tacFleaf] public def evalTacFleaf : Tactic := fun stx =>
  evalTacFleafImpl stx[1].getArgs stx[2] stx[3]
@[grind_tactic grindFleaf] public def evalGrindFleaf : GrindTactic := fun stx =>
  evalGrindFleafImpl stx[1].getArgs stx[2] stx[3]

private def dispatchFcRecipe (kind : AttributeKind) (isGrind : Bool) (off : Nat) (stx : Syntax) :
    CommandElabM Unit := do
  let idStx : Ident := ⟨stx[off + 1]⟩
  let paramsOpt := stx[off + 2]
  let paramIdents : Array Ident :=
    if paramsOpt.isNone then #[] else paramsOpt[1].getArgs.map (⟨·⟩)
  let bodyStx : TSyntax `str := ⟨stx[off + 4]⟩
  elabFcRecipeImpl kind isGrind idStx paramIdents bodyStx

@[command_elab fcRecipeCmd] public def elabFcRecipe : CommandElab :=
  dispatchFcRecipe .global false 1
@[command_elab fcRecipeLocalCmd] public def elabFcRecipeLocal : CommandElab :=
  dispatchFcRecipe .local false 2
@[command_elab fcRecipeScopedCmd] public def elabFcRecipeScoped : CommandElab :=
  dispatchFcRecipe .scoped false 2

@[command_elab fcGrindRecipeCmd] public def elabFcGrindRecipe : CommandElab :=
  dispatchFcRecipe .global true 1
@[command_elab fcGrindRecipeLocalCmd] public def elabFcGrindRecipeLocal : CommandElab :=
  dispatchFcRecipe .local true 2
@[command_elab fcGrindRecipeScopedCmd] public def elabFcGrindRecipeScoped : CommandElab :=
  dispatchFcRecipe .scoped true 2

@[tactic tacFrecipe] public def evalTacFrecipe : Tactic := fun stx =>
  evalTacFrecipeImpl ⟨stx[1]⟩ stx[2].getArgs
@[grind_tactic grindFrecipe] public def evalGrindFrecipe : GrindTactic := fun stx =>
  evalGrindFrecipeImpl ⟨stx[1]⟩ stx[2].getArgs

end

end LeanQbe.T.FC.Ext
