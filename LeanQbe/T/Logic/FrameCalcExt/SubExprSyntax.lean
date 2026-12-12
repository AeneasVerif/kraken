/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalcExt.SubExprTactics

/-!
# `c0_subexpr` / `fsplit_wp` / `c0_ast_eq` Syntax & Entrypoints (`FrameCalcExt.SubExprSyntax`)

Command/tactic syntax declarations and thin `@[command_elab]`/`@[tactic]`/`@[grind_tactic]`
entrypoints delegating to `LeanQbe.T.Logic.FrameCalcExt.SubExprTactics`.

Supported `c0SubexprStep` anchors include both positional steps (`group`, `entry`, `body k`,
`jnzT`, `jnzF`, `letSkip`, `loadSkip`, `storeSkip`, `callSkip`, `to_group`, `to_jnz`, `to_call`,
`to_roaddr`, `to_stackalloc`, `to_load`, `to_store`) and semantic V2 anchors:
- `to_bind "name" [n]` — walk continuations through the `n`-th binder named `"name"`
- `to_block "name"` / `body "name"` — enter a `Blocks.cons` block by label/parameter binder name
- `to_loop [n]` — walk directly to the `n`-th loop `Expr.group` / `loop1` head
- `after_call "sym" [n]` — step directly past the `n`-th call to `"sym"` into its continuation
- `to_jnz_on "var" [n]` — locate the `n`-th `Expr.jnz` branching on binder `"var"`
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

public section

syntax (name := c0SubexprCmd)
  "c0_subexpr " ident " from " term " at " "[" c0SubexprStep,* "]" : command
syntax (name := c0SubexprPrivCmd)
  "private " "c0_subexpr " ident " from " term " at " "[" c0SubexprStep,* "]" : command
syntax (name := c0SubexprBangCmd)
  "c0_subexpr! " ident " from " term " at " "[" c0SubexprStep,* "]" : command
syntax (name := c0SubexprBangPrivCmd)
  "private " "c0_subexpr! " ident " from " term " at " "[" c0SubexprStep,* "]" : command
syntax (name := c0SubexprBangCompCmd)
  "c0_subexpr! " &"computable" ppSpace ident " from " term " at " "[" c0SubexprStep,* "]" : command
syntax (name := c0SubexprSliceCmd)
  "c0_subexpr_slice! " ident " from " term " at " "[" c0SubexprStep,* "]"
  ppSpace &"cut" ppSpace "[" c0SubexprCut,* "]" : command
syntax (name := c0SubexprSlicePrivCmd)
  "private " "c0_subexpr_slice! " ident " from " term " at " "[" c0SubexprStep,* "]"
  ppSpace &"cut" ppSpace "[" c0SubexprCut,* "]" : command
syntax (name := c0SubexprSliceCompCmd)
  "c0_subexpr_slice! " &"computable" ppSpace ident " from " term " at " "[" c0SubexprStep,* "]"
  ppSpace &"cut" ppSpace "[" c0SubexprCut,* "]" : command
syntax (name := fsplitWpTac) "fsplit_wp " term : tactic
syntax (name := grindFsplitWp) "fsplit_wp " term : grind
/-- Prove deep C0 / PHOAS `Expr` and `Blocks` equalities in `O(depth / 16)` chunks without
triggering `maxRecDepth`. -/
syntax (name := c0AstRflTac) "c0_ast_rfl" : tactic
/-- Prove deep C0 / PHOAS `Expr` and `Blocks` equalities in `O(depth / 16)` chunks, optionally
applying head equational lemmas `[eq₁, eq₂, ...]` along the walk without `simp` recursion
blowup. -/
syntax (name := c0AstEqTac) "c0_ast_eq" (" [" term,* "]")? : tactic

end

meta section

open Lean Elab Command Tactic

@[command_elab c0SubexprCmd] public def elabC0Subexpr : CommandElab := fun stx => do
  let `(c0SubexprCmd| c0_subexpr $id:ident from $fnTerm:term at [$stepStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprImpl id fnTerm stepStxs.getElems

@[command_elab c0SubexprPrivCmd] public def elabC0SubexprPriv : CommandElab := fun stx => do
  let `(c0SubexprPrivCmd| private c0_subexpr $id:ident from $fnTerm:term at [$stepStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprImpl id fnTerm stepStxs.getElems (isPriv := true)

@[command_elab c0SubexprBangCmd] public def elabC0SubexprBang : CommandElab := fun stx => do
  let `(c0SubexprBangCmd| c0_subexpr! $id:ident from $fnTerm:term at [$stepStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprImpl id fnTerm stepStxs.getElems

@[command_elab c0SubexprBangPrivCmd]
public def elabC0SubexprBangPriv : CommandElab := fun stx => do
  let `(c0SubexprBangPrivCmd|
      private c0_subexpr! $id:ident from $fnTerm:term at [$stepStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprImpl id fnTerm stepStxs.getElems (isPriv := true)

@[command_elab c0SubexprBangCompCmd]
public def elabC0SubexprBangComp : CommandElab := fun stx => do
  let `(c0SubexprBangCompCmd|
      c0_subexpr! computable $id:ident from $fnTerm:term at [$stepStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprImpl id fnTerm stepStxs.getElems (isComp := true)

@[command_elab c0SubexprSliceCmd] public def elabC0SubexprSlice : CommandElab := fun stx => do
  let `(c0SubexprSliceCmd|
      c0_subexpr_slice! $id:ident from $fnTerm:term at [$stepStxs,*] cut [$cutStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprImpl id fnTerm stepStxs.getElems cutStxs.getElems

@[command_elab c0SubexprSlicePrivCmd]
public def elabC0SubexprSlicePriv : CommandElab := fun stx => do
  let `(c0SubexprSlicePrivCmd|
      private c0_subexpr_slice! $id:ident from $fnTerm:term at [$stepStxs,*]
        cut [$cutStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprImpl id fnTerm stepStxs.getElems cutStxs.getElems (isPriv := true)

@[command_elab c0SubexprSliceCompCmd]
public def elabC0SubexprSliceComp : CommandElab := fun stx => do
  let `(c0SubexprSliceCompCmd|
      c0_subexpr_slice! computable $id:ident from $fnTerm:term at [$stepStxs,*]
        cut [$cutStxs,*]) := stx
    | throwUnsupportedSyntax
  elabC0SubexprImpl id fnTerm stepStxs.getElems cutStxs.getElems (isComp := true)

@[tactic fsplitWpTac] public def evalFsplitWpTac : Tactic := fun stx => do
  let `(tactic| fsplit_wp $h:term) := stx | throwUnsupportedSyntax
  evalFsplitWpTacImpl h

@[grind_tactic grindFsplitWp] public def evalGrindFsplitWp :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| fsplit_wp $h:term) := stx | throwUnsupportedSyntax
  evalGrindFsplitWpImpl h

@[tactic c0AstRflTac] public def evalC0AstRflTac : Tactic := fun stx => do
  let `(tactic| c0_ast_rfl) := stx | throwUnsupportedSyntax
  runC0AstEqTacImpl #[]

@[tactic c0AstEqTac] public def evalC0AstEqTac : Tactic := fun stx => do
  let `(tactic| c0_ast_eq $[ [ $rws?:term,* ] ]?) := stx | throwUnsupportedSyntax
  runC0AstEqTacImpl (rws?.map (·.getElems) |>.getD #[])

end

end LeanQbe.T.FC.Ext
