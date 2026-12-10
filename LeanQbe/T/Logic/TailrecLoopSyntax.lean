module

public import LeanQbe.T.Logic.TailrecLoopLemmas
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.TailrecLoopTactics

/-!
# Tail-Recursive Loop Tactic Syntax & Entrypoints (`Logic.TailrecLoopSyntax`)

Syntax declarations and thin `@[grind_tactic]` / `@[tactic]` entrypoints for `floop_tailrec` and
`floop`, delegating to `LeanQbe.T.Logic.TailrecLoopTactics` (imported via `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

/-- Apply a relational tail-recursive loop rule directly inside a `sym =>` session (preserving the
ambient E-graph, naming loop parameters, ghosts, and invariant hypotheses, and reducing
`Blocks.get_here` definitionally). Requires `exit` and/or `break … after …`. -/
syntax (name := grindFloopTailrecTac)
  "floop_tailrec" fcLoopBinder*
    (&"at" ident)?
    (&"ghost" fcLoopBinder*)?
    (&"inv" fcLoopInv*)?
    (&"mem" term:max)?
    (&"exit" term:max)?
    (&"break" term:max &"after" term:max)?
    &"decreasing" term:max (&"wf" term:max term:max)? : grind

/-- `by`-mode counterpart of `floop_tailrec`. -/
syntax (name := tacFloopTailrec)
  "floop_tailrec" fcLoopBinder*
    (&"at" ident)?
    (&"ghost" fcLoopBinder*)?
    (&"inv" fcLoopInv*)?
    (&"mem" term:max)?
    (&"exit" term:max)?
    (&"break" term:max &"after" term:max)?
    &"decreasing" term:max (&"wf" term:max term:max)? : tactic

/-- Apply a ghost-indexed or tail-recursive loop rule directly inside a `sym =>` session.
* With `exit` and/or `break … after …`: applies the tail-recursive rule (`wp_loop_tailrec_*` /
  `wp_loop_break_tailrec_*`).
* Without `exit` or `break`: applies the ghost-indexed invariant rule (`wp_loop_ghost_wf` /
  `wp_loop_inv`). -/
syntax (name := grindFloopTac)
  "floop" fcLoopBinder*
    (&"at" ident)?
    (&"ghost" fcLoopBinder*)?
    (&"inv" fcLoopInv*)?
    (&"mem" term:max)?
    (&"exit" term:max)?
    (&"break" term:max &"after" term:max)?
    &"decreasing" term:max (&"wf" term:max term:max)? : grind

/-- `by`-mode counterpart of `floop`. -/
syntax (name := tacFloop)
  "floop" fcLoopBinder*
    (&"at" ident)?
    (&"ghost" fcLoopBinder*)?
    (&"inv" fcLoopInv*)?
    (&"mem" term:max)?
    (&"exit" term:max)?
    (&"break" term:max &"after" term:max)?
    &"decreasing" term:max (&"wf" term:max term:max)? : tactic


end

end LeanQbe.T

namespace FC.TailrecLoop

meta section

open Lean Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTactic)
open LeanQbe.T (grindFloopTailrecTac tacFloopTailrec grindFloopTac tacFloop)

@[grind_tactic LeanQbe.T.grindFloopTailrecTac]
public def evalGrindFloopTailrec : GrindTactic := fun stx => do
  let `(grind| floop_tailrec $ps:fcLoopBinder* $[at $mv:ident]? $[ghost $[$gs:fcLoopBinder]*]?
      $[inv $[$is:fcLoopInv]*]? $[mem $mp:term]? $[exit $ep:term]?
      $[break $bp:term after $ap:term]? decreasing $meas:term $[wf $lt:term $wf:term]?) := stx
    | throwUnsupportedSyntax
  evalGrindFloopImpl "floop_tailrec" true ps mv gs is mp ep bp ap meas lt wf

@[tactic LeanQbe.T.tacFloopTailrec]
public def evalTacFloopTailrec : Tactic := fun stx => do
  let `(tactic| floop_tailrec $ps:fcLoopBinder* $[at $mv:ident]? $[ghost $[$gs:fcLoopBinder]*]?
      $[inv $[$is:fcLoopInv]*]? $[mem $mp:term]? $[exit $ep:term]?
      $[break $bp:term after $ap:term]? decreasing $meas:term $[wf $lt:term $wf:term]?) := stx
    | throwUnsupportedSyntax
  evalTacFloopImpl "floop_tailrec" true ps mv gs is mp ep bp ap meas lt wf

@[grind_tactic LeanQbe.T.grindFloopTac]
public def evalGrindFloop : GrindTactic := fun stx => do
  let `(grind| floop $ps:fcLoopBinder* $[at $mv:ident]? $[ghost $[$gs:fcLoopBinder]*]?
      $[inv $[$is:fcLoopInv]*]? $[mem $mp:term]? $[exit $ep:term]?
      $[break $bp:term after $ap:term]? decreasing $meas:term $[wf $lt:term $wf:term]?) := stx
    | throwUnsupportedSyntax
  evalGrindFloopImpl "floop" false ps mv gs is mp ep bp ap meas lt wf

@[tactic LeanQbe.T.tacFloop]
public def evalTacFloop : Tactic := fun stx => do
  let `(tactic| floop $ps:fcLoopBinder* $[at $mv:ident]? $[ghost $[$gs:fcLoopBinder]*]?
      $[inv $[$is:fcLoopInv]*]? $[mem $mp:term]? $[exit $ep:term]?
      $[break $bp:term after $ap:term]? decreasing $meas:term $[wf $lt:term $wf:term]?) := stx
    | throwUnsupportedSyntax
  evalTacFloopImpl "floop" false ps mv gs is mp ep bp ap meas lt wf

end

end FC.TailrecLoop
