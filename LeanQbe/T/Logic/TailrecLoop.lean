module

public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.TailrecLoopLemmas
public import LeanQbe.T.Logic.TailrecLoopSyntax

/-!
# Tail-Recursive Loop Proof Rules (`TailrecLoop`) & FrameCalc `floop_tailrec` / `floop`

Public re-export facade for pure relational tail-recursive loop rules (`TailrecLoopLemmas`) and
tactic syntax/entrypoints (`TailrecLoopSyntax`, delegating to `TailrecLoopTactics` via
`public meta import` so non-`meta` proof closures do not deserialize compiled IR).
-/
