module

public import Lean.Elab.Command
meta import Lean.Elab.Command

/-!
# framecalc v2: heartbeat budget command (test utility)
-/

set_option autoImplicit false

public section

open Lean Elab

/-- `fc_budget N in decl`: elaborate `decl` synchronously, report its heartbeats (thousands), and
fail if they exceed `N` (regression gate, §14). -/
elab "fc_budget " n:num " in " cmd:command : command => do
  let budget := n.getNat
  let h0 ← IO.getNumHeartbeats
  Command.withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
    Command.elabCommand cmd
  let used := ((← IO.getNumHeartbeats) - h0) / 1000
  logInfo m!"fc_budget: {used}k heartbeats (budget {budget}k)"
  if used > budget then
    throwError "fc_budget: {used}k heartbeats exceed the budget {budget}k"

end
