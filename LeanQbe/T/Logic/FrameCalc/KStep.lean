module

public import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.Std
public import Kraken.Tactics

/-!
# `framecalc` Kraken `kstep` adapter

`kframe` (a `sym =>` tactic) frames the heap goal `kstep` returns for a load or store:

1. The heap goal `(Eq (?bs.At a) ⋆ ?R) m`, the coupled `?bs.length = n`, and every other goal
   sharing their metavariables (the continuation, for loads) form one root goal list.
2. The heap goal and its length goal are cleaned with `simp` (Kraken's address arithmetic and
   width matches).
3. `framecalc` frames them; facts about post-store heaps `Mem.storeInt m …` come from the `Store`
   module's heap procedure. The continuation is left in the extended context.
-/

set_option autoImplicit false

public meta section

namespace FC.KStep

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

def isHeapGoal (g : Meta.Grind.Goal) : MetaM Bool := do
  let t ← instantiateMVars (← g.mvarId.getType)
  return t.getAppFn.isConstOf ``Std.ExtHashMap.sep && t.hasExprMVar

/-- `simp` a goal; returns `none` if `simp` closed it, or the (possibly unchanged) goal. -/
def simpGoal (g : MVarId) : TermElabM (Option MVarId) := do
  let r ← observing? do
    Term.withoutErrToSorry <|
      Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic (← `(tactic| simp))))
  match r with
  | some [] => return none
  | some [g'] => return some g'
  | _ => return some g

syntax (name := kframeTac) "kframe" : grind

@[grind_tactic kframeTac] def evalKFrame : GrindTactic := fun _ => do
  let goals ← Elab.Tactic.Grind.getGoals
  let some memG ← goals.findM? (fun g => do return (← isHeapGoal g)) |
    throwError "kframe: no heap goal"
  let mvs ← getMVarsNoDelayed (← instantiateMVars (← memG.mvarId.getType))
  let sharing ← goals.filterM fun g => do
    if g.mvarId == memG.mvarId || mvs.contains g.mvarId then return false
    let t ← instantiateMVars (← g.mvarId.getType)
    return (← getMVarsNoDelayed t).any mvs.contains
  -- expose the heap term (look through the stepper's state `let`s) and clean only the heap
  -- predicate with `simp` (Kraken's address arithmetic and width matches); the heap term itself is
  -- left as `kstep` built it, so it stays comparable with earlier facts
  let memId ← memG.mvarId.withContext do
    let t ← instantiateMVars (← memG.mvarId.getType)
    let mem ← FC.normMem t.appArg!
    let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
      (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← Meta.simp t.appFn! ctx (simprocs := #[← Simp.getSimprocs])
    let t' := mkApp r.expr mem
    match r.proof? with
    | none => memG.mvarId.replaceTargetDefEq t'
    | some pf => memG.mvarId.replaceTargetEq t' (← mkCongrFun pf mem)
  let mut roots := [memId]
  let mut contRoots := #[]
  for g in sharing do
    let t ← instantiateMVars (← g.mvarId.getType)
    if t.isAppOf `Effects.All then
      roots := roots ++ [g.mvarId]
      contRoots := contRoots.push g.mvarId
    else if let some g' ← simpGoal g.mvarId then
      roots := roots ++ [g']
  -- framecalc's own E-graph (pure hypotheses, its Grind configuration), not the `sym` goal's
  let res ← FC.runIsolated memId fun eg => FC.runFrame roots eg { contRoots }
  let others ← goals.filterM fun g => do
    return !(roots.contains g.mvarId) && g.mvarId != memG.mvarId &&
      !(sharing.any (·.mvarId == g.mvarId)) && !(← g.mvarId.isAssigned)
  Elab.Tactic.Grind.setGoals (others ++ res)

end FC.KStep

end
