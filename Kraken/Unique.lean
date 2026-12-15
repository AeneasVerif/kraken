module

public meta import Lean.Elab.Tactic.Basic

open Lean Meta Elab Tactic

namespace Kraken.Unique

public meta def findUnique (target : Expr) : MetaM Expr := do
  let targetName? := (← whnfR target).getAppFn.constName?
  let project (e : Expr) : MetaM Expr := do
    let some t := targetName? | return e
    let some s := (← whnfR (← inferType e)).getAppFn.constName? | return e
    let some path := getPathToBaseStructure? (← getEnv) t s | return e
    path.foldlM (fun acc proj => mkAppM proj #[acc]) e
  let found ← (← getLocalHyps).filterMapM fun e => do
    let e ← project e
    return if ← withoutModifyingState (isDefEq (← inferType e) target) then some e else none
  match found with
  | #[e] =>
    discard <| isDefEq (← inferType e) target
    return e
  | #[] =>
    throwError "failed to find a contextual value of type{indentExpr target}\nin the local context"
  | found =>
    let list := MessageData.joinSep (← found.toList.mapM fun e => return m!"{e} : {← inferType e}") "\n"
    throwError "ambiguous contextual value of type{indentExpr target}\n\
      Possible candidates in the local context:{indentD list}\n\n\
      Pass the argument explicitly to disambiguate."

elab "unique" : tactic => do
  if (← getUnsolvedGoals).isEmpty then return
  withMainContext do
    closeMainGoal `unique (← findUnique (← getMainTarget))

end Kraken.Unique
