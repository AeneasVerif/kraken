module

public meta import Lean
public import Kraken.Float.WPTactic.Lemmas

public section

/-!
# WPTactic.Core: Monad-Free Tactics for `WP` Proofs

Reusable weakest-precondition tactics across `NondetNormalFloat`, `NondetFloat`, and
`NondetFlushFloat`, strictly monad-free (native CPS plus optional monad-free `wpBind`/`wpPure`):
- `wp_mono`: automatically proves monotonicity `(∀ r, Q r → Q' r) → prog Q → prog Q'`.
- `wp_step` / `wp_step using h` / `wp_steps`: peels native-CPS steps without `InVal`/`val` boilerplate.
-/

namespace WPTactic

open Lean Meta Elab Tactic NondetFloatCore

public meta section
namespace Core

/-- Mapping from each rounded-float model namespace to its monotonicity/step lemma namespace. -/
private def modelNamespaces : List (Name × Name) :=
  [(`NondetFloatCore, `WPTactic),
   (`NondetNormalFloat, `WPTactic.Normal),
   (`NondetFloat, `WPTactic.Full),
   (`NondetFlushFloat, `WPTactic.Flush)]

/-- Look up the monotonicity lemma `<namespace>.<op>_mono` for a `WP` operation constant. -/
private def findMonoLemma? (env : Environment) : Name → Option Name
  | .str ns op =>
    let targetNs? := modelNamespaces.lookup ns
    let normalizedOp := match targetNs?, op with
      | some _, "ofInt" => "ofRat"
      | some _, "toInt" | some _, "toIntTrunc" => "toIntBy"
      | _, _ => op
    let candidate := Name.str (targetNs?.getD ns) (normalizedOp ++ "_mono")
    if env.contains candidate then some candidate else none
  | _ => none

/-- Peel a native-CPS application `op args... cont` (also unfolding monad-free `wpBind`/`wpPure`). -/
partial def peelCPS (expr : Expr) : MetaM (Option (Expr × Expr)) := do
  let expr ← instantiateMVars expr
  if expr.isLet then return none
  if let .const fnName _ := expr.getAppFn then
    if fnName.getString! ∈ ["wpBind", "wpPure"] then
      if let some unfolded ← unfoldDefinition? expr then
        return ← peelCPS unfolded.headBeta
    if fnName == ``ite || fnName == ``dite then return none
    if expr.isApp then return some (expr.appFn!, expr.appArg!)
  let reduced ← whnfCore expr
  if reduced != expr then peelCPS reduced else return none

/-- Unify `lemmaName`'s conclusion with `mvar`'s goal; returns `(allArgs, binderInfos, explicitArgs)`. -/
def unifyLemma (mvar : MVarId) (lemmaName : Name) :
    MetaM (Array Expr × Array BinderInfo × Array Expr) := do
  let (args, binderInfos, conclusion) ← forallMetaTelescope (← inferType (mkConst lemmaName))
  unless ← isDefEq conclusion (← mvar.getType) do
    throwError "goal mismatch for `{lemmaName}`"
  let explicitArgs := (args.zip binderInfos).filterMap fun (arg, bi) =>
    if bi.isExplicit then some arg else none
  return (args, binderInfos, explicitArgs)

private partial def wpMonoLoop (mvar : MVarId) (hypMono : FVarId) (postQ postQ' : Expr)
    (fuel : Nat := 200) : MetaM Unit := do
  if fuel == 0 then throwError "wp_mono: recursion limit reached"
  mvar.withContext do
    let target ← instantiateMVars (← mvar.getType)
    let recurse goal := wpMonoLoop goal hypMono postQ postQ' (fuel - 1)
    if target.isLet then
      return ← recurse (← mvar.intro1P).2
    let .forallE _ lhsRaw rhsRaw _ := target
      | throwError "wp_mono: expected implication `prog Q → prog Q'`, got{indentExpr target}"
    if rhsRaw.hasLooseBVars then
      throwError "wp_mono: unexpected dependent implication{indentExpr target}"
    let lhs := lhsRaw.headBeta
    let rhs := rhsRaw.headBeta
    if lhs != lhsRaw || rhs != rhsRaw then
      return ← recurse (← mvar.change (← mkArrow lhs rhs))
    if lhs.isApp && rhs.isApp && lhs.appFn! == postQ && rhs.appFn! == postQ' then
      if ← isDefEq lhs.appArg! rhs.appArg! then
        mvar.assign (mkApp (.fvar hypMono) lhs.appArg!)
        return
    if lhs.isAppOf ``ite && rhs.isAppOf ``ite then
      return ← (← mvar.apply (mkConst ``wp_ite_mono)).forM recurse
    if lhs.isLet || rhs.isLet then
      let zetaStep e := if e.isLet then e.letBody!.instantiate1 e.letValue! else e
      return ← recurse (← mvar.change (← mkArrow (zetaStep lhs) (zetaStep rhs)))
    if let .const fnName _ := lhs.getAppFn then
      if let some monoLemma := findMonoLemma? (← getEnv) fnName then
        if let some subgoals ← observing? (mvar.apply (mkConst monoLemma)) then
          return ← subgoals.forM fun subgoal => do recurse (← subgoal.intro1P).2
      if let (some lhs', some rhs') := (← unfoldDefinition? lhs, ← unfoldDefinition? rhs) then
        return ← recurse (← mvar.change (← mkArrow lhs'.headBeta rhs'.headBeta))
    if ← isDefEq lhs rhs then
      let (hypId, mvar') ← mvar.intro1P
      mvar'.assign (.fvar hypId)
      return
    throwError "wp_mono: stuck on goal{indentExpr target}"

/-- Automatically prove monotonicity `prog Q → prog Q'` across rounded `WP` models. -/
def runWPMono (mvar : MVarId) : MetaM Unit := do
  let mut cur := mvar
  for _ in [:8] do
    let .forallE _ dom body _ ← cur.withContext do instantiateMVars (← cur.getType) | break
    if body.hasLooseBVars then
      cur := (← cur.intro1P).2
    else if dom matches .forallE _ _ (.forallE _ _ _ _) _ then
      cur := (← cur.intro1P).2
      break
    else break
  let (hypMono, postQ, postQ') ← cur.withContext do
    let found ← (← getLCtx).findDeclRevM? fun decl => do
      if decl.isImplementationDetail then return none
      match ← instantiateMVars decl.type with
      | .forallE _ _ (.forallE _ (.app postQ _) (.app postQ' body) _) _ =>
        return if !body.hasLooseBVar 0 then some (decl.fvarId, postQ, postQ') else none
      | _ => return none
    let some result := found | throwError "wp_mono: missing monotonicity hypothesis `∀ r, Q r → Q' r`"
    return result
  wpMonoLoop cur hypMono postQ postQ'

/-- Find a local hypothesis `a.val = .fin s q` (when `useVal = true`) or
`a.normVal? = some (.fin s q)` (when `useVal = false`). -/
private def findFiniteHyp? (useVal : Bool) (operand : Expr) : MetaM (Option Expr) := do
  (← getLCtx).findDeclM? fun decl => do
    if decl.isImplementationDetail then return none
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | return none
    let targetOperand? := match useVal, lhs.getAppFn.constName?, lhs.getAppArgs with
      | true, some ``Bits.val, #[_, x] =>
        if rhs.isAppOf ``Val.fin then some x else none
      | false, some ``Bits.normVal?, #[_, x] =>
        if rhs.isAppOfArity ``Option.some 2 && rhs.appArg!.isAppOf ``Val.fin then some x else none
      | _, _, _ => none
    if let some x := targetOperand? then
      if ← isDefEq x operand then return some decl.toExpr
    return none

/-- Look up `(useVal, operandArgIndices, stepLemmaName)` for a `WP` operation. -/
private def findStepRule? (env : Environment) (fnName : Name) (numArgs : Nat) :
    Option (Bool × Array Nat × Name) := do
  let .str ns op := fnName | none
  let targetNs ← modelNamespaces.lookup ns
  let useVal := ns == `NondetFloat
  let suffix := if useVal then "_of_val" else "_of_normVal?"
  let (operandIndices, lemmaShortName) ← match op, numArgs with
    | "ofRat", _ | "ofInt", _ => some (#[], "ofRat_step")
    | "add", 3 | "mul", 3 | "div", 3 => some (#[1, 2], op ++ suffix)
    | "fma", 4 => some (#[1, 2, 3], op ++ suffix)
    | "sqrt", 2 => some (#[1], op ++ suffix)
    | _, _ => none
  let lemmaName := Name.str targetNs lemmaShortName
  if env.contains lemmaName then some (useVal, operandIndices, lemmaName) else none

/-- Peel a single native-CPS step from `mvar`. -/
def runWPStepOne (mvar : MVarId) (customRule? : Option Expr := none) : MetaM (List MVarId) :=
  mvar.withContext do
    let target ← instantiateMVars (← mvar.getType)
    if target.isLet then return [(← mvar.intro1P).2]
    if let some rule := customRule? then return ← mvar.apply rule
    let some (op, cont) ← peelCPS target
      | throwError "wp_step: goal is not a native-CPS step{indentExpr target}"
    let binderName := match cont with
      | .lam n _ _ _ => if n.isAnonymous then `r else n
      | _ => `r
    let .const fnName _ := op.getAppFn
      | throwError "wp_step: head is not a constant{indentExpr op}"
    let env ← getEnv
    if let .str `NondetFloatCore opName := fnName then
      let stepLemma := Name.str `WPTactic (opName ++ "_step")
      if env.contains stepLemma then return ← mvar.apply (mkConst stepLemma)
    let args := op.getAppArgs
    let some (useVal, operandIndices, lemmaName) := findStepRule? env fnName args.size
      | throwError "wp_step: unsupported head operation `{fnName}`"
    let operandHyps ← operandIndices.mapM fun idx => do
      let some hyp ← findFiniteHyp? useVal args[idx]!
        | throwError "wp_step: missing finite-value hypothesis for {args[idx]!}"
      return hyp
    let (lemmaArgs, _, explicitArgs) ← unifyLemma mvar lemmaName
    for (param, hyp) in explicitArgs.zip operandHyps do
      unless ← isDefEq param hyp do
        throwError "wp_step: operand hypothesis mismatch for `{lemmaName}`"
    mvar.assign (mkAppN (mkConst lemmaName) lemmaArgs)
    let sideGoals ← explicitArgs[operandHyps.size : explicitArgs.size - 1].toList.filterMapM fun m =>
      return if ← m.mvarId!.isAssigned then none else some m.mvarId!
    let hypName := Name.mkSimple s!"h{binderName.eraseMacroScopes}"
    let (_, contGoal) ← explicitArgs.back!.mvarId!.introN 2 [binderName, hypName]
    return sideGoals ++ [contGoal]

/-- Repeatedly peel native-CPS steps until stuck (stopping cleanly at `if` branches). -/
partial def runWPSteps (mvar : MVarId) (fuel : Nat := 200) : MetaM (List MVarId) := do
  if fuel == 0 then return [mvar]
  let some subgoals ← observing? (runWPStepOne mvar none) | return [mvar]
  match subgoals with
  | [] => return []
  | first :: rest => return (← runWPSteps first (fuel - 1)) ++ rest

end Core
end

elab "wp_mono" : tactic => do Core.runWPMono (← getMainGoal); replaceMainGoal []
elab "wp_step" : tactic => do replaceMainGoal (← Core.runWPStepOne (← getMainGoal))
elab "wp_step" " using " ruleTerm:term : tactic => withMainContext do
  replaceMainGoal (← Core.runWPStepOne (← getMainGoal) (some (← elabTerm ruleTerm none)))
elab "wp_steps" : tactic => do replaceMainGoal (← Core.runWPSteps (← getMainGoal))

end WPTactic
