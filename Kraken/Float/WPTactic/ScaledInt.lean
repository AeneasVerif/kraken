module

public meta import Lean
public import Kraken.Float.WPTactic.Core

public section

/-!
# WPTactic.ScaledInt: Monad-Free Native-CPS Exact Scaled-Integer Executor (`step_fp`)

Symbolic executor for straight-line native-CPS `NondetNormalFloat` kernels over any concrete
`Float.Model.Format` (`binary16`, `bfloat16`, `binary32`, `binary64`/`fp64`, `fp80`, `binary128`,
etc.), supporting exact operations (`fpConst`, `mul`, `add`, `sub`, `convert`) plus sequential or
interleaved all-6-modes faithful-rounding alpha carries (`lo + alpha`, `alpha + lo`, `sub s alpha`,
`sub lo cl`).
-/

namespace WPTactic

open Lean Meta Elab Tactic NondetNormalFloat

public meta section
namespace ScaledInt

private def mkIntPow2 (shift : Nat) : Expr := mkIntPowNat (mkIntLit 2) (mkNatLit shift)

private def getIntOrNatLit? (expr : Expr) : MetaM (Option Int) := do
  if let some i ← getIntValue? expr then return some i
  return (← getNatValue? expr).map Int.ofNat

/-- Recursively evaluate a ground `Int` or `Nat` expression, falling back to `whnf` for
concrete format projections such as `Format.mantissaBits fp64`. -/
partial def evalInt? (expr : Expr) : MetaM (Option Int) := do
  if let some i ← getIntOrNatLit? expr then return some i
  let binOp (a b : Expr) (f : Int → Int → Option Int) : MetaM (Option Int) := do
    match ← evalInt? a, ← evalInt? b with
    | some x, some y => return f x y
    | _, _ => return none
  match_expr expr with
  | Neg.neg _ _ a => return (← evalInt? a).map (- ·)
  | Int.ofNat a => evalInt? a
  | Int.natAbs a => return (← evalInt? a).map (Int.ofNat ·.natAbs)
  | HAdd.hAdd _ _ _ _ a b => binOp a b (some <| · + ·)
  | HSub.hSub _ _ _ _ a b => binOp a b (some <| · - ·)
  | HMul.hMul _ _ _ _ a b => binOp a b (some <| · * ·)
  | HDiv.hDiv _ _ _ _ a b => binOp a b fun x y => if y == 0 then none else some (x / y)
  | HPow.hPow _ _ _ _ a b => binOp a b fun x y => if y < 0 then none else some (x ^ y.toNat)
  | _ => getIntOrNatLit? (← whnf expr)

/-- Extract `(formatExpr, mantissaBits)` for any concrete `Float.Model.Format`. -/
def getFormatInfo? (formatExpr : Expr) : MetaM (Option (Expr × Nat)) := do
  let some mantissaBits ← evalInt? (mkApp (mkConst ``Float.Model.Format.mantissaBits) formatExpr)
    | return none
  return if mantissaBits < 2 then none else some (formatExpr, mantissaBits.toNat)

/-- Normalize the upper bound in `bndProof : Bnd B m` to a literal `Int` via `bnd_cast`. -/
private def normalizeBoundProof (mantExpr bndProof : Expr) : MetaM Expr := do
  let curBound := (← inferType bndProof).appFn!.appArg!
  let some boundVal ← evalInt? curBound | return bndProof
  let boundLit := mkIntLit boundVal
  if curBound == boundLit then return bndProof
  return mkApp5 (mkConst ``bnd_cast) curBound boundLit mantExpr
    (← mkDecideProof (mkIntEq curBound boundLit)) bndProof

/-- Apply a scaled-integer WP lemma whose final explicit argument is the continuation, discharging
`none` arguments via `decide` and automatically casting `Rep` exponents and widening `Bnd`s. -/
private def applyScaledWPLemma (mvar : MVarId) (lemmaName : Name) (args : Array (Option Expr))
    (shift? : Option Nat := none) : MetaM MVarId := do
  let (lemmaArgs, binderInfos, explicitArgs) ← Core.unifyLemma mvar lemmaName
  if let some shift := shift? then
    for (arg, bi) in lemmaArgs.zip binderInfos do
      if !bi.isExplicit && (← inferType arg).isConstOf ``Nat && (← isDefEq arg (mkNatLit shift)) then
        break
  let argPairs := explicitArgs.pop.zip args
  for (param, arg?) in argPairs do
    if let some arg := arg? then discard <| isDefEq param arg
  for (param, arg?) in argPairs do
    if ← param.mvarId!.isAssigned then continue
    let expectedTy ← instantiateMVars (← param.mvarId!.getType)
    let proof ← match arg? with
      | none => mkDecideProof expectedTy
      | some arg =>
        let actualTy ← instantiateMVars (← inferType arg)
        if expectedTy.isAppOfArity ``Rep 4 && actualTy.isAppOfArity ``Rep 4 then
          let expEq ← mkDecideProof (mkIntEq actualTy.getAppArgs[1]! expectedTy.getAppArgs[1]!)
          mkAppM ``rep_cast_exp #[expEq, arg]
        else if expectedTy.isAppOfArity ``Bnd 2 && actualTy.isAppOfArity ``Bnd 2 then
          let leProof ← mkDecideProof (mkIntLE actualTy.appFn!.appArg! expectedTy.appFn!.appArg!)
          mkAppM ``bnd_mono #[arg, leProof]
        else pure arg
    unless ← isDefEq param proof do
      throwError "step_fp: argument mismatch for `{lemmaName}`"
  mvar.assign (mkAppN (mkConst lemmaName) lemmaArgs)
  return explicitArgs.back!.mvarId!

/-- Tracks rounding-constant `alpha_k` values and intermediate faithful-rounding carry states. -/
private inductive CarryTag where
  | none
  | alpha (carryExp : Int)
  | carrySum (loFVar : FVarId) (carryExp : Int) (shift : Nat) (quotExpr remBndProof quotBndProof : Expr)
  | carryVal (loFVar : FVarId) (shift : Nat) (quotExpr remBndProof : Expr)

private structure TrackedVar where
  fmtInfo : Expr × Nat
  expVal : Int
  mantExpr : Expr
  repProof : Expr
  bndProof : Expr
  carryTag : CarryTag := .none

private abbrev VarMap := Std.HashMap FVarId TrackedVar
private abbrev StepM := StateT (MVarId × VarMap) MetaM

private def withGoalCtx {α : Type} (action : MetaM α) : StepM α := do
  (← get).1.withContext action

private def mkGoalAppM (declName : Name) (args : Array Expr) : StepM Expr :=
  withGoalCtx (mkAppM declName args)

private def resolveFVar? (expr : Expr) : MetaM (Option FVarId) := do
  if expr.isFVar then return expr.fvarId? else return (← whnf expr).fvarId?

private def lookupVar (expr : Expr) : StepM (FVarId × TrackedVar) := do
  let some varId ← withGoalCtx (resolveFVar? expr)
    | throwError "step_fp: operand is not a local variable: {expr}"
  let some varInfo := (← get).2[varId]?
    | throwError "step_fp: untracked floating-point variable: {expr}"
  return (varId, varInfo)

private def classifyAlpha (mantissaBits : Nat) (isThree : Bool) (expVal : Int) : CarryTag :=
  if isThree && expVal ≥ (mantissaBits : Int) - 2 then
    .alpha (expVal - ((mantissaBits : Int) - 2))
  else .none

private def updateRepDecl (mvar : MVarId) (repHypId varId : FVarId) (fmtInfo : Expr × Nat)
    (expVal : Int) (mantExpr : Expr) : MetaM MVarId :=
  mvar.replaceLocalDeclDefEq repHypId
    (mkApp4 (mkConst ``Rep) fmtInfo.1 (mkIntLit expVal) mantExpr (.fvar varId))

/-- Construct a normalized `Bnd |mVal| mExpr` proof without exposing `Int.natAbs` in the bound type. -/
private def mkLitBnd (mExpr : Expr) (mVal : Int) : MetaM Expr := do
  let raw := mkApp (mkConst ``bnd_lit) mExpr
  let rawB := (← inferType raw).appFn!.appArg!
  let bLit := mkIntLit mVal.natAbs
  return mkApp5 (mkConst ``bnd_cast) rawB bLit mExpr (← mkDecideProof (mkIntEq rawB bLit)) raw

/-- Scan the local context for `Rep f e m x` and `Bnd B m` hypotheses. -/
private def scanContext : MetaM VarMap := do
  let mut boundHyps : Array (Expr × Expr) := #[]
  let mut repHyps : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    match_expr ← instantiateMVars decl.type with
    | WPTactic.Bnd _ mantExpr => boundHyps := boundHyps.push (← whnf mantExpr, decl.toExpr)
    | WPTactic.Rep fmtExpr expExpr mantExpr varExpr =>
      repHyps := repHyps.push (fmtExpr, expExpr, mantExpr, varExpr, decl.toExpr)
    | _ => pure ()
  let mut vars : VarMap := {}
  for (fmtExpr, expExpr, mantExpr, varExpr, repProofRaw) in repHyps do
    let .fvar varId ← whnf varExpr | continue
    let some fmtInfo ← getFormatInfo? fmtExpr | continue
    let some expVal ← evalInt? expExpr | continue
    let mantNorm ← whnf mantExpr
    let mut bndProof? ← boundHyps.findSomeM? fun (bndMant, bndHyp) => do
      if ← isDefEq bndMant mantNorm then return some (← normalizeBoundProof mantNorm bndHyp)
      else return none
    if bndProof?.isNone then
      if let some mantVal ← evalInt? mantNorm then
        bndProof? := some (← mkLitBnd mantNorm mantVal)
    if let some bndProof := bndProof? then
      let repProof ← if expExpr == mkIntLit expVal then pure repProofRaw
        else mkAppM ``rep_cast_exp #[← mkDecideProof (mkIntEq expExpr (mkIntLit expVal)), repProofRaw]
      let carryTag := classifyAlpha fmtInfo.2 (mantNorm == mkIntLit 3) expVal
      vars := vars.insert varId { fmtInfo, expVal, mantExpr := mantNorm, repProof, bndProof, carryTag }
  return vars

private def finishStep (varName : Name) (fmtInfo : Expr × Nat) (expVal : Int)
    (mantExpr bndProofRaw : Expr) (lemmaName : Name) (preArgs : Array (Option Expr))
    (defineMant := false) (shift? : Option Nat := none) (carryTag : CarryTag := .none) : StepM Unit := do
  let baseName := varName.eraseMacroScopes
  let (mvar, vars) ← get
  let (mvar, mantExpr) ← if defineMant then
    let (mantId, mvar') ← (← mvar.define (.mkSimple s!"m_{baseName}") (mkConst ``Int) mantExpr).intro1P
    pure (mvar', .fvar mantId)
  else pure (mvar, mantExpr)
  set (← mvar.withContext do
    let bndProof ← normalizeBoundProof mantExpr bndProofRaw
    let nextGoal ← applyScaledWPLemma mvar lemmaName (preArgs ++ #[some bndProof, none, none]) shift?
    let (#[varId, repHypId], mvar') ← nextGoal.introN 2 [varName, .mkSimple s!"hrep_{baseName}"]
      | throwError "step_fp: introN failed"
    let mvar' ← updateRepDecl mvar' repHypId varId fmtInfo expVal mantExpr
    return (mvar', vars.insert varId {
      fmtInfo, expVal, mantExpr, repProof := .fvar repHypId, bndProof, carryTag
    }))

private def stepLinear (isSub : Bool) (varName : Name) (lhsVar rhsVar : TrackedVar) : StepM Unit := do
  let ((lhsMant, rhsMant), (lhsBnd, rhsBnd), lemmaName, shift?) ← withGoalCtx do
    if lhsVar.expVal == rhsVar.expVal then
      return ((lhsVar.mantExpr, rhsVar.mantExpr), (lhsVar.bndProof, rhsVar.bndProof),
        if isSub then ``wp_sub_eq else ``wp_add_eq, none)
    let shiftLeft := lhsVar.expVal > rhsVar.expVal
    let (hiVar, loVar) := if shiftLeft then (lhsVar, rhsVar) else (rhsVar, lhsVar)
    let shift := (hiVar.expVal - loVar.expVal).toNat
    let shiftedMant := mkIntMul hiVar.mantExpr (mkIntPow2 shift)
    let pow2Nonneg ← mkDecideProof (mkIntLE (mkIntLit 0) (mkIntPow2 shift))
    let shiftedBnd ← mkAppM ``bnd_mul_pos_right #[hiVar.bndProof, pow2Nonneg]
    return if shiftLeft then
      ((shiftedMant, rhsVar.mantExpr), (shiftedBnd, rhsVar.bndProof),
        if isSub then ``wp_sub_shl else ``wp_add_shl, some shift)
    else
      ((lhsVar.mantExpr, shiftedMant), (lhsVar.bndProof, shiftedBnd),
        if isSub then ``wp_sub_shr else ``wp_add_shr, some shift)
  let combinedMant := (if isSub then mkIntSub else mkIntAdd) lhsMant rhsMant
  let combinedBnd ← mkGoalAppM (if isSub then ``bnd_sub else ``bnd_add) #[lhsBnd, rhsBnd]
  finishStep varName lhsVar.fmtInfo (min lhsVar.expVal rhsVar.expVal) combinedMant combinedBnd
    lemmaName #[some lhsVar.repProof, some rhsVar.repProof] (defineMant := true) (shift? := shift?)

private def stepAlphaCarry (varName : Name) (alphaOnLeft : Bool) (loFVar : FVarId)
    (loVar alphaVar : TrackedVar) (carryExp : Int) : StepM Unit := do
  let (mvar, vars) ← get
  set (← mvar.withContext do
    let shift := (carryExp - loVar.expVal).toNat
    if shift == 0 || loVar.expVal + shift != carryExp then
      throwError "step_fp: invalid alpha carry shift (carryExp={carryExp}, loExp={loVar.expVal})"
    let (lemmaName, firstRep, secondRep) :=
      if alphaOnLeft then (``wp_round_alpha_left, alphaVar.repProof, loVar.repProof)
      else (``wp_round_alpha, loVar.repProof, alphaVar.repProof)
    let nextGoal ← applyScaledWPLemma mvar lemmaName
      #[none, some firstRep, some secondRep, some loVar.bndProof, none, none] (some shift)
    let (#[quotId, sumId, remHypId, repHypId], mvar') ← nextGoal.introN 4
      [.mkSimple s!"q_{carryExp}", varName, .mkSimple s!"hrem_{carryExp}",
       .mkSimple s!"hrep_{varName.eraseMacroScopes}"]
      | throwError "step_fp: introN failed"
    let alphaScaled := mkIntMul (mkIntLit 3) (mkIntPow2 (loVar.fmtInfo.2 - 2))
    let (quotExpr, remBndProof) := (Expr.fvar quotId, Expr.fvar remHypId)
    let sumMant := mkIntAdd alphaScaled quotExpr
    let mvar' ← updateRepDecl mvar' repHypId sumId loVar.fmtInfo carryExp sumMant
    mvar'.withContext do
      let quotBndProof ← normalizeBoundProof quotExpr
        (← mkAppM ``bnd_carry_q #[loVar.bndProof, remBndProof])
      let alphaBnd ← mkLitBnd alphaScaled (3 * (2 : Int) ^ (loVar.fmtInfo.2 - 2))
      let sumBndProof ← normalizeBoundProof sumMant
        (← mkAppM ``bnd_add #[alphaBnd, quotBndProof])
      let carryTag := .carrySum loFVar carryExp shift quotExpr remBndProof quotBndProof
      return (mvar', vars.insert sumId { loVar with
        expVal := carryExp, mantExpr := sumMant, repProof := .fvar repHypId,
        bndProof := sumBndProof, carryTag }))

private partial def stepCPSLoop (stepIndex : Nat) : StepM Unit := do
  let (mvar, vars) ← get
  let target := (← mvar.withContext do instantiateMVars (← mvar.getType)).headBeta
  if target.isLet then
    let (aliasId, mvar') ← (← mvar.change target).intro1P
    let vars' ← mvar'.withContext do
      let some val := (← aliasId.getDecl).value? | return vars
      let some srcId ← resolveFVar? val | return vars
      return match vars[srcId]? with | some info => vars.insert aliasId info | none => vars
    set (mvar', vars')
    return ← stepCPSLoop stepIndex
  let some (op, cont) ← mvar.withContext (Core.peelCPS target) | return
  let op ← mvar.withContext (instantiateMVars op)
  let rawName := match cont with | .lam n _ _ _ => n | _ => .anonymous
  let varName := if rawName.isAnonymous then .mkSimple s!"v{stepIndex}" else rawName
  match op.getAppFn.constName?, op.getAppArgs with
  | some ``fpConst, #[fmtExpr, mantExpr, expExpr] =>
    let (fmtInfo, mantVal, expVal) ← withGoalCtx do
      let some fmtInfo ← getFormatInfo? fmtExpr | throwError "step_fp: unknown format {fmtExpr}"
      let some mantVal ← evalInt? mantExpr | throwError "step_fp: non-literal mantissa {mantExpr}"
      let some expVal ← evalInt? expExpr | throwError "step_fp: non-literal exponent {expExpr}"
      return (fmtInfo, mantVal, expVal)
    let constBnd ← withGoalCtx (mkLitBnd mantExpr mantVal)
    finishStep varName fmtInfo expVal mantExpr constBnd ``wp_ofRat
      #[some expExpr, some mantExpr] (carryTag := classifyAlpha fmtInfo.2 (mantVal == 3) expVal)
  | some ``mul, #[_, xExpr, yExpr] =>
    let ((_, xVar), (_, yVar)) := (← lookupVar xExpr, ← lookupVar yExpr)
    let prodBnd ← mkGoalAppM ``bnd_mul #[xVar.bndProof, yVar.bndProof]
    finishStep varName xVar.fmtInfo (xVar.expVal + yVar.expVal) (mkIntMul xVar.mantExpr yVar.mantExpr)
      prodBnd ``wp_mul #[some xVar.repProof, some yVar.repProof] (defineMant := true)
  | some ``add, #[_, xExpr, yExpr] =>
    let ((xId, xVar), (yId, yVar)) := (← lookupVar xExpr, ← lookupVar yExpr)
    match xVar.carryTag, yVar.carryTag with
    | _, .alpha carryExp => stepAlphaCarry varName false xId xVar yVar carryExp
    | .alpha carryExp, _ => stepAlphaCarry varName true yId yVar xVar carryExp
    | _, _ => stepLinear false varName xVar yVar
  | some ``sub, #[_, xExpr, yExpr] =>
    let ((xId, xVar), (_, yVar)) := (← lookupVar xExpr, ← lookupVar yExpr)
    if let (.carrySum loFVar carryExp shift quotExpr remBndProof quotBndProof, .alpha alphaExp) :=
        (xVar.carryTag, yVar.carryTag) then
      if carryExp == alphaExp then
        finishStep varName xVar.fmtInfo carryExp quotExpr quotBndProof ``wp_sub_alpha_cancel
          #[none, some xVar.repProof, some yVar.repProof]
          (carryTag := .carryVal loFVar shift quotExpr remBndProof)
        return ← stepCPSLoop (stepIndex + 1)
    if let .carryVal loFVar shift quotExpr remBndProof := yVar.carryTag then
      if loFVar == xId then
        finishStep varName xVar.fmtInfo xVar.expVal
          (mkIntSub xVar.mantExpr (mkIntMul quotExpr (mkIntPow2 shift))) remBndProof
          ``wp_sub_shr #[some xVar.repProof, some yVar.repProof]
          (defineMant := true) (shift? := some shift)
        return ← stepCPSLoop (stepIndex + 1)
    stepLinear true varName xVar yVar
  | some ``convert, #[_, dstFmtExpr, xExpr] =>
    let (_, xVar) ← lookupVar xExpr
    let some dstFmtInfo ← withGoalCtx (getFormatInfo? dstFmtExpr)
      | throwError "step_fp: unknown destination format {dstFmtExpr}"
    finishStep varName dstFmtInfo xVar.expVal xVar.mantExpr xVar.bndProof ``wp_convert
      #[some xVar.repProof] (carryTag := xVar.carryTag)
  | _, _ => return
  stepCPSLoop (stepIndex + 1)

/-- Symbolically execute a straight-line native-CPS `NondetNormalFloat` program and assert
tracked `Bnd` hypotheses for all output variables occurring in the remaining goal. -/
def runStepFP (mvar : MVarId) : MetaM MVarId := do
  let initialVars ← mvar.withContext scanContext
  let (_, (mvar', finalVars)) ← (stepCPSLoop 0).run (mvar, initialVars)
  let usedFVars ← mvar'.withContext do
    return (collectFVars {} (← instantiateMVars (← mvar'.getType))).fvarSet
  finalVars.toList.foldlM (init := mvar') fun cur (varId, varInfo) => do
    if !usedFVars.contains varId then return cur
    cur.withContext do
      let userName := (← varId.getDecl).userName.eraseMacroScopes
      let bndTy ← inferType varInfo.bndProof
      return (← (← cur.assert (.mkSimple s!"hbnd_{userName}") bndTy varInfo.bndProof).intro1P).2

private partial def synthBnd (hyps : Array (Expr × Expr)) (expr : Expr) : MetaM Expr := do
  match_expr expr with
  | HAdd.hAdd _ _ _ _ a b => mkAppM ``bnd_add #[← synthBnd hyps a, ← synthBnd hyps b]
  | HSub.hSub _ _ _ _ a b => mkAppM ``bnd_sub #[← synthBnd hyps a, ← synthBnd hyps b]
  | HMul.hMul _ _ _ _ a b => mkAppM ``bnd_mul #[← synthBnd hyps a, ← synthBnd hyps b]
  | _ =>
    if (← getIntOrNatLit? expr).isSome then return mkApp (mkConst ``bnd_lit) expr
    let some (_, h) ← hyps.findM? fun (m, _) => pure (m == expr) <||> withReducible (isDefEq m expr)
      | throwError "solve_bnd: no `Bnd` hypothesis for {expr}"
    return h

/-- Synthesize a `Bnd B' expr` proof structurally over `+`, `-`, `*`, literals, and local `Bnd`
hypotheses, then widen to `B` via `bnd_mono` + `decide`. -/
def runSolveBnd (mvar : MVarId) : MetaM Unit :=
  mvar.withContext do
    let target ← instantiateMVars (← mvar.getType)
    let_expr WPTactic.Bnd boundExpr mantExpr := target
      | throwError "solve_bnd: expected `Bnd B m` goal"
    let hyps ← (← getLCtx).foldlM (init := #[]) fun acc decl => do
      if decl.isImplementationDetail then return acc
      match_expr ← instantiateMVars decl.type with
      | WPTactic.Bnd _ m => return acc.push (m, decl.toExpr)
      | _ => return acc
    let raw ← synthBnd hyps mantExpr
    let rawB := (← inferType raw).appFn!.appArg!
    mvar.assign (← mkAppM ``bnd_mono #[raw, ← mkDecideProof (mkIntLE rawB boundExpr)])

end ScaledInt
end

elab "step_fp" : tactic => do replaceMainGoal [← ScaledInt.runStepFP (← getMainGoal)]
elab "solve_bnd" : tactic => do ScaledInt.runSolveBnd (← getMainGoal); replaceMainGoal []

end WPTactic
