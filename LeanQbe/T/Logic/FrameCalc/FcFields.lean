module

public import LeanQbe.T.Logic.FrameCalc.Registry
meta import Lean.Elab.Command

/-!
# `fc_fields` — Named Conjunct Projections for Predicate Bundles

Provides the `fc_fields <DefName> => field1, field2, ..., fieldN` command, which
unfolds `<DefName>` once, peels leading `let`-bindings, walks the right-nested `And`
spine, checks `N` matches the conjunct count, and emits named projection theorems
`<DefName>.field_i` without touching `<DefName>`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.FC.Fields

open Lean Elab Meta Command

public section

/-- Syntax: `fc_fields <DefName> => field1, field2, ..., fieldN` emits named projection
theorems `<DefName>.field_i` along the right-nested `And` spine of `<DefName>`. -/
declare_syntax_cat fcFieldSpec
syntax ident : fcFieldSpec
syntax "_" : fcFieldSpec
syntax "(" fcFieldSpec,+ ")" : fcFieldSpec

syntax (name := fcFieldsCmd) "fc_fields " ident " => " fcFieldSpec,+ : command
syntax (name := fcFieldsFlatCmd) "fc_fields! " ident " => " fcFieldSpec,+ : command

end

meta section

@[noinline] private def failCmdAt (stx : Syntax) (msg : String) : CommandElabM Empty :=
  throw (.error stx (MessageData.ofFormat msg))

@[noinline] private def failMetaStr (msg : String) : MetaM Empty := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def setExportingMeta (b : Bool) : MetaM Unit :=
  modifyEnv (·.setExporting b)

@[noinline] private def withExportingBool {α : Type} (exporting : Bool) (act : MetaM α) :
    MetaM α := do
  let env ← getEnv
  let old := env.isExporting
  if !env.header.isModule || old == exporting then
    act
  else
    setExportingMeta exporting
    try
      let r ← act
      setExportingMeta old
      return r
    catch e =>
      setExportingMeta old
      throw e

private def mkLevelParams : List Name → List Level
  | [] => []
  | p :: ps => mkLevelParam p :: mkLevelParams ps

private partial def hasNameGo (xs : Array Name) (n : Name) (i : Nat) : Bool :=
  if h : i < xs.size then
    if xs[i] == n then true else hasNameGo xs n (i + 1)
  else false

private partial def pickBinderNameGo (used : Array Name) (base : Name) (i : Nat) : Name :=
  let cand := Name.mkSimple s!"{base}_{i}"
  if i ≥ used.size + 1 then cand
  else if hasNameGo used cand 0 then pickBinderNameGo used base (i + 1) else cand

/-- Pick a fresh local binder name not colliding with existing parameter names. -/
private def pickBinderName (used : Array Name) (base : Name := `h) : Name :=
  if !hasNameGo used base 0 then base else pickBinderNameGo used base 0

/-- Walk the `And` spine (or full tree when `flatten := true`) of `e`, collecting
`(conjunct, proof)` pairs. -/
private partial def splitAnd (flatten : Bool) (e proof : Expr)
    (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  let e' := e.consumeMData
  if e'.isAppOfArity ``And 2 then
    let lhs := e'.appFn!.appArg!
    let rhs := e'.appArg!
    let pLeft := mkApp3 (mkConst ``And.left) lhs rhs proof
    let pRight := mkApp3 (mkConst ``And.right) lhs rhs proof
    let acc' := if flatten then splitAnd true lhs pLeft acc else acc.push (lhs, pLeft)
    splitAnd flatten rhs pRight acc'
  else
    acc.push (e, proof)

@[noinline] private def wrapLets (lets : Array Expr) (e : Expr) : MetaM Expr :=
  mkLetFVars lets e (usedLetOnly := true)

private partial def wrapSubPairs (lets : Array Expr) (subPairs : Array (Name × Expr × Expr))
    (j : Nat) (acc : Array (Name × Expr × Expr)) : MetaM (Array (Name × Expr × Expr)) := do
  if h : j < subPairs.size then
    let (fName, sTy, sPf) := subPairs[j]
    let bodyTy ← wrapLets lets sTy
    let bodyPf ← wrapLets lets sPf
    wrapSubPairs lets subPairs (j + 1) (acc.push (fName, bodyTy, bodyPf))
  else return acc

private partial def collectLoop (lets : Array Expr) (parts : Array (Expr × Expr))
    (specs : Array Syntax) (recFn : Expr → Expr → Array Syntax → MetaM (Array (Name × Expr × Expr)))
    (i : Nat) (acc : Array (Name × Expr × Expr)) : MetaM (Array (Name × Expr × Expr)) := do
  if h : i < specs.size then
    if hp : i < parts.size then
      let (conj, pf) := parts[i]
      let stx := specs[i]
      let acc' ←
        if stx.getNumArgs == 1 && stx[0].isIdent then
          let bodyTy ← wrapLets lets conj
          let bodyPf ← wrapLets lets pf
          pure (acc.push (stx[0].getId, bodyTy, bodyPf))
        else if stx.getNumArgs == 3 then
          let subPairs ← recFn conj pf stx[1].getSepArgs
          wrapSubPairs lets subPairs 0 acc
        else
          pure acc
      collectLoop lets parts specs recFn (i + 1) acc'
    else return acc
  else return acc

/-- Peel leading `let`-bindings from `e`, split conjuncts, and match them against `specs`. -/
private partial def collectFieldPairs (pretty : Name) (e proof : Expr)
    (lets : Array Expr) (specs : Array Syntax) (flatten : Bool)
    (out : Array (Name × Expr × Expr)) : MetaM (Array (Name × Expr × Expr)) := do
  match e with
  | .letE n t v b _ =>
    withLetDecl n t v fun x =>
      collectFieldPairs pretty (b.instantiate1 x) proof (lets.push x) specs flatten out
  | _ =>
    let parts := splitAnd flatten e proof #[]
    if specs.size != parts.size then
      let msg := s!"fc_fields: '{pretty}' has {parts.size} conjunct(s), got {specs.size}"
      nomatch (← failMetaStr msg)
    collectLoop lets parts specs (fun c p ss => collectFieldPairs pretty c p #[] ss flatten #[])
      0 out

/-- Format `declName` without internal `_private.<Mod>.0.` prefix for diagnostics. -/
private def displayName (declName : Name) : Name :=
  (privateToUserName? declName).getD declName

private partial def collectFVarNames (xs : Array Expr) (i : Nat) (acc : Array Name) :
    MetaM (Array Name) := do
  if h : i < xs.size then
    collectFVarNames xs (i + 1) (acc.push (← xs[i].fvarId!.getUserName))
  else return acc

private partial def buildThmsLoop (declName : Name) (lvlParams : List Name)
    (allBinders : Array Expr) (pairs : Array (Name × Expr × Expr)) (i : Nat)
    (out : Array (Name × List Name × Expr × Expr)) :
    MetaM (Array (Name × List Name × Expr × Expr)) := do
  if h : i < pairs.size then
    let (fName, bodyTy, bodyPf) := pairs[i]
    let thmTy ← mkForallFVars allBinders bodyTy
    let thmVal ← mkLambdaFVars allBinders bodyPf
    buildThmsLoop declName lvlParams allBinders pairs (i + 1)
      (out.push (declName ++ fName, lvlParams, thmTy, thmVal))
  else return out

/-- Telescope parameter binders of `curTy` down to `Prop`, keeping `.instImplicit` and
making explicit/strictImplicit binders `.implicit`, then build projection theorems. -/
private partial def buildFromParams (declName pretty : Name) (lvlParams : List Name)
    (us : List Level) (specs : Array Syntax) (flatten : Bool) (curTy : Expr)
    (xs : Array Expr) : MetaM (Array (Name × List Name × Expr × Expr)) := do
  match ← whnf curTy with
  | .forallE n d b bi =>
    let projBi := match bi with
      | .instImplicit => .instImplicit
      | _ => .implicit
    withLocalDecl n projBi d fun x =>
      buildFromParams declName pretty lvlParams us specs flatten (b.instantiate1 x) (xs.push x)
  | t =>
    if t != mkSort .zero then
      throwError "fc_fields: '{pretty}' must return `Prop`, got:{indentExpr t}"
    let defApp := mkAppN (mkConst declName us) xs
    let some rhs0 ← withDefault (unfoldDefinition? defApp)
      | nomatch (← failMetaStr s!"fc_fields: cannot unfold '{pretty}'")
    let rhs := rhs0.headBeta
    let usedNames ← collectFVarNames xs 0 #[]
    let hName := pickBinderName usedNames
    withLocalDeclD hName defApp fun h => do
      let pairs ← collectFieldPairs pretty rhs h #[] specs flatten #[]
      buildThmsLoop declName lvlParams (xs.push h) pairs 0 #[]

private partial def allConstsPubGo (pubEnv : Environment) (cs : Array Name) (i : Nat) : Bool :=
  if h : i < cs.size then
    if (pubEnv.find? cs[i]).isSome then allConstsPubGo pubEnv cs (i + 1) else false
  else true

private partial def addThmsLoop (env pubEnv : Environment)
    (thms : Array (Name × List Name × Expr × Expr)) (i : Nat) : MetaM Unit := do
  if h : i < thms.size then
    let (thmName, lvlParams, thmTy, thmVal) := thms[i]
    if env.contains thmName then
      nomatch (← failMetaStr s!"fc_fields: declaration '{displayName thmName}' already exists")
    let allPub :=
      allConstsPubGo pubEnv thmTy.getUsedConstants 0 &&
      allConstsPubGo pubEnv thmVal.getUsedConstants 0
    withExportingBool allPub do
      addDecl <| Declaration.thmDecl {
        name := thmName
        levelParams := lvlParams
        type := thmTy
        value := thmVal
      }
    addThmsLoop env pubEnv thms (i + 1)

@[noinline] private def elabFcFieldsMeta (declName : Name) (specs : Array Syntax)
    (flatten : Bool) : MetaM Unit := do
  let env ← getEnv
  let some cinfo := env.find? declName
    | nomatch (← failMetaStr s!"fc_fields: unknown constant '{declName}'")
  let pretty := displayName declName
  let us := mkLevelParams cinfo.levelParams
  let thms ← withExportingBool false do
    buildFromParams declName pretty cinfo.levelParams us specs flatten cinfo.type #[]
  let env ← getEnv
  addThmsLoop env (env.setExporting true) thms 0

/-- Validate `fc_fields` field spec trees: `_` skips, atomic non-anonymous distinct names. -/
private partial def validateFieldSpecs (stxs : Array Syntax) (seen : Array Name) (i : Nat) :
    CommandElabM (Array Name) := do
  if h : i < stxs.size then
    let stx := stxs[i]
    if stx.getNumArgs == 1 && stx[0].isAtom && stx[0].getAtomVal == "_" then
      validateFieldSpecs stxs seen (i + 1)
    else if stx.getNumArgs == 1 && stx[0].isIdent then
      let nm := stx[0].getId
      if nm.isAnonymous || !nm.isAtomic then
        nomatch (← failCmdAt stx s!"fc_fields: expected simple field name, got '{nm}'")
      if hasNameGo seen nm 0 then
        nomatch (← failCmdAt stx s!"fc_fields: duplicate field name '{nm}'")
      validateFieldSpecs stxs (seen.push nm) (i + 1)
    else if stx.getNumArgs == 3 && stx[0].isAtom && stx[0].getAtomVal == "(" then
      let nextSeen ← validateFieldSpecs stx[1].getSepArgs seen 0
      validateFieldSpecs stxs nextSeen (i + 1)
    else
      nomatch (← failCmdAt stx "fc_fields: invalid field specification")
  else return seen

@[noinline] private def elabFcFieldsCore (stx : Syntax) (flatten : Bool) : CommandElabM Unit := do
  let defId : TSyntax `ident := ⟨stx[1]⟩
  let specStxs := stx[3].getSepArgs
  let _ ← validateFieldSpecs specStxs #[] 0
  liftTermElabM do
    let declName ← realizeGlobalConstNoOverloadWithInfo defId
    elabFcFieldsMeta declName specStxs flatten

@[command_elab fcFieldsCmd] public def elabFcFields : CommandElab := fun stx => do
  unless stx.isOfKind ``fcFieldsCmd do throwUnsupportedSyntax
  elabFcFieldsCore stx false

@[command_elab fcFieldsFlatCmd] public def elabFcFieldsFlat : CommandElab := fun stx => do
  unless stx.isOfKind ``fcFieldsFlatCmd do throwUnsupportedSyntax
  elabFcFieldsCore stx true

end

end LeanQbe.T.FC.Fields
