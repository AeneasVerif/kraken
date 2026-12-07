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

/-- Pick a fresh local binder name not colliding with existing parameter names. -/
private def pickBinderName (used : Array Name) (base : Name := `h) : Name :=
  if !used.contains base then base
  else
    let rec go (i : Nat) : Name :=
      let cand := Name.mkSimple s!"{base}_{i}"
      if i ≥ used.size + 1 then cand
      else if used.contains cand then go (i + 1) else cand
    termination_by used.size + 1 - i
    go 0

/-- Walk the right-nested `And` spine of `e`, collecting `(conjunct, proof)` pairs. -/
private partial def splitAndSpine (e proof : Expr)
    (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  let e' := e.consumeMData
  if e'.isAppOfArity ``And 2 then
    let lhs := e'.appFn!.appArg!
    let rhs := e'.appArg!
    let pLeft := mkApp3 (mkConst ``And.left) lhs rhs proof
    let pRight := mkApp3 (mkConst ``And.right) lhs rhs proof
    splitAndSpine rhs pRight (acc.push (lhs, pLeft))
  else
    return acc.push (e, proof)

/-- Recursively flatten an arbitrarily nested `And` tree left-to-right into `(conjunct, proof)`
pairs. -/
private partial def splitAndTree (e proof : Expr)
    (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  let e' := e.consumeMData
  if e'.isAppOfArity ``And 2 then
    let lhs := e'.appFn!.appArg!
    let rhs := e'.appArg!
    let pLeft := mkApp3 (mkConst ``And.left) lhs rhs proof
    let pRight := mkApp3 (mkConst ``And.right) lhs rhs proof
    let acc' ← splitAndTree lhs pLeft acc
    splitAndTree rhs pRight acc'
  else
    return acc.push (e, proof)

/-- Peel leading `let`-bindings from `e`, then invoke `k` with `lets` and the right-nested
`And` spine (or full tree when `flatten := true`) `(conjunct, proof)` pairs. -/
private partial def peelLetsAndSplit {α : Type} (e proof : Expr) (lets : Array Expr)
    (flatten : Bool) (k : Array Expr → Array (Expr × Expr) → MetaM α) : MetaM α := do
  match e with
  | .letE n t v b _ =>
    withLetDecl n t v fun x =>
      peelLetsAndSplit (b.instantiate1 x) proof (lets.push x) flatten k
  | _ =>
    let parts ← if flatten then splitAndTree e proof #[] else splitAndSpine e proof #[]
    k lets parts

private inductive FieldSpec where
  | name (id : Name)
  | skip
  | group (specs : Array FieldSpec)
  deriving Inhabited

private partial def collectFieldPairs (pretty : Name) (e proof : Expr)
    (specs : Array FieldSpec) (flatten : Bool)
    (out : Array (Name × Expr × Expr)) : MetaM (Array (Name × Expr × Expr)) := do
  peelLetsAndSplit e proof #[] flatten fun lets parts => do
    if specs.size != parts.size then
      throwError
        "fc_fields: '{pretty}' has {parts.size} conjunct(s), got {specs.size}"
    let mut acc := out
    for i in [:specs.size] do
      let (conj, pf) := parts[i]!
      match specs[i]! with
      | .skip => pure ()
      | .name fName =>
        let bodyTy ← mkLetFVars lets conj (usedLetOnly := true)
        let bodyPf ← mkLetFVars lets pf (usedLetOnly := true)
        acc := acc.push (fName, bodyTy, bodyPf)
      | .group subSpecs =>
        let subPairs ← collectFieldPairs pretty conj pf subSpecs flatten #[]
        for (fName, sTy, sPf) in subPairs do
          let bodyTy ← mkLetFVars lets sTy (usedLetOnly := true)
          let bodyPf ← mkLetFVars lets sPf (usedLetOnly := true)
          acc := acc.push (fName, bodyTy, bodyPf)
    return acc

/-- Telescope parameter binders of `curTy` down to `Prop`, keeping `.instImplicit` and
making explicit/strictImplicit binders `.implicit` for dot and prefix projection calls. -/
private partial def collectParams {α : Type} (prettyName : Name) (curTy : Expr)
    (xs : Array Expr) (k : Array Expr → MetaM α) : MetaM α := do
  match ← whnf curTy with
  | .forallE n d b bi =>
    let projBi := match bi with
      | .instImplicit => .instImplicit
      | _ => .implicit
    withLocalDecl n projBi d fun x =>
      collectParams prettyName (b.instantiate1 x) (xs.push x) k
  | t =>
    if t == mkSort .zero then
      k xs
    else
      throwError "fc_fields: '{prettyName}' must return `Prop`, got:{indentExpr t}"

/-- Format `declName` without internal `_private.<Mod>.0.` prefix for diagnostics. -/
private def displayName (declName : Name) : Name :=
  (privateToUserName? declName).getD declName

/-- Build projection theorem declarations `(thmName, levelParams, thmTy, thmVal)` for
`<declName>` given validated `FieldSpec` tree (with `_` skips and optional nested groups). -/
private def fcFieldsBuild (declName : Name) (specs : Array FieldSpec) (flatten : Bool) :
    MetaM (Array (Name × List Name × Expr × Expr)) := do
  let cinfo ← getConstInfo declName
  let pretty := displayName declName
  let us := cinfo.levelParams.map mkLevelParam
  withoutExporting do
    collectParams pretty cinfo.type #[] fun xs => do
      let defApp := mkAppN (mkConst declName us) xs
      let some rhs0 ← withDefault (unfoldDefinition? defApp)
        | throwError "fc_fields: cannot unfold '{pretty}'"
      let rhs := rhs0.headBeta
      let mut usedNames : Array Name := #[]
      for x in xs do
        usedNames := usedNames.push (← x.fvarId!.getUserName)
      let hName := pickBinderName usedNames
      withLocalDeclD hName defApp fun h => do
        let pairs ← collectFieldPairs pretty rhs h specs flatten #[]
        let allBinders := xs.push h
        let mut out : Array (Name × List Name × Expr × Expr) := #[]
        for (fName, bodyTy, bodyPf) in pairs do
          let thmName := declName ++ fName
          let thmTy ← mkForallFVars allBinders bodyTy
          let thmVal ← mkLambdaFVars allBinders bodyPf
          out := out.push (thmName, cinfo.levelParams, thmTy, thmVal)
        return out

/-- Validate `fc_fields` field spec trees: `_` skips, atomic non-anonymous distinct names. -/
private partial def parseFieldSpecs (stxs : Array (TSyntax `fcFieldSpec)) (seen : NameSet) :
    CommandElabM (Array FieldSpec × NameSet) := do
  let mut out : Array FieldSpec := #[]
  let mut curSeen := seen
  for stx in stxs do
    match stx with
    | `(fcFieldSpec| _) =>
      out := out.push .skip
    | `(fcFieldSpec| $id:ident) =>
      let nm := id.getId
      if nm.isAnonymous || !nm.isAtomic then
        throwErrorAt stx "fc_fields: expected simple field name, got '{nm}'"
      if curSeen.contains nm then
        throwErrorAt stx "fc_fields: duplicate field name '{nm}'"
      curSeen := curSeen.insert nm
      out := out.push (.name nm)
    | `(fcFieldSpec| ($subs,*)) =>
      let (subSpecs, nextSeen) ← parseFieldSpecs subs.getElems curSeen
      curSeen := nextSeen
      out := out.push (.group subSpecs)
    | _ => throwErrorAt stx "fc_fields: invalid field specification"
  return (out, curSeen)

private def elabFcFieldsCore (defId : TSyntax `ident)
    (specStxs : Array (TSyntax `fcFieldSpec)) (flatten : Bool) : CommandElabM Unit := do
  let (specs, _) ← parseFieldSpecs specStxs {}
  liftTermElabM do
    let declName ← realizeGlobalConstNoOverloadWithInfo defId
    let thms ← fcFieldsBuild declName specs flatten
    let env ← getEnv
    let pubEnv := env.setExporting true
    for (thmName, lvlParams, thmTy, thmVal) in thms do
      if env.contains thmName then
        throwError "fc_fields: declaration '{displayName thmName}' already exists"
      let allPub :=
        thmTy.getUsedConstants.all (fun c => (pubEnv.find? c).isSome) &&
        thmVal.getUsedConstants.all (fun c => (pubEnv.find? c).isSome)
      let add : CoreM Unit := addDecl <| Declaration.thmDecl {
        name := thmName
        levelParams := lvlParams
        type := thmTy
        value := thmVal
      }
      if allPub then
        withExporting add
      else
        withoutExporting add

@[command_elab fcFieldsCmd] public def elabFcFields : CommandElab := fun stx => do
  let `(fc_fields $defId => $fieldIds,*) := stx | throwUnsupportedSyntax
  elabFcFieldsCore defId fieldIds.getElems false

@[command_elab fcFieldsFlatCmd] public def elabFcFieldsFlat : CommandElab := fun stx => do
  let `(fc_fields! $defId => $fieldIds,*) := stx | throwUnsupportedSyntax
  elabFcFieldsCore defId fieldIds.getElems true

end

end LeanQbe.T.FC.Fields
