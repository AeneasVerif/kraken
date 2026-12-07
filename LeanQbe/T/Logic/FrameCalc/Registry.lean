module

public import LeanQbe.T.Logic.FrameCalc.Lemmas
public meta import LeanQbe.T.Logic.FrameCalc.Lemmas
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Command

/-!
# `framecalc` rule registry

Stores and analyses `@[framecalc]` rules and provides `evalHeadKey` for procedure attributes
(`@[frameproc]`, `@[frametproc]`, `@[framecalc_heap]`). Provides `RuleKind`, `RuleEntry`,
`Registry`, `registryExt`, `analyzeRuleType`, `analyzeRule`, `analyzeRuleExpr`, `reachableHeads`,
`producibleHeads`, and `isMemTy`/`isHeapPredTy` (kept here so `analyzeRule` avoids a cycle with
`Heap`). Builds on `LeanQbe.T.Logic.FrameCalc.Lemmas`.
-/

set_option autoImplicit false

public meta section

namespace FC

open Lean Meta Elab Tactic

/-! ## Registries -/

inductive RuleKind where
  | eqn | fwd | bwd | norm
  deriving BEq, Repr, Inhabited

structure RuleEntry where
  declName : Name
  kind     : RuleKind
  lhsHead  : Name
  rhsHeads : Array Name
  repack?  : Option Name := none
  expr?    : Option Expr := none
  deriving Inhabited

structure Registry where
  rules : Array RuleEntry := #[]
  deriving Inhabited

def Registry.add (r : Registry) (e : RuleEntry) : Registry :=
  { r with rules := r.rules.push e }

initialize registryExt : SimpleScopedEnvExtension RuleEntry Registry ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := Registry.add }

/-- Is `ty` a heap type (`Std.ExtHashMap ...`)? -/
def isMemTy (ty : Expr) : MetaM Bool := do
  return (← whnfR ty).isAppOf ``Std.ExtHashMap

/-- Is `ty` a heap predicate type (`Mem → Prop`)? -/
def isHeapPredTy (ty : Expr) : MetaM Bool := do
  if let .forallE _ d b _ := (← whnfR ty) then
    return !b.hasLooseBVars && b.isProp && (← isMemTy d)
  return false

/-! ## Rule analysis -/

def headName? (e : Expr) : Option Name := e.getAppFn.constName?

/-- Heads of the atoms of a `⋆`-tree, syntactically (no context needed). -/
partial def treeHeads (e : Expr) : Array Name :=
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    treeHeads e.appFn!.appArg! ++ treeHeads e.appArg!
  else match headName? e with
    | some n => if n == ``Std.ExtHashMap.emp then #[] else #[n]
    | none => #[]

/-- Heads produced by a forward rule's conclusion (under `∃` and `∧`). -/
partial def fwdHeads (c : Expr) : Array Name :=
  if c.isAppOfArity ``Exists 2 then
    match c.appArg! with
    | .lam _ _ b _ => fwdHeads b
    | _ => #[]
  else if c.isAppOfArity ``And 2 then fwdHeads c.appArg!
  else if c.isApp then treeHeads c.appFn!
  else #[]

/-- Validate that a forward rule's conclusion (peeling `∃` and `∧`) ends in a heap predicate
application `Q mVar` whose predicate `Q`, existential binder types, and pure `∧` conjuncts do not
capture `mVar`. -/
private partial def checkFwdConcl (mVar : Expr) (c : Expr) : MetaM Unit := do
  let c ← whnfR c
  if c.isAppOfArity ``Exists 2 then
    match c.appArg! with
    | .lam n d b bi =>
      if d.containsFVar mVar.fvarId! then
        throwError "@[framecalc →]: existential binder type `{d}` cannot depend on heap `{mVar}`"
      withLocalDecl n bi d fun x =>
        checkFwdConcl mVar (b.instantiate1 x)
    | _ =>
      throwError "@[framecalc →]: malformed existential conclusion{indentExpr c}"
  else if c.isAppOfArity ``And 2 then
    let pureP := c.appFn!.appArg!
    if pureP.containsFVar mVar.fvarId! then
      throwError "@[framecalc →]: pure conjunct `{pureP}` cannot depend on heap `{mVar}`"
    checkFwdConcl mVar c.appArg!
  else
    unless c.isApp do
      throwError "@[framecalc →]: conclusion `{c}` is not a heap predicate application `Q {mVar}`"
    let cArg := c.appArg!
    let cFn := c.appFn!
    unless cArg == mVar do
      if ← isMemTy (← inferType cArg) then
        throwError "@[framecalc →]: conclusion heap `{cArg}` must be the quantified heap \
          `{mVar}` (`∀ m, H m → Q m`)"
      else
        throwError "@[framecalc →]: conclusion `{c}` is not a heap predicate application \
          on `{mVar}`"
    if cFn.containsFVar mVar.fvarId! then
      throwError "@[framecalc →]: conclusion predicate `{cFn}` cannot capture heap `{mVar}`"

/-- Analyse a rule given its name and type (optionally backed by a local expression `expr?`). -/
def analyzeRuleType (declName : Name) (ty : Expr) (kind : RuleKind) (repack? : Option Name)
    (expr? : Option Expr := none) : MetaM RuleEntry := do
  forallTelescopeReducing ty fun xs body => do
    match kind with
    | .eqn | .norm =>
      let tag := if kind == .norm then " norm" else ""
      let some (α, lhs, rhs) := body.eq? |
        throwError "@[framecalc{tag}]: expected an equation, got{indentExpr body}"
      unless ← isHeapPredTy α do
        throwError
          "@[framecalc{tag}]: expected an equation between heap predicates, got{indentExpr body}"
      if kind == .norm then
        for x in xs do
          let ty := (← inferType x).consumeTypeAnnotations
          if ← isProp ty then
            throwError "@[framecalc norm]: norm rules cannot have hypotheses (got `{x} : {ty}`)"
      let some h := headName? lhs |
        throwError "@[framecalc{tag}]: left-hand side has no constant head"
      return { declName, kind, lhsHead := h, rhsHeads := treeHeads rhs, repack?, expr? }
    | .fwd =>
      -- `∀ …, ∀ m, H m → Q m` or `∀ …, ∀ m, H m → ∃ x, P x ∧ Q x m`
      let some hx := xs.back? | throwError "@[framecalc →]: expected `∀ m, H m → …`"
      let hTy ← inferType hx
      unless hTy.isApp do
        throwError "@[framecalc →]: premise `{hTy}` is not a heap predicate application `H m`"
      let mArg := hTy.appArg!
      let mOk ← if xs.size ≥ 2 then
          let mVar := xs[xs.size - 2]!
          pure (mArg == mVar && (← isMemTy (← inferType mVar)))
        else pure false
      unless mOk do
        if ← isMemTy (← inferType mArg) then
          if xs.contains mArg then
            throwError "@[framecalc →]: the heap binder `{mArg}` must immediately precede \
              the heap premise (`∀ …, ∀ m, H m → …`), got{indentExpr ty}"
          else
            throwError "@[framecalc →]: forward rules must be quantified over the heap \
              (`∀ m, H m → …`), got fixed heap `{mArg}`"
        else
          throwError "@[framecalc →]: expected `∀ m, H m → …`, got{indentExpr ty}"
      let mVar := xs[xs.size - 2]!
      if hTy.appFn!.containsFVar mVar.fvarId! then
        throwError "@[framecalc →]: premise predicate `{hTy.appFn!}` cannot capture heap `{mVar}`"
      let concl := body
      checkFwdConcl mVar concl
      let some h := headName? hTy.appFn! | throwError "@[framecalc →]: premise has no head"
      return { declName, kind, lhsHead := h, rhsHeads := fwdHeads concl, repack?, expr? }
    | .bwd =>
      let some hx := xs.back? | throwError "@[framecalc ←]: expected `∀ m, P m → H m`"
      let hTy ← inferType hx
      let concl := body
      unless hTy.isApp && concl.isApp do
        throwError "@[framecalc ←]: expected `∀ m, P m → H m`, got{indentExpr ty}"
      let premMArg := hTy.appArg!
      let mArg := concl.appArg!
      let mOk ← if xs.size ≥ 2 then
          let mVar := xs[xs.size - 2]!
          pure (mArg == mVar && premMArg == mVar && (← isMemTy (← inferType mVar)))
        else pure false
      unless mOk do
        if ← isMemTy (← inferType mArg) then
          if premMArg != mArg then
            throwError "@[framecalc ←]: premise heap `{premMArg}` and conclusion heap \
              `{mArg}` must be the same quantified variable (`∀ m, P m → H m`)"
          else if xs.contains mArg then
            throwError "@[framecalc ←]: the heap binder `{mArg}` must immediately precede \
              the heap premise (`∀ …, ∀ m, P m → H m`), got{indentExpr ty}"
          else
            throwError "@[framecalc ←]: backward rules must be quantified over the heap \
              (`∀ m, P m → H m`), got fixed heap `{mArg}`"
        else
          throwError "@[framecalc ←]: expected `∀ m, P m → H m`, got{indentExpr ty}"
      let mVar := xs[xs.size - 2]!
      if hTy.appFn!.containsFVar mVar.fvarId! then
        throwError "@[framecalc ←]: premise predicate `{hTy.appFn!}` cannot capture heap `{mVar}`"
      if concl.appFn!.containsFVar mVar.fvarId! then
        throwError "@[framecalc ←]: conclusion predicate `{concl.appFn!}` cannot capture heap \
          `{mVar}`"
      let some h := headName? concl.appFn! | throwError "@[framecalc ←]: conclusion has no head"
      return { declName, kind, lhsHead := h, rhsHeads := treeHeads hTy.appFn!, repack?, expr? }

/-- Analyse a global rule declaration. -/
def analyzeRule (declName : Name) (kind : RuleKind) (repack? : Option Name) : MetaM RuleEntry := do
  let info ← getConstInfo declName
  analyzeRuleType declName info.type kind repack?

/-- Analyse a local rule expression `e` (e.g. a local hypothesis `fvar`). -/
def analyzeRuleExpr (name : Name) (e : Expr) (kind : RuleKind) (repack? : Option Name) :
    MetaM RuleEntry := do
  analyzeRuleType name (← instantiateMVars (← inferType e)) kind repack? (expr? := some e)


/-- Heads reachable from `h` through `@[framecalc]`/`→`/`norm` rules (transitive head index). -/
partial def reachableHeads (rules : Array RuleEntry) (h : Name) : Array Name := Id.run do
  let mut seen : Array Name := #[h]
  let mut todo := #[h]
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    for r in rules do
      if r.lhsHead == x && (r.kind == .eqn || r.kind == .fwd || r.kind == .norm) then
        for y in r.rhsHeads do
          unless seen.contains y do
            seen := seen.push y
            todo := todo.push y
  return seen

/-- Heads producible from `roots` through `@[framecalc]`/`→` and `@[framecalc ←]` rules. -/
partial def producibleHeads (rules : Array RuleEntry) (roots : Array Name) : Array Name := Id.run do
  let mut seen : Array Name := #[]
  for h in roots do
    for y in reachableHeads rules h do
      unless seen.contains y do
        seen := seen.push y
  let mut changed := true
  while changed do
    changed := false
    for r in rules do
      if r.kind == .bwd && !seen.contains r.lhsHead && r.rhsHeads.all (seen.contains ·) then
        for y in reachableHeads rules r.lhsHead do
          unless seen.contains y do
            seen := seen.push y
            changed := true
  return seen

/-! ## Attributes -/

partial def collectAtoms (s : Syntax) : Array String :=
  match s with
  | .atom _ v => #[v]
  | .node _ _ args => args.foldl (fun acc a => acc ++ collectAtoms a) #[]
  | _ => #[]

partial def collectIdents (s : Syntax) : Array Syntax :=
  match s with
  | .ident .. => #[s]
  | .node _ _ args => args.foldl (fun acc a => acc ++ collectIdents a) #[]
  | _ => #[]

syntax (name := framecalcAttr) "framecalc" (ppSpace (&"norm" <|> "→" <|> "←"))?
  (&" repack" " := " ident)? : attr

initialize registerBuiltinAttribute {
  name := `framecalcAttr
  descr := "framecalc rule: `@[framecalc]` equation, `→` forward, `←` backward, `norm` rewrite"
  applicationTime := .afterTypeChecking
  add := fun declName stx kind => do
    let atoms := collectAtoms stx
    let k : RuleKind :=
      if atoms.contains "→" then .fwd else if atoms.contains "←" then .bwd
      else if atoms.contains "norm" then .norm else .eqn
    let repack? ← match (collectIdents stx)[0]? with
      | some id => some <$> realizeGlobalConstNoOverload id
      | none => pure none
    let e ← MetaM.run' <| analyzeRule declName k repack?
    registryExt.add e kind
}

/-- Extract the head constant name from a procedure attribute syntax (`@[frameproc h]`, etc.).
In a `meta` section, non-meta constants of the current module do not resolve; accept the
fully qualified name as written. -/
def evalHeadKey (stx : Syntax) : AttrM Name := do
  let some id := (collectIdents stx)[0]? | throwError "expected a head constant"
  try realizeGlobalConstNoOverload id catch _ => pure id.getId

private partial def peelRootLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => peelRootLets (b.instantiate1 v)
  | e' => e'

private partial def fcUnfoldBuild (declName : Name) (us : List Level)
    (curTy : Expr) (xs : Array Expr) : MetaM (RuleKind × Expr × Expr) := do
  if ← isHeapPredTy curTy then
    let lhs := mkAppN (mkConst declName us) xs
    let some rhs0 ← withDefault (unfoldDefinition? lhs) |
      throwError "fc_unfold: cannot unfold `{declName}`"
    let rhs := peelRootLets rhs0.cleanupAnnotations.headBeta
    let rhsEta := match rhs with
      | .lam _ _ (.app f (.bvar 0)) _ => if !f.hasLooseBVar 0 then f else rhs
      | _ => rhs
    if !rhsEta.isLambda && !rhsEta.isForall && !rhsEta.isLet then
      if ← isHeapPredTy (← inferType rhsEta) then
        if headName? rhsEta == some declName then
          throwError "fc_unfold: `{declName}` unfolds to itself"
        let thmTy ← mkForallFVars xs (← mkEq lhs rhsEta)
        let thmVal ← mkLambdaFVars xs (← mkEqRefl rhsEta)
        return (.eqn, thmTy, thmVal)
    if let .lam mName mTy body bi := rhs then
      return ← withLocalDecl mName bi mTy fun mVar => do
        let mut bodyInst := peelRootLets (body.instantiate1 mVar).headBeta
        let mut swapped := false
        if bodyInst.isAppOfArity ``And 2 then
          let a := bodyInst.appFn!.appArg!
          let b := bodyInst.appArg!
          if a.containsFVar mVar.fvarId! && !b.containsFVar mVar.fvarId! then
            bodyInst := mkAnd b a
            swapped := true
        checkFwdConcl mVar bodyInst
        let hmTy := mkApp lhs mVar
        withLocalDeclD `hm hmTy fun hm => do
          let pf0 := if swapped then
              let origA := bodyInst.appArg!
              let origB := bodyInst.appFn!.appArg!
              mkApp4 (mkConst ``And.intro) origB origA
                (mkApp3 (mkConst ``And.right) origA origB hm)
                (mkApp3 (mkConst ``And.left) origA origB hm)
            else
              hm
          let (finalBody, pfFinal) := if bodyInst.isAppOfArity ``And 2 then
              let exPred := Expr.lam `_ (mkConst ``True) bodyInst .default
              let exTy := mkApp2 (mkConst ``Exists [.zero]) (mkConst ``True) exPred
              let exPf := mkApp4 (mkConst ``Exists.intro [.zero]) (mkConst ``True) exPred
                (mkConst ``True.intro) pf0
              (exTy, exPf)
            else
              (bodyInst, pf0)
          let pf ← mkExpectedTypeHint pfFinal finalBody
          let allBs := (xs.push mVar).push hm
          let thmTy ← mkForallFVars allBs finalBody
          let thmVal ← mkLambdaFVars allBs pf
          return (.fwd, thmTy, thmVal)
    throwError "fc_unfold: unfolded RHS of `{declName}` must be a heap predicate, `Exists`, \
      or `And` predicate, got{indentExpr rhs}"
  match ← whnfR curTy with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun x =>
      fcUnfoldBuild declName us (b.instantiate1 x) (xs.push x)
  | _ =>
    throwError "fc_unfold: `{declName}` does not return a heap predicate (`Mem _ → Prop`)"

/-- Register `@[scoped framecalc] public theorem <ident>_fc_eq ... := rfl` for a `*Mem`
abbreviation/definition whose unfolded RHS has `Eq`, `sep`, or `ArrSet` head. -/
syntax (name := fcUnfoldCmd) "fc_unfold " ident : command

@[command_elab fcUnfoldCmd] def elabFcUnfold : Elab.Command.CommandElab := fun stx => do
  let `(command| fc_unfold $id:ident) := stx | throwUnsupportedSyntax
  let ns ← getCurrNamespace
  if ns.isAnonymous then
    throwError "fc_unfold: must be used inside a namespace (registers `@[scoped framecalc]`)"
  Elab.Command.liftTermElabM do
    let declName ← realizeGlobalConstNoOverloadWithInfo id
    let cinfo ← getConstInfo declName
    let some _ := cinfo.value? |
      throwError "fc_unfold: `{declName}` is not a definition or abbreviation"
    let lvls := cinfo.levelParams
    let us := lvls.map mkLevelParam
    let (kind, thmTy, thmVal) ← fcUnfoldBuild declName us cinfo.type #[]
    let suffix := if kind == .eqn then "_fc_eq" else "_fc_fwd"
    let thmName := ns ++ Name.mkSimple (declName.getString! ++ suffix)
    let pubEnv := (← getEnv).setExporting true
    let allPub := thmTy.getUsedConstants.all (fun c => (pubEnv.find? c).isSome) &&
      thmVal.getUsedConstants.all (fun c => (pubEnv.find? c).isSome)
    let reg : MetaM Unit := do
      addDecl <| .thmDecl {
        name := thmName
        levelParams := lvls
        type := thmTy
        value := thmVal
      }
      let entry ← analyzeRule thmName kind none
      registryExt.add entry .scoped
    if allPub then
      withExporting reg
    else
      withoutExporting reg

end FC
