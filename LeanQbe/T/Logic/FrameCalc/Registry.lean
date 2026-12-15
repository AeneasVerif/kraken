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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

public meta section

namespace FC

open Lean Meta Elab Tactic

/-! ## Registries -/

inductive RuleKind where
  | eqn | fwd | bwd | norm

instance instInhabitedRuleKind : Inhabited RuleKind := ⟨.eqn⟩

instance instBEqRuleKind : BEq RuleKind :=
  ⟨fun a b => a.ctorIdx == b.ctorIdx⟩

instance instReprRuleKind : Repr RuleKind :=
  ⟨fun k _ => k.casesOn "FC.RuleKind.eqn" "FC.RuleKind.fwd" "FC.RuleKind.bwd" "FC.RuleKind.norm"⟩

structure RuleEntry where
  declName : Name
  kind     : RuleKind
  lhsHead  : Name
  rhsHeads : Array Name
  repack?  : Option Name := none
  expr?    : Option Expr := none

instance instInhabitedRuleEntry : Inhabited RuleEntry :=
  ⟨{ declName := default, kind := .eqn, lhsHead := default, rhsHeads := #[] }⟩

structure Registry where
  rules : Array RuleEntry := #[]

instance instInhabitedRegistry : Inhabited Registry := ⟨{}⟩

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

private partial def treeHeadsGo (e : Expr) (acc : Array Name) : Array Name :=
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    treeHeadsGo e.appArg! (treeHeadsGo e.appFn!.appArg! acc)
  else match headName? e with
    | some n => if n == ``Std.ExtHashMap.emp then acc else acc.push n
    | none => acc

/-- Heads of the atoms of a `⋆`-tree, syntactically (no context needed). -/
def treeHeads (e : Expr) : Array Name :=
  treeHeadsGo e #[]

private partial def fwdHeadsGo (c : Expr) : Array Name :=
  if c.isAppOfArity ``Exists 2 then
    match c.appArg! with
    | .lam _ _ b _ => fwdHeadsGo b
    | _ => #[]
  else if c.isAppOfArity ``And 2 then fwdHeadsGo c.appArg!
  else if c.isApp then treeHeadsGo c.appFn! #[]
  else #[]

/-- Heads produced by a forward rule's conclusion (under `∃` and `∧`). -/
def fwdHeads (c : Expr) : Array Name :=
  fwdHeadsGo c

@[noinline] private def failMeta {α : Type} (msg : MessageData) : MetaM α :=
  throwError msg

@[noinline] private def failStr {α : Type} (s : String) : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat s))

@[noinline] private def failExpr {α : Type} (pfx : String) (e : Expr) : MetaM α :=
  failMeta m!"{pfx}{indentExpr e}"

@[noinline] private def fail2 {α : Type} (a : String) (e1 : Expr) (b : String) (e2 : Expr)
    (c : String) : MetaM α :=
  failMeta m!"{a}`{e1}`{b}`{e2}`{c}"

@[noinline] private def checkNoHeapCapture (what : String) (e mVar : Expr) : MetaM Unit := do
  if e.containsFVar mVar.fvarId! then
    fail2 what e " cannot capture heap " mVar ""

/-- Validate that a forward rule's conclusion (peeling `∃` and `∧`) ends in a heap predicate
application `Q mVar` whose predicate `Q`, existential binder types, and pure `∧` conjuncts do not
capture `mVar`. -/
private partial def checkFwdConcl (mVar : Expr) (c : Expr) : MetaM Unit := do
  let c ← whnfR c
  if c.isAppOfArity ``Exists 2 then
    match c.appArg! with
    | .lam n d b bi =>
      if d.containsFVar mVar.fvarId! then
        fail2 "@[framecalc →]: existential binder type " d " cannot depend on heap " mVar ""
      withLocalDecl n bi d fun x =>
        checkFwdConcl mVar (b.instantiate1 x)
    | _ =>
      failExpr "@[framecalc →]: malformed existential conclusion" c
  else if c.isAppOfArity ``And 2 then
    let pureP := c.appFn!.appArg!
    if pureP.containsFVar mVar.fvarId! then
      fail2 "@[framecalc →]: pure conjunct " pureP " cannot depend on heap " mVar ""
    checkFwdConcl mVar c.appArg!
  else
    unless c.isApp do
      fail2 "@[framecalc →]: conclusion " c " is not a heap predicate application `Q " mVar "`"
    let cArg := c.appArg!
    let cFn := c.appFn!
    unless cArg == mVar do
      if ← isMemTy (← inferType cArg) then
        fail2 "@[framecalc →]: conclusion heap " cArg
          " must be the quantified heap " mVar " (`∀ m, H m → Q m`)"
      else
        fail2 "@[framecalc →]: conclusion " c " is not a heap predicate application on " mVar ""
    checkNoHeapCapture "@[framecalc →]: conclusion predicate " cFn mVar

private partial def checkNormHyps (xs : Array Expr) (i : Nat) : MetaM Unit := do
  if h : i < xs.size then
    let x := xs[i]
    let ty := (← inferType x).consumeTypeAnnotations
    if ← isProp ty then
      failMeta m!"@[framecalc norm]: norm rules cannot have hypotheses (got `{x} : {ty}`)"
    checkNormHyps xs (i + 1)

private partial def hasExprGo (xs : Array Expr) (e : Expr) (i : Nat) : Bool :=
  if h : i < xs.size then
    if xs[i] == e then true else hasExprGo xs e (i + 1)
  else false

@[noinline] private def checkQuantHeap (isBwd : Bool) (ty : Expr) (xs : Array Expr)
    (premMArg mArg : Expr) : MetaM Expr := do
  if h : xs.size ≥ 2 then
    let mVar := xs[xs.size - 2]
    if mArg == mVar && (!isBwd || premMArg == mVar) && (← isMemTy (← inferType mVar)) then
      return mVar
  if ← isMemTy (← inferType mArg) then
    if isBwd && premMArg != mArg then
      fail2 "@[framecalc ←]: premise heap " premMArg " and conclusion heap " mArg
        " must be the same quantified variable (`∀ m, P m → H m`)"
    else if hasExprGo xs mArg 0 then
      let pfx := if isBwd then "@[framecalc ←]: the heap binder "
        else "@[framecalc →]: the heap binder "
      let mid := if isBwd then
        " must immediately precede the heap premise (`∀ …, ∀ m, P m → H m`), got"
      else
        " must immediately precede the heap premise (`∀ …, ∀ m, H m → …`), got"
      failMeta m!"{pfx}`{mArg}`{mid}{indentExpr ty}"
    else
      let pfx := if isBwd then
        "@[framecalc ←]: backward rules must be quantified over the heap (`∀ m, P m → H m`), \
          got fixed heap "
      else
        "@[framecalc →]: forward rules must be quantified over the heap (`∀ m, H m → …`), \
          got fixed heap "
      failMeta m!"{pfx}`{mArg}`"
  else
    failExpr
      (if isBwd then "@[framecalc ←]: expected `∀ m, P m → H m`, got"
       else "@[framecalc →]: expected `∀ m, H m → …`, got") ty

/-- Analyse a rule given its name and type (optionally backed by a local expression `expr?`). -/
def analyzeRuleType (declName : Name) (ty : Expr) (kind : RuleKind) (repack? : Option Name)
    (expr? : Option Expr := none) : MetaM RuleEntry := do
  forallTelescopeReducing ty fun xs body => do
    let (lhsHead, rhsHeads) ← match kind with
      | .eqn | .norm =>
        let isNorm := kind == .norm
        let some (α, lhs, rhs) := body.eq? |
          failExpr (if isNorm then "@[framecalc norm]: expected an equation, got"
            else "@[framecalc]: expected an equation, got") body
        unless ← isHeapPredTy α do
          failExpr
            (if isNorm then "@[framecalc norm]: expected an equation between heap predicates, got"
             else "@[framecalc]: expected an equation between heap predicates, got") body
        if isNorm then checkNormHyps xs 0
        let some h := headName? lhs |
          failStr (if isNorm then "@[framecalc norm]: left-hand side has no constant head"
            else "@[framecalc]: left-hand side has no constant head")
        pure (h, treeHeadsGo rhs #[])
      | .fwd =>
        -- `∀ …, ∀ m, H m → Q m` or `∀ …, ∀ m, H m → ∃ x, P x ∧ Q x m`
        let some hx := xs.back? | failStr "@[framecalc →]: expected `∀ m, H m → …`"
        let hTy ← inferType hx
        unless hTy.isApp do
          failMeta m!"@[framecalc →]: premise `{hTy}` is not a heap predicate application `H m`"
        let mArg := hTy.appArg!
        let mVar ← checkQuantHeap false ty xs mArg mArg
        checkNoHeapCapture "@[framecalc →]: premise predicate " hTy.appFn! mVar
        checkFwdConcl mVar body
        let some h := headName? hTy.appFn! | failStr "@[framecalc →]: premise has no head"
        pure (h, fwdHeadsGo body)
      | .bwd =>
        let some hx := xs.back? | failStr "@[framecalc ←]: expected `∀ m, P m → H m`"
        let hTy ← inferType hx
        unless hTy.isApp && body.isApp do
          failExpr "@[framecalc ←]: expected `∀ m, P m → H m`, got" ty
        let mVar ← checkQuantHeap true ty xs hTy.appArg! body.appArg!
        checkNoHeapCapture "@[framecalc ←]: premise predicate " hTy.appFn! mVar
        checkNoHeapCapture "@[framecalc ←]: conclusion predicate " body.appFn! mVar
        let some h := headName? body.appFn! | failStr "@[framecalc ←]: conclusion has no head"
        pure (h, treeHeadsGo hTy.appFn! #[])
    return { declName, kind, lhsHead, rhsHeads, repack?, expr? }

/-- Analyse a global rule declaration. -/
def analyzeRule (declName : Name) (kind : RuleKind) (repack? : Option Name) : MetaM RuleEntry := do
  let some info := (← getEnv).find? declName |
    failStr s!"unknown constant '{declName}'"
  analyzeRuleType declName info.type kind repack?

/-- Analyse a local rule expression `e` (e.g. a local hypothesis `fvar`). -/
def analyzeRuleExpr (name : Name) (e : Expr) (kind : RuleKind) (repack? : Option Name) :
    MetaM RuleEntry := do
  analyzeRuleType name (← instantiateMVars (← inferType e)) kind repack? (expr? := some e)

private partial def hasNameGo (xs : Array Name) (n : Name) (i : Nat) : Bool :=
  if h : i < xs.size then
    if xs[i] == n then true else hasNameGo xs n (i + 1)
  else false

private partial def pushNewHeads (ys : Array Name) (i : Nat) (seen todo : Array Name) :
    Array Name × Array Name :=
  if h : i < ys.size then
    let y := ys[i]
    if hasNameGo seen y 0 then pushNewHeads ys (i + 1) seen todo
    else pushNewHeads ys (i + 1) (seen.push y) (todo.push y)
  else (seen, todo)

private partial def reachableLoop (rules : Array RuleEntry) (seen todo : Array Name)
    (cur? : Option Name) (i : Nat) : Array Name :=
  match cur? with
  | some x =>
    if h : i < rules.size then
      let r := rules[i]
      let (seen', todo') :=
        if r.lhsHead == x && (r.kind == .eqn || r.kind == .fwd || r.kind == .norm) then
          pushNewHeads r.rhsHeads 0 seen todo
        else (seen, todo)
      reachableLoop rules seen' todo' (some x) (i + 1)
    else reachableLoop rules seen todo none 0
  | none =>
    if h : todo.size > 0 then
      reachableLoop rules seen todo.pop (some todo[todo.size - 1]) 0
    else seen

/-- Heads reachable from `h` through `@[framecalc]`/`→`/`norm` rules (transitive head index). -/
def reachableHeads (rules : Array RuleEntry) (h : Name) : Array Name :=
  reachableLoop rules #[h] #[h] none 0

private partial def addUniqueHeads (ys : Array Name) (i : Nat) (seen : Array Name)
    (changed : Bool) : Array Name × Bool :=
  if h : i < ys.size then
    let y := ys[i]
    if hasNameGo seen y 0 then addUniqueHeads ys (i + 1) seen changed
    else addUniqueHeads ys (i + 1) (seen.push y) true
  else (seen, changed)

private partial def allInSeen (seen ys : Array Name) (i : Nat) : Bool :=
  if h : i < ys.size then
    if hasNameGo seen ys[i] 0 then allInSeen seen ys (i + 1) else false
  else true

private partial def producibleInit (rules : Array RuleEntry) (roots : Array Name) (i : Nat)
    (seen : Array Name) : Array Name :=
  if h : i < roots.size then
    let (seen', _) :=
      addUniqueHeads (reachableLoop rules #[roots[i]] #[roots[i]] none 0) 0 seen false
    producibleInit rules roots (i + 1) seen'
  else seen

private partial def produciblePass (rules : Array RuleEntry) (i : Nat) (seen : Array Name)
    (changed : Bool) : Array Name :=
  if h : i < rules.size then
    let r := rules[i]
    let (seen', changed') :=
      if r.kind == .bwd && !hasNameGo seen r.lhsHead 0 && allInSeen seen r.rhsHeads 0 then
        addUniqueHeads (reachableLoop rules #[r.lhsHead] #[r.lhsHead] none 0) 0 seen changed
      else (seen, changed)
    produciblePass rules (i + 1) seen' changed'
  else if changed then produciblePass rules 0 seen false
  else seen

/-- Heads producible from `roots` through `@[framecalc]`/`→` and `@[framecalc ←]` rules. -/
def producibleHeads (rules : Array RuleEntry) (roots : Array Name) : Array Name :=
  produciblePass rules 0 (producibleInit rules roots 0 #[]) false

/-! ## Attributes -/

private partial def pushArgsRev (args : Array Syntax) (i : Nat) (work : List Syntax) :
    List Syntax :=
  match i with
  | 0 => work
  | j + 1 => if h : j < args.size then pushArgsRev args j (args[j] :: work) else work

private partial def collectAtomsGo (work : List Syntax) (acc : Array String) : Array String :=
  match work with
  | [] => acc
  | s :: rest =>
    match s with
    | .atom _ v => collectAtomsGo rest (acc.push v)
    | .node _ _ args => collectAtomsGo (pushArgsRev args args.size rest) acc
    | _ => collectAtomsGo rest acc

def collectAtoms (s : Syntax) : Array String :=
  collectAtomsGo [s] #[]

private partial def collectIdentsGo (work : List Syntax) (acc : Array Syntax) : Array Syntax :=
  match work with
  | [] => acc
  | s :: rest =>
    match s with
    | .ident .. => collectIdentsGo rest (acc.push s)
    | .node _ _ args => collectIdentsGo (pushArgsRev args args.size rest) acc
    | _ => collectIdentsGo rest acc

def collectIdents (s : Syntax) : Array Syntax :=
  collectIdentsGo [s] #[]

private partial def hasStrGo (xs : Array String) (v : String) (i : Nat) : Bool :=
  if h : i < xs.size then
    if xs[i] == v then true else hasStrGo xs v (i + 1)
  else false

@[noinline] private def addRegistryEntry (e : RuleEntry) (kind : AttributeKind) : CoreM Unit :=
  registryExt.add e kind

syntax (name := framecalcAttr) "framecalc" (ppSpace (&"norm" <|> "→" <|> "←"))?
  (&" repack" " := " ident)? : attr

initialize registerBuiltinAttribute {
  name := `framecalcAttr
  descr := "framecalc rule: `@[framecalc]` equation, `→` forward, `←` backward, `norm` rewrite"
  applicationTime := .afterTypeChecking
  add := fun declName stx kind => do
    let atoms := collectAtomsGo [stx] #[]
    let k : RuleKind :=
      if hasStrGo atoms "→" 0 then .fwd else if hasStrGo atoms "←" 0 then .bwd
      else if hasStrGo atoms "norm" 0 then .norm else .eqn
    let repack? ← match (collectIdentsGo [stx] #[])[0]? with
      | some id => some <$> realizeGlobalConstNoOverload id
      | none => pure none
    let e ← MetaM.run' <| analyzeRule declName k repack?
    addRegistryEntry e kind
}

/-- Extract the head constant name from a procedure attribute syntax (`@[frameproc h]`, etc.).
In a `meta` section, non-meta constants of the current module do not resolve; accept the
fully qualified name as written. -/
def evalHeadKey (stx : Syntax) : AttrM Name := do
  let some id := (collectIdentsGo [stx] #[])[0]? |
    throw (.error (← getRef) (MessageData.ofFormat "expected a head constant"))
  try realizeGlobalConstNoOverload id catch _ => pure id.getId

private partial def peelRootLets (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => peelRootLets (b.instantiate1 v)
  | e' => e'

private def mkLevelParams : List Name → List Level
  | [] => []
  | p :: ps => mkLevelParam p :: mkLevelParams ps

private def mkFwdBodyPf (swapped : Bool) (bodyInst hm : Expr) : Expr × Expr :=
  let pf0 := if swapped then
      match bodyInst with
      | .app (.app _ origB) origA =>
        mkApp4 (mkConst ``And.intro) origB origA
          (mkApp3 (mkConst ``And.right) origA origB hm)
          (mkApp3 (mkConst ``And.left) origA origB hm)
      | _ => hm
    else hm
  if bodyInst.isAppOfArity ``And 2 then
    let exPred := Expr.lam `_ (mkConst ``True) bodyInst .default
    let exTy := mkApp2 (mkConst ``Exists [.zero]) (mkConst ``True) exPred
    let exPf := mkApp4 (mkConst ``Exists.intro [.zero]) (mkConst ``True) exPred
      (mkConst ``True.intro) pf0
    (exTy, exPf)
  else (bodyInst, pf0)

@[noinline] private def mkForallLambda (bs : Array Expr) (ty val : Expr) :
    MetaM (Expr × Expr) := do
  return (← mkForallFVars bs ty, ← mkLambdaFVars bs val)

@[noinline] private def fcUnfoldBuildBody (declName : Name) (us : List Level)
    (xs : Array Expr) : MetaM (RuleKind × Expr × Expr) := do
  let lhs := mkAppN (mkConst declName us) xs
  let some rhs0 ← withDefault (unfoldDefinition? lhs) |
    failStr s!"fc_unfold: cannot unfold `{declName}`"
  let rhs := peelRootLets rhs0.cleanupAnnotations.headBeta
  let rhsEta := match rhs with
    | .lam _ _ (.app f (.bvar 0)) _ => if !f.hasLooseBVar 0 then f else rhs
    | _ => rhs
  if !rhsEta.isLambda && !rhsEta.isForall && !rhsEta.isLet then
    if ← isHeapPredTy (← inferType rhsEta) then
      if match headName? rhsEta with | some h => h == declName | none => false then
        failStr s!"fc_unfold: `{declName}` unfolds to itself"
      let (thmTy, thmVal) ← mkForallLambda xs (← mkEq lhs rhsEta) (← mkEqRefl rhsEta)
      return (.eqn, thmTy, thmVal)
  if let .lam mName mTy body bi := rhs then
    return ← withLocalDecl mName bi mTy fun mVar => do
      let bodyInst0 := peelRootLets (body.instantiate1 mVar).headBeta
      let (bodyInst, swapped) :=
        if bodyInst0.isAppOfArity ``And 2 then
          let a := bodyInst0.appFn!.appArg!
          let b := bodyInst0.appArg!
          if a.containsFVar mVar.fvarId! && !b.containsFVar mVar.fvarId! then (mkAnd b a, true)
          else (bodyInst0, false)
        else (bodyInst0, false)
      checkFwdConcl mVar bodyInst
      withLocalDeclD `hm (mkApp lhs mVar) fun hm => do
        let (finalBody, pfFinal) := mkFwdBodyPf swapped bodyInst hm
        let pf ← mkExpectedTypeHint pfFinal finalBody
        let (thmTy, thmVal) ← mkForallLambda ((xs.push mVar).push hm) finalBody pf
        return (.fwd, thmTy, thmVal)
  failExpr s!"fc_unfold: unfolded RHS of `{declName}` must be a heap predicate, \
    `Exists`, or `And` predicate, got" rhs

private partial def fcUnfoldBuild (declName : Name) (us : List Level)
    (curTy : Expr) (xs : Array Expr) : MetaM (RuleKind × Expr × Expr) := do
  if ← isHeapPredTy curTy then
    return ← fcUnfoldBuildBody declName us xs
  match ← whnfR curTy with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun x =>
      fcUnfoldBuild declName us (b.instantiate1 x) (xs.push x)
  | _ =>
    failStr s!"fc_unfold: `{declName}` does not return a heap predicate (`Mem _ → Prop`)"

@[noinline] private def setExportingMeta (b : Bool) : MetaM Unit :=
  modifyEnv (·.setExporting b)

private partial def allConstsPubGo (pubEnv : Environment) (cs : Array Name) (i : Nat) : Bool :=
  if h : i < cs.size then
    if (pubEnv.find? cs[i]).isSome then allConstsPubGo pubEnv cs (i + 1) else false
  else true

@[noinline] private def elabFcUnfoldMeta (ns declName : Name) : MetaM Unit := do
  let env ← getEnv
  let some cinfo := env.find? declName |
    failStr s!"fc_unfold: unknown constant `{declName}`"
  let some _ := cinfo.value? |
    failStr s!"fc_unfold: `{declName}` is not a definition or abbreviation"
  let lvls := cinfo.levelParams
  let us := mkLevelParams lvls
  let (kind, thmTy, thmVal) ← fcUnfoldBuild declName us cinfo.type #[]
  let suffix := if kind == .eqn then "_fc_eq" else "_fc_fwd"
  let thmName := ns ++ Name.mkSimple (declName.getString! ++ suffix)
  let curEnv ← getEnv
  let pubEnv := curEnv.setExporting true
  let allPub :=
    allConstsPubGo pubEnv thmTy.getUsedConstants 0 &&
    allConstsPubGo pubEnv thmVal.getUsedConstants 0
  let old := curEnv.isExporting
  let flip := curEnv.header.isModule && old != allPub
  if flip then setExportingMeta allPub
  try
    addDecl <| .thmDecl {
      name := thmName
      levelParams := lvls
      type := thmTy
      value := thmVal
    }
    let entry ← analyzeRule thmName kind none
    addRegistryEntry entry .scoped
    if flip then setExportingMeta old
  catch e =>
    if flip then setExportingMeta old
    throw e

/-- Register `@[scoped framecalc] public theorem <ident>_fc_eq ... := rfl` for a `*Mem`
abbreviation/definition whose unfolded RHS has `Eq`, `sep`, or `ArrSet` head. -/
syntax (name := fcUnfoldCmd) "fc_unfold " ident : command

@[command_elab fcUnfoldCmd] def elabFcUnfold : Elab.Command.CommandElab := fun stx => do
  unless stx.isOfKind ``fcUnfoldCmd do throwUnsupportedSyntax
  let id : TSyntax `ident := ⟨stx[1]⟩
  let ns ← getCurrNamespace
  if ns.isAnonymous then
    throw (.error stx (MessageData.ofFormat
      "fc_unfold: must be used inside a namespace (registers `@[scoped framecalc]`)"))
  Elab.Command.liftTermElabM do
    let declName ← realizeGlobalConstNoOverloadWithInfo id
    elabFcUnfoldMeta ns declName

end FC
