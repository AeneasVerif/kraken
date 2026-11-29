module

public import LeanQbe.T.Logic.FrameCalc.Lemmas
public meta import LeanQbe.T.Logic.FrameCalc.Lemmas
public meta import Lean.Elab.Tactic

/-!
# `framecalc` rule registry

Stores and analyses `@[framecalc]` rules and provides `evalHeadKey` for procedure attributes
(`@[frameproc]`, `@[frametproc]`, `@[framecalc_heap]`). Provides `RuleKind`, `RuleEntry`,
`Registry`, `registryExt`, `analyzeRule`, `reachableHeads`, `producibleHeads`, and
`isMemTy`/`isHeapPredTy` (kept here so `analyzeRule` avoids a cycle with `Heap`). Builds on
`LeanQbe.T.Logic.FrameCalc.Lemmas`.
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
  else treeHeads c.appFn!

/-- Analyse a rule declaration. -/
def analyzeRule (declName : Name) (kind : RuleKind) (repack? : Option Name) : MetaM RuleEntry := do
  let info ← getConstInfo declName
  forallTelescopeReducing info.type fun xs body => do
    match kind with
    | .eqn | .norm =>
      let tag := if kind == .norm then " norm" else ""
      let some (α, lhs, rhs) := body.eq? |
        throwError "@[framecalc{tag}]: expected an equation, got{indentExpr body}"
      if kind == .norm then
        unless ← isHeapPredTy α do
          throwError
            "@[framecalc norm]: expected an equation between heap predicates, got{indentExpr body}"
        for x in xs do
          let ty := (← inferType x).consumeTypeAnnotations
          if ← isProp ty then
            throwError "@[framecalc norm]: norm rules cannot have hypotheses (got `{x} : {ty}`)"
      let some h := headName? lhs |
        throwError "@[framecalc{tag}]: left-hand side has no constant head"
      return { declName, kind, lhsHead := h, rhsHeads := treeHeads rhs, repack? }
    | .fwd =>
      -- `H m → Q m` or `H m → ∃ x, P x ∧ Q x m`
      let some hx := xs.back? | throwError "@[framecalc →]: expected `H m → …`"
      let hTy ← inferType hx
      let concl := body
      let some h := headName? hTy.appFn! | throwError "@[framecalc →]: premise has no head"
      return { declName, kind, lhsHead := h, rhsHeads := fwdHeads concl, repack? }
    | .bwd =>
      let some hx := xs.back? | throwError "@[framecalc ←]: expected `P m → H m`"
      let hTy ← inferType hx
      let concl := body
      let some h := headName? concl.appFn! | throwError "@[framecalc ←]: conclusion has no head"
      return { declName, kind, lhsHead := h, rhsHeads := treeHeads hTy.appFn!, repack? }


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

end FC
