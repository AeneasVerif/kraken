/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Logic.FrameCalc.Std.Join
public meta import LeanQbe.T.Logic.FrameCalc.Std.Loop

/-!
# In-Session Loop & Join Tactic Engine (`FrameCalcExt.LoopTacticTactics`)

Internal `meta` implementation of `floop_inv`, `fwhile`, `fwhile_break`, `fwhile_brk_state`,
`fjoin*`, `fjump`, `fjumps`, and `peel_blocks`, imported via private `meta import` by
`LeanQbe.T.Logic.FrameCalcExt.LoopTactic` so compiled IR stays out of `LoopTactic.olean`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.FC.Ext

meta section

open Lean Elab Meta Tactic
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)
open LeanQbe.T

/-! ## 0. Compact Monomorphic Helpers & Structural Loops -/

@[noinline] private def failMsg {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] private def failStr {α : Type} (s : String) : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat s))

@[noinline] private def instExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline, nospecialize] private def withMVarCtx {α : Type} (m : MVarId) (x : MetaM α) :
    MetaM α := m.withContext x

@[noinline, nospecialize] private def withMVarCtxTerm {α : Type} (m : MVarId) (x : TermElabM α) :
    TermElabM α := m.withContext x

@[noinline, nospecialize] private def withMVarCtxSym {α : Type} (m : MVarId) (x : Sym.SymM α) :
    Sym.SymM α := m.withContext x

@[noinline, nospecialize] private def withMVarCtxGrind {α : Type} (m : MVarId)
    (x : GrindTacticM α) : GrindTacticM α := m.withContext x

@[noinline] private def defEqNewDepth (a b : Lean.Expr) : MetaM Bool :=
  withNewMCtxDepth (isDefEq a b)

@[noinline] private def defEqDefault (a b : Lean.Expr) : MetaM Bool :=
  withDefault (isDefEq a b)

@[noinline] private def fnRetWhnf? (ty : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) :=
  forallBoundedTelescope ty (some 1) fun xs body => do
    if xs.size == 1 then return some (← inferType xs[0]!, ← whnf body)
    return none

@[noinline] private def isAssignedMV (m : MVarId) : MetaM Bool := do
  return ((← getMCtx).getExprAssignmentCore? m).isSome

@[noinline] private def assignMV (m : MVarId) (e : Lean.Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx m e }

@[noinline, nospecialize] private def withLDD {α : Type} (n : Name) (ty : Lean.Expr)
    (k : Lean.Expr → MetaM α) : MetaM α := withLocalDeclD n ty k

@[noinline, nospecialize] private def withLD {α : Type} (n : Name) (bi : BinderInfo)
    (ty : Lean.Expr) (k : Lean.Expr → MetaM α) : MetaM α := withLocalDecl n bi ty k

@[noinline, nospecialize] private def withLamBounded {α : Type} (e : Lean.Expr) (max : Nat)
    (k : Array Lean.Expr → Lean.Expr → MetaM α) : MetaM α :=
  lambdaBoundedTelescope e max k

private def matchSingleAltMatcher? (env : Environment) (e : Lean.Expr) :
    Option (Nat × Nat × Lean.Expr × Array Lean.Expr) :=
  match e.getAppFn with
  | .const declName _ =>
    match Lean.Meta.getMatcherInfoCore? env declName with
    | some info =>
      let args := e.getAppArgs
      if info.numAlts == 1 && args.size ≥ info.arity then
        let altIdx := info.numParams + 1 + info.numDiscrs
        let nParams := info.altNumParams[0]!
        some (altIdx, if nParams == 0 then 1 else nParams, args[info.numParams]!,
          args.extract (info.numParams + 1) altIdx)
      else none
    | none => none
  | _ => none

@[noinline] private def elabNoPostpone (stx : TSyntax `term) (expectedTy? : Option Lean.Expr) :
    TermElabM Lean.Expr := do
  let e ← Term.elabTermEnsuringType stx expectedTy?
  Term.synthesizeSyntheticMVarsNoPostponing
  instExpr e

private def arrFoldGo {α β : Type} (xs : Array α) (f : β → α → β) (i : Nat) (acc : β) : Nat → β
  | 0 => acc
  | r + 1 => if h : i < xs.size then arrFoldGo xs f (i + 1) (f acc xs[i]) r else acc

@[noinline, nospecialize] private def arrFold {α β : Type} (xs : Array α) (init : β)
    (f : β → α → β) : β := arrFoldGo xs f 0 init xs.size

private def arrFindGo {α β : Type} (xs : Array α) (f : α → Option β) (i : Nat) : Nat → Option β
  | 0 => none
  | r + 1 =>
    if h : i < xs.size then
      match f xs[i] with | some v => some v | none => arrFindGo xs f (i + 1) r
    else none

@[noinline, nospecialize] private def arrFind? {α β : Type} (xs : Array α)
    (f : α → Option β) : Option β := arrFindGo xs f 0 xs.size

@[noinline, nospecialize] private def arrAny {α : Type} (xs : Array α) (p : α → Bool) : Bool :=
  (arrFind? xs fun x => if p x then some () else none).isSome

@[noinline, nospecialize] private def arrMap {α β : Type} (xs : Array α) (f : α → β) : Array β :=
  arrFold xs #[] fun acc x => acc.push (f x)

private def foldArrMetaGo {α β : Type} (a : Array α) (f : β → α → MetaM β) (i : Nat) (acc : β) :
    Nat → MetaM β
  | 0 => pure acc
  | k + 1 => do
    if h : i < a.size then foldArrMetaGo a f (i + 1) (← f acc a[i]) k else pure acc

@[noinline, nospecialize] private def foldArrMeta {α β : Type} (a : Array α) (init : β)
    (f : β → α → MetaM β) : MetaM β := foldArrMetaGo a f 0 init a.size

private def eachArrMeta {α : Type} (a : Array α) (f : α → MetaM Unit) : MetaM Unit :=
  foldArrMeta a () fun () x => f x

private def findIdxMetaGo (f : Nat → MetaM Bool) (i : Nat) : Nat → MetaM (Option Nat)
  | 0 => pure none
  | k + 1 => do if ← f i then pure (some i) else findIdxMetaGo f (i + 1) k

@[noinline, nospecialize] private def findIdxMeta (n : Nat) (f : Nat → MetaM Bool) :
    MetaM (Option Nat) := findIdxMetaGo f 0 n

private def foldLCtxNodePure {α : Type} (f : α → LocalDecl → α) :
    Nat → PersistentArrayNode (Option LocalDecl) → α → α
  | 0, _, acc => acc
  | fuel + 1, .node cs, acc => arrFold cs acc fun a c => foldLCtxNodePure f fuel c a
  | _, .leaf vs, acc =>
    arrFold vs acc fun a opt =>
      match opt with
      | some d => if d.isImplementationDetail then a else f a d
      | none => a

@[noinline] private def localDeclsOf (lctx : LocalContext) : Array LocalDecl :=
  let a1 := foldLCtxNodePure (fun acc d => acc.push d) 16 lctx.decls.root #[]
  foldLCtxNodePure (fun acc d => acc.push d) 1 (.leaf lctx.decls.tail) a1

private def filterUnused {α : Type} (xs : Array α) (used : Array Bool) : Array α :=
  let rec go (i : Nat) (acc : Array α) : Nat → Array α
    | 0 => acc
    | k + 1 =>
      if h : i < xs.size then
        go (i + 1) (if used.getD i false then acc else acc.push xs[i]) k
      else acc
  go 0 #[] xs.size

private def isWpAstHead (e : Lean.Expr) : Bool :=
  let fn := e.getAppFn
  fn.isConstOf ``LeanQbe.T.Expr.let_ || fn.isConstOf ``LeanQbe.T.Expr.load ||
  fn.isConstOf ``LeanQbe.T.Expr.store || fn.isConstOf ``LeanQbe.T.Expr.jnz ||
  fn.isConstOf ``LeanQbe.T.Expr.jump || fn.isConstOf ``LeanQbe.T.Expr.call ||
  fn.isConstOf ``LeanQbe.T.Expr.group || fn.isConstOf ``LeanQbe.T.Expr.ret ||
  fn.isConstOf ``LeanQbe.T.Expr.hlt || fn.isConstOf ``LeanQbe.T.Expr.exit

/-- Reduce ONLY outer `Blocks.get`/beta/zeta/proj spine until an `Expr.*` head is reached.
    Never walks inside `Expr.*` continuations! -/
private def peelWpHead (e : Lean.Expr) : Nat → MetaM Lean.Expr
  | 0 => pure e
  | fuel + 1 => do
    let e1 := (FC.HeadCore.peelBlocksGet e).headBeta
    if isWpAstHead e1 then return e1
    let e2 ← withReducible (whnf e1)
    if e2 != e1 then peelWpHead e2 fuel else return e1

private def betaProjMatchMethods : Sym.DSimp.Methods := {
  pre := Sym.DSimp.beta
  post := Sym.DSimp.beta >> Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch
}

private def dsimpSmallTerm (e : Lean.Expr) : Sym.SymM Lean.Expr := do
  Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs e))
    (methods := betaProjMatchMethods) (config := { maxSteps := 10000 })

private def dsimpGoalWpExpr (m : MVarId) : Sym.SymM MVarId := withMVarCtxSym m do
  let ty0 ← instExpr (← m.getType)
  let ty := ty0.cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return m
  let e0 := ty.getArg! 4
  let e1 ← peelWpHead e0 64
  let e2 ← if e1.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
    let args := e1.getAppArgs
    let lbl' ← dsimpSmallTerm args[4]!
    let tup' ← dsimpSmallTerm args[5]!
    pure (mkAppN e1.getAppFn ((args.set! 4 lbl').set! 5 tup'))
  else pure e1
  if e2 != e0 || ty != ty0 then
    m.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 4 e2))
  else return m

private def valBitsStep : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``LeanQbe.T.Val 1 && !e.appArg!.hasLooseBVars then
    let t ← withReducible (whnf e.appArg!)
    if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
      let bv ← Sym.shareCommonWithoutChecks (mkApp (mkConst ``BitVec) t.appArg!)
      return .step bv (done := true)
  return .rfl

private def dsimpNewDecls (m : MVarId) (parent : LocalContext) : Sym.SymM MVarId :=
  withMVarCtxSym m do
    let methods : Sym.DSimp.Methods := {
      pre := Sym.DSimp.zeta >> Sym.DSimp.beta
      post := Sym.DSimp.beta >> Sym.DSimp.zeta >> Sym.DSimp.dsimpProj >>
        Sym.DSimp.dsimpMatch >> valBitsStep
    }
    let decls := localDeclsOf (← m.getDecl).lctx
    let rec go : Nat → Nat → MVarId → Sym.SymM MVarId
      | 0, _, cur => pure cur
      | k + 1, i, cur => do
        let some d := decls[i]? | pure cur
        if parent.contains d.fvarId || d.isLet then return ← go k (i + 1) cur
        let ty0 ← instExpr d.type
        if ty0.isAppOfArity ``LeanQbe.T.wp 6 then return ← go k (i + 1) cur
        let ty1 ← Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty0))
          (methods := methods) (config := { maxSteps := 20000 })
        let cur' ← if ty1 != ty0 then cur.replaceLocalDeclDefEq d.fvarId ty1 else pure cur
        go k (i + 1) cur'
    go decls.size 0 m

private def exposeGroupGoal (m : MVarId) : MetaM (MVarId × Array Lean.Expr × Lean.Expr) :=
  withMVarCtx m do
    let some (wpArgs, e) ← FC.C0Stepper.wpHead? m | failStr "expected a `wp` goal"
    let mut e' ← if e.isAppOfArity ``LeanQbe.T.loop1 6 then
        match ← withDefault (unfoldDefinition? e) with | some u => pure u | none => pure e
      else pure e
    unless e'.isAppOfArity ``LeanQbe.T.Expr.group 6 do
      let eUnf := FC.HeadCore.peelBlocksGet (← withDefault (whnf e'))
      if eUnf.isAppOfArity ``LeanQbe.T.Expr.group 6 then e' := eUnf
    unless e'.isAppOfArity ``LeanQbe.T.Expr.group 6 do
      failMsg m!"expected `Expr.group` at `wp` head, got{indentExpr e'}"
    return (← m.replaceTargetDefEq (mkAppN (mkConst ``LeanQbe.T.wp) (wpArgs.set! 4 e')), wpArgs, e')

private def extractGroupSingleSigTs? (grpExpr : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let sig ← whnfR (grpExpr.getArg! 3)
  unless sig.isAppOfArity ``List.cons 3 do return none
  let tl ← whnfR (sig.getArg! 2)
  unless tl.isAppOfArity ``List.nil 1 do return none
  return some (sig.getArg! 1)

private def extractNestedBreakSigTs? (grpExpr : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some brkTs ← extractGroupSingleSigTs? grpExpr | return none
  let entry := grpExpr.getArg! 5
  let lpTs? ← lambdaTelescope entry fun xs body => do
    if xs.isEmpty then return none
    let b ← whnfR body
    unless b.isAppOfArity ``LeanQbe.T.Expr.group 6 do return none
    let ts ← extractGroupSingleSigTs? b
    match ts with
    | some t => return if t.containsFVar xs[0]!.fvarId! then none else some t
    | none => return none
  let some lpTs := lpTs? | return none
  return some (brkTs, lpTs)

private def mkTupValTy (ts : Lean.Expr) : Lean.Expr :=
  mkApp3 (mkConst ``LeanQbe.T.Tup) (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) ts

private def mkMem64Ty : Lean.Expr := mkApp (mkConst ``Mem) (mkNatLit 64)

private def collectTuplePatternNamesGo : Nat → Syntax → Array Name → Array Name
  | 0, _, acc => acc
  | fuel + 1, stx, acc =>
    match stx with
    | .ident _ _ val _ =>
      if val.isAnonymous || val == `Unit.unit || val == `PUnit.unit then acc else acc.push val
    | .node _ k args =>
      if k == ``Lean.Parser.Term.hole then acc.push `_
      else if k == ``Lean.Parser.Term.typeAscription then
        if args.size ≥ 2 then collectTuplePatternNamesGo fuel args[1]! acc else acc
      else arrFold args acc fun a s => collectTuplePatternNamesGo fuel s a
    | _ => acc

private def unwrapParenStxGo : Nat → Syntax → Syntax
  | 0, s => s
  | fuel + 1, s =>
    if s.getKind == ``Lean.Parser.Term.paren && s.getNumArgs ≥ 2 then
      unwrapParenStxGo fuel s[1]
    else s

private def firstLambdaBinder? (termStx : TSyntax `term) : Option Syntax :=
  let raw := unwrapParenStxGo 32 termStx.raw
  if raw.getKind == ``Lean.Parser.Term.fun && raw[1].getNumArgs ≥ 1 &&
      raw[1][0].getNumArgs ≥ 1 then
    some raw[1][0][0]
  else none

private def extractFirstBinderTupleNames (termStx : TSyntax `term) : Array Name :=
  match firstLambdaBinder? termStx with
  | some b0 =>
    let k0 := b0.getKind
    if k0 == ``Lean.Parser.Term.ident || k0 == ``Lean.Parser.Term.hole ||
        k0 == ``Lean.Parser.Term.binderIdent || k0 == ``Lean.Parser.Term.explicitBinder then
      #[]
    else collectTuplePatternNamesGo 64 b0 #[]
  | none => #[]

private def destructTupFVarGo (m : MVarId) (xsFv : FVarId) (ts : Lean.Expr)
    (names : Array Name) (idx : Nat) : Nat → MetaM MVarId
  | 0 => pure m
  | fuel + 1 => withMVarCtx m do
    let ts ← whnfR ts
    if ts.isAppOfArity ``List.nil 1 then
      let #[sg] ← m.cases xsFv | return m
      return sg.mvarId
    if ts.isAppOfArity ``List.cons 3 then
      let hdName := names.getD idx `_
      let #[sg] ← m.cases xsFv #[{ varNames := [hdName, `xs_tl] }] | return m
      if sg.fields.size ≥ 2 then
        if let .fvar tlFv := sg.fields[1]! then
          return ← destructTupFVarGo sg.mvarId tlFv (ts.getArg! 2) names (idx + 1) fuel
      return sg.mvarId
    return m

private def destructTupFVar (m : MVarId) (xsFv : FVarId) (ts : Lean.Expr)
    (names : Array Name) : MetaM MVarId :=
  destructTupFVarGo m xsFv ts names 0 64

private def memEqSymm? (mlId : FVarId) (e : Lean.Expr) : Option Bool :=
  match e.eq? with
  | some (_, l, r) =>
    let l := l.consumeMData; let r := r.consumeMData
    if l == .fvar mlId && !r.containsFVar mlId then some false
    else if r == .fvar mlId && !l.containsFVar mlId then some true
    else none
  | none => none

private def trySubstMemEqFVar (m : MVarId) (parent : LocalContext) (mlId eqId : FVarId) :
    MetaM (Option MVarId) := withMVarCtx m do
  if parent.contains mlId then return none
  let some eqDecl := (← getLCtx).find? eqId | return none
  let some symm := memEqSymm? mlId (← instExpr eqDecl.type) | return none
  let saved ← Meta.saveState
  try
    let (_, m') ← substCore m eqId (symm := symm)
    let d' ← m'.getDecl
    if !arrAny (localDeclsOf parent) (fun x => !d'.lctx.contains x.fvarId) then return some m'
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- If `hInvId` in `m` is `ml = e`, `e = ml`, `(ml = e) ∧ Rest`, or `Rest ∧ (ml = e)` for a fresh
memory binder `mlId` (not in `parent`), split & `subst` `mlId` away while preserving `parent`. -/
private def autoSubstNewMem (m : MVarId) (parent : LocalContext) (mlId hInvId : FVarId) :
    MetaM MVarId := withMVarCtx m do
  if parent.contains mlId then return m
  let some decl := (← getLCtx).find? hInvId | return m
  let ty ← whnfR (← instExpr decl.type)
  if ty.eq?.isSome then
    return (← trySubstMemEqFVar m parent mlId hInvId).getD m
  if ty.isAppOfArity ``And 2 then
    let idx? ← if (memEqSymm? mlId (← whnfR (ty.getArg! 0))).isSome then pure (some 0)
      else if (memEqSymm? mlId (← whnfR (ty.getArg! 1))).isSome then pure (some 1)
      else pure none
    if let some idx := idx? then
      let saved ← Meta.saveState
      let #[sg] ← m.cases hInvId | do saved.restore; return m
      if h : idx < sg.fields.size then
        if let .fvar eqId := sg.fields[idx] then
          if let some m' ← trySubstMemEqFVar sg.mvarId parent mlId eqId then
            return m'
      saved.restore
  return m

private def splitSepAtomsList (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  match e with
  | .mdata _ b => splitSepAtomsList b acc
  | .app (.app fn a) b =>
    if fn.getAppFn.isConstOf ``Std.ExtHashMap.sep then
      splitSepAtomsList b (splitSepAtomsList a acc)
    else if fn.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc
    else acc.push e
  | _ => if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc else acc.push e

private def mkSepTreeRevGo (atoms : Array Lean.Expr) : Nat → Lean.Expr → MetaM Lean.Expr
  | 0, acc => pure acc
  | k + 1, acc => do
    let acc' ← mkAppM ``Std.ExtHashMap.sep #[atoms[k]!, acc]
    mkSepTreeRevGo atoms k acc'

private def mkSepTreeM (atoms : Array Lean.Expr) : MetaM Lean.Expr := do
  if atoms.isEmpty then
    let p0 := Lean.Expr.lam `m mkMem64Ty (mkConst ``True) .default
    let se ← mkAppM ``Std.ExtHashMap.sep_emp #[p0]
    let some (_, lhs, _) := (← inferType se).eq? | return mkConst ``Std.ExtHashMap.emp
    return lhs.appArg!
  else
    mkSepTreeRevGo atoms (atoms.size - 1) atoms[atoms.size - 1]!

private def unfoldMemPredOnce (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let e := e0.consumeMData.headBeta
  let some fn := e.getAppFn.constName? | return e
  let env ← getEnv
  if fn == ``Std.ExtHashMap.sep || fn == ``Std.ExtHashMap.emp || fn == ``Eq ||
      fn == `LeanQbe.T.bytes || fn == `LeanQbe.T.region ||
      fn == `LeanQbe.T.cell || fn == `LeanQbe.T.cell64 ||
      fn == `LeanQbe.T.array || fn == `LeanQbe.T.array64 ||
      !(FC.frameProcExt.getEntries env fn).isEmpty ||
      !(FC.targetProcExt.getEntries env fn).isEmpty ||
      (← FC.protectedSpatialHeadHookRef.get) fn then
    return e
  let some unf ← withDefault (unfoldDefinition? e) | return e
  let unf := unf.cleanupAnnotations.headBeta
  match unf with
  | .lam _ _ (.app f (.bvar 0)) _ => return if !f.hasLooseBVar 0 then f else unf
  | _ => return unf

private def peelReducibleWsAtom (e0 : Lean.Expr) : MetaM Lean.Expr := do
  let e := e0.consumeMData.headBeta
  if let some fn := e.getAppFn.constName? then
    if (← FC.protectedSpatialHeadHookRef.get) fn then return e
  let eW := (← whnfR e).consumeMData.headBeta
  if let some fnW := eW.getAppFn.constName? then
    if (← FC.protectedSpatialHeadHookRef.get) fnW then return eW
  return e

private def exprHasAnyBound (boundFVars : Array FVarId) (e : Lean.Expr) : Bool :=
  arrAny boundFVars (e.containsFVar ·)

private def sepAtomMatchesCore (boundFVars : Array FVarId) (checkUserStatic : Bool)
    (ma0 a0 : Lean.Expr) : MetaM Bool := do
  let ma ← peelReducibleWsAtom ma0
  let a ← peelReducibleWsAtom a0
  if !checkUserStatic || !exprHasAnyBound boundFVars ma then
    if ← withNewMCtxDepth (withReducible (isDefEq a ma)) then return true
  let some mHead := ma.getAppFn.constName? | return false
  let some aHead := a.getAppFn.constName? | return false
  if mHead != aHead then return false
  let mArgs := ma.getAppArgs
  let aArgs := a.getAppArgs
  if mArgs.size != aArgs.size then return false
  if mHead == `LeanQbe.T.bytes || mHead == `LeanQbe.T.region ||
      mHead == `LeanQbe.T.array64 || mHead == `LeanQbe.T.cell64 then
    if mArgs.size ≥ 1 && !exprHasAnyBound boundFVars mArgs[0]! then
      return ← defEqNewDepth aArgs[0]! mArgs[0]!
  else if mHead == `LeanQbe.T.array || mHead == `LeanQbe.T.cell then
    if mArgs.size ≥ 2 && !exprHasAnyBound boundFVars mArgs[1]! then
      return (← defEqNewDepth aArgs[0]! mArgs[0]!) && (← defEqNewDepth aArgs[1]! mArgs[1]!)
  else if (← FC.protectedSpatialHeadHookRef.get) mHead then
    if mArgs.size ≥ 4 && !exprHasAnyBound boundFVars mArgs[2]! then
      return ← defEqNewDepth aArgs[2]! mArgs[2]!
    return !checkUserStatic
  else if !(FC.frameProcExt.getEntries (← getEnv) mHead).isEmpty then
    if checkUserStatic && mArgs.size ≥ 1 && !exprHasAnyBound boundFVars mArgs[0]! then
      return ← defEqNewDepth aArgs[0]! mArgs[0]!
    return true
  else if checkUserStatic && mArgs.size ≥ 2 then
    let rec checkArgs (k : Nat) (matched : Bool) : Nat → MetaM Bool
      | 0 => pure matched
      | rem + 1 => do
        if !exprHasAnyBound boundFVars mArgs[k]! then
          unless ← defEqNewDepth aArgs[k]! mArgs[k]! do return false
          checkArgs (k + 1) true rem
        else checkArgs (k + 1) matched rem
    return ← checkArgs 0 false mArgs.size
  return if checkUserStatic then false else !exprHasAnyBound boundFVars ma

private def mkArrow (dom cod : Lean.Expr) : Lean.Expr := .forallE `_ dom cod .default

private def propTy : Lean.Expr := .sort .zero

private def memPredTy : Lean.Expr := mkArrow mkMem64Ty propTy

private def mkFun1Stx (x : Ident) (body : TSyntax `term) : TSyntax `term :=
  ⟨mkNode ``Lean.Parser.Term.fun #[mkAtom "fun",
    mkNode ``Lean.Parser.Term.basicFun #[mkNullNode #[x], mkNullNode #[], mkAtom "=>", body]]⟩

private def singletonValTy? (tsW : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if tsW.isAppOfArity ``List.cons 3 && (← whnfR (tsW.getArg! 2)).isAppOfArity ``List.nil 1 then
    return some (mkApp (mkConst ``LeanQbe.T.Val) (tsW.getArg! 1))
  return none

private def isSameMemDefEq (a b : Lean.Expr) (useNewDepth : Bool := false) : MetaM Bool := do
  if a == b then return true
  if useNewDepth then return ← defEqNewDepth a b
  let s ← Meta.saveState
  let ok ← defEqDefault a b
  s.restore
  return ok

private def collectMemSpatialHyps (mTarget : Lean.Expr) (skipAux useNewDepth : Bool) :
    MetaM (Array (Array Lean.Expr)) := do
  foldArrMeta (localDeclsOf (← getLCtx)) #[] fun acc d => do
    if skipAux && d.isAuxDecl then return acc
    let some (pred, hm) ← FC.spatialView? (← instExpr d.type) | return acc
    unless ← isSameMemDefEq hm mTarget useNewDepth do return acc
    return acc.push (splitSepAtomsList (← unfoldMemPredOnce pred))

private def inferLoopFrameFallback (root : MVarId) (mExpr memPred : Lean.Expr) :
    MetaM (Option Lean.Expr) := withMVarCtx root do
  let hyps ← collectMemSpatialHyps mExpr false true
  lambdaTelescope memPred fun xs b => do
    let mAtoms := splitSepAtomsList (← unfoldMemPredOnce b)
    let stBnd := match xs.back? with | some x => #[x.fvarId!] | none => #[]
    foldArrMeta hyps none fun acc atoms => do
      if acc.isSome then return acc
      let (used, matched) ← foldArrMeta mAtoms (Array.replicate atoms.size false, 0)
        fun (used, matched) ma => do
          match ← findIdxMeta atoms.size fun i => do
              if used[i]! then return false
              sepAtomMatchesCore stBnd false ma atoms[i]! with
          | some i => return (used.set! i true, matched + 1)
          | none => return (used, matched)
      if matched > 0 then return some (← mkSepTreeM (filterUnused atoms used))
      return none

private def inferLoopFrame (g : Meta.Grind.Goal) (root : MVarId) (mExpr : Lean.Expr)
    (projStx memStx : TSyntax `term) : GrindTacticM Lean.Expr := withMVarCtxGrind root do
  let saved ← saveState
  let proj ← instExpr (← Term.elabTerm projStx none)
  let .forallE _ αTy _ _ ← whnf (← inferType proj) | failStr "fwhile: bad `proj`"
  let memPred ← elabNoPostpone memStx (some (mkArrow αTy memPredTy))
  try
    let rMv ← mkFreshExprMVar (some memPredTy)
    let stMv ← mkFreshExprMVar (some αTy)
    let goalTy := mkApp (mkApp2 (mkConst ``Std.ExtHashMap.sep)
      (mkApp memPred stMv).headBeta rMv) mExpr
    let probeMv ← mkFreshExprSyntheticOpaqueMVar goalTy
    if (← FC.runFrame [probeMv.mvarId!] g {}).isEmpty then
      let rVal ← instExpr rMv
      if !rVal.hasExprMVar then restoreState saved; return rVal
    restoreState saved
  catch _ => restoreState saved
  let some rExpr ← inferLoopFrameFallback root mExpr memPred
    | failStr "fwhile: could not infer frame `R` from context; pass `(R := ...)`"
  return rExpr

private def introAndPeel (m : MVarId) (n : Nat) : Sym.SymM MVarId := do
  let (_, m') ← m.introN n
  dsimpGoalWpExpr m'

private def resolveRStx (g : Meta.Grind.Goal) (mGrp : MVarId) (mExpr : Lean.Expr)
    (projStx memStx : TSyntax `term) (rStx? : Option (TSyntax `term)) :
    GrindTacticM (TSyntax `term) := do
  match rStx? with
  | some rs => return rs
  | none =>
    let rExpr ← inferLoopFrame g mGrp mExpr projStx memStx
    withMVarCtxTerm mGrp (Term.exprToSyntax rExpr)

private def firstIdentInSyntaxGo : Nat → Syntax → Option Name
  | 0, _ => none
  | fuel + 1, stx =>
    match stx with
    | .ident _ _ val _ =>
      if val.isAnonymous || val == `Unit.unit || val == `PUnit.unit then none else some val
    | .node _ k args =>
      if k == ``Lean.Parser.Term.typeAscription then
        if args.size ≥ 1 then firstIdentInSyntaxGo fuel args[0]! else none
      else if k == ``Lean.Parser.Term.explicitBinder || k == ``Lean.Parser.Term.implicitBinder then
        if args.size ≥ 2 then firstIdentInSyntaxGo fuel args[1]! else none
      else arrFind? args (firstIdentInSyntaxGo fuel)
    | _ => none

private def extractFirstLambdaBinderIdent? (termStx : TSyntax `term) : Option Name :=
  match firstLambdaBinder? termStx with
  | some b0 =>
    let k0 := b0.getKind
    if k0 == ``Lean.Parser.Term.tuple || k0 == ``Lean.Parser.Term.anonymousCtor then none
    else firstIdentInSyntaxGo 64 b0
  | none => none

private def elabTermTry? (stx : TSyntax `term) (expectedTy? : Option Lean.Expr)
    (noPostpone : Bool := true) (promoteMVars : Bool := false) :
    TermElabM (Option Lean.Expr) := do
  let s ← saveState
  let initMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let e ← Term.withoutErrToSorry do
      let e0 ← Term.elabTermEnsuringType stx expectedTy?
      if noPostpone then Term.synthesizeSyntheticMVarsNoPostponing
      else Term.synthesizeSyntheticMVars (postpone := .partial)
      instExpr e0
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog initMsgs
    if e.hasSyntheticSorry || hasErr then
      restoreState s
      return none
    if promoteMVars then
      let ok ← foldArrMeta (← getMVarsNoDelayed e) true fun ok mv => do
        if !ok || (← isAssignedMV mv) then return ok
        match (← mv.getDecl).kind with
        | .syntheticOpaque => return false
        | .synthetic => mv.setKind .natural; return true
        | .natural => return true
      if !ok then restoreState s; return none
    return some e
  catch _ =>
    Core.setMessageLog initMsgs
    restoreState s
    return none

private def hasTermType (stx : TSyntax `term) (ty : Lean.Expr) : TermElabM Bool :=
  return (← elabTermTry? stx (some ty)).isSome

private def inferFunDom? (tStx : TSyntax `term) (synth : Bool := false) :
    TermElabM (Option Lean.Expr) := do
  let s ← saveState
  try
    let p ← Term.withoutErrToSorry do
      let e0 ← Term.elabTerm tStx none
      if synth then Term.synthesizeSyntheticMVarsNoPostponing
      instExpr e0
    let .forallE _ dom _ _ ← whnf (← inferType p) | do restoreState s; return none
    if synth && dom.hasExprMVar then restoreState s; return none
    return some dom
  catch _ =>
    restoreState s
    return none

/-- Resolve an optional projection syntax `(proj : α → Tup Val ts)` purely syntactically (zero
`exprToSyntax` round-tripping). Returns `(projSyntax, isIdentityTuple)`. -/
private def resolveStateProjStx (αTy ts : Lean.Expr) (projStx? : Option (TSyntax `term)) :
    TermElabM (TSyntax `term × Bool) := do
  let tupTy := mkTupValTy ts
  let tsW ← whnfR ts
  match projStx? with
  | none =>
    if tsW.isAppOfArity ``List.nil 1 then
      return (mkFun1Stx (mkIdent `_) (mkCIdent ``Unit.unit), false)
    if ← defEqNewDepth αTy tupTy then
      let xs := mkIdent `xs
      return (mkFun1Stx xs xs, true)
    failMsg m!"expected `(proj := ...)` for non-tuple state type `{αTy}`"
  | some pStx =>
    if ← hasTermType pStx (mkArrow αTy tupTy) then return (pStx, false)
    if let some valT ← singletonValTy? tsW then
      if ← hasTermType pStx (mkArrow αTy valT) then
        let st := mkIdent `st
        let body := Syntax.mkApp (mkCIdent ``Prod.mk)
          #[Syntax.mkApp pStx #[st], mkCIdent ``Unit.unit]
        return (mkFun1Stx st body, false)
    return (pStx, false)

private def etaExpandStructOrProdMVar (mv : MVarId) : Nat → MetaM Unit
  | 0 => pure ()
  | fuel + 1 => do
    if ← isAssignedMV mv then return
    let ty ← whnf (← instExpr (← mv.getType))
    let .const sName lvls := ty.getAppFn | return
    if sName == ``BitVec || sName == ``Fin || sName == ``UInt8 || sName == ``UInt16 ||
        sName == ``UInt32 || sName == ``UInt64 || sName == ``USize ||
        sName == ``Std.ExtHashMap || sName == ``Array || sName == ``ByteArray then
      return
    let env ← getEnv
    unless isStructure env sName && !isClass env sName do return
    let ctor := getStructureCtor env sName
    let some (.ctorInfo ctorVal) := env.find? ctor.name | return
    if ctorVal.numFields == 0 || ctorVal.numFields > 16 then return
    let ctorFn := mkAppN (mkConst ctor.name lvls) (ty.getAppArgs.take ctorVal.numParams)
    let rec collectFields : Nat → Lean.Expr → Array Lean.Expr → Array MVarId →
        MetaM (Option (Array Lean.Expr × Array MVarId))
      | 0, _, fArgs, subMVs => pure (some (fArgs, subMVs))
      | k + 1, curTy, fArgs, subMVs => do
        let .forallE n d b _ ← whnf curTy | return none
        let fv ← mkFreshExprMVar d .natural n
        collectFields k (b.instantiate1 fv) (fArgs.push fv) (subMVs.push fv.mvarId!)
    let some (fArgs, subMVs) ← collectFields ctorVal.numFields (← inferType ctorFn) #[] #[] | return
    if ← isDefEq (mkMVar mv) (mkAppN ctorFn fArgs) then
      eachArrMeta subMVs fun sm => etaExpandStructOrProdMVar sm fuel

private def collectAndConjuncts (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  match e with
  | .mdata _ b => collectAndConjuncts b acc
  | .app (.app fn a) b =>
    if fn.isConstOf ``And then collectAndConjuncts b (collectAndConjuncts a acc)
    else acc.push e
  | _ => acc.push e

private def matchSpatialAtomArgs (ta0 sa0 : Lean.Expr) : MetaM Bool := do
  let ta ← peelReducibleWsAtom ta0
  let sa ← peelReducibleWsAtom sa0
  let some tHead := ta.getAppFn.constName? | return false
  let some sHead := sa.getAppFn.constName? | return false
  if tHead != sHead then return false
  let tArgs := ta.getAppArgs; let sArgs := sa.getAppArgs
  if tArgs.size != sArgs.size then return false
  return (← findIdxMeta tArgs.size fun k => do
    return !(← defEqDefault tArgs[k]! sArgs[k]!)).isNone

private def probeSpatialAtomArgs (ta sa : Lean.Expr) : MetaM Bool := do
  let s ← Meta.saveState
  let ok ← matchSpatialAtomArgs ta sa
  s.restore
  return ok

private def tryCloseSpatialMVarBySepPerm (mTarget : Lean.Expr) (pmv : MVarId) : MetaM Unit :=
  withMVarCtx pmv do
    if ← isAssignedMV pmv then return
    let pTy0 ← instExpr (← pmv.getType)
    if pTy0.hasExprMVar then return
    let some (tPred, tm) ← FC.spatialView? pTy0.cleanupAnnotations | return
    unless ← isSameMemDefEq tm mTarget true do return
    let sc ← FC.mkSepCtx (← inferType tm)
    let _ ← foldArrMeta (localDeclsOf (← getLCtx)) false fun done d => do
      if done || d.isAuxDecl then return done
      let dTy := (← instExpr d.type).cleanupAnnotations
      let some (dPred, dm) ← FC.spatialView? dTy | return false
      unless ← isSameMemDefEq dm tm true do return false
      if let some eq? ← sc.provePermEq? dPred tPred then
        let pf ← mkExpectedTypeHint (← FC.castHeap d.toExpr eq? dm) pTy0
        assignMV pmv pf
        return true
      return false

private def unifySpatialAtomsOnMem (mTarget : Lean.Expr) (propMVars : Array MVarId) :
    MetaM Unit := do
  let srcAtoms := arrFold (← collectMemSpatialHyps mTarget true false) #[] (· ++ ·)
  if srcAtoms.isEmpty then return
  eachArrMeta propMVars fun pmv => do
    if ← isAssignedMV pmv then return
    let pTy := (← instExpr (← pmv.getType)).headBeta
    let hadMVar := pTy.hasExprMVar
    eachArrMeta (collectAndConjuncts pTy) fun c0 => do
      let some (tPred, tm) ← FC.spatialView? (← instExpr c0) | return
      unless ← isSameMemDefEq tm mTarget do return
      eachArrMeta (splitSepAtomsList (← unfoldMemPredOnce tPred)) fun ta0 => do
        let ta ← instExpr ta0
        unless ta.hasExprMVar do return
        let (hit?, ambig) ← foldArrMeta srcAtoms (none, false) fun (hit?, ambig) sa => do
          if ambig then return (hit?, true)
          if ← probeSpatialAtomArgs ta sa then
            return if hit?.isSome then (hit?, true) else (some sa, false)
          return (hit?, false)
        if !ambig then
          if let some sa := hit? then
            let s ← Meta.saveState
            unless ← matchSpatialAtomArgs ta sa do s.restore
    if hadMVar then
      tryCloseSpatialMVarBySepPerm mTarget pmv

private def fjumpPrepMeta (root : MVarId) (stStx? : Option (TSyntax `term)) :
    MetaM (Option (MVarId × Option Lean.Expr × Option LocalDecl)) := withMVarCtx root do
  let mut cur := root
  if let some (wpArgs, e) ← FC.C0Stepper.wpHead? cur then
    if e.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
      let lblE := FC.Head.reduceSmall (e.getArg! 4)
      let vsE := FC.Head.reduceSmall (mkApp2 (mkConst ``LeanQbe.T.vals) (e.getArg! 3) (e.getArg! 5))
      cur ← cur.replaceTargetDefEq (mkApp2 lblE vsE wpArgs[5]!)
  let curTy0 ← instExpr (← cur.getType)
  let candDecl? : Option LocalDecl ← do
    let .fvar jId := curTy0.getAppFn | pure none
    let cands ← foldArrMeta (localDeclsOf (← getLCtx)) #[] fun acc d => do
      let concl ← forallTelescopeReducing d.type fun _ c => pure c
      if (FC.Head.reduceSmall concl).consumeMData.getAppFn == .fvar jId then
        return acc.push d
      return acc
    match cands with | #[d] => pure (some d) | _ => pure none
  match stStx? with
  | none => return some (cur, none, candDecl?)
  | some stTerm =>
    let some d := candDecl? | return none
    let .forallE _ αTy _ _ ← whnf d.type | return none
    let stVal? ← Term.TermElabM.run' do
      match ← elabTermTry? stTerm (some αTy) true true with
      | some e => return some e
      | none => elabTermTry? stTerm (some αTy) false true
    let some stVal := stVal? | return none
    return some (cur, some (mkApp d.toExpr stVal), candDecl?)

private def finishJumpResolved (mvars : Array Lean.Expr) (init : Array MVarId) :
    MetaM (Option (List MVarId)) := do
  let out ← foldArrMeta mvars init fun acc mv => do
    return if ← isAssignedMV mv.mvarId! then acc else acc.push mv.mvarId!
  let ok ← foldArrMeta out true fun ok g => do
    if !ok then return false
    withMVarCtx g do
      let gTy ← instExpr (← g.getType)
      if !(← isProp gTy) then return false
      foldArrMeta (← getMVarsNoDelayed gTy) true fun ok2 rmv => do
        if !ok2 then return false
        return (← isAssignedMV rmv) || (← isProp (← rmv.getType))
  return if ok then some out.toList else none

private def fjumpCloseEq (curTy lhs rhs mArg basePf : Lean.Expr) (cur : MVarId)
    (mvars : Array Lean.Expr) : MetaM (Option (List MVarId)) := do
  let eqMv ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs rhs)
  let motive ← withLDD `x (← inferType lhs) fun x =>
    mkLambdaFVars #[x] (mkApp2 curTy.getAppFn x mArg)
  assignMV cur (← mkEqMP (← mkCongrArg motive (← mkEqSymm eqMv)) (mkAppN basePf mvars))
  let mut eqClosed := false
  let sEq ← Meta.saveState
  try
    let gsEq ← Term.TermElabM.run' <| Tactic.run eqMv.mvarId! <|
      FC.Head.evalTacticStr
        "first | rfl | decide | (dsimp only; simp only [Prod.mk.injEq, and_true]; \
         repeat' apply And.intro; all_goals ((try apply BitVec.eq_of_toNat_eq); \
         bv_omega)) | grind"
    if gsEq.isEmpty then eqClosed := true else sEq.restore
  catch _ => sEq.restore
  finishJumpResolved mvars (if eqClosed then #[] else #[eqMv.mvarId!])

private def fjumpFallbackMeta (cur : MVarId) (basePf : Lean.Expr) :
    MetaM (Option (List MVarId)) := withMVarCtx cur do
  let saved ← Meta.saveState
  try
    let curTy ← instExpr (← cur.getType)
    if curTy.getAppNumArgs == 2 then
      let (mvars, _, concl) ← forallMetaTelescopeReducing (← instExpr (← inferType basePf))
      let allMVs ← foldArrMeta (← getMVarsNoDelayed basePf) (arrMap mvars (·.mvarId!)) fun acc mv =>
        pure (if arrAny acc (· == mv) then acc else acc.push mv)
      eachArrMeta allMVs fun mv => do
        unless ← isAssignedMV mv do
          unless ← isProp (← instExpr (← mv.getType)) do etaExpandStructOrProdMVar mv 3
      let concl := (FC.Head.reduceSmall concl).consumeMData
      if concl.getAppNumArgs == 2 && concl.getAppFn == curTy.getAppFn then
        let mArg := curTy.getArg! 1
        if ← defEqDefault (concl.getArg! 1) mArg then
          let lhs := curTy.getArg! 0
          let defEqArgs ← do
            let sA ← Meta.saveState
            if ← defEqDefault (concl.getArg! 0) lhs then pure true
            else sA.restore; pure false
          let propMVs ← foldArrMeta allMVs #[] fun acc mv => do
            if !(← isAssignedMV mv) && (← isProp (← instExpr (← mv.getType))) then
              return acc.push mv
            return acc
          unifySpatialAtomsOnMem mArg propMVs
          let rhs ← instExpr (concl.getArg! 0)
          if defEqArgs then
            assignMV cur (mkAppN basePf mvars)
            if let some gs ← finishJumpResolved mvars #[] then return some gs
          else if !rhs.hasExprMVar then
            if let some gs ← fjumpCloseEq curTy lhs rhs mArg basePf cur mvars then return some gs
    saved.restore
  catch _ => saved.restore
  return none

private def dsimpJumpGoalList : List MVarId → Sym.SymM (List MVarId)
  | [] => pure []
  | g :: gs => do
    let g' ← withMVarCtxSym g do
      let t ← instExpr (← g.getType)
      let t' ← Sym.dsimp (← Sym.shareCommonWithoutChecks t) (methods := betaProjMatchMethods)
      if t' != t then g.replaceTargetDefEq t' else pure g
    return g' :: (← dsimpJumpGoalList gs)

private def fjumpCoreWithOpts (root : MVarId) (stStx? : Option (TSyntax `term)) :
    Sym.SymM (Option (List MVarId)) := do
  let some (cur, pf?, candDecl?) ← fjumpPrepMeta root stStx? | return none
  if let some gs ← FC.C0Stepper.applyJoinHypWith? cur pf? true then
    return some gs
  let some basePf := pf?.orElse (fun _ => candDecl?.map (·.toExpr)) | return none
  let some out ← fjumpFallbackMeta cur basePf | return none
  return some (← dsimpJumpGoalList out)

/-- If `m` is a leaf `wp Γ Q X (Expr.jump J args) ml` goal and `fjump` resolves all ghost state
uniquely, step `m` to its resulting pure VCs (possibly `[]`); otherwise keep `[m]`. -/
private def tryAutoFjumpLeaf (m : MVarId) : Sym.SymM (List MVarId) := withMVarCtxSym m do
  let some (_, e) ← FC.C0Stepper.wpHead? m | return [m]
  unless e.isAppOfArity ``LeanQbe.T.Expr.jump 6 do return [m]
  let saved ← Meta.saveState
  if let some gs ← fjumpCoreWithOpts m none then return gs
  saved.restore
  return [m]

private def refineRule (mGrp : MVarId) (ruleName : Name) (args : Array (TSyntax `term))
    (nHoles : Nat) : TermElabM (List MVarId) := do
  let hole : TSyntax `term := ⟨mkNode ``Lean.Parser.Term.syntheticHole
    #[mkAtom "?", mkNode ``Lean.Parser.Term.hole #[mkAtom "_"]]⟩
  Tactic.run mGrp (refineCore (Syntax.mkApp (mkCIdent ruleName)
    (args ++ Array.replicate nHoles hole)) `refine (allowNaturalHoles := false))

private def refineRule2 (mGrp : MVarId) (ruleName : Name) (args : Array (TSyntax `term))
    (tag : String) : TermElabM (MVarId × MVarId) := do
  match ← refineRule mGrp ruleName args 2 with
  | [g1, g2] => return (g1, g2)
  | gs => failStr s!"{tag}: unexpected subgoal count ({gs.length})"

private def refineRule3 (mGrp : MVarId) (ruleName : Name) (args : Array (TSyntax `term))
    (tag : String) : TermElabM (MVarId × MVarId × MVarId) := do
  match ← refineRule mGrp ruleName args 3 with
  | [g1, g2, g3] => return (g1, g2, g3)
  | gs => failStr s!"{tag}: unexpected subgoal count ({gs.length})"

private inductive JoinPost where
  | introRaw (n : Nat)
  | body (n : Nat) (dsimp : Bool := false) (subst? : Option (Nat × Nat) := none)
      (destruct? : Option (Lean.Expr × Array Name × Nat) := none)
  | stateBranch (pre : List Name) (stName : Name) (isId : Bool)
      (ts : Lean.Expr) (names : Array Name) (postN invIdx : Nat)
  | joinPair (gE : MVarId) (bodyN : Nat) (autoJump : Bool)
      (dsimp : Bool := autoJump) (peelEntry : Bool := autoJump)
      (subst? : Option (Nat × Nat) := none)
      (destruct? : Option (Lean.Expr × Array Name × Nat) := none)

private def finishBodyGoal (parent : LocalContext) (gB : MVarId) (bodyN : Nat)
    (dsimp : Bool) (subst? : Option (Nat × Nat))
    (destruct? : Option (Lean.Expr × Array Name × Nat)) : Sym.SymM MVarId := do
  let (fvs, g1) ← match destruct? with
    | some (ts, names, postN) =>
      let (fvs1, g0) ← gB.introN 2
      (← destructTupFVar g0 fvs1[1]! ts names).introN postN
    | none => gB.introN bodyN
  let g2 ← if dsimp then dsimpNewDecls g1 parent else pure g1
  let g3 ← match subst? with
    | some (i, j) => autoSubstNewMem g2 parent fvs[i]! fvs[j]!
    | none => pure g2
  dsimpGoalWpExpr g3

private def introNameList (g : MVarId) : List Name → MetaM MVarId
  | [] => pure g
  | nm :: nms => do introNameList (← g.intro nm).2 nms

private def applyJoinPost (parent : LocalContext) :
    List (MVarId × JoinPost) → Sym.SymM (List MVarId)
  | [] => pure []
  | (g, step) :: rest => do
    let hd ← match step with
      | .introRaw n => pure [(← g.introN n).2]
      | .body n dsimp subst? destruct? =>
        pure [← finishBodyGoal parent g n dsimp subst? destruct?]
      | .stateBranch pre stName isId ts names postN invIdx =>
        let cur ← introNameList g pre
        let (stFv, cur1) ← cur.intro stName
        let cur2 ← if isId then destructTupFVar cur1 stFv ts names else pure cur1
        let (fvs, cur3) ← cur2.introN postN
        let cur4 ← autoSubstNewMem (← dsimpNewDecls cur3 parent) parent fvs[0]! fvs[invIdx]!
        pure [← dsimpGoalWpExpr cur4]
      | .joinPair gE bodyN autoJump dsimp peelEntry subst? destruct? =>
        let gB' ← finishBodyGoal parent g bodyN dsimp subst? destruct?
        let gE' ← if peelEntry then introAndPeel gE 2 else pure (← gE.introN 2).2
        if autoJump then pure ((← tryAutoFjumpLeaf gB') ++ (← tryAutoFjumpLeaf gE'))
        else pure [gB', gE']
    return hd ++ (← applyJoinPost parent rest)

private def splitSepAtomsReducibleGo (e0 : Lean.Expr) (acc : Array Lean.Expr) :
    Nat → MetaM (Array Lean.Expr)
  | 0 => pure (acc.push e0)
  | fuel + 1 => do
    let e := e0.consumeMData.headBeta
    if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
      let acc1 ← splitSepAtomsReducibleGo e.appFn!.appArg! acc fuel
      splitSepAtomsReducibleGo e.appArg! acc1 fuel
    else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then
      return acc
    else
      let eW := (← whnfR e).consumeMData.headBeta
      if eW.getAppFn.isConstOf ``Std.ExtHashMap.sep && eW.getAppNumArgs ≥ 2 then
        let acc1 ← splitSepAtomsReducibleGo eW.appFn!.appArg! acc fuel
        splitSepAtomsReducibleGo eW.appArg! acc1 fuel
      else if eW.getAppFn.isConstOf ``Std.ExtHashMap.emp then
        return acc
      else return acc.push e

private def splitSepAtomsReducible (e0 : Lean.Expr) : MetaM (Array Lean.Expr) :=
  splitSepAtomsReducibleGo e0 #[] 512

/-- Walk through `Exists`, `And`, `let`, `Prod.casesOn`, `PUnit.casesOn`, and single-branch
matchers to find (`frame? = none`) or frame-inject (`frame? = some fExpr`) the unique positive
spatial leaf `P ml` on `mlId`. -/
private def visitMemSpatialLeaf (mlId : FVarId) (frame? : Option Lean.Expr)
    (boundFVars : Array FVarId) (e0 : Lean.Expr) :
    Nat → MetaM (Option (Lean.Expr × Array FVarId))
  | 0 => pure none
  | fuel + 1 => do
    let e := e0.consumeMData.headBeta
    unless e.containsFVar mlId do return none
    let wrapSingleAlt (args : Array Lean.Expr) (altIdx kParams : Nat) :
        MetaM (Option (Lean.Expr × Array FVarId)) := do
      withLamBounded args[altIdx]! kParams fun xs body => do
        let some (r, bnd) ← visitMemSpatialLeaf mlId frame?
          (boundFVars ++ arrMap xs (·.fvarId!)) body fuel | return none
        if frame?.isNone then return some (r, bnd)
        let alt' ← mkLambdaFVars xs r
        return some (mkAppN e.getAppFn (args.set! altIdx alt'), bnd)
    match e with
    | .letE n t v b nondep =>
      if t.containsFVar mlId || v.containsFVar mlId then return none
      withLetDecl n t v (nondep := nondep) fun x => do
        let some (r, bnd) ← visitMemSpatialLeaf mlId frame?
          (boundFVars.push x.fvarId!) (b.instantiate1 x) fuel | return none
        if frame?.isNone then return some (r, bnd)
        return some (← mkLetFVars #[x] r (usedLetOnly := false), bnd)
    | _ =>
      if e.isAppOfArity ``Exists 2 then
        let α := e.getArg! 0
        if α.containsFVar mlId then return none
        let p := e.getArg! 1
        let step (x body : Lean.Expr) : MetaM (Option (Lean.Expr × Array FVarId)) := do
          let some (r, bnd) ← visitMemSpatialLeaf mlId frame?
            (boundFVars.push x.fvarId!) body fuel | return none
          if frame?.isNone then return some (r, bnd)
          return some (mkAppN e.getAppFn #[α, ← mkLambdaFVars #[x] r], bnd)
        match p.consumeMData with
        | .lam n d b bi => withLD n bi d fun x => step x (b.instantiate1 x)
        | _ => withLDD `w α fun x => step x (mkApp p x).headBeta
      else if e.isAppOfArity ``And 2 then
        let a := e.getArg! 0; let b := e.getArg! 1
        match a.containsFVar mlId, b.containsFVar mlId with
        | true, false =>
          let some (r, bnd) ← visitMemSpatialLeaf mlId frame? boundFVars a fuel | return none
          return some (if frame?.isNone then r else mkApp2 (mkConst ``And) r b, bnd)
        | false, true =>
          let some (r, bnd) ← visitMemSpatialLeaf mlId frame? boundFVars b fuel | return none
          return some (if frame?.isNone then r else mkApp2 (mkConst ``And) a r, bnd)
        | _, _ => return none
      else if e.isAppOfArity ``Prod.casesOn 5 then
        let args := e.getAppArgs
        if frame?.isNone && (args[0]!.containsFVar mlId || args[1]!.containsFVar mlId ||
            args[2]!.containsFVar mlId || args[3]!.containsFVar mlId) then return none
        wrapSingleAlt args 4 2
      else if e.isAppOfArity ``PUnit.casesOn 3 then
        let args := e.getAppArgs
        if frame?.isNone && (args[0]!.containsFVar mlId || args[1]!.containsFVar mlId) then
          return none
        let some (r, bnd) ← visitMemSpatialLeaf mlId frame? boundFVars args[2]! fuel | return none
        return some (if frame?.isNone then r else mkAppN e.getAppFn (args.set! 2 r), bnd)
      else if let some (altIdx, kParams, motive, discrs) :=
          matchSingleAltMatcher? (← getEnv) e then
        if frame?.isNone && (motive.containsFVar mlId ||
            arrAny discrs (·.containsFVar mlId)) then return none
        wrapSingleAlt e.getAppArgs altIdx kParams
      else if e.isApp && !e.isAppOfArity ``Eq 3 && !e.isForall && !e.isLambda then
        if e.appArg!.consumeMData == .fvar mlId && !e.appFn!.containsFVar mlId then
          match frame? with
          | none => return some (e.appFn!, boundFVars)
          | some fExpr =>
            let sepPred ← mkAppM ``Std.ExtHashMap.sep #[e.appFn!, fExpr]
            return some (mkApp sepPred (.fvar mlId), boundFVars)
        return none
      else return none

private def injectFrameIntoMemBody (mlId : FVarId) (frameExpr body : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  return (← visitMemSpatialLeaf mlId (some frameExpr) #[] body 128).map (·.1)

private def matchAllInvAtomsAgainstCtx (boundFVars : Array FVarId)
    (invAtoms ctxAtoms : Array Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  if invAtoms.isEmpty || ctxAtoms.size ≤ invAtoms.size then return none
  let (used, ok) ← foldArrMeta invAtoms (Array.replicate ctxAtoms.size false, true)
    fun (used, ok) ia => do
      if !ok then return (used, false)
      match ← findIdxMeta ctxAtoms.size fun i => do
        if used[i]! then return false
        sepAtomMatchesCore boundFVars true ia ctxAtoms[i]! with
      | some i => return (used.set! i true, true)
      | none => return (used, false)
  if !ok then return none
  let rem := filterUnused ctxAtoms used
  return if rem.isEmpty then none else some rem

@[noinline, nospecialize] private def withInvSpatialLeaf {α : Type} (mGrp : MVarId)
    (invLam : Lean.Expr) (nBinds : Nat)
    (k : Array Lean.Expr → Lean.Expr → FVarId → Array Lean.Expr → Array FVarId → MetaM (Option α)) :
    MetaM (Option α) :=
  withMVarCtx mGrp do
    withLamBounded invLam nBinds fun xs body => do
      if xs.size != nBinds then return none
      let mlId := xs.back!.fvarId!
      let initBound := arrMap xs (·.fvarId!)
      let some (pInv, allBound) ← visitMemSpatialLeaf mlId none initBound body 128 | return none
      let invAtoms ← splitSepAtomsReducible (← unfoldMemPredOnce pInv)
      if invAtoms.isEmpty then return none
      k xs body mlId invAtoms allBound

private def etaNormalizeInvLam (mGrp : MVarId) (invExpr : Lean.Expr) (hasStateArg : Bool) :
    MetaM Lean.Expr := withMVarCtx mGrp do
  let ty ← inferType invExpr
  if hasStateArg then
    match invExpr.consumeMData with
    | .lam _ _ (.lam _ _ _ _) _ => pure invExpr
    | _ =>
      let .forallE n1 d1 b1 bi1 ← whnf ty | return invExpr
      withLD n1 bi1 d1 fun x1 => do
        let .forallE n2 d2 _ bi2 ← whnf (b1.instantiate1 x1) | return invExpr
        withLD n2 bi2 d2 fun x2 => mkLambdaFVars #[x1, x2] (mkApp2 invExpr x1 x2).headBeta
  else
    match invExpr.consumeMData with
    | .lam _ _ _ _ => pure invExpr
    | _ =>
      let .forallE n1 d1 _ bi1 ← whnf ty | return invExpr
      withLD n1 bi1 d1 fun x1 => mkLambdaFVars #[x1] (mkApp invExpr x1).headBeta

private def tryBuildFramedLam (xs : Array Lean.Expr) (body : Lean.Expr) (mlId : FVarId)
    (allBound : Array FVarId) (rem : Array Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fExpr ← mkSepTreeM rem
  if exprHasAnyBound allBound fExpr then return none
  let some body' ← injectFrameIntoMemBody mlId fExpr body | return none
  return some (← mkLambdaFVars xs body')

private def autoFrameInferMeta (mGrp : MVarId) (mExpr invLam invExpr : Lean.Expr)
    (nBinds : Nat) : MetaM (MVarId × Lean.Expr) := do
  let probe? ← withInvSpatialLeaf mGrp invLam nBinds fun xs body mlId invAtoms allBound => do
    let ctxHyps ← foldArrMeta (localDeclsOf (← getLCtx)) (#[] : Array (FVarId × Array Lean.Expr))
      fun acc d => do
        if d.isAuxDecl then return acc
        let dTy ← instExpr d.type
        if dTy.isAppOf ``LeanQbe.T.FC.contains then return acc
        let some (dPred, dMem) ← FC.spatialView? dTy | return acc
        unless ← isSameMemDefEq dMem mExpr true do return acc
        return acc.push (d.fvarId, ← splitSepAtomsReducible dPred)
    let bestRem? ← foldArrMeta ctxHyps (none : Option (Array Lean.Expr))
      fun best (_, ctxAtoms) => do
      if let some rem ← matchAllInvAtomsAgainstCtx allBound invAtoms ctxAtoms then
        if best.isNone || rem.size > best.get!.size then return some rem
      return best
    if let some rem := bestRem? then
      if let some framed ← tryBuildFramedLam xs body mlId allBound rem then
        return some (Sum.inl framed)
    match ctxHyps[0]? with
    | some (fid, _) => return some (Sum.inr fid)
    | none => return none
  match probe? with
  | some (.inl invFramed) => return (mGrp, invFramed)
  | some (.inr fid) =>
    let focusRes? ← withInvSpatialLeaf mGrp invLam nBinds fun _ _ _ invAtoms allBound => do
      (← FC.focusWsForInvHookRef.get) mGrp fid invAtoms allBound
    let some (mGrp', newFid) := focusRes? | return (mGrp, invExpr)
    let framed? ← withInvSpatialLeaf mGrp' invLam nBinds fun xs body mlId invAtoms allBound => do
      let some dNew := (← getLCtx).find? newFid | return none
      let some (dPred, _) ← FC.spatialView? (← instExpr dNew.type) | return none
      let ctxAtoms ← splitSepAtomsReducible dPred
      let some rem ← matchAllInvAtomsAgainstCtx allBound invAtoms ctxAtoms | return none
      tryBuildFramedLam xs body mlId allBound rem
    return match framed? with
      | some invFramed => (mGrp', invFramed)
      | none => (mGrp, invExpr)
  | none => return (mGrp, invExpr)

/-- Automatically infer and inject untouched spatial clauses (including untouched `Ws.At` /
`Ws.Rest` slots) from the active heap hypothesis on `mExpr` into `invExpr`. -/
private def autoFrameMemPred (mGrp : MVarId) (mExpr invExpr : Lean.Expr)
    (hasStateArg : Bool) (explicitFrame? : Option (TSyntax `term)) :
    TermElabM (MVarId × Lean.Expr) := do
  let nBinds := if hasStateArg then 2 else 1
  let invLam ← etaNormalizeInvLam mGrp invExpr hasStateArg
  if let some fStx := explicitFrame? then
    let fExpr ← withMVarCtxTerm mGrp (elabNoPostpone fStx (some memPredTy))
    if fExpr.consumeMData.getAppFn.isConstOf ``Std.ExtHashMap.emp then
      return (mGrp, invExpr)
    let framed? ← withMVarCtx mGrp do
      withLamBounded invLam nBinds fun xs body => do
        if xs.size != nBinds then return none
        let some body' ← injectFrameIntoMemBody xs.back!.fvarId! fExpr body | return none
        return some (← mkLambdaFVars xs body')
    return (mGrp, framed?.getD invExpr)
  autoFrameInferMeta mGrp mExpr invLam invExpr nBinds

private def applyRuleExpr2 (mGrp : MVarId) (ruleName : Name) (args : Array Lean.Expr)
    (tag : String) : MetaM (MVarId × MVarId) := withMVarCtx mGrp do
  let some info := (← getEnv).find? ruleName
    | failStr s!"{tag}: unknown rule `{ruleName}`"
  let us ← mkFreshLevelMVarsFor info
  let ty := info.type.instantiateLevelParams info.levelParams us
  let (mvs, bis, concl) ← forallMetaTelescope ty
  let tgt ← instExpr (← mGrp.getType)
  unless ← defEqDefault concl tgt do
    failStr s!"{tag}: goal does not match `{ruleName}` conclusion"
  let rec matchArgs (i argIdx : Nat) (premMVs : Array MVarId) : Nat → MetaM (Array MVarId)
    | 0 => pure premMVs
    | rem + 1 => do
      if h : i < mvs.size then
        if bis[i]!.isExplicit then
          if argIdx < args.size then
            unless ← defEqDefault mvs[i] args[argIdx]! do
              failStr s!"{tag}: argument {argIdx} type mismatch"
            matchArgs (i + 1) (argIdx + 1) premMVs rem
          else matchArgs (i + 1) argIdx (premMVs.push mvs[i].mvarId!) rem
        else matchArgs (i + 1) argIdx premMVs rem
      else pure premMVs
  let premMVs ← matchArgs 0 0 #[] mvs.size
  assignMV mGrp (← instExpr (mkAppN (mkConst ruleName us) mvs))
  let gs ← foldArrMeta premMVs #[] fun acc g => do
    return if ← isAssignedMV g then acc else acc.push g
  match gs.toList with
  | [g1, g2] => return (g1, g2)
  | gs => failStr s!"{tag}: unexpected subgoal count ({gs.length})"

private def floopInvPlan (mGrp : MVarId) (mExpr : Lean.Expr) (grpE : Lean.Expr)
    (invStx muStx : TSyntax `term) (frameStx? : Option (TSyntax `term)) :
    TermElabM (List (MVarId × JoinPost)) := do
  let some ts ← extractGroupSingleSigTs? grpE
    | failStr "floop_inv: expected 1-block `Expr.group (sig := [ts])`"
  let tupTy := mkTupValTy ts
  let inv2Ty := mkArrow tupTy memPredTy
  let hasInv2 ← hasTermType invStx inv2Ty
  let isSame ← if hasInv2 then pure false else hasTermType invStx (mkArrow tupTy propTy)
  let mu1Ty := mkArrow tupTy (mkConst ``Nat)
  let hasMu1 ← hasTermType muStx mu1Ty
  let rule :=
    if isSame then if hasMu1 then ``wp_loop_inv_same else ``wp_loop_inv_same2
    else if hasMu1 then ``wp_loop_inv_mu else ``wp_loop_inv
  if isSame then
    let (gE, gB) ← refineRule2 mGrp rule #[invStx, muStx] "floop_inv"
    return [(gE, .body 2), (gB, .body 0 true none
      (some (ts, extractFirstBinderTupleNames invStx, 2)))]
  let invE ← elabNoPostpone invStx (some inv2Ty)
  let (mGrp1, invFramed) ← autoFrameMemPred mGrp mExpr invE true frameStx?
  let (gE, gB) ←
    if invFramed == invE && mGrp1 == mGrp then
      refineRule2 mGrp rule #[invStx, muStx] "floop_inv"
    else
      withMVarCtxTerm mGrp1 do
        let muTy := if hasMu1 then mu1Ty else mkArrow tupTy (mkArrow mkMem64Ty (mkConst ``Nat))
        let muE ← elabNoPostpone muStx (some muTy)
        applyRuleExpr2 mGrp1 rule #[invFramed, muE] "floop_inv"
  return [(gE, .body 2), (gB, .body 0 true (some (0, 1))
    (some (ts, extractFirstBinderTupleNames invStx, 3)))]

private def fwhilePurePlan (mGrp : MVarId) (grpE : Lean.Expr)
    (projStx? : Option (TSyntax `term)) (muStx invStx : TSyntax `term) :
    TermElabM (List (MVarId × JoinPost)) := do
  let ts? ← extractGroupSingleSigTs? grpE
  let (projStx, αTy) ← match projStx? with
    | some pStx =>
      let some αTy ← inferFunDom? pStx | failStr "fwhile: bad `proj`"
      match ts? with
      | some ts =>
        let s ← saveState
        try pure ((← resolveStateProjStx αTy ts (some pStx)).1, αTy)
        catch _ => restoreState s; pure (pStx, αTy)
      | none => pure (pStx, αTy)
    | none =>
      let some ts := ts? | failStr "fwhile: expected `(proj := ...)`"
      let some αTy ← inferFunDom? muStx | failStr "fwhile: cannot infer state"
      pure ((← resolveStateProjStx αTy ts none).1, αTy)
  let inv ← Term.elabTerm invStx (some (mkArrow αTy (← mkFreshTypeMVar)))
  let isMem ← match ← fnRetWhnf? (← inferType inv) with
    | some (_, ret) => pure (!ret.isProp)
    | none => pure true
  let rule := if isMem then ``LeanQbe.T.wp_while_record_mem else ``LeanQbe.T.wp_while_record_pure
  let (gE, gB) ← refineRule2 mGrp rule #[projStx, muStx, invStx] "fwhile"
  return [(gE, .body 2),
    if isMem then (gB, .body 5 true (some (2, 3)) none) else (gB, .body 4)]

private def fwhilePlan (g : Meta.Grind.Goal) (mGrp : MVarId) (wpArgs : Array Lean.Expr)
    (grpE : Lean.Expr) (projStx? : Option (TSyntax `term)) (muStx invStx : TSyntax `term)
    (memStx? rStx? : Option (TSyntax `term)) : GrindTacticM (List (MVarId × JoinPost)) := do
  match memStx? with
  | some ms =>
    let some projStx := projStx?
      | failStr "fwhile: `(proj := ...)` is required with `(mem := ...)`"
    let rs ← resolveRStx g mGrp wpArgs[5]! projStx ms rStx?
    let (gE, gB) ←
      refineRule2 mGrp ``LeanQbe.T.wp_while_record #[projStx, muStx, invStx, ms, rs] "fwhile"
    return [(gE, .introRaw 2), (gB, .body 6)]
  | none => fwhilePurePlan mGrp grpE projStx? muStx invStx

private def fwhileBreakPlan (g : Meta.Grind.Goal) (mGrp : MVarId) (wpArgs : Array Lean.Expr)
    (pbStx biStx bmStx plStx muStx invStx : TSyntax `term)
    (lpMemStx? rStx? : Option (TSyntax `term)) : GrindTacticM (List (MVarId × JoinPost)) := do
  let rs ← resolveRStx g mGrp wpArgs[5]! pbStx bmStx rStx?
  let (gA, gB, gE) ← refineRule3 mGrp ``LeanQbe.T.wp_while_record_break
    #[pbStx, biStx, bmStx, plStx, muStx, invStx, lpMemStx?.getD bmStx, rs] "fwhile_break"
  return [(gA, .body 5), (gB, .body 8), (gE, .introRaw 4)]

private def liftPurePredStx (mStx stx : TSyntax `term) : MetaM (TSyntax `term) := do
  let st := mkIdent (← mkFreshUserName `st)
  let ml := mkIdent (← mkFreshUserName `ml)
  let eqStx := Syntax.mkApp (mkCIdent ``Eq) #[ml, mStx]
  let body := Syntax.mkApp (mkCIdent ``And) #[eqStx, Syntax.mkApp stx #[st]]
  return mkFun1Stx st (mkFun1Stx ml body)

/-- Elaborate a state-indexed memory predicate `Inv : γ → Mem 64 → Prop` (or lift pure
`Inv₀ : γ → Prop` syntactically to `fun s ml => ml = m ∧ Inv₀ s`). -/
private def resolveStateMemPredStx (stx : TSyntax `term) (expectedStateTy? : Option Lean.Expr)
    (mStx : TSyntax `term) : TermElabM (Lean.Expr × TSyntax `term) := do
  if let some γTy := expectedStateTy? then
    if ← hasTermType stx (mkArrow γTy memPredTy) then return (γTy, stx)
    if ← hasTermType stx (mkArrow γTy propTy) then return (γTy, ← liftPurePredStx mStx stx)
  let e ← Term.withoutErrToSorry (elabNoPostpone stx none)
  let eTy ← inferType e
  let some (γTy, ret) ← fnRetWhnf? eTy
    | failMsg m!"expected state predicate `α → Mem 64 → Prop` (or `α → Prop`), got `{eTy}`"
  if ret.isProp then return (γTy, ← liftPurePredStx mStx stx)
  return (γTy, stx)

private def fwhileBrkStatePlan (mGrp : MVarId) (wpArgs : Array Lean.Expr) (grpE : Lean.Expr)
    (pbStx? : Option (TSyntax `term)) (ibStx : TSyntax `term)
    (plStx? : Option (TSyntax `term)) (muStx ilStx : TSyntax `term) :
    TermElabM (List (MVarId × JoinPost)) := do
  let some (brkTs, lpTs) ← extractNestedBreakSigTs? grpE
    | failStr "fwhile_brk_state: expected nested break/loop `Expr.group`s"
  let bstIdent := (extractFirstLambdaBinderIdent? ibStx).orElse
    (fun _ => pbStx?.bind extractFirstLambdaBinderIdent?) |>.getD `bst
  let stIdent := (extractFirstLambdaBinderIdent? ilStx).orElse
    (fun _ => plStx?.bind extractFirstLambdaBinderIdent?) |>.getD `st
  let mStx ← Term.exprToSyntax wpArgs[5]!
  let βHint? ← match pbStx? with
    | some pb => inferFunDom? pb true
    | none => pure (if (← whnfR brkTs).isAppOfArity ``List.nil 1 then none
        else some (mkTupValTy brkTs))
  let (βTy, ibRes) ← resolveStateMemPredStx ibStx βHint? mStx
  let (pbRes, bIsId) ← resolveStateProjStx βTy brkTs pbStx?
  let (αTy, ilRes) ← resolveStateMemPredStx ilStx (← inferFunDom? (plStx?.getD muStx) true) mStx
  let (plRes, lIsId) ← resolveStateProjStx αTy lpTs plStx?
  let (gA, gB, gE) ← refineRule3 mGrp ``wp_while_break_state
    #[pbRes, ibRes, plRes, muStx, ilRes] "fwhile_brk_state"
  return [(gA, .stateBranch [`B] bstIdent bIsId brkTs (extractFirstBinderTupleNames ibStx) 2 1),
    (gB, .stateBranch [`B, `L] stIdent lIsId lpTs (extractFirstBinderTupleNames ilStx) 4 3),
    (gE, .body 4)]

private inductive FjoinKind where
  | group | ite | same | zero | zeroSame | pair | seq | state

private structure FjoinOpts where
  kind : FjoinKind := .group
  autoJump : Bool := false
  named : Bool := false

private def refineOrAutoFrame2 (mGrp : MVarId) (mExpr pE : Lean.Expr) (hasState : Bool)
    (rule : Name) (pStx : TSyntax `term) (tag : String) : TermElabM (MVarId × MVarId) := do
  let (mGrp1, pFramed) ← autoFrameMemPred mGrp mExpr pE hasState none
  if pFramed != pE || mGrp1 != mGrp then applyRuleExpr2 mGrp1 rule #[pFramed] tag
  else refineRule2 mGrp rule #[pStx] tag

private def fjoinGroupPlan (mGrp : MVarId) (mExpr : Lean.Expr) (grpE : Lean.Expr)
    (pStx : TSyntax `term) (autoJump : Bool) :
    TermElabM (List (MVarId × JoinPost)) := do
  let names := extractFirstBinderTupleNames pStx
  let ts? ← extractGroupSingleSigTs? grpE
  let (gB, gE) ← match ts? with
    | some ts =>
      if let some pE ← elabTermTry? pStx (some (mkArrow (mkTupValTy ts) memPredTy)) then
        refineOrAutoFrame2 mGrp mExpr pE true ``LeanQbe.T.wp_join_group pStx "fjoin"
      else refineRule2 mGrp ``LeanQbe.T.wp_join_group #[pStx] "fjoin"
    | none => refineRule2 mGrp ``LeanQbe.T.wp_join_group #[pStx] "fjoin"
  let useTs := if autoJump || !names.isEmpty then ts? else none
  if !autoJump && names.isEmpty then return [(gB, .joinPair gE 4 false false true)]
  let subst? := if autoJump then some (if useTs.isSome then (0, 1) else (2, 3)) else none
  return [(gB, .joinPair gE 4 autoJump true true subst? (useTs.map (·, names, 2)))]

private def fjoinZeroPlan (mGrp : MVarId) (mExpr : Lean.Expr) (pStx : TSyntax `term)
    (autoJump : Bool) : TermElabM (List (MVarId × JoinPost)) := do
  if let some pE ← elabTermTry? pStx (some memPredTy) then
    let (gB, gE) ← refineOrAutoFrame2 mGrp mExpr pE false ``wp_join0 pStx "fjoin0"
    return [(gB, .joinPair gE 3 autoJump autoJump autoJump
      (if autoJump then some (1, 2) else none))]
  let pTy ← whnf (← inferType (← instExpr (← Term.elabTerm pStx none)))
  let some (αTy, ret) ← fnRetWhnf? pTy
    | failMsg m!"fjoin0: invalid predicate type{indentExpr pTy}"
  if ret.isProp then
    let unitProj ← withLDD `st αTy fun st => mkLambdaFVars #[st] (mkConst ``Unit.unit)
    let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_state_pure
      #[← Term.exprToSyntax unitProj, pStx] "fjoin0"
    return [(gB, .joinPair gE 3 autoJump false true)]
  let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_state0 #[pStx] "fjoin0"
  return [(gB, .joinPair gE 4 autoJump autoJump autoJump
    (if autoJump then some (2, 3) else none))]

private def fjoinSamePlan (mGrp : MVarId) (mExpr : Lean.Expr) (grpE : Lean.Expr)
    (pStx? : Option (TSyntax `term)) (forceZero : Bool) :
    TermElabM (List (MVarId × JoinPost)) := do
  let tag := if forceZero then "fjoin0_same" else "fjoin_same"
  let (ts?, isZero) ← if forceZero then pure (none, true) else do
    let some ts ← extractGroupSingleSigTs? grpE
      | failStr "fjoin_same: expected 1-block `Expr.group (sig := [ts])`"
    let tsW ← whnfR ts
    pure (some (ts, tsW), tsW.isAppOfArity ``List.nil 1)
  match pStx? with
  | none =>
    if isZero then
      let (gB, gE) ← refineRule2 mGrp ``wp_join0_same_unit #[] tag
      return [(gB, .joinPair gE 1 true false)]
    let some (ts, _) := ts? | failStr s!"{tag}: missing signature"
    let (gB, gE) ← refineRule2 mGrp ``wp_join_same_uncond #[] tag
    return [(gB, .joinPair gE 0 true false true none (some (ts, #[], 0)))]
  | some pStx =>
    let memTy := match ts? with
      | some (ts, _) => mkArrow (mkTupValTy ts) memPredTy
      | none => memPredTy
    if !(← hasTermType pStx memTy) then
      if isZero && (← hasTermType pStx propTy) then
        let (gB, gE) ← refineRule2 mGrp ``wp_join0_same #[pStx] tag
        return [(gB, .joinPair gE 2 true)]
      if let some (ts, tsW) := ts? then
        let pPureStx? ← if ← hasTermType pStx (mkArrow (mkTupValTy ts) propTy) then pure (some pStx)
          else match ← singletonValTy? tsW with
            | some valT =>
              if ← hasTermType pStx (mkArrow valT propTy) then
                let xs := mkIdent `xs
                let body := Syntax.mkApp pStx #[Syntax.mkApp (mkCIdent ``Prod.fst) #[xs]]
                pure (some (mkFun1Stx xs body))
              else pure none
            | none => pure none
        if let some pS := pPureStx? then
          let names0 := extractFirstBinderTupleNames pStx
          let names := if names0.isEmpty then
              (extractFirstLambdaBinderIdent? pStx).elim #[] (#[·])
            else names0
          let (gB, gE) ← refineRule2 mGrp ``wp_join_same #[pS] tag
          return [(gB, .joinPair gE 0 true true true none (some (ts, names, 1)))]
    if forceZero then fjoinZeroPlan mGrp mExpr pStx true
    else fjoinGroupPlan mGrp mExpr grpE pStx true

private def fjoinStatePlan (mGrp : MVarId) (grpE : Lean.Expr) (projStx invStx : TSyntax `term)
    (autoJump : Bool) : TermElabM (List (MVarId × JoinPost)) := do
  let ts? ← extractGroupSingleSigTs? grpE
  let some αTy ← inferFunDom? projStx | failStr "fjoin_state: bad `proj`"
  let projRes ← match ts? with
    | some ts => pure (← resolveStateProjStx αTy ts (some projStx)).1
    | none => pure projStx
  let isPure ← if ← hasTermType invStx (mkArrow αTy memPredTy) then pure false
    else hasTermType invStx (mkArrow αTy propTy)
  if isPure then
    let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_state_pure #[projRes, invStx] "fjoin_state"
    return [(gB, .joinPair gE 3 autoJump true true)]
  let (gB, gE) ← refineRule2 mGrp ``LeanQbe.T.wp_join_state #[projRes, invStx] "fjoin_state"
  return [(gB, .joinPair gE 4 autoJump autoJump autoJump (if autoJump then some (2, 3) else none))]

private def fjoinOptsPlan (mGrp : MVarId) (mExpr : Lean.Expr) (grpE : Lean.Expr)
    (opts : FjoinOpts) (p1? p2? : Option (TSyntax `term)) :
    TermElabM (List (MVarId × JoinPost)) :=
  let triple (rule : Name) (args : Array (TSyntax `term)) (tag : String) (p1 p2 p3 : JoinPost) := do
    let (g1, g2, g3) ← refineRule3 mGrp rule args tag
    return [(g1, p1), (g2, p2), (g3, p3)]
  let req (o : Option (TSyntax `term)) : TermElabM (TSyntax `term) :=
    match o with | some s => pure s | none => failStr "fjoin: missing predicate argument"
  match opts.kind with
  | .group => do fjoinGroupPlan mGrp mExpr grpE (← req p1?) opts.autoJump
  | .ite => do
    triple ``LeanQbe.T.wp_join_ite #[← req p1?] "fjoin" (.body 4) (.introRaw 3) (.introRaw 3)
  | .same => fjoinSamePlan mGrp mExpr grpE p1? false
  | .zero => do fjoinZeroPlan mGrp mExpr (← req p1?) opts.autoJump
  | .zeroSame => fjoinSamePlan mGrp mExpr grpE p1? true
  | .pair => do
    triple ``LeanQbe.T.wp_join2 #[← req p1?, ← req p2?] "fjoin2"
      (.body 5) (.body 5) (.introRaw 4)
  | .seq => do
    triple ``LeanQbe.T.wp_join_seq #[← req p1?, ← req p2?] "fjoin_seq"
      (.body 6) (.body 6) (.introRaw 2)
  | .state => do fjoinStatePlan mGrp grpE (← req p1?) (← req p2?) opts.autoJump

private def optNamedTerm? (opt : Syntax) : Option (TSyntax `term) :=
  if opt.isNone || opt.getNumArgs < 4 then none else some ⟨opt[3]⟩

private inductive LoopTacSpec where
  | floop (invIdx muIdx : Nat) (frameIdx? : Option Nat) (nArgs : Nat)
  | fwhile
  | fwhileBreak
  | fwhileBrkState
  | fjump
  | fjoin (opts : FjoinOpts)

private def LoopTacSpec.arity : LoopTacSpec → Nat
  | .floop _ _ _ n => n
  | .fwhile => 14
  | .fwhileBreak => 33
  | .fwhileBrkState => 18
  | .fjump => 2
  | .fjoin opts =>
    if opts.named then 6
    else match opts.kind with | .pair | .seq => 3 | .state => 11 | _ => 2

private def dispatchLoopTac (spec : LoopTacSpec) (stx : Syntax) (g : Meta.Grind.Goal)
    (parent : LocalContext) (root : MVarId) : GrindTacticM (List MVarId) := do
  match spec with
  | .fjump =>
    let some gs ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts root (optNamedTerm? stx[1]))
      | failStr "fjump: unresolved state parameter or missing join hypothesis; pass `(st := ...)`"
    return gs
  | _ =>
    let (mGrp, wpArgs, grpE) ← exposeGroupGoal root
    let plan : List (MVarId × JoinPost) ← withMVarCtxGrind mGrp do
      match spec with
      | .floop invIdx muIdx frameIdx? _ =>
        let fStx? := frameIdx?.bind fun fi => optNamedTerm? stx[fi]
        floopInvPlan mGrp wpArgs[5]! grpE ⟨stx[invIdx]⟩ ⟨stx[muIdx]⟩ fStx?
      | .fwhile =>
        fwhilePlan g mGrp wpArgs grpE (optNamedTerm? stx[1]) ⟨stx[5]⟩ ⟨stx[10]⟩
          (optNamedTerm? stx[12]) (optNamedTerm? stx[13])
      | .fwhileBreak =>
        fwhileBreakPlan g mGrp wpArgs ⟨stx[4]⟩ ⟨stx[9]⟩ ⟨stx[14]⟩ ⟨stx[19]⟩
          ⟨stx[24]⟩ ⟨stx[29]⟩ (optNamedTerm? stx[31]) (optNamedTerm? stx[32])
      | .fwhileBrkState =>
        fwhileBrkStatePlan mGrp wpArgs grpE (optNamedTerm? stx[1])
          ⟨stx[5]⟩ (optNamedTerm? stx[7]) ⟨stx[11]⟩ ⟨stx[16]⟩
      | .fjoin opts =>
        let (p1?, p2?) :=
          if opts.named then (some ⟨stx[4]⟩, none)
          else match opts.kind with
            | .same | .zeroSame => (stx[1].getOptional?.map (⟨·⟩), none)
            | .pair | .seq => (some ⟨stx[1]⟩, some ⟨stx[2]⟩)
            | .state => (some ⟨stx[4]⟩, some ⟨stx[9]⟩)
            | _ => (some ⟨stx[1]⟩, none)
        fjoinOptsPlan mGrp wpArgs[5]! grpE opts p1? p2?
      | .fjump => pure []
    Elab.Tactic.Grind.liftGrindM (applyJoinPost parent plan)

private def splitNewList (parent : LocalContext) : List MVarId → MetaM (List MVarId)
  | [] => pure []
  | m :: ms => do return (← FC.C0Stepper.splitNew m parent) :: (← splitNewList parent ms)

private def mkGrind (spec : LoopTacSpec) : GrindTactic := fun stx => do
  unless stx.getNumArgs == spec.arity do throwUnsupportedSyntax
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← dispatchLoopTac spec stx g parent g.mvarId
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent gs)

private def mkTac (spec : LoopTacSpec) : Tactic := fun stx => do
  unless stx.getNumArgs == spec.arity do throwUnsupportedSyntax
  let root ← getMainGoal
  let parent := (← root.getDecl).lctx
  let gs ← FC.runIsolated root fun g => dispatchLoopTac spec stx g parent root
  replaceMainGoal (← splitNewList parent gs)

private def mkGJ (opts : FjoinOpts := {}) : GrindTactic := mkGrind (.fjoin opts)
private def mkTJ (opts : FjoinOpts := {}) : Tactic := mkTac (.fjoin opts)

private def isJumpGoal (m : MVarId) : MetaM Bool := withMVarCtx m do
  if let some (_, e) ← FC.C0Stepper.wpHead? m then
    return e.isAppOfArity ``LeanQbe.T.Expr.jump 6
  return (← instExpr (← m.getType)).getAppFn.isFVar

private def fjoinKindOfNat : Nat → FjoinKind
  | 0 => .group | 1 => .ite | 2 => .same | 3 => .zero
  | 4 => .zeroSame | 5 => .pair | 6 => .seq | _ => .state

private def loopSpecOfNat : Nat → LoopTacSpec
  | 0 => .fwhile | 1 => .fwhileBreak | 2 => .fwhileBrkState | _ => .fjump

public def runFloopGrind (invIdx muIdx : Nat) (frameIdx? : Option Nat) (nArgs : Nat) :
    GrindTactic := mkGrind (.floop invIdx muIdx frameIdx? nArgs)
public def runFloopTac (invIdx muIdx : Nat) (frameIdx? : Option Nat) (nArgs : Nat) : Tactic :=
  mkTac (.floop invIdx muIdx frameIdx? nArgs)
public def runLoopKindGrind (k : Nat) : GrindTactic := mkGrind (loopSpecOfNat k)
public def runLoopKindTac (k : Nat) : Tactic := mkTac (loopSpecOfNat k)
public def runFjoinGrind (k : Nat) (autoJump named : Bool) : GrindTactic :=
  mkGJ { kind := fjoinKindOfNat k, autoJump, named }
public def runFjoinTac (k : Nat) (autoJump named : Bool) : Tactic :=
  mkTJ { kind := fjoinKindOfNat k, autoJump, named }

public def evalFjumpsImpl : GrindTactic := fun _ => do
  let rec go : List Meta.Grind.Goal → GrindTacticM (List Meta.Grind.Goal)
    | [] => pure []
    | g :: gs => do
      if ← isAssignedMV g.mvarId then return ← go gs
      let hd ← if !(← isJumpGoal g.mvarId) then pure [g] else do
        let parent := (← g.mvarId.getDecl).lctx
        let saved ← saveState
        match ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts g.mvarId none) with
        | some sub => FC.C0Stepper.childGoals g parent sub
        | none => restoreState saved; pure [g]
      return hd ++ (← go gs)
  Elab.Tactic.Grind.setGoals (← go (← Elab.Tactic.Grind.getGoals))

public def evalTacFjumpsImpl : Tactic := fun _ => do
  let rec go : List MVarId → TacticM (List MVarId)
    | [] => pure []
    | root :: rs => do
      if ← isAssignedMV root then return ← go rs
      let saved ← saveState
      let hd ← try
        FC.runIsolated root fun _ => do
          let some gs ← Elab.Tactic.Grind.liftGrindM (fjumpCoreWithOpts root none)
            | failMsg "not jump"
          return gs
      catch _ => restoreState saved; pure [root]
      return hd ++ (← go rs)
  setGoals (← go (← getGoals))

public def evalPeelBlocksImpl : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  Elab.Tactic.Grind.replaceMainGoal
    [{ g with mvarId := ← Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr g.mvarId) }]

public def evalTacPeelBlocksImpl : Tactic := fun _ => do
  let root ← getMainGoal
  let m' ← FC.runIsolated root fun _ => Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr root)
  replaceMainGoal [m']

private def listExprLenGo (n : Nat) (cur : Lean.Expr) : Nat → MetaM (Option Nat)
  | 0 => pure none
  | fuel + 1 => do
    let cur ← whnfR cur
    if cur.isAppOfArity ``List.nil 1 then return some n
    if cur.isAppOfArity ``List.cons 3 then listExprLenGo (n + 1) (cur.getArg! 2) fuel
    else return none

private def listExprLen? (e : Lean.Expr) : MetaM (Option Nat) := listExprLenGo 0 e 16

private def findOuterContRev (decls : Array LocalDecl) (outerJ : FVarId) (tupTy : Lean.Expr) :
    Nat → MetaM (Option (Lean.Expr × Lean.Expr))
  | 0 => pure none
  | k + 1 => do
    let d := decls[k]!
    let ty ← instExpr d.type
    match ty with
    | .forallE _ _ (.forallE _ _ (.forallE _ pBody concl _) _) _ =>
      if concl.cleanupAnnotations.getAppFn == .fvar outerJ then
        let pred ← withLDD `xs tupTy fun xs =>
          withLDD `ml mkMem64Ty fun ml =>
            mkLambdaFVars #[xs, ml] (pBody.instantiateRev #[xs, ml])
        return some (pred, d.toExpr)
      findOuterContRev decls outerJ tupTy k
    | _ => findOuterContRev decls outerJ tupTy k

private def findFwdContMeta (mGrp : MVarId) (grpE : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := withMVarCtx mGrp do
  let some ts ← extractGroupSingleSigTs? grpE
    | failStr "fjoin_fwd: expected 1-block `Expr.group (sig := [ts])`"
  let bodies := grpE.getArg! 4
  let outerContTy := mkApp (mkConst ``LeanQbe.T.Cont) ts
  let tupTy := mkTupValTy ts
  let outerJFv? : Option FVarId ←
    withLDD `_J outerContTy fun jFv =>
      withLDD `_xs tupTy fun xsFv => do
        let jsE := mkAppN (mkConst ``Prod.mk [.zero, .zero])
          #[outerContTy, mkConst ``Unit, jFv, mkConst ``Unit.unit]
        let bodyApp ← whnf (mkApp bodies jsE)
        let blk ← if bodyApp.isAppOfArity ``LeanQbe.T.Blocks.cons 7 then
            pure (mkApp (bodyApp.getArg! 5) xsFv).headBeta
          else pure bodyApp
        let blkP ← peelWpHead blk 64
        if blkP.isAppOfArity ``LeanQbe.T.Expr.jump 6 then
          let targetJ := blkP.getArg! 4
          if targetJ.isFVar then return some targetJ.fvarId!
        return none
  let some outerJ := outerJFv?
    | failStr "fjoin_fwd: group block body is not a direct forwarding `Expr.jump outerJ ...`"
  let decls := localDeclsOf (← getLCtx)
  let some res ← findOuterContRev decls outerJ tupTy decls.size
    | failStr "fjoin_fwd: missing outer continuation `hJ : ∀ xs m, P xs m → J xs m`"
  return res

private def mkBlocksGetHereCtx : MetaM Simp.Context := do
  let dThms ← ({} : SimpTheorems).addConst ``LeanQbe.T.Blocks.get_here
  Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[dThms]) (congrTheorems := ← getSimpCongrTheorems)

/-- Peel a forwarding `Expr.group (sig := [ts])` whose single block immediately jumps to an outer
continuation `outerJ` with a matching `hOuterJ : ∀ xs ml, P xs ml → outerJ xs ml` in `lctx`. -/
private def fjoinFwdCore (root : MVarId) : TermElabM MVarId := do
  let (mGrp, _, grpE) ← exposeGroupGoal root
  let (predE, hOuterE) ← findFwdContMeta mGrp grpE
  withMVarCtxTerm mGrp do
    let predStx ← Term.exprToSyntax predE
    let (gBody, gEntry) ← refineRule2 mGrp ``LeanQbe.T.wp_join_group #[predStx] "fjoin_fwd"
    let (fvs, gB1) ← gBody.introN 4 [`_J, `_xs, `_ml, `_hp]
    let rem ← Tactic.run gB1 do
      dsimpLocation (← mkBlocksGetHereCtx) #[] (.targets #[] true)
      try FC.HeadCore.runWpUnfold catch _ => pure ()
      let gFin ← getMainGoal
      withMVarCtx gFin do
        let pf := mkApp3 hOuterE (.fvar fvs[1]!) (.fvar fvs[2]!) (.fvar fvs[3]!)
        unless ← isDefEq (← inferType pf) (← gFin.getType) do
          failStr "fjoin_fwd: forwarding proof type mismatch"
        assignMV gFin pf
      replaceMainGoal []
    unless rem.isEmpty do
      failStr "fjoin_fwd: forwarding block did not close via outer continuation"
    let (_, gEntryIntro) ← gEntry.introN 2 [`J, `hJ]
    return gEntryIntro

private def extractFunBinderNamesGo (count : Nat) : Nat → Syntax → Array Name → Array Name
  | 0, _, acc => acc
  | fuel + 1, s, acc =>
    if acc.size ≥ count then acc
    else match s with
      | .ident _ _ val _ => if val.isAnonymous then acc else acc.push val
      | .node _ k args =>
        if k == ``Lean.Parser.Term.fun then
          if args.size ≥ 2 then extractFunBinderNamesGo count fuel args[1]! acc else acc
        else if k == ``Lean.Parser.Term.basicFun || k == ``Lean.Parser.Term.typeAscription then
          if args.size ≥ 1 then extractFunBinderNamesGo count fuel args[0]! acc else acc
        else if k == ``Lean.Parser.Term.explicitBinder then
          if args.size ≥ 2 then extractFunBinderNamesGo count fuel args[1]! acc else acc
        else arrFold args acc fun a c => extractFunBinderNamesGo count fuel c a
      | _ => acc

private def extractFunBinderNames (stx : TSyntax `term) (count : Nat) : List Name :=
  (extractFunBinderNamesGo count 64 stx.raw #[]).toList

private def fjoinBoolStep (root : MVarId) (pStx : TSyntax `term) :
    TermElabM (MVarId × MVarId) := do
  let (mGrp, _, _) ← exposeGroupGoal root
  let (gB, gE) ← withMVarCtxTerm mGrp (refineRule2 mGrp ``wp_join_bool #[pStx] "fjoin_bool")
  let (_, gB1) ← gB.introN 4 [`J, `rc, `hrc01, `hrc1]
  let (_, gE1) ← gE.introN 3 [`J, `hTrue, `hFalse]
  return (gB1, gE1)

public def evalTacFjoinBoolImpl (pStx : TSyntax `term) : TacticM Unit := do
  let (gB1, gE1) ← fjoinBoolStep (← getMainGoal) pStx
  let gB2 ← FC.runIsolated gB1 fun _ => Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr gB1)
  replaceMainGoal [gB2, gE1]

public def evalGrindFjoinBoolImpl (pStx : TSyntax `term) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let (gB1, gE1) ← fjoinBoolStep g.mvarId pStx
  let gB2 ← Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr gB1)
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent [gB2, gE1])

public def evalTacFjoinFwdImpl : Tactic := fun _ => do
  replaceMainGoal [← fjoinFwdCore (← getMainGoal)]

public def evalGrindFjoinFwdImpl : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gEntry ← fjoinFwdCore g.mvarId
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g parent [gEntry])

public def evalTacFjoinElifImpl : Tactic := fun _ => do
  let gEntry ← fjoinFwdCore (← getMainGoal)
  setGoals [gEntry]
  FC.HeadCore.runWpUnfold
  let [g1, g2] ← (← getMainGoal).apply (mkConst ``And.intro)
    | failStr "fjoin_elif: expected conjunction after `wp_unfold`"
  setGoals [(← g1.intro1).2, (← g2.intro1).2]

private def varsRuleName? (isWhile : Bool) (n : Nat) : Option Name :=
  if isWhile then
    match n with
    | 1 => some ``wp_loop_vars1 | 2 => some ``wp_loop_vars2 | 3 => some ``wp_loop_vars3
    | 4 => some ``wp_loop_vars4 | 5 => some ``wp_loop_vars5 | 6 => some ``wp_loop_vars6
    | _ => none
  else
    match n with
    | 1 => some ``wp_join_vars1 | 2 => some ``wp_join_vars2
    | 3 => some ``wp_join_vars3 | 4 => some ``wp_join_vars4
    | _ => none

private def resolveVarsRuleMeta (isWhile : Bool) (root : MVarId) : MetaM (MVarId × Nat × Name) := do
  let tag := if isWhile then "fwhile_vars" else "fjoin_vars"
  let (mGrp, _, grpE) ← exposeGroupGoal root
  withMVarCtx mGrp do
    let some ts ← extractGroupSingleSigTs? grpE
      | failStr s!"{tag}: expected 1-block `Expr.group (sig := [ts])`"
    let some n ← listExprLen? ts
      | failStr s!"{tag}: could not determine {if isWhile then "loop" else "join"} variable arity"
    let some ruleName := varsRuleName? isWhile n
      | failStr s!"{tag}: unsupported arity {n} (supports 1..{if isWhile then 6 else 4})"
    return (mGrp, n, ruleName)

private def evalVarsLoopOrJoin (isWhile : Bool) (muStx? : Option (TSyntax `term))
    (invStx : TSyntax `term) : TacticM Unit := do
  let tag := if isWhile then "fwhile_vars" else "fjoin_vars"
  let (mGrp, n, ruleName) ← resolveVarsRuleMeta isWhile (← getMainGoal)
  let args := match muStx? with | some m => #[m, invStx] | none => #[invStx]
  let (gB, gE) ← withMVarCtxTerm mGrp (refineRule2 mGrp ruleName args tag)
  let userNames := extractFunBinderNames invStx (n + 1)
  let tailNames := if isWhile then [`hBack, `hInv] else [`hInv]
  let names : List Name :=
    if userNames.length == n + 1 then `J :: userNames ++ tailNames else []
  let extra := if isWhile then 4 else 3
  let (fvs, gB1) ← gB.introN (n + extra) names
  let gB2 ← FC.runIsolated gB1 fun _ => Elab.Tactic.Grind.liftGrindM (dsimpGoalWpExpr gB1)
  let (_, gB3) ← gB2.revert #[fvs[n + extra - 1]!]
  let (_, gE1) ← gE.introN 2 [`J, `hJ]
  replaceMainGoal [gB3, gE1]

public def evalTacFwhileVarsImpl (muStx invStx : TSyntax `term) : TacticM Unit :=
  evalVarsLoopOrJoin true (some muStx) invStx

public def evalTacFjoinVarsImpl (invStx : TSyntax `term) : TacticM Unit :=
  evalVarsLoopOrJoin false none invStx

end

end LeanQbe.T.FC.Ext
