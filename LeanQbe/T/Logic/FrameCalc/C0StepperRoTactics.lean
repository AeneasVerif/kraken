/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Sym.Simp
public meta import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# `framecalc` SLRO & Indirect-Call Stepper Helpers (`C0StepperRoTactics`)

Leaf helper module factored out of `C0StepperTactics` to keep both files well under the 2,500-LOC
ceiling. Provides `wpRoHead?`, `wpRoIndHead?`, `findRoAddrHyp`, `findCodeAddrHyp`, `findRoDisjHyp`,
`stepWpRoNonMem` (uniformly handling `wpRo` and `wpRoInd`), `resolveIndHyp`, and `stepCallIndSite`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic

@[noinline] private def failMeta {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) msg)

@[noinline] private def instMeta (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def assignMV (g : MVarId) (v : Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx g v }

@[noinline] private def isAssignedMV (g : MVarId) : MetaM Bool := do
  return ((← getMCtx).getExprAssignmentCore? g).isSome

@[noinline, nospecialize] private def withMVarCtxMeta {α : Type} (g : MVarId) (k : MetaM α) :
    MetaM α := g.withContext k

@[noinline, nospecialize] private def withMVarCtxTac {α : Type} (g : MVarId) (k : TacticM α) :
    TacticM α := g.withContext k

@[noinline, nospecialize] private def withMVarCtxSym {α : Type} (g : MVarId) (k : Sym.SymM α) :
    Sym.SymM α := g.withContext k

private def wpRoHeadCommon (nm : Name) (arity exprIdx : Nat) (g : MVarId) :
    MetaM (Option (Array Expr × Expr)) := do
  let ty := (← instMeta (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity nm arity do return none
  let args := ty.getAppArgs
  let e := FC.HeadCore.peelBlocksGet args[exprIdx]!
  if FC.Head.isExprHead e then return some (args, e)
  let e' := FC.HeadCore.peelBlocksGet (← whnfR e)
  let e'' ← if FC.Head.isExprHead e' then pure e' else whnfR e'
  return some (args, e'')

private def findOptEqLoop (lhsTarget : Expr) (decls : Array (Option LocalDecl)) :
    Nat → Nat → MetaM (Option (Expr × Expr))
  | 0, _ => pure none
  | rem + 1, i => do
    match decls[i]! with
    | none => findOptEqLoop lhsTarget decls rem (i + 1)
    | some d =>
      if d.isImplementationDetail then
        findOptEqLoop lhsTarget decls rem (i + 1)
      else
        let ty ← instMeta d.type
        match ty.consumeMData.eq? with
        | some (_, lhs, rhs) =>
          let rhs := rhs.consumeMData
          if rhs.isAppOfArity ``Option.some 2 then
            if ← withNewMCtxDepth (withDefault (isDefEq lhs lhsTarget)) then
              return some (rhs.getArg! 1, d.toExpr)
          findOptEqLoop lhsTarget decls rem (i + 1)
        | none => findOptEqLoop lhsTarget decls rem (i + 1)

private def findOptEqHyp (lhsTarget : Expr) : MetaM (Option (Expr × Expr)) := do
  let decls := (← getLCtx).decls.toArray
  findOptEqLoop lhsTarget decls decls.size 0

private def findRoDisjLoop (emptyMem interLR interRL : Expr) (decls : Array (Option LocalDecl)) :
    Nat → Nat → MetaM (Option (Bool × Expr))
  | 0, _ => pure none
  | rem + 1, i => do
    match decls[i]! with
    | none => findRoDisjLoop emptyMem interLR interRL decls rem (i + 1)
    | some d =>
      if d.isImplementationDetail then
        findRoDisjLoop emptyMem interLR interRL decls rem (i + 1)
      else
        let ty ← instMeta d.type
        match ty.consumeMData.eq? with
        | some (_, lhs, rhs) =>
          if ← withNewMCtxDepth (withReducible (isDefEq rhs emptyMem)) then
            if ← withNewMCtxDepth (withDefault (isDefEq lhs interLR)) then
              return some (false, d.toExpr)
            if ← withNewMCtxDepth (withDefault (isDefEq lhs interRL)) then
              return some (true, d.toExpr)
          findRoDisjLoop emptyMem interLR interRL decls rem (i + 1)
        | none => findRoDisjLoop emptyMem interLR interRL decls rem (i + 1)

private structure RoCtx where
  ro    : Expr
  Γ     : Expr
  psi?  : Option Expr
  rs    : Expr
  Q     : Expr
  X     : Expr
  m     : Expr
  pfx   : Array Expr
  isInd : Bool

private def mkRoCtx (roArgs : Array Expr) (isInd : Bool) : RoCtx :=
  if isInd then
    let ro := roArgs[0]!; let Γ := roArgs[1]!; let Ψ := roArgs[2]!
    let rs := roArgs[3]!; let Q := roArgs[4]!; let X := roArgs[5]!; let m := roArgs[7]!
    { ro, Γ, psi? := some Ψ, rs, Q, X, m, pfx := #[ro, Γ, Ψ, rs, Q, X, m], isInd := true }
  else
    let ro := roArgs[0]!; let Γ := roArgs[1]!
    let rs := roArgs[2]!; let Q := roArgs[3]!; let X := roArgs[4]!; let m := roArgs[6]!
    { ro, Γ, psi? := none, rs, Q, X, m, pfx := #[ro, Γ, rs, Q, X, m], isInd := false }

private def RoCtx.mkWp (c : RoCtx) (e' m' : Expr) : Expr :=
  match c.psi? with
  | none => mkAppN (mkConst ``LeanQbe.T.wpRo) #[c.ro, c.Γ, c.rs, c.Q, c.X, e', m']
  | some Ψ => mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[c.ro, c.Γ, Ψ, c.rs, c.Q, c.X, e', m']

private def RoCtx.lem (c : RoCtx) (suf : String) : Name :=
  .str (.str (.str .anonymous "FC") "Head")
    (if c.isInd then "head_wpRoInd_" ++ suf else "head_wpRo_" ++ suf)

private def addUnfolds : List Name → SimpTheorems → MetaM SimpTheorems
  | [], thms => pure thms
  | nm :: rest, thms => do
    let thms' ← thms.addDeclToUnfold nm
    addUnfolds rest thms'

private def roLetUnfoldNames : List Name := [
  ``LeanQbe.T.vals, ``LeanQbe.T.Arg.val,
  ``LeanQbe.T.lift1, ``LeanQbe.T.lift2, ``LeanQbe.T.lift3, ``LeanQbe.T.liftCmp,
  ``LeanQbe.T.CmpOp.evalBits, ``LeanQbe.T.CmpOp.evalBool]

@[noinline] private def stepRoAddrMeta (g : MVarId) (c : RoCtx) (e : Expr) (isFn : Bool) :
    MetaM (Option (List MVarId)) := do
  if (isFn && !c.isInd) || e.getAppNumArgs != 5 then return none
  let sym := e.getArg! 3; let k := e.getArg! 4
  let target := mkApp2
    (mkConst (if isFn then ``LeanQbe.T.RoState.codeAddr else ``LeanQbe.T.RoState.addr)) c.ro sym
  let some (p, hp) ← findOptEqHyp target | return none
  let hk ← mkFreshExprSyntheticOpaqueMVar (c.mkWp (mkApp k p).headBeta c.m)
  let lemNm := if isFn then `FC.Head.head_wpRoInd_fnAddr else c.lem "roAddr"
  assignMV g (mkAppN (mkConst lemNm) (c.pfx ++ #[sym, p, k, hp, hk]))
  return some [hk.mvarId!]

@[noinline] private def stepRoLetMeta (g : MVarId) (c : RoCtx) (e : Expr) :
    MetaM (Option (Option MVarId × MVarId)) := do
  if e.getAppNumArgs != 6 then return none
  let ts := e.getArg! 3; let op := e.getArg! 4; let k := e.getArg! 5
  let tupTy := mkApp3 (mkConst ``LeanQbe.T.Tup) (mkConst ``LeanQbe.T.Ty)
    (mkConst ``LeanQbe.T.Val) ts
  let postTy ← mkArrow tupTy (mkSort .zero)
  let simpThms ← addUnfolds roLetUnfoldNames ({} : SimpTheorems)
  let simpCtx ← Simp.mkContext (simpTheorems := #[simpThms])
  let stepSpec? ← withLocalDeclD `P postTy fun P => do
    let res ← whnf (mkApp3 (mkConst ``LeanQbe.T.Op.wp) ts op P)
    if res.getAppFn == P && res.getAppNumArgs == 1 then
      let rVal := (← Meta.dsimp (res.getArg! 0) simpCtx).1
      if rVal.containsFVar P.fvarId! then return none
      return some (none, rVal)
    else if res.isAppOfArity ``And 2 && (res.getArg! 1).getAppFn == P &&
        (res.getArg! 1).getAppNumArgs == 1 then
      let side := (← Meta.dsimp (res.getArg! 0) simpCtx).1
      let rVal := (← Meta.dsimp ((res.getArg! 1).getArg! 0) simpCtx).1
      if side.containsFVar P.fvarId! || rVal.containsFVar P.fvarId! then return none
      return some (some side, rVal)
    else return none
  let some (side?, rVal) := stepSpec? | return none
  let mvCont ← mkFreshExprSyntheticOpaqueMVar (c.mkWp (mkApp k rVal).headBeta c.m)
  match side? with
  | none =>
    let hop := Expr.lam `P postTy
      (Expr.lam `h (mkApp (Expr.bvar 0) rVal) (Expr.bvar 0) .default) .default
    assignMV g (mkAppN (mkConst (c.lem "let_of")) (c.pfx ++ #[ts, op, k, rVal, hop, mvCont]))
    return some (none, mvCont.mvarId!)
  | some sideTy =>
    let mvSide ← mkFreshExprSyntheticOpaqueMVar sideTy
    let hop := Expr.lam `P postTy
      (Expr.lam `hc sideTy
        (Expr.lam `h (mkApp (Expr.bvar 1) rVal)
          (mkApp4 (mkConst ``And.intro) sideTy (mkApp (Expr.bvar 2) rVal)
            (Expr.bvar 1) (Expr.bvar 0)) .default) .default) .default
    assignMV g (mkAppN (mkConst (c.lem "let_cond_of"))
      (c.pfx ++ #[ts, op, k, sideTy, rVal, hop, mvSide, mvCont]))
    return some (some mvSide.mvarId!, mvCont.mvarId!)

@[noinline] private def stepRoLetTac (g : MVarId) (c : RoCtx) (e : Expr) : TacticM Bool := do
  let some (side?, cont) ← stepRoLetMeta g c e | return false
  match side? with
  | none => setGoals [cont]; return true
  | some mvSide =>
    let s ← saveState
    try
      setGoals [mvSide]; FC.Head.runHeadBound
      if (← getUnsolvedGoals).isEmpty then setGoals [cont]; return true
      s.restore; setGoals [mvSide, cont]; return true
    catch _ => s.restore; setGoals [mvSide, cont]; return true

@[noinline] private def stepRoJnzTac (g : MVarId) (c : RoCtx) (e : Expr) : TacticM Bool := do
  if e.getAppNumArgs != 6 then return false
  let cArg := e.getArg! 3; let e1 := e.getArg! 4; let e2 := e.getArg! 5
  let vc := FC.Head.reduceArgVal (mkConst ``LeanQbe.T.Ty.bool) cArg
  let (h1, h2) ← FC.Head.assignHead2 g (c.lem "jnz")
    (c.pfx ++ #[cArg, vc, e1, e2, FC.Head.mkRefl0 (mkConst ``Bool) vc])
  let a1? ← FC.HeadCore.processJnzArm true h1
  let a2? ← FC.HeadCore.processJnzArm true h2
  let out := match a1?, a2? with
    | some x, some y => [x, y]
    | some x, none => [x]
    | none, some y => [y]
    | none, none => []
  setGoals out; return true

@[noinline] private def stepRoJumpRetExitMeta (g : MVarId) (c : RoCtx) (e : Expr) (tag : String) :
    MetaM (Option (List MVarId)) := do
  let mkTupTy (ts : Expr) :=
    mkApp3 (mkConst ``LeanQbe.T.Tup) (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) ts
  match tag with
  | "jump" =>
    if e.getAppNumArgs != 6 then return none
    let ts := e.getArg! 3; let L := e.getArg! 4; let args := e.getArg! 5
    let L' := FC.Head.reduceSmall L
    let vs := FC.Head.reduceSmall (mkApp2 (mkConst ``LeanQbe.T.vals) ts args)
    let contTy := mkApp (mkConst ``LeanQbe.T.Cont) ts
    let hk ← FC.Head.assignHead1 g (c.lem "jump")
      (c.pfx ++ #[ts, L, L', args, vs, FC.Head.mkRefl0 contTy L',
        FC.Head.mkRefl0 (mkTupTy ts) vs])
    return some [hk]
  | "ret" =>
    if e.getAppNumArgs != 4 then return none
    let args := e.getArg! 3
    let vs := FC.Head.reduceSmall (mkApp2 (mkConst ``LeanQbe.T.vals) c.rs args)
    let hk ← FC.Head.assignHead1 g (c.lem "ret")
      (c.pfx ++ #[args, vs, FC.Head.mkRefl0 (mkTupTy c.rs) vs])
    return some [hk]
  | "exit" =>
    if e.getAppNumArgs != 6 then return none
    let f := e.getArg! 3; let as := e.getArg! 4; let args := e.getArg! 5
    let vs := FC.Head.reduceSmall (mkApp2 (mkConst ``LeanQbe.T.vals) as args)
    let hk ← FC.Head.assignHead1 g (c.lem "exit")
      (c.pfx ++ #[as, f, args, vs, FC.Head.mkRefl0 (mkTupTy as) vs])
    return some [hk]
  | _ => return none

@[noinline] private def findRoDisjCore (m roMem : Expr) : MetaM (Option (Bool × Expr)) := do
  let memTy ← inferType m
  let emptyMem ← mkAppOptM ``EmptyCollection.emptyCollection #[some memTy, none]
  let interLR ← mkAppM ``Std.ExtHashMap.inter #[m, roMem]
  let interRL ← mkAppM ``Std.ExtHashMap.inter #[roMem, m]
  let decls := (← getLCtx).decls.toArray
  findRoDisjLoop emptyMem interLR interRL decls decls.size 0

@[noinline] private def stepRoStackallocMeta (g : MVarId) (c : RoCtx) (e : Expr) :
    MetaM (Option (List MVarId)) := do
  if e.getAppNumArgs != 8 then return none
  let size := e.getArg! 3; let align := e.getArg! 4; let ts := e.getArg! 5
  let body := e.getArg! 6; let k := e.getArg! 7
  let (hOk, hBody) ← FC.Head.assignHead2 g (c.lem "stackalloc_direct")
    (c.pfx ++ #[ts, size, align, body, k])
  let (fvs, gBody) ← hBody.intros
  let gBody' ← withMVarCtxMeta gBody do
    let roMem := mkApp (mkConst ``LeanQbe.T.RoState.mem) c.ro
    if hsz : fvs.size ≥ 7 then
      if let some (isSymm, hdisjRaw) ← findRoDisjCore c.m roMem then
        let hdisjM ← if isSymm then mkAppM `FC.Head.head_wpRo_disj_symm #[hdisjRaw]
          else pure hdisjRaw
        let pf ← mkAppM `LeanQbe.T.inter_ro_empty_of_sep_bytes
          #[hdisjM, mkFVar fvs[6], mkFVar fvs[4]]
        return (← gBody.note `hdisjRoAll pf).2
    return gBody
  if ← FC.HeadCore.proveDecideAnd3 hOk then return some [gBody']
  return some [hOk, gBody']

@[noinline] private def stepRoGroupMeta (g : MVarId) (c : RoCtx) (e : Expr) :
    MetaM (Option (List MVarId)) := do
  if e.getAppNumArgs != 6 then return none
  let .lam _ _ b _ := (e.getArg! 4).consumeMData | return none
  if b.hasLooseBVars then return none
  let s1 ← whnfR (e.getArg! 3)
  unless s1.isAppOfArity ``List.cons 3 && (← whnfR (s1.getArg! 2)).isAppOfArity ``List.nil 1 do
    return none
  let grpLem := if c.isInd then `FC.Head.wpRoInd_unroll_group else `FC.Head.wpRo_unroll_group
  let [g'] ← g.apply (mkConst grpLem) | return none
  let (_, g1) ← g'.intro `J
  let (_, g2) ← g1.intro `hJ
  return some [g2]

private def resolveIndLoop (Ψ fnPtr : Expr) (decls : Array (Option LocalDecl)) :
    Nat → Nat → Array (Name × Expr) → MetaM (Array (Name × Expr))
  | 0, _, cands => pure cands
  | rem + 1, i, cands => do
    let cands' ← match decls[i]! with
      | none => pure cands
      | some d =>
        if d.isImplementationDetail then pure cands
        else
          let ty ← instMeta d.type
          let ok ← forallTelescopeReducing ty fun _ concl => do
            let concl := concl.consumeMData
            unless concl.getAppNumArgs == 7 do return false
            unless ← withNewMCtxDepth (withReducible (isDefEq concl.getAppFn Ψ)) do return false
            withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 0) fnPtr))
          if ok then pure (cands.push (d.userName, d.toExpr)) else pure cands
    resolveIndLoop Ψ fnPtr decls rem (i + 1) cands'

private def formatCandNames : List (Name × Expr) → List MessageData
  | [] => []
  | (nm, _) :: rest => MessageData.ofName nm :: formatCandNames rest

private def filterUnassignedGoals : List MVarId → MetaM (List MVarId)
  | [] => pure []
  | g :: gs => do
    let rest ← filterUnassignedGoals gs
    if ← isAssignedMV g then pure rest else pure (g :: rest)

private def exprCtorStr? : Name → Option String
  | .str (.str (.str (.str .anonymous "LeanQbe") "T") "Expr") s => some s
  | _ => none

/-- Is `e` already headed by an `Expr` constructor? -/
public def isExprHeadRo (e : Expr) : Bool := FC.Head.isExprHead e

/-- The `wpRo` goal's 7 arguments `(ro, Γ, rs, Q, X, e, m)` and its program head, if any. -/
public def wpRoHead? (g : MVarId) : MetaM (Option (Array Expr × Expr)) :=
  wpRoHeadCommon ``LeanQbe.T.wpRo 7 5 g

/-- The `wpRoInd` goal's 8 arguments `(ro, Γ, Ψ, rs, Q, X, e, m)` and its program head, if any. -/
public def wpRoIndHead? (g : MVarId) : MetaM (Option (Array Expr × Expr)) :=
  wpRoHeadCommon ``LeanQbe.T.wpRoInd 8 6 g

public def findRoAddrHyp (ro sym : Expr) : MetaM (Option (Expr × Expr)) :=
  findOptEqHyp (mkApp2 (mkConst ``LeanQbe.T.RoState.addr) ro sym)

public def findCodeAddrHyp (ro sym : Expr) : MetaM (Option (Expr × Expr)) :=
  findOptEqHyp (mkApp2 (mkConst ``LeanQbe.T.RoState.codeAddr) ro sym)

public def findRoDisjHyp (m roMem : Expr) : MetaM (Option (Bool × Expr)) :=
  findRoDisjCore m roMem

/-- Uniform non-memory stepper for `wpRo` (`isInd = false`) and `wpRoInd` (`isInd = true`). -/
public def stepWpRoNonMem (g : MVarId) (roArgs : Array Expr) (e : Expr)
    (unrollGroup : Bool) (isInd : Bool := false) : TacticM Bool := withMVarCtxTac g do
  let some nm := e.getAppFn.constName? | return false
  let some s := exprCtorStr? nm | return false
  let c := mkRoCtx roArgs isInd
  match s with
  | "let_" => stepRoLetTac g c e
  | "jnz" => stepRoJnzTac g c e
  | _ =>
    let gs? ← match s with
      | "roAddr" => stepRoAddrMeta g c e false
      | "fnAddr" => stepRoAddrMeta g c e true
      | "jump" | "ret" | "exit" => stepRoJumpRetExitMeta g c e s
      | "stackalloc" => stepRoStackallocMeta g c e
      | "group" => if unrollGroup then stepRoGroupMeta g c e else pure none
      | _ => pure none
    match gs? with
    | some gs => setGoals gs; return true
    | none => return false

/-- Resolve a unique indirect-call contract hypothesis `Ψ fnPtr as bs …` in context. -/
public def resolveIndHyp (Ψ fnPtr : Expr) : MetaM Expr := do
  let decls := (← getLCtx).decls.toArray
  let cands ← resolveIndLoop Ψ fnPtr decls decls.size 0 #[]
  match cands with
  | #[(_, e)] => return e
  | #[] =>
    failMeta (MessageData.ofFormat "fcall_ind: no indirect-call contract hypothesis for " ++
      MessageData.ofExpr fnPtr ++ MessageData.ofFormat " in context")
  | _ =>
    let names := MessageData.joinSep (formatCandNames cands.toList) ", "
    failMeta (MessageData.ofFormat "fcall_ind: multiple hypotheses for " ++
      MessageData.ofExpr fnPtr ++ MessageData.ofFormat " (" ++ names ++
      MessageData.ofFormat "); pass one with `fcall_ind h`")

/-- Step a `wpRoInd … (.callInd fn args k)` site against `hSpec : Ψ fn.val as bs …`. -/
public def stepCallIndSite (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hSpec : Expr) (normTerm : Expr → Sym.SymM Expr) :
    Sym.SymM (MVarId × List MVarId × Expr) := withMVarCtxSym g do
  let ro := args[0]!; let Γ := args[1]!; let Ψ := args[2]!
  let rs := args[3]!; let Q := args[4]!; let X := args[5]!; let m := args[7]!
  let fn := callExpr.getArg! 3
  let as := callExpr.getArg! 4
  let bs := callExpr.getArg! 5
  let cargs := callExpr.getArg! 6
  let k := callExpr.getArg! 7
  let fnRaw := mkApp2 (mkConst ``LeanQbe.T.Arg.val) (mkConst ``LeanQbe.T.i64) fn
  let vfn ← normTerm fnRaw
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as cargs
  let vs ← normTerm valsRaw
  let (gSpec, rest) ← (show MetaM (MVarId × List MVarId) from do
    let hfn ← mkExpectedTypeHint (← mkEqRefl vfn) (← mkEq fnRaw vfn)
    let hvs ← mkExpectedTypeHint (← mkEqRefl vs) (← mkEq valsRaw vs)
    let contLam ← withLocalDeclD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
        (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
      let mTy ← inferType m
      withLocalDeclD `m' mTy fun m' => do
        let body := mkAppN (mkConst ``LeanQbe.T.wpRoInd)
          #[ro, Γ, Ψ, rs, Q, X, (mkApp k r).headBeta, m']
        mkLambdaFVars #[r, m'] body
    let mv ← mkFreshExprSyntheticOpaqueMVar (mkAppN Ψ #[vfn, as, bs, vs, m, contLam, X])
    let pf := mkAppN (mkConst `FC.Head.head_wpRoInd_callInd)
      #[ro, Γ, Ψ, rs, Q, X, m, as, bs, fn, vfn, cargs, vs, k, hfn, hvs, mv]
    assignMV g pf
    let subgoals ← filterUnassignedGoals (← mv.mvarId!.apply hSpec)
    match subgoals with
    | gSpec :: tail => pure (gSpec, tail)
    | [] => failMeta (MessageData.ofFormat "fcall_ind: spec lemma left no spec goal"))
  return (gSpec, rest, mkConst ``LeanQbe.T.wpRoInd)

end FC.C0Stepper

end
