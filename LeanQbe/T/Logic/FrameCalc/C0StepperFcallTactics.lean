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
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperRoTactics
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTacticsCore

/-!
# `framecalc` Callee Auto-Framing & `fcall` Tactics (`C0StepperFcallTactics`)

Leaf helper module factored out of `C0StepperTactics` to keep both files well under the 2,500-LOC
ceiling.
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
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ## 0. Zero-Specialization Core/Meta/Monad Combinators -/

@[noinline] private def errMeta {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] private def instExpr (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[inline] private def instPure (mctx : MetavarContext) (e : Expr) : Expr :=
  if !e.hasMVar then e else (Lean.instantiateMVarsCore mctx e).1

@[noinline] private def mvarType (m : MVarId) : MetaM Expr := do
  instExpr (← m.getType)

@[noinline] private def assignMV (m : MVarId) (e : Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx m e }

@[noinline] private def isAssignedMV (m : MVarId) : MetaM Bool := do
  return ((← getMCtx).getExprAssignmentCore? m).isSome

@[noinline, nospecialize] private def withMVarCtx {α : Type} (m : MVarId)
    (x : MetaM α) : MetaM α :=
  m.withContext x

@[noinline, nospecialize] private def withLocalBind {α : Type} (n : Name) (bi : BinderInfo)
    (ty : Expr) (k : Expr → MetaM α) : MetaM α :=
  withLocalDecl n bi ty k

@[noinline, nospecialize] private def withLocalD {α : Type} (n : Name) (ty : Expr)
    (k : Expr → MetaM α) : MetaM α :=
  withLocalBind n .default ty k

@[noinline, nospecialize] private def withDepth {α : Type} (x : MetaM α) : MetaM α :=
  withNewMCtxDepth x

@[noinline] private def argAt (e : Expr) (i : Nat) : Expr :=
  e.getArg! i

@[noinline] private def appArgs (e : Expr) : Array Expr :=
  e.getAppArgs

@[noinline] private def mkExpEq (pf lhs rhs : Expr) : MetaM Expr := do
  mkExpectedTypeHint pf (← mkEq lhs rhs)

@[noinline] private def isWpHeadName (n : Name) : Bool :=
  n == ``LeanQbe.T.wp || n == ``LeanQbe.T.wpRo || n == ``LeanQbe.T.wpRoInd

@[noinline] private def isWpHead (fn : Expr) : Bool :=
  match fn.constName? with
  | some n => isWpHeadName n
  | none => false

@[noinline] private def isCoreSpatialName (n : Name) : Bool :=
  n == ``Std.ExtHashMap.emp || n == ``Eq ||
    n == `LeanQbe.T.bytes || n == `LeanQbe.T.region ||
    n == `LeanQbe.T.cell || n == `LeanQbe.T.cell64 ||
    n == `LeanQbe.T.array || n == `LeanQbe.T.array64

private def arrFoldGo {α β : Type} (xs : Array α) (f : β → α → β) (i : Nat) (acc : β) :
    Nat → β
  | 0 => acc
  | rem + 1 =>
    if h : i < xs.size then arrFoldGo xs f (i + 1) (f acc xs[i]) rem else acc

@[noinline, nospecialize] private def arrFold {α β : Type} (xs : Array α) (init : β)
    (f : β → α → β) : β :=
  arrFoldGo xs f 0 init xs.size

private def arrAnyGo {α : Type} (xs : Array α) (p : α → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < xs.size then
      if p xs[i] then true else arrAnyGo xs p (i + 1) rem
    else false

@[noinline, nospecialize] private def arrAny {α : Type} (xs : Array α) (p : α → Bool) : Bool :=
  arrAnyGo xs p 0 xs.size

private def arrFoldMetaGo {α β : Type} (xs : Array α) (f : β → α → MetaM β) (i : Nat) (acc : β) :
    Nat → MetaM β
  | 0 => return acc
  | rem + 1 =>
    if h : i < xs.size then do arrFoldMetaGo xs f (i + 1) (← f acc xs[i]) rem else return acc

@[noinline, nospecialize] private def arrFoldMeta {α β : Type} (xs : Array α) (init : β)
    (f : β → α → MetaM β) : MetaM β :=
  arrFoldMetaGo xs f 0 init xs.size

private def arrFindSomeMetaGo {α β : Type} (xs : Array α) (f : α → MetaM (Option β)) (i : Nat) :
    Nat → MetaM (Option β)
  | 0 => return none
  | rem + 1 =>
    if h : i < xs.size then do
      match ← f xs[i] with
      | some v => return some v
      | none => arrFindSomeMetaGo xs f (i + 1) rem
    else return none

@[noinline, nospecialize] private def arrFindSomeMeta {α β : Type} (xs : Array α)
    (f : α → MetaM (Option β)) : MetaM (Option β) :=
  arrFindSomeMetaGo xs f 0 xs.size

private def arrFoldGCGo {α β : Type} (xs : Array α) (f : β → α → FC.GrindContextM β)
    (i : Nat) (acc : β) : Nat → FC.GrindContextM β
  | 0 => return acc
  | rem + 1 =>
    if h : i < xs.size then do arrFoldGCGo xs f (i + 1) (← f acc xs[i]) rem else return acc

@[noinline, nospecialize] private def arrFoldGC {α β : Type} (xs : Array α) (init : β)
    (f : β → α → FC.GrindContextM β) : FC.GrindContextM β :=
  arrFoldGCGo xs f 0 init xs.size

private def arrFoldTacGo {α β : Type} (xs : Array α) (f : β → α → TacticM β) (i : Nat) (acc : β) :
    Nat → TacticM β
  | 0 => return acc
  | rem + 1 =>
    if h : i < xs.size then do arrFoldTacGo xs f (i + 1) (← f acc xs[i]) rem else return acc

@[noinline, nospecialize] private def arrFoldTac {α β : Type} (xs : Array α) (init : β)
    (f : β → α → TacticM β) : TacticM β :=
  arrFoldTacGo xs f 0 init xs.size

private def arrFoldGrindGo {α β : Type} (xs : Array α) (f : β → α → GrindTacticM β)
    (i : Nat) (acc : β) : Nat → GrindTacticM β
  | 0 => return acc
  | rem + 1 =>
    if h : i < xs.size then do arrFoldGrindGo xs f (i + 1) (← f acc xs[i]) rem else return acc

@[noinline, nospecialize] private def arrFoldGrind {α β : Type} (xs : Array α) (init : β)
    (f : β → α → GrindTacticM β) : GrindTacticM β :=
  arrFoldGrindGo xs f 0 init xs.size

private def filterUnassignedListGo (acc : List MVarId) : List MVarId → MetaM (List MVarId)
  | [] => return acc.reverse
  | m :: ms => do
    let acc' := if ← isAssignedMV m then acc else m :: acc
    filterUnassignedListGo acc' ms

@[noinline] private def filterUnassignedList (ms : List MVarId) : MetaM (List MVarId) :=
  filterUnassignedListGo [] ms

@[noinline] private def collectUnassignedMVarExprs (mvars : Array Expr) : MetaM (List MVarId) := do
  let acc ← arrFoldMeta mvars ([] : List MVarId) fun a mv => do
    let id := mv.mvarId!
    if ← isAssignedMV id then return a else return id :: a
  return acc.reverse

@[noinline] private def collectLCtxDeclsRev (lctx : LocalContext) : Array LocalDecl :=
  let ids := lctx.getFVarIds
  let n := ids.size
  let rec go (i : Nat) (acc : Array LocalDecl) : Nat → Array LocalDecl
    | 0 => acc
    | rem + 1 =>
      let idx := n - 1 - i
      if h : idx < ids.size then
        let acc' := match lctx.find? ids[idx] with | some d => acc.push d | none => acc
        go (i + 1) acc' rem
      else acc
  go 0 (Array.mkEmpty n) n

@[noinline] private def lctxHasFVar (lctx : LocalContext) (fv : FVarId) : Bool :=
  (lctx.find? fv).isSome

/-! ## Callee auto-framing (`fcall`) -/

@[noinline] private def formatCandNames (cands : Array (Name × Expr)) : MessageData :=
  MessageData.joinSep (arrFold cands ([] : List MessageData) (fun a p => m!"{p.1}" :: a)).reverse
    ", "

@[noinline] private def resolveCalleeHyp (Γ f : Expr) : MetaM Expr := do
  let decls := lctxDecls (← getLCtx)
  let cands ← arrFoldMeta decls (#[] : Array (Name × Expr)) fun acc d => do
    let ty ← instExpr d.type
    let ok ← forallTelescopeReducing ty fun _ concl => do
      let concl := concl.consumeMData
      unless concl.getAppNumArgs == 7 do return false
      unless ← withDepth (withReducible (isDefEq concl.getAppFn Γ)) do return false
      withDepth (withDefault (isDefEq (argAt concl 0) f))
    return if ok then acc.push (d.userName, d.toExpr) else acc
  match cands with
  | #[(_, e)] => return e
  | #[] => errMeta m!"fcall: no callee hypothesis for {f} in context"
  | _ =>
    errMeta m!"fcall: multiple callee hypotheses for {f} ({formatCandNames cands}); \
      pass one with `fcall h`"

private def betaReduceAllGo : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e0 =>
    let e := if e0.isApp && e0.getAppFn.isLambda then e0.headBeta else e0
    match e with
    | .app f a =>
      let f' := betaReduceAllGo fuel f
      let a' := betaReduceAllGo fuel a
      let r := if f' == f && a' == a then e else .app f' a'
      if r.isApp && r.getAppFn.isLambda then betaReduceAllGo fuel r.headBeta else r
    | .lam n d b bi =>
      let d' := betaReduceAllGo fuel d; let b' := betaReduceAllGo fuel b
      if d' == d && b' == b then e else .lam n d' b' bi
    | .forallE n d b bi =>
      let d' := betaReduceAllGo fuel d; let b' := betaReduceAllGo fuel b
      if d' == d && b' == b then e else .forallE n d' b' bi
    | .letE n t v b nd =>
      let t' := betaReduceAllGo fuel t; let v' := betaReduceAllGo fuel v
      let b' := betaReduceAllGo fuel b
      if t' == t && v' == v && b' == b then e else .letE n t' v' b' nd
    | .mdata m b =>
      let b' := betaReduceAllGo fuel b
      if b' == b then e else .mdata m b'
    | .proj s i b =>
      let b' := betaReduceAllGo fuel b
      if b' == b then e else .proj s i b'
    | _ => e

/-- Expand temporary `let _fcQ := contLam` inside a continuation goal and clear `_fcQ` so users
see the original `wp` continuation without duplicating `contLam` across `Exists`/`And` intros. -/
@[noinline] private def unfoldFcallQ (cg : MVarId) (qFv : FVarId) (contLam : Expr) :
    MetaM MVarId := do
  let qVar := Expr.fvar qFv
  let cg1 ← withMVarCtx cg do
    let ty0 ← instExpr (← cg.getType)
    let ty1 := (ty0.replace fun e => if e == qVar then some contLam else none).headBeta
    let ty2 := betaReduceAllGo 256 ty1
    if ty2 != ty0 then cg.replaceTargetDefEq ty2 else pure cg
  cg1.tryClear qFv

private def unfoldFcallQListGo (qFv : FVarId) (contLam : Expr) (acc : List MVarId) :
    List MVarId → MetaM (List MVarId)
  | [] => return acc.reverse
  | m :: ms => do unfoldFcallQListGo qFv contLam ((← unfoldFcallQ m qFv contLam) :: acc) ms

@[noinline] private def extractWpArgs (args : Array Expr)
    (roPsi? : Option (Expr × Option Expr)) : Expr × Expr × Expr × Expr × Expr :=
  match roPsi? with
  | none => (args[0]!, args[1]!, args[2]!, args[3]!, args[5]!)
  | some (_, none) => (args[1]!, args[2]!, args[3]!, args[4]!, args[6]!)
  | some (_, some _) => (args[1]!, args[3]!, args[4]!, args[5]!, args[7]!)

@[noinline] private def mkCallContLam (Γ rs Q X m bs k : Expr)
    (roPsi? : Option (Expr × Option Expr)) : MetaM Expr :=
  withLocalD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
      (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
    let mTy ← inferType m
    withLocalD `m' mTy fun m' => do
      let kr := (mkApp k r).headBeta
      let body := match roPsi? with
        | none => mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X kr m'
        | some (ro, none) =>
          mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, kr, m']
        | some (ro, some Ψ) =>
          mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, kr, m']
      mkLambdaFVars #[r, m'] body

@[noinline] private def mkCallHeadApp (baseName : String) (Γ : Expr)
    (roPsi? : Option (Expr × Option Expr)) (tailArgs : Array (Option Expr)) :
    MetaM (Expr × Expr) := do
  match roPsi? with
  | none =>
    let pf ← mkAppOptM (Name.mkStr3 "FC" "Head" ("head_wp_" ++ baseName)) (#[some Γ] ++ tailArgs)
    return (pf, mkConst ``LeanQbe.T.wp)
  | some (ro, none) =>
    let pf ← mkAppOptM (Name.mkStr3 "FC" "Head" ("head_wpRo_" ++ baseName))
      (#[some ro, some Γ] ++ tailArgs)
    return (pf, mkConst ``LeanQbe.T.wpRo)
  | some (ro, some Ψ) =>
    let pf ← mkAppOptM (Name.mkStr3 "FC" "Head" ("head_wpRoInd_" ++ baseName))
      (#[some ro, some Γ, some Ψ] ++ tailArgs)
    return (pf, mkConst ``LeanQbe.T.wpRoInd)

@[noinline] private def finishStepCallSiteMeta (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (vs : Expr) (hSpec : Expr) (roPsi? : Option (Expr × Option Expr)) :
    MetaM (MVarId × List MVarId × Expr × FVarId × Expr) := do
  let (Γ, rs, Q, X, m) := extractWpArgs args roPsi?
  let f := argAt callExpr 3; let as := argAt callExpr 4; let bs := argAt callExpr 5
  let cargs := argAt callExpr 6; let k := argAt callExpr 7; let hint := argAt callExpr 8
  let (hvs, contLam, contTy) ← withMVarCtx g do
    let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as cargs
    let hvs ← mkExpEq (← mkEqRefl vs) valsRaw vs
    let contLam ← mkCallContLam Γ rs Q X m bs k roPsi?
    pure (hvs, contLam, ← inferType contLam)
  let (qFv, g1) ← (← g.define `_fcQ contTy contLam).intro1P
  let qVar := Expr.fvar qFv
  withMVarCtx g1 do
    let mv ← mkFreshExprSyntheticOpaqueMVar (mkAppN Γ #[f, as, bs, vs, m, qVar, X])
    let tailArgs : Array (Option Expr) :=
      #[some rs, some Q, some X, some m, some as, some bs, some hint, some f,
        some cargs, some vs, some k, some hvs, some mv]
    let (pf, _) ← mkCallHeadApp "call" Γ roPsi? tailArgs
    assignMV g1 pf
    let subgoals ← filterUnassignedList (← mv.mvarId!.apply hSpec)
    let some gSpec := subgoals.head? | errMeta "fcall: spec lemma left no spec goal"
    return (gSpec, subgoals.tail, qVar, qFv, contLam)

@[noinline] private def normC0InCtx (g : MVarId) (e : Expr) : Sym.SymM Expr :=
  g.withContext (normC0Term e)

@[noinline] private def stepCallSite (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hSpec : Expr) (roPsi? : Option (Expr × Option Expr) := none) :
    Sym.SymM (MVarId × List MVarId × Expr × FVarId × Expr) := do
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) (argAt callExpr 4) (argAt callExpr 6)
  let vs ← normC0InCtx g valsRaw
  finishStepCallSiteMeta g args callExpr vs hSpec roPsi?

@[noinline] private def resolveTableHyp (Γ tbl : Expr) : MetaM Expr := do
  let decls := lctxDecls (← getLCtx)
  let cands ← arrFoldMeta decls (#[] : Array (Name × Expr)) fun acc d => do
    if d.isImplementationDetail then return acc
    let ty ← instExpr d.type
    let saved ← Meta.saveState
    let ok ← try
        let (_, _, concl) ← withReducible (forallMetaTelescopeReducing ty)
        let concl ← whnfR concl.consumeMData
        if !concl.isAppOfArity ``LeanQbe.T.Env.HasTable 5 then pure false
        else if !(← withDepth (withReducible (isDefEq (argAt concl 0) Γ))) then pure false
        else withDepth (withDefault (isDefEq (argAt concl 1) tbl))
      finally saved.restore
    return if ok then acc.push (d.userName, d.toExpr) else acc
  match cands with
  | #[(_, e)] => return e
  | #[] => errMeta m!"fcall_tbl: no table hypothesis for {tbl} in context"
  | _ =>
    errMeta m!"fcall_tbl: multiple table hypotheses for {tbl} ({formatCandNames cands}); \
      pass one with `fcall_tbl h`"

@[noinline] private def checkTableDefEq (a b : Expr) (what : String) : MetaM Unit := do
  unless ← isDefEq a b do
    errMeta m!"fcall_tbl: table hypothesis {what} does not match goal"

@[noinline] private def checkTableHypMatches (hTbl Γ tbl as bs : Expr) :
    MetaM (Array Expr × Expr) := do
  let (mvars, _, concl) ← withReducible (forallMetaTelescopeReducing (← inferType hTbl))
  let concl ← whnfR concl.consumeMData
  unless concl.isAppOfArity ``LeanQbe.T.Env.HasTable 5 do
    errMeta m!"fcall_tbl: hypothesis does not conclude `Env.HasTable`:{indentExpr concl}"
  checkTableDefEq (argAt concl 0) Γ "environment"
  checkTableDefEq (argAt concl 1) tbl "`CallTable`"
  checkTableDefEq (argAt concl 2) as "argument signature"
  checkTableDefEq (argAt concl 3) bs "return signature"
  return (mvars, ← instExpr (argAt concl 4))

@[noinline] private def finishStepCallTableMeta (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (vidx vs hTbl : Expr) (roPsi? : Option (Expr × Option Expr)) :
    MetaM (MVarId × List MVarId × Expr) := withMVarCtx g do
  let (Γ, rs, Q, X, m) := extractWpArgs args roPsi?
  let tbl := argAt callExpr 3; let as := argAt callExpr 4; let bs := argAt callExpr 5
  let idx := argAt callExpr 6; let cargs := argAt callExpr 7; let k := argAt callExpr 8
  let hidx ← mkExpEq (← mkEqRefl vidx)
    (mkApp2 (mkConst ``LeanQbe.T.Arg.val) (mkConst ``LeanQbe.T.i32) idx) vidx
  let hvs ← mkExpEq (← mkEqRefl vs) (mkApp2 (mkConst ``LeanQbe.T.vals) as cargs) vs
  let contLam ← mkCallContLam Γ rs Q X m bs k roPsi?
  let (mvars, specs) ← checkTableHypMatches hTbl Γ tbl as bs
  let hTblApp := mkAppN hTbl mvars
  let idxNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) vidx
  let targetsLen := mkApp2 (mkConst ``List.length [.zero]) (mkConst ``LeanQbe.T.Sym)
    (mkApp (mkConst ``LeanQbe.T.CallTable.targets) tbl)
  let mvLt ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[idxNat, targetsLen])
  let mvSpec ← mkFreshExprSyntheticOpaqueMVar (mkAppN specs #[idxNat, vs, m, contLam, X]).headBeta
  let tailArgs : Array (Option Expr) :=
    #[some rs, some Q, some X, some m, some as, some bs, some tbl, some specs,
      some idx, some vidx, some cargs, some vs, some k, some hidx, some hvs,
      some hTblApp, some mvLt, some mvSpec]
  let (pf, headC) ← mkCallHeadApp "callTable_hasTable" Γ roPsi? tailArgs
  assignMV g pf
  return (mvSpec.mvarId!, mvLt.mvarId! :: (← collectUnassignedMVarExprs mvars), headC)

@[noinline] private def stepCallTableSite (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hTbl : Expr) (roPsi? : Option (Expr × Option Expr) := none) :
    Sym.SymM (MVarId × List MVarId × Expr) := do
  let idxRaw := mkApp2 (mkConst ``LeanQbe.T.Arg.val) (mkConst ``LeanQbe.T.i32) (argAt callExpr 6)
  let vidx ← normC0InCtx g idxRaw
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) (argAt callExpr 4) (argAt callExpr 7)
  let vs ← normC0InCtx g valsRaw
  finishStepCallTableMeta g args callExpr vidx vs hTbl roPsi?

private def isStopSpecHead (cur : Expr) : Bool :=
  if cur.isForall then true
  else match cur.getAppFn.constName? with
    | some n =>
      n == ``Exists || n == ``And || n == ``ite || n == ``dite ||
        n == ``Std.ExtHashMap.sep || isWpHeadName n || isCoreSpatialName n
    | none => false

private def unfoldSpecHeadGo (cur : Expr) : Nat → MetaM Expr
  | 0 => return cur
  | fuel + 1 => do
    Core.checkSystem "fcall"
    if isStopSpecHead cur then return cur
    if ← FC.isSpatialHyp cur then return cur
    let curW ← whnfR cur
    if curW != cur then
      return ← unfoldSpecHeadGo curW.cleanupAnnotations.headBeta fuel
    match ← unfoldDefinition? cur with
    | some next => unfoldSpecHeadGo next.cleanupAnnotations.headBeta fuel
    | none => return cur

@[noinline] private def unfoldSpecHead (ty : Expr) : MetaM Expr :=
  withTransparency .default (unfoldSpecHeadGo ty.cleanupAnnotations.headBeta 16)

@[noinline] private def protectedSpatialHead (env : Environment) (n : Name) : IO Bool := do
  if isCoreSpatialName n || n == ``Std.ExtHashMap.sep || n == ``LeanQbe.T.FC.contains ||
      !(FC.frameProcExt.getEntries env n).isEmpty ||
      !(FC.targetProcExt.getEntries env n).isEmpty then
    return true
  return (← FC.protectedSpatialHeadHookRef.get) n

private def etaReduceMemLam (e : Expr) : Expr :=
  match e with
  | .lam _ _ (.app f (.bvar 0)) _ => if !f.hasLooseBVar 0 then f else e
  | _ => e

private def isCleanSpatialTreeGo : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, e0 => do
    let e := etaReduceMemLam e0.cleanupAnnotations.headBeta
    if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
      return (← isCleanSpatialTreeGo fuel e.appFn!.appArg!) &&
        (← isCleanSpatialTreeGo fuel e.appArg!)
    let fn := e.getAppFn
    if fn.isFVar || fn.isMVar then return true
    let some n := fn.constName? | return false
    if isCoreSpatialName n || (← FC.protectedSpatialHeadHookRef.get) n then return true
    if e.isLambda || e.isForall then return false
    FC.isHeapPredTy (← inferType e)

@[noinline] private def isCleanSpatialTree (e : Expr) : MetaM Bool :=
  isCleanSpatialTreeGo 64 e

@[noinline] private def mkSepEmpSimp? (fn lhs rhs : Expr) : MetaM (Option (Expr × Expr)) := do
  if lhs.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    let pf ← mkExpEq (← mkAppM ``Std.ExtHashMap.emp_sep #[rhs]) (mkApp2 fn lhs rhs) rhs
    return some (rhs, pf)
  if rhs.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    let pf ← mkExpEq (← mkAppM ``Std.ExtHashMap.sep_emp #[lhs]) (mkApp2 fn lhs rhs) lhs
    return some (lhs, pf)
  return none

@[noinline] private def mkBinCongrOpt (fn l r : Expr) (hl? hr? : Option Expr) :
    MetaM (Option Expr) := do
  match hl?, hr? with
  | none, none => pure none
  | some hl, none => some <$> mkCongrFun (← mkCongrArg fn hl) r
  | none, some hr => some <$> mkCongrArg (mkApp fn l) hr
  | some hl, some hr => some <$> mkCongr (← mkCongrArg fn hl) hr

@[noinline] private def tryMatchRegEqnRule (fnName : Name) (p : Expr) (rule : FC.RuleEntry) :
    MetaM (Option (Expr × Expr)) := do
  if rule.kind != .eqn || rule.lhsHead != fnName then return none
  withDepth do
    let (pf0, xs, body) ← FC.instRuleMeta rule.declName
    let some (_, lhs, rhs) := body.eq? | return none
    unless ← withReducible (isDefEq lhs p) do return none
    if arrAny (← arrFoldMeta xs #[] fun a x => do
        if ← isAssignedMV x.mvarId! then return a else return a.push x) (fun _ => true) then
      return none
    let rhs' := etaReduceMemLam (← instExpr rhs).headBeta
    unless ← isCleanSpatialTree rhs' do return none
    return some (rhs', ← instExpr pf0)

@[noinline] private def tryUnfoldNonRecSpatial? (env : Environment) (fnName : Name)
    (p0 p : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (.defnInfo di) := env.find? fnName | return none
  if di.all.length != 1 || (di.value.find? (·.isConstOf fnName)).isSome then return none
  unless ← FC.isHeapPredTy (← inferType p) do return none
  let some unf ← withDefault (unfoldDefinition? p) | return none
  let rhs' := etaReduceMemLam unf.cleanupAnnotations.headBeta
  if rhs' == p then return none
  unless ← isCleanSpatialTree rhs' do return none
  return some (rhs', ← mkExpEq (← mkEqRefl rhs') p0 rhs')

private def normSpatialPredGo (p0 : Expr) (depth : Nat) : Nat → MetaM (Expr × Option Expr)
  | 0 => return (p0, none)
  | fuel + 1 => do
    Core.checkSystem "fcall"
    let p := etaReduceMemLam p0.cleanupAnnotations.headBeta
    if p.getAppFn.isConstOf ``Std.ExtHashMap.sep && p.getAppNumArgs ≥ 2 then
      let fn := p.appFn!.appFn!; let l := p.appFn!.appArg!; let r := p.appArg!
      let (l', hl?) ← normSpatialPredGo l depth fuel
      let (r', hr?) ← normSpatialPredGo r depth fuel
      let pfLR? ← mkBinCongrOpt fn l r hl? hr?
      let pMid := if hl?.isNone && hr?.isNone then p else mkApp2 fn l' r'
      if let some (pSimp, hEmp) ← mkSepEmpSimp? fn l' r' then
        let pf ← FC.pGet (← FC.pTrans pfLR? (some hEmp)) p0
        return (pSimp, some (← mkExpEq pf p0 pSimp))
      match pfLR? with
      | none =>
        if p == p0 then return (p0, none)
        return (p, some (← mkExpEq (← mkEqRefl p) p0 p))
      | some pf => return (pMid, some (← mkExpEq pf p0 pMid))
    match depth with
    | 0 => return (p0, none)
    | d' + 1 =>
      let env ← getEnv
      let some fnName := p.getAppFn.constName? | return (p0, none)
      if ← protectedSpatialHead env fnName then return (p0, none)
      let rules := (FC.registryExt.getState env).rules
      let step? ← match ← arrFindSomeMeta rules (tryMatchRegEqnRule fnName p) with
        | some hit => pure (some hit)
        | none => tryUnfoldNonRecSpatial? env fnName p0 p
      let some (rhs', eq1) := step? | return (p0, none)
      let (rhs'', eq2?) ← normSpatialPredGo rhs' d' fuel
      let pf ← FC.pGet (← FC.pTrans (some eq1) eq2?) p0
      return (rhs'', some (← mkExpEq pf p0 rhs''))

@[noinline] private def normSpatialPred (depth : Nat) (p0 : Expr) : MetaM (Expr × Option Expr) :=
  normSpatialPredGo p0 depth 128

@[noinline] private def wrapSpecEq (e0 e' pf : Expr) : MetaM (Expr × Option Expr) := do
  return (e', some (← mkExpEq pf e0 e'))

@[noinline, nospecialize] private def normSpecDiteBranch (recFn : Expr → MetaM (Expr × Option Expr))
    (n : Name) (dom lam : Expr) : MetaM (Expr × Option Expr) :=
  withLocalD n dom fun h => do
    let (b', hb?) ← recFn (mkApp lam h).headBeta
    match hb? with
    | some hb => return (← mkLambdaFVars #[h] b', some (← mkLambdaFVars #[h] hb))
    | none => return (lam, none)

@[noinline] private def mkDiteReflLam (n : Name) (dom lam : Expr) : MetaM Expr :=
  withLocalD n dom fun h => do mkLambdaFVars #[h] (← mkEqRefl (mkApp lam h))

@[noinline, nospecialize] private def normSpecExists (recFn : Expr → MetaM (Expr × Option Expr))
    (e0 α p : Expr) : MetaM (Expr × Option Expr) := do
  let pLam ← match p with
    | .lam .. => pure p
    | _ => withLocalD `w α fun x => mkLambdaFVars #[x] (mkApp p x).headBeta
  let .lam n d b bi := pLam | return (e0, none)
  withLocalBind n bi d fun x => do
    let (b', hb?) ← recFn (b.instantiate1 x)
    let some hb := hb? | return (e0, none)
    let p' ← mkLambdaFVars #[x] b'
    let u ← getLevel α
    let pf ← mkAppOptM ``fc_exists_eq #[some α, some p, some p', some (← mkLambdaFVars #[x] hb)]
    wrapSpecEq e0 (mkApp2 (mkConst ``Exists [u]) α p') pf

@[noinline, nospecialize] private def normSpecIte (recFn : Expr → MetaM (Expr × Option Expr))
    (e0 e : Expr) : MetaM (Expr × Option Expr) := do
  let α := argAt e 0; let c := argAt e 1; let dec := argAt e 2
  let t := argAt e 3; let f := argAt e 4
  let (t', ht?) ← recFn t
  let (f', hf?) ← recFn f
  if ht?.isNone && hf?.isNone then return (e0, none)
  let ht ← match ht? with | some h => pure h | none => mkEqRefl t
  let hf ← match hf? with | some h => pure h | none => mkEqRefl f
  let pf ← mkAppOptM ``fc_ite_eq #[some α, some c, some dec, some t, some t', some f,
    some f', some ht, some hf]
  wrapSpecEq e0 (mkApp5 e.getAppFn α c dec t' f') pf

@[noinline, nospecialize] private def normSpecDite (recFn : Expr → MetaM (Expr × Option Expr))
    (e0 e : Expr) : MetaM (Expr × Option Expr) := do
  let α := argAt e 0; let c := argAt e 1; let dec := argAt e 2
  let tLam := argAt e 3; let fLam := argAt e 4
  let (t', ht?) ← normSpecDiteBranch recFn `hc c tLam
  let (f', hf?) ← normSpecDiteBranch recFn `hnc (mkNot c) fLam
  if ht?.isNone && hf?.isNone then return (e0, none)
  let ht ← match ht? with | some h => pure h | none => mkDiteReflLam `hc c tLam
  let hf ← match hf? with | some h => pure h | none => mkDiteReflLam `hnc (mkNot c) fLam
  let pf ← mkAppOptM ``fc_dite_eq #[some α, some c, some dec, some tLam, some t', some fLam,
    some f', some ht, some hf]
  wrapSpecEq e0 (mkApp5 e.getAppFn α c dec t' f') pf

@[noinline, nospecialize] private def normSpecForall (recFn : Expr → MetaM (Expr × Option Expr))
    (e0 : Expr) (n : Name) (d b : Expr) (bi : BinderInfo) : MetaM (Expr × Option Expr) := do
  if b.hasLooseBVar 0 then
    withLocalBind n bi d fun x => do
      let (b', hb?) ← recFn (b.instantiate1 x)
      let some hb := hb? | return (e0, none)
      let bLam0 ← mkLambdaFVars #[x] (b.instantiate1 x)
      let bLam' ← mkLambdaFVars #[x] b'
      let pf ← mkAppOptM ``fc_forall_eq
        #[some d, some bLam0, some bLam', some (← mkLambdaFVars #[x] hb)]
      wrapSpecEq e0 (← mkForallFVars #[x] b') pf
  else
    let normDom := d.isAppOfArity ``And 2 || d.isAppOfArity ``Exists 2 || (← FC.isSpatialHyp d)
    let (d', hd?) ← if normDom then recFn d else pure (d, none)
    let (b', hb?) ← recFn b
    if hd?.isNone && hb?.isNone then return (e0, none)
    let hd ← match hd? with | some h => pure h | none => mkEqRefl d
    let hb ← match hb? with | some h => pure h | none => mkEqRefl b
    let pf ← mkAppOptM ``fc_imp_eq #[some d, some d', some b, some b', some hd, some hb]
    wrapSpecEq e0 (Expr.forallE n d' b' bi) pf

private def normCallSpecPropGo : Nat → Expr → MetaM (Expr × Option Expr)
  | 0, e0 => return (e0, none)
  | fuel + 1, e0 => do
    let e := e0.cleanupAnnotations.headBeta
    if e.isAppOfArity ``Exists 2 then
      return ← normSpecExists (normCallSpecPropGo fuel) e0 (argAt e 0) (argAt e 1)
    if e.isAppOfArity ``And 2 then
      let a := argAt e 0; let b := argAt e 1
      let (a', ha?) ← normCallSpecPropGo fuel a
      let (b', hb?) ← normCallSpecPropGo fuel b
      let some pf ← mkBinCongrOpt (mkConst ``And) a b ha? hb? | return (e0, none)
      return ← wrapSpecEq e0 (mkApp2 (mkConst ``And) a' b') pf
    if e.isAppOfArity ``ite 5 && (argAt e 0).isProp then
      return ← normSpecIte (normCallSpecPropGo fuel) e0 e
    if e.isAppOfArity ``dite 5 && (argAt e 0).isProp then
      return ← normSpecDite (normCallSpecPropGo fuel) e0 e
    if let .letE n t v b nondep := e then
      return ← withLetDecl n t v (nondep := nondep) fun x => do
        let (b', hb?) ← normCallSpecPropGo fuel (b.instantiate1 x)
        let some hb := hb? | return (e0, none)
        wrapSpecEq e0 (← mkLetFVars #[x] b' (usedLetOnly := false))
          (← mkLetFVars #[x] hb (usedLetOnly := false))
    if let .forallE n d b bi := e then
      if isWpHead e.getAppFn then return (e0, none)
      return ← normSpecForall (normCallSpecPropGo fuel) e0 n d b bi
    if let some (pred, mem) ← FC.spatialView? e then
      let (pred', hP?) ← normSpatialPred 4 pred
      let some hP := hP? | return (e0, none)
      return ← wrapSpecEq e0 (mkApp pred' mem) (← mkCongrFun hP mem)
    return (e0, none)

@[noinline] private def normCallSpecGoal (gSpec : MVarId) (v2 : Bool := false) :
    Sym.SymM MVarId := gSpec.withContext do
  let ty0 ← instExpr (← gSpec.getType)
  let ty1 ← unfoldSpecHead ty0
  let dsimpMethods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch >> normC0Step false
  }
  let shared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty1)
  let ty2 ← Sym.dsimp shared (methods := dsimpMethods)
  let ty3 ← unfoldSpecHead ty2
  let ty4 ← if ty3 != ty2 then
      Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty3)) (methods := dsimpMethods)
    else pure ty2
  let mut curG ← if ty4 != ty0 then gSpec.replaceTargetDefEq ty4 else pure gSpec
  if v2 then
    curG ← withMVarCtx curG do
      let tyCur ← instExpr (← curG.getType)
      let (ty5, pf?) ← normCallSpecPropGo 64 tyCur
      if let some pf := pf? then
        if ty5 != tyCur then return ← curG.replaceTargetEq ty5 pf
      return curG
  return curG

private def isCallContGo (postHead : Expr) : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, ty => do
    let ty0 := ty.cleanupAnnotations.headBeta
    if ty0.getAppFn == postHead then return true
    let ty ← whnfR ty0
    if ty.isForall then
      forallTelescopeReducing ty fun _ body => isCallContGo postHead fuel body
    else if ty.isAppOfArity ``ite 5 || ty.isAppOfArity ``dite 5 then
      return (← isCallContGo postHead fuel (argAt ty 3)) ||
        (← isCallContGo postHead fuel (argAt ty 4))
    else if ty.isAppOfArity ``And 2 then
      return (← isCallContGo postHead fuel (argAt ty 0)) ||
        (← isCallContGo postHead fuel (argAt ty 1))
    else
      let fn := ty.getAppFn
      if isWpHead fn then return true
      return fn == postHead

@[noinline] private def isCallCont (postHead ty : Expr) : MetaM Bool :=
  isCallContGo postHead 32 ty

private def peelCallSpecGo (postHead : Expr) : Nat → Expr → FC.GrindContextM Expr
  | 0, ty => FC.withCtx (FC.newPure ty)
  | fuel + 1, ty => FC.withCtx do
    let ty := (← instExpr ty).cleanupAnnotations
    if ty.headBeta.getAppFn == postHead then
      return ← FC.newCont ty.headBeta
    let ty' ← whnfR ty
    if ty'.isAppOfArity ``Exists 2 then
      let α := argAt ty' 0; let p := argAt ty' 1
      let n := match p with | .lam n .. => n | _ => `w
      let w ← FC.newUnknown α n
      let body ← peelCallSpecGo postHead fuel (mkApp p w).headBeta
      let u ← getLevel α
      return mkApp4 (mkConst ``Exists.intro [u]) α p w body
    if ty'.isAppOfArity ``And 2 then
      let a := argAt ty' 0; let b := argAt ty' 1
      let pa ← peelCallSpecGo postHead fuel a
      let pb ← peelCallSpecGo postHead fuel b
      return mkApp4 (mkConst ``And.intro) a b pa pb
    if ← isCallCont postHead ty' then
      return ← FC.newCont ty'
    if let some (_, m) ← FC.spatialView? ty' then
      discard <| FC.ensureSC (← inferType m)
      let g ← FC.newUnknown ty' (kind := .syntheticOpaque)
      modify fun s => { s with tasks := s.tasks.push g.mvarId! }
      return g
    FC.newPure ty'

@[noinline] private def tryResolveIteGoal (g : Meta.Grind.Goal) : GrindTacticM Meta.Grind.Goal := do
  let ty := (← mvarType g.mvarId).cleanupAnnotations
  unless ty.isAppOfArity ``ite 5 do return g
  let α := argAt ty 0; let cond := argAt ty 1; let dec := argAt ty 2
  let tBranch := argAt ty 3; let eBranch := argAt ty 4
  let b ← saveState
  try
    let pickedRef ← IO.mkRef (none : Option (Expr × Expr))
    discard <| FC.runOn g {} do
      if let some hc ← FC.discharge? cond then
        let eq ← FC.withCtx <| mkAppOptM ``fc_ite_pos
          #[some α, some cond, some dec, some tBranch, some eBranch, some hc]
        pickedRef.set (some (tBranch, eq))
      else if let some hnc ← FC.discharge? (mkNot cond) then
        let eq ← FC.withCtx <| mkAppOptM ``fc_ite_neg
          #[some α, some cond, some dec, some tBranch, some eBranch, some hnc]
        pickedRef.set (some (eBranch, eq))
      return #[]
    let some (tgt, eq) ← pickedRef.get | errMeta "undecided"
    let m' ← withMVarCtx g.mvarId (g.mvarId.replaceTargetEq tgt eq)
    return { g with mvarId := m' }
  catch _ =>
    restoreState b
    return g

private def splitSepAtomsGo : Nat → Expr → Array Expr → Array Expr
  | 0, e, acc => acc.push e.consumeMData
  | fuel + 1, e0, acc =>
    let e := e0.consumeMData
    if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
      splitSepAtomsGo fuel e.appArg! (splitSepAtomsGo fuel e.appFn!.appArg! acc)
    else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc
    else acc.push e

@[noinline] private def splitSepAtomsStepper (e : Expr) : Array Expr :=
  splitSepAtomsGo 256 e #[]

@[noinline] private def isPrimitiveSpatialAtom (e : Expr) : IO Bool := do
  match e.getAppFn.constName? with
  | some n =>
    if isCoreSpatialName n then return true
    return (← FC.protectedSpatialHeadHookRef.get) n
  | none => return false

@[noinline] private def mkEmpFrameForType? (fTy : Expr) (arity : Nat) : MetaM (Option Expr) := do
  forallBoundedTelescope fTy (some arity) fun xs retTy => do
    if xs.size != arity then return none
    let .forallE _ memTy body _ ← whnfR retTy | return none
    if body.hasLooseBVar 0 || !body.isProp then return none
    let p0 := Expr.lam `m memTy (mkConst ``True) .default
    let se ← mkAppM ``Std.ExtHashMap.sep_emp #[p0]
    let some (_, lhs, _) := (← inferType se).eq? | return none
    return some (← mkLambdaFVars xs lhs.appArg!)

private def scoreHypAffinity (tgtAtoms sAtoms : Array Expr) : Nat :=
  arrFold tgtAtoms 0 fun sc t =>
    if t.getAppFn.isMVar then sc
    else arrFold sAtoms sc fun sc2 s => max sc2 (FC.affinity s t)

private def claimMatchingSrcGo (srcAtoms : Array Expr) (t : Expr) (claimed : Array Bool) (i : Nat) :
    Nat → Array Bool
  | 0 => claimed
  | rem + 1 =>
    if h : i < srcAtoms.size then
      if claimed[i]! then claimMatchingSrcGo srcAtoms t claimed (i + 1) rem
      else if FC.headName? srcAtoms[i] == FC.headName? t && FC.affinity srcAtoms[i] t ≥ 8 then
        claimed.set! i true
      else claimMatchingSrcGo srcAtoms t claimed (i + 1) rem
    else claimed

private def findHdrHint (srcAtoms : Array Expr) : Option Expr :=
  let rec go (i : Nat) : Nat → Option Expr
    | 0 => none
    | rem + 1 =>
      if h : i < srcAtoms.size then
        let s := srcAtoms[i]
        if s.isAppOfArity ``Eq 3 then
          let lhs := argAt s 1
          if lhs.isApp && lhs.appFn!.isApp && (lhs.appFn!.appArg!).isApp then
            let arg := lhs.appFn!.appArg!
            if arg.getAppNumArgs ≥ 1 then some arg.appArg!
            else go (i + 1) rem
          else go (i + 1) rem
        else go (i + 1) rem
      else none
  go 0 srcAtoms.size

private def checkTailArgsCompatGo (tArgs : Array Expr) (sTail : Subarray Expr)
    (hdrHint? : Option Expr) (k : Nat) (sc : Nat) : Nat → FC.GrindContextM (Option Nat)
  | 0 => return some sc
  | rem + 1 =>
    if hk : k < tArgs.size then do
      let ta ← instExpr tArgs[k]
      let sa := sTail[k]!
      if !ta.hasExprMVar then
        if ← isDefEq sa ta then
          checkTailArgsCompatGo tArgs sTail hdrHint? (k + 1) (sc + 10) rem
        else if (← FC.egraphEq? sa ta).isSome then
          checkTailArgsCompatGo tArgs sTail hdrHint? (k + 1) (sc + 8) rem
        else return none
      else
        let sc' := match hdrHint? with | some hh => if sa == hh then sc + 4 else sc | none => sc
        checkTailArgsCompatGo tArgs sTail hdrHint? (k + 1) sc' rem
    else return some sc

private def findStrictBestCand (cands : Array (Expr × Nat)) : Option Expr :=
  let (bestE?, _, tie) := arrFold cands (none, 0, false) fun (bE?, bSc, tied) (e, sc) =>
    if bE?.isNone || sc > bSc then (some e, sc, false)
    else if sc == bSc then (bE?, bSc, true)
    else (bE?, bSc, tied)
  if tie then none else bestE?

@[noinline] private def resolveOneExtraFrame (srcAtoms : Array Expr) (claimed : Array Bool)
    (hdrHint? : Option Expr) (tF : Expr) : FC.GrindContextM Unit := do
  let fMv := tF.getAppFn.mvarId!
  if ← isAssignedMV fMv then return
  let fTy ← FC.withCtx do instExpr (← inferType tF.getAppFn)
  let tArgs := appArgs tF
  let rec collectGo (i : Nat) (cands : Array (Expr × Nat)) :
      Nat → FC.GrindContextM (Array (Expr × Nat))
    | 0 => return cands
    | rem + 1 =>
      if h : i < srcAtoms.size then do
        let cands' ← do
          if claimed[i]! then pure cands
          else
            let s := srcAtoms[i]
            if (← isPrimitiveSpatialAtom s) || s.isFVar || s.isMVar ||
                s.getAppNumArgs < tArgs.size then pure cands
            else
              let sArgs := appArgs s
              let sPrefix := mkAppN s.getAppFn (sArgs[:sArgs.size - tArgs.size])
              let sTail := sArgs[sArgs.size - tArgs.size:]
              let compat? ← FC.withCtx <| withNewMCtxDepth do
                unless ← isDefEq (← inferType sPrefix) fTy do return none
                let sc0 := if sPrefix.isFVar then 2 else 1
                checkTailArgsCompatGo tArgs sTail hdrHint? 0 sc0 tArgs.size
              match compat? with
              | some sc => pure (cands.push (sPrefix, sc))
              | none => pure cands
        collectGo (i + 1) cands' rem
      else return cands
  let cands ← collectGo 0 #[] srcAtoms.size
  if cands.isEmpty then
    if let some empF ← FC.withCtx (mkEmpFrameForType? fTy tArgs.size) then
      discard <| FC.withCtx (isDefEq (mkMVar fMv) empF)
  else if let some win := findStrictBestCand cands then
    discard <| FC.withCtx (isDefEq (mkMVar fMv) win)

@[noinline] private def resolveCallExtraFrames? (gt : MVarId) (using? : Option Expr) :
    FC.GrindContextM Unit := do
  let goalTy ← mvarType gt
  let some (tgtPred, mem) ← FC.withCtx (FC.spatialView? goalTy) | return
  let tgtAtoms := splitSepAtomsStepper tgtPred
  let fAtoms ← arrFoldMeta tgtAtoms #[] fun acc t => do
    if t.getAppFn.isMVar && t.getAppNumArgs ≥ 1 then
      if !(← isAssignedMV t.getAppFn.mvarId!) then return acc.push t
    return acc
  if fAtoms.isEmpty then return
  let hyps0 ← FC.spatialHyps mem
  let hyps := match using? with
    | some u =>
      arrFold hyps0 #[] fun a h =>
        if h.pf == u || Expr.fvar h.fvarId == u then a.push h else a
    | none => hyps0
  let some firstHyp := hyps[0]? | return
  let bestHyp :=
    if hyps.size > 1 then
      (arrFold hyps (firstHyp, 0) fun (best, bestSc) hyp =>
        let pred := if hyp.isContains then hyp.ty.appArg! else hyp.ty.appFn!
        let sc := scoreHypAffinity tgtAtoms (splitSepAtomsStepper pred)
        if sc > bestSc then (hyp, sc) else (best, bestSc)).1
    else firstHyp
  let hypPred := if bestHyp.isContains then bestHyp.ty.appArg! else bestHyp.ty.appFn!
  let rawSrc := splitSepAtomsStepper hypPred
  let srcAtoms ← FC.withCtx <| arrFoldMeta rawSrc (Array.mkEmpty rawSrc.size) fun a e =>
    return a.push (← instExpr e)
  let claimed := arrFold tgtAtoms (Array.replicate srcAtoms.size false) fun cl t =>
    if t.getAppFn.isMVar then cl else claimMatchingSrcGo srcAtoms t cl 0 srcAtoms.size
  let hdrHint? := findHdrHint srcAtoms
  arrFoldGC fAtoms () fun () tF => resolveOneExtraFrame srcAtoms claimed hdrHint? tF

private def tryMatchHypProjFieldsGo (sName : Name) (body pf : Expr) (j : Nat) :
    Nat → MetaM (Option Expr)
  | 0 => return none
  | rem + 1 => do
    let projPf := Expr.proj sName j pf
    let projTy ← instExpr (← inferType projPf)
    if ← isProp projTy then
      if ← withReducible (isDefEq projTy body) then return some projPf
    tryMatchHypProjFieldsGo sName body pf (j + 1) rem

@[noinline] private def tryMatchHypOrProj1 (env : Environment) (body ty pf : Expr) :
    MetaM (Option Expr) := do
  if ← withReducible (isDefEq ty body) then return some pf
  let .const sName _ := ty.getAppFn | return none
  if !(isStructure env sName && !isClass env sName) then return none
  let ctor := getStructureCtor env sName
  if !(ctor.numFields ≤ 16 && arrAny (appArgs ty) (·.isFVar)) then return none
  tryMatchHypProjFieldsGo sName body pf 0 ctor.numFields

@[noinline] private def solveExistsFromLctx? (α p : Expr) : FC.GrindContextM (Option Expr) :=
  FC.commitWhenSomeF? <| FC.withCtx do
    let w ← mkFreshExprMVar α
    let body := (mkApp p w).headBeta
    let env ← getEnv
    let decls := lctxDecls (← getLCtx)
    arrFindSomeMeta decls fun d => do
      let dTy ← instExpr d.type
      if dTy.hasExprMVar then return none
      if !(← isProp dTy) then return none
      if ← FC.isSpatialHyp dTy then return none
      if let some bPf ← tryMatchHypOrProj1 env body dTy d.toExpr then
        let w' ← instExpr w
        unless w'.hasExprMVar do
          let u ← getLevel α
          return some (mkApp4 (mkConst ``Exists.intro [u]) α p w' bPf)
      return none

@[noinline] private def unfoldDefBeta (e : Expr) : MetaM Expr := do
  match ← withDefault (unfoldDefinition? e) with
  | some u => return u.headBeta
  | none => return e

@[noinline] private def solveSubsetForall? (propW : Expr) : FC.GrindContextM (Option Expr) := do
  let propU ← FC.withCtx (unfoldDefBeta propW)
  let .forallE n d (.forallE n2 memHyp body bi2) bi := propU | return none
  unless memHyp.isAppOfArity ``Membership.mem 5 && !body.hasLooseBVar 0 do return none
  let subListE := argAt memHyp 3
  let decls := lctxDecls (← FC.withCtx getLCtx)
  FC.withCtx <| arrFindSomeMeta decls fun ld => do
    let ldTy ← instExpr ld.type
    if ldTy.hasExprMVar then return none
    let .forallE _ _ (.forallE _ memHyp2 body2 _) _ ← unfoldDefBeta ldTy | return none
    unless memHyp2.isAppOfArity ``Membership.mem 5 && !body2.hasLooseBVar 0 do return none
    let supListE := argAt memHyp2 3
    let subPf? ← try
        pure (some (← mkDecideProof (← mkAppM ``HasSubset.Subset #[subListE, supListE])))
      catch _ => pure none
    let some hSub := subPf? | return none
    withLocalBind n bi d fun a =>
      withLocalBind n2 bi2 (memHyp.instantiate1 a) fun ha => do
        let b1 := body.instantiate1 a; let b2 := body2.instantiate1 a
        if b2 == b1 || (← withDepth (withReducible (isDefEq b2 b1))) then
          let lam ← mkLambdaFVars #[a, ha] (mkApp2 ld.toExpr a (mkApp2 hSub a ha))
          return some (← mkExpectedTypeHint lam propW)
        return none

private def solvePureGoalStructuralGo : Nat → Expr → FC.GrindContextM (Option Expr)
  | 0, prop => do
    let prop ← FC.withCtx (instExpr prop)
    if let some pf ← FC.discharge? prop then return some pf
    (← FC.fcallPureCloserHookRef.get) prop.cleanupAnnotations.headBeta
  | fuel + 1, prop => do
    Core.checkSystem "fcall"
    let prop ← FC.withCtx (instExpr prop)
    if let some pf ← FC.discharge? prop then return some pf
    let propW := prop.cleanupAnnotations.headBeta
    if propW.isAppOfArity ``And 2 then
      let a := argAt propW 0; let b := argAt propW 1
      if let some pa ← solvePureGoalStructuralGo fuel a then
        if let some pb ← solvePureGoalStructuralGo fuel b then
          return some (mkApp4 (mkConst ``And.intro) a b pa pb)
    if propW.isAppOfArity ``Exists 2 then
      if let some res ← solveExistsFromLctx? (argAt propW 0) (argAt propW 1) then
        return some res
    if !propW.hasExprMVar then
      if let some pf ← solveSubsetForall? propW then return some pf
    (← FC.fcallPureCloserHookRef.get) propW

@[noinline] private def solveCallPurePass (preTask : Bool) (taskMVars : Array MVarId) :
    FC.GrindContextM Bool := do
  let pures := (← get).pures
  arrFoldGC pures false fun progress p => do
    if ← isAssignedMV p then return progress
    let ty ← mvarType p
    if preTask then
      let mvs ← getMVarsNoDelayed ty
      if arrAny mvs (fun mv => arrAny taskMVars (· == mv)) then return progress
      if ty.hasExprMVar then
        if let some pf ← solvePureGoalStructuralGo 16 ty then
          assignMV p pf; return true
        return progress
    if let some pf ← solvePureGoalStructuralGo 16 ty then
      assignMV p pf; return true
    return progress

@[noinline] private def solveCallPureGoals (preTask : Bool) (taskMVars : Array MVarId) :
    FC.GrindContextM Unit := do
  if ← solveCallPurePass preTask taskMVars then
    discard <| solveCallPurePass preTask taskMVars

@[noinline] private def traceRepackFail (label : String) (e : Exception) : MetaM Unit := do
  trace[framecalc.repack] "{label}: {e.toMessageData}"

@[noinline, nospecialize] private def runRepackTry (cur : Meta.Grind.Goal) (cfg : FC.Config)
    (label : String) (act : FC.GrindContextM (Option (Expr × Expr))) :
    GrindTacticM (Option (Expr × Expr)) := do
  let b ← saveState
  try
    let decl ← cur.mvarId.getDecl
    let st : FC.FrameState := {
      lctx := decl.lctx, insts := decl.localInstances, egoal := cur, cfg
    }
    let (out?, _) ← cur.mvarId.withContext (act.run st)
    if out?.isNone then restoreState b
    return out?
  catch e =>
    traceRepackFail label e
    restoreState b
    return none

@[noinline] private def tryRepackStepsList (cur : Meta.Grind.Goal) (cfg : FC.Config)
    (d : LocalDecl) (dTy mem : Expr) (savedSteps : Array (Array FC.Step)) :
    GrindTacticM (Option (Expr × Expr)) := do
  let rec go (i : Nat) : Nat → GrindTacticM (Option (Expr × Expr))
    | 0 => return none
    | rem + 1 =>
      if h : i < savedSteps.size then do
        let steps := savedSteps[i]
        if steps.isEmpty then go (i + 1) rem
        else
          let out? ← runRepackTry cur cfg "repackPostHeap failed" do
            discard <| FC.ensureSC (← FC.withCtx (inferType mem))
            let pf' ← FC.withCtx (instExpr (← FC.repackIn steps d.toExpr))
            let ty' ← FC.withCtx do return (← instExpr (← inferType pf')).headBeta
            let residuals ← FC.closePures
            if !residuals.isEmpty || ty' == dTy then return none
            return some (pf', ty')
          match out? with
          | some pair => return some pair
          | none => go (i + 1) rem
      else return none
  go 0 savedSteps.size

@[noinline] private def tryRepackCarvesFallback (cur : Meta.Grind.Goal) (cfg : FC.Config)
    (baseProof dTy : Expr) (carves : Array (Expr × Expr × Expr)) :
    GrindTacticM (Option (Expr × Expr)) :=
  runRepackTry cur cfg "repackPostHeap ArrSet fallback failed" do
    let some (pf2, ty2) ← (← FC.postHeapMergeFallbackHookRef.get) baseProof carves | return none
    let (pf2, ty2) ← FC.withCtx do return (← instExpr pf2, ← instExpr ty2)
    if ty2 != dTy then return some (pf2, ty2)
    return none

@[noinline] private def installRepackedHypMeta (m0 : MVarId) (fid : FVarId) (pf' ty' : Expr)
    (v2 : Bool) : MetaM (MVarId × Array FVarId) := withMVarCtx m0 do
  let (mCur, tyCur, extracted) ←
    if v2 then
      let letTargets := (← FC.postHeapLetExtractHookRef.get) ty'
      arrFoldMeta letTargets (m0, ty', (#[] : Array FVarId)) fun (mc, tc, fvs) (lName, lVal) => do
        let lTy ← inferType lVal
        let lName' ← MonadQuotation.addMacroScope lName
        let (lFv, mIntroLet) ← (← mc.define lName' lTy lVal).intro1P
        let tc' := tc.replace fun sub => if sub == lVal then some (.fvar lFv) else none
        return (mIntroLet, tc', fvs.push lFv)
    else pure (m0, ty', #[])
  let (_, mIntro) ← (← mCur.assert `hm tyCur pf').intro1P
  let dIntro ← mIntro.getDecl
  let lctx' := dIntro.lctx.setKind fid .implDetail
  let mClean ← mkFreshExprMVarAt lctx' dIntro.localInstances dIntro.type
    .syntheticOpaque dIntro.userName
  assignMV mIntro mClean
  return (mClean.mvarId!, extracted)

@[noinline] private def hideExtractedLetFVarsMeta (m : MVarId) (extracted : Array FVarId) :
    MetaM MVarId := do
  if ← isAssignedMV m then return m
  let dNow ← m.getDecl
  let lctx' := arrFold extracted dNow.lctx fun lc fv =>
    if lctxHasFVar lc fv then lc.setKind fv .implDetail else lc
  let mClean ← mkFreshExprMVarAt lctx' dNow.localInstances dNow.type .syntheticOpaque dNow.userName
  assignMV m mClean
  return mClean.mvarId!

@[noinline] private def repackOneSpatialHyp (cur : Meta.Grind.Goal) (cfg : FC.Config)
    (savedSteps : Array (Array FC.Step)) (v2 : Bool) (carves : Array (Expr × Expr × Expr))
    (fid : FVarId) : GrindTacticM Meta.Grind.Goal := do
  let some d := (← cur.mvarId.getDecl).lctx.find? fid | return cur
  let dTy := (← instExpr d.type).headBeta
  let some (_, mem) ← withMVarCtx cur.mvarId (FC.spatialView? dTy) | return cur
  let mut repacked? ← tryRepackStepsList cur cfg d dTy mem savedSteps
  if v2 && !carves.isEmpty then
    let baseProof := match repacked? with | some (pf', _) => pf' | none => d.toExpr
    if let some pair ← tryRepackCarvesFallback cur cfg baseProof dTy carves then
      repacked? := some pair
  let some (pf', ty') := repacked? | return cur
  let preRepackLCtx := (← cur.mvarId.getDecl).lctx
  let (mNext, extractedLetFVs) ← installRepackedHypMeta cur.mvarId fid pf' ty' v2
  let mut cur := { cur with mvarId := mNext }
  if !extractedLetFVs.isEmpty then
    let dNext ← mNext.getDecl
    cur ← Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run' cur <|
      withLCtx dNext.lctx dNext.localInstances (FC.internaliseDecls dNext.lctx preRepackLCtx)
    cur := { cur with mvarId := ← hideExtractedLetFVarsMeta cur.mvarId extractedLetFVs }
  return cur

@[noinline] private def repackPostHeap (g : Meta.Grind.Goal) (parent : LocalContext)
    (savedSteps : Array (Array FC.Step)) (v2 : Bool := false)
    (carves : Array (Expr × Expr × Expr) := #[]) : GrindTacticM Meta.Grind.Goal := do
  if !arrAny savedSteps (fun s => !s.isEmpty) && (!v2 || carves.isEmpty) then return g
  let opts ← getOptions
  let cfg : FC.Config := {
    check := framecalc.check.get opts
    fastProp := framecalc.fastProp.get opts
  }
  let spatialFVars ← withMVarCtx g.mvarId do
    let decls := lctxDecls (← g.mvarId.getDecl).lctx
    arrFoldMeta decls #[] fun acc d => do
      if lctxHasFVar parent d.fvarId then return acc
      if ← FC.isSpatialHyp (← instExpr d.type) then return acc.push d.fvarId
      return acc
  arrFoldGrind spatialFVars g fun cur fid =>
    repackOneSpatialHyp cur cfg savedSteps v2 carves fid

private def mapListGrindGo {α β : Type} (f : α → GrindTacticM β) (acc : List β) :
    List α → GrindTacticM (List β)
  | [] => return acc.reverse
  | x :: xs => do mapListGrindGo f ((← f x) :: acc) xs

@[noinline, nospecialize] private def mapListGrind {α β : Type} (xs : List α)
    (f : α → GrindTacticM β) : GrindTacticM (List β) :=
  mapListGrindGo f [] xs

@[noinline] private def runFcallFrameEngine (g : Meta.Grind.Goal) (gSpec : MVarId)
    (postHead : Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext))
    (v2 : Bool) :
    GrindTacticM (List Meta.Grind.Goal × Nat × Array (Array FC.Step) ×
      Array (Expr × Expr × Expr)) := do
  let contCountRef ← IO.mkRef (0 : Nat)
  let savedStepsRef ← IO.mkRef (#[] : Array (Array FC.Step))
  let carvesRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let prevCarves ← FC.recordedArrSetCarvesRef.get
  if v2 then FC.recordedArrSetCarvesRef.set (some #[])
  let gs ← try
    FC.runOn { g with mvarId := gSpec } { using? } (pendingDecls? := pendingDecls?) do
      let sk ← peelCallSpecGo postHead 64 (← mvarType gSpec)
      let s ← get
      contCountRef.set s.conts.size
      arrFoldGC s.predEqs () fun () ge => FC.solvePredEq ge
      let taskMVars ←
        if v2 then
          let mvs ← arrFoldGC s.tasks (#[] : Array MVarId) fun acc gt => do
            let gtMVs ← getMVarsNoDelayed (← mvarType gt)
            return arrFold gtMVs acc fun a mv => if arrAny a (· == mv) then a else a.push mv
          solveCallPureGoals true mvs
          pure mvs
        else pure #[]
      let stepTraces ← arrFoldGC s.tasks (#[] : Array (Array FC.Step)) fun acc gt => do
        if v2 then resolveCallExtraFrames? gt using?
        let (_, steps) ← FC.solveTask gt (forceRank := v2)
        return acc.push steps
      if v2 then solveCallPureGoals false taskMVars
      savedStepsRef.set stepTraces
      return #[(gSpec, sk)]
  finally
    if v2 then
      if let some recorded ← FC.recordedArrSetCarvesRef.get then
        carvesRef.set recorded
    FC.recordedArrSetCarvesRef.set prevCarves
  return (gs, ← contCountRef.get, ← savedStepsRef.get, ← carvesRef.get)

@[noinline] private def finishFcallGoalPass (g : Meta.Grind.Goal) (parent : LocalContext)
    (gSpec : MVarId) (extraGoals : List MVarId) (postHead : Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext))
    (v2 : Bool) (normSpecV2 : Bool)
    (qInfo? : Option (FVarId × Expr) := none) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let gSpec ← Elab.Tactic.Grind.liftGrindM (normCallSpecGoal gSpec normSpecV2)
  let (gSpec, focusTokens) ← (← FC.preHeapFocusHookRef.get) gSpec
  let using? := match using? with
    | some (.fvar uid) =>
      match focusTokens.find? (·.oldFVarId == uid) with
      | some tok => some (.fvar tok.newFVarId)
      | none => using?
    | _ => using?
  let pendingDecls? ← match pendingDecls? with
    | some (_, _, known) =>
      if focusTokens.isEmpty then pure pendingDecls?
      else
        let d ← gSpec.getDecl
        pure (some (d.lctx, d.localInstances, known))
    | none => pure none
  let (gs, nConts, savedSteps, carves) ←
    runFcallFrameEngine g gSpec postHead using? pendingDecls? v2
  let contGoals := gs.take nConts
  let pureGoals := gs.drop nConts
  let finalConts ← mapListGrind contGoals fun cg => do
    let mUnfQ ← match qInfo? with
      | some (qFv, contLam) => unfoldFcallQ cg.mvarId qFv contLam
      | none => pure cg.mvarId
    let cg ← tryResolveIteGoal { cg with mvarId := mUnfQ }
    let (_, m1) ← cg.mvarId.intros
    let cg1 ← childGoal g parent m1
    let cg2 ← repackPostHeap cg1 parent savedSteps v2 carves
    if focusTokens.isEmpty then return cg2
    let mUnf ← (← FC.postHeapUnfocusHookRef.get) cg2.mvarId parent focusTokens
    return { cg2 with mvarId := mUnf }
  let pureGoals ← match qInfo? with
    | some (qFv, contLam) =>
      mapListGrind pureGoals fun pg =>
        return { pg with mvarId := ← unfoldFcallQ pg.mvarId qFv contLam }
    | none => pure pureGoals
  let extraGoals ← match qInfo? with
    | some (qFv, contLam) => unfoldFcallQListGo qFv contLam [] extraGoals
    | none => pure extraGoals
  let extraGrindGoals ← mapListGrind extraGoals (childGoal g parent)
  return finalConts ++ pureGoals ++ extraGrindGoals

/-- Two-pass `v2` finishing: try folded spec matching FIRST (`normSpecV2 := false`) so folded
`@ [framecalc]` predicates (`bvHdrMem`, `HeapMem`, `QqbarCtxPtrs`) are preserved in both pre and
post when already matching; only run `normCallSpecProp` (`*Mem` unfolding) if Pass 1 fails. -/
@[noinline] private def finishFcallGoal (g : Meta.Grind.Goal) (parent : LocalContext)
    (gSpec : MVarId) (extraGoals : List MVarId) (postHead : Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext)) (v2 : Bool)
    (qInfo? : Option (FVarId × Expr) := none) :
    GrindTacticM (List Meta.Grind.Goal) := do
  if !v2 then
    return ← finishFcallGoalPass g parent gSpec extraGoals postHead using? pendingDecls?
      false false qInfo?
  let saved ← saveState
  try
    finishFcallGoalPass g parent gSpec extraGoals postHead using? pendingDecls?
      true false qInfo?
  catch e =>
    if e.isInterrupt then throw e
    restoreState saved
    finishFcallGoalPass g parent gSpec extraGoals postHead using? pendingDecls?
      true true qInfo?

@[noinline] private def findWpCallGoal? (m : MVarId) :
    MetaM (Option (Array Expr × Expr × Option (Expr × Option Expr))) := withMVarCtx m do
  if let some (ra, ce) ← wpRoIndHead? m then return some (ra, ce, some (ra[0]!, some ra[2]!))
  if let some (ra, ce) ← wpRoHead? m then return some (ra, ce, some (ra[0]!, none))
  if let some (wa, ce) ← wpHead? m then return some (wa, ce, none)
  return none

@[noinline] public def runFcallGoalImpl (g : Meta.Grind.Goal) (spec? : Option Expr)
    (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let some (args, callExpr, roPsi?) ← findWpCallGoal? g.mvarId
    | errMeta "fcall: goal is not a `wp`/`wpRo`/`wpRoInd` `(.call …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.call 9 do
    errMeta "fcall: head expression is not a function call"
  let parent := (← g.mvarId.getDecl).lctx
  let Γ := if roPsi?.isSome then args[1]! else args[0]!
  let hSpec ← withMVarCtx g.mvarId do
    match spec? with | some h => pure h | none => resolveCalleeHyp Γ (argAt callExpr 3)
  let (gSpec, extraGoals, postHead, qFv, contLam) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallSite g.mvarId args callExpr hSpec roPsi?
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2
    (qInfo? := some (qFv, contLam))

@[noinline] public def runFcallTblGoalImpl (g : Meta.Grind.Goal) (tblSpec? : Option Expr)
    (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let some (args, callExpr, roPsi?) ← findWpCallGoal? g.mvarId
    | errMeta "fcall_tbl: goal is not a `wp`/`wpRo`/`wpRoInd` `(.callTable …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.callTable 9 do
    errMeta "fcall_tbl: head expression is not an indirect table call"
  let parent := (← g.mvarId.getDecl).lctx
  let Γ := if roPsi?.isSome then args[1]! else args[0]!
  let hTbl ← withMVarCtx g.mvarId do
    match tblSpec? with | some h => pure h | none => resolveTableHyp Γ (argAt callExpr 3)
  let (gSpec, extraGoals, postHead) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallTableSite g.mvarId args callExpr hTbl roPsi?
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2

@[noinline] public def runFcallIndGoalImpl (g : Meta.Grind.Goal) (spec? : Option Expr)
    (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let (args, callExpr) ← withMVarCtx g.mvarId do
    if let some (ra, ce) ← wpRoIndHead? g.mvarId then pure (ra, ce)
    else errMeta "fcall_ind: goal is not a `wpRoInd` `(.callInd …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.callInd 8 do
    errMeta "fcall_ind: head expression is not an indirect code-pointer call"
  let parent := (← g.mvarId.getDecl).lctx
  let Ψ := args[2]!
  let hSpec ← withMVarCtx g.mvarId do
    match spec? with
    | some h => pure h
    | none =>
      let fnPtr := FC.Head.reduceArgVal (mkConst ``LeanQbe.T.i64) (argAt callExpr 3)
      resolveIndHyp Ψ fnPtr
  let (gSpec, extraGoals, postHead) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallIndSite g.mvarId args callExpr hSpec (fun e => normC0Term e)
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2

/-! ## Pure-`MetaM` `O(N)` `SepCtx` Fast Path & Integrated `OomFrame` `{0, 1}` Handling -/

/-- Optional hook invoked on each `{0, 1}` OOM continuation branch after dead-branch pruning
(e.g. `OomFrame.upgradeAllMonoHyps`). -/
public initialize fcallOomPostHookRef : IO.Ref (MVarId → MetaM MVarId) ←
  IO.mkRef pure

@[noinline, nospecialize] private def withBoundedFcallHeartbeats {α : Type} (budget : Nat)
    (x : MetaM α) : MetaM (Option α) := do
  let saved ← Meta.saveState
  let cur ← IO.getNumHeartbeats
  let c ← readThe Core.Context
  let budgetRaw := budget * 1000
  let rem := if c.maxHeartbeats == 0 then budgetRaw
    else c.maxHeartbeats - min c.maxHeartbeats (cur - c.initHeartbeats)
  let cap := min rem budgetRaw
  if cap == 0 then return none
  try
    some <$> withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats := cur, maxHeartbeats := cap }) x
  catch e =>
    saved.restore
    if e.isInterrupt then throw e
    return none

/-- Pure-`MetaM` step of `wp`/`wpRo`/`wpRoInd` `.call` via `head_wp*_call` (ZERO `SymM`),
sharing the continuation behind `let _fcQ := contLam` so `Exists`/`And` peeling never duplicates
the remaining `wp` AST. -/
@[noinline] private def stepCallSitePure (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hSpec : Expr) (roPsi? : Option (Expr × Option Expr) := none) :
    MetaM (MVarId × List MVarId × Expr × FVarId × Expr) := do
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) (argAt callExpr 4) (argAt callExpr 6)
  finishStepCallSiteMeta g args callExpr (FC.Head.reduceSmall valsRaw) hSpec roPsi?

private def peelCallSpecPureGo (postHead : Expr)
    (contsRef spatialRef pureRef : IO.Ref (Array MVarId)) : Nat → Expr → MetaM Expr
  | 0, ty => do
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    pureRef.modify (·.push m.mvarId!)
    return m
  | fuel + 1, ty => do
    let ty := (← instExpr ty).cleanupAnnotations
    if ty.headBeta.getAppFn == postHead then
      let m ← mkFreshExprSyntheticOpaqueMVar ty.headBeta
      contsRef.modify (·.push m.mvarId!)
      return m
    let ty' ← whnfR ty
    if ty'.isAppOfArity ``Exists 2 then
      let α := argAt ty' 0; let p := argAt ty' 1
      let n := match p with | .lam n .. => n | _ => `w
      let w ← mkFreshExprMVar α .natural n
      let body ← peelCallSpecPureGo postHead contsRef spatialRef pureRef fuel (mkApp p w).headBeta
      let u ← getLevel α
      return mkApp4 (mkConst ``Exists.intro [u]) α p w body
    if ty'.isAppOfArity ``And 2 then
      let a := argAt ty' 0; let b := argAt ty' 1
      let pa ← peelCallSpecPureGo postHead contsRef spatialRef pureRef fuel a
      let pb ← peelCallSpecPureGo postHead contsRef spatialRef pureRef fuel b
      return mkApp4 (mkConst ``And.intro) a b pa pb
    let m ← mkFreshExprSyntheticOpaqueMVar ty'
    if ← isCallCont postHead ty' then contsRef.modify (·.push m.mvarId!)
    else if (← FC.spatialView? ty').isSome then spatialRef.modify (·.push m.mvarId!)
    else pureRef.modify (·.push m.mvarId!)
    return m

@[noinline] private def trySepCtxMatchOne (gt : MVarId) (sc : FC.SepCtx) (mem tgt0 : Expr)
    (hPf srcPred tgtPred : Expr) (hSrcEq? hTgtEq? : Option Expr) : MetaM (Option Bool) := do
  let saved ← Meta.saveState
  try
    match ← sc.provePermEq? srcPred tgtPred (allowReducible := true) (allowFrameMVar := true) with
    | none => saved.restore; return none
    | some permEq? =>
      let eqAll? ← FC.pTrans hSrcEq? (← FC.pTrans permEq? (← FC.pSymm hTgtEq?))
      let pf0 ← FC.castHeap hPf eqAll? mem
      let tgtInst ← instExpr tgt0
      let pf ← mkExpectedTypeHint pf0 tgtInst
      FC.checkKernelPfIfEnabled "fcall (SepCtx fast path)" pf tgtInst
      assignMV gt pf
      return some eqAll?.isSome
  catch _ =>
    saved.restore
    return none

@[noinline] private def collectSpatialCands (mem : Expr) (using? : Option Expr) :
    MetaM (Array (Expr × Expr)) := do
  let checkOne (pf ty : Expr) : MetaM (Option (Expr × Expr)) := do
    if let some (pred, m) ← FC.spatialView? (← instExpr ty).cleanupAnnotations then
      if m == mem || (← withDepth (withReducible (isDefEq m mem))) then
        return some (pf, pred)
    return none
  if let some u := using? then
    match ← checkOne u (← inferType u) with
    | some c => return #[c]
    | none => return #[]
  let revDecls := collectLCtxDeclsRev (← getLCtx)
  arrFoldMeta revDecls #[] fun acc d => do
    if d.isImplementationDetail || d.isAuxDecl then return acc
    match ← checkOne d.toExpr d.type with
    | some c => return acc.push c
    | none => return acc

/-- Try solving a spatial call precondition `gt` purely via `O(N)` `AC.lean` `SepCtx` permutation
(ZERO `Meta.Grind` spinup). Returns `(solved, unfoldedTarget, didPerm)`. -/
@[noinline] private def solveSpatialTaskViaSepCtx? (gt : MVarId) (using? : Option Expr)
    (v2 : Bool) : MetaM (Bool × Bool × Bool) := withMVarCtx gt do
  let tgt0 ← instExpr (← gt.getType)
  let some (tgtPred0, mem) ← FC.spatialView? tgt0.cleanupAnnotations | return (false, false, false)
  let sc ← FC.mkSepCtx (← inferType mem)
  let cands ← collectSpatialCands mem using?
  if cands.isEmpty then return (false, false, false)
  if let some didPerm ← arrFindSomeMeta cands fun (hPf, srcPred) =>
      trySepCtxMatchOne gt sc mem tgt0 hPf srcPred tgtPred0 none none then
    return (true, false, didPerm)
  if !v2 then return (false, false, false)
  let (tgtPred1, hTgt1?) ← normSpatialPred 4 tgtPred0
  if hTgt1?.isSome then
    if let some didPerm ← arrFindSomeMeta cands fun (hPf, srcPred) =>
        trySepCtxMatchOne gt sc mem tgt0 hPf srcPred tgtPred1 none hTgt1? then
      return (true, true, didPerm)
  if let some res ← arrFindSomeMeta cands fun (hPf, srcPred) => do
      let (srcPred1, hSrc1?) ← normSpatialPred 2 srcPred
      if hSrc1?.isSome then
        if let some didPerm ←
            trySepCtxMatchOne gt sc mem tgt0 hPf srcPred1 tgtPred1 hSrc1? hTgt1? then
          return some (true, hTgt1?.isSome, didPerm)
        if hTgt1?.isSome then
          if let some didPerm ←
              trySepCtxMatchOne gt sc mem tgt0 hPf srcPred1 tgtPred0 hSrc1? none then
            return some (true, false, didPerm)
      return none then
    return res
  return (false, false, false)

@[noinline] private def tryMatchUniqueLctxHyp (m : MVarId) (ty : Expr) : MetaM Bool := do
  let decls := lctxDecls (← getLCtx)
  let rec go (i : Nat) (cand? : Option LocalDecl) : Nat → MetaM (Option LocalDecl)
    | 0 => return cand?
    | rem + 1 =>
      if h : i < decls.size then do
        let d := decls[i]
        if d.isAuxDecl then go (i + 1) cand? rem
        else
          let dTy ← instExpr d.type
          if dTy.hasExprMVar then go (i + 1) cand? rem
          else if !(← isProp dTy) then go (i + 1) cand? rem
          else if ← FC.isSpatialHyp dTy then go (i + 1) cand? rem
          else
            let sProbe ← Meta.saveState
            let hit ← withReducible (isDefEq dTy ty)
            sProbe.restore
            if hit then
              if cand?.isSome then return none
              go (i + 1) (some d) rem
            else go (i + 1) cand? rem
      else return cand?
  if let some d ← go 0 none decls.size then
    if ← withReducible (isDefEq (← instExpr d.type) ty) then
      assignMV m d.toExpr; return true
  return false

private def tryClosePureTaskFastGo (m : MVarId) (fuel : Nat) : MetaM Bool := do
  if ← isAssignedMV m then return true
  let saved ← Meta.saveState
  let ok ← withMVarCtx m do
    let ty := (← mvarType m).cleanupAnnotations.headBeta
    if ty.hasExprMVar then return ← tryMatchUniqueLctxHyp m ty
    if ← withReducibleAndInstances m.assumptionCore then return true
    let sR ← Meta.saveState
    try withReducibleAndInstances m.refl; return true catch _ => sR.restore
    if ty.isConstOf ``True then assignMV m (mkConst ``True.intro); return true
    match fuel with
    | fuel' + 1 =>
      if ty.isAppOfArity ``And 2 then
        let a := argAt ty 0; let b := argAt ty 1
        let m1 ← mkFreshExprSyntheticOpaqueMVar a
        let m2 ← mkFreshExprSyntheticOpaqueMVar b
        if (← tryClosePureTaskFastGo m1.mvarId! fuel') &&
           (← tryClosePureTaskFastGo m2.mvarId! fuel') then
          assignMV m (mkApp4 (mkConst ``And.intro) a b m1 m2); return true
    | 0 => pure ()
    if let some pf ← proveClosedDecideKernel? ty then assignMV m pf; return true
    if ← FC.Wnf.tryCloseGoalTier1 m then return true
    let isArith := ty.eq?.isSome || ty.isAppOfArity ``Ne 3 ||
      ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4 ||
      ty.isAppOfArity ``GT.gt 4 || ty.isAppOfArity ``GE.ge 4
    if isArith then
      let okOm ← withBoundedFcallHeartbeats 15000 do
        FC.Wnf.runOmegaWithBounds m; return true
      if okOm.isSome && (← isAssignedMV m) then return true
    return false
  unless ok do saved.restore
  return ok

private def normValBitsExprGo : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
    if e.isAppOfArity ``LeanQbe.T.Val 1 && !e.appArg!.hasLooseBVars then
      let t ← withReducible (whnf e.appArg!)
      if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
        return mkApp (mkConst ``BitVec) t.appArg!
    match e with
    | .app f a =>
      let f' ← normValBitsExprGo fuel f; let a' ← normValBitsExprGo fuel a
      return if f' == f && a' == a then e else .app f' a'
    | .lam n d b bi =>
      let d' ← normValBitsExprGo fuel d; let b' ← normValBitsExprGo fuel b
      return if d' == d && b' == b then e else .lam n d' b' bi
    | .forallE n d b bi =>
      let d' ← normValBitsExprGo fuel d; let b' ← normValBitsExprGo fuel b
      return if d' == d && b' == b then e else .forallE n d' b' bi
    | .letE n t v b nd =>
      let t' ← normValBitsExprGo fuel t; let v' ← normValBitsExprGo fuel v
      let b' ← normValBitsExprGo fuel b
      return if t' == t && v' == v && b' == b then e else .letE n t' v' b' nd
    | .mdata m b =>
      let b' ← normValBitsExprGo fuel b
      return if b' == b then e else .mdata m b'
    | .proj s i b =>
      let b' ← normValBitsExprGo fuel b
      return if b' == b then e else .proj s i b'
    | _ => return e

/-- Pure-`MetaM` normalization of `Val (.bits n) → BitVec n` + `FC.Head.reduceSmall` on newly
introduced local declarations (no `SymM` / `Meta.Grind` spinup). -/
@[noinline] private def normNewDeclsPure (m0 : MVarId) (parent : LocalContext) : MetaM MVarId := do
  let decls := lctxDecls (← m0.getDecl).lctx
  arrFoldMeta decls m0 fun m d => do
    if lctxHasFVar parent d.fvarId then return m
    let (ty, ty2) ← withMVarCtx m do
      let ty ← instExpr d.type
      let ty1 := FC.Head.reduceSmall ty
      let ty2 ← if (ty1.find? (·.isConstOf ``LeanQbe.T.Val)).isSome then
          normValBitsExprGo 256 ty1
        else pure ty1
      return (ty, ty2)
    if ty2 != ty then
      if ← withMVarCtx m (withDepth (withDefault (isDefEq ty2 ty))) then
        return ← m.replaceLocalDeclDefEq d.fvarId ty2
    return m

/-- Resolve a top-level `ite` continuation goal purely from `lctx` without `Meta.Grind`. -/
@[noinline] private def tryResolveItePure (m : MVarId) : MetaM MVarId := withMVarCtx m do
  let ty := (← instExpr (← m.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``ite 5 do return m
  let α := argAt ty 0; let cond := argAt ty 1; let dec := argAt ty 2
  let tBranch := argAt ty 3; let eBranch := argAt ty 4
  let mPos ← mkFreshExprSyntheticOpaqueMVar cond
  if ← tryClosePureTaskFastGo mPos.mvarId! 8 then
    let eq ← mkAppOptM ``fc_ite_pos
      #[some α, some cond, some dec, some tBranch, some eBranch, some mPos]
    return ← m.replaceTargetEq tBranch eq
  let mNeg ← mkFreshExprSyntheticOpaqueMVar (mkNot cond)
  if ← tryClosePureTaskFastGo mNeg.mvarId! 8 then
    let eq ← mkAppOptM ``fc_ite_neg
      #[some α, some cond, some dec, some tBranch, some eBranch, some mNeg]
    return ← m.replaceTargetEq eBranch eq
  return m

@[noinline] private def finishFastContGoal (parent : LocalContext) (qFv : FVarId)
    (contLam : Expr) (didUnfoldTgt didPerm : Bool) (cg : MVarId) : TacticM (Option MVarId) := do
  let cg0 ← unfoldFcallQ cg qFv contLam
  let cg1 ← tryResolveItePure cg0
  let t := (← mvarType cg1).cleanupAnnotations
  if t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 || t.isLet then return none
  let (_, cg2) ← cg1.intros
  let cg3 ← normNewDeclsPure cg2 parent
  let cg4 ← splitNew cg3 parent
  let cg5 ←
    if didUnfoldTgt || didPerm then
      let decls := lctxDecls (← cg4.getDecl).lctx
      arrFoldMeta decls cg4 fun c d => do
        if lctxHasFVar parent d.fvarId || d.isLet then return c
        let dTy := (← instExpr d.type).cleanupAnnotations
        let some (pPred, dMem) ← withMVarCtx c (FC.spatialView? dTy) | return c
        if didUnfoldTgt then
          let unfRes? ← withMVarCtx c do
            let (pPred', hP?) ← normSpatialPred 4 pPred
            let some hP := hP? | return none
            return some (mkApp pPred' dMem, ← FC.castHeap d.toExpr (some hP) dMem)
          if let some (newTy, newPf) := unfRes? then
            let (_, gInt) ← (← c.assert `hm newTy newPf).intro1P
            return ← gInt.tryClear d.fvarId
        if didPerm && d.userName.hasMacroScopes then
          return ← c.rename d.fvarId `hm
        return c
    else pure cg4
  return some (← FC.Head.normStoppedGoal cg5)

@[noinline] private def closeFastPuresPass (pures : Array MVarId) : MetaM Bool :=
  arrFoldMeta pures false fun progressed p => do
    if ← isAssignedMV p then return progressed
    if ← tryClosePureTaskFastGo p 8 then return true
    return progressed

@[noinline] private def tryFcallSepCtxFastPathMeta? (g0 : MVarId) (spec? : Option Expr)
    (using? : Option Expr) (v2 : Bool) : TacticM (Option (List MVarId)) := do
  let saved ← Tactic.saveState
  try
    let some (args, callExpr, roPsi?) ← findWpCallGoal? g0 | do saved.restore; return none
    unless callExpr.isAppOfArity ``LeanQbe.T.Expr.call 9 do saved.restore; return none
    let parent := (← g0.getDecl).lctx
    let Γ := if roPsi?.isSome then args[1]! else args[0]!
    let hSpec ← withMVarCtx g0 do
      match spec? with | some h => pure h | none => resolveCalleeHyp Γ (argAt callExpr 3)
    let (gSpec0, extraGoals, postHead, qFv, contLam) ←
      stepCallSitePure g0 args callExpr hSpec roPsi?
    let gSpec ← withMVarCtx gSpec0 do
      let ty0 ← mvarType gSpec0
      let ty2 := FC.Head.reduceSmall (← unfoldSpecHead (FC.Head.reduceSmall (← unfoldSpecHead ty0)))
      if ty2 != ty0 then gSpec0.replaceTargetDefEq ty2 else pure gSpec0
    let contsRef ← IO.mkRef (#[] : Array MVarId)
    let spatialRef ← IO.mkRef (#[] : Array MVarId)
    let pureRef ← IO.mkRef (#[] : Array MVarId)
    let sk ← withMVarCtx gSpec do
      peelCallSpecPureGo postHead contsRef spatialRef pureRef 64 (← mvarType gSpec)
    assignMV gSpec sk
    let conts ← contsRef.get; let spatials ← spatialRef.get; let pures ← pureRef.get
    if conts.isEmpty then saved.restore; return none
    arrFoldMeta pures () fun () p => do
      let pTy ← mvarType p
      if pTy.hasExprMVar then
        let pMVs ← getMVarsNoDelayed pTy
        let overlap? ← arrFindSomeMeta spatials fun gt => do
          let gtMVs ← getMVarsNoDelayed (← mvarType gt)
          return if arrAny pMVs (fun mv => arrAny gtMVs (· == mv)) then some () else none
        if overlap?.isNone then discard <| tryClosePureTaskFastGo p 8
    let (allOk, didUnfoldTgt, didPerm) ←
      arrFoldMeta spatials (true, false, false) fun (okAcc, unfAcc, permAcc) gt => do
        if !okAcc then return (false, unfAcc, permAcc)
        let (ok, unf, perm) ← solveSpatialTaskViaSepCtx? gt using? v2
        return (ok, unfAcc || unf, permAcc || perm)
    unless allOk do saved.restore; return none
    if ← closeFastPuresPass pures then discard <| closeFastPuresPass pures
    let mctx ← getMCtx
    if arrAny pures (fun p => (mctx.getExprAssignmentCore? p).isNone) then
      saved.restore; return none
    if arrAny conts (fun cg =>
        match mctx.findDecl? cg with
        | some d => (instPure mctx d.type).hasExprMVar
        | none => false) then
      saved.restore; return none
    let finalConts? ← arrFoldTac conts (some ([] : List MVarId)) fun acc? cg => do
      let some acc := acc? | return none
      match ← finishFastContGoal parent qFv contLam didUnfoldTgt didPerm cg with
      | some cg' => return some (cg' :: acc)
      | none => return none
    let some finalContsRev := finalConts? | do saved.restore; return none
    let extraGoals ← unfoldFcallQListGo qFv contLam [] extraGoals
    return some (finalContsRev.reverse ++ extraGoals)
  catch e =>
    saved.restore
    if e.isInterrupt then throw e
    return none

/-! ### Integrated `{0, 1}` OOM Call Postprocessing (`OomFrame` Style A & Style B) -/

@[noinline] private def isBv64LitFcall (e : Expr) (n : Nat) : MetaM Bool := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then
    if let some v ← Meta.getNatValue? (argAt e 1) then return v == n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if (← whnfR (argAt e 0)).isAppOfArity ``BitVec 1 then
      if let some v ← Meta.getNatValue? (argAt e 1) then return v == n
  return false

@[noinline] private def matchRcEq01Fcall? (e : Expr) : MetaM (Option (Bool × Expr)) := do
  let some (_, lhs, rhs) := e.cleanupAnnotations.eq? | return none
  if ← isBv64LitFcall rhs 0 then return some (true, lhs)
  if ← isBv64LitFcall lhs 0 then return some (true, rhs)
  if ← isBv64LitFcall rhs 1 then return some (false, lhs)
  if ← isBv64LitFcall lhs 1 then return some (false, rhs)
  return none

@[noinline] private def isRc01DisjFcall (e : Expr) : MetaM Bool := do
  let e := e.cleanupAnnotations
  if !e.isAppOfArity ``Or 2 then return false
  let some (b1, r1) ← matchRcEq01Fcall? (argAt e 0) | return false
  let some (b2, r2) ← matchRcEq01Fcall? (argAt e 1) | return false
  if b1 == b2 then return false
  withDepth (isDefEq r1 r2)

@[noinline] private def trySpecEqImpPf (dom basePf : Expr) : MetaM (Option Expr) := do
  let some (_, l, r) := dom.cleanupAnnotations.eq? | return none
  if ← withDepth (isDefEq l r) then return some (mkApp basePf (← mkEqRefl l))
  return none

@[noinline] private def checkOomSpecAct? (fv : FVarId) : MetaM (Option (Name × Expr × Expr)) := do
  let some d := (← getLCtx).find? fv | return none
  let tyW := (← instExpr d.type).cleanupAnnotations
  if tyW.isAppOfArity ``And 2 then
    let a := argAt tyW 0; let b := argAt tyW 1
    if let .forallE _ dom1 _ _ := a.cleanupAnnotations then
      if let some pf ← trySpecEqImpPf dom1 (mkApp3 (mkConst ``And.left) a b (.fvar fv)) then
        return some (d.userName, ← inferType pf, pf)
    if let .forallE _ dom2 _ _ := b.cleanupAnnotations then
      if let some pf ← trySpecEqImpPf dom2 (mkApp3 (mkConst ``And.right) a b (.fvar fv)) then
        return some (d.userName, ← inferType pf, pf)
  if let .forallE _ dom _ _ := tyW then
    if let some pf ← trySpecEqImpPf dom (.fvar fv) then
      return some (d.userName, ← inferType pf, pf)
  return none

@[noinline] private def specializeOomPostHypsFcall (g0 : MVarId) (parent : LocalContext) :
    MetaM MVarId := do
  let decls := lctxDecls (← g0.getDecl).lctx
  let candFVs := arrFold decls #[] fun acc d =>
    if d.isImplementationDetail || lctxHasFVar parent d.fvarId then acc else acc.push d.fvarId
  arrFoldMeta candFVs g0 fun g fv => do
    let some (nm, pfTy, pf) ← withMVarCtx g (checkOomSpecAct? fv) | return g
    let (newFv, gInt) ← (← g.assert nm pfTy pf).intro1P
    let g1 ← try gInt.clear fv catch _ => pure gInt
    if let some dNew := (← g1.getDecl).lctx.find? newFv then
      if (← instExpr dNew.type).isAppOfArity ``And 2 then
        let gs ← g1.cases newFv
        if let some sg := gs[0]? then return sg.mvarId
    return g1

@[noinline] private def substEqFVarSafe (g : MVarId) (eqFv : FVarId) : MetaM MVarId := do
  try return (← substCore g eqFv (symm := false) (tryToSkip := false)).2
  catch _ =>
    try return (← substCore g eqFv (symm := true) (tryToSkip := false)).2
    catch _ => return g

@[noinline] private def processStyleABranchTac (postHook : MVarId → MetaM MVarId)
    (gB0 : MVarId) : TacticM (MVarId × Option Bool) := do
  let parentB := (← gB0.getDecl).lctx
  let (newIds, gB1) ← gB0.intros
  let (gB, isZero?) ← arrFoldMeta newIds (gB1, (none : Option Bool)) fun (cur, z?) fid => do
    let eqInfo? ← withMVarCtx cur do
      let some d := (← getLCtx).find? fid | return none
      let dTy ← instExpr d.type
      match ← matchRcEq01Fcall? dTy with
      | some (z, rcE) => return some (z, rcE.isFVar)
      | none =>
        if let some (_, la, ra) := unwrapNe? dTy then
          if (← isBv64LitFcall ra 0) || (← isBv64LitFcall la 0) then return some (false, false)
        return none
    match eqInfo? with
    | some (z, canSubst) =>
      let z?' := if z?.isNone then some z else z?
      let cur' ← if canSubst then substEqFVarSafe cur fid else pure cur
      return (cur', z?')
    | none => return (cur, z?)
  let gB ← match ← stepOomGuardPrune? gB with | some gP => pure gP | none => pure gB
  let gB ← splitNew gB parentB
  let gB ← postHook gB
  return (← FC.Head.normStoppedGoal gB, isZero?)

@[noinline] private def finishOomFailBranch (gFail gOk : MVarId)
    (failTac : TSyntax ``Parser.Tactic.tacticSeq) : TacticM (List MVarId) := do
  setGoals [gFail]
  evalTactic failTac
  return (← getUnsolvedGoals) ++ [gOk]

@[noinline] private def applyStyleBOomPostTac (gCont : MVarId) (parent : LocalContext)
    (postHook : MVarId → MetaM MVarId) : TacticM (MVarId × MVarId) := do
  let h01Fv? ← withMVarCtx gCont do
    let revDecls := collectLCtxDeclsRev (← getLCtx)
    arrFindSomeMeta revDecls fun d => do
      if d.isImplementationDetail || lctxHasFVar parent d.fvarId then return none
      if ← isRc01DisjFcall (← instExpr d.type) then return some d.fvarId
      return none
  let some h01Fv := h01Fv?
    | errMeta "fcall! (on_fail): could not find `{0, 1}` return disjunction or Style-A branch pair"
  let subgoals ← gCont.cases h01Fv
  if subgoals.size != 2 then
    errMeta "fcall! (on_fail): splitting `rc = 0#64 ∨ rc = 1#64` did not produce 2 goals"
  let (gZero?, gOne?) ← arrFoldTac subgoals (none, none) fun (gz?, go?) sg => do
    let eqFv := sg.fields[0]!.fvarId!
    let isZero ← withMVarCtx sg.mvarId do
      match ← matchRcEq01Fcall? (← instExpr (← eqFv.getDecl).type) with
      | some (z, _) => pure z
      | none => errMeta "fcall! (on_fail): unexpected branch hypothesis"
    let gB ← substEqFVarSafe sg.mvarId eqFv
    let gB ← match ← stepOomGuardPrune? gB with | some gP => pure gP | none => pure gB
    let gB ← specializeOomPostHypsFcall gB parent
    let gB ← postHook gB
    let gB ← FC.Head.normStoppedGoal gB
    return if isZero then (some gB, go?) else (gz?, some gB)
  let some gZero := gZero? | errMeta "fcall! (on_fail): missing `rc = 0#64` branch"
  let some gOne := gOne? | errMeta "fcall! (on_fail): missing `rc = 1#64` branch"
  return (gZero, gOne)

/-- Integrated `OomFrame` `{0, 1}` fallible-call postprocessor for `fcall!`. -/
@[noinline] private def applyFcallOomPost (gCont : MVarId) (parent : LocalContext)
    (onFail? : Option (TSyntax ``Parser.Tactic.tacticSeq)) : TacticM (List MVarId) := do
  let postHook ← fcallOomPostHookRef.get
  let tgtW := (← mvarType gCont).cleanupAnnotations
  if tgtW.isAppOfArity ``And 2 then
    let isContPair ← withMVarCtx gCont do
      return (← isCallCont (mkConst ``LeanQbe.T.wp) (argAt tgtW 0)) &&
        (← isCallCont (mkConst ``LeanQbe.T.wp) (argAt tgtW 1))
    if isContPair then
      let [g1, g2] ← gCont.apply (mkConst ``And.intro) | return [gCont]
      let (b1, z1?) ← processStyleABranchTac postHook g1
      let (b2, z2?) ← processStyleABranchTac postHook g2
      match onFail? with
      | none => return [b1, b2]
      | some failTac =>
        let (gFail, gOk) := match z1?, z2? with
          | some true, _ => (b1, b2)
          | _, some true => (b2, b1)
          | some false, _ => (b2, b1)
          | _, some false => (b1, b2)
          | _, _ => (b2, b1)
        return ← finishOomFailBranch gFail gOk failTac
  let some failTac := onFail? | return [gCont]
  let (gZero, gOne) ← applyStyleBOomPostTac gCont parent postHook
  finishOomFailBranch gZero gOne failTac

@[noinline] public def runGrindFcallImpl (h u : Option Term) (v2 : Bool)
    (tbl : Bool := false) (ind : Bool := false)
    (onFail? : Option (TSyntax ``Parser.Tactic.tacticSeq) := none)
    (explicitV2 : Bool := false) :
    GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let (spec?, using?) ← g.mvarId.withContext do
    let s ← match h with | some x => some <$> FC.elabUsing x | none => pure none
    let us ← match u with | some x => some <$> FC.elabUsing x | none => pure none
    return (s, us)
  let res ← if ind then runFcallIndGoalImpl g spec? using? (v2 := v2)
            else if tbl then runFcallTblGoalImpl g spec? using? (v2 := v2)
            else runFcallGoalImpl g spec? using? (v2 := v2)
  if onFail?.isSome || explicitV2 then
    if let some firstG := res.head? then
      let postMs ← Tactic.run firstG.mvarId do
        setGoals (← applyFcallOomPost (← getMainGoal) parent onFail?)
      let postGs ← mapListGrind postMs (childGoal g parent)
      Elab.Tactic.Grind.replaceMainGoal (postGs ++ res.tail)
      return
  Elab.Tactic.Grind.replaceMainGoal res

@[noinline] public def runTacFcallImpl (h u : Option Term) (v2 : Bool)
    (tbl : Bool := false) (ind : Bool := false)
    (onFail? : Option (TSyntax ``Parser.Tactic.tacticSeq) := none)
    (explicitV2 : Bool := false) :
    TacticM Unit := do
  let gs0 ← getUnsolvedGoals
  let some g := gs0.head? | throwNoGoalsToBeSolved
  let restGoals := gs0.tail
  let decl ← g.getDecl
  let parent := decl.lctx
  let (spec?, using?) ← g.withContext do
    let s ← match h with | some x => some <$> FC.elabUsing x | none => pure none
    let us ← match u with | some x => some <$> FC.elabUsing x | none => pure none
    return (s, us)
  let fast? ← if explicitV2 && !tbl && !ind then tryFcallSepCtxFastPathMeta? g spec? using? v2
              else pure none
  let residual ← match fast? with
    | some gs => pure gs
    | none =>
      let p := some (decl.lctx, decl.localInstances, {})
      FC.runIsolated g fun eg => do
        let gs ← if ind then runFcallIndGoalImpl { eg with mvarId := g } spec? using? p v2
                 else if tbl then runFcallTblGoalImpl { eg with mvarId := g } spec? using? p v2
                 else runFcallGoalImpl { eg with mvarId := g } spec? using? p v2
        return gs.map (·.mvarId)
  if onFail?.isSome || explicitV2 then
    if let some firstM := residual.head? then
      let postMs ← applyFcallOomPost firstM parent onFail?
      setGoals (postMs ++ residual.tail ++ restGoals)
      return
  setGoals (residual ++ restGoals)

end FC.C0Stepper

end
