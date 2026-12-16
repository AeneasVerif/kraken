/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLensCmdTactics

/-!
# `StateLens` Focus/Unfocus, Context Boxing, & `c0_state_lens!` Engine (`StateLensTactics`)
Internal `meta` implementation of `focus_slice`, `unfocus_slice`, `fbox_ctx`, `funbox_ctx`,
`@[frameproc]`/`@[frametproc]` `Ws` handlers, and `c0_state_lens!`, imported via private
`meta import` by `LeanQbe.T.Logic.FrameCalcExt.StateLens` so compiled IR stays out of
`StateLens.olean`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.FC.Ext
open Std Std.ExtHashMap LeanQbe.T

meta section
open Lean Elab Meta Tactic
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)

public def isWsProtectedName (n : Name) : Bool :=
  n == ``Ws.At || n == ``Ws.Rest || n == ``Ws.Sub || n == ``Ws.sepL
private def isPrimitiveHeadName (n : Name) : Bool :=
  n == `LeanQbe.T.bytes || n == `LeanQbe.T.region || n == `LeanQbe.T.cell ||
  n == `LeanQbe.T.cell64 || n == `LeanQbe.T.array || n == `LeanQbe.T.array64 ||
  n == ``Eq || n == ``Std.ExtHashMap.sep || n == ``Std.ExtHashMap.emp

-- Compact pure `Expr` / `Meta` / error helpers (avoid `throwError` & `PersistentHashMap` bloat)
@[noinline] private def argAt (e : Lean.Expr) (i : Nat) : Lean.Expr := e.getArg! i
@[noinline] private def mkPropHint (pf ty : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``id [.zero]) ty pf
@[noinline] private def instM (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  modifyGet fun s => let (r, mctx) := Lean.instantiateMVarsCore s.mctx e; (r, { s with mctx })
@[noinline] private def assignM (m : MVarId) (v : Lean.Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx m v }
@[noinline] private def isDefEqNew (a b : Lean.Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth (isDefEq a b)
@[noinline] private def isDefEqRed (a b : Lean.Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth (withReducible (isDefEq a b))
@[noinline] private def isDefEqDef (a b : Lean.Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth (withDefault (isDefEq a b))
@[noinline] private def failMsg {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) msg)
@[noinline] private def failStr {α : Type} (s : String) : MetaM α :=
  failMsg (MessageData.ofFormat s)
@[noinline] private def failExpr {α : Type} (p : String) (e : Lean.Expr) (s : String := "") :
    MetaM α :=
  let m := MessageData.ofFormat p ++ MessageData.ofExpr e
  failMsg (if s.isEmpty then m else m ++ MessageData.ofFormat s)
@[noinline] private def failNm {α : Type} (p : String) (n : Name) (s : String := "") :
    MetaM α :=
  failStr (p ++ n.toString ++ s)
@[noinline] private def optApp (fn : Name) (xs : Array Lean.Expr) : MetaM Lean.Expr :=
  mkAppOptM fn (xs.map some)
@[noinline] private def mkHintEq (lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  return mkPropHint (← mkEqRefl rhs) (← mkEq lhs rhs)
@[noinline] private def wsArgs5 (e : Lean.Expr) :
    Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr :=
  (argAt e 0, argAt e 1, argAt e 2, argAt e 3, argAt e 4)
@[noinline] private def wsAtArgs (e : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ι := argAt e 0
  return (ι, argAt e 1, ← synthInstance (← mkAppM ``DecidableEq #[ι]), argAt e 2, argAt e 3)
@[noinline] private def liftGrindMVar (k : MVarId → TermElabM MVarId) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g (← g.mvarId.getDecl).lctx
    [← k g.mvarId])

-- 1-arg `BaseIO` monad compression for `MetaM` (`MFast`) and `GrindContextM` (`GFast`).
private abbrev MEnv :=
  Meta.Context × IO.Ref Meta.State × Core.Context × IO.Ref Core.State × IO.Ref (Option Exception)
private abbrev MFast := ReaderT MEnv BaseIO
@[inline] private def mCtx (e : MEnv) := e.1
@[inline] private def mSt (e : MEnv) := e.2.1
@[inline] private def mCCtx (e : MEnv) := e.2.2.1
@[inline] private def mCSt (e : MEnv) := e.2.2.2.1
@[inline] private def mErr (e : MEnv) := e.2.2.2.2
@[noinline, nospecialize] private def runMFast {α : Type} (k : MFast α) : MetaM α :=
  fun mc ms cc cs => do
    let errRef ← IO.mkRef (none : Option Exception)
    let r ← k (mc, ms, cc, cs, errRef)
    if let some ex ← errRef.get then throw ex
    return r
@[noinline, nospecialize] private def liftMF {α : Type} [Inhabited α] (act : MetaM α) :
    MFast α := fun e => do
  if (← (mErr e).get).isSome then return default
  match ← (act (mCtx e) (mSt e) (mCCtx e) (mCSt e)).toBaseIO with
  | .ok a => return a
  | .error ex => (mErr e).set (some ex); return default
@[noinline] private def instMF (x : Lean.Expr) : MFast Lean.Expr := fun e => do
  if !x.hasMVar then return x
  let ms ← (mSt e).get
  let (r, mctx) := Lean.instantiateMVarsCore ms.mctx x
  (mSt e).set { ms with mctx }; return r
@[noinline] private def assignMF (id : MVarId) (val : Lean.Expr) : MFast Unit := fun e => do
  if (← (mErr e).get).isSome then return ()
  let ms ← (mSt e).get
  (mSt e).set { ms with mctx := Lean.assignExp ms.mctx id val }
@[noinline] private def optAppMF (fn : Name) (xs : Array Lean.Expr) : MFast Lean.Expr :=
  liftMF (optApp fn xs)
@[noinline] private def isDefEqNewMF (a b : Lean.Expr) : MFast Bool := liftMF (isDefEqNew a b)
@[noinline] private def isDefEqRedMF (a b : Lean.Expr) : MFast Bool := liftMF (isDefEqRed a b)
@[noinline] private def isDefEqDefMF (a b : Lean.Expr) : MFast Bool := liftMF (isDefEqDef a b)
@[noinline] private def failMF {α : Type} [Inhabited α] (s : String) : MFast α := fun e => do
  if (← (mErr e).get).isNone then
    (mErr e).set (some (.error (mCCtx e).ref (MessageData.ofFormat s)))
  return default
private abbrev GEnv :=
  IO.Ref FC.FrameState × Elab.Tactic.Grind.Context × IO.Ref Elab.Tactic.Grind.State ×
  Elab.Term.Context × IO.Ref Elab.Term.State × Meta.Context × IO.Ref Meta.State ×
  Core.Context × IO.Ref Core.State × IO.Ref (Option Exception)
private abbrev GFast := ReaderT GEnv BaseIO
@[noinline, nospecialize] private def runGFast {α : Type} (k : GFast α) : FC.GrindContextM α :=
  fun fsRef gCtx gSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let r ← k (fsRef, gCtx, gSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef)
    if let some ex ← errRef.get then throw ex
    return r
@[noinline, nospecialize] private def liftG {α : Type} [Inhabited α]
    (act : FC.GrindContextM α) : GFast α := fun e => do
  if (← e.2.2.2.2.2.2.2.2.2.get).isSome then return default
  match ← (act e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1
      e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1).toBaseIO with
  | .ok a => return a
  | .error ex => e.2.2.2.2.2.2.2.2.2.set (some ex); return default
@[noinline, nospecialize] private def withCtxG {α : Type} [Inhabited α]
    (act : FC.GrindContextM α) : GFast α := liftG (FC.withCtx act)
@[noinline] private def arrHas {α : Type} [BEq α] (arr : Array α) (x : α) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | rem + 1, i => if h : i < arr.size then (arr[i] == x) || go rem (i + 1) else false
  go arr.size 0
@[noinline, nospecialize] private def foldIdxM {α β : Type} (xs : Array α) (init : β)
    (f : Nat → α → β → MetaM β) : MetaM β :=
  let rec go : Nat → Nat → β → MetaM β
    | 0, _, acc => return acc
    | rem + 1, i, acc => do
      if h : i < xs.size then go rem (i + 1) (← f i xs[i] acc) else return acc
  go xs.size 0 init
@[noinline, nospecialize] private def findIdxM {α β : Type} (xs : Array α)
    (f : Nat → α → MetaM (Option β)) : MetaM (Option β) :=
  let rec go : Nat → Nat → MetaM (Option β)
    | 0, _ => return none
    | rem + 1, i => do
      if h : i < xs.size then
        if let some r ← f i xs[i] then return some r else go rem (i + 1)
      else return none
  go xs.size 0
@[noinline, nospecialize] private def foldRevIdxM {α β : Type} (xs : Array α) (init : β)
    (f : Nat → α → β → MetaM β) : MetaM β :=
  let rec go : Nat → β → MetaM β
    | 0, acc => return acc
    | rem + 1, acc => do
      if h : rem < xs.size then go rem (← f rem xs[rem] acc) else return acc
  go xs.size init
@[noinline, nospecialize] private def foldIdxMF {α β : Type} (xs : Array α) (init : β)
    (f : Nat → α → β → MFast β) : MFast β :=
  let rec go : Nat → Nat → β → MFast β
    | 0, _, acc => return acc
    | rem + 1, i, acc => do
      if h : i < xs.size then go rem (i + 1) (← f i xs[i] acc) else return acc
  go xs.size 0 init
@[noinline, nospecialize] private def findIdxMF {α β : Type} (xs : Array α)
    (f : Nat → α → MFast (Option β)) : MFast (Option β) :=
  let rec go : Nat → Nat → MFast (Option β)
    | 0, _ => return none
    | rem + 1, i => do
      if h : i < xs.size then
        if let some r ← f i xs[i] then return some r else go rem (i + 1)
      else return none
  go xs.size 0
@[noinline] private def mkMemE (xs x : Lean.Expr) : MetaM Lean.Expr :=
  mkAppM ``Membership.mem #[xs, x]
@[noinline] private def mkNotMemE (xs x : Lean.Expr) : MetaM Lean.Expr := do
  mkAppM ``Not #[← mkMemE xs x]
private def splitSepTreeAtomsGo : Nat → Lean.Expr → Array Lean.Expr → Array Lean.Expr
  | 0, e, acc => acc.push e
  | fuel + 1, e, acc =>
    let e := e.consumeMData
    if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
      splitSepTreeAtomsGo fuel e.appArg! (splitSepTreeAtomsGo fuel e.appFn!.appArg! acc)
    else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc else acc.push e
private def splitSepTreeAtoms (e : Lean.Expr) : Array Lean.Expr := splitSepTreeAtomsGo 64 e #[]
private def splitSepTreeAtomsMGo : Nat → Lean.Expr → Array Lean.Expr → MetaM (Array Lean.Expr)
  | 0, e, acc => return acc.push e
  | fuel + 1, e0, acc => do
    let e := e0.consumeMData.headBeta
    if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
      let acc1 ← splitSepTreeAtomsMGo fuel e.appFn!.appArg! acc
      splitSepTreeAtomsMGo fuel e.appArg! acc1
    else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then return acc
    else
      let eW := (← withReducible (whnf e)).consumeMData.headBeta
      if eW.getAppFn.isConstOf ``Std.ExtHashMap.sep && eW.getAppNumArgs ≥ 2 then
        let acc1 ← splitSepTreeAtomsMGo fuel eW.appFn!.appArg! acc
        splitSepTreeAtomsMGo fuel eW.appArg! acc1
      else if eW.getAppFn.isConstOf ``Std.ExtHashMap.emp then return acc
      else return acc.push e
private def splitSepTreeAtomsM (e : Lean.Expr) : MetaM (Array Lean.Expr) :=
  splitSepTreeAtomsMGo 64 e #[]
private def matchWsExpr? (decl : Name) (arity : Nat) (e0 : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let e := e0.consumeMData.headBeta
  if e.isAppOfArity decl arity then return some e
  let eW ← withReducible (whnf e)
  return if eW.isAppOfArity decl arity then some eW else none
private def anyAtomM (atoms : Array Lean.Expr) (p : Lean.Expr → MetaM Bool) :
    MetaM Bool := do
  return (← findIdxM atoms fun _ a => do return if ← p a then some () else none).isSome
private def treeContainsWs (wantRest : Bool) (e : Lean.Expr) : MetaM Bool := do
  let atoms ← splitSepTreeAtomsM e
  let decl := if wantRest then ``Ws.Rest else ``Ws.At
  let arity := if wantRest then 6 else 4
  anyAtomM atoms (fun a => return (← matchWsExpr? decl arity a).isSome)
@[noinline] private def lctxDeclsOf (lctx : LocalContext) : Array LocalDecl :=
  let decls := lctx.decls
  let rec go : Nat → Nat → Array LocalDecl → Array LocalDecl
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      if h : i < decls.size then
        let acc' := match decls[i] with
          | some d => if d.isImplementationDetail || d.isAuxDecl then acc else acc.push d
          | none => acc
        go rem (i + 1) acc'
      else acc
  go decls.size 0 #[]
@[noinline] private def lctxDecls : MetaM (Array LocalDecl) := return lctxDeclsOf (← getLCtx)
private def findWsHyp (mvarId : MVarId) (wantRest : Bool) (hIdent? : Option Ident) :
    MetaM LocalDecl := mvarId.withContext do
  let lctx ← getLCtx
  if let some id := hIdent? then
    return ← (lctx.findFromUserName? id.getId).getDM (failNm "unknown `" id.getId "`")
  let cands ← foldIdxM (lctxDeclsOf lctx) (#[] : Array (LocalDecl × Lean.Expr)) fun _ d acc => do
    match ← FC.spatialView? (← instM d.type) with
    | some (pred, mem) =>
      if ← treeContainsWs wantRest pred then return acc.push (d, mem) else return acc
    | none => return acc
  match cands with
  | #[(d, _)] => return d
  | #[] => failStr s!"no hyp containing `{if wantRest then "Ws.Rest" else "Ws.At"}`"
  | _ =>
    let tgt ← instM (← mvarId.getType)
    let active := cands.filter fun (_, mem) =>
      let m0 := mem.consumeMData; m0.isFVar && tgt.containsFVar m0.fvarId!
    if let #[(d, _)] := active then return d
    failStr "multiple workspace hyps; specify `at <hyp>`"
private def extractSetLensSet? (ι σ sl sA : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let c := sA.consumeMData
  if c.isAppOfArity ``SetLens.set 6 then
    if ← isDefEqNew sl (argAt c 2) then return some (argAt c 3, argAt c 4, argAt c 5)
    return none
  let fnOk := (c.getAppFn.constName?.map (·.toString.endsWith ".set")).getD false &&
    c.getAppNumArgs ≥ 3
  if fnOk then
    let a := c.getAppArgs
    let (sB, j, v) := (a[a.size - 3]!, a[a.size - 2]!, a.back!)
    let saved ← saveState
    try
      if ← isDefEqDef sA (← optApp ``SetLens.set #[ι, σ, sl, sB, j, v]) then return some (sB, j, v)
      restoreState saved
    catch _ => restoreState saved; return none
  return none
private def simpSetGetOnce (e : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  if e.isAppOfArity ``SetLens.get 5 then
    let (ι, σ, sl, sA, i) := (argAt e 0, argAt e 1, argAt e 2, argAt e 3, argAt e 4)
    if let some (sB, j, v) ← extractSetLensSet? ι σ sl sA then
      if ← isDefEqRed j i then
        let pf := mkPropHint (← mkAppM ``SetLens.get_set_self #[sl, sB, j, v]) (← mkEq e v)
        return (v, some pf)
      let hne? ← try
          let pf ← mkDecideProof (← mkAppM ``Ne #[i, j])
          if ← isTypeCorrect pf then pure (some pf) else pure none
        catch _ => pure none
      if let some hne := hne? then
        let tgt ← mkAppM ``SetLens.get #[sl, sB, i]
        let pf := mkPropHint (← mkAppM ``SetLens.get_set_ne #[sl, sB, j, i, v, hne]) (← mkEq e tgt)
        return (tgt, some pf)
  return (e, none)
private def simpSetGetGo : Nat → Lean.Expr → Option Lean.Expr → MetaM (Lean.Expr × Option Lean.Expr)
  | 0, cur, pfAcc => return (cur, pfAcc)
  | rem + 1, cur, pfAcc => do
    let (vNext, h?) ← simpSetGetOnce cur
    match h? with
    | none => return (cur, pfAcc)
    | some h => simpSetGetGo rem vNext (← FC.pTrans pfAcc (some h))
private def simpSetGetLoop (e : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) :=
  simpSetGetGo 32 e none
private def unfoldProjStep? (h : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some fn := h.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? fn | return none
  let args := h.getAppArgs; if args.size ≤ info.numParams then return none
  let major := args[info.numParams]!
  let majorUnf := (← withDefault (unfoldDefinition? major)).getD major
  let hWith := mkAppN h.getAppFn (args.set! info.numParams majorUnf.headBeta)
  let some hUnf ← withDefault (unfoldDefinition? hWith) | return none
  let red := (← withDefault (whnfCore hUnf)).cleanupAnnotations.headBeta
  return if red != h then some red else none
private def reduceSetGet? (e : Lean.Expr) (forceDefault : Bool := false) :
    MetaM (Lean.Expr × Option Lean.Expr) := do
  unless e.isAppOfArity ``SetLens.get 5 do return (e, none)
  let some e1 ← unfoldProjStep? e | return (e, none)
  if (e1.getAppFn.constName?.map (· == ``Ws.Store.get)).getD false then
    return (e1, some (← mkHintEq e e1))
  let sArg := (argAt e 3).consumeMData
  let isSetSt := forceDefault ||
    (sArg.getAppFn.constName?.map (·.toString.endsWith ".set")).getD false
  let e2 := ((← if isSetSt then withDefault (whnf e1) else withReducible (whnf e1))
    ).cleanupAnnotations.headBeta
  if e2 != e && !e2.isAppOfArity ``SetLens.get 5 then return (e2, some (← mkHintEq e e2))
  return (e, none)
private def normFocusedAtomGo :
    Nat → Lean.Expr → Lean.Expr → Option Lean.Expr →
    MFast (Lean.Expr × Lean.Expr × Option Lean.Expr)
  | 0, cur, defStart, pfAcc => return (cur, defStart, pfAcc)
  | rem + 1, cur, defStart, pfAcc => do
    let h := cur.consumeMData.headBeta
    if h.isAppOfArity ``SetLens.pred 5 then
      let (vC0, vPf0?) ← liftMF (simpSetGetLoop (argAt h 4))
      let (vC, vPf1?) ← liftMF (reduceSetGet? vC0 vPf0?.isSome)
      if let some pfV ← liftMF (FC.pTrans vPf0? vPf1?) then
        let hDef? ← if h == defStart then pure none else some <$> liftMF (mkHintEq defStart h)
        let pfAcc1 ← liftMF (FC.pTrans pfAcc hDef?)
        let pref := mkAppN h.getAppFn (h.getAppArgs.extract 0 4)
        let next := mkApp pref vC
        let pfStep ← liftMF (do return mkPropHint (← mkCongrArg pref pfV) (← mkEq h next))
        let pfAcc2 ← liftMF (FC.pTrans pfAcc1 (some pfStep))
        return ← normFocusedAtomGo rem next next pfAcc2
    if (h.getAppFn.constName?.map isPrimitiveHeadName).getD false then return (h, defStart, pfAcc)
    let red? ← liftMF do
      match ← reduceMatcher? h with | .reduced h' => pure (some h') | _ => pure none
    match red? with
    | some h' => normFocusedAtomGo rem h'.headBeta defStart pfAcc
    | none =>
      if let some hp ← liftMF (unfoldProjStep? h) then
        normFocusedAtomGo rem hp defStart pfAcc
      else if let some u ← liftMF (withDefault (unfoldDefinition? h)) then
        let u' := (← liftMF (withDefault (whnfCore u))).cleanupAnnotations.headBeta
        if u' != h then normFocusedAtomGo rem u' defStart pfAcc else return (h, defStart, pfAcc)
      else return (h, defStart, pfAcc)
private def normFocusedAtomExpr (e0 : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  let (cur, defStart, pfAcc) ← runMFast (normFocusedAtomGo 32 e0 e0 none)
  if cur == e0 && pfAcc.isNone then return (cur, none)
  let hTail? ← if cur == defStart then pure none else pure (some (← mkHintEq defStart cur))
  return (cur, ← FC.pTrans pfAcc hTail?)
private def proveLocalOrDecide? (prop : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if let some pf ← findIdxM (lctxDeclsOf (← getLCtx)) (fun _ d => do
      if ← isDefEqNew (← instM d.type) prop then return some d.toExpr else return none) then
    return some pf
  try
    let pf ← mkDecideProof prop
    if ← isTypeCorrect pf then return some pf else return none
  catch _ => return none
private def proveLocalOrDecide (prop : Lean.Expr) : MetaM Lean.Expr := do
  (← proveLocalOrDecide? prop).getDM (failExpr "cannot decide `" prop "`")
@[noinline] private def proveMem? (xs x : Lean.Expr) : MetaM (Option Lean.Expr) := do
  proveLocalOrDecide? (← mkMemE xs x)
@[noinline] private def proveNotMem? (xs x : Lean.Expr) : MetaM (Option Lean.Expr) := do
  proveLocalOrDecide? (← mkNotMemE xs x)
private def evalListExprGo : Nat → Lean.Expr → MetaM (Option (Array Lean.Expr))
  | 0, _ => return none
  | fuel + 1, e => do
    let cur ← withDefault (whnf e)
    if cur.isAppOfArity ``List.nil 1 then return some #[]
    if cur.isAppOfArity ``List.cons 3 then
      return (← evalListExprGo fuel (argAt cur 2)).map (#[argAt cur 1] ++ ·)
    return none
private def evalListExpr? (e : Lean.Expr) (fuel : Nat := 64) : MetaM (Option (Array Lean.Expr)) :=
  evalListExprGo fuel e
private def proveSubset? (ι sub hid : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let tgt ← mkAppM ``HasSubset.Subset #[sub, hid]
  if ← isDefEqRed sub hid then
    let pf ← withLocalDeclD `x ι fun x => do
      withLocalDeclD `hx (← mkMemE sub x) fun hx => mkLambdaFVars #[x, hx] hx
    return some (mkPropHint pf tgt)
  if let some h ← proveLocalOrDecide? tgt then return some h
  let some elems ← evalListExpr? sub 64 | return none
  let .succ u ← getLevel ι | return none
  let nilE := mkApp (mkConst ``List.nil [u]) ι
  let init : Option (Lean.Expr × Lean.Expr) := some (nilE, ← optApp ``Ws.subset_nil #[ι, hid])
  let built? ← foldRevIdxM elems init fun _ x st? => do
    let some (curList, curPf) := st? | return none
    let some hMem ← proveMem? hid x | return none
    let curPf' ← optApp ``Ws.subset_cons #[ι, x, curList, hid, hMem, curPf]
    return some (← mkAppM ``List.cons #[x, curList], curPf')
  let some (_, curPf) := built? | return none
  if ← isDefEqDef (← inferType curPf) tgt then return some (mkPropHint curPf tgt)
  return none
private def peelAgreeSetsGo (ι σ dec L hid : Lean.Expr) (sl : Lean.Expr) :
    Nat → Lean.Expr → MetaM (Lean.Expr × Option Lean.Expr)
  | 0, cur => return (cur, none)
  | fuel + 1, cur => do
    if let some (s', t, v) ← extractSetLensSet? ι σ sl cur then
      if let some hM ← proveLocalOrDecide? (← mkAppM ``Membership.mem #[hid, t]) then
        let (base, pf'?) ← peelAgreeSetsGo ι σ dec L hid sl fuel s'
        let hS ← match pf'? with
          | some p => pure p
          | none => optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, base]
        let pf := mkPropHint
          (← optApp ``SetLens.agreeOutside_set_of_mem #[ι, σ, dec, sl, hid, base, s', t, hM, v, hS])
          (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, base, cur])
        return (base, some pf)
    return (cur, none)
private def peelAgreeSets (ι σ dec L hid : Lean.Expr) (sl? : Option Lean.Expr) (cur : Lean.Expr) :
    MetaM (Lean.Expr × Option Lean.Expr) :=
  match sl? with | some sl => peelAgreeSetsGo ι σ dec L hid sl 32 cur | none => return (cur, none)
private def extractGetState? (e : Lean.Expr) : Option Lean.Expr :=
  let c := e.consumeMData
  if c.isAppOfArity ``SetLens.get 5 then some (argAt c 3)
  else if (c.getAppFn.constName?.map (·.toString.endsWith ".get")).getD false &&
      c.getAppNumArgs ≥ 2 then some (argAt c (c.getAppNumArgs - 2))
  else none
private def collectLocalAgreeEdgesGo (ι σ dec L hid : Lean.Expr) (sl? : Option Lean.Expr)
    (decls : Array LocalDecl) :
    Nat → Nat → Array (Lean.Expr × Lean.Expr × Lean.Expr) →
    MFast (Array (Lean.Expr × Lean.Expr × Lean.Expr))
  | 0, _, edges => return edges
  | rem + 1, i, edges => do
    if h : i < decls.size then
      let d := decls[i]
      let ty ← liftMF (do withReducible (whnf (← instM d.type)))
      let edges' ← if ty.isAppOfArity ``Ws.AgreeOutside 7 then
          let (L', sub', a, b) := (argAt ty 3, argAt ty 4, argAt ty 5, argAt ty 6)
          if ← isDefEqNewMF L L' then
            let add? ← liftMF do
              let saved ← saveState
              try
                let agreeTy ← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, a, b]
                let pf? ← if ← isDefEqRed sub' hid then pure (some (mkPropHint d.toExpr agreeTy))
                  else if let some hsub ← proveSubset? ι sub' hid then
                    pure (some (mkPropHint (← optApp ``Ws.AgreeOutside.mono
                      #[ι, σ, dec, L, sub', hid, a, b, hsub, d.toExpr]) agreeTy))
                  else pure none
                match pf? with
                | some pf =>
                  let pfS ← optApp ``Ws.AgreeOutside.symm #[ι, σ, dec, L, hid, a, b, pf]
                  return some (a, b, pf, pfS)
                | none => restoreState saved; return none
              catch _ => restoreState saved; return none
            match add? with
            | some (a, b, pf, pfS) => pure ((edges.push (a, b, pf)).push (b, a, pfS))
            | none => pure edges
          else pure edges
        else match sl? with
        | none => pure edges
        | some sl =>
          match ty with
          | .forallE _ dTy (.forallE _ _ (.forallE _ notMemTy body _) _) _ =>
            if ← isDefEqNewMF dTy ι then
              let add? ← match notMemTy.consumeMData.not?, body.consumeMData.eq? with
                | some notInner, some (_, lhs, rhs) =>
                  let nmC := notInner.consumeMData
                  if nmC.isAppOfArity ``Membership.mem 5 && !(argAt nmC 3).hasLooseBVars then
                    match extractGetState? lhs, extractGetState? rhs with
                    | some b, some a =>
                      if !a.hasLooseBVars && !b.hasLooseBVars then
                        let sub' := argAt nmC 3
                        liftMF do
                          let saved ← saveState
                          try
                            let tyOk := (← isDefEqNew (← inferType a) σ) &&
                              (← isDefEqNew (← inferType b) σ)
                            if tyOk then
                              if let some hsub ← proveSubset? ι sub' hid then
                                let fnApp ← optApp ``SetLens.agreeOutside_of_get_eq
                                  #[ι, σ, dec, sl, sub', a, b]
                                if let .forallE _ argTy _ _ := ← inferType fnApp then
                                  if ← isDefEqDef ty argTy then
                                    let pfSub := mkApp fnApp (mkPropHint d.toExpr argTy)
                                    let agreeTy ←
                                      optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, a, b]
                                    let pf := mkPropHint (← optApp ``Ws.AgreeOutside.mono
                                      #[ι, σ, dec, L, sub', hid, a, b, hsub, pfSub]) agreeTy
                                    let pfS ← optApp ``Ws.AgreeOutside.symm
                                      #[ι, σ, dec, L, hid, a, b, pf]
                                    return some (a, b, pf, pfS)
                            restoreState saved; return none
                          catch _ => restoreState saved; return none
                      else pure none
                    | _, _ => pure none
                  else pure none
                | _, _ => pure none
              match add? with
              | some (a, b, pf, pfS) => pure ((edges.push (a, b, pf)).push (b, a, pfS))
              | none => pure edges
            else pure edges
          | _ => pure edges
      collectLocalAgreeEdgesGo ι σ dec L hid sl? decls rem (i + 1) edges'
    else return edges

-- Shared bounded BFS over directed proof edges (depth < 6, visited < 32).
private def bfsCheckEdges (sEnd cur : Lean.Expr) (pfCur? : Option Lean.Expr) (depth : Nat)
    (edges : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (mkTrans : Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr → MetaM Lean.Expr) :
    Nat → Nat → Array Lean.Expr → Array (Lean.Expr × Option Lean.Expr × Nat) →
    MetaM (Sum Lean.Expr (Array Lean.Expr × Array (Lean.Expr × Option Lean.Expr × Nat)))
  | 0, _, vis, q => return .inr (vis, q)
  | rem + 1, i, vis, q => do
    if h : i < edges.size then
      let (u, v, pfUV) := edges[i]
      if ← isDefEqDef cur u then
        let pfStep ← match pfCur? with
          | none => pure pfUV
          | some p => mkTrans cur v p pfUV
        if ← isDefEqDef v sEnd then return .inl pfStep
        let seen ← anyAtomM vis (isDefEqDef · v)
        if !seen then
          return ← bfsCheckEdges sEnd cur pfCur? depth edges mkTrans rem (i + 1)
            (vis.push v) (q.push (v, some pfStep, depth + 1))
      bfsCheckEdges sEnd cur pfCur? depth edges mkTrans rem (i + 1) vis q
    else return .inr (vis, q)
private def bfsLoopGo (sEnd : Lean.Expr) (edges : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (mkTrans : Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr → MetaM Lean.Expr) :
    Nat → Nat → Array Lean.Expr → Array (Lean.Expr × Option Lean.Expr × Nat) →
    MetaM (Option Lean.Expr)
  | 0, _, _, _ => return none
  | rem + 1, head, vis, q => do
    if h : head < q.size then
      if vis.size ≥ 32 then return none
      let (cur, pfCur?, depth) := q[head]
      if depth ≥ 6 then bfsLoopGo sEnd edges mkTrans rem (head + 1) vis q
      else match ← bfsCheckEdges sEnd cur pfCur? depth edges mkTrans edges.size 0 vis q with
        | .inl pf => return some pf
        | .inr (vis', q') => bfsLoopGo sEnd edges mkTrans rem (head + 1) vis' q'
    else return none
@[noinline] private def bfsEdgePath (sStart sEnd : Lean.Expr)
    (edges : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (mkTrans : Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr → MetaM Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  if edges.isEmpty then return none
  bfsLoopGo sEnd edges mkTrans 64 0 #[sStart] #[(sStart, none, 0)]
private def searchAgreePath (ι σ dec L hid sStart sEnd : Lean.Expr)
    (edges : Array (Lean.Expr × Lean.Expr × Lean.Expr)) : MetaM (Option Lean.Expr) := do
  if ← isDefEqDef sStart sEnd then
    return some (← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, sStart])
  let some pf ← bfsEdgePath sStart sEnd edges (fun cur v p pfUV =>
      optApp ``Ws.AgreeOutside.trans #[ι, σ, dec, L, hid, sStart, cur, v, p, pfUV])
    | return none
  return some (mkPropHint pf (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, sStart, sEnd]))
private def proveAgreeOutsideMeta? (ι σ dec L hid s₀ s₁ : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  if ← isDefEqDef s₀ s₁ then return some (← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, s₀])
  let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (argAt L 2) else none
  let (b₀, pf₀?) ← peelAgreeSets ι σ dec L hid sl? s₀
  let (b₁, pf₁?) ← peelAgreeSets ι σ dec L hid sl? s₁
  let combine (pfMid? : Option Lean.Expr) : MetaM Lean.Expr := do
    let pfLeft? ← match pf₀? with
      | some p0 => pure (some (← optApp ``Ws.AgreeOutside.symm #[ι, σ, dec, L, hid, b₀, s₀, p0]))
      | none => pure none
    let pf01? ← match pfLeft?, pfMid? with
      | some pL, some pM =>
        pure (some (← optApp ``Ws.AgreeOutside.trans #[ι, σ, dec, L, hid, s₀, b₀, b₁, pL, pM]))
      | some pL, none => pure (some pL)
      | none, some pM => pure (some pM)
      | none, none => pure none
    let pfAll ← match pf01?, pf₁? with
      | some pA, some p1 => optApp ``Ws.AgreeOutside.trans #[ι, σ, dec, L, hid, s₀, b₁, s₁, pA, p1]
      | some pA, none => pure pA
      | none, some p1 => pure p1
      | none, none => optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, s₀]
    return mkPropHint pfAll (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, s₀, s₁])
  if ← isDefEqDef b₀ b₁ then return some (← combine none)
  let decls := lctxDeclsOf (← getLCtx)
  let edges ← runMFast (collectLocalAgreeEdgesGo ι σ dec L hid sl? decls decls.size 0 #[])
  if let some pfMid ← searchAgreePath ι σ dec L hid b₀ b₁ edges then
    return some (← combine (some pfMid))
  searchAgreePath ι σ dec L hid s₀ s₁ edges
@[noinline, nospecialize] private def replaceInSepTreeGo
    (isMatch : Lean.Expr → MetaM Bool) (buildRepl : Lean.Expr → MetaM (Lean.Expr × Lean.Expr)) :
    Nat → Lean.Expr → MetaM (Option (Lean.Expr × Lean.Expr))
  | 0, _ => return none
  | fuel + 1, tree => do
    let t := tree.consumeMData
    if t.getAppFn.isConstOf ``Std.ExtHashMap.sep && t.getAppNumArgs ≥ 2 then
      let (sepFn, l, r) := (t.appFn!.appFn!, t.appFn!.appArg!, t.appArg!)
      if let some (l', hl) ← replaceInSepTreeGo isMatch buildRepl fuel l then
        return some (mkApp2 sepFn l' r, ← mkCongrFun (← mkCongrArg sepFn hl) r)
      if let some (r', hr) ← replaceInSepTreeGo isMatch buildRepl fuel r then
        return some (mkApp2 sepFn l r', ← mkCongrArg (mkApp sepFn l) hr)
      return none
    if ← isMatch t then return some (← buildRepl t)
    let tW := (← withReducible (whnf t)).consumeMData.headBeta
    if tW.getAppFn.isConstOf ``Std.ExtHashMap.sep && tW.getAppNumArgs ≥ 2 then
      if let some (r', hr) ← replaceInSepTreeGo isMatch buildRepl fuel tW then
        return some (r', ← mkEqTrans (← mkHintEq t tW) hr)
    return none
private def replaceInSepTreeMeta (tree : Lean.Expr) (isMatch : Lean.Expr → MetaM Bool)
    (buildRepl : Lean.Expr → MetaM (Lean.Expr × Lean.Expr)) :
    MetaM (Option (Lean.Expr × Lean.Expr)) :=
  replaceInSepTreeGo isMatch buildRepl 64 tree
private def findMatchInSepTreeGo (isMatch : Lean.Expr → MetaM Bool) :
    Nat → Lean.Expr → MetaM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, tree => do
    let t := tree.consumeMData
    if t.getAppFn.isConstOf ``Std.ExtHashMap.sep && t.getAppNumArgs ≥ 2 then
      if let some r ← findMatchInSepTreeGo isMatch fuel t.appFn!.appArg! then return some r
      return ← findMatchInSepTreeGo isMatch fuel t.appArg!
    if ← isMatch t then return some t
    let tW := (← withReducible (whnf t)).consumeMData.headBeta
    if tW.getAppFn.isConstOf ``Std.ExtHashMap.sep && tW.getAppNumArgs ≥ 2 then
      return ← findMatchInSepTreeGo isMatch fuel tW
    return none
private def tagMemNeProofs (tagsList : Lean.Expr) (tags : Array Lean.Expr) :
    MetaM (Array Lean.Expr × Array Lean.Expr) := do
  let memPfs ← foldIdxM tags #[] fun _ t acc => do
    return acc.push (← proveLocalOrDecide (← mkMemE tagsList t))
  let nePfs ← foldIdxM tags #[] fun a ta acc =>
    foldIdxM tags acc fun b tb acc2 => do
      if b > a then return acc2.push (← proveLocalOrDecide (← mkAppM ``Ne #[ta, tb]))
      else return acc2
  return (memPfs, nePfs)
private def mkArityApp (d1 d2 d3 : Name) (pfx tags memPfs nePfs extra : Array Lean.Expr) :
    MetaM Lean.Expr :=
  let (decl, args) := match tags.size with
    | 1 => (d1, pfx ++ #[tags[0]!, memPfs[0]!] ++ extra)
    | 2 => (d2, pfx ++ #[tags[0]!, tags[1]!, memPfs[0]!, memPfs[1]!, nePfs[0]!] ++ extra)
    | _ => (d3, pfx ++ #[tags[0]!, tags[1]!, tags[2]!, memPfs[0]!, memPfs[1]!, memPfs[2]!,
        nePfs[0]!, nePfs[1]!, nePfs[2]!] ++ extra)
  optApp decl args
private def normFocusPrefix (eqFocus : Lean.Expr) (nAtoms : Nat) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let rhsRaw := (← inferType eqFocus).eq?.get!.2.2.consumeMData
  let sepC := rhsRaw.appFn!.appFn!
  let rhsAtoms := splitSepTreeAtoms rhsRaw
  let (cleanAtoms, atomEqs) ← foldIdxM (rhsAtoms.extract 0 nAtoms) (#[], #[])
    fun _ a (cs, eqs) => do
      let (c, h?) ← normFocusedAtomExpr a
      return (cs.push c, eqs.push h?)
  let (curPf, newRhs) ← foldRevIdxM cleanAtoms (eqFocus, rhsAtoms.back!)
    fun i ci (curPf, newRhs) => do
      let nextTree := mkApp2 sepC ci newRhs
      let curPf' ← match atomEqs[i]! with
        | none => pure curPf
        | some hA =>
          let outer0 ← mkCongrFun (← mkCongrArg sepC hA) newRhs
          let outer ← foldRevIdxM (rhsAtoms.extract 0 i) outer0 fun _ rA o =>
            mkCongrArg (mkApp sepC rA) o
          mkEqTrans curPf outer
      return (curPf', nextTree)
  return (newRhs, curPf)
private def alignWsExpr (decl : Name) (arity : Nat) (atomExpr : Lean.Expr) :
    MetaM (Lean.Expr × Option Lean.Expr) := do
  let some ws ← matchWsExpr? decl arity atomExpr | failNm "expected `" decl "` atom"
  let eq? ← if ws == atomExpr then pure none else pure (some (← mkHintEq atomExpr ws))
  return (ws, eq?)
private def elabTagTerm (stx : TSyntax `term) (ι : Lean.Expr) : TermElabM Lean.Expr := do
  let e ← Term.elabTerm stx (some ι); Term.synthesizeSyntheticMVarsNoPostponing; instM e
private def elabTagsGo (ι : Lean.Expr) (stxs : Array (TSyntax `term)) :
    Nat → Nat → Array Lean.Expr → TermElabM (Array Lean.Expr)
  | 0, _, acc => return acc
  | rem + 1, i, acc => do
    if h : i < stxs.size then
      elabTagsGo ι stxs rem (i + 1) (acc.push (← elabTagTerm stxs[i] ι))
    else return acc
private def buildSubListAndProofs (ι tagsList : Lean.Expr) (tags memPfs nePfs : Array Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let .succ u ← getLevel ι | failExpr "StateLens: invalid tag universe for `" ι "`"
  let nilE := mkApp (mkConst ``List.nil [u]) ι
  let init := (nilE, ← optApp ``Ws.subset_nil #[ι, tagsList], ← optApp ``Ws.nodup_nil #[ι])
  foldRevIdxM tags init fun a ta (curList, curSub, curNodup) => do
    let (_, hNot) ← foldRevIdxM (tags.extract (a + 1) tags.size)
      (nilE, ← optApp ``Ws.not_mem_nil #[ι, ta]) fun rel tb (tailL, hN) => do
        let idx := a * (2 * tags.size - a - 1) / 2 + rel
        let hN' ← optApp ``Ws.not_mem_cons #[ι, ta, tb, tailL, nePfs[idx]!, hN]
        return (← mkAppM ``List.cons #[tb, tailL], hN')
    let curNodup' ← optApp ``Ws.nodup_cons_of #[ι, ta, curList, hNot, curNodup]
    let curSub' ← optApp ``Ws.subset_cons #[ι, ta, curList, tagsList, memPfs[a]!, curSub]
    return (← mkAppM ``List.cons #[ta, curList], curSub', curNodup')
private def mkSepRightTree (atoms : Array Lean.Expr) (tail : Lean.Expr) : MetaM Lean.Expr :=
  foldRevIdxM atoms tail fun _ a acc => mkAppM ``Std.ExtHashMap.sep #[a, acc]
private def mapTagAtoms (ι σ L s : Lean.Expr) (sl? : Option Lean.Expr) (tags : Array Lean.Expr) :
    MetaM (Array Lean.Expr) :=
  foldIdxM tags #[] fun _ t acc => do
    let a ← match sl? with
      | some sl => optApp ``SetLens.pred #[ι, σ, sl, t, ← optApp ``SetLens.get #[ι, σ, sl, s, t]]
      | none => optApp ``StateLens.atom #[ι, σ, L, t, s]
    return acc.push a
private def mkFocusEqAny (ι σ dec L s : Lean.Expr) (sl? : Option Lean.Expr)
    (tagsList : Lean.Expr) (tags memPfs nePfs : Array Lean.Expr) : MetaM Lean.Expr := do
  if tags.size ≤ 3 then
    return ← match sl? with
      | some sl =>
        mkArityApp ``SetLens.focus1 ``SetLens.focus2 ``SetLens.focus3
          #[ι, σ, dec, sl, s] tags memPfs nePfs #[]
      | none =>
        mkArityApp ``Ws.focus1 ``Ws.focus2 ``Ws.focus3
          #[ι, σ, dec, L, s] tags memPfs nePfs #[]
  let (subListE, hsub, hnd) ← buildSubListAndProofs ι tagsList tags memPfs nePfs
  let lhs ← optApp ``Ws.At #[ι, σ, L, s]
  let restE ← optApp ``Ws.Rest #[ι, σ, dec, L, s, subListE]
  let rawAtoms ← mapTagAtoms ι σ L s sl? tags
  let explicitRhs ← mkSepRightTree rawAtoms restE
  let rawPf ← match sl? with
    | some sl => optApp ``SetLens.focusSubRight #[ι, σ, dec, sl, s, subListE, hsub, hnd]
    | none => optApp ``Ws.focusSubRight #[ι, σ, dec, L, s, subListE, hsub, hnd]
  return mkPropHint rawPf (← mkEq lhs explicitRhs)
private def mkUnfocusEqAny (ι σ dec L s₀ sNew hidden tagsList : Lean.Expr)
    (tags memPfs nePfs : Array Lean.Expr) (hAgree : Lean.Expr) : MetaM Lean.Expr := do
  if tags.size ≤ 3 then
    return ← mkArityApp ``Ws.unfocus1 ``Ws.unfocus2 ``Ws.unfocus3
      #[ι, σ, dec, L, s₀, sNew] tags memPfs nePfs #[hAgree]
  let (subListE, hsub, hnd) ← buildSubListAndProofs ι tagsList tags memPfs nePfs
  let hSubUse ← if subListE == hidden then pure hsub
    else pure (mkPropHint hsub (← mkAppM ``HasSubset.Subset #[hidden, tagsList]))
  let hNdUse ← if subListE == hidden then pure hnd
    else pure (mkPropHint hnd (← mkAppM ``List.Nodup #[hidden]))
  let rawAtoms ← mapTagAtoms ι σ L sNew none tags
  let restE ← optApp ``Ws.Rest #[ι, σ, dec, L, s₀, hidden]
  let explicitLhs ← mkSepRightTree rawAtoms restE
  let rhs ← optApp ``Ws.At #[ι, σ, L, sNew]
  let rawPf ← optApp ``Ws.unfocusSubRight #[ι, σ, dec, L, s₀, sNew, hidden, hSubUse, hNdUse, hAgree]
  return mkPropHint rawPf (← mkEq explicitLhs rhs)
private def unpackFocusTags (t : TSyntax `term) : Array (TSyntax `term) :=
  match t with | `([$ts,*]) => ts.getElems | _ => #[t]
private def runFocusSliceCore (mvarId : MVarId) (tagStxs : Array (TSyntax `term))
    (hIdent? : Option Ident) : TermElabM MVarId := mvarId.withContext do
  let d ← try findWsHyp mvarId false hIdent? catch _ => findWsHyp mvarId true hIdent?
  let some (pred, mem) ← FC.spatialView? (← instM d.type)
    | failNm "focus_slice: `" d.userName "` is not a spatial hyp"
  let isAt ← treeContainsWs false pred
  if !isAt && tagStxs.size != 1 then failStr "focus_slice on `Ws.Rest` takes 1 tag"
  let head := if isAt then ``Ws.At else ``Ws.Rest
  let arity := if isAt then 4 else 6
  let check (e : Lean.Expr) : MetaM Bool := return (← matchWsExpr? head arity e).isSome
  let some atom0 ← findMatchInSepTreeGo check 64 pred
    | failNm "focus_slice: no workspace atom in `" d.userName "`"
  let (ws0, _) ← alignWsExpr head arity atom0
  let ι := argAt ws0 0
  if isAt && tagStxs.isEmpty then failStr "focus_slice: expected at least 1 tag"
  let tags ← elabTagsGo ι tagStxs tagStxs.size 0 #[]
  let repl (atomExpr : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let (ws, wsEq?) ← alignWsExpr head arity atomExpr
    let (newRhs, curPf) ← if isAt then
        let (ι, σ, dec, L, s) ← wsAtArgs ws
        let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (argAt L 2) else none
        let tagsList ← match sl? with
          | some sl => optApp ``SetLens.tags #[ι, σ, sl]
          | none => optApp ``StateLens.tags #[ι, σ, L]
        let (memPfs, nePfs) ← tagMemNeProofs tagsList tags
        let eqFocus ← mkFocusEqAny ι σ dec L s sl? tagsList tags memPfs nePfs
        normFocusPrefix eqFocus tags.size
      else
        let (ι, σ, dec, L, s) := wsArgs5 ws; let hidden := argAt ws 5; let t := tags[0]!
        let tagsList ← optApp ``StateLens.tags #[ι, σ, L]
        let hj ← proveLocalOrDecide (← mkAppM ``Membership.mem #[tagsList, t])
        let hnin ← proveLocalOrDecide (← mkAppM ``Not #[← mkAppM ``Membership.mem #[hidden, t]])
        normFocusPrefix (← optApp ``Ws.focusRest1 #[ι, σ, dec, L, s, hidden, t, hj, hnin]) 1
    return (newRhs, ← FC.pGet (← FC.pTrans wsEq? (some curPf)) atomExpr)
  let some (pred', eqPred) ← replaceInSepTreeMeta pred check repl
    | failNm "focus_slice: no workspace atom in `" d.userName "`"
  let pf ← mkEqMP (← mkCongrFun eqPred mem) d.toExpr
  let (_, m') ← mvarId.note d.userName pf (mkApp pred' mem); m'.clear d.fvarId

public def evalFocusSliceImpl (t : TSyntax `term) (h? : Option Ident) : TacticM Unit := do
  replaceMainGoal [← runFocusSliceCore (← getMainGoal) (unpackFocusTags t) h?]
public def evalGrindFocusSliceImpl (t : TSyntax `term) (h? : Option Ident) :
    GrindTacticM Unit :=
  liftGrindMVar (runFocusSliceCore · (unpackFocusTags t) h?)
/-! ### 4.2 `unfocus_slice` Implementation -/
private def matchArgsCongrGo (sa pa : Array Lean.Expr) :
    Nat → Nat → Lean.Expr → Option Lean.Expr → MFast (Option (Lean.Expr × Option Lean.Expr))
  | 0, _, lhsCur, hCong? => return some (lhsCur, hCong?)
  | rem + 1, k, lhsCur, hCong? => do
    if h : k < sa.size then
      let sk := sa[k]; let pk := pa[k]!
      let hCong'? ← if sk == pk then
          match hCong? with
          | some hc => some <$> liftMF (mkCongrFun hc sk)
          | none => pure none
        else if ← liftMF (withDefault (isDefEq sk pk)) then
          let hBase ← match hCong? with | some hc => pure hc | none => liftMF (mkEqRefl lhsCur)
          let isDep := match ← liftMF (do whnf (← inferType lhsCur)) with
            | .forallE _ _ b _ => b.hasLooseBVar 0 | _ => false
          if isDep then
            some <$> liftMF (mkHintEq (mkApp lhsCur sk) (mkApp lhsCur pk))
          else
            some <$> liftMF (do mkCongr hBase (← mkHintEq sk pk))
        else return none
      matchArgsCongrGo sa pa rem (k + 1) (mkApp lhsCur sk) hCong'?
    else return some (lhsCur, hCong?)
private def matchSliceAtomForTag (sl tagExpr srcAtom : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := runMFast do
  let slTy ← liftMF (do whnf (← inferType sl))
  let (ι, σ) := (argAt slTy 0, argAt slTy 1)
  let predPref ← optAppMF ``SetLens.pred #[ι, σ, sl, tagExpr]
  let valTy := (← liftMF (do whnf (← inferType predPref))).bindingDomain!
  let mkRes (v hPref : Lean.Expr) : MFast (Lean.Expr × Lean.Expr) := liftMF do
    let (_, eqR?) ← normFocusedAtomExpr (mkApp predPref v)
    return (v, ← FC.pGet (← FC.pTrans (some hPref) (← FC.pSymm eqR?)) srcAtom)
  let some savedOuter ← liftMF (some <$> saveState) | return none
  let isUnitVal ← isDefEqDefMF valTy (mkConst ``Unit)
  let vMv ← if isUnitVal then pure (mkConst ``Unit.unit) else liftMF (mkFreshExprMVar valTy)
  let (patClean, _) ← liftMF (normFocusedAtomExpr (mkApp predPref vMv))
  let some saved ← liftMF (some <$> saveState) | return none
  if ← liftMF (withDefault (isDefEq patClean srcAtom)) then
    let vVal ← instMF vMv
    if !vVal.hasExprMVar then
      let (cleanR, _) ← liftMF (normFocusedAtomExpr (mkApp predPref vVal))
      if ← liftMF (withDefault (isDefEq srcAtom cleanR)) then
        return some (← mkRes vVal (← liftMF (mkHintEq srcAtom cleanR)))
  liftMF (restoreState saved)
  if srcAtom.getAppFn == patClean.getAppFn && srcAtom.getAppNumArgs == patClean.getAppNumArgs then
    let (sa, pa) := (srcAtom.getAppArgs, patClean.getAppArgs)
    if sa.size ≥ 2 then
      let congr? ← matchArgsCongrGo sa pa (sa.size - 1) 0 srcAtom.getAppFn none
      if let some (lhsCur, hCong?) := congr? then
        if ← liftMF (withDefault (isDefEq vMv sa.back!)) then
          let vVal ← instMF vMv
          let (cleanR, _) ← liftMF (normFocusedAtomExpr (mkApp predPref vVal))
          let hCong ← match hCong? with | some hc => pure hc | none => liftMF (mkEqRefl lhsCur)
          let hEq ← liftMF (do return mkPropHint (← mkCongrFun hCong vVal) (← mkEq srcAtom cleanR))
          return some (← mkRes vVal hEq)
  liftMF (restoreState savedOuter); return none
@[noinline, nospecialize] private def findUnusedAtom {α : Type _} (atoms : Array Lean.Expr)
    (used : Array Bool) (matchFn : Lean.Expr → MetaM (Option α)) : MetaM (Option (Nat × α)) :=
  findIdxM atoms fun idx a => do
    if !used[idx]! then
      if let some v ← matchFn a then return some (idx, v)
    return none
private def reduceStructProjsOnce (e : Lean.Expr) : MetaM Lean.Expr := do
  let fn := e.getAppFn
  let some ctorName := fn.constName? | return e
  let some (.ctorInfo _) := (← getEnv).find? ctorName | return e
  let args' ← foldIdxM e.getAppArgs #[] fun _ a out => do
    let a1 := a.consumeMData
    let red ← if a1.isProj then pure true
      else match a1.getAppFn.constName? with
        | some pFn => pure (← getProjectionFnInfo? pFn).isSome
        | none => pure false
    let a' ← if red then pure (← withReducible (whnf a1)).cleanupAnnotations.headBeta else pure a
    return out.push a'
  return mkAppN fn args'
private def isClassicFnWrapperStruct (σ : Lean.Expr) : MetaM Bool := do
  let .const sName _ := (← withReducible (whnf σ)).getAppFn | return false
  let env ← getEnv
  return isStructure env sName && getStructureFields env sName == #[`fn]
private def reduceSetLensSetExpr (e : Lean.Expr) (preserveClassicSet : Bool := false) :
    MetaM Lean.Expr := do
  let some e1 ← unfoldProjStep? e | return e
  if e1.getAppFn.isConstOf ``Ws.Store.set then return e
  let e2 := (← withReducible (whnf e1)).cleanupAnnotations.headBeta
  match ← reduceMatcher? e2 with
  | .reduced e3 => reduceStructProjsOnce e3.cleanupAnnotations.headBeta
  | _ =>
    if preserveClassicSet then return e
    reduceStructProjsOnce (if e2 != e && !e2.isAppOfArity ``SetLens.set 6 then e2 else e1)
private def castValForSet (ι σ sl t vVal : Lean.Expr) (preserveClassicSet : Bool) :
    MFast (Lean.Expr × Option Lean.Expr) := do
  if !preserveClassicSet then return (vVal, none)
  let valTy ← optAppMF ``SetLens.Val #[ι, σ, sl, t]
  if ← isDefEqRedMF (← liftMF (inferType vVal)) valTy then return (vVal, none)
  let vForSet ← liftMF (mkExpectedTypeHint vVal valTy)
  let predF ← optAppMF ``SetLens.pred #[ι, σ, sl, t]
  let eqCast ← liftMF (do mkCongrArg predF (← mkHintEq vVal vForSet))
  return (vForSet, some eqCast)
private def unfocusInferSetLens (atoms : Array Lean.Expr) (restIdx : Nat)
    (ι σ decInst L sl s₀ hidden : Lean.Expr) (tags : Array Lean.Expr)
    (preserveClassicSet : Bool := false) :
    MetaM (Lean.Expr × Lean.Expr × Array Nat × Array Lean.Expr × Lean.Expr) := runMFast do
  let used0 := (Array.replicate atoms.size false).set! restIdx true
  let (_, idxs, vals, atomEqs) ← foldIdxMF tags (used0, #[], #[], #[])
    fun _ t (used, idxs, vals, eqs) => do
      let some (idx, vVal, eqPf) ← liftMF (findUnusedAtom atoms used (matchSliceAtomForTag sl t))
        | failMF "unfocus_slice: missing atom for tag"
      let (vForSet, eqCast?) ← castValForSet ι σ sl t vVal preserveClassicSet
      let eqA ← liftMF (do FC.pGet (← FC.pTrans (some eqPf) eqCast?) atoms[idx]!)
      return (used.set! idx true, idxs.push idx, vals.push vForSet, eqs.push eqA)
  let hAgr0 ← optAppMF ``Ws.AgreeOutside.refl #[ι, σ, decInst, L, hidden, s₀]
  let (sCur, sClean, hAgr) ← foldIdxMF tags (s₀, s₀, hAgr0) fun r t (sCur, sClean, hAgr) => do
    let v := vals[r]!
    if ← isDefEqNewMF (← optAppMF ``SetLens.get #[ι, σ, sl, sCur, t]) v then
      return (sCur, sClean, hAgr)
    let hMem ← liftMF (do proveLocalOrDecide (← mkMemE hidden t))
    let hAgr' ← optAppMF ``SetLens.agreeOutside_set_of_mem
      #[ι, σ, decInst, sl, hidden, s₀, sCur, t, hMem, v, hAgr]
    let sCur' ← optAppMF ``SetLens.set #[ι, σ, sl, sCur, t, v]
    let sClean' ← liftMF do
      reduceSetLensSetExpr (← optApp ``SetLens.set #[ι, σ, sl, sClean, t, v]) preserveClassicSet
    return (sCur', sClean', hAgr')
  let fullEqs ← foldIdxMF tags #[] fun r t out => do
    let v := vals[r]!
    let (vRes, hGet?) ← liftMF (do simpSetGetLoop (← optApp ``SetLens.get #[ι, σ, sl, sCur, t]))
    unless ← liftMF (withDefault (isDefEq vRes v)) do
      liftMF (failExpr "unfocus_slice: tag mismatch `" t "`")
    let full ← liftMF do
      let hEqTail ← if vRes == v then pure none else pure (some (← mkHintEq vRes v))
      let eqRight ← match ← FC.pSymm (← FC.pTrans hGet? hEqTail) with
        | some hv => some <$> mkCongrArg (← optApp ``SetLens.pred #[ι, σ, sl, t]) hv
        | none => pure none
      FC.pGet (← FC.pTrans (some atomEqs[r]!) eqRight) atoms[idxs[r]!]!
    return out.push full
  let sDisp := if sClean == sCur then sCur else sClean.replace fun e =>
    if e.isAppOfArity ``id 2 then some e.appArg! else none
  return (sCur, sDisp, idxs, fullEqs, hAgr)
private def unfocusExplicitState (atoms : Array Lean.Expr) (restIdx : Nat)
    (ι σ decInst L s₀ hidden : Lean.Expr) (tags : Array Lean.Expr) (sExpr : Lean.Expr) :
    MetaM (Lean.Expr × Array Nat × Array Lean.Expr × Lean.Expr) := do
  let used0 := (Array.replicate atoms.size false).set! restIdx true
  let (_, idxs, fullEqs) ← foldIdxM tags (used0, #[], #[]) fun _ t (used, idxs, eqs) => do
    let patRaw ← optApp ``StateLens.atom #[ι, σ, L, t, sExpr]
    let (patClean, eqPat?) ← normFocusedAtomExpr patRaw
    let some (idx, pf) ← findUnusedAtom atoms used (fun atom => do
        if ← withDefault (isDefEq atom patClean) then
          return some (← FC.pGet (← FC.pTrans (some (← mkHintEq atom patClean))
            (← FC.pSymm eqPat?)) patRaw)
        return none) | failExpr "unfocus_slice: tag mismatches `" t "`"
    return (used.set! idx true, idxs.push idx, eqs.push pf)
  let hAgr ← if let some p ← proveAgreeOutsideMeta? ι σ decInst L hidden s₀ sExpr then pure p else
    let mAgr ← mkFreshExprMVar (← optApp ``Ws.AgreeOutside #[ι, σ, decInst, L, hidden, s₀, sExpr])
    let gs ← Term.TermElabM.run' <| Tactic.run mAgr.mvarId! <| FC.Head.evalTacticStr
      "intro k hk hnin; \
       simp_all only [LeanQbe.T.FC.Ext.SetLens.get_set_self, \
         LeanQbe.T.FC.Ext.SetLens.get_set_ne]; \
       try cases k <;> simp_all"
    unless gs.isEmpty do failStr "unfocus_slice: cannot prove `AgreeOutside`"
    instM mAgr
  return (sExpr, idxs, fullEqs, hAgr)
private def replaceHypHideOld (mvarId : MVarId) (oldFid : FVarId) (nm : Name)
    (newTy newPf : Lean.Expr) : MetaM (MVarId × FVarId) := mvarId.withContext do
  let (newFv, mIntro) ← (← mvarId.assert nm newTy newPf).intro1P
  let dIntro ← mIntro.getDecl
  let mClean ← mkFreshExprMVarAt (dIntro.lctx.setKind oldFid .implDetail) dIntro.localInstances
    dIntro.type .syntheticOpaque dIntro.userName
  assignM mIntro mClean
  return (mClean.mvarId!, newFv)
private def tryUnfocusSetLensDirect? (atoms : Array Lean.Expr) (restIdx : Nat)
    (ι σ decInst _L sl s₀ tagsList : Lean.Expr) (tags : Array Lean.Expr)
    (preserveClassicSet : Bool := false) :
    MetaM (Option (Lean.Expr × Lean.Expr × Array Nat ×
      Array Lean.Expr × Array Lean.Expr × Lean.Expr)) := runMFast do
  unless tags.size ≥ 1 && tags.size ≤ 3 do return none
  let used0 := (Array.replicate atoms.size false).set! restIdx true
  let init : Option (Array Bool × Array Nat × Array Lean.Expr × Array Lean.Expr ×
      Array Bool × Array Lean.Expr) := some (used0, #[], #[], #[], #[], #[])
  let collected ← foldIdxMF tags init fun _ t st? => do
    let some (used, idxs, vals, eqs, chs, tgts) := st? | return none
    let some (idx, vVal, eqPf) ← liftMF (findUnusedAtom atoms used (matchSliceAtomForTag sl t))
      | return none
    let (vForSet, eqCast?) ← castValForSet ι σ sl t vVal preserveClassicSet
    let curGet ← optAppMF ``SetLens.get #[ι, σ, sl, s₀, t]
    let isSame ← isDefEqNewMF curGet vVal
    let (eqA, tgtA) ← if isSame then
        let predRaw ← optAppMF ``SetLens.pred #[ι, σ, sl, t, curGet]
        let eqTail? ← if vVal == curGet then pure none
          else some <$> liftMF (do
            mkCongrArg (← optApp ``SetLens.pred #[ι, σ, sl, t]) (← mkHintEq vVal curGet))
        pure (← liftMF (do FC.pGet (← FC.pTrans (some eqPf) eqTail?) atoms[idx]!), predRaw)
      else
        pure (← liftMF (do FC.pGet (← FC.pTrans (some eqPf) eqCast?) atoms[idx]!),
          ← optAppMF ``SetLens.pred #[ι, σ, sl, t, vForSet])
    return some (used.set! idx true, idxs.push idx, vals.push vForSet,
      eqs.push eqA, chs.push (!isSame), tgts.push tgtA)
  let some (_, idxs, vals, atomEqs, changed, tgtAtoms) := collected | return none
  let (memPfs, nePfs) ← liftMF (tagMemNeProofs tagsList tags)
  let base := #[ι, σ, decInst, sl, s₀] ++ tags ++ memPfs ++ nePfs
  let stepSet (s d t v : Lean.Expr) : MFast (Lean.Expr × Lean.Expr) := do
    let s' ← optAppMF ``SetLens.set #[ι, σ, sl, s, t, v]
    let d' ← liftMF do
      reduceSetLensSetExpr (← optApp ``SetLens.set #[ι, σ, sl, d, t, v]) preserveClassicSet
    return (s', d')
  let res? : Option (Lean.Expr × Lean.Expr × Lean.Expr) ← match tags.size with
    | 1 =>
      if !changed[0]! then pure (some (s₀, s₀, ← optAppMF ``SetLens.unfocus1_same base))
      else
        let (sN, dN) ← stepSet s₀ s₀ tags[0]! vals[0]!
        pure (some (sN, dN, ← optAppMF ``SetLens.unfocus1_set (base.push vals[0]!)))
    | 2 =>
      match changed[0]!, changed[1]! with
      | false, false => pure (some (s₀, s₀, ← optAppMF ``SetLens.unfocus2_same base))
      | false, true =>
        let (sN, dN) ← stepSet s₀ s₀ tags[1]! vals[1]!
        pure (some (sN, dN, ← optAppMF ``SetLens.unfocus2_set_right (base.push vals[1]!)))
      | true, false =>
        let (sN, dN) ← stepSet s₀ s₀ tags[0]! vals[0]!
        pure (some (sN, dN, ← optAppMF ``SetLens.unfocus2_set_left (base.push vals[0]!)))
      | true, true =>
        let (s1, d1) ← stepSet s₀ s₀ tags[0]! vals[0]!
        let (sN, dN) ← stepSet s1 d1 tags[1]! vals[1]!
        pure (some (sN, dN, ← optAppMF ``SetLens.unfocus2_set (base ++ #[vals[0]!, vals[1]!])))
    | 3 =>
      match changed[0]!, changed[1]!, changed[2]! with
      | false, false, false => pure (some (s₀, s₀, ← optAppMF ``SetLens.unfocus3_same base))
      | false, false, true =>
        let (sN, dN) ← stepSet s₀ s₀ tags[2]! vals[2]!
        pure (some (sN, dN, ← optAppMF ``SetLens.unfocus3_set_last (base.push vals[2]!)))
      | true, true, true =>
        let (s1, d1) ← stepSet s₀ s₀ tags[0]! vals[0]!
        let (s2, d2) ← stepSet s1 d1 tags[1]! vals[1]!
        let (sN, dN) ← stepSet s2 d2 tags[2]! vals[2]!
        pure (some (sN, dN,
          ← optAppMF ``SetLens.unfocus3_set (base ++ #[vals[0]!, vals[1]!, vals[2]!])))
      | _, _, _ => pure none
    | _ => pure none
  let some (sNew, sDisplay0, eqUnf0) := res? | return none
  let sDisplay := if sDisplay0 == sNew then sNew else sDisplay0.replace fun e =>
    if e.isAppOfArity ``id 2 then some e.appArg! else none
  return some (sNew, sDisplay, idxs, atomEqs, tgtAtoms, eqUnf0)
private def finishUnfocusMeta (mvarId : MVarId) (d : LocalDecl) (mem : Lean.Expr)
    (sc : FC.SepCtx) (atoms : Array Lean.Expr) (hCanon : FC.Pf) (restIdx : Nat)
    (wsRest : Lean.Expr) (tags : Array Lean.Expr) (sExplicit? : Option Lean.Expr)
    (hideOld : Bool) : MetaM MVarId := runMFast do
  let (ι, σ, dec, L, s₀) := wsArgs5 wsRest; let hidden := argAt wsRest 5
  let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (argAt L 2) else none
  let tagsList ← match sl? with
    | some sl => optAppMF ``SetLens.tags #[ι, σ, sl]
    | none => optAppMF ``StateLens.tags #[ι, σ, L]
  let preserveClassicSet := !hideOld && (← liftMF (isClassicFnWrapperStruct σ))
  let direct? ← match sl?, sExplicit? with
    | some sl, none =>
      liftMF (tryUnfocusSetLensDirect? atoms restIdx ι σ dec L sl s₀ tagsList tags
        preserveClassicSet)
    | _, _ => pure none
  let (sNew, sDisplay, matchedIdxs, srcAtomEqs, frontTgtPrefix, eqUnf0) ← match direct? with
    | some r => pure r
    | none =>
      let (sNew, sDisplay, matchedIdxs, srcAtomEqs, hAgree) ← match sl?, sExplicit? with
        | some sl, none =>
          liftMF (unfocusInferSetLens atoms restIdx ι σ dec L sl s₀ hidden tags preserveClassicSet)
        | _, some sExpr => do
          let (sn, mi, se, ha) ←
            liftMF (unfocusExplicitState atoms restIdx ι σ dec L s₀ hidden tags sExpr)
          pure (sn, sn, mi, se, ha)
        | none, none => failMF "unfocus_slice: pass `(s' := ...)` for non-`SetLens` ws"
      let (memPfs, nePfs) ← liftMF (tagMemNeProofs tagsList tags)
      let eqU ← liftMF (mkUnfocusEqAny ι σ dec L s₀ sNew hidden tagsList tags memPfs nePfs hAgree)
      let pref ← liftMF (mapTagAtoms ι σ L sNew none tags)
      pure (sNew, sDisplay, matchedIdxs, srcAtomEqs, pref, eqU)
  let atAtomRaw ← optAppMF ``Ws.At #[ι, σ, L, sNew]
  let atAtom ← if sDisplay == sNew then pure atAtomRaw else optAppMF ``Ws.At #[ι, σ, L, sDisplay]
  let eqUnf ← if sDisplay == sNew then pure eqUnf0
    else liftMF (do mkEqTrans eqUnf0 (← mkHintEq atAtomRaw atAtom))
  let frontIdxs := matchedIdxs.push restIdx
  let otherIdxs := (Array.range atoms.size).filter (!arrHas frontIdxs ·)
  liftMF do
    let hPerm ← FC.pTrans hCanon (← sc.permute atoms (frontIdxs ++ otherIdxs))
    let pf0 ← FC.castHeap d.toExpr hPerm mem
    let (frontAtoms, otherAtoms) := (frontIdxs.map (atoms[·]!), otherIdxs.map (atoms[·]!))
    let pfFront ← if otherAtoms.isEmpty then pure pf0
      else FC.castHeap pf0 (← FC.pSymm (← sc.appendCanon frontAtoms otherAtoms)) mem
    let restEq ← if wsRest == atoms[restIdx]! then pure none
      else pure (some (← mkHintEq atoms[restIdx]! wsRest))
    let hCA ← sc.atomsCongr frontAtoms (frontTgtPrefix.push wsRest)
      (srcAtomEqs.map some ++ #[restEq])
    let hFront ← FC.pTrans hCA (some eqUnf)
    let (finalPred, pfFinal) ← if otherAtoms.isEmpty then
        pure (atAtom, ← FC.castHeap pfFront hFront mem)
      else let op := sc.canon otherAtoms; pure (mkApp2 sc.sepFn atAtom op,
        ← FC.castHeap pfFront (← sc.congrSep (sc.canon frontAtoms) op hFront none) mem)
    if hideOld then
      return (← replaceHypHideOld mvarId d.fvarId d.userName (mkApp finalPred mem) pfFinal).1
    let (_, m') ← mvarId.note d.userName pfFinal (mkApp finalPred mem); m'.clear d.fvarId
private def runUnfocusSliceCore (mvarId : MVarId) (sNewStx? : Option Term)
    (hIdent? : Option Ident) (declOv? : Option LocalDecl := none) (hideOld : Bool := false) :
    TermElabM MVarId := mvarId.withContext do
  let d ← match declOv? with | some d => pure d | none => findWsHyp mvarId true hIdent?
  let some (pred, mem) ← FC.spatialView? (← instM d.type)
    | failNm "unfocus_slice: `" d.userName "` is not a spatial hyp"
  let sc ← FC.mkSepCtx (← inferType mem)
  let (atoms0, hCanon0) ← sc.toCanon pred
  let f0 ← findUnusedAtom atoms0 (Array.replicate atoms0.size false) (matchWsExpr? ``Ws.Rest 6)
  let (atoms, hCanon, restIdx, wsRest) ← match f0 with
    | some (ri, wr) => pure (atoms0, hCanon0, ri, wr)
    | none =>
      let (atomsR, hCanonR) ← sc.toCanonReducible pred
      let some (ri, wr) ← findUnusedAtom atomsR (Array.replicate atomsR.size false)
          (matchWsExpr? ``Ws.Rest 6) | failStr "unfocus_slice: no `Ws.Rest` atom"
      pure (atomsR, hCanonR, ri, wr)
  let some tags ← evalListExpr? (argAt wsRest 5) | failStr "unfocus_slice: bad hidden tag list"
  if tags.isEmpty then failStr "unfocus_slice: expected at least 1 hidden tag"
  let sExplicit? ← match sNewStx? with
    | none => pure none
    | some stx =>
      let e ← instM (← Term.elabTerm stx (some (argAt wsRest 1)))
      Term.synthesizeSyntheticMVarsNoPostponing
      pure (some e)
  finishUnfocusMeta mvarId d mem sc atoms hCanon restIdx wsRest tags sExplicit? hideOld

public def evalUnfocusSliceImpl (st? : Option Term) (h? : Option Ident) : TacticM Unit := do
  replaceMainGoal [← runUnfocusSliceCore (← getMainGoal) st? h?]
public def evalGrindUnfocusSliceImpl (st? : Option Term) (h? : Option Ident) :
    GrindTacticM Unit :=
  liftGrindMVar (runUnfocusSliceCore · st? h?)

/-! ### 4.3 `fbox_ctx` / `funbox_ctx` Implementation -/
private def isLightPureProp (ty0 : Lean.Expr) : Bool :=
  let ty := ty0.consumeMData
  if ty.isAppOfArity ``Eq 3 then let a := (argAt ty 0).consumeMData; !a.isForall && !a.isProp
  else if ty.isAppOfArity ``Ne 3 || ty.isAppOfArity ``LT.lt 4 ||
      ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``GT.gt 4 || ty.isAppOfArity ``GE.ge 4 then true
  else match ty.not? with
    | some inner => let i := inner.consumeMData
      i.isAppOfArity ``Eq 3 || i.isAppOfArity ``LT.lt 4 || i.isAppOfArity ``LE.le 4
    | none => false
private def boxHypsCore (mvarId : MVarId) (boxName : Name) (decls : Array LocalDecl) :
    MetaM MVarId := mvarId.withContext do
  if decls.isEmpty then return mvarId
  let (conjTy, conjPf) ← foldRevIdxM (decls.extract 0 (decls.size - 1))
    (← instM decls.back!.type, decls.back!.toExpr) fun _ d (cTy, cPf) => do
      let ty ← instM d.type
      return (mkApp2 (mkConst ``And) ty cTy, mkApp4 (mkConst ``And.intro) ty cTy d.toExpr cPf)
  let (_, m1) ← mvarId.note boxName (mkApp2 (mkConst ``CtxBox.intro) conjTy conjPf)
    (mkApp (mkConst ``CtxBox) conjTy)
  m1.tryClearMany (decls.map (·.fvarId))
private def runFboxCtx (mvarId : MVarId) (boxName : Name) (explicit : Bool) (ids : Array Ident) :
    TermElabM MVarId := mvarId.withContext do
  let lctx ← getLCtx
  let (idArr, expl) ← foldIdxM ids (#[], #[]) fun _ id (idArr, expl) => do
    let some d := lctx.findFromUserName? id.getId | failNm "fbox_ctx: unknown `" id.getId "`"
    if explicit then
      unless ← isProp (← instM d.type) do failNm "fbox_ctx: `" id.getId "` is not `Prop`"
      return (idArr, expl.push d)
    return (idArr.push d.fvarId, expl)
  if explicit then return ← boxHypsCore mvarId boxName expl
  let tgt ← instM (← mvarId.getType)
  let toBox ← foldIdxM (lctxDeclsOf lctx) #[] fun _ d out => do
    if d.isLet || arrHas idArr d.fvarId then return out
    let ty ← instM d.type; let tyC := ty.consumeMData
    if !(← isProp ty) || tyC.isAppOfArity ``CtxBox 1 || tyC.isAppOfArity ``FC.Later 1 then
      return out
    if !(← FC.isSpatialHyp ty) && !isLightPureProp ty && !tgt.containsFVar d.fvarId then
      return out.push d
    return out
  boxHypsCore mvarId boxName toBox
private def unpackBoxConjGo :
    Nat → MVarId → Lean.Expr → Lean.Expr → List Name → Nat → MetaM MVarId
  | 0, mvarId, pf, ty, names, idx => do
    let (_, m1) ← mvarId.note (names.head?.getD (.mkSimple s!"hbox_{idx}")) pf ty; return m1
  | fuel + 1, mvarId, pf, ty, names, idx => do
    let tyC := ty.consumeMData
    if tyC.isAppOfArity ``And 2 && (names.isEmpty || names.length > 1) then
      let (lhs, rhs) := (tyC.appFn!.appArg!, tyC.appArg!)
      let (nm, rest) := match names with | n :: ns => (n, ns) | [] => (.mkSimple s!"hbox_{idx}", [])
      let (_, m1) ← mvarId.note nm (mkApp3 (mkConst ``And.left) lhs rhs pf) lhs
      unpackBoxConjGo fuel m1 (mkApp3 (mkConst ``And.right) lhs rhs pf) rhs rest (idx + 1)
    else
      let (_, m1) ← mvarId.note (names.head?.getD (.mkSimple s!"hbox_{idx}")) pf ty; return m1
private def runFunboxCtxCore (mvarId : MVarId) (boxId? : Option Ident) (outIds : Array Ident) :
    TermElabM MVarId := mvarId.withContext do
  let lctx ← getLCtx
  let d ← match boxId? with
    | some bid => (lctx.findFromUserName? bid.getId).getDM (failNm "unknown `" bid.getId "`")
    | none =>
      let boxes ← foldIdxM (lctxDeclsOf lctx) #[] fun _ ld acc => do
        if (← instM ld.type).consumeMData.isAppOfArity ``CtxBox 1 then return acc.push ld
        return acc
      match boxes with
      | #[d] => pure d | #[] => failStr "no `CtxBox`"
      | _ => failStr "multiple `CtxBox` hyps; pass name"
  let tyC := (← instM d.type).consumeMData
  unless tyC.isAppOfArity ``CtxBox 1 do failStr "funbox_ctx: not `CtxBox`"
  let m1 ← unpackBoxConjGo 256 mvarId (mkApp2 (mkConst ``CtxBox.elim) tyC.appArg! d.toExpr)
    tyC.appArg! (outIds.toList.map (·.getId)) 0
  m1.clear d.fvarId

public def evalFboxCtxImpl (boxName : Name) (explicit : Bool) (ids : Array Ident) :
    TacticM Unit := do
  replaceMainGoal [← runFboxCtx (← getMainGoal) boxName explicit ids]
public def evalGrindFboxCtxImpl (boxName : Name) (explicit : Bool) (ids : Array Ident) :
    GrindTacticM Unit :=
  liftGrindMVar (runFboxCtx · boxName explicit ids)
public def evalFunboxCtxImpl (boxId? : Option Ident) (outIds : Array Ident) : TacticM Unit := do
  replaceMainGoal [← runFunboxCtxCore (← getMainGoal) boxId? outIds]
public def evalGrindFunboxCtxImpl (boxId? : Option Ident) (outIds : Array Ident) :
    GrindTacticM Unit :=
  liftGrindMVar (runFunboxCtxCore · boxId? outIds)
/-! ### 4.4 `@[frameproc]` Protection & Auto-Carve for `Ws.At` / `Ws.Rest` / `Ws.Sub` -/
public def wsSubProcImpl : FC.FrameProc := fun _ => pure .noProgress
private def extractTargetAddrGo : Nat → Lean.Expr → Option Lean.Expr
  | 0, _ => none
  | fuel + 1, tgt =>
    let t := tgt.consumeMData.headBeta; let (fn, args) := (t.getAppFn, t.getAppArgs)
    if fn.isConstOf ``LeanQbe.T.bytes || fn.isConstOf ``LeanQbe.T.region ||
        fn.isConstOf ``LeanQbe.T.cell64 || fn.isConstOf ``LeanQbe.T.array64 then args[0]?
    else if fn.isConstOf ``LeanQbe.T.cell || fn.isConstOf ``LeanQbe.T.array ||
        fn.isConstOf ``List.At then args[1]?
    else if fn.isConstOf ``Eq && args.size ≥ 2 then extractTargetAddrGo fuel args.back! else none
private def extractTargetAddr? (tgt : Lean.Expr) : Option Lean.Expr := extractTargetAddrGo 8 tgt
private def mkWsCastLam (dom eqPf : Lean.Expr) : MetaM Lean.Expr :=
  withLocalDeclD `m (mkApp (mkConst ``Mem) (mkNatLit 64)) fun m =>
    withLocalDeclD `h (mkApp dom m) fun hh => do
      mkLambdaFVars #[m, hh] (← FC.castHeap hh (some eqPf) m)
private def replaceSepTail (tree srcTail hTail : Lean.Expr) :
    Nat → MetaM (Lean.Expr × Lean.Expr)
  | 0 => return (srcTail, hTail)
  | n + 1 => do
    let (sepC, aL, r) := (tree.appFn!.appFn!, tree.appFn!.appArg!, tree.appArg!)
    let (r', hR) ← replaceSepTail r srcTail hTail n
    return (mkApp2 sepC aL r', ← mkCongrArg (mkApp sepC aL) hR)
private def peelAddrAddPrefixesGo : Nat → Lean.Expr → Array Lean.Expr → Array Lean.Expr
  | 0, e0, acc => acc.push e0.consumeMData
  | fuel + 1, e0, acc =>
    let e := e0.consumeMData
    let acc1 := acc.push e
    if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
      let lhs := argAt e 4; let rhs := argAt e 5
      let acc2 := peelAddrAddPrefixesGo fuel lhs acc1
      let r := rhs.consumeMData
      let acc3 := if r.isAppOfArity ``HAdd.hAdd 6 then
          acc2.push (mkAppN e.getAppFn (e.getAppArgs.set! 5 (argAt r 4)))
        else acc2
      if r.isAppOfArity ``BitVec.ofNat 2 then
        let nE := (argAt r 1).consumeMData
        let firstNat? :=
          if nE.isAppOfArity ``HAdd.hAdd 6 then some (argAt nE 4)
          else if nE.isAppOfArity ``Nat.add 2 then some (argAt nE 0) else none
        match firstNat? with
        | some a =>
          acc3.push (mkAppN e.getAppFn (e.getAppArgs.set! 5 (mkApp2 r.getAppFn (argAt r 0) a)))
        | none => acc3
      else acc3
    else acc1
private def peelAddrAddPrefixes (e : Lean.Expr) : Array Lean.Expr := peelAddrAddPrefixesGo 16 e #[]
private def addrAddDepthGo : Nat → Lean.Expr → Nat
  | 0, _ => 1
  | fuel + 1, e0 =>
    let e := e0.consumeMData
    if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
      1 + addrAddDepthGo fuel (argAt e 4)
    else 1
private def addrAddDepth (e : Lean.Expr) : Nat := addrAddDepthGo 16 e
private def addrConstOff? (e0 : Lean.Expr) : Option (Lean.Expr × Nat) :=
  let e := e0.consumeMData
  match FC.affineLit e with
  | some (base, 64, c) => some (base, c)
  | some _ => none
  | none =>
    if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then none else some (e, 0)
private def expandLocalAddrGo : Nat → Lean.Expr → MetaM Lean.Expr
  | 0, e0 => return e0
  | fuel + 1, e0 => do
    let e := e0.consumeMData
    if e.isFVar then
      if let some v ← e.fvarId!.getValue? then return ← expandLocalAddrGo fuel (← instM v)
      let fid := e.fvarId!
      let rhs? ← findIdxM (lctxDeclsOf (← getLCtx)) fun _ d => do
        if let some (_, l, r) := (← instM d.type).consumeMData.eq? then
          if l.consumeMData == e && !r.containsFVar fid then return some r
          if r.consumeMData == e && !l.containsFVar fid then return some l
        return none
      if let some rhs := rhs? then return ← expandLocalAddrGo fuel rhs
      return e
    if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
      let l0 := argAt e 4; let r0 := argAt e 5
      let lhs' ← expandLocalAddrGo fuel l0
      let rhs' ← expandLocalAddrGo fuel r0
      if lhs' != l0 || rhs' != r0 then
        return mkAppN e.getAppFn ((e.getAppArgs.set! 4 lhs').set! 5 rhs')
    return e
private def expandLocalAddrOnce (e : Lean.Expr) : MetaM Lean.Expr := expandLocalAddrGo 4 e
@[noinline] private def anyPrefixEqIO (eqCheck : Lean.Expr → Lean.Expr → BaseIO Bool)
    (sAddr : Lean.Expr) (ps : Array Lean.Expr) : Nat → Nat → BaseIO Bool
  | 0, _ => return false
  | rem + 1, i => do
    if h : i < ps.size then
      let p := ps[i]
      if sAddr == p then return true
      if ← eqCheck sAddr p then return true
      anyPrefixEqIO eqCheck sAddr ps rem (i + 1)
    else return false
@[noinline] private def scoreAddrMatchIO (eqCheck : Lean.Expr → Lean.Expr → BaseIO Bool)
    (sAddr tgtAddr : Lean.Expr) (tgtPrefixes : Array Lean.Expr)
    (tgtConst? : Option (Lean.Expr × Nat)) : BaseIO (Option (Nat × Nat)) := do
  if sAddr == tgtAddr then return some (4, 0)
  if ← eqCheck sAddr tgtAddr then return some (4, 0)
  let d := addrAddDepth sAddr
  if d ≥ 2 then
    if ← anyPrefixEqIO eqCheck sAddr tgtPrefixes tgtPrefixes.size 0 then return some (3, d)
  if let (some (tBase, tOff), some (sBase, sOff)) := (tgtConst?, addrConstOff? sAddr) then
    if sOff ≤ tOff then
      if sBase == tBase then return some (2, sOff)
      if ← eqCheck sBase tBase then return some (2, sOff)
  if ← anyPrefixEqIO eqCheck sAddr tgtPrefixes tgtPrefixes.size 0 then return some (1, d)
  return none
private def scoreGt (a b : Nat × Nat) : Bool := a.1 > b.1 || (a.1 == b.1 && a.2 > b.2)
@[noinline] private def carveWsFold (isRest : Bool) (ι σ dec L s hidE tHit hMem : Lean.Expr)
    (hNin? : Option Lean.Expr) (sepC cleanA restA : Lean.Expr) (eqA? : Option Lean.Expr) :
    FC.Fold := fun outs => runMFast do
  let #[atomOut, restOut] := outs | return none
  let newH ← liftMF (mkAppM ``List.cons #[tHit, hidE])
  let sameRest ← isDefEqRedMF restOut restA
  let (sRest, restOutEq?) ← if sameRest then pure (s, none)
    else
      let some wsRestOut ← liftMF (matchWsExpr? ``Ws.Rest 6 restOut) | return none
      let (_, _, _, L', sR) := wsArgs5 wsRestOut; let hidR := argAt wsRestOut 5
      unless (← isDefEqNewMF L L') && (← isDefEqRedMF hidR newH) do return none
      let canonRest ← optAppMF ``Ws.Rest #[ι, σ, dec, L, sR, newH]
      let rEq? ← if restOut == canonRest then pure none
        else some <$> liftMF (mkHintEq restOut canonRest)
      pure (sR, rEq?)
  let mkImp (eqL? eqR? : Option Lean.Expr) (eqU : Lean.Expr) : MFast Lean.Expr := liftMF do
    let hSep? ← match eqL?, eqR? with
      | some eqL, some eqR => pure (some (← mkCongr (← mkCongrArg sepC eqL) eqR))
      | some eqL, none => pure (some (← mkCongrFun (← mkCongrArg sepC eqL) restOut))
      | none, some eqR => pure (some (← mkCongrArg (mkApp sepC atomOut) eqR))
      | none, none => pure none
    let h1 ← match hSep? with | some hSep => mkEqTrans hSep eqU | none => pure eqU
    mkWsCastLam (mkApp2 sepC atomOut restOut) h1
  let mkResPred (st : Lean.Expr) : MFast Lean.Expr :=
    if isRest then optAppMF ``Ws.Rest #[ι, σ, dec, L, st, hidE] else optAppMF ``Ws.At #[ι, σ, L, st]
  let mkUnfSame (st : Lean.Expr) : MFast Lean.Expr := do
    let hAgr ← optAppMF ``Ws.AgreeOutside.refl #[ι, σ, dec, L, newH, st]
    if isRest then
      optAppMF ``Ws.unfocusRest1 #[ι, σ, dec, L, st, st, hidE, tHit, hMem, hNin?.get!, hAgr]
    else optAppMF ``Ws.unfocus1 #[ι, σ, dec, L, st, st, tHit, hMem, hAgr]
  if sameRest && (← isDefEqRedMF atomOut cleanA) then
    let eqL? ← match eqA? with | some eqA => some <$> liftMF (mkEqSymm eqA) | none => pure none
    return some (← mkResPred s, ← mkImp eqL? none (← mkUnfSame s), #[])
  if L.isAppOfArity ``SetLens.toStateLens 3 then
    let sl := argAt L 2
    let some (vVal, eqOut) ← liftMF (matchSliceAtomForTag sl tHit atomOut) | return none
    let (vSimp, hGet?) ← liftMF do
      simpSetGetLoop (← optApp ``SetLens.get #[ι, σ, sl, sRest, tHit])
    if ← isDefEqDefMF vSimp vVal then
      let eqAtom ← liftMF do
        let hTail? ← if vSimp == vVal then pure none else pure (some (← mkHintEq vSimp vVal))
        let eqPred? ← match ← FC.pSymm (← FC.pTrans hGet? hTail?) with
          | some hv => some <$> mkCongrArg (← optApp ``SetLens.pred #[ι, σ, sl, tHit]) hv
          | none => pure none
        FC.pGet (← FC.pTrans (some eqOut) eqPred?) atomOut
      return some (← mkResPred sRest, ← mkImp (some eqAtom) restOutEq? (← mkUnfSame sRest), #[])
    let some hMemSl ← liftMF (do proveMem? (← optApp ``SetLens.tags #[ι, σ, sl]) tHit) | return none
    let sRaw ← optAppMF ``SetLens.set #[ι, σ, sl, sRest, tHit, vVal]
    let s' ← liftMF (reduceSetLensSetExpr sRaw)
    let eqU0 ← if isRest then
        optAppMF ``SetLens.unfocusRest1_set
          #[ι, σ, dec, sl, sRest, hidE, tHit, hMemSl, hNin?.get!, vVal]
      else optAppMF ``SetLens.unfocus1_set #[ι, σ, dec, sl, sRest, tHit, hMemSl, vVal]
    let (res, eqU) ← if s' == sRaw then pure (← mkResPred sRaw, eqU0) else
      let (r0, r1) := (← mkResPred sRaw, ← mkResPred s')
      pure (r1, ← liftMF (do mkEqTrans eqU0 (← mkHintEq r0 r1)))
    return some (res, ← mkImp (some eqOut) restOutEq? eqU, #[])
  if !sameRest && (← isDefEqRedMF atomOut cleanA) then
    let stRest ← optAppMF ``StateLens.atom #[ι, σ, L, tHit, sRest]
    if ← isDefEqDefMF cleanA stRest then
      let eqL ← liftMF (mkHintEq atomOut stRest)
      return some (← mkResPred sRest, ← mkImp (some eqL) restOutEq? (← mkUnfSame sRest), #[])
  return none
private def carveScanTagsGo (isRest : Bool) (ι σ L s tgtAddr : Lean.Expr)
    (hid allTags tgtPrefixes : Array Lean.Expr) (tgtConst? : Option (Lean.Expr × Nat))
    (tgtKey? : Option Lean.Expr) (eqCheck : Lean.Expr → Lean.Expr → BaseIO Bool)
    (bucketKey : Lean.Expr → FC.GrindContextM (Option Lean.Expr))
    (mayOwn : Lean.Expr → Lean.Expr → FC.GrindContextM Bool) :
    Nat → Nat → Option (Nat × Nat) →
    Array (Lean.Expr × Lean.Expr × Option Lean.Expr) →
    Array (Lean.Expr × Lean.Expr × Option Lean.Expr) →
    Array (Lean.Expr × Lean.Expr × Option Lean.Expr) →
    GFast (Array (Lean.Expr × Lean.Expr × Option Lean.Expr))
  | 0, _, _, scH, bkH, fzH =>
    return if !scH.isEmpty then scH else if !bkH.isEmpty then bkH else fzH
  | rem + 1, i, bestSc?, scH, bkH, fzH => do
    if h : i < allTags.size then
      let t := allTags[i]
      let skip ← if isRest then withCtxG (anyAtomM hid (isDefEqNew · t)) else pure false
      if skip then
        return ← carveScanTagsGo isRest ι σ L s tgtAddr hid allTags tgtPrefixes tgtConst?
          tgtKey? eqCheck bucketKey mayOwn rem (i + 1) bestSc? scH bkH fzH
      let (cleanA, eqA?) ← withCtxG do
        normFocusedAtomExpr (← optApp ``StateLens.atom #[ι, σ, L, t, s])
      let some sAddr := extractTargetAddr? cleanA |
        return ← carveScanTagsGo isRest ι σ L s tgtAddr hid allTags tgtPrefixes tgtConst?
          tgtKey? eqCheck bucketKey mayOwn rem (i + 1) bestSc? scH bkH fzH
      let sameTy ← withCtxG (do isDefEqNew (← inferType sAddr) (← inferType tgtAddr))
      if !sameTy then
        return ← carveScanTagsGo isRest ι σ L s tgtAddr hid allTags tgtPrefixes tgtConst?
          tgtKey? eqCheck bucketKey mayOwn rem (i + 1) bestSc? scH bkH fzH
      match ← scoreAddrMatchIO eqCheck sAddr tgtAddr tgtPrefixes tgtConst? with
      | some sc =>
        let (bestSc'?, scH') := match bestSc? with
          | none => (some sc, #[(t, cleanA, eqA?)])
          | some bs =>
            if scoreGt sc bs then (some sc, #[(t, cleanA, eqA?)])
            else if sc == bs then (bestSc?, scH.push (t, cleanA, eqA?))
            else (bestSc?, scH)
        carveScanTagsGo isRest ι σ L s tgtAddr hid allTags tgtPrefixes tgtConst?
          tgtKey? eqCheck bucketKey mayOwn rem (i + 1) bestSc'? scH' bkH fzH
      | none =>
        let sameB ← match tgtKey? with
          | some tk => pure ((← liftG (bucketKey sAddr)) == some tk)
          | none => pure false
        if sameB then
          carveScanTagsGo isRest ι σ L s tgtAddr hid allTags tgtPrefixes tgtConst?
            tgtKey? eqCheck bucketKey mayOwn rem (i + 1) bestSc? scH
            (bkH.push (t, cleanA, eqA?)) fzH
        else if ← liftG (mayOwn sAddr tgtAddr) then
          carveScanTagsGo isRest ι σ L s tgtAddr hid allTags tgtPrefixes tgtConst?
            tgtKey? eqCheck bucketKey mayOwn rem (i + 1) bestSc? scH bkH
            (fzH.push (t, cleanA, eqA?))
        else
          carveScanTagsGo isRest ι σ L s tgtAddr hid allTags tgtPrefixes tgtConst?
            tgtKey? eqCheck bucketKey mayOwn rem (i + 1) bestSc? scH bkH fzH
    else return if !scH.isEmpty then scH else if !bkH.isEmpty then bkH else fzH
private def carveWsSlice (isRest : Bool) : FC.FrameProc := fun inp => runGFast do
  let tgt ← withCtxG (instM inp.tgt)
  let some tgtAddr := extractTargetAddr? tgt | return .noProgress
  let some (ws, wsEq?) ← withCtxG do
      let h := if isRest then ``Ws.Rest else ``Ws.At
      try some <$> alignWsExpr h (if isRest then 6 else 4) inp.src
      catch _ => pure none
    | return .noProgress
  let (ι, σ, dec, L, s, hid?, hidE) ← withCtxG do
    if isRest then
      let (ι, σ, d, L, s) := wsArgs5 ws; let hE := argAt ws 5
      return (ι, σ, d, L, s, ← evalListExpr? hE 64, hE)
    else
      let (ι, σ, d, L, s) ← wsAtArgs ws
      return (ι, σ, d, L, s, some #[], mkApp (mkConst ``List.nil [.zero]) ι)
  let some hid := hid? | return .noProgress
  let tagsE ← withCtxG (optApp ``StateLens.tags #[ι, σ, L])
  let some allTags ← withCtxG (evalListExpr? tagsE 64) | return .noProgress
  let mayOwn ← FC.addrMayOwnAddrHookRef.get
  let bucketKey ← FC.addrBaseBucketKeyHookRef.get
  let tgtKey? ← liftG (bucketKey tgtAddr)
  let env ← read
  let eqCheck (a b : Lean.Expr) : BaseIO Bool :=
    if a == b then pure true
    else (liftG (do return (← FC.proveArgEq? a b (useSolver := false)).isSome)) env
  let chosen ← carveScanTagsGo isRest ι σ L s tgtAddr hid allTags (peelAddrAddPrefixes tgtAddr)
    (addrConstOff? tgtAddr) tgtKey? eqCheck bucketKey mayOwn allTags.size 0 none #[] #[] #[]
  let #[(tHit, cleanA, eqA?)] := chosen | return .noProgress
  let some hMem ← withCtxG (do proveLocalOrDecide? (← mkAppM ``Membership.mem #[tagsE, tHit]))
    | return .noProgress
  let hNin? ← if isRest then withCtxG do
    proveLocalOrDecide? (← mkAppM ``Not #[← mkAppM ``Membership.mem #[hidE, tHit]]) else pure none
  if isRest && hNin?.isNone then return .noProgress
  withCtxG do
    let eqF ← if isRest then
        optApp ``Ws.focusRest1 #[ι, σ, dec, L, s, hidE, tHit, hMem, hNin?.get!]
      else optApp ``Ws.focus1 #[ι, σ, dec, L, s, tHit, hMem]
    let rhsRaw := (← inferType eqF).eq?.get!.2.2.consumeMData
    let restA := (splitSepTreeAtoms rhsRaw).back!; let sepC := rhsRaw.appFn!.appFn!
    let (rhs, eqFull0) ← match eqA? with
      | none => pure (rhsRaw, eqF)
      | some eqA => pure (mkApp2 sepC cleanA restA,
          ← mkEqTrans eqF (← mkCongrFun (← mkCongrArg sepC eqA) restA))
    let eqFull ← FC.pGet (← FC.pTrans wsEq? (some eqFull0)) inp.src
    let desc := MessageData.ofFormat "StateLens focus " ++ MessageData.ofExpr tHit
    return .rewrite rhs eqFull desc
      (carveWsFold isRest ι σ dec L s hidE tHit hMem hNin? sepC cleanA restA eqA?)

public def wsRestProcImpl : FC.FrameProc := carveWsSlice true
public def wsAtFrameProcImpl : FC.FrameProc := carveWsSlice false
private def proveSetLensAtEq? (ι σ L sSrc sTgt : Lean.Expr) :
    MetaM (Option Lean.Expr) := runMFast do
  if ← isDefEqDefMF sSrc sTgt then
    return some (← liftMF do
      mkHintEq (← optApp ``Ws.At #[ι, σ, L, sSrc]) (← optApp ``Ws.At #[ι, σ, L, sTgt]))
  unless L.isAppOfArity ``SetLens.toStateLens 3 do return none
  let sl := argAt L 2
  let tagsE ← optAppMF ``SetLens.tags #[ι, σ, sl]
  let some allTags ← liftMF (evalListExpr? tagsE 64) | return none
  let tagEqs? ← foldIdxMF allTags (some #[]) fun _ t acc? => do
    let some acc := acc? | return none
    let gSrc ← optAppMF ``SetLens.get #[ι, σ, sl, sSrc, t]
    let gTgt ← optAppMF ``SetLens.get #[ι, σ, sl, sTgt, t]
    let (vSrc, hSrc?) ← liftMF (simpSetGetLoop gSrc)
    let (vTgt, hTgt?) ← liftMF (simpSetGetLoop gTgt)
    unless ← isDefEqDefMF vSrc vTgt do return none
    let hFull ← liftMF do
      let hMid? ← if vSrc == vTgt then pure none else pure (some (← mkHintEq vSrc vTgt))
      let h ← FC.pGet (← FC.pTrans (← FC.pTrans hSrc? hMid?) (← FC.pSymm hTgt?)) gSrc
      return mkPropHint h (← mkEq gSrc gTgt)
    return some (acc.push hFull)
  let some tagEqs := tagEqs? | return none
  liftMF do
    let .succ u ← getLevel ι | return none
    let predLam ← withLocalDeclD `k ι fun k => do
      mkLambdaFVars #[k] (← mkEq (← optApp ``SetLens.get #[ι, σ, sl, sSrc, k])
        (← optApp ``SetLens.get #[ι, σ, sl, sTgt, k]))
    let nilE := mkApp (mkConst ``List.nil [u]) ι
    let basePf ← withLocalDeclD `k ι fun k => do
      withLocalDeclD `hk (← mkMemE nilE k) fun hk => do
        let bodyTy := predLam.bindingBody!.instantiate1 k
        mkLambdaFVars #[k, hk] (← mkAppOptM ``False.elim #[some bodyTy,
          some (← mkAppM ``List.not_mem_nil #[hk])])
    let (_, curPf) ← foldRevIdxM allTags (nilE, basePf) fun i t (curList, curPf) => do
      let pairPf ← mkAppM ``And.intro #[tagEqs[i]!, curPf]
      let curPf' ← mkAppM ``Iff.mpr #[← mkAppOptM ``List.forall_mem_cons
        #[some ι, some predLam, some t, some curList], pairPf]
      return (← mkAppM ``List.cons #[t, curList], curPf')
    let allTy ← withLocalDeclD `k ι fun k => do
      mkForallFVars #[k] (← mkArrow (← mkMemE tagsE k) (predLam.bindingBody!.instantiate1 k))
    return some (← optApp ``SetLens.At_congr_get #[ι, σ, sl, sTgt, sSrc, mkPropHint curPf allTy])
private def wsAtTProcScanGo (tgt wsTgt ι σ dec L sTgt tagsE : Lean.Expr)
    (srcs : Array Lean.Expr) : Nat → Nat → GFast FC.TProcResult
  | 0, _ => return .noProgress
  | rem + 1, i => do
    if h : i < srcs.size then
      let src ← withCtxG (instM srcs[i])
      if let some wsSrc ← withCtxG (matchWsExpr? ``Ws.At 4 src) then
        if ← withCtxG (isDefEqNew L (argAt wsSrc 2)) then
          if let some eqAt ← withCtxG (proveSetLensAtEq? ι σ L (argAt wsSrc 3) sTgt) then
            let imp ← withCtxG do
              let eqS? ← if src == wsSrc then pure none else pure (some (← mkHintEq src wsSrc))
              let eqT? ← if wsTgt == tgt then pure none else pure (some (← mkHintEq wsTgt tgt))
              mkWsCastLam src (← FC.pGet (← FC.pTrans (← FC.pTrans eqS? (some eqAt)) eqT?) src)
            return .split src imp (MessageData.ofFormat "StateLens At congr")
      if let some wsRest ← withCtxG (matchWsExpr? ``Ws.Rest 6 src) then
        let (_, _, _, L', sRest) := wsArgs5 wsRest; let hidE := argAt wsRest 5
        if ← withCtxG (isDefEqNew L L') then
          if let some tags ← withCtxG (evalListExpr? hidE 64) then
            if !tags.isEmpty then
              let res? ← withCtxG do
                try
                  let (memPfs, nePfs) ← tagMemNeProofs tagsE tags
                  let eqF ← mkFocusEqAny ι σ dec L sTgt none tagsE tags memPfs nePfs
                  let (rhs0, eq0) ← normFocusPrefix eqF tags.size
                  let restOrig := (splitSepTreeAtoms rhs0).back!
                  let (rhsF, eqAll) ← if restOrig == src then pure (rhs0, eq0) else do
                    let some hAgr ← proveAgreeOutsideMeta? ι σ dec L hidE sTgt sRest
                      | failStr "agree"
                    let hRC ← optApp ``Ws.rest_congr #[ι, σ, dec, L, hidE, sTgt, sRest, hAgr]
                    let hR0 ← optApp ``Ws.Rest #[ι, σ, dec, L, sRest, hidE]
                    let hTail ← FC.pGet
                      (← FC.pTrans (some hRC) (some (← mkHintEq hR0 src))) restOrig
                    let (r', hR) ← replaceSepTail rhs0 src hTail tags.size
                    pure (r', ← mkEqTrans eq0 hR)
                  let eqFull ← if wsTgt == tgt then pure eqAll else
                    FC.pGet (← FC.pTrans (some (← mkHintEq tgt wsTgt)) (some eqAll)) tgt
                  return some (rhsF, ← mkWsCastLam rhsF (← mkEqSymm eqFull), tags.size)
                catch _ => pure none
              if let some (rhsF, imp, k) := res? then
                return .split rhsF imp (MessageData.ofFormat s!"StateLens expand {k}")
      wsAtTProcScanGo tgt wsTgt ι σ dec L sTgt tagsE srcs rem (i + 1)
    else return .noProgress

public def wsAtTProcImpl : FC.TargetProc := fun inp => runGFast do
  let tgt ← withCtxG (instM inp.tgt)
  let some wsTgt ← withCtxG (matchWsExpr? ``Ws.At 4 tgt) | return .noProgress
  let (ι, σ, dec, L, sTgt) ← withCtxG (wsAtArgs wsTgt)
  let tagsE ← withCtxG (optApp ``StateLens.tags #[ι, σ, L])
  wsAtTProcScanGo tgt wsTgt ι σ dec L sTgt tagsE inp.srcs inp.srcs.size 0

/-! ### 4.6 Call-Boundary `slice_congr` / `ws_congr` & `fcall!` Pure-Goal Closer -/
private def sliceLenNames : Array Name := #[
  ``List.length_set, ``List.length_take, ``List.length_drop, ``List.length_append,
  ``List.length_replicate, ``Array.size_set, ``Array.size_setIfInBounds]
private def slicePass1Names : Array Name := #[
  ``LeanQbe.T.FC.Ext.take_slice_replace_of_le, ``LeanQbe.T.FC.Ext.drop_slice_replace_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_set_of_le, ``LeanQbe.T.FC.Ext.array_extract_set_of_lt,
  ``LeanQbe.T.FC.Ext.array_extract_setIfInBounds_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_setIfInBounds_of_lt]
private def slicePass2Names : Array Name := #[
  ``List.take_set_of_le, ``List.drop_set_of_lt, ``List.take_append_of_le_length,
  ``LeanQbe.T.FC.Ext.take_set_of_le, ``LeanQbe.T.FC.Ext.drop_set_of_lt,
  ``LeanQbe.T.FC.Ext.take_append_of_le, ``LeanQbe.T.FC.Ext.drop_append_of_le,
  ``LeanQbe.T.FC.Ext.take_slice_replace_of_le, ``LeanQbe.T.FC.Ext.drop_slice_replace_of_le,
  ``List.length_set, ``List.length_take, ``List.length_drop, ``List.length_append,
  ``List.length_replicate, ``List.length_cons, ``List.length_nil,
  ``List.set_set, ``List.take_take, ``List.drop_drop, ``Nat.min_eq_left, ``Nat.min_eq_right,
  ``Array.toList_set, ``Array.toList_setIfInBounds, ``Array.toList_extract,
  ``List.extract_eq_take_drop, ``Array.size_set, ``Array.size_setIfInBounds,
  ``LeanQbe.T.FC.Ext.array_toList_set, ``LeanQbe.T.FC.Ext.array_toList_setIfInBounds,
  ``LeanQbe.T.FC.Ext.array_toList_extract, ``LeanQbe.T.FC.Ext.array_size_set_eq,
  ``LeanQbe.T.FC.Ext.array_size_setIfInBounds_eq, ``LeanQbe.T.FC.Ext.array_extract_set_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_set_of_lt, ``LeanQbe.T.FC.Ext.array_extract_setIfInBounds_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_setIfInBounds_of_lt]
private def setLensSimpNames : Array Name := #[
  ``SetLens.get_set_self, ``SetLens.get_set_ne, ``Ws.Store.get_set_self, ``Ws.Store.get_set_ne]
private def setLensUnfolds : Array Name := #[``SetLens.toStateLens]
private def mkSimpCtxNames (names : Array Name) (unfolds : Array Name := #[]) :
    MetaM Simp.Context := do
  let thms1 ← foldIdxM names {} fun _ nm t => t.addConst nm
  let thms2 ← foldIdxM unfolds thms1 fun _ nm t => t.addDeclToUnfold nm
  Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms2]) (congrTheorems := ← Meta.getSimpCongrTheorems)
private def proveLocalEqChain? (eqTy lhs rhs : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if ← isDefEqDef lhs rhs then return some (← mkHintEq lhs rhs)
  let edges ← foldIdxM (lctxDeclsOf (← getLCtx)) #[] fun _ d acc => do
    match (← instM d.type).consumeMData.eq? with
    | some (t, a, b) =>
      if ← isDefEqNew t eqTy then
        return (acc.push (a, b, d.toExpr)).push (b, a, ← mkEqSymm d.toExpr)
      return acc
    | none => return acc
  let some pf ← bfsEdgePath lhs rhs edges (fun _ _ p pfUV => mkEqTrans p pfUV) | return none
  return some (mkPropHint pf (← mkEq lhs rhs))
private def tryOmegaClose (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let some g' ← g.falseOrByContra | return true
    g'.withContext do Elab.Tactic.Omega.omega (← getLocalHyps).toList g'
    return true
  catch _ => restoreState saved; return false
private def tryCloseTriv (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try g.refl; return true catch _ => restoreState saved
  try g.assumption; return true catch _ => restoreState saved
  let ok ← g.withContext do
    if let some (eqTy, l, r) := (← instM (← g.getType)).consumeMData.eq? then
      if let some pf ← proveLocalEqChain? eqTy l r then assignM g pf; return true
    return false
  if ok then return true
  restoreState saved; return false
private def tryDischargeSliceProp (prop : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if let some pf ← proveLocalOrDecide? prop then return some pf
  let saved ← saveState
  try
    let m ← mkFreshExprMVar prop
    if ← tryOmegaClose m.mvarId! then
      let pf ← instM m; if !pf.hasExprMVar then return some pf
    let (res?, _) ← Meta.simpGoal m.mvarId! (← mkSimpCtxNames sliceLenNames) (simprocs := #[])
    match res? with
    | none => let pf ← instM m; if !pf.hasExprMVar then return some pf
    | some (_, g1) =>
      if ← tryOmegaClose g1 then let pf ← instM m; if !pf.hasExprMVar then return some pf
  catch _ => pure ()
  restoreState saved; return none
private def simpGoalNames (g : MVarId) (names : Array Name) (unfolds : Array Name := #[]) :
    MetaM (Option MVarId) := do
  let ctx ← mkSimpCtxNames names unfolds
  let (res?, _) ← Meta.simpGoal g ctx (simprocs := #[])
    (discharge? := some fun e => tryDischargeSliceProp e)
  return res?.map (·.2)
private def trySliceListSimp (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let some g1 ← simpGoalNames g slicePass1Names | return true
    let some g2 ← simpGoalNames g1 slicePass2Names | return true
    if ← tryCloseTriv g2 then return true
    restoreState saved; return false
  catch _ => restoreState saved; return false
private def matchListPairDir (aL aR xs ys pf : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if (← isDefEqDef aL xs) && (← isDefEqDef aR ys) then return some pf
  if (← isDefEqDef aL ys) && (← isDefEqDef aR xs) then return some (← mkEqSymm pf)
  return none
private def collectTakeCands (xs ys : Lean.Expr) (k? : Option Lean.Expr)
    (decls : Array LocalDecl) : MetaM (Array (Lean.Expr × Lean.Expr)) :=
  foldIdxM decls #[] fun _ d acc => do
    let some (_, l, r) := (← instM d.type).consumeMData.eq? | return acc
    let (lC, rC) := (l.consumeMData, r.consumeMData)
    unless lC.isAppOfArity ``List.take 3 && rC.isAppOfArity ``List.take 3 do return acc
    let (nL, xL, nR, xR) := (argAt lC 1, argAt lC 2, argAt rC 1, argAt rC 2)
    unless ← isDefEqNew nL nR do return acc
    match k? with
    | none =>
      match ← matchListPairDir xL xR xs ys d.toExpr with
      | some pf => return acc.push (nL, pf) | none => return acc
    | some k =>
      let (dL, dR) := (xL.consumeMData, xR.consumeMData)
      if dL.isAppOfArity ``List.drop 3 && dR.isAppOfArity ``List.drop 3 then
        if ← isDefEqNew (argAt dL 1) k then
          if ← isDefEqNew (argAt dR 1) k then
            match ← matchListPairDir (argAt dL 2) (argAt dR 2) xs ys d.toExpr with
            | some pf => return acc.push (nL, pf) | none => return acc
      return acc
private def tryListTakeDropReassemble (g : MVarId) (_eqTy xs ys : Lean.Expr) : MetaM Bool := do
  let decls ← g.withContext lctxDecls
  let cands ← g.withContext (collectTakeCands xs ys none decls)
  let hit? ← findIdxM cands fun _ (k, hTake) => do
    let saved ← saveState
    let ok ← try
      let mDropId ← g.withContext do
        let mDrop ← mkFreshExprMVar (← mkEq (← mkAppM ``List.drop #[k, xs])
          (← mkAppM ``List.drop #[k, ys]))
        assignM g (← mkAppM ``LeanQbe.T.FC.Ext.list_eq_of_take_drop #[k, hTake, mDrop])
        return mDrop.mvarId!
      trySliceListSimp mDropId
    catch _ => pure false
    if ok then return some ()
    restoreState saved
    let midCands ← g.withContext (collectTakeCands xs ys (some k) decls)
    findIdxM midCands fun _ (len, hMid) => do
      let saved3 ← saveState
      let ok3 ← try
        let mSufId ← g.withContext do
          let idx ← mkAppM ``HAdd.hAdd #[k, len]
          let mSuf ← mkFreshExprMVar (← mkEq (← mkAppM ``List.drop #[idx, xs])
            (← mkAppM ``List.drop #[idx, ys]))
          assignM g (← mkAppM ``LeanQbe.T.FC.Ext.list_eq_of_slice_agree
            #[k, len, hTake, hMid, mSuf])
          return mSuf.mvarId!
        trySliceListSimp mSufId
      catch _ => pure false
      if ok3 then return some ()
      restoreState saved3; return none
  return hit?.isSome
private def tryCloseAtomEqByAgree (g : MVarId) (lhs rhs : Lean.Expr) : MetaM Bool :=
  g.withContext <| runMFast do
    let (lC, rC) := (lhs.consumeMData, rhs.consumeMData)
    unless lC.isAppOfArity ``StateLens.atom 5 && rC.isAppOfArity ``StateLens.atom 5 do return false
    let (ι, σ, L, t, s1) := (argAt lC 0, argAt lC 1, argAt lC 2, argAt lC 3, argAt lC 4)
    let (L', t', s0) := (argAt rC 2, argAt rC 3, argAt rC 4)
    unless (← isDefEqNewMF L L') && (← isDefEqNewMF t t') do return false
    let some dec ← liftMF (try pure (some (← synthInstance (← mkAppM ``DecidableEq #[ι])))
      catch _ => pure none) | return false
    let tagsE ← optAppMF ``StateLens.tags #[ι, σ, L]
    let some hk ← liftMF (proveMem? tagsE t) | return false
    let hit? ← findIdxMF (lctxDeclsOf (mCtx (← read)).lctx) fun _ d => do
      let dty ← liftMF (do withReducible (whnf (← instM d.type)))
      if dty.isAppOfArity ``Ws.AgreeOutside 7 then
        let (dL, sub, a, b) := (argAt dty 3, argAt dty 4, argAt dty 5, argAt dty 6)
        if ← isDefEqNewMF L dL then
          if let some hnin ← liftMF (proveNotMem? sub t) then
            let hAgr? ← if (← isDefEqDefMF a s0) && (← isDefEqDefMF b s1) then pure (some d.toExpr)
              else if (← isDefEqDefMF a s1) && (← isDefEqDefMF b s0) then
                some <$> optAppMF ``Ws.AgreeOutside.symm #[ι, σ, dec, L, sub, s1, s0, d.toExpr]
              else pure none
            if let some hAgr := hAgr? then
              let pf ← optAppMF ``Ws.AgreeOutside.congr_atom
                #[ι, σ, dec, L, sub, s0, s1, hAgr, t, hk, hnin]
              assignMF g (mkPropHint pf (← liftMF g.getType)); return some ()
      return none
    return hit?.isSome
private def tryCloseSetLensGoal (g : MVarId) : MetaM (Option MVarId) := do
  let some g1 ← simpGoalNames g setLensSimpNames setLensUnfolds | return none
  if ← tryCloseTriv g1 then return none
  if ← tryOmegaClose g1 then return none
  let ok ← g1.withContext do
    if let some pf ← proveLocalOrDecide? (← instM (← g1.getType)) then assignM g1 pf; return true
    return false
  return if ok then none else some g1
private def closeByCasesOnFVar (g : MVarId) (fv : FVarId) : MetaM (List MVarId) := do
  let some g1 ← tryCloseSetLensGoal g | return []
  let saved ← saveState
  try
    let subs ← g1.cases fv
    let remRev ← foldIdxM subs ([] : List MVarId) fun _ sub remRev => do
      let some g' ← tryCloseSetLensGoal sub.mvarId | return remRev
      let ctx ← mkSimpCtxNames setLensSimpNames setLensUnfolds
      let (res?, _) ← Meta.simpGoal g' ctx (simprocs := #[])
        (fvarIdsToSimp := ← g'.getNondepPropHyps)
        (discharge? := some fun e => tryDischargeSliceProp e)
      match res? with
      | some (_, g'') =>
        if ← tryCloseTriv g'' then return remRev
        if ← tryOmegaClose g'' then return remRev
        return g'' :: remRev
      | none => return remRev
    return remRev.reverse
  catch _ => restoreState saved; return [g1]
private def tryCloseIntroRefl (g : MVarId) (n : Nat) : MetaM Bool := do
  let saved ← saveState
  try let (_, g1) ← g.introN n; g1.refl; return true
  catch _ => restoreState saved; return false
private def tryCloseAddrEq (g : MVarId) : MetaM Bool := do
  if ← tryCloseTriv g then return true
  if ← tryOmegaClose g then return true
  let saved ← saveState
  let ok ← g.withContext do
    if let some pf ← proveLocalOrDecide? (← instM (← g.getType)) then assignM g pf; return true
    return false
  if ok then return true
  restoreState saved; return false
private def tryCloseSubByAgree (g : MVarId) (ty lS rS : Lean.Expr) : MetaM Bool :=
  g.withContext <| runMFast do
    let (ι, σ, L, s1, sub) := (argAt lS 0, argAt lS 1, argAt lS 2, argAt lS 3, argAt lS 4)
    let (L', s0, sub') := (argAt rS 2, argAt rS 3, argAt rS 4)
    unless (← isDefEqNewMF L L') && (← isDefEqRedMF sub sub') do return false
    let some dec ← liftMF (try pure (some (← synthInstance (← mkAppM ``DecidableEq #[ι])))
      catch _ => pure none) | return false
    let tagsE ← optAppMF ``StateLens.tags #[ι, σ, L]
    let some hSub ← liftMF (proveSubset? ι sub tagsE) | return false
    let hit? ← findIdxMF (lctxDeclsOf (mCtx (← read)).lctx) fun _ d => do
      let dty ← liftMF (do withReducible (whnf (← instM d.type)))
      if dty.isAppOfArity ``Ws.AgreeOutside 7 then
        let (dL, sub2, a, b) := (argAt dty 3, argAt dty 4, argAt dty 5, argAt dty 6)
        if ← isDefEqNewMF L dL then
          let ha? ← if (← isDefEqDefMF a s0) && (← isDefEqDefMF b s1) then pure (some d.toExpr)
            else if (← isDefEqDefMF a s1) && (← isDefEqDefMF b s0) then
              some <$> optAppMF ``Ws.AgreeOutside.symm #[ι, σ, dec, L, sub2, s1, s0, d.toExpr]
            else pure none
          if let some ha := ha? then
            let disjTy ← liftMF <| withLocalDeclD `k ι fun k => do
              mkForallFVars #[k] (← mkArrow (← mkMemE sub k) (← mkNotMemE sub2 k))
            if let some hDisj ← liftMF (proveLocalOrDecide? disjTy) then
              let pf ← optAppMF ``Ws.Sub_congr_of_agreeOutside
                #[ι, σ, dec, L, sub, sub2, s0, s1, hSub, hDisj, ha]
              assignMF g (mkPropHint pf ty); return some ()
      return none
    return hit?.isSome
private def unrollForallMemGo :
    Nat → MVarId → Array MVarId → MetaM (Option (Array MVarId))
  | 0, _, _ => return none
  | rem + 1, todo, leafGoals => do
    let t ← todo.withContext do withReducible (whnf (← instM (← todo.getType)))
    let .forallE nm α (.forallE _ mp body bi) _ := t | return none
    let xs ← todo.withContext (withDefault (whnf (argAt mp.consumeMData 3)))
    if xs.isAppOfArity ``List.nil 1 then
      let (_, g1) ← todo.intro1P; let (hF, g2) ← g1.intro1P
      return some (leafGoals ++ (← g2.cases hF).map (·.mvarId))
    if xs.isAppOfArity ``List.cons 3 then
      let (a, l) := (argAt xs 1, argAt xs 2)
      let (gHd, gTl) ← todo.withContext do
        let pLam := Lean.Expr.lam nm α body bi
        let mHd ← mkFreshExprMVar (body.instantiate1 a)
        let tlTy ← withLocalDecl nm bi α fun x => do
          mkForallFVars #[x] (← mkArrow (← mkMemE l x) (body.instantiate1 x))
        let mTl ← mkFreshExprMVar tlTy
        let hIff ← mkAppOptM ``List.forall_mem_cons #[some α, some pLam, some a, some l]
        let pf ← mkAppM ``Iff.mpr #[hIff, ← mkAppM ``And.intro #[mHd, mTl]]
        assignM todo (mkPropHint pf t)
        return (mHd.mvarId!, mTl.mvarId!)
      unrollForallMemGo rem gTl (leafGoals.push gHd)
    else return none
private def evalSliceCongrGo : Nat → MVarId → MFast (List MVarId)
  | 0, g => return [g]
  | fuel + 1, g => do
    let (ty, tyW) ← liftMF <| g.withContext do
      let ty ← instM (← g.getType); return (ty, ← withReducible (whnf ty))
    if tyW.isAppOfArity ``Ws.AgreeOutside 7 then
      let (ι, σ, dec, L, hid) := wsArgs5 tyW; let (s0, s1) := (argAt tyW 5, argAt tyW 6)
      let ok ← liftMF <| g.withContext do
        if let some pf ← proveAgreeOutsideMeta? ι σ dec L hid s0 s1 then
          assignM g (mkPropHint pf ty); return true
        return false
      if ok then return []
      let (fvs, g1) ← liftMF (g.introN 3)
      return ← liftMF (closeByCasesOnFVar g1 fvs[0]!)
    if let some (eqTy, lhs, rhs) := tyW.consumeMData.eq? then
      if ← liftMF (tryCloseTriv g) then return []
      if let (some lR, some rR) ← liftMF (g.withContext do
          pure (← matchWsExpr? ``Ws.Rest 6 lhs, ← matchWsExpr? ``Ws.Rest 6 rhs)) then
        let (ι, σ, dec, L, s0) := wsArgs5 lR; let hid := argAt lR 5
        let (_, _, _, L', s1) := wsArgs5 rR; let hid' := argAt rR 5
        let ok ← liftMF <| g.withContext do
          if (← isDefEqNew L L') && (← isDefEqRed hid hid') then
            if let some hAgr ← proveAgreeOutsideMeta? ι σ dec L hid s0 s1 then
              let pf ← optApp ``Ws.rest_congr #[ι, σ, dec, L, hid, s0, s1, hAgr]
              assignM g (mkPropHint pf ty)
              return true
          return false
        if ok then return []
        match ← liftMF (do g.apply (← mkConstWithFreshMVarLevels ``Ws.rest_congr)) with
        | [gAgr] => return ← evalSliceCongrGo fuel gAgr
        | gs => return gs
      if let (some lS, some rS) ← liftMF (g.withContext do
          pure (← matchWsExpr? ``Ws.Sub 5 lhs, ← matchWsExpr? ``Ws.Sub 5 rhs)) then
        if ← liftMF (tryCloseSubByAgree g ty lS rS) then return []
        match ← liftMF (do g.apply (← mkConstWithFreshMVarLevels ``Ws.Sub_congr)) with
        | [gSub] => return ← evalSliceCongrGo fuel gSub
        | gs => return gs
      if let (some _, some _) ← liftMF (g.withContext do
          pure (← matchWsExpr? ``Ws.At 4 lhs, ← matchWsExpr? ``Ws.At 4 rhs)) then
        match ← liftMF (do g.apply (← mkConstWithFreshMVarLevels ``Ws.At_congr)) with
        | [gAt] => return ← evalSliceCongrGo fuel gAt
        | gs => return gs
      if ← liftMF (tryCloseAtomEqByAgree g lhs rhs) then return []
      let (lC, rC) := (lhs.consumeMData, rhs.consumeMData)
      let spatialThm? : Option Name :=
        if lC.isAppOfArity ``LeanQbe.T.array 3 && rC.isAppOfArity ``LeanQbe.T.array 3 then
          some ``LeanQbe.T.FC.Ext.array_congr_eq
        else if lC.isAppOfArity ``LeanQbe.T.array64 2 && rC.isAppOfArity ``LeanQbe.T.array64 2 then
          some ``LeanQbe.T.FC.Ext.array64_congr_eq
        else if lC.isAppOfArity ``LeanQbe.T.bytes 2 && rC.isAppOfArity ``LeanQbe.T.bytes 2 then
          some ``LeanQbe.T.FC.Ext.bytes_congr_eq
        else none
      if let some thm := spatialThm? then
        match ← liftMF (g.apply (mkConst thm)) with
        | [gA, gV] =>
          let remA := if ← liftMF (tryCloseAddrEq gA) then [] else [gA]
          return remA ++ (← evalSliceCongrGo fuel gV)
        | gs => return gs
      if ← liftMF (trySliceListSimp g) then return []
      let eqTyC := eqTy.consumeMData
      if eqTyC.isAppOfArity ``Array 1 then
        if let some sArr ← liftMF (some <$> saveState) then
          let okArr ← liftMF <| try
            match ← g.apply (← mkConstWithFreshMVarLevels ``Array.ext') with
            | [gL] => return (← runMFast (evalSliceCongrGo fuel gL)).isEmpty
            | _ => return false
          catch _ => pure false
          if okArr then return []
          liftMF (restoreState sArr)
      if eqTyC.isAppOfArity ``List 1 then
        if ← liftMF (tryListTakeDropReassemble g eqTy lhs rhs) then return []
      match ← liftMF (tryCloseSetLensGoal g) with | none => return [] | some g' => return [g']
    if ← liftMF (tryCloseIntroRefl g 2) then return []
    if ← liftMF (tryCloseIntroRefl g 3) then return []
    if let .forallE _ _ (.forallE _ memP _ _) _ := tyW then
      if memP.consumeMData.isAppOfArity ``Membership.mem 5 then
        if (← liftMF (g.withContext (evalListExpr? (argAt memP.consumeMData 3) 64))).isSome then
          if let some sUnroll ← liftMF (some <$> saveState) then
            let unrolled? ← liftMF (try unrollForallMemGo 64 g #[] catch _ => pure none)
            if let some leafGoals := unrolled? then
              return ← foldIdxMF leafGoals [] fun _ lg acc =>
                return acc ++ (← evalSliceCongrGo fuel lg)
            liftMF (restoreState sUnroll)
    let (fvs, g1) ← liftMF (g.introN 2)
    liftMF (closeByCasesOnFVar g1 fvs[0]!)
private def evalSliceCongrMeta (g : MVarId) : MetaM (List MVarId) :=
  runMFast (evalSliceCongrGo 32 g)

public def evalSliceCongrImpl : TacticM Unit := focus do
  replaceMainGoal (← evalSliceCongrMeta (← getMainGoal))
public def evalGrindSliceCongrImpl : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let gs ← evalSliceCongrMeta g.mvarId
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g (← g.mvarId.getDecl).lctx gs)
private def isSliceCongrHead (n : Name) : Bool :=
  n == ``Ws.At || n == ``Ws.Rest || n == ``Ws.Sub || n == ``StateLens.atom ||
  n == ``SetLens.get || n == ``Ws.Store.get ||
  n == ``LeanQbe.T.array || n == ``LeanQbe.T.array64 || n == ``LeanQbe.T.bytes ||
  n == ``List.take || n == ``List.drop || n == ``List.set ||
  n == ``Array.extract || n == ``Array.toList || n == ``Array.set || n == ``Array.setIfInBounds
private def isEligibleEqHeads (lhs rhs : Lean.Expr) : Bool :=
  let lFn := lhs.consumeMData.getAppFn.constName?
  let rFn := rhs.consumeMData.getAppFn.constName?
  (lFn.map isSliceCongrHead).getD false || (rFn.map isSliceCongrHead).getD false ||
    ((lFn.map (·.toString.endsWith ".get")).getD false &&
     (rFn.map (·.toString.endsWith ".get")).getD false)
private def isEligibleStateLensGoal (prop : Lean.Expr) : MetaM Bool := do
  let p ← withReducible (whnf prop)
  if p.isAppOfArity ``Ws.AgreeOutside 7 then return true
  if let some (ty, lhs, rhs) := p.consumeMData.eq? then
    if isEligibleEqHeads lhs rhs then return true
    let tyC := ty.consumeMData
    if tyC.isAppOfArity ``List 1 || tyC.isAppOfArity ``Array 1 then
      let hit? ← findIdxM (lctxDeclsOf (← getLCtx)) fun _ d => do
        if let some (_, dl, _) := (← instM d.type).consumeMData.eq? then
          let df := dl.consumeMData.getAppFn.constName?
          if df == some ``List.take || df == some ``List.drop || df == some ``Array.extract then
            return some ()
        return none
      return hit?.isSome
    return false
  if let .forallE _ _ (.forallE _ memP body _) _ := p then
    if memP.consumeMData.isAppOfArity ``Membership.mem 5 then
      let bodyEq := match body with | .forallE _ _ b _ => b | b => b
      if let some (_, l, r) := bodyEq.consumeMData.eq? then return isEligibleEqHeads l r
  return false
private def closeStateLensPureGoalMeta (prop : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let saved ← saveState
  try
    let m ← mkFreshExprMVar prop
    if (← evalSliceCongrMeta m.mvarId!).isEmpty then
      let pf ← instM m
      unless pf.hasExprMVar do return some pf
    restoreState saved; return none
  catch _ => restoreState saved; return none

/-- Call-boundary pure-goal closer registered with `FC.registerFcallPureCloser`. -/
public def closeStateLensPureGoalImpl (prop : Lean.Expr) :
    FC.GrindContextM (Option Lean.Expr) := do
  let prop ← FC.withCtx (instM prop)
  if prop.hasExprMVar then return none
  unless ← FC.withCtx (isEligibleStateLensGoal prop) do return none
  FC.withCtx (closeStateLensPureGoalMeta prop)

/-! ### 4.7 Pre-Call Auto-Focus & Post-Call Auto-Unfocus Hooks for `fcall` / `fcall!` -/
private def peelSpecOuterGo : Nat → Lean.Expr → MetaM Lean.Expr
  | 0, cur => return cur
  | rem + 1, cur => do
    let fn := cur.getAppFn
    if cur.isForall || fn.isConstOf ``Exists || fn.isConstOf ``And ||
        fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``LeanQbe.T.wp ||
        fn.isConstOf ``LeanQbe.T.wpRo || fn.isConstOf ``LeanQbe.T.wpRoInd then return cur
    if (← FC.spatialView? cur).isSome then return cur
    let next := (← withDefault (whnf cur)).cleanupAnnotations.headBeta
    if next == cur then return cur else peelSpecOuterGo rem next
private def peelSpecOuter (ty0 : Lean.Expr) : MetaM Lean.Expr := do
  peelSpecOuterGo 8 (← instM ty0).cleanupAnnotations.headBeta
private def collectSpecSpatialAtomsGo :
    Nat → Lean.Expr → Array FVarId → Array (Lean.Expr × Array Lean.Expr) →
    MetaM (Array (Lean.Expr × Array Lean.Expr))
  | 0, _, _, acc => return acc
  | fuel + 1, ty0, dummyIds, acc => do
    let tyW ← peelSpecOuter ty0
    if tyW.isAppOfArity ``Exists 2 then
      let α := argAt tyW 0; let p := argAt tyW 1
      let n := match p with | .lam nm .. => nm | _ => `w
      withLocalDeclD n α fun x =>
        collectSpecSpatialAtomsGo fuel (mkApp p x).headBeta (dummyIds.push x.fvarId!) acc
    else if tyW.isAppOfArity ``And 2 then
      let acc1 ← collectSpecSpatialAtomsGo fuel (argAt tyW 0) dummyIds acc
      collectSpecSpatialAtomsGo fuel (argAt tyW 1) dummyIds acc1
    else if tyW.isForall then return acc
    else
      let fn := tyW.getAppFn
      if fn.isConstOf ``LeanQbe.T.wp || fn.isConstOf ``LeanQbe.T.wpRo ||
          fn.isConstOf ``LeanQbe.T.wpRoInd then return acc
      if let some (pred, mem) ← FC.spatialView? tyW then
        if !dummyIds.any (mem.containsFVar ·) then return acc.push (mem, splitSepTreeAtoms pred)
      return acc
private def sliceAtomMatchesTarget (dummyIds : Array FVarId) (cleanA tgt0 : Lean.Expr) :
    MetaM Bool := do
  let tgt := (← instM tgt0).cleanupAnnotations.headBeta
  if tgt.getAppFn.isMVar || tgt.getAppFn.isFVar then return false
  if let (some sAddr, some tAddr) := (extractTargetAddr? cleanA, extractTargetAddr? tgt) then
    if dummyIds.any (tAddr.containsFVar ·) then return false
    unless ← isDefEqNew (← inferType sAddr) (← inferType tAddr) do return false
    return (← isDefEqNew sAddr tAddr)
  let some cHead := cleanA.getAppFn.constName? | return false
  if isPrimitiveHeadName cHead || isWsProtectedName cHead then return false
  unless tgt.getAppFn.constName? == some cHead &&
      cleanA.getAppNumArgs == tgt.getAppNumArgs && cleanA.getAppNumArgs ≥ 2 do return false
  let (ca, ta) := (cleanA.getAppArgs, tgt.getAppArgs)
  let bad? ← findIdxM (ca.extract 0 (ca.size - 1)) fun k ck => do
    if dummyIds.any (ta[k]!.containsFVar ·) then return some ()
    if !(← isDefEqNew ck ta[k]!) then return some ()
    return none
  return bad?.isNone
private def hasWsAtWithLens (L : Lean.Expr) (atoms : Array Lean.Expr) : MetaM Bool :=
  anyAtomM atoms fun a => do
    if let some wsT ← matchWsExpr? ``Ws.At 4 a then isDefEqNew L (argAt wsT 2) else return false
private def matchTagsWalkGo (ι σ L s : Lean.Expr) (allTags siblingAtoms : Array Lean.Expr) :
    Nat → Lean.Expr → Array FVarId → Array Lean.Expr → MetaM (Array Lean.Expr)
  | 0, _, _, picked => return picked
  | fuel + 1, ty, dummies, picked => do
    let tyW ← peelSpecOuter ty
    if tyW.isAppOfArity ``Exists 2 then
      let α := argAt tyW 0; let p := argAt tyW 1
      let n := match p with | .lam nm .. => nm | _ => `w
      withLocalDeclD n α fun x =>
        matchTagsWalkGo ι σ L s allTags siblingAtoms fuel (mkApp p x).headBeta
          (dummies.push x.fvarId!) picked
    else if tyW.isAppOfArity ``And 2 then
      let p1 ← matchTagsWalkGo ι σ L s allTags siblingAtoms fuel (argAt tyW 0) dummies picked
      matchTagsWalkGo ι σ L s allTags siblingAtoms fuel (argAt tyW 1) dummies p1
    else if tyW.isForall then return picked
    else
      let fn := tyW.getAppFn
      if fn.isConstOf ``LeanQbe.T.wp || fn.isConstOf ``LeanQbe.T.wpRo ||
          fn.isConstOf ``LeanQbe.T.wpRoInd then return picked
      let some (pred, _) ← FC.spatialView? tyW | return picked
      let tgtAtoms := splitSepTreeAtoms pred
      if ← hasWsAtWithLens L tgtAtoms then return #[]
      foldIdxM tgtAtoms picked fun _ tgt out => do
        if tgt.getAppFn.isMVar then return out
        if ← anyAtomM siblingAtoms (sliceAtomMatchesTarget dummies · tgt) then return out
        let hit? ← findIdxM allTags fun _ tag => do
          if arrHas out tag then return none
          let (cleanA, _) ← normFocusedAtomExpr (← optApp ``StateLens.atom #[ι, σ, L, tag, s])
          if ← sliceAtomMatchesTarget dummies cleanA tgt then return some tag else return none
        return match hit? with | some tag => out.push tag | none => out
private def matchTagsForCallee (tySpec ι σ L s : Lean.Expr)
    (allTags siblingAtoms : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let raw ← matchTagsWalkGo ι σ L s allTags siblingAtoms 64 tySpec #[] #[]
  if raw.isEmpty then return #[]
  return allTags.filter (arrHas raw ·)
private def splitWsAtAndSiblings (atoms : Array Lean.Expr) :
    MetaM (Option Lean.Expr × Array Lean.Expr) :=
  foldIdxM atoms (none, #[]) fun _ a (wsAt?, sibs) => do
    if wsAt?.isNone then
      if let some ws ← matchWsExpr? ``Ws.At 4 a then return (some ws, sibs)
    return (wsAt?, sibs.push a)
private def focusWsTagsOnHyp (dPred dMem dExpr ι σ dec L s : Lean.Expr) (sl? : Option Lean.Expr)
    (tagsList : Lean.Expr) (tags : Array Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let (memPfs, nePfs) ← tagMemNeProofs tagsList tags
  let eqFocus ← mkFocusEqAny ι σ dec L s sl? tagsList tags memPfs nePfs
  let (newRhs, curPf) ← normFocusPrefix eqFocus tags.size
  let isThisWs (e : Lean.Expr) : MetaM Bool := do
    let some w ← matchWsExpr? ``Ws.At 4 e | return false
    isDefEqNew L (argAt w 2)
  let buildRepl (atomExpr : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let (_, wsEq?) ← alignWsExpr ``Ws.At 4 atomExpr
    return (newRhs, ← FC.pGet (← FC.pTrans wsEq? (some curPf)) atomExpr)
  let some (pred', eqPred) ← replaceInSepTreeMeta dPred isThisWs buildRepl | return none
  let pf ← mkEqMP (← mkCongrFun eqPred dMem) dExpr
  return some (mkApp pred' dMem, pf)

/-- Pre-call hook: automatically focuses `Ws.At` slices demanded by a callee's precondition. -/
public def autoFocusPreCallImpl (gSpec : MVarId) :
    MetaM (MVarId × Array FC.PreFocusToken) := withConfig (fun _ => {}) <| gSpec.withContext do
  let saved ← saveState
  try
    let specTy ← instM (← gSpec.getType)
    let prelim ← collectSpecSpatialAtomsGo 64 specTy #[] #[]
    if prelim.isEmpty then return (gSpec, #[])
    let specMems := prelim.map (·.1)
    foldIdxM (← lctxDecls) (gSpec, #[]) fun _ d (curG, tokens) => do
      let res? ← curG.withContext do
        let some (dPred, dMem) ← FC.spatialView? (← instM d.type) | return none
        unless ← anyAtomM specMems (isDefEqNew · dMem) do return none
        let (wsAt?, siblings) ← splitWsAtAndSiblings (← splitSepTreeAtomsM dPred)
        let some wsAt := wsAt? | return none
        let (ι, σ, dec, L, s) ← wsAtArgs wsAt
        let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (argAt L 2) else none
        let tagsList ← match sl? with
          | some sl => optApp ``SetLens.tags #[ι, σ, sl]
          | none => optApp ``StateLens.tags #[ι, σ, L]
        let some allTags ← evalListExpr? tagsList 64 | return none
        let tags ← matchTagsForCallee specTy ι σ L s allTags siblings
        if tags.isEmpty then return none
        let some curDecl := (← getLCtx).find? d.fvarId | return none
        let some (newTy, newPf) ←
          focusWsTagsOnHyp dPred dMem curDecl.toExpr ι σ dec L s sl? tagsList tags | return none
        return some (L, tags, newTy, newPf)
      match res? with
      | some (L, tags, newTy, newPf) =>
        let (nextG, newFv) ← replaceHypHideOld curG d.fvarId d.userName newTy newPf
        let tok : FC.PreFocusToken :=
          { oldFVarId := d.fvarId, newFVarId := newFv, hypName := d.userName, wsLens := L, tags }
        return (nextG, tokens.push tok)
      | none => return (curG, tokens)
  catch _ => restoreState saved; return (gSpec, #[])
private def hideStaleFVarsGo (ids : Array FVarId) : Nat → Nat → LocalContext → LocalContext
  | 0, _, lc => lc
  | rem + 1, i, lc =>
    if h : i < ids.size then
      let fid := ids[i]
      hideStaleFVarsGo ids rem (i + 1) (if lc.contains fid then lc.setKind fid .implDetail else lc)
    else lc

/-- Post-call hook: automatically folds focused `Ws.Rest` slices back into `Ws.At` on return. -/
public def autoUnfocusPostCallImpl (mvarId : MVarId) (parent : LocalContext)
    (tokens : Array FC.PreFocusToken) : MetaM MVarId := do
  if tokens.isEmpty then return mvarId
  let tgt ← mvarId.withContext (do instM (← mvarId.getType))
  let decls1 ← mvarId.withContext lctxDecls
  let cur ← foldIdxM decls1 mvarId fun _ d cur => do
    if parent.contains d.fvarId then return cur
    let activeRest ← cur.withContext do
      let some (pred, mem) ← FC.spatialView? (← instM d.type) | return false
      let m0 := mem.consumeMData
      if m0.isFVar && !tgt.containsFVar m0.fvarId! then return false
      treeContainsWs true pred
    if !activeRest then return cur
    let saved ← saveState
    try
      let gs ← Term.TermElabM.run' <| Tactic.run cur do
        replaceMainGoal [← runUnfocusSliceCore (← getMainGoal) none none (some d)]
      match gs with | [nextMVar] => return nextMVar | _ => return cur
    catch _ => restoreState saved; return cur
  let tgt2 ← cur.withContext (do instM (← cur.getType))
  let staleIds ← foldIdxM (← cur.withContext lctxDecls) #[] fun _ d acc => do
    if parent.contains d.fvarId then return acc
    let isStale ← cur.withContext do
      let some (pred, mem) ← FC.spatialView? (← instM d.type) | return false
      let m0 := mem.consumeMData
      if !(m0.isFVar && !tgt2.containsFVar m0.fvarId!) then return false
      treeContainsWs true pred
    return if isStale then acc.push d.fvarId else acc
  if staleIds.isEmpty then return cur
  cur.withContext do
    let dCur ← cur.getDecl
    let lctx' := hideStaleFVarsGo staleIds staleIds.size 0 dCur.lctx
    let mClean ← mkFreshExprMVarAt lctx' dCur.localInstances dCur.type
      .syntheticOpaque dCur.userName
    assignM cur mClean
    return mClean.mvarId!

/-! ### 4.8 On-Demand `fsteps` Workspace Focus/Unfocus & `floop_inv` Pre-Focus Hooks -/
private def hasOpenedLens (openedWs : Array FC.StepWsFocusToken) (L : Lean.Expr) : MetaM Bool := do
  return (← findIdxM openedWs fun _ tok => do
    if ← isDefEqNew tok.wsLens L then return some () else return none).isSome
private def resolveScanArg (bvarEnv : Array (Option Lean.Expr)) (a0 : Lean.Expr) :
    Option Lean.Expr :=
  let a := a0.consumeMData
  let v := if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
      a.appArg!.consumeMData else a
  let lookup (idx : Nat) : Option Lean.Expr :=
    if idx < bvarEnv.size then bvarEnv[bvarEnv.size - 1 - idx]! else none
  match v with
  | .bvar idx => lookup idx
  | .proj ``Prod 0 (.bvar idx) => lookup idx
  | _ =>
    if v.isAppOfArity ``Prod.fst 3 then
      match v.appArg!.consumeMData with
      | .bvar idx => lookup idx
      | _ => if !v.hasLooseBVars then some v else none
    else if !v.hasLooseBVars then some v else none
private def scanLetAddrBase (bvarEnv : Array (Option Lean.Expr)) (op0 : Lean.Expr) :
    Option Lean.Expr :=
  let op := op0.consumeMData
  let pair? : Option (Lean.Expr × Lean.Expr) :=
    if op.isAppOfArity ``LeanQbe.T.Op.mk 5 &&
        (argAt op 3).consumeMData.isAppOfArity ``LeanQbe.T.OpCode.add 1 then
      let args := (argAt op 4).consumeMData
      if args.isAppOfArity ``Prod.mk 4 then
        let rest := (argAt args 3).consumeMData
        if rest.isAppOfArity ``Prod.mk 4 then some (argAt args 2, argAt rest 2) else none
      else none
    else if op.isAppOfArity ``LeanQbe.T.op2 7 &&
        (argAt op 4).consumeMData.isAppOfArity ``LeanQbe.T.OpCode.add 1 then
      some (argAt op 5, argAt op 6)
    else none
  match pair? with
  | some (a1, a2) => match resolveScanArg bvarEnv a1 with
    | some e1 => some e1 | none => resolveScanArg bvarEnv a2
  | none => none
private def scanStraightLineGo :
    Nat → Lean.Expr → Array (Option Lean.Expr) → Array (Lean.Expr × Bool) → Array (Lean.Expr × Bool)
  | 0, _, _, acc => acc
  | fuel + 1, cur, env, acc =>
    if acc.size ≥ 6 then acc else
    let e := cur.consumeMData
    if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      let acc' := match resolveScanArg env (argAt e 4) with
        | some a => acc.push (a, false) | none => acc
      match (argAt e 5).consumeMData with
      | .lam _ _ body _ => scanStraightLineGo fuel body (env.push none) acc'
      | _ => acc'
    else if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let acc' := match resolveScanArg env (argAt e 5) with
        | some a => acc.push (a, true) | none => acc
      scanStraightLineGo fuel (argAt e 6) env acc'
    else if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
      match (argAt e 5).consumeMData with
      | .lam _ _ body _ =>
        scanStraightLineGo fuel body (env.push (scanLetAddrBase env (argAt e 4))) acc
      | _ => acc
    else if e.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 ||
        e.isAppOfArity ``LeanQbe.T.Expr.fnAddr 5 then
      match (argAt e 4).consumeMData with
      | .lam _ _ body _ => scanStraightLineGo fuel body (env.push none) acc
      | _ => acc
    else acc
private def isPureArithGoal (tgt0 : Lean.Expr) : Bool :=
  match tgt0.consumeMData.getAppFn with
  | .const nm _ =>
    nm == ``LT.lt || nm == ``LE.le || nm == ``GT.gt || nm == ``GE.ge ||
    nm == ``Nat.lt || nm == ``Nat.le
  | _ => false
private def bestExposedScore (eqCheck : Lean.Expr → Lean.Expr → BaseIO Bool)
    (addr : Lean.Expr) (prefixes : Array Lean.Expr) (const? : Option (Lean.Expr × Nat))
    (addrs : Array Lean.Expr) : MFast (Option (Nat × Nat)) :=
  foldIdxMF addrs none fun _ ea best? => do
    match ← scoreAddrMatchIO eqCheck ea addr prefixes const? with
    | none => return best?
    | some sc => return some <| match best? with
      | none => sc | some bs => if scoreGt sc bs then sc else bs
private def bestTagHitsForAddr (eqCheck : Lean.Expr → Lean.Expr → BaseIO Bool)
    (addr : Lean.Expr) (prefixes : Array Lean.Expr) (const? : Option (Lean.Expr × Nat))
    (tagAddrs : Array (Lean.Expr × Lean.Expr)) : MFast (Option (Nat × Nat) × Array Lean.Expr) :=
  foldIdxMF tagAddrs (none, #[]) fun _ (t, sAddr) (best?, hits) => do
    unless ← liftMF (do isDefEqNew (← inferType sAddr) (← inferType addr)) do return (best?, hits)
    match ← scoreAddrMatchIO eqCheck sAddr addr prefixes const? with
    | none => return (best?, hits)
    | some sc => return match best? with
      | none => (some sc, #[t])
      | some bs =>
        if scoreGt sc bs then (some sc, #[t])
        else if sc == bs then (best?, hits.push t)
        else (best?, hits)
private abbrev WsCand :=
  Bool × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr ×
  Lean.Expr × Array (Lean.Expr × Lean.Expr)

/-- Pre-step hook for `fsteps` (`.load`/`.store`). -/
public def preStepWsFocusImpl (g : Meta.Grind.Goal) (mem addr0 : Lean.Expr) (isStore : Bool)
    (openedWs : Array FC.StepWsFocusToken) :
    MetaM (Option (MVarId × Array FC.StepWsFocusToken)) := g.mvarId.withContext do
  let saved ← saveState
  try
    runMFast do
      let active? ← findIdxMF (lctxDeclsOf (mCtx (← read)).lctx) fun _ d => do
        let dTy ← instMF d.type
        if dTy.isAppOf ``LeanQbe.T.FC.contains then return none
        let some (dPred, dMem) ← liftMF (FC.spatialView? dTy) | return none
        unless ← isDefEqNewMF dMem mem do return none
        let atoms ← liftMF (splitSepTreeAtomsM dPred)
        let hasWs ← liftMF <| anyAtomM atoms fun a => do
          if (← matchWsExpr? ``Ws.At 4 a).isSome then return true
          if let some wr ← matchWsExpr? ``Ws.Rest 6 a then
            return ← hasOpenedLens openedWs (argAt wr 3)
          return false
        return if hasWs then some (d, dPred, dMem) else none
      let some (d, dPred, dMem) := active? | return none
      let addr ← liftMF (do expandLocalAddrOnce (← instM addr0))
      let tgtPrefixes := peelAddrAddPrefixes addr
      let tgtConst? := addrConstOff? addr
      let env ← read
      let eqCheck (a b : Lean.Expr) : BaseIO Bool :=
        if a == b then pure true else (isDefEqRedMF a b) env
      let atoms ← liftMF (splitSepTreeAtomsM dPred)
      let exposedAddrs ← foldIdxMF atoms #[] fun _ a acc => do
        let isWs ← liftMF (do return (← matchWsExpr? ``Ws.At 4 a).isSome ||
          (← matchWsExpr? ``Ws.Rest 6 a).isSome)
        if isWs then return acc
        match extractTargetAddr? a with
        | some s0 => return acc.push (← liftMF (expandLocalAddrOnce s0))
        | none => return acc
      let bestExposed? ← bestExposedScore eqCheck addr tgtPrefixes tgtConst? exposedAddrs
      let (bestWsScore?, wsCands) ← foldIdxMF atoms (none, (#[] : Array WsCand))
        fun _ a (best?, cands) => do
          let wsInfo? ← liftMF do
            if let some wAt ← matchWsExpr? ``Ws.At 4 a then
              let (ι, σ, dec, L, s) ← wsAtArgs wAt
              pure (some (false, ι, σ, dec, L, s, #[], mkApp (mkConst ``List.nil [.zero]) ι))
            else if let some wRest ← matchWsExpr? ``Ws.Rest 6 a then
              let (ι, σ, dec, L, s) := wsArgs5 wRest
              if ← hasOpenedLens openedWs L then
                let hidE := argAt wRest 5
                return (← evalListExpr? hidE 64).map (true, ι, σ, dec, L, s, ·, hidE)
              else pure none
            else pure none
          let some (isRest, ι, σ, dec, L, s, hid, hidE) := wsInfo? | return (best?, cands)
          if isStore && !L.isAppOfArity ``SetLens.toStateLens 3 then return (best?, cands)
          let tagsE ← optAppMF ``StateLens.tags #[ι, σ, L]
          let some allTags ← liftMF (evalListExpr? tagsE 64) | return (best?, cands)
          let tagAddrs ← foldIdxMF allTags #[] fun _ t acc => do
            if isRest then
              if ← liftMF (anyAtomM hid (isDefEqNew · t)) then return acc
            let (cleanA, _) ← liftMF do
              normFocusedAtomExpr (← optApp ``StateLens.atom #[ι, σ, L, t, s])
            match extractTargetAddr? cleanA with
            | some s0 => return acc.push (t, ← liftMF (expandLocalAddrOnce s0))
            | none => return acc
          let (sc?, hits) ← bestTagHitsForAddr eqCheck addr tgtPrefixes tgtConst? tagAddrs
          match sc? with
          | none => return (best?, cands)
          | some sc =>
            let newCs := hits.map fun t => (isRest, ι, σ, dec, L, s, hidE, tagsE, t, tagAddrs)
            return match best? with
              | none => (some sc, newCs)
              | some bs =>
                if scoreGt sc bs then (some sc, newCs)
                else if sc == bs then (best?, cands ++ newCs)
                else (best?, cands)
      let some wsSc := bestWsScore? | return none
      if let some expSc := bestExposed? then unless scoreGt wsSc expSc do return none
      let #[(isRest, ι, σ, dec, L, s, hidE, tagsE, tHit, tagAddrs)] := wsCands | return none
      let (newRhs, curPf) ← if isRest then
          let some hMem ← liftMF (proveMem? tagsE tHit) | return none
          let some hNin ← liftMF (proveNotMem? hidE tHit) | return none
          liftMF do
            normFocusPrefix (← optApp ``Ws.focusRest1 #[ι, σ, dec, L, s, hidE, tHit, hMem, hNin]) 1
        else
          let isSetLens := L.isAppOfArity ``SetLens.toStateLens 3
          let headExpr? ← liftMF (do return (← FC.C0Stepper.wpHead? g.mvarId).map (·.2))
          let lookahead := match headExpr? with
            | some headE => scanStraightLineGo 24 headE #[] #[] | none => #[]
          let batchTags ← foldIdxMF lookahead #[tHit] fun _ (laAddr0, laIsStore) batch => do
            if batch.size ≥ 3 || (laIsStore && !isSetLens) then return batch
            let laAddr ← liftMF (do expandLocalAddrOnce (← instM laAddr0))
            let laP := peelAddrAddPrefixes laAddr; let laC := addrConstOff? laAddr
            let laExp? ← bestExposedScore eqCheck laAddr laP laC exposedAddrs
            let (laWs?, laHits) ← bestTagHitsForAddr eqCheck laAddr laP laC tagAddrs
            match laWs?, laHits with
            | some wsc, #[tExtra] =>
              let beats := match laExp? with | none => true | some esc => scoreGt wsc esc
              return if beats && !arrHas batch tExtra then batch.push tExtra else batch
            | _, _ => return batch
          let (memPfs, nePfs) ← liftMF (tagMemNeProofs tagsE batchTags)
          let sl? := if isSetLens then some (argAt L 2) else none
          let eqFocus ← liftMF (mkFocusEqAny ι σ dec L s sl? tagsE batchTags memPfs nePfs)
          liftMF (normFocusPrefix eqFocus batchTags.size)
      liftMF do
        let head := if isRest then ``Ws.Rest else ``Ws.At
        let arity := if isRest then 6 else 4
        let isThisWs (e : Lean.Expr) : MetaM Bool := do
          let some w ← matchWsExpr? head arity e | return false
          isDefEqNew L (argAt w (if isRest then 3 else 2))
        let buildRepl (atomExpr : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
          let (_, wsEq?) ← alignWsExpr head arity atomExpr
          return (newRhs, ← FC.pGet (← FC.pTrans wsEq? (some curPf)) atomExpr)
        let some (pred', eqPred) ← replaceInSepTreeMeta dPred isThisWs buildRepl | return none
        let pf ← mkEqMP (← mkCongrFun eqPred dMem) d.toExpr
        let (mNew, _) ← replaceHypHideOld g.mvarId d.fvarId d.userName (mkApp pred' dMem) pf
        let openedWs' ← if ← hasOpenedLens openedWs L then pure openedWs
          else pure (openedWs.push { wsLens := L })
        return some (mNew, openedWs')
  catch _ => restoreState saved; return none
private def atomsHaveOpenedRest (openedWs : Array FC.StepWsFocusToken) (atoms : Array Lean.Expr) :
    MetaM Bool :=
  anyAtomM atoms fun a => do
    if let some wr ← matchWsExpr? ``Ws.Rest 6 a then hasOpenedLens openedWs (argAt wr 3)
    else return false

/-- Post-step hook for `fsteps`: folds every active `Ws.Rest` whose lens is in `openedWs`. -/
public def postStepWsUnfocusImpl (mvarId : MVarId) (openedWs : Array FC.StepWsFocusToken) :
    MetaM MVarId := do
  if openedWs.isEmpty then return mvarId
  let tgt ← mvarId.withContext (do instM (← mvarId.getType))
  let tgtMem? ← mvarId.withContext do
    if let some (args, _) ← FC.C0Stepper.wpHead? mvarId then return some args[5]!
    if let some (_, m) ← FC.spatialView? tgt then return some m
    return none
  if tgtMem?.isNone && isPureArithGoal tgt then return mvarId
  foldIdxM (← mvarId.withContext lctxDecls) mvarId fun _ d cur => do
    let matchingRest ← cur.withContext do
      let some (pred, mem) ← FC.spatialView? (← instM d.type) | return false
      let memOk ← match tgtMem? with
        | some tm => isDefEqNew mem tm
        | none =>
          let m0 := mem.consumeMData
          if m0.isFVar && tgt.containsFVar m0.fvarId! then pure true
          else
            let newer? ← findIdxM (← lctxDecls) fun _ d2 => do
              if d2.index ≤ d.index then return none
              let some (p2, m2) ← FC.spatialView? (← instM d2.type) | return none
              if m2 != mem then
                if ← atomsHaveOpenedRest openedWs (← splitSepTreeAtomsM p2) then return some ()
              return none
            return newer?.isNone
      if !memOk then return false
      atomsHaveOpenedRest openedWs (← splitSepTreeAtomsM pred)
    if !matchingRest then return cur
    let saved ← saveState
    try
      let gs ← Term.TermElabM.run' <| Tactic.run cur do
        replaceMainGoal [← runUnfocusSliceCore (← getMainGoal) none none (some d) (hideOld := true)]
      match gs with | [nextMVar] => return nextMVar | _ => return cur
    catch e =>
      trace[fstep] "postStepWsUnfocus failed on `{d.userName}`: {e.toMessageData}"
      restoreState saved; return cur

/-- Pre-focus hook for `floop_inv` / `fjoin` auto-framing. -/
public def focusWsForInvImpl (mvarId : MVarId) (hypFid : FVarId) (invAtoms : Array Lean.Expr)
    (boundFVars : Array FVarId) : MetaM (Option (MVarId × FVarId)) := mvarId.withContext do
  let saved ← saveState
  try
    let some d := (← getLCtx).find? hypFid | return none
    let some (dPred, dMem) ← FC.spatialView? (← instM d.type) | return none
    let (wsAt?, siblings) ← splitWsAtAndSiblings (← splitSepTreeAtomsM dPred)
    let some wsAt := wsAt? | return none
    let (ι, σ, dec, L, s) ← wsAtArgs wsAt
    let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (argAt L 2) else none
    let tagsList ← match sl? with
      | some sl => optApp ``SetLens.tags #[ι, σ, sl]
      | none => optApp ``StateLens.tags #[ι, σ, L]
    let some allTags ← evalListExpr? tagsList 64 | return none
    if ← hasWsAtWithLens L invAtoms then return none
    let picked? ← foldIdxM invAtoms (some #[]) fun _ ia p? => do
      let some picked := p? | return none
      if ← anyAtomM siblings (sliceAtomMatchesTarget boundFVars · ia) then return some picked
      let hits ← foldIdxM allTags #[] fun _ tag acc => do
        let (cleanA, _) ← normFocusedAtomExpr (← optApp ``StateLens.atom #[ι, σ, L, tag, s])
        if ← sliceAtomMatchesTarget boundFVars cleanA ia then return acc.push tag else return acc
      let #[winTag] := hits | return none
      return some (if arrHas picked winTag then picked else picked.push winTag)
    let some picked := picked? | return none
    if picked.isEmpty then return none
    let tags := allTags.filter (arrHas picked ·)
    let some (newTy, newPf) ← focusWsTagsOnHyp dPred dMem d.toExpr ι σ dec L s sl? tagsList tags
      | return none
    let (mNew, newFv) ← replaceHypHideOld mvarId d.fvarId d.userName newTy newPf
    return some (mNew, newFv)
  catch _ => restoreState saved; return none

initialize FC.registerPreHeapFocus autoFocusPreCallImpl
initialize FC.registerPostHeapUnfocus autoUnfocusPostCallImpl
initialize FC.registerPreStepWsFocus preStepWsFocusImpl
initialize FC.registerPostStepWsUnfocus postStepWsUnfocusImpl
initialize FC.registerFocusWsForInv focusWsForInvImpl

end
end LeanQbe.T.FC.Ext
