module

public import LeanQbe.T.Logic.FrameCalc.Session
public meta import LeanQbe.T.Logic.FrameCalc.Session
public meta import Lean.Meta.Sym.DSimp

/-!
# `framecalc` heap terms, hypotheses and heap procedures

Recognises spatial hypotheses, normalises and compares heap terms, and invokes
`@[framecalc_heap]` procedures. Provides `spatialView?`, `normMemSym`, `normMemInCtx`,
`heapSpine`, `heapEq?`, `spatialHyps`, `HeapProc`, `heapProcAttr`, and `ensureHeapFacts`
(`isMemTy`, `isHeapPredTy`, `isHeapFact`, `isSpatialHyp` sit in `Registry`/`Session`).
Builds on `Session`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

public meta section

/-- A spatial hypothesis about a heap term, recording its proof (possibly transported via
`heapEq?`), its type, whether it is a containment (`m =*> P`), and its originating `FVarId`. -/
structure SpatialHyp where
  pf         : Expr
  ty         : Expr
  isContains : Bool
  fvarId     : FVarId

end

meta section

private structure HEnv where
  fRef   : IO.Ref FrameState
  gtCtx  : Lean.Elab.Tactic.Grind.Context
  gtSt   : IO.Ref Lean.Elab.Tactic.Grind.State
  tCtx   : Elab.Term.Context
  tSt    : IO.Ref Elab.Term.State
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)

private abbrev HeapM := ReaderT HEnv BaseIO

@[noinline] private def withHEnv {α : Type} (k : HeapM α) : GrindContextM α :=
  fun fRef gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { fRef, gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline] private def catchGC {α : Type} (d : α) (k : GrindContextM α) : HeapM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.fRef e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def catchCtxMeta {α : Type} (d : α) (k : MetaM α) : HeapM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    let s ← e.fRef.get
    match ← (withLCtx s.lctx s.insts k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def checkSysH : HeapM Unit :=
  fun e => do
    if (← e.errRef.get).isSome then return ()
    match ← (Core.checkSystem "framecalc.heap" e.cCtx e.cSt).toBaseIO with
    | .ok () => pure ()
    | .error ex => e.errRef.set (some ex)

@[noinline] private def instMeta (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def instH (e : Expr) : HeapM Expr :=
  fun ev => do
    if (← ev.errRef.get).isSome || !e.hasMVar then return e
    let s ← ev.mSt.get
    let (e', mctx') := Lean.instantiateMVarsCore s.mctx e
    ev.mSt.set { s with mctx := mctx' }
    return e'

@[noinline] private def spatialViewGo (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  unless ty.isApp do return none
  if ty.isAppOfArity ``Eq 3 then return none
  let m := ty.appArg!
  if ← isMemTy (← inferType m) then return some (ty.appFn!, m) else return none

private def unwrapProjTarget : Nat → Expr → MetaM Expr
  | 0, st => pure st
  | fuel + 1, st => do
    let .fvar id := st | return st
    let some v ← id.getValue? | return st
    if v.isFVar || (← isConstructorApp v) then
      unwrapProjTarget fuel (← instMeta v)
    else return st

/-- Look through local definitions bound to fvars or constructor apps before projecting a field,
avoiding traversal of dead sibling fields in large machine-state structs. -/
private def normMemProj : Sym.DSimp.DSimproc := fun e => do
  let .const declName _ := e.getAppFn | return .rfl
  let some info ← getProjectionFnInfo? declName | return .rfl
  if info.fromClass then return .rfl
  let args := e.getAppArgs
  unless args.size ≥ info.numParams + 1 do return .rfl
  let st ← unwrapProjTarget 64 args[info.numParams]!
  if let some f ← projectCore? st info.i then
    let res := if args.size == info.numParams + 1 then f
      else mkAppN f args[info.numParams + 1:]
    let res ← Sym.shareCommonWithoutChecks (← Sym.foldProjs res)
    return .step res
  return .rfl

/-- Only local definitions bound to structure literals (or renamings) are looked through: other
definitions are shared subterms (a stepper's loaded values, named buffers, heaps), and unfolding
them turns the context's DAG into an exponentially growing tree. -/
private def normMemFVar : Sym.DSimp.DSimproc := fun e => do
  let .fvar id := e | return .rfl
  let some v ← id.getValue? | return .rfl
  if v.isFVar || (← isConstructorApp v) then
    let v ← Sym.shareCommonWithoutChecks (← Sym.foldProjs (← instMeta v))
    return .step v
  return .rfl

/-- Normalize numerals:
1. `@OfNat.ofNat (BitVec n) k _` (for concrete `n`, `k`) becomes `BitVec.ofNat n (k % 2^n)`
   (matching `Meta.dsimp`'s `BitVec.reduceOfNat` so `k#n` spellings agree across steps).
2. A numeral whose literal is itself a numeral (`@OfNat.ofNat ℕ (OfNat.ofNat 8) _`, as C0's
   evaluator leaves after `sext` of an immediate) becomes the plain numeral so solvers and
   `FC.natLit?` read it as a literal. -/
private def normOfNat : Sym.DSimp.DSimproc := fun e => do
  unless e.isAppOfArity ``OfNat.ofNat 3 do return .rfl
  let ty := e.getArg! 0
  let x := e.getArg! 1
  if ty.isAppOfArity ``BitVec 1 then
    if let some n := ty.appArg!.nat? <|> ty.appArg!.rawNatLit? then
      if let some k := x.nat? <|> x.rawNatLit? then
        let bv ← Sym.shareCommonWithoutChecks (toExpr (BitVec.ofNat n k))
        return .step bv (done := true)
  unless x.rawNatLit?.isNone do return .rfl
  let some k := x.nat? | return .rfl
  let lit := mkRawNatLit k
  let inst := e.appArg!.replace fun s => if s == x then some lit else none
  let e' ← Sym.shareCommonWithoutChecks (mkApp2 e.appFn!.appFn! lit inst)
  return .step e' (done := true)

private def normMemSymGo (e : Expr) : Sym.SymM Expr := do
  let e ← instMeta e
  let e ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e)
  Sym.dsimp e (methods := {
    pre := normMemProj >> Sym.DSimp.zeta >> Sym.DSimp.beta
    post := normMemFVar >> Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch >>
      Sym.DSimp.evalGround >> normOfNat
  })

@[noinline] private def normMemH (e : Expr) : HeapM Expr :=
  catchGC e (withCtx <| Lean.Elab.Tactic.Grind.liftGrindM (normMemSymGo e))

private def heapSpineGo : Nat → Expr → List Name
  | 0, _ => []
  | fuel + 1, e =>
    match e.getAppFn with
    | .const n _ =>
      let args := e.getAppArgs
      match args.find? (fun a => a.isFVar || (a.getAppFn.isConst && a.getAppNumArgs > 0)) with
      | some inner => if inner.isFVar then [n] else n :: heapSpineGo fuel inner
      | none => [n]
    | .fvar id => [id.name]
    | _ => []

private def heapEqArgsLoop (stepInner : Expr → Expr → HeapM (Option Pf))
    (sa sb : Array Expr) (info : FunInfo) :
    Nat → Nat → Expr → Pf → HeapM (Option Pf)
  | 0, _, _, pf => pure (some pf)
  | rem + 1, i, lhs, pf => do
    let x := sa[i]!
    let y := sb[i]!
    let dep := (info.paramInfo[i]?.map (·.hasFwdDeps)).getD true
    let nextPf? : Option Pf ←
      if x == y then
        match pf with
        | some h => pure (some (some (← catchCtxMeta default (mkCongrFun h x))))
        | none => pure (some none)
      else if dep || (← catchCtxMeta false (do return (← isProof x) || (← isType x))) then
        if ← catchCtxMeta false (isDefEq x y) then
          match pf with
          | some h => pure (some (some (← catchCtxMeta default (mkCongrFun h x))))
          | none => pure (some none)
        else pure none
      else
        let isMem ← catchCtxMeta false (do isMemTy (← inferType x))
        let h? ← if isMem then stepInner x y
          else catchGC none (withCtx (proveArgEq? x y))
        match h? with
        | none => pure none
        | some none =>
          match pf with
          | some h => pure (some (some (← catchCtxMeta default (mkCongrFun h x))))
          | none => pure (some none)
        | some (some h) =>
          let pf' ← catchCtxMeta default (do mkCongr (← pGet pf lhs) h)
          pure (some (some pf'))
    match nextPf? with
    | none => pure none
    | some pf' => heapEqArgsLoop stepInner sa sb info rem (i + 1) (mkApp lhs x) pf'

private def heapEqGo : Nat → Expr → Expr → HeapM (Option Pf)
  | 0, _, _ => pure none
  | fuel + 1, a, b => do
    checkSysH
    if a == b then return some none
    let fa := a.getAppFn
    unless fa.isConst && fa == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return none
    let sa := a.getAppArgs
    let sb := b.getAppArgs
    let info ← catchCtxMeta ({ paramInfo := #[], resultDeps := #[] } : FunInfo)
      (getFunInfoNArgs fa sa.size)
    heapEqArgsLoop (heapEqGo fuel) sa sb info sa.size 0 fa none

private def transportSpatialHyp (ty : Expr) (dExpr mem : Expr) (pf : Pf) (fvarId : FVarId) :
    HeapM SpatialHyp := do
  let pf' ← match pf with
    | none => pure dExpr
    | some p => catchCtxMeta dExpr (do mkEqMP (← mkCongrArg ty.appFn! p) dExpr)
  return { pf := pf', ty := mkApp ty.appFn! mem, isContains := false, fvarId }

private def scanRawSpatialHyps (mem : Expr) (decls : Array (Option LocalDecl)) :
    Nat → Nat → Array SpatialHyp → HeapM (Array SpatialHyp)
  | 0, _, acc => pure acc
  | rem + 1, i, acc => do
    let acc' ← match decls[i]! with
      | none => pure acc
      | some d =>
        if d.isImplementationDetail then pure acc
        else do
          let ty ← instH d.type
          if ty.isAppOf ``LeanQbe.T.FC.contains && ty.getAppNumArgs ≥ 2 then
            if ty.getAppArgs[ty.getAppNumArgs - 2]! == mem then
              pure (acc.push { pf := d.toExpr, ty, isContains := true, fvarId := d.fvarId })
            else pure acc
          else if ty.isApp && ty.appArg! == mem then
            if (← catchCtxMeta none (spatialViewGo ty)).isSome then
              pure (acc.push { pf := d.toExpr, ty, isContains := false, fvarId := d.fvarId })
            else pure acc
          else pure acc
    scanRawSpatialHyps mem decls rem (i + 1) acc'

private def scanNormSpatialHyps (mem : Expr) (memSpine : List Name) (memArity : Nat)
    (decls : Array (Option LocalDecl)) :
    Nat → Nat → Array SpatialHyp → HeapM (Array SpatialHyp)
  | 0, _, acc => pure acc
  | rem + 1, i, acc => do
    checkSysH
    let acc' ← match decls[i]! with
      | none => pure acc
      | some d =>
        if d.isImplementationDetail then pure acc
        else do
          let ty ← instH d.type
          if ty.isAppOf ``LeanQbe.T.FC.contains && ty.getAppNumArgs ≥ 2 then
            let m := ty.getAppArgs[ty.getAppNumArgs - 2]!
            if (← normMemH m) == mem then
              pure (acc.push { pf := d.toExpr, ty, isContains := true, fvarId := d.fvarId })
            else pure acc
          else if let some (_, m0) ← catchCtxMeta none (spatialViewGo ty) then
            let m ← normMemH m0
            if m == mem then
              pure (acc.push { pf := d.toExpr, ty, isContains := false, fvarId := d.fvarId })
            else if heapSpineGo 65536 m == memSpine && m.getAppNumArgs == memArity then
              if let some pf ← heapEqGo 65536 m mem then
                pure (acc.push (← transportSpatialHyp ty d.toExpr mem pf d.fvarId))
              else pure acc
            else if m.isFVar && mem.isFVar then
              let mRaw ← instH ty.appArg!
              if let some pf ← catchGC none (withCtx (proveArgEq? mRaw mem (useSolver := false)))
              then
                pure (acc.push (← transportSpatialHyp ty d.toExpr mem pf d.fvarId))
              else pure acc
            else pure acc
          else pure acc
    scanNormSpatialHyps mem memSpine memArity decls rem (i + 1) acc'

private def spatialHypsCore (mem : Expr) : HeapM (Array SpatialHyp) := fun ev => do
  let decls := (← ev.fRef.get).lctx.decls.toArray
  let mem0 ← instH mem ev
  let raw ← scanRawSpatialHyps mem0 decls decls.size 0 #[] ev
  if !raw.isEmpty then return raw
  let memN ← normMemH mem0 ev
  scanNormSpatialHyps memN (heapSpineGo 65536 memN) memN.getAppNumArgs decls decls.size 0 #[] ev

@[noinline] private def isTracingCore (cls : Name) : CoreM Bool :=
  isTracingEnabledFor cls

private def collectTraceChildren (traces : PersistentArray TraceElem) :
    Nat → Nat → Array MessageData → Array MessageData
  | 0, _, acc => acc
  | rem + 1, i, acc => collectTraceChildren traces rem (i + 1) (acc.push traces[i]!.msg)

@[noinline] private def finishTraceMeta (cls : Name) (oldTraces : PersistentArray TraceElem)
    (msg : MessageData) : MetaM Unit := do
  let newTraces := (← getThe Core.State).traceState.traces
  let children := collectTraceChildren newTraces newTraces.size 0 (Array.mkEmpty newTraces.size)
  let msg ← addMessageContext msg
  let node : TraceElem := {
    ref := ← getRef
    msg := .trace { cls, collapsed := true } msg children
  }
  modifyThe Core.State fun s =>
    { s with traceState := { s.traceState with traces := oldTraces.push node } }

@[noinline, nospecialize] private def traceNodeH {α : Type} (cls : Name)
    (header : Except Exception α → MessageData) (k : HeapM α) : HeapM α := fun ev => do
  if (← ev.errRef.get).isSome then return ← k ev
  let enabled ← match ← (isTracingCore cls ev.cCtx ev.cSt).toBaseIO with
    | .ok b => pure b
    | .error ex => ev.errRef.set (some ex); pure false
  if !enabled then return ← k ev
  let oldTraces := (← ev.cSt.get).traceState.traces
  ev.cSt.modify fun s => { s with traceState := { s.traceState with traces := {} } }
  let val ← k ev
  let errSaved ← ev.errRef.get
  let res : Except Exception α := match errSaved with
    | some ex => .error ex
    | none => .ok val
  let s ← ev.fRef.get
  let _ ← (withLCtx s.lctx s.insts (finishTraceMeta cls oldTraces (header res))
    ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
  return val

end

public meta section

/-- `P m` with `m` a heap: returns `(P, m)`. -/
def spatialView? (ty : Expr) : MetaM (Option (Expr × Expr)) := spatialViewGo ty

/-- Heap terms are compared after looking through local definitions and projections of structure
literals (`ss.dmem` with `ss := { …, dmem := mem }` is `mem`), plus the definitional reductions
a stepper performs between steps (`let`/`have`, beta, `match` on constructors, ground literal
arithmetic), sharing subterms in `SymM`. -/
def normMemSym (e : Expr) : Sym.SymM Expr := normMemSymGo e

/-- Run `normMemSym` in the session's local context, reusing the ambient `Sym.State`. -/
def normMemInCtx (e : Expr) : GrindContextM Expr :=
  withCtx <| Lean.Elab.Tactic.Grind.liftGrindM (normMemSymGo e)

/-- The heads along the heap argument chain (`Mem.storeInt (Mem.storeInt m …) …` ↦ `[storeInt,
storeInt, m]`), a cheap filter before a definitional comparison. -/
def heapSpine (e : Expr) : List Name := heapSpineGo 65536 e

/-- Equality of two heap terms with the same spine: congruence, recursing into inner heaps,
other arguments through `proveArgEq?` (E-graph, then solvers). -/
def heapEq? (a b : Expr) : GrindContextM (Option Pf) :=
  withHEnv (heapEqGo 65536 a b)

/-- Spatial hypotheses about `mem` in the current context. -/
def spatialHyps (mem : Expr) : GrindContextM (Array SpatialHyp) :=
  withHEnv <| traceNodeH `framecalc.search (fun
    | .ok hyps => MessageData.ofFormat ("hypotheses about the heap: " ++ toString hyps.size)
    | .error _ => MessageData.ofFormat "hypotheses about the heap: failed")
    (spatialHypsCore mem)

/-- A heap procedure (`@[framecalc_heap head]`): given a heap term, add facts about it to the
shared context (as local hypotheses); returns whether it added any. -/
abbrev HeapProc := Expr → GrindContextM Bool

instance : Inhabited HeapProc := ⟨fun _ => pure false⟩

syntax (name := framecalcHeapAttr) "framecalc_heap " ident : attr

unsafe initialize heapProcAttr : KeyedDeclsAttribute HeapProc ←
  KeyedDeclsAttribute.init {
    name := `framecalcHeapAttr
    descr := "register a `FC.HeapProc` for heap terms with the given head"
    valueTypeName := ``HeapProc
    evalKey := fun _ stx => evalHeadKey stx
  }

end

meta section

private def runHeapProcs (mem : Expr) (disabled : Array Name) :
    List (KeyedDeclsAttribute.AttributeEntry HeapProc) → HeapM Unit
  | [] => pure ()
  | e :: es => do
    if disabled.contains e.declName then
      runHeapProcs mem disabled es
    else if ← catchGC false (e.value mem) then
      pure ()
    else
      runHeapProcs mem disabled es

private def ensureHeapFactsCore (mem : Expr) : HeapM Unit := fun ev => do
  let hyps ← spatialHypsCore mem ev
  unless hyps.isEmpty do return ()
  let memN ← normMemH mem ev
  let some h := memN.getAppFn.constName? | return ()
  let disabled := (← ev.fRef.get).cfg.disabled
  let env := (← ev.cSt.get).env
  let entries := (heapProcAttr.getEntries env h).reverse
  runHeapProcs memN disabled entries ev

end

public meta section

/-- No hypothesis mentions `mem`: let the heap procedures registered for its head derive some
(e.g. through a store, from facts about the pre-store heap). -/
def ensureHeapFacts (mem : Expr) : GrindContextM Unit :=
  withHEnv <| traceNodeH `framecalc.search (fun
    | .ok _ => MessageData.ofFormat "ensureHeapFacts"
    | .error _ => MessageData.ofFormat "ensureHeapFacts: failed")
    (ensureHeapFactsCore mem)

end

end FC
