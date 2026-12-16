module

public import LeanQbe.T.Logic.FrameCalc.Rules
public meta import LeanQbe.T.Logic.FrameCalc.Rules
public import LeanQbe.T.Logic.FrameCalc.Heap
public meta import LeanQbe.T.Logic.FrameCalc.Heap

/-!
# `framecalc` goal framing

Peels root goals, selects and frames spatial hypotheses, proves predicate equalities, and
defines the two session bodies. Provides `peel`, `startSearch`, `solveTask`, `frameTaskGoal`,
`newCont`, `solvePredEq`, `frameRoots`, and `sessionM`. Builds on `Rules` and `Heap`.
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

meta section

/-! ## Compact Monad Collapse (`GrindContextM` -> `ReaderT CEnv BaseIO`) & Combinators -/

private structure CEnv where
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

private abbrev FrameM := ReaderT CEnv BaseIO

@[noinline] private def withCEnv {α : Type} (k : FrameM α) : GrindContextM α :=
  fun fRef gtCtx gtSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { fRef, gtCtx, gtSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline] private def catchGC {α : Type} (d : α) (k : GrindContextM α) : FrameM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.fRef e.gtCtx e.gtSt e.tCtx e.tSt e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def catchCtxGC {α : Type} (d : α) (k : GrindContextM α) : FrameM α :=
  catchGC d (withCtx k)

@[noinline] private def catchMeta {α : Type} (d : α) (k : MetaM α) : FrameM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def withCtxMetaD {α : Type} (d : α) (k : MetaM α) : FrameM α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    let s ← e.fRef.get
    match ← (withLCtx s.lctx s.insts k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline] private def checkSysR : FrameM Unit :=
  fun e => do
    if (← e.errRef.get).isSome then return ()
    match ← (Core.checkSystem "framecalc.frame" e.cCtx e.cSt).toBaseIO with
    | .ok () => pure ()
    | .error ex => e.errRef.set (some ex)

@[inline] private def getFState : FrameM FrameState := fun e => e.fRef.get
@[inline] private def setFState (s : FrameState) : FrameM Unit :=
  fun e => do if (← e.errRef.get).isNone then e.fRef.set s
@[inline] private def modifyFState (f : FrameState → FrameState) : FrameM Unit :=
  fun e => do if (← e.errRef.get).isNone then e.fRef.modify f
@[inline] private def hasErrR : FrameM Bool := fun e => return (← e.errRef.get).isSome

@[noinline] private def instExprMeta (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def instExprR (e : Expr) : FrameM Expr :=
  fun ev => do
    if (← ev.errRef.get).isSome || !e.hasMVar then return e
    let s ← ev.mSt.get
    let (e', mctx') := Lean.instantiateMVarsCore s.mctx e
    ev.mSt.set { s with mctx := mctx' }
    return e'

@[noinline] private def mvarTypeR (g : MVarId) : FrameM Expr :=
  fun ev => do
    if (← ev.errRef.get).isSome then return default
    match (← ev.mSt.get).mctx.findDecl? g with
    | some d => instExprR d.type ev
    | none => catchMeta default (do instExprMeta (← g.getType)) ev

@[noinline] private def isAssignedMVR (g : MVarId) : FrameM Bool :=
  fun ev => return ((← ev.mSt.get).mctx.getExprAssignmentCore? g).isSome

@[noinline] private def assignMVR (g : MVarId) (val : Expr) : FrameM Unit :=
  fun ev => do
    if (← ev.errRef.get).isNone then
      ev.mSt.modify fun s => { s with mctx := Lean.assignExp s.mctx g val }

@[noinline] private def throwFcMeta (msg : MessageData) : MetaM Unit := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] private def failR {α : Type} (d : α) (useCtx : Bool) (msg : MessageData) :
    FrameM α := fun ev => do
  if (← ev.errRef.get).isNone then
    let act := if useCtx then do
        let s ← ev.fRef.get
        (withLCtx s.lctx s.insts (throwFcMeta msg) ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
      else (throwFcMeta msg ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
    match ← act with
    | .ok () => pure ()
    | .error ex => ev.errRef.set (some ex)
  return d

@[noinline] private def saveGrindR : FrameM (Option Lean.Elab.Tactic.Grind.SavedState) :=
  catchGC none (do return some (← (saveState : GrindTacticM _)))

@[noinline] private def restoreGrindR (b : Lean.Elab.Tactic.Grind.SavedState) : FrameM Unit :=
  catchGC () (restoreState b : GrindTacticM Unit)

@[noinline] private def isTracingCore (cls : Name) : CoreM Bool :=
  Lean.isTracingEnabledFor cls

private def natFoldGo {β : Type} (f : β → Nat → β) (i : Nat) (acc : β) : Nat → β
  | 0 => acc
  | r + 1 => natFoldGo f (i + 1) (f acc i) r

@[noinline, nospecialize] private def natFold {β : Type} (n : Nat) (init : β)
    (f : β → Nat → β) : β := natFoldGo f 0 init n

private def arrFoldGo {α β : Type} (xs : Array α) (f : β → α → β) (i : Nat) (acc : β) : Nat → β
  | 0 => acc
  | r + 1 => if h : i < xs.size then arrFoldGo xs f (i + 1) (f acc xs[i]) r else acc

@[noinline, nospecialize] private def arrFold {α β : Type} (xs : Array α) (init : β)
    (f : β → α → β) : β := arrFoldGo xs f 0 init xs.size

private def arrAnyGo {α : Type} (xs : Array α) (p : α → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | r + 1 => if h : i < xs.size then p xs[i] || arrAnyGo xs p (i + 1) r else false

@[noinline, nospecialize] private def arrAny {α : Type} (xs : Array α) (p : α → Bool) : Bool :=
  arrAnyGo xs p 0 xs.size

private def arrFoldRGo {α β : Type} (xs : Array α) (f : β → α → FrameM β) (i : Nat) (acc : β) :
    Nat → FrameM β
  | 0 => return acc
  | r + 1 => do
    if ← hasErrR then return acc
    if h : i < xs.size then arrFoldRGo xs f (i + 1) (← f acc xs[i]) r else return acc

@[noinline, nospecialize] private def arrFoldR {α β : Type} (xs : Array α) (init : β)
    (f : β → α → FrameM β) : FrameM β := arrFoldRGo xs f 0 init xs.size

private def natFoldRGo {β : Type} (f : β → Nat → FrameM β) (i : Nat) (acc : β) : Nat → FrameM β
  | 0 => return acc
  | r + 1 => do
    if ← hasErrR then return acc
    natFoldRGo f (i + 1) (← f acc i) r

@[noinline, nospecialize] private def natFoldR {β : Type} (n : Nat) (init : β)
    (f : β → Nat → FrameM β) : FrameM β := natFoldRGo f 0 init n

private def listFoldR {α β : Type} (f : β → α → FrameM β) : List α → β → FrameM β
  | [], acc => return acc
  | x :: xs, acc => do
    if ← hasErrR then return acc
    listFoldR f xs (← f acc x)

private def listAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || listAny p xs

private def insertSorted {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertSorted lt x ys

@[noinline, nospecialize] private def sortList {α : Type} (lt : α → α → Bool) :
    List α → List α
  | [] => []
  | x :: xs => insertSorted lt x (sortList lt xs)

@[noinline] private def finishTraceMeta (cls : Name) (oldTraces : PersistentArray TraceElem)
    (msg : MessageData) : MetaM Unit := do
  let newTraces := (← getThe Core.State).traceState.traces
  let children := natFold newTraces.size (Array.mkEmpty newTraces.size) fun acc i =>
    acc.push newTraces[i]!.msg
  let msg ← addMessageContext msg
  let node : TraceElem := {
    ref := ← getRef
    msg := .trace { cls, collapsed := true } msg children
  }
  modifyThe Core.State fun s =>
    { s with traceState := { s.traceState with traces := oldTraces.push node } }

@[noinline, nospecialize] private def traceNodeR {α : Type} (cls : Name)
    (header : Except Exception α → FrameM MessageData) (k : FrameM α) : FrameM α := fun ev => do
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
  ev.errRef.set none
  let msg ← header res ev
  let s ← ev.fRef.get
  let _ ← (withLCtx s.lctx s.insts (finishTraceMeta cls oldTraces msg)
    ev.mCtx ev.mSt ev.cCtx ev.cSt).toBaseIO
  if errSaved.isSome then ev.errRef.set errSaved
  return val

@[noinline] private def newUnknownR (ty : Expr) (nm : Name := .anonymous)
    (kind : MetavarKind := .natural) : FrameM Expr :=
  catchGC default (newUnknown ty nm kind)

@[noinline] private def ensureSCR (memTy : Expr) : FrameM Unit :=
  catchGC () (do let _ ← ensureSC memTy)

@[noinline] private def inferTypeCtxR (e : Expr) : FrameM Expr :=
  withCtxMetaD default (inferType e)

@[noinline] private def toCanonCtxR (sc : SepCtx) (e : Expr) : FrameM (Array Expr × Pf) :=
  withCtxMetaD (#[], default) (sc.toCanon e)

/-! ## Peeling root goals -/

private def peelGo (ty : Expr) : Nat → FrameM Expr
  | 0 => catchGC default (newPure ty)
  | fuel + 1 => do
    checkSysR
    if ← hasErrR then return default
    let ty := (← instExprR ty).cleanupAnnotations
    let ty' ← withCtxMetaD ty (whnfR ty)
    if ← hasErrR then return default
    if ty'.isAppOfArity ``Exists 2 then
      let α := ty'.getArg! 0
      let p := ty'.getArg! 1
      let n := match p with | .lam n .. => n | _ => `w
      let w ← newUnknownR α n
      let body ← peelGo (mkApp p w).headBeta fuel
      let u ← withCtxMetaD Level.zero (getLevel α)
      return mkApp4 (mkConst ``Exists.intro [u]) α p w body
    if ty'.isAppOfArity ``And 2 then
      let a := ty'.getArg! 0
      let b := ty'.getArg! 1
      let pa ← peelGo a fuel
      let pb ← peelGo b fuel
      return mkApp4 (mkConst ``And.intro) a b pa pb
    if ty'.isAppOf ``LeanQbe.T.FC.contains then
      let some ty'' ← withCtxMetaD none (unfoldDefinition? ty')
        | return ← failR default true m!"framecalc: cannot unfold{indentExpr ty'}"
      return ← peelGo ty'' fuel
    if let some (_, l, _) := ty'.eq? then
      let d? ← withCtxMetaD (none : Option Expr) do
        let α ← inferType l
        if let .forallE _ d b _ := (← whnfR α) then
          if !b.hasLooseBVars && b.isProp && (← isMemTy d) then return some d
        return none
      if let some d := d? then
        ensureSCR d
        let g ← newUnknownR ty .anonymous .syntheticOpaque
        modifyFState fun s => { s with predEqs := s.predEqs.push g.mvarId! }
        return g
    if let some (_, m) ← withCtxMetaD none (spatialView? ty) then
      ensureSCR (← inferTypeCtxR m)
      let g ← newUnknownR ty .anonymous .syntheticOpaque
      modifyFState fun s => { s with tasks := s.tasks.push g.mvarId! }
      return g
    catchGC default (newPure ty)

private def startSearchR (goal : MVarId) (hyp : Expr) (hypTy : Expr) (isContains : Bool) :
    FrameM Unit := do
  let sc ← catchGC default getSC
  let (hypPf, hypPred) ←
    if isContains then
      let (_, hF) ← catchGC (default, default) (openExists hyp m!"{hyp}")
      catchGC () (retireHyp hyp)
      let ty ← withCtxMetaD default (do instExprMeta (← inferType hF))
      pure (hF, ty.appFn!)
    else pure (hyp, hypTy.appFn!)
  let goalTy ← mvarTypeR goal
  let mem := goalTy.appArg!
  let tgtTree := goalTy.appFn!
  let (src, hs) ← toCanonCtxR sc hypPred
  let srcPf ← withCtxMetaD default (castHeap hypPf hs mem)
  let (T0, ht) ← toCanonCtxR sc (← instExprR tgtTree)
  if ← hasErrR then return ()
  let frameIdx ← natFoldR T0.size (none : Option Nat) fun found j => do
    if ← catchGC false (isUnknown T0[j]!) then
      if found.isSome then
        failR found true m!"framecalc: more than one frame unknown in the goal"
      else return some j
    else return found
  if ← hasErrR then return ()
  let (T, imps) ← match frameIdx with
    | some j =>
      if j == T0.size - 1 then pure (T0, #[])
      else
        let order := (natFold T0.size (Array.mkEmpty T0.size) fun acc i =>
          if i == j then acc else acc.push i).push j
        let h ← withCtxMetaD default (sc.permute T0 order)
        let T := arrFold order (Array.mkEmpty order.size) fun acc idx => acc.push T0[idx]!
        let imp ← withCtxMetaD default do
          withLocalDeclD `h (mkApp (sc.canon T) mem) fun hh => do
            mkLambdaFVars #[hh] (← castHeap hh (← pSymm h) mem)
        pure (T, #[imp])
    | none => pure (T0, #[])
  modifyFState fun s => { s with cur? := some {
    goal, mem, hypName := m!"{hyp}", src, srcPf, tgt := T, hasFrame := frameIdx.isSome,
    tgtImps := imps, tgtTree, tgtTreeEq := ht } }

/-! ## Candidate Scoring & Ranking -/

private def splitSepAtomsGo : Expr → Array Expr → Array Expr
  | .mdata _ e, acc => splitSepAtomsGo e acc
  | e@(.app (.app f a) b), acc =>
    if f.getAppFn.isConstOf ``Std.ExtHashMap.sep then
      splitSepAtomsGo b (splitSepAtomsGo a acc)
    else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc
    else acc.push e
  | e, acc =>
    if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc else acc.push e

private def hypPredExpr (hyp : SpatialHyp) : Expr :=
  if hyp.isContains then hyp.ty.appArg! else hyp.ty.appFn!

private def atomHitScore (s t : Expr) : Nat :=
  let aff := affinity s t
  let hd := if (headName? s).isSome && headName? s == headName? t then 4 else 0
  let eq := if s == t then 16 else 0
  aff + hd + eq

@[noinline] private def scoreAtomsAgainstTarget (srcAtoms tgtAtoms : Array Expr) : Nat :=
  let (_, total) := arrFold tgtAtoms (Array.replicate srcAtoms.size false, 0) fun (used, tot) t =>
    if t.isMVar then (used, tot)
    else
      let (bestIdx?, bestScore) := natFold srcAtoms.size (none, 0) fun (bi, bs) i =>
        if used[i]! then (bi, bs)
        else
          let sc := atomHitScore srcAtoms[i]! t
          if sc > bs then (some i, sc) else (bi, bs)
      match bestIdx? with
      | some i => (used.set! i true, tot + bestScore)
      | none => (used, tot)
  total

@[noinline] private def countOverAbsorbed (restAtoms tgtAtoms : Array Expr) : Nat :=
  arrFold restAtoms 0 fun n s =>
    if s.isFVar || s.isMVar then n
    else if arrAny tgtAtoms fun t => !t.isMVar && affinity s t ≥ 8 then n + 1 else n

/-- `(negUnsolvedPures, negOverAbsorbed, negRewriteSteps, exactAtomHits)`. -/
private abbrev WinScore := Int × Int × Int × Int

private def winScoreGt (a b : WinScore) : Bool :=
  a.1 > b.1 ||
  (a.1 == b.1 &&
    (a.2.1 > b.2.1 ||
    (a.2.1 == b.2.1 &&
      (a.2.2.1 > b.2.2.1 ||
      (a.2.2.1 == b.2.2.1 && a.2.2.2 > b.2.2.2)))))

private abbrev WinEntry :=
  Expr × Lean.Elab.Tactic.Grind.SavedState × FrameState × Array Step × WinScore

private def tryHypAttemptR (goal : MVarId) (hyp : SpatialHyp) (fvar : Expr)
    (tgtAtoms : Array Expr) : FrameM (Except Exception WinEntry) := fun ev => do
  ev.errRef.set none
  let (steps, restAtoms, tgtImpsCount) ←
    traceNodeR `framecalc.search (fun
      | .ok _ => return m!"from {fvar}: framed"
      | .error _ => return m!"from {fvar}: failed") (do
      startSearchR goal hyp.pf hyp.ty hyp.isContains
      if ← hasErrR then return (#[], #[], 0)
      catchGC (#[], #[], 0) runSearchWithInfo) ev
  if let some ex ← ev.errRef.get then
    ev.errRef.set none
    return .error ex
  let st ← getFState ev
  let unsolved ← arrFoldR st.pures 0 (fun acc p => do
    return if ← isAssignedMVR p then acc else acc + 1) ev
  let srcAtoms := splitSepAtomsGo (← instExprR (hypPredExpr hyp) ev) #[]
  let rewriteSteps := (if steps.size > 0 then steps.size - 1 else 0) + tgtImpsCount
  let wScore : WinScore := (
    -(unsolved : Int),
    -(countOverAbsorbed restAtoms tgtAtoms : Int),
    -(rewriteSteps : Int),
    (scoreAtomsAgainstTarget srcAtoms tgtAtoms : Int))
  let some b ← saveGrindR ev
    | do
      let ex := (← ev.errRef.get).getD (.error Syntax.missing "framecalc: saveState failed")
      ev.errRef.set none
      return .error ex
  return .ok (fvar, b, st, steps, wScore)

private def solveTaskR (goal : MVarId) (using? : Option Expr) (forceRank : Bool) :
    FrameM (Expr × Array Step) :=
  traceNodeR `framecalc.search (fun _ => do return m!"{← mvarTypeR goal}") do
    let goalTy ← mvarTypeR goal
    if ← hasErrR then return default
    let mem := goalTy.appArg!
    catchGC () (ensureHeapFacts mem)
    if ← hasErrR then return default
    let cfgUsing := (← getFState).cfg.using?
    let using? := match using? with | some u => some u | none => cfgUsing
    let mut hyps ← catchGC #[] (spatialHyps mem)
    if ← hasErrR then return default
    if let some u := using? then
      hyps := arrFold hyps #[] fun acc h =>
        if h.pf == u || Expr.fvar h.fvarId == u then acc.push h else acc
      if hyps.isEmpty then
        return ← failR default true m!"framecalc: {u} is not a hypothesis about {mem}"
    let (_, uniq) ← arrFoldR hyps (#[], #[]) fun (seen, acc) h => do
      let ty ← instExprR h.ty
      if arrAny seen (· == ty) then return (seen, acc)
      else return (seen.push ty, acc.push h)
    let tgtAtoms := splitSepAtomsGo goalTy.appFn! #[]
    let scored := natFold uniq.size ([] : List (Nat × Nat)) fun acc i =>
      if h : i < uniq.size then
        (i, scoreAtomsAgainstTarget (splitSepAtomsGo (hypPredExpr uniq[i]) #[]) tgtAtoms) :: acc
      else acc
    let preOrder := sortList (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)) scored.reverse
    hyps := preOrder.foldl (fun acc p => match uniq[p.1]? with | some h => acc.push h | none => acc)
      (Array.mkEmpty uniq.size)
    if hyps.isEmpty then
      let nm ← catchGC mem (Lean.Elab.Tactic.Grind.liftGrindM (normMemSym mem))
      let decls := (← getFState).lctx.decls
      let seen ← natFoldR decls.size (#[] : Array MessageData) fun acc i => do
        match decls[i]! with
        | some d =>
          if d.isImplementationDetail then return acc
          match ← withCtxMetaD none (spatialView? (← instExprR d.type)) with
          | some (_, m) =>
            let m' ← catchGC m (Lean.Elab.Tactic.Grind.liftGrindM (normMemSym m))
            return acc.push m!"{d.userName}: {m'}"
          | none => return acc
        | none => return acc
      let seenMsg := MessageData.joinSep seen.toList "\n"
      return ← failR default true m!"framecalc: no hypothesis about the heap{indentExpr nm}\n\
        for{indentExpr goalTy}\nheaps with hypotheses:{indentD seenMsg}"
    let s0 ← getFState
    let some b0 ← saveGrindR | return default
    let (s0, errs, wins) ← arrFoldR hyps (s0, (#[] : Array MessageData), (#[] : Array WinEntry))
      fun (s0, errs, wins) hyp => do
        checkSysR
        if ← hasErrR then return (s0, errs, wins)
        catchGC () (rollbackTo s0 b0)
        if ← hasErrR then return (s0, errs, wins)
        let s0' ← getFState
        let fvar := Expr.fvar hyp.fvarId
        match ← tryHypAttemptR goal hyp fvar tgtAtoms with
        | .ok w => return (s0', errs, wins.push w)
        | .error ex => return (s0', errs.push m!"from {fvar}:{indentD ex.toMessageData}", wins)
    if ← hasErrR then return default
    if h1 : wins.size = 1 then
      let (h, b, st, steps, _) := wins[0]
      restoreGrindR b
      setFState st
      return (h, steps)
    if wins.isEmpty then
      catchGC () (rollbackTo s0 b0)
      let errMsg := MessageData.joinSep errs.toList "\n"
      return ← failR default false m!"framecalc: no hypothesis frames{indentExpr goalTy}\n{errMsg}"
    let opts ← fun ev => return ev.cCtx.options
    if forceRank || FC.framecalc.rankHyps.get opts then
      let wList := natFold wins.size ([] : List (Nat × WinScore)) fun acc i =>
        if h : i < wins.size then (i, wins[i].2.2.2.2) :: acc else acc
      let sorted := sortList (fun a b => winScoreGt a.2 b.2 || (!winScoreGt b.2 a.2 && a.1 < b.1))
        wList.reverse
      match sorted with
      | (i0, s0) :: (_, s1) :: _ =>
        if winScoreGt s0 s1 then
          if let some (bfvar, bstate, bst, bsteps, _) := wins[i0]? then
            restoreGrindR bstate
            setFState bst
            return (bfvar, bsteps)
      | _ => pure ()
    catchGC () (rollbackTo s0 b0)
    let winMsg := MessageData.joinSep
      (arrFold wins ([] : List MessageData) fun acc w => m!"{w.1}" :: acc).reverse ", "
    failR default false m!"framecalc: several hypotheses frame{indentExpr goalTy}\n\
      {winMsg}; select one with `framecalc using h`"

/-! ## Predicate Equalities -/

private def tryMatchAtomGC (s t : Expr) : GrindContextM (Option Pf) := do
  match ← withCtx (matchAtom s t) with
  | .ok m => return some m.pf
  | .error _ => return none

private def solvePredEqR (g : MVarId) : FrameM Unit :=
  traceNodeR `framecalc.search (fun
    | .ok _ => do return m!"solvePredEq: {← mvarTypeR g}"
    | .error _ => return m!"solvePredEq: failed") do
    let sc ← catchGC default getSC
    let ty ← mvarTypeR g
    if ← hasErrR then return ()
    let some (_, lhs, rhs) := ty.eq? | return ← failR () true m!"framecalc: not an equation"
    let (L, hl) ← toCanonCtxR sc lhs
    let (R, hr) ← toCanonCtxR sc rhs
    if ← hasErrR then return ()
    if L.size != R.size then
      if let some m ← catchCtxGC none (matchExtraFrame? lhs rhs) then
        let pf ← withCtxMetaD default (pGet m.pf lhs)
        catchCtxGC () (checkPf "predEq" pf ty)
        assignMVR g pf
        return ()
      return ← failR () true m!"framecalc: {L.size} atoms on the left, {R.size} on the right"
    let (_, σ, hs) ← arrFoldR R (Array.replicate L.size false, (#[] : Array Nat), (#[] : Array Pf))
      fun (used, σ, hs) t => do
        checkSysR
        if ← hasErrR then return (used, σ, hs)
        let hit? ← natFoldR L.size (none : Option (Nat × Pf)) fun found i => do
          if found.isSome || used[i]! then return found
          match ← catchGC none (tryMatchAtomGC L[i]! t) with
          | some pf => return some (i, pf)
          | none => return none
        match hit? with
        | some (i, pf) => return (used.set! i true, σ.push i, hs.push pf)
        | none =>
          if ← hasErrR then return (used, σ, hs)
          failR (used, σ, hs) true m!"framecalc: no left atom matches {t}"
    if ← hasErrR then return ()
    let pf ← withCtxMetaD default do
      let hperm ← sc.permute L σ
      let Lperm := arrFold σ (Array.mkEmpty σ.size) fun acc idx => acc.push L[idx]!
      let ha ← sc.atomsCongr Lperm R hs
      let eq ← pTrans hl (← pTrans hperm (← pTrans ha (← pSymm hr)))
      pGet eq lhs
    catchCtxGC () (checkPf "predEq" pf ty)
    assignMVR g pf

/-! ## Root Framing -/

private def frameRootsR (roots : List MVarId) : FrameM (Array (MVarId × Expr)) :=
  traceNodeR `framecalc (fun _ => return m!"framecalc: {roots.length} goal(s)") do
    let map ← listFoldR (fun map r => do
      let mvs ← catchMeta #[] (getMVarsNoDelayed (← mvarTypeR r))
      arrFoldR mvs map fun map mv => do
        if listAny (· == mv) roots || map.contains mv then return map
        let d ← catchMeta default mv.getDecl
        if ← hasErrR then return map
        if d.kind.isSyntheticOpaque then return map
        let ty' ← catchMeta d.type (substMVars map d.type)
        let p ← newUnknownR ty' d.userName
        modifyFState fun s => { s with standIns := s.standIns.push (mv, p.mvarId!) }
        return map.insert mv p) roots ({} : Std.HashMap MVarId Expr)
    let rootSks ← listFoldR (fun acc r => do
      let ty0 ← mvarTypeR r
      let ty ← catchMeta ty0 (substMVars map ty0)
      let isCont := arrAny (← getFState).cfg.contRoots (· == r)
      let sk ← if isCont then do
          let g ← newUnknownR ty .anonymous .syntheticOpaque
          modifyFState fun s => { s with conts := s.conts.push g.mvarId! }
          pure g
        else peelGo ty 1024
      return acc.push (r, sk)) roots (Array.mkEmpty roots.length)
    let _ ← arrFoldR (← getFState).predEqs () fun () g => solvePredEqR g
    let _ ← arrFoldR (← getFState).tasks () fun () g => do let _ ← solveTaskR g none false
    if ← hasErrR then return #[]
    let s ← getFState
    if s.tasks.isEmpty && s.predEqs.isEmpty then
      let residual ← catchGC #[] closePures
      if ← hasErrR then return #[]
      let _ ← arrFoldR rootSks () fun () (_, sk) => do
        if let .mvar id := sk then
          if arrAny s.pures (· == id) && arrAny residual (· == id) then
            let ty ← mvarTypeR id
            failR () false m!"framecalc: not a heap goal (no `P m` part), \
              and the solvers do not prove it:{indentExpr ty}"
    return rootSks

/-! ## Public API -/

/-- Peel `∃`, `∧` and `m =*> P` off a root goal type into private unknowns (rule 1). -/
public meta def peel (ty : Expr) : GrindContextM Expr :=
  withCEnv (peelGo ty 1024)

public meta def startSearch (goal : MVarId) (hyp : Expr) (hypTy : Expr) (isContains : Bool) :
    GrindContextM Unit :=
  withCEnv (startSearchR goal hyp hypTy isContains)

/-- Solve one spatial goal from a single hypothesis (one hypothesis per spatial goal, §3.5). Every
hypothesis about the heap is tried (rule 5: each attempt from the same saved state). Exactly one
must frame the goal; two or more is an error unless `using h` selects one (§12) or
`framecalc.rankHyps` (or `forceRank`) finds a strictly dominant winner. Returns the winning
hypothesis and the trace of the winning attempt. -/
public meta def solveTask (goal : MVarId) (using? : Option Expr := none)
    (forceRank : Bool := false) : GrindContextM (Expr × Array Step) :=
  withCEnv (solveTaskR goal using? forceRank)

/-- Client API: frame a spatial goal `g` (a private, synthetic-opaque unknown of type `P m`) in
the current session, optionally from a given hypothesis. Returns the winning hypothesis and the
trace (for repack). -/
public meta def frameTaskGoalWithHyp (g : MVarId) (using? : Option Expr := none) :
    GrindContextM (Expr × Array Step) :=
  withCEnv do
    let ty ← mvarTypeR g
    let some (_, m) ← withCtxMetaD none (spatialView? ty)
      | return ← failR default false m!"framecalc: not a heap goal{indentExpr ty}"
    ensureSCR (← inferTypeCtxR m)
    modifyFState fun s => { s with tasks := s.tasks.push g }
    solveTaskR g using? false

/-- Client API: frame a spatial goal `g` (a private, synthetic-opaque unknown of type `P m`) in
the current session, optionally from a given hypothesis. Returns the trace (for repack). -/
public meta def frameTaskGoal (g : MVarId) (using? : Option Expr := none) :
    GrindContextM (Array Step) :=
  return (← frameTaskGoalWithHyp g using?).2

/-- Client API: a continuation goal, residual by construction. -/
public meta def newCont (ty : Expr) : GrindContextM Expr :=
  withCEnv do
    let g ← newUnknownR ty .anonymous .syntheticOpaque
    modifyFState fun s => { s with conts := s.conts.push g.mvarId! }
    return g

/-- `H = P`: AC with atom equalities through the E-graph (replacement for `ecancel`). -/
public meta def solvePredEq (g : MVarId) : GrindContextM Unit :=
  withCEnv (solvePredEqR g)

/-- The body of a framecalc call on a root goal list. -/
public meta def frameRoots (roots : List MVarId) : GrindContextM (Array (MVarId × Expr)) :=
  withCEnv (frameRootsR roots)

/-- The body of a client session (§12): `k` builds the root's proof skeleton from private goals. -/
public meta def sessionM (root : MVarId) (k : GrindContextM Expr) :
    GrindContextM (Array (MVarId × Expr)) :=
  withCEnv <| traceNodeR `framecalc (fun _ => return m!"session") do
    return #[(root, ← catchGC default k)]

end

end FC
