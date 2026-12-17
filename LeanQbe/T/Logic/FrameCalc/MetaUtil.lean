/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr

/-!
# Shared Core `MetaM` / `Expr` / `Array` Helpers for `framecalc` (`FrameCalc.MetaUtil`)

Pure zero-`LeanQbe`-dep (beyond the leaf `Std.BytesAttr`) `public meta` combinators shared across
`LeanQbe/T/Logic/{FrameCalc,FrameCalcExt,LimbGrindTactics,BvBitCoreTactics}` via `public import`
(for `public meta section` modules) or private `meta import`:
* Structural `Array` / `LocalContext` / `Name` / `MVarId` traversal loops (`arrFold`, `arrAny`,
  `arrFindSome`, `arrMap`, `arrHas`, `pushUniqueName`, `arrFoldCore`, `arrFoldMeta`,
  `arrFindSomeMeta`, `arrFoldIdxMeta`, `arrFindIdxMeta`, `arrFoldRevIdxMeta`, `foldLCtxNodeM`,
  `foldLCtxMeta`, `foldLCtxPure`, `lctxDeclsOf`, `findLCtxMeta?`, `hasName`, `allConstsPub`,
  `mkLevelParams`, `hasMVarArr`, `hasMVarList`, `filterUnassignedList`).
* Compact zero-specialization `MetaM` / `CoreM` / `SymM` / trace helpers (`instExpr`, `instPure`,
  `instExprsPure`, `assignMVar`, `isAssignedMVar`, `mvarType`, `withMVarCtx`, `withMVarCtxSym`,
  `withDepth`, `withLocalD`, `withLocalDeclMeta`, `isDefEqNew`, `isDefEqRed`, `isDefEqDef`,
  `setExportingMeta`, `errCore`, `errMeta`, `failMetaMsg`, `failMetaStr`, `failExpr`,
  `isTracingCore`, `addTraceCore`, `addTraceMeta`, `collectTraceChildren`, `finishTraceMeta`).
* 1-arg `BaseIO` `MetaM` monad collapse (`MFastEnv`, `MFast`, `runMFast`, `catchMFast`,
  `liftMFast`, `instMFast`, `assignMFast`, `isAssignedMFast`, `failMFastMsg`, `failMFastStr`,
  `withMVarCtxMFast`, `mvarTypeMFast`, `arrFoldMFast`, `foldIdxMFast`, `findIdxMFast`,
  `foldLCtxMFast`).
* Compact `Expr` / `Nat` / `BitVec` / `Syntax` / separation-atom builders & matchers (`argAt`,
  `appArgs`, `mkHNatBin`, `mkHNatAdd`, `mkHNatSub`, `mkHNatMul`, `mkHNatDiv`, `mkHNatMod`,
  `mkHNatRel`, `mkHNatLe`, `mkHNatLt`, `mkHNatEq`, `mkListU8Eq`, `mkPropHint`, `mkNatRefl`,
  `mkBvToNat`, `mkBv64Add`, `natBinArgs?`, `natSubArgs?`, `splitSepAtomsGo`, `stripSyntaxInfo`).
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

public meta section

namespace FC.MetaUtil

open Lean Meta

/-! ## 1. Structural `Array`, `LocalContext`, `Name`, `Level`, and `MVarId` Loops -/

def arrFoldGo {α β : Type} (xs : Array α) (f : β → α → β) (i : Nat) (acc : β) : Nat → β
  | 0 => acc
  | rem + 1 =>
    if h : i < xs.size then arrFoldGo xs f (i + 1) (f acc xs[i]) rem else acc

@[noinline, nospecialize] def arrFold {α β : Type} (xs : Array α) (init : β)
    (f : β → α → β) : β :=
  arrFoldGo xs f 0 init xs.size

def arrAnyGo {α : Type} (xs : Array α) (p : α → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < xs.size then
      if p xs[i] then true else arrAnyGo xs p (i + 1) rem
    else false

@[noinline, nospecialize] def arrAny {α : Type} (xs : Array α) (p : α → Bool) : Bool :=
  arrAnyGo xs p 0 xs.size

def arrFindSomeGo {α β : Type} (xs : Array α) (f : α → Option β) (i : Nat) : Nat → Option β
  | 0 => none
  | rem + 1 =>
    if h : i < xs.size then
      match f xs[i] with
      | some v => some v
      | none => arrFindSomeGo xs f (i + 1) rem
    else none

@[noinline, nospecialize] def arrFindSome {α β : Type} (xs : Array α)
    (f : α → Option β) : Option β :=
  arrFindSomeGo xs f 0 xs.size

def arrFoldMetaGo {α β : Type} (xs : Array α) (f : β → α → MetaM β) (i : Nat) (acc : β) :
    Nat → MetaM β
  | 0 => pure acc
  | rem + 1 =>
    if h : i < xs.size then do
      arrFoldMetaGo xs f (i + 1) (← f acc xs[i]) rem
    else pure acc

@[noinline, nospecialize] def arrFoldMeta {α β : Type} (xs : Array α) (init : β)
    (f : β → α → MetaM β) : MetaM β :=
  arrFoldMetaGo xs f 0 init xs.size

def arrFindSomeMetaGo {α β : Type} (xs : Array α) (f : α → MetaM (Option β)) (i : Nat) :
    Nat → MetaM (Option β)
  | 0 => pure none
  | rem + 1 =>
    if h : i < xs.size then do
      match ← f xs[i] with
      | some v => pure (some v)
      | none => arrFindSomeMetaGo xs f (i + 1) rem
    else pure none

@[noinline, nospecialize] def arrFindSomeMeta {α β : Type} (xs : Array α)
    (f : α → MetaM (Option β)) : MetaM (Option β) :=
  arrFindSomeMetaGo xs f 0 xs.size

def foldLCtxNodeM {α : Type} (skipImpl skipAux : Bool) (f : α → LocalDecl → MetaM α) :
    Nat → PersistentArrayNode (Option LocalDecl) → α → MetaM α
  | 0, _, acc => pure acc
  | fuel + 1, .node cs, acc =>
    arrFoldMeta cs acc fun a c => foldLCtxNodeM skipImpl skipAux f fuel c a
  | _, .leaf vs, acc =>
    arrFoldMeta vs acc fun a opt =>
      match opt with
      | some d =>
        if (skipImpl && d.isImplementationDetail) || (skipAux && d.isAuxDecl) then pure a
        else f a d
      | none => pure a

@[noinline, nospecialize] def foldLCtxMeta {α : Type} (lctx : LocalContext) (init : α)
    (f : α → LocalDecl → MetaM α) (skipImpl : Bool := true) (skipAux : Bool := false) :
    MetaM α := do
  let acc ← foldLCtxNodeM skipImpl skipAux f 16 lctx.decls.root init
  foldLCtxNodeM skipImpl skipAux f 1 (.leaf lctx.decls.tail) acc

def hasNameGo (xs : Array Name) (n : Name) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < xs.size then
      if xs[i] == n then true else hasNameGo xs n (i + 1) rem
    else false

@[noinline] def hasName (xs : Array Name) (n : Name) : Bool :=
  hasNameGo xs n 0 xs.size

def allConstsPubGo (pubEnv : Environment) (cs : Array Name) (i : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if h : i < cs.size then
      if (pubEnv.find? cs[i]).isSome then allConstsPubGo pubEnv cs (i + 1) rem else false
    else true

@[noinline] def allConstsPub (pubEnv : Environment) (cs : Array Name) : Bool :=
  allConstsPubGo pubEnv cs 0 cs.size

def mkLevelParams : List Name → List Level
  | [] => []
  | p :: ps => mkLevelParam p :: mkLevelParams ps

def hasMVarArrGo (xs : Array MVarId) (m : MVarId) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < xs.size then
      if xs[i] == m then true else hasMVarArrGo xs m (i + 1) rem
    else false

@[noinline] def hasMVarArr (xs : Array MVarId) (m : MVarId) : Bool :=
  hasMVarArrGo xs m 0 xs.size

def hasMVarList (xs : List MVarId) (m : MVarId) : Bool :=
  match xs with
  | [] => false
  | x :: rest => if x == m then true else hasMVarList rest m

/-! ## 2. Zero-Specialization `MetaM`, `MVar`, `CoreM`, and Trace Helpers -/

@[noinline] def instExpr (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[inline] def instPure (mctx : MetavarContext) (e : Expr) : Expr :=
  if !e.hasMVar then e else (Lean.instantiateMVarsCore mctx e).1

@[noinline] def instExprsPure (mctx : MetavarContext) (xs : Array Expr) : Array Expr :=
  let rec go (i : Nat) (acc : Array Expr) : Nat → Array Expr
    | 0 => acc
    | rem + 1 => go (i + 1) (acc.push (instPure mctx xs[i]!)) rem
  go 0 (Array.mkEmpty xs.size) xs.size

@[noinline] def assignMVar (m : MVarId) (val : Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx m val }

@[noinline] def isAssignedMVar (m : MVarId) : MetaM Bool := do
  return ((← getMCtx).getExprAssignmentCore? m).isSome

@[noinline] def mvarType (m : MVarId) : MetaM Expr := do
  instExpr (← m.getDecl).type

@[noinline, nospecialize] def withMVarCtx {α : Type} (m : MVarId) (k : MetaM α) : MetaM α :=
  m.withContext k

@[noinline, nospecialize] def withDepth {α : Type} (k : MetaM α) : MetaM α :=
  withNewMCtxDepth k

@[noinline, nospecialize] def withLocalD {α : Type} (n : Name) (ty : Expr)
    (k : Expr → MetaM α) : MetaM α :=
  withLocalDeclD n ty k

@[noinline] def setExportingMeta (b : Bool) : MetaM Unit :=
  modifyEnv (·.setExporting b)

@[noinline] def errMeta {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] def failMetaMsg {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) msg)

@[noinline] def failMetaStr {α : Type} (s : String) : MetaM α :=
  failMetaMsg (MessageData.ofFormat s)

@[noinline] def isTracingCore (cls : Name) : CoreM Bool :=
  Lean.isTracingEnabledFor cls

def collectTraceChildren (traces : PersistentArray TraceElem) :
    Nat → Nat → Array MessageData → Array MessageData
  | 0, _, acc => acc
  | rem + 1, i, acc => collectTraceChildren traces rem (i + 1) (acc.push traces[i]!.msg)

@[noinline] def finishTraceMeta (cls : Name) (oldTraces : PersistentArray TraceElem)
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

/-! ## 3. Compact `Expr`, `Nat`, and Separation-Atom Builders & Matchers -/

@[noinline] def argAt (e : Expr) (i : Nat) : Expr :=
  e.getArg! i

@[noinline] def appArgs (e : Expr) : Array Expr :=
  e.getAppArgs

@[noinline] def mkHNatBin (op hInst inst : Name) (a b : Expr) : Expr :=
  let n := mkConst ``Nat
  mkApp6 (mkConst op [.zero, .zero, .zero]) n n n
    (mkApp2 (mkConst hInst [.zero]) n (mkConst inst)) a b

@[noinline] def mkHNatAdd (a b : Expr) : Expr :=
  mkHNatBin ``HAdd.hAdd ``instHAdd ``instAddNat a b

@[noinline] def mkHNatSub (a b : Expr) : Expr :=
  mkHNatBin ``HSub.hSub ``instHSub ``instSubNat a b

@[noinline] def mkHNatMul (a b : Expr) : Expr :=
  mkHNatBin ``HMul.hMul ``instHMul ``instMulNat a b

@[noinline] def mkHNatDiv (a b : Expr) : Expr :=
  mkHNatBin ``HDiv.hDiv ``instHDiv ``Nat.instDiv a b

@[noinline] def mkHNatMod (a b : Expr) : Expr :=
  mkHNatBin ``HMod.hMod ``instHMod ``Nat.instMod a b

@[noinline] def mkHNatRel (op inst : Name) (a b : Expr) : Expr :=
  mkApp4 (mkConst op [.zero]) (mkConst ``Nat) (mkConst inst) a b

@[noinline] def mkHNatLe (a b : Expr) : Expr := mkHNatRel ``LE.le ``instLENat a b
@[noinline] def mkHNatLt (a b : Expr) : Expr := mkHNatRel ``LT.lt ``instLTNat a b

@[noinline] def mkHNatEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) a b

@[noinline] def mkListU8Eq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) a b

@[noinline] def mkPropHint (pf ty : Expr) : Expr :=
  mkApp2 (mkConst ``id [.zero]) ty pf

@[noinline] def mkNatRefl (a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) a

@[noinline] def mkBvToNat (w x : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.toNat) w x

@[noinline] def natBinArgs? (hNm rawNm : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity hNm 6 && (e.getArg! 0).isConstOf ``Nat &&
      (e.getArg! 1).isConstOf ``Nat && (e.getArg! 2).isConstOf ``Nat then
    some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity rawNm 2 then
    some (e.getArg! 0, e.getArg! 1)
  else none

@[noinline] def natSubArgs? (e : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HSub.hSub ``Nat.sub e

def splitSepAtomsGo (sepNm empNm : Name) : Expr → Array Expr → Array Expr
  | .mdata _ e, acc => splitSepAtomsGo sepNm empNm e acc
  | e@(.app (.app f a) b), acc =>
    if f.getAppFn.isConstOf sepNm then
      splitSepAtomsGo sepNm empNm b (splitSepAtomsGo sepNm empNm a acc)
    else if e.getAppFn.isConstOf empNm then acc
    else acc.push e
  | e, acc =>
    if e.getAppFn.isConstOf empNm then acc else acc.push e

/-! ## 4. Extended Structural `Array`, `LocalContext`, `MVar`, and `Syntax` Helpers -/

@[noinline, nospecialize] def arrMap {α β : Type} (xs : Array α) (f : α → β) : Array β :=
  arrFold xs (Array.mkEmpty xs.size) fun acc x => acc.push (f x)

@[noinline, nospecialize] def arrHas {α : Type} [BEq α] (xs : Array α) (x : α) : Bool :=
  arrAny xs (· == x)

@[noinline] def pushUniqueName (arr : Array Name) (x : Name) : Array Name :=
  if hasName arr x then arr else arr.push x

def arrFoldCoreGo {α β : Type} (xs : Array α) (f : β → α → CoreM β) (i : Nat) (acc : β) :
    Nat → CoreM β
  | 0 => pure acc
  | rem + 1 =>
    if h : i < xs.size then do
      arrFoldCoreGo xs f (i + 1) (← f acc xs[i]) rem
    else pure acc

@[noinline, nospecialize] def arrFoldCore {α β : Type} (xs : Array α) (init : β)
    (f : β → α → CoreM β) : CoreM β :=
  arrFoldCoreGo xs f 0 init xs.size

def arrFoldIdxMetaGo {α β : Type} (xs : Array α) (f : Nat → α → β → MetaM β) (i : Nat) (acc : β) :
    Nat → MetaM β
  | 0 => pure acc
  | rem + 1 =>
    if h : i < xs.size then do
      arrFoldIdxMetaGo xs f (i + 1) (← f i xs[i] acc) rem
    else pure acc

@[noinline, nospecialize] def arrFoldIdxMeta {α β : Type} (xs : Array α) (init : β)
    (f : Nat → α → β → MetaM β) : MetaM β :=
  arrFoldIdxMetaGo xs f 0 init xs.size

def arrFindIdxMetaGo {α β : Type} (xs : Array α) (f : Nat → α → MetaM (Option β)) (i : Nat) :
    Nat → MetaM (Option β)
  | 0 => pure none
  | rem + 1 =>
    if h : i < xs.size then do
      if let some v ← f i xs[i] then pure (some v) else arrFindIdxMetaGo xs f (i + 1) rem
    else pure none

@[noinline, nospecialize] def arrFindIdxMeta {α β : Type} (xs : Array α)
    (f : Nat → α → MetaM (Option β)) : MetaM (Option β) :=
  arrFindIdxMetaGo xs f 0 xs.size

def arrFoldRevIdxMetaGo {α β : Type} (xs : Array α) (f : Nat → α → β → MetaM β) :
    Nat → β → MetaM β
  | 0, acc => pure acc
  | rem + 1, acc =>
    if h : rem < xs.size then do
      arrFoldRevIdxMetaGo xs f rem (← f rem xs[rem] acc)
    else pure acc

@[noinline, nospecialize] def arrFoldRevIdxMeta {α β : Type} (xs : Array α) (init : β)
    (f : Nat → α → β → MetaM β) : MetaM β :=
  arrFoldRevIdxMetaGo xs f xs.size init

def foldLCtxNodePure {α : Type} (skipImpl skipAux : Bool) (f : α → LocalDecl → α) :
    Nat → PersistentArrayNode (Option LocalDecl) → α → α
  | 0, _, acc => acc
  | fuel + 1, .node cs, acc =>
    arrFold cs acc fun a c => foldLCtxNodePure skipImpl skipAux f fuel c a
  | _, .leaf vs, acc =>
    arrFold vs acc fun a opt =>
      match opt with
      | some d =>
        if (skipImpl && d.isImplementationDetail) || (skipAux && d.isAuxDecl) then a else f a d
      | none => a

@[noinline, nospecialize] def foldLCtxPure {α : Type} (lctx : LocalContext) (init : α)
    (f : α → LocalDecl → α) (skipImpl : Bool := true) (skipAux : Bool := false) : α :=
  let acc := foldLCtxNodePure skipImpl skipAux f 16 lctx.decls.root init
  foldLCtxNodePure skipImpl skipAux f 1 (.leaf lctx.decls.tail) acc

@[noinline] def lctxDeclsOf (lctx : LocalContext) (skipAux : Bool := true) : Array LocalDecl :=
  foldLCtxPure lctx #[] (fun acc d => acc.push d) true skipAux

def findLCtxNodeM {α : Type} (f : LocalDecl → MetaM (Option α)) :
    Nat → PersistentArrayNode (Option LocalDecl) → MetaM (Option α)
  | 0, _ => pure none
  | fuel + 1, .node cs => arrFindSomeMeta cs (findLCtxNodeM f fuel)
  | _, .leaf vs =>
    arrFindSomeMeta vs fun opt =>
      match opt with
      | some d => if d.isImplementationDetail then pure none else f d
      | none => pure none

@[noinline, nospecialize] def findLCtxMeta? {α : Type} (lctx : LocalContext)
    (f : LocalDecl → MetaM (Option α)) : MetaM (Option α) := do
  if let some v ← findLCtxNodeM f 16 lctx.decls.root then return some v
  findLCtxNodeM f 1 (.leaf lctx.decls.tail)

def filterUnassignedList : List MVarId → MetaM (List MVarId)
  | [] => pure []
  | m :: ms => do
    let rest ← filterUnassignedList ms
    return if ← isAssignedMVar m then rest else m :: rest

@[noinline, nospecialize] def withMVarCtxSym {α : Type} (m : MVarId) (k : Sym.SymM α) :
    Sym.SymM α :=
  m.withContext k

@[noinline, nospecialize] def withLocalDeclMeta {α : Type} (n : Name) (bi : BinderInfo)
    (ty : Expr) (k : Expr → MetaM α) : MetaM α :=
  withLocalDecl n bi ty k

@[noinline] def isDefEqNew (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth (isDefEq a b)

@[noinline] def isDefEqRed (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth (withReducible (isDefEq a b))

@[noinline] def isDefEqDef (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth (withDefault (isDefEq a b))

@[noinline] def errCore {α : Type} (msg : MessageData) : CoreM α := do
  throw (.error (← getRef) msg)

@[noinline] def failExpr {α : Type} (pfx : String) (e : Expr) (sfx : String := "") : MetaM α :=
  let m := MessageData.ofFormat pfx ++ MessageData.ofExpr e
  failMetaMsg (if sfx.isEmpty then m else m ++ MessageData.ofFormat sfx)

@[noinline] def addTraceCore (cls : Name) (msg : MessageData) : CoreM Unit :=
  addTrace cls msg

@[noinline] def addTraceMeta (cls : Name) (msg : MessageData) : MetaM Unit :=
  addTrace cls msg

@[noinline] def mkBv64Add (a b : Expr) : Expr :=
  let w := mkNatLit 64
  let bv := mkApp (mkConst ``BitVec) w
  let inst := mkApp2 (mkConst ``instHAdd [.zero]) bv (mkApp (mkConst ``BitVec.instAdd) w)
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) bv bv bv inst a b

def stripSyntaxInfoGo : Nat → Syntax → Syntax
  | 0, stx => stx
  | fuel + 1, stx =>
    match stx with
    | .node _ k args => .node .none k (args.map (stripSyntaxInfoGo fuel))
    | .ident _ raw val pre => .ident .none raw val pre
    | .atom _ val => .atom .none val
    | .missing => .missing

@[noinline] def stripSyntaxInfo (stx : Syntax) : Syntax :=
  stripSyntaxInfoGo 4096 stx

/-! ## 5. 1-Arg `BaseIO` Monad Collapse for `MetaM` (`MFast`) -/

structure MFastEnv where
  mCtx   : Meta.Context
  mSt    : IO.Ref Meta.State
  cCtx   : Core.Context
  cSt    : IO.Ref Core.State
  errRef : IO.Ref (Option Exception)

abbrev MFast := ReaderT MFastEnv BaseIO

@[noinline, nospecialize] def runMFast {α : Type} (k : MFast α) : MetaM α :=
  fun mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let res ← k { mCtx, mSt, cCtx, cSt, errRef }
    if let some ex ← errRef.get then throw ex
    return res

@[noinline, nospecialize] def catchMFast {α : Type} (d : α) (k : MetaM α) : MFast α :=
  fun e => do
    if (← e.errRef.get).isSome then return d
    match ← (k e.mCtx e.mSt e.cCtx e.cSt).toBaseIO with
    | .ok v => return v
    | .error ex => e.errRef.set (some ex); return d

@[noinline, nospecialize] def liftMFast {α : Type} [Inhabited α] (k : MetaM α) : MFast α :=
  catchMFast default k

@[noinline] def instMFast (e : Expr) : MFast Expr := fun ev => do
  if (← ev.errRef.get).isSome || !e.hasMVar then return e
  let s ← ev.mSt.get
  let (e', mctx') := Lean.instantiateMVarsCore s.mctx e
  ev.mSt.set { s with mctx := mctx' }
  return e'

@[noinline] def assignMFast (id : MVarId) (val : Expr) : MFast Unit := fun ev => do
  if (← ev.errRef.get).isSome then return ()
  let s ← ev.mSt.get
  ev.mSt.set { s with mctx := Lean.assignExp s.mctx id val }

@[noinline] def isAssignedMFast (id : MVarId) : MFast Bool := fun ev => do
  return ((← ev.mSt.get).mctx.getExprAssignmentCore? id).isSome

@[noinline] def failMFastMsg {α : Type} [Inhabited α] (msg : MessageData) : MFast α := fun ev => do
  if (← ev.errRef.get).isNone then ev.errRef.set (some (.error ev.cCtx.ref msg))
  return default

@[noinline] def failMFastStr {α : Type} [Inhabited α] (s : String) : MFast α :=
  failMFastMsg (MessageData.ofFormat s)

@[noinline, nospecialize] def withMVarCtxMFast {α : Type} (m : MVarId) (d : α) (k : MetaM α) :
    MFast α :=
  catchMFast d (withMVarCtx m k)

@[noinline] def mvarTypeMFast (m : MVarId) : MFast Expr := fun ev => do
  if (← ev.errRef.get).isSome then return default
  match (← ev.mSt.get).mctx.findDecl? m with
  | some d => instMFast d.type ev
  | none => withMVarCtxMFast m default (mvarType m) ev

def arrFoldMFastGo {α β : Type} (xs : Array α) (f : β → α → MFast β) (i : Nat) (acc : β) :
    Nat → MFast β
  | 0 => pure acc
  | rem + 1 => fun ev => do
    if (← ev.errRef.get).isSome then return acc
    if h : i < xs.size then arrFoldMFastGo xs f (i + 1) (← f acc xs[i] ev) rem ev else return acc

@[noinline, nospecialize] def arrFoldMFast {α β : Type} (xs : Array α) (init : β)
    (f : β → α → MFast β) : MFast β :=
  arrFoldMFastGo xs f 0 init xs.size

def foldIdxMFastGo {α β : Type} (xs : Array α) (f : Nat → α → β → MFast β) (i : Nat) (acc : β) :
    Nat → MFast β
  | 0 => pure acc
  | rem + 1 => fun ev => do
    if (← ev.errRef.get).isSome then return acc
    if h : i < xs.size then foldIdxMFastGo xs f (i + 1) (← f i xs[i] acc ev) rem ev else return acc

@[noinline, nospecialize] def foldIdxMFast {α β : Type} (xs : Array α) (init : β)
    (f : Nat → α → β → MFast β) : MFast β :=
  foldIdxMFastGo xs f 0 init xs.size

def findIdxMFastGo {α β : Type} (xs : Array α) (f : Nat → α → MFast (Option β)) (i : Nat) :
    Nat → MFast (Option β)
  | 0 => pure none
  | rem + 1 => fun ev => do
    if (← ev.errRef.get).isSome then return none
    if h : i < xs.size then
      if let some v ← f i xs[i] ev then return some v else findIdxMFastGo xs f (i + 1) rem ev
    else return none

@[noinline, nospecialize] def findIdxMFast {α β : Type} (xs : Array α)
    (f : Nat → α → MFast (Option β)) : MFast (Option β) :=
  findIdxMFastGo xs f 0 xs.size

def foldLCtxNodeMFast {α : Type} (skipAux : Bool) (f : α → LocalDecl → MFast α) :
    Nat → PersistentArrayNode (Option LocalDecl) → α → MFast α
  | 0, _, acc => pure acc
  | fuel + 1, .node cs, acc =>
    arrFoldMFast cs acc fun a c => foldLCtxNodeMFast skipAux f fuel c a
  | _, .leaf vs, acc =>
    arrFoldMFast vs acc fun a opt =>
      match opt with
      | some d =>
        if d.isImplementationDetail || (skipAux && d.isAuxDecl) then pure a else f a d
      | none => pure a

@[noinline, nospecialize] def foldLCtxMFast {α : Type} (skipAux : Bool)
    (lctx : LocalContext) (init : α) (f : α → LocalDecl → MFast α) : MFast α := do
  let acc ← foldLCtxNodeMFast skipAux f 16 lctx.decls.root init
  foldLCtxNodeMFast skipAux f 1 (.leaf lctx.decls.tail) acc

end FC.MetaUtil
