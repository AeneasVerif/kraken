/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.BytesAttr

/-!
# Shared Core `MetaM` / `Expr` / `Array` Helpers for `framecalc` (`FrameCalc.MetaUtil`)

Pure zero-`LeanQbe`-dep (beyond the leaf `Std.BytesAttr`) `public meta` combinators shared across
`LeanQbe/T/Logic/FrameCalc/**` via private `meta import LeanQbe.T.Logic.FrameCalc.MetaUtil`:
* Structural `Array` / `LocalContext` / `Name` / `MVarId` traversal loops (`arrFold`, `arrAny`,
  `arrFindSome`, `arrFoldMeta`, `arrFindSomeMeta`, `foldLCtxNodeM`, `foldLCtxMeta`, `hasName`,
  `allConstsPub`, `mkLevelParams`, `hasMVarArr`, `hasMVarList`).
* Compact zero-specialization `MetaM` / `CoreM` / trace helpers (`instExpr`, `instPure`,
  `instExprsPure`, `assignMVar`, `isAssignedMVar`, `mvarType`, `withMVarCtx`, `withDepth`,
  `withLocalD`, `setExportingMeta`, `errMeta`, `failMetaMsg`, `failMetaStr`, `isTracingCore`,
  `collectTraceChildren`, `finishTraceMeta`).
* Compact `Expr` / `Nat` / separation-atom builders & matchers (`argAt`, `appArgs`,
  `mkHNatBin`, `mkHNatAdd`, `mkHNatSub`, `mkHNatMul`, `mkHNatDiv`, `mkHNatMod`, `mkHNatRel`,
  `mkHNatLe`, `mkHNatLt`, `mkHNatEq`, `mkListU8Eq`, `mkPropHint`, `mkNatRefl`, `mkBvToNat`,
  `natBinArgs?`, `natSubArgs?`, `splitSepAtomsGo`).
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

end FC.MetaUtil
