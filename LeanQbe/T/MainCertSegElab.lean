/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public meta import Lean
public meta import LeanQbe.T.InlinePlanSeg
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.MainCertSegStaged
public meta import LeanQbe.T.MainCertFlatDecode
public meta import LeanQbe.T.MainFlat
public meta import LeanQbe.T.MainCertInlineMeta

/-!
# Subsystem-Aligned Plan-Inline & Oracle-Hint Cert Elaborators (`MainCertSegElab`)

Declarative command elaborators for subsystem-aligned `Build/` modules reading untrusted oracle
constants (`plan`, `hints`, `ext`) with **zero** `meta import LeanQbe.T.Spill` and **zero**
`Spill.hints` invocations:

* `inline_seg! segId srcFnsExpr (plan := ...) [(deps := ...)] [(exports := ...)]`:
  materializes per-subsystem post-inline `TFlatFn`s with independent per-function kernel `rfl`
  step proofs (no cascading reduction), exports `segId.seg : InlSeg`, and optionally proves
  `segId.exports_sub : ∀ e ∈ exportsExpr, e ∈ segId.fns`.
* `seg_cert! segCertId target layout legalTarget labelClean fnsExpr (hints := ...) [(ext := ...)]`:
  compiles a subsystem's `TFlatFn` or PHOAS `Fn` list via `compileModuleFlat` (with PHOAS
  fallback) using precomputed oracle `hints` or `(hints := live)` (via
  `MainCertMeta.elabSpillHintsFn`), emitting `segCertId : SegChunks ...` (or `segCertId.part0`,
  `part1`, ... around excluded fns).
* `fn_cert! fnCertId target layout legalTarget labelClean flatFnExpr (hints := ...) [(ext := ...)]`:
  compiles a single isolated heavy `TFlatFn` with oracle `hint` or `(hints := live)`, emitting
  `fnCertId : SegChunks ...`.
* `linked_seg_cert! certId target layout legalTarget labelClean modExpr (hints := ...) [...]`:
  compiles a whole `Module` directly into `certId : LinkedCert ...` + `certId.exportedExt`
  (supporting both oracle `hints` and `(hints := live)`, flat and PHOAS).
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

public section

namespace LeanQbe.T

meta section

open Lean Elab Command Meta
open InlineMeta

/-! ## 1. Shared Meta Helpers (Zero `Spill` Usage) -/

@[noinline] private def failCmd {α : Type _} (msg : String) : CommandElabM α := do
  throw (Exception.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def failTerm {α : Type _} (msg : String) : TermElabM α := do
  throw (Exception.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def foldNameSegs (base : Name) : List String → Name
  | [] => base
  | s :: ss => foldNameSegs (Name.str base s) ss

@[noinline] private def tNm (s : String) : Name :=
  foldNameSegs (`LeanQbe ++ `T) (s.splitOn ".")

@[noinline] private def tc (s : String) : Lean.Expr :=
  Lean.mkConst (tNm s)

@[noinline] private def tcL (s : String) (ls : List Level) : Lean.Expr :=
  Lean.mkConst (tNm s) ls

@[noinline] private def appList (fn : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => fn
  | a :: as => appList (mkApp fn a) as

@[noinline] private def tApp (s : String) (args : List Lean.Expr) : Lean.Expr :=
  appList (tc s) args

@[noinline] private def tAppL (s : String) (ls : List Level) (args : List Lean.Expr) : Lean.Expr :=
  appList (tcL s ls) args

@[noinline] private def listTy0 (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List [.zero]) a

@[noinline] private def listTy1 (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List [.one]) a

@[noinline] private def listNil0 (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List.nil [.zero]) a

@[noinline] private def listNil1 (a : Lean.Expr) : Lean.Expr :=
  mkApp (Lean.mkConst ``List.nil [.one]) a

@[noinline] private def listCons1 (a h t : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.cons [.one]) a h t

@[noinline] private def listApp1 (a x y : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.append [.one]) a x y

@[noinline] private def mapFlatToFnE (flatTy fnTy xsE : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``List.map [.zero, .one]) flatTy fnTy (tc "TFlatFn.toFn") xsE

@[noinline] private def eqTy2 (ty l r : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``Eq [2]) ty l r

@[noinline] private def excStrTy (a : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) a

@[noinline] private def natLeProp (lhs rhs : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``LE.le [.zero]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat) lhs rhs

@[noinline] private def addBoolEq (nm : Name) (lhs : Lean.Expr) : CoreM Unit :=
  addKernelEqThm nm (Lean.mkConst ``Bool) lhs (Lean.mkConst ``Bool.true) .zero

@[noinline] private def elabInstTerm (t : Term) (ty : Lean.Expr) : TermElabM Lean.Expr := do
  instantiateMVars (← Term.elabTerm t (some ty))

@[noinline] private def restoreCoreEnv (env : Environment) : CoreM Unit :=
  Lean.setEnv env

@[noinline] private def mkMemFnE (fnTy listFnTy xs e : Lean.Expr) : Lean.Expr :=
  mkApp5 (Lean.mkConst ``Membership.mem [1, 1]) fnTy listFnTy
    (mkApp (Lean.mkConst ``List.instMembership [1]) fnTy) xs e

@[noinline] private def mapListRev {α β : Type _} (f : α → β) (acc : List β) :
    List α → List β
  | [] => acc.reverse
  | x :: xs => mapListRev f (f x :: acc) xs

@[noinline] private def mapList {α β : Type _} (f : α → β) (xs : List α) : List β :=
  mapListRev f [] xs

private def isLiveHintsTerm (t : Term) : Bool :=
  t.raw.isIdent && t.raw.getId.eraseMacroScopes == `live

private def collectTasksRev {α : Type _} (acc : List α) :
    List (Task (Except String α)) → Except String (List α)
  | [] => .ok acc.reverse
  | t :: ts =>
    match t.get with
    | .error e => .error e
    | .ok v => collectTasksRev (v :: acc) ts

private def collectTasks {α : Type _} (ts : List (Task (Except String α))) :
    Except String (List α) :=
  collectTasksRev [] ts

private def evalLoweredFlatAux (I : Isa) (lt : LegalTarget)
    (items : List (TFlatFn × Except (Fn → I.Hints) I.Hints × Bool))
    (emitCross : Bool := false) :
    Except String (List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry × Bool)) :=
  let tasks := mapList (fun (f, hSrc, excluded) => Task.spawn fun () =>
    if !f.wfCheck then .error (f.name ++ ": flat wfCheck failed")
    else
      let ef := earlyOptFlat f
      if !ef.supportsSource lt then .error (f.name ++ ": unsupported source op for target")
      else
        let (h, mf) := match hSrc with
          | .ok h => (h, midStageFlatWith lt h.crossData ef)
          | .error hintsOf =>
            if emitCross then
              let (mf, cd) := midStageSynthesizeCrossFlat {} lt true ef
                (midStagePreCrossFlat {} lt ef)
              ({ hintsOf mf.toFn with crossData := cd }, mf)
            else
              let mf := midStageFlat lt ef
              (hintsOf mf.toFn, mf)
        let ext := TFlat.ext mf.body
        if excluded then
          .ok (f.name, h, ([] : List I.Directive), ext, mf.sig, true)
        else
          match Rega.lowerFlatFn I h ext mf with
          | .ok c => .ok (f.name, h, I.postPair c, ext, mf.sig, false)
          | .error e => .error (f.name ++ ": " ++ e)) items
  collectTasks tasks

private def evalLoweredPhoasAux (I : Isa) (lt : LegalTarget)
    (items : List (Fn × Except (Fn → I.Hints) I.Hints × Bool)) :
    Except String (List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry × Bool)) :=
  let tasks := mapList (fun (f, hSrc, excluded) => Task.spawn fun () =>
    let ef0 := f.earlyOpt
    let ef : Fn := ⟨ef0.name, ef0.as, ef0.rs, denoteFunc (reifyFunc ef0.body)⟩
    if !ef.body.supportsSource lt then .error (f.name ++ ": unsupported source op for target")
    else
      let (h, mf) := match hSrc with
        | .ok h => (h, Fn.midFromEarlyWith lt h.crossData ef)
        | .error hintsOf =>
          let mf := Fn.midFromEarly lt ef
          (hintsOf mf, mf)
      let ext := mf.ext
      if excluded then
        .ok (f.name, h, ([] : List I.Directive), ext, mf.sig, true)
      else
        match Rega.lowerFn I h ext mf with
        | .ok c => .ok (f.name, h, I.postPair c, ext, mf.sig, false)
        | .error e => .error (f.name ++ ": " ++ e)) items
  collectTasks tasks

/-- Evaluated sub-run of non-excluded functions within a subsystem for `seg_cert!`. -/
structure EvalSegRun where
  startIdx : Nat
  fnCount : Nat
  isLastFull : Bool
  data : EvalModuleData
  chunkExts : Array (List (SigEntry × Nat))
  hintsLit? : Option Lean.Expr := none
  autoFlats? : Option (List TFlatFn) := none
  deriving Inhabited

private def computeChunkExtsGo (pruneExt : Bool) (acc : List (SigEntry × Nat))
    (rem : List (SigEntry × Nat × List SigEntry))
    (out : Array (List (SigEntry × Nat))) :
    List EvalChunkData → Array (List (SigEntry × Nat))
  | [] => out
  | ch :: chs =>
    let grp := rem.take ch.fnCount
    let rest := rem.drop ch.fnCount
    let chunkExt :=
      if pruneExt then
        pruneExtCallees (grp.foldr (fun x cs => x.2.2 ++ cs) []) acc
      else acc
    let sigs := mapList (fun x => (x.1, x.2.1)) grp
    computeChunkExtsGo pruneExt (sigs.reverse ++ acc) rest (out.push chunkExt) chs

private def computeChunkExts (pruneExt : Bool) (initAcc : List (SigEntry × Nat))
    (fnMeta : List (SigEntry × Nat × List SigEntry)) (chs : List EvalChunkData) :
    Array (List (SigEntry × Nat)) :=
  computeChunkExtsGo pruneExt initAcc fnMeta #[] chs

@[nospecialize] private def splitSegRunsGo (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (idx : Nat) (acc : List (SigEntry × Nat))
    (curStart : Nat) (curAcc : List (SigEntry × Nat))
    (curRev : List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry))
    (curMetaRev : List (SigEntry × Nat × List SigEntry))
    (outRev : List EvalSegRun) :
    List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry × Bool) →
    Except String (List EvalSegRun)
  | [] => do
    let outRev' ←
      if curRev.isEmpty && !outRev.isEmpty then pure outRev
      else
        let md ← evalLinkedChunksCore I raBytes curAcc exits nX chunkSize maxBound maxDirs
          pruneExt curRev.reverse
        let chunkExts := computeChunkExts pruneExt curAcc curMetaRev.reverse md.chunks
        let run : EvalSegRun := {
          startIdx := curStart, fnCount := curRev.length,
          isLastFull := curStart == 0 && excludeNames.isEmpty,
          data := md, chunkExts
        }
        pure (run :: outRev)
    pure outRev'.reverse
  | (nm, h, c, ext, sig, excluded) :: rest => do
    let b ← evalOneFnBoundCheck I raBytes exits nX maxBound acc nm h ext
    let acc' := (sig, b) :: acc
    if excluded then
      let outRev' ←
        if curRev.isEmpty then pure outRev
        else
          let md ← evalLinkedChunksCore I raBytes curAcc exits nX chunkSize maxBound maxDirs
            pruneExt curRev.reverse
          let chunkExts := computeChunkExts pruneExt curAcc curMetaRev.reverse md.chunks
          pure ({ startIdx := curStart, fnCount := curRev.length, isLastFull := false,
                  data := md, chunkExts } :: outRev)
      splitSegRunsGo I raBytes exits nX chunkSize maxBound maxDirs pruneExt excludeNames
        (idx + 1) acc' (idx + 1) acc' [] [] outRev' rest
    else
      let curStart' := if curRev.isEmpty then idx else curStart
      let curAcc' := if curRev.isEmpty then acc else curAcc
      splitSegRunsGo I raBytes exits nX chunkSize maxBound maxDirs pruneExt excludeNames
        (idx + 1) acc' curStart' curAcc' ((nm, h, c, ext, sig) :: curRev)
        ((sig, b, ext.callees) :: curMetaRev) outRev rest

@[nospecialize] private def splitSegRuns (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (lowered : List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry × Bool))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String (List EvalSegRun) :=
  splitSegRunsGo I raBytes exits nX chunkSize maxBound maxDirs pruneExt excludeNames
    0 ext0 0 ext0 [] [] [] lowered

/-- Evaluate a subsystem's `TFlatFn` list with precomputed oracle `hints` and `ext0`, optionally
splitting around excluded heavy function names while threading their stack bounds accurately. -/
@[nospecialize] def evalSegCertRuns (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool)
    (excludeNames : List Sym) (fs : List TFlatFn) (hs : List I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String (List EvalSegRun) := do
  if fs.length != hs.length then
    throw ("seg_cert!: fn/hints length mismatch (" ++ toString fs.length ++ " fns vs " ++
      toString hs.length ++ " hints)")
  let paired := mapList (fun (f, h) => (f, .ok h, excludeNames.contains f.name)) (fs.zip hs)
  let lowered ← evalLoweredFlatAux I lt paired
  splitSegRuns I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt excludeNames lowered

/-- Curried oracle-hint evaluator for `seg_cert!` over decoded `List TFlatFn`. -/
@[nospecialize] def makeSegCertEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hs : List I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  fun fs =>
    evalSegCertRuns I lt raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
      excludeNames fs hs

/-- Curried live-hint evaluator (`hints := live`) for `seg_cert!` / `linked_seg_cert!` over
decoded `List TFlatFn`, attaching the synthesized `hintsLit?` for optional staged emission. -/
@[nospecialize] private def makeSegCertLiveEvaluatorCore (emitCross : Bool) (I : Isa)
    (lt : LegalTarget) (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun fs => do
  let lowered ← evalLoweredFlatAux I lt
    (mapList (fun f => (f, .error hintsOf, excludeNames.contains f.name)) fs) emitCross
  let runs ← splitSegRuns I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
    excludeNames lowered
  let hintsLit := Lean.toExpr (mapList (·.2.1) lowered)
  pure <| List.casesOn runs [] fun r rs => { r with hintsLit? := some hintsLit } :: rs

@[nospecialize] def makeSegCertLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  makeSegCertLiveEvaluatorCore false I lt raBytes ext0 exits nX chunkSize maxBound maxDirs
    pruneExt excludeNames hintsOf

@[nospecialize] def makeLinkedCertLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  makeSegCertLiveEvaluatorCore true I lt raBytes ext0 exits nX chunkSize maxBound maxDirs
    pruneExt excludeNames hintsOf

/-- Reify a list of PHOAS `Fn`s into `Type 0` `TFlatFn`s for auto-materialization. -/
def evalReifyFns (fs : List Fn) : List TFlatFn :=
  mapList (fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩) fs

/-- PHOAS fallback live-hint evaluator (`hints := live`) for `seg_cert!` / `linked_seg_cert!`. -/
@[nospecialize] private def evalSegCertPhoasLiveCore (emitCross : Bool) (I : Isa)
    (lt : LegalTarget) (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun _ => do
  let tfs := evalReifyFns fs
  let wfOk := tfs.all TFlatFn.wfCheck
  let lowered ← if wfOk then
    evalLoweredFlatAux I lt
      (mapList (fun f => (f, .error hintsOf, excludeNames.contains f.name)) tfs) emitCross
  else
    evalLoweredPhoasAux I lt
      (mapList (fun f => (f, .error hintsOf, excludeNames.contains f.name)) fs)
  let runs ← splitSegRuns I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
    excludeNames lowered
  let hintsLit := Lean.toExpr (mapList (·.2.1) lowered)
  let autoFlats? := if wfOk then some tfs else none
  pure <| List.casesOn runs [] fun r rs => { r with hintsLit? := some hintsLit, autoFlats? } :: rs

@[nospecialize] def evalSegCertPhoasLive (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  evalSegCertPhoasLiveCore false I lt raBytes ext0 exits nX chunkSize maxBound maxDirs
    pruneExt excludeNames hintsOf fs

@[nospecialize] def evalLinkedCertPhoasLive (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  evalSegCertPhoasLiveCore true I lt raBytes ext0 exits nX chunkSize maxBound maxDirs
    pruneExt excludeNames hintsOf fs

/-- PHOAS fallback oracle-hint evaluator for `seg_cert!` / `linked_seg_cert!`. -/
@[nospecialize] def evalSegCertPhoasHints (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hs : List I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun _ => do
  if fs.length != hs.length then
    throw ("seg_cert!: fn/hints length mismatch (" ++ toString fs.length ++ " fns vs " ++
      toString hs.length ++ " hints)")
  let tfs := evalReifyFns fs
  let wfOk := tfs.all TFlatFn.wfCheck
  let lowered ← if wfOk then
    evalLoweredFlatAux I lt
      (mapList (fun (f, h) => (f, .ok h, excludeNames.contains f.name)) (tfs.zip hs))
  else
    evalLoweredPhoasAux I lt
      (mapList (fun (f, h) => (f, .ok h, excludeNames.contains f.name)) (fs.zip hs))
  let runs ← splitSegRuns I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
    excludeNames lowered
  let autoFlats? := if wfOk then some tfs else none
  pure <| List.casesOn runs [] fun r rs => { r with autoFlats? } :: rs

/-- Single-function oracle-hint evaluator for `fn_cert!` over a decoded `TFlatFn`. -/
@[nospecialize] def makeFnCertEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (pruneExt : Bool) (h : I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String EvalModuleData :=
  fun fs => do
    let lowered ← evalLoweredFlatAux I lt (mapList (fun f => (f, .ok h, false)) fs)
    let stripped := mapList (fun (nm, hi, c, ext, sig, _) => (nm, hi, c, ext, sig)) lowered
    evalLinkedChunksCore I raBytes ext0 exits nX 1 maxBound 0 pruneExt stripped

/-- Single-function live-hint evaluator (`hints := live`) for unstaged `fn_cert!`. -/
@[nospecialize] def makeFnCertLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (pruneExt : Bool) (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String EvalModuleData := fun fs => do
  let lowered ← evalLoweredFlatAux I lt (mapList (fun f => (f, .error hintsOf, false)) fs)
  let stripped := mapList (fun (nm, hi, c, ext, sig, _) => (nm, hi, c, ext, sig)) lowered
  evalLinkedChunksCore I raBytes ext0 exits nX 1 maxBound 0 pruneExt stripped

/-- Single-function live-hint evaluator (`hints := live`) for staged `fn_cert!`. -/
@[nospecialize] def makeFnCertStagedLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (pruneExt : Bool) (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (layoutRunner? : Option (List I.Directive → Option EvalLayoutStageData) := none) :
    List TFlatFn → Except String EvalStagedFnData := fun fs => do
  match fs with
  | [f] =>
    if !f.wfCheck then throw (f.name ++ ": flat wfCheck failed")
    let mf := midStageFlat lt (earlyOptFlat f)
    let h := hintsOf mf.toFn
    makeStagedFnEvaluator I lt raBytes ext0 exits nX maxBound pruneExt [h] layoutRunner? [f]
  | _ => throw ("staged fn cert: expected singleton TFlatFn list, got " ++ toString fs.length)

private def tryPeelListElemsGo :
    Nat → Lean.Expr → Array Lean.Expr → MetaM (Option (Array Lean.Expr))
  | 0, _, _ => pure none
  | fuel + 1, cur, out => do
    let w ← whnf cur
    if w.isAppOfArity ``List.nil 1 then pure (some out)
    else if w.isAppOfArity ``List.cons 3 then
      let args := w.getAppArgs
      tryPeelListElemsGo fuel args[2]! (out.push args[1]!)
    else pure none

/-- Peel a concrete `List` expression into element `Lean.Expr`s using `whnf` (returns `none`
if the tail is not a concrete `List.cons`/`List.nil` spine). -/
private def tryPeelListElems (listE : Lean.Expr) : MetaM (Option (Array Lean.Expr)) :=
  tryPeelListElemsGo 1000000 listE #[]

private def mkListMemAtProofGo (u : Level) (elemTy : Lean.Expr)
    (elems : Array Lean.Expr) (idx : Nat) : Nat → Nat → Lean.Expr
  | 0, i =>
    let tailE := mkExprList u elemTy (elems.extract (i + 1) elems.size).toList
    mkApp3 (Lean.mkConst ``List.mem_cons_self [u]) elemTy elems[i]! tailE
  | rem + 1, i =>
    let tailE := mkExprList u elemTy (elems.extract (i + 1) elems.size).toList
    mkApp5 (Lean.mkConst ``List.mem_cons_of_mem [u]) elemTy elems[i]! elems[idx]! tailE
      (mkListMemAtProofGo u elemTy elems idx rem (i + 1))

/-- Build a proof of `elem ∈ [a0, a1, ..., a_{n-1}]` at index `idx` in `O(idx)` without unfolding
elements. -/
private def mkListMemAtProof (u : Level) (elemTy : Lean.Expr)
    (elems : Array Lean.Expr) (idx : Nat) : Lean.Expr :=
  mkListMemAtProofGo u elemTy elems idx idx 0

/-- Evaluate `inlineFnsPlan` and reify each post-inline function body to `TFlatFn`. -/
def evalInlSegData (plan : InlPlan) (deps src : List Fn) : List TFlatFn :=
  mapList (fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩) (inlineFnsPlan plan deps src)

/-- Curried `inline_seg!` evaluator over decoded `TFlatFn` lists. -/
def evalInlSegFlat (plan : InlPlan) (depsFns srcFns : List TFlatFn) : List TFlatFn :=
  evalInlSegData plan (mapList TFlatFn.toFn depsFns) (mapList TFlatFn.toFn srcFns)

/-! ## 2. `inline_seg!` Command Elaborator -/

private structure InlSegOptions where
  planT? : Option Term := none
  depsT? : Option Term := none
  exportsT? : Option Term := none
  compileT? : Option Term := none
  deriving Inhabited

private def parseInlSegOptions (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term) :
    CommandElabM InlSegOptions :=
  parseKvOptions "inline_seg!" "plan, deps, exports, compile" {}
    (fun opts k v => pure <| match k with
      | `plan => some { opts with planT? := some v }
      | `deps => some { opts with depsT? := some v }
      | `exports => some { opts with exportsT? := some v }
      | `compile => some { opts with compileT? := some v }
      | _ => none) optKeys optVals

private def emitInlStepsLoop (segNm : Name) (fnTy planE : Lean.Expr)
    (srcArr fnArr : Array Lean.Expr) :
    Nat → Nat → Lean.Expr → Array Name → Array Lean.Expr →
    CoreM (Array Name × Array Lean.Expr)
  | 0, _, _, stepNms, candsPfx => pure (stepNms, candsPfx)
  | rem + 1, i, candsE, stepNms, candsPfx => do
    let sE := srcArr[i]!
    let fnOutE := fnArr[i]!
    let csE := tApp "selectPlanCands" [planE, candsE, tApp "Fn.name" [sE]]
    let rhsStep := tApp "Fn.renorm" [tApp "Fn.inline" [csE, sE]]
    let stNm := segNm ++ `step ++ Name.mkSimple ("f" ++ toString i)
    addKernelEqThm stNm fnTy fnOutE rhsStep .one
    let nextCands := listCons1 fnTy fnOutE candsE
    emitInlStepsLoop segNm fnTy planE srcArr fnArr rem (i + 1) nextCands
      (stepNms.push stNm) (candsPfx.push nextCands)

private def buildInlEqProofLoop (fnTy planE : Lean.Expr)
    (srcArr fnArr candsPfx : Array Lean.Expr) (stepNms : Array Name) :
    Nat → Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr
  | 0, restProof, _, _ => restProof
  | i + 1, restProof, restSrcE, restOutE =>
    let sE := srcArr[i]!
    let fnOutE := fnArr[i]!
    let pf' := tApp "inlineFnsPlan_cons_eq"
      [planE, candsPfx[i]!, sE, fnOutE, restSrcE, restOutE, Lean.mkConst stepNms[i]!, restProof]
    buildInlEqProofLoop fnTy planE srcArr fnArr candsPfx stepNms i pf'
      (listCons1 fnTy sE restSrcE) (listCons1 fnTy fnOutE restOutE)

private def emitExportMemLoop (segNm fnsNm : Name) (fnTy : Lean.Expr)
    (evalSymName : Lean.Expr → TermElabM Sym)
    (expElems fnArr : Array Lean.Expr) (tfArr : Array TFlatFn) :
    Nat → Nat → Array (Lean.Expr × Lean.Expr) →
    CommandElabM (Array (Lean.Expr × Lean.Expr))
  | 0, _, out => pure out
  | rem + 1, j, out => do
    let eExpr := expElems[j]!
    let eNm ← liftTermElabM do
      match ← decodeFlatSliceExpr (mkExprList 1 fnTy [eExpr]) with
      | some ([tf], _, _) => pure tf.name
      | _ => evalSymName eExpr
    let some idx := tfArr.findIdx? (fun tf => tf.name == eNm)
      | failCmd ("inline_seg!: exported fn '" ++ eNm ++ "' not found in segment '" ++
          toString segNm ++ "'")
    let eqNm := segNm ++ `exp_eq ++ Name.mkSimple ("e" ++ toString j)
    liftCoreM <| addKernelEqThm eqNm fnTy eExpr fnArr[idx]! .one
    let memAt := mkListMemAtProof 1 fnTy fnArr idx
    let memPf := tAppL "InlSeg.mem_of_eq_mem" [1]
      [fnTy, eExpr, fnArr[idx]!, Lean.mkConst fnsNm, Lean.mkConst eqNm, memAt]
    emitExportMemLoop segNm fnsNm fnTy evalSymName expElems fnArr tfArr rem (j + 1)
      (out.push (eExpr, memPf))

private def buildExportsSubLoop (fnTy predE : Lean.Expr)
    (expProofs : Array (Lean.Expr × Lean.Expr)) :
    Nat → Lean.Expr → Lean.Expr → Lean.Expr
  | 0, subPf, _ => subPf
  | j + 1, subPf, tailE =>
    let (eExpr, memPf) := expProofs[j]!
    let pf' := tAppL "InlSeg.forall_mem_cons" [1] [fnTy, predE, eExpr, tailE, memPf, subPf]
    buildExportsSubLoop fnTy predE expProofs j pf' (listCons1 fnTy eExpr tailE)

/-- `inline_seg! segId srcFnsExpr [(plan := ...)] [(deps := ...)] [(exports := ...)]
[(compile := ...)]` materializes a subsystem's plan-inlined functions as `TFlatFn` literals,
proves per-function `rfl` step theorems (no cascading reduction), emits `segId.seg : InlSeg`,
and optionally verifies `segId.exports_sub : ∀ e ∈ exportsExpr, e ∈ segId.fns`. -/
scoped syntax "inline_seg! " ident term:arg ("(" ident " := " term ")")* : command

elab_rules : command
  | `(inline_seg! $segId $srcFnsT $[($optKeys := $optVals)]*) => do
    let ns ← getCurrNamespace
    let segNm := ns ++ segId.getId
    let opts ← parseInlSegOptions optKeys optVals
    let tys := mkCertTypes
    let flatTy := tc "TFlatFn"
    let listFlatTy := listTy0 flatTy
    let inlPlanTy := tc "InlPlan"
    let (srcFnsE, planE, depsE, exportsE?, compile, tfs) ← liftTermElabM do
      let srcFnsE ← Term.elabTerm srcFnsT (some tys.listFnTy)
      let planE ← elabOptTerm opts.planT? inlPlanTy
        (listNil0 (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy (listTy0 tys.symTy)))
      let depsE ← elabOptTerm opts.depsT? tys.listFnTy (listNil1 tys.fnTy)
      let exportsE? ← Option.casesOn opts.exportsT? (pure none) fun t =>
        some <$> Term.elabTerm t (some tys.listFnTy)
      let compile ← evalBoolOpt opts.compileT? false
      Term.synthesizeSyntheticMVarsNoPostponing
      let srcFnsE ← instantiateMVars srcFnsE
      let planE ← instantiateMVars planE
      let depsE ← instantiateMVars depsE
      let exportsE? ← exportsE?.mapM instantiateMVars
      let planVal ← unsafe evalExpr InlPlan inlPlanTy planE
      let srcDec? ← decodeFlatSliceExpr srcFnsE
      let depsDec? ← decodeFlatSliceExpr depsE
      let tfs ← match srcDec?, depsDec? with
        | some (srcFlats, _, _), some (depsFlats, _, _) =>
          pure (evalInlSegFlat planVal depsFlats srcFlats)
        | _, _ =>
          let callE := tApp "evalInlSegData" [planE, depsE, srcFnsE]
          unsafe evalExpr (List TFlatFn) listFlatTy callE
      return (srcFnsE, planE, depsE, exportsE?, compile, tfs)
    let (flatConsts, fnConsts) ← liftCoreM <| emitMatFnDefs segNm tfs compile
    let flatFnsNm := segNm ++ `flatFns
    let fnsNm := segNm ++ `fns
    let fnsFlatEqNm := segNm ++ `fns_flat_eq
    let inlEqNm := segNm ++ `inl_eq
    liftCoreM do
      addCertDef flatFnsNm listFlatTy (mkListLit .zero flatTy flatConsts) compile
      addCertDef fnsNm tys.listFnTy (mkListLit .one tys.fnTy fnConsts) compile
      addKernelEqThm fnsFlatEqNm tys.listFnTy (Lean.mkConst fnsNm)
        (mapFlatToFnE flatTy tys.fnTy (Lean.mkConst flatFnsNm)) .one
    let rhsFull := tApp "inlineFnsPlan" [planE, depsE, srcFnsE]
    let srcElems? ← liftTermElabM <| tryPeelListElems srcFnsE
    match srcElems? with
    | some srcArr =>
      if srcArr.size != fnConsts.length then
        failCmd ("inline_seg!: peeled srcFns length " ++ toString srcArr.size ++ " != output " ++
          toString fnConsts.length)
      let fnArr := fnConsts.toArray
      let (stepNms, candsPfx) ← liftCoreM <|
        emitInlStepsLoop segNm tys.fnTy planE srcArr fnArr srcArr.size 0 depsE #[] #[depsE]
      let nilFnE := listNil1 tys.fnTy
      let initPf := mkApp2 (Lean.mkConst ``Eq.refl [2]) tys.listFnTy nilFnE
      let restProof := buildInlEqProofLoop tys.fnTy planE srcArr fnArr candsPfx stepNms
        srcArr.size initPf nilFnE nilFnE
      liftCoreM <| addCertThm inlEqNm (eqTy2 tys.listFnTy (Lean.mkConst fnsNm) rhsFull) restProof
    | none =>
      liftCoreM <| addKernelEqThm inlEqNm tys.listFnTy (Lean.mkConst fnsNm) rhsFull .one
    let segDefNm := segNm ++ `seg
    let segVal := tApp "InlSeg.mk"
      [srcFnsE, planE, depsE, Lean.mkConst flatFnsNm, Lean.mkConst fnsNm,
        Lean.mkConst fnsFlatEqNm, Lean.mkConst inlEqNm]
    liftCoreM <| addCertDef segDefNm (tc "InlSeg") segVal compile
    if let some expE := exportsE? then
      let some expElems ← liftTermElabM (tryPeelListElems expE)
        | failCmd "inline_seg!: exports must be a concrete list of exported Fn constants"
      let evalSymName (eExpr : Lean.Expr) : TermElabM Sym := do
            let nmE := tApp "Fn.name" [eExpr]
            unsafe evalExpr Sym tys.symTy nmE
      let expProofs ← emitExportMemLoop segNm fnsNm tys.fnTy evalSymName expElems
        fnConsts.toArray tfs.toArray expElems.size 0 #[]
      let predE := Lean.mkLambda `e .default tys.fnTy
        (mkMemFnE tys.fnTy tys.listFnTy (Lean.mkConst fnsNm) (.bvar 0))
      let subTy := Lean.mkForall `e .default tys.fnTy
        (Lean.mkForall `_ .default
          (mkMemFnE tys.fnTy tys.listFnTy expE (.bvar 0))
          (mkMemFnE tys.fnTy tys.listFnTy (Lean.mkConst fnsNm) (.bvar 1)))
      let initSub := tAppL "InlSeg.forall_mem_nil" [1] [tys.fnTy, predE]
      let subPf := buildExportsSubLoop tys.fnTy predE expProofs expProofs.size initSub
        (listNil1 tys.fnTy)
      liftCoreM <| addCertThm (segNm ++ `exports_sub) subTy subPf

/-! ## 3. `seg_cert!`, `linked_seg_cert!`, & `fn_cert!` Command Elaborators -/

private structure SegCertOptions where
  base : CertOptions := {}
  hintsT? : Option Term := none
  chunkSizeT? : Option Term := none
  excludeT? : Option Term := none
  stagedT? : Option Term := none
  tablesT? : Option Term := none
  tableCleanT? : Option Term := none
  deriving Inhabited

private def parseSegCertOptions (cmd : String)
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term)
    (allowExclude : Bool := true) (allowCompileExt : Bool := false)
    (allowTables : Bool := false) :
    CommandElabM SegCertOptions :=
  let expected :=
    "hints" ++
    (if allowTables then ", tables, tableClean" else "") ++
    ", ext, exits, nX, maxBound, maxDirs, chunkSize, pruneExt" ++
    (if allowExclude then ", exclude" else "") ++
    ", compile" ++
    (if allowCompileExt then ", compileExt" else "") ++
    (if allowTables then "" else ", staged")
  parseKvOptions cmd expected {}
    (fun opts k v => pure <| match k with
      | `hints => some { opts with hintsT? := some v }
      | `chunkSize => some { opts with chunkSizeT? := some v }
      | `exclude => if allowExclude then some { opts with excludeT? := some v } else none
      | `staged => if !allowTables then some { opts with stagedT? := some v } else none
      | `tables => if allowTables then some { opts with tablesT? := some v } else none
      | `tableClean => if allowTables then some { opts with tableCleanT? := some v } else none
      | `maxBound => some { opts with base := { opts.base with maxBT? := some v } }
      | `ext => some { opts with base := { opts.base with extT? := some v } }
      | `exits => some { opts with base := { opts.base with exitsT? := some v } }
      | `nX => some { opts with base := { opts.base with nXT? := some v } }
      | `maxDirs => some { opts with base := { opts.base with maxDirsT? := some v } }
      | `pruneExt => some { opts with base := { opts.base with pruneExtT? := some v } }
      | `compile => some { opts with base := { opts.base with compileT? := some v } }
      | `compileExt =>
        if allowCompileExt then
          some { opts with base := { opts.base with compileExtT? := some v } }
        else none
      | _ => none) optKeys optVals

private def evalOptBoolOpt (opt? : Option Term) : TermElabM (Option Bool) := do
  match opt? with
  | none => pure none
  | some t => some <$> evalBoolOpt (some t) false

private def stagedAutoThreshold : Nat := 120

private def stagedAutoCarryOpThreshold : Nat := 16

private def isCarryMulOp {as rs : List Ty} (op : OpCode as rs) : Bool :=
  let f0 : Bool := false
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  let f3 {α β γ : Type} : α → β → γ → Bool := fun _ _ _ => false
  let f4p {α β γ : Type} {P : α → β → γ → Prop} : (a : α) → (b : β) → (c : γ) → P a b c → Bool :=
    fun _ _ _ _ => false
  let f3p {α β : Type} {P : α → β → Prop} : (a : α) → (b : β) → P a b → Bool :=
    fun _ _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) op
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1
    f4p f1 f3p f2 f2 f2 f1 (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    f1 f1 f1 f1 f1 f1 f1 f1 f2 f2 f3p f2 f1 f2 f2 f0 f0 f0 f2 f1 f2 f3 f3 f2 f2
    f1 f1 f1 f1 f1 f1 f1 f1 f4p f2 f2 f2 f2 f2 f2 f1 f1

mutual
private def tflatCarryMulOps {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun op k => (if isCarryMulOp op.code then 1 else 0) + tflatCarryMulOps k)
    (fun _ k => tflatCarryMulOps k) (fun _ k => tflatCarryMulOps k)
    (fun _ _ k => tflatCarryMulOps k) (fun _ _ k => tflatCarryMulOps k)
    (fun _ _ _ _ k _ => tflatCarryMulOps k) (fun _ _ _ _ _ k => tflatCarryMulOps k)
    (fun _ _ _ _ k => tflatCarryMulOps k)
    (fun _ _ _ body k => tflatCarryMulOps body + tflatCarryMulOps k)
    (fun _ t e => tflatCarryMulOps t + tflatCarryMulOps e)
    (fun _ _ => 0) (fun _ => 0) (fun _ _ _ => 0) 0
    (fun bodies k => tblocksCarryMulOps bodies + tflatCarryMulOps k)
termination_by structural tf

private def tblocksCarryMulOps {rs : List Ty} {sig : List (List Ty)}
    (bs : TBlocks rs sig) : Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) bs 0 fun b rest =>
    tflatCarryMulOps b + tblocksCarryMulOps rest
termination_by structural bs
end

private def needsAutoStaged (f : TFlatFn) : Bool :=
  tflatSize f.body >= stagedAutoThreshold ||
    tflatCarryMulOps f.body >= stagedAutoCarryOpThreshold

private structure StagedRunCtx where
  flatExprs : Array Lean.Expr
  flatFns : Array TFlatFn
  stagedOpt : Option Bool
  szThresh : Nat := stagedAutoThreshold
  runner : Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData

private def makeElabStagedRunner (b : CertBaseEnv) (hintsE : Lean.Expr) :
    TermElabM (Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData) := do
  let tys := mkCertTypes
  let flatTy := tc "TFlatFn"
  let outTy := excStrTy (tc "EvalStagedPassData")
  let runnerTy := Lean.mkForall `_ .default tys.natTy
    (Lean.mkForall `_ .default tys.listExtTy (Lean.mkForall `_ .default flatTy outTy))
  let layoutRunnerE ← mkLayoutRunnerExpr b
  let callE ← instantiateMVars (tApp "makeStagedPassRunner"
    [b.isaE, b.ltE, b.raE, b.exitsE, b.nXE, b.maxBE, hintsE,
      b.toExprHintsInst, b.toExprDirInst, layoutRunnerE])
  unsafe evalExpr
    (Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData) runnerTy callE

private def runStagedFnEval (cmd : String) (b : CertBaseEnv) (pruneExt : Bool)
    (hintsE : Lean.Expr) (flatFns : List TFlatFn) (isLive : Bool := false) :
    TermElabM EvalStagedFnData := do
  let listFlatTy := listTy0 (tc "TFlatFn")
  let pruneExtE := Lean.mkConst (if pruneExt then ``Bool.true else ``Bool.false)
  let runnerTy := Lean.mkForall `_ .default listFlatTy (excStrTy (tc "EvalStagedFnData"))
  let evalNm := if isLive then "makeFnCertStagedLiveEvaluator" else "makeStagedFnEvaluator"
  let layoutRunnerE ← mkLayoutRunnerExpr b
  let callE ← instantiateMVars (tApp evalNm
    [b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, b.maxBE, pruneExtE, hintsE,
      b.toExprHintsInst, b.toExprDirInst, layoutRunnerE])
  let runner ← unsafe evalExpr (List TFlatFn → Except String EvalStagedFnData) runnerTy callE
  match runner flatFns with
  | .error e => failTerm (cmd ++ ": " ++ e)
  | .ok sd => return sd

private def chunkNeedsAutoStagedGo (szThresh : Nat) (flatFns : Array TFlatFn) (base : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, szSum, carrySum => szSum >= szThresh || carrySum >= stagedAutoCarryOpThreshold
  | rem + 1, j, szSum, carrySum =>
    let idx := base + j
    if h : idx < flatFns.size then
      let f := flatFns[idx]
      let sz' := szSum + tflatSize f.body
      let cy' := carrySum + tflatCarryMulOps f.body
      if sz' >= szThresh || cy' >= stagedAutoCarryOpThreshold then true
      else chunkNeedsAutoStagedGo szThresh flatFns base rem (j + 1) sz' cy'
    else chunkNeedsAutoStagedGo szThresh flatFns base rem (j + 1) szSum carrySum

private def chunkNeedsAutoStaged (szThresh : Nat) (flatFns : Array TFlatFn) (runStartIdx : Nat)
    (ch : EvalChunkData) : Bool :=
  chunkNeedsAutoStagedGo szThresh flatFns (runStartIdx + ch.startIdx) ch.fnCount 0 0 0

private def shouldStageChunk (ctx : StagedRunCtx) (runStartIdx : Nat)
    (ch : EvalChunkData) : Bool :=
  if ch.fnCount == 0 then false
  else Option.casesOn ctx.stagedOpt
    (chunkNeedsAutoStaged ctx.szThresh ctx.flatFns runStartIdx ch) id

private def privatizeCmFlat (ac : AcycChunkNames) : CoreM AcycChunkNames := do
  let env ← getEnv
  if env.isExporting then
    return { ac with cmFlatNm? := ac.cmFlatNm?.map fun nm =>
      if Lean.isPrivateName nm then nm else Lean.mkPrivateName env nm }
  else
    return ac

private def emitAutoFlatBridgesLoop (auxRoot : Name) (fnTy : Lean.Expr)
    (fnEs flatArr : Array Lean.Expr) : Nat → Nat → Array Name → CoreM (Array Name)
  | 0, _, out => pure out
  | rem + 1, i, out => do
    let brNm := Lean.mkPrivateName (← getEnv)
      (auxRoot ++ `autoFlat ++ `bridge ++ Name.mkSimple ("f" ++ toString i))
    addKernelEqThm brNm fnTy fnEs[i]! (tApp "TFlatFn.toFn" [flatArr[i]!]) .one
    emitAutoFlatBridgesLoop auxRoot fnTy fnEs flatArr rem (i + 1) (out.push brNm)

private def buildConsEqLoop (fnTy listFnTy consFnE consArrowTy : Lean.Expr)
    (fnEs flatArr : Array Lean.Expr) (bridgeNms : Array Name) :
    Nat → Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr
  | 0, consPf, _, _ => consPf
  | i + 1, consPf, restLhs, restRhs =>
    let l2 := Level.succ (.succ .zero)
    let fnLhs := fnEs[i]!
    let fnRhs := tApp "TFlatFn.toFn" [flatArr[i]!]
    let hCons := mkApp6 (Lean.mkConst ``congrArg [l2, l2])
      fnTy consArrowTy fnLhs fnRhs consFnE (Lean.mkConst bridgeNms[i]!)
    let pf' := mkAppN (Lean.mkConst ``congr [l2, l2])
      #[listFnTy, listFnTy, mkApp consFnE fnLhs, mkApp consFnE fnRhs,
        restLhs, restRhs, hCons, consPf]
    buildConsEqLoop fnTy listFnTy consFnE consArrowTy fnEs flatArr bridgeNms i pf'
      (mkApp2 consFnE fnLhs restLhs) (mkApp2 consFnE fnRhs restRhs)

/-- Auto-materialize a raw PHOAS `List Fn` expression into private `compile := false` `TFlatFn`
definitions with isolated per-function `rfl` bridges assembled via `List.cons` congruence,
returning `(flatFns, flatListExpr, flatFnsConstExpr, fnsFlatEqNm)`. -/
private def tryAutoMaterializePhoas (cmd : String) (auxRoot : Name)
    (fnsE : Lean.Expr) (tfs : List TFlatFn) (stagedOpt : Option Bool) :
    TermElabM (Option (List TFlatFn × Lean.Expr × Lean.Expr × Name)) := do
  let tys := mkCertTypes
  let flatTy := tc "TFlatFn"
  let listFlatTy := listTy0 flatTy
  let fnEs? ← match ← resolveFnListExpr fnsE with
    | some arr => pure (some arr)
    | none => tryPeelListElems fnsE
  let some fnEs := fnEs?
    | if stagedOpt == some true then
        failTerm (cmd ++ ": (staged := true) requires a concrete or materialized TFlatFn/Fn list")
      return none
  if tfs.length != fnEs.size || !tfs.all TFlatFn.wfCheck then
    if stagedOpt == some true then
      failTerm (cmd ++ ": auto-materialized TFlatFn count/wfCheck mismatch (" ++
        toString tfs.length ++ " vs " ++ toString fnEs.size ++ ")")
    return none
  let savedEnv ← getEnv
  try
    let (flatConsts, _) ← emitMatFnDefs (auxRoot ++ `autoFlat) tfs false (priv := true)
    let flatArr := flatConsts.toArray
    let bridgeNms ← emitAutoFlatBridgesLoop auxRoot tys.fnTy fnEs flatArr
      fnEs.size 0 (Array.mkEmpty fnEs.size)
    let l2 := Level.succ (.succ .zero)
    let listFnTy := tys.listFnTy
    let consFnE := mkApp (Lean.mkConst ``List.cons [.one]) tys.fnTy
    let consArrowTy := Lean.mkForall `_ .default listFnTy listFnTy
    let nilFnE := listNil1 tys.fnTy
    let initPf := mkApp2 (Lean.mkConst ``Eq.refl [l2]) listFnTy nilFnE
    let consPf := buildConsEqLoop tys.fnTy listFnTy consFnE consArrowTy fnEs flatArr bridgeNms
      fnEs.size initPf nilFnE nilFnE
    let flatListE := mkExprList .zero flatTy flatConsts
    let env ← getEnv
    let flatFnsNm := Lean.mkPrivateName env (auxRoot ++ `flatFns)
    let fnsFlatEqNm := Lean.mkPrivateName env (auxRoot ++ `fns_flat_eq)
    let flatFnsConstE := Lean.mkConst flatFnsNm
    let rhsE := mapFlatToFnE flatTy tys.fnTy flatFnsConstE
    addPrivCertDef flatFnsNm listFlatTy flatListE
    addCertThm fnsFlatEqNm (eqTy2 listFnTy fnsE rhsE) consPf
    return some (tfs, flatListE, flatFnsConstE, fnsFlatEqNm)
  catch e =>
    restoreCoreEnv savedEnv
    if stagedOpt == some true then
      throw (Exception.error (← getRef)
        (MessageData.ofFormat (cmd ++ ": PHOAS auto-materialization failed: ") ++ e.toMessageData))
    return none

private def emitChunkDefsLoop (auxNs : Name) (b : CertBaseEnv) (runFnsE : Lean.Expr)
    (flatBaseE? : Option Lean.Expr) (privFlat : Bool) :
    Nat → List EvalChunkData → Array AcycChunkNames → CommandElabM (Array AcycChunkNames)
  | _, [], out => pure out
  | ci, ch :: chs, out => do
    let ac ← emitAcycChunkDefs auxNs ("c" ++ toString ci) b.compileCert runFnsE
      b.listHintsTy b.listDirTy ch flatBaseE? privFlat
    emitChunkDefsLoop auxNs b runFnsE flatBaseE? privFlat (ci + 1) chs
      (out.push (← liftCoreM <| privatizeCmFlat ac))

private def emitRunChunkThmsLoop (auxNs : Name) (b : CertBaseEnv) (runFnsE : Lean.Expr)
    (flatCtx? : Option (Lean.Expr × Name))
    (thmFlatCtx? : Option (Lean.Expr × Lean.Expr × Name))
    (run : EvalSegRun) (stagedCtx? : Option StagedRunCtx)
    (chunkNames : Array AcycChunkNames) (chunksArr : Array EvalChunkData) :
    Nat → Nat → CommandElabM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    let ac := chunkNames[i]!
    let ch := chunksArr[i]!
    let stageThis := Option.casesOn stagedCtx? false fun ctx =>
      shouldStageChunk ctx run.startIdx ch
    match stagedCtx?, stageThis with
    | some ctx, true =>
      let some (flatBaseE, fnsFlatEqNm) := flatCtx?
        | failCmd "seg_cert!: staged chunk emission requires TFlatFn context"
      let fnIdx0 := run.startIdx + ac.startIdx
      let chunkFlatEs := ctx.flatExprs.extract fnIdx0 (fnIdx0 + ac.fnCount)
      let chunkFlats := ctx.flatFns.extract fnIdx0 (fnIdx0 + ac.fnCount)
      let chunkExt := run.chunkExts[i]!
      liftCoreM <| emitStagedChunkThms (auxNs ++ Name.mkSimple ("c" ++ toString i)) b ac
        runFnsE flatBaseE fnsFlatEqNm chunkFlatEs chunkFlats fnIdx0 chunkExt ctx.runner
    | _, _ =>
      liftCoreM <| emitAcycChunkThms b ac thmFlatCtx?
    emitRunChunkThmsLoop auxNs b runFnsE flatCtx? thmFlatCtx? run stagedCtx?
      chunkNames chunksArr rem (i + 1)

private def emitTablesThmsLoop (b : CertBaseEnv) (tablesE : Lean.Expr)
    (thmFlatCtx? : Option (Lean.Expr × Lean.Expr × Name))
    (chunkNames : Array AcycChunkNames) : Nat → Nat → CoreM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    emitAcycChunkTablesThms b tablesE chunkNames[i]! thmFlatCtx?
    emitTablesThmsLoop b tablesE thmFlatCtx? chunkNames rem (i + 1)

private def emitChunkEntriesLoop (b : CertBaseEnv) (tablesE? : Option Lean.Expr)
    (chunkNames : Array AcycChunkNames) :
    Nat → Nat → List Lean.Expr → CoreM (List Lean.Expr)
  | 0, _, acc => pure acc.reverse
  | rem + 1, i, acc => do
    let e ← Option.casesOn tablesE?
      (emitAcycCompiledChunk b chunkNames[i]!)
      (fun tE => emitAcycCompiledChunkTables b tE chunkNames[i]!)
    emitChunkEntriesLoop b tablesE? chunkNames rem (i + 1) (e :: acc)

private def buildSliceMaxProofLoop (fnTy runFnsE chunkTy maxBE : Lean.Expr)
    (consMaxPrefix : List Lean.Expr) (consMaxNm : String)
    (chunkNames : Array AcycChunkNames) (chunkEntries : Array Lean.Expr) :
    Nat → Bool → Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr → (Lean.Expr × Lean.Expr)
  | 0, _, fnsEqProof, _, maxBProof, _ => (fnsEqProof, maxBProof)
  | i + 1, isLast, fnsEqProof, restFnsE, maxBProof, restChunksE =>
    let ac := chunkNames[i]!
    let chunkVal := chunkEntries[i]!
    let fnsPf' := if isLast then
      tAppL "slice_last_eq" [1] [fnTy, runFnsE, mkNatLit ac.startIdx]
    else tAppL "slice_cons_eq" [1]
      [fnTy, runFnsE, restFnsE, mkNatLit ac.startIdx, mkNatLit ac.fnCount, fnsEqProof]
    let maxPf' := tApp consMaxNm
      (consMaxPrefix ++
        [chunkVal, restChunksE, mkApp (Lean.mkConst ``Nat.le_refl) maxBE, maxBProof])
    buildSliceMaxProofLoop fnTy runFnsE chunkTy maxBE consMaxPrefix consMaxNm
      chunkNames chunkEntries i false fnsPf'
      (listApp1 fnTy (Lean.mkConst ac.fnsNm) restFnsE) maxPf'
      (listCons1 chunkTy chunkVal restChunksE)

private def emitSegChunksFromRunCore (auxNs : Name) (b : CertBaseEnv)
    (runFnsE : Lean.Expr) (flatCtx? : Option (Lean.Expr × Name))
    (run : EvalSegRun) (stagedCtx? : Option StagedRunCtx := none)
    (privFlat : Bool := false) :
    CommandElabM (Name × Name × Name) := do
  let tys := mkCertTypes
  let flatBaseE? := flatCtx?.map Prod.fst
  let thmFlatCtx? := flatCtx?.map fun (flatBaseE, fnsFlatEqNm) =>
    (runFnsE, flatBaseE, fnsFlatEqNm)
  let chunkNames ← emitChunkDefsLoop auxNs b runFnsE flatBaseE? privFlat 0 run.data.chunks #[]
  emitRunChunkThmsLoop auxNs b runFnsE flatCtx? thmFlatCtx? run stagedCtx?
    chunkNames run.data.chunks.toArray chunkNames.size 0
  let chunkEntries ← liftCoreM <| emitChunkEntriesLoop b none chunkNames chunkNames.size 0 []
  let hdr := [b.targE, b.ltE, b.exitsE, b.nXE]
  let chunkTy := tApp "CompiledChunk" hdr
  let chunksNm := auxNs ++ `chunks
  liftCoreM <| addCertDef chunksNm (listTy1 chunkTy) (mkExprList 1 chunkTy chunkEntries)
    b.compileCert
  let fnsEqNm := auxNs ++ `fns_eq
  let maxBLeNm := auxNs ++ `maxBound_le
  let chunksFnsE := tApp "chunksFns" (hdr ++ [Lean.mkConst chunksNm])
  let hdrB := hdr ++ [b.maxBE]
  let (fnsEqProof, maxBProof) := buildSliceMaxProofLoop tys.fnTy runFnsE chunkTy b.maxBE
    hdrB "chunksMaxBound_cons" chunkNames chunkEntries.toArray chunkNames.size true default
    (listNil1 tys.fnTy) (tApp "chunksMaxBound_nil" hdrB) (listNil1 chunkTy)
  liftCoreM do
    addCertThm fnsEqNm (eqTy2 tys.listFnTy runFnsE chunksFnsE) fnsEqProof
    addCertThm maxBLeNm (natLeProp (tApp "chunksMaxBound" (hdr ++ [Lean.mkConst chunksNm])) b.maxBE)
      maxBProof
  return (chunksNm, fnsEqNm, maxBLeNm)

private def emitSegChunksFromRun (segNm auxNs : Name) (b : CertBaseEnv)
    (runFnsE : Lean.Expr) (flatCtx? : Option (Lean.Expr × Name))
    (run : EvalSegRun) (stagedCtx? : Option StagedRunCtx := none)
    (privFlat : Bool := false) : CommandElabM Unit := do
  let (chunksNm, fnsEqNm, maxBLeNm) ←
    emitSegChunksFromRunCore auxNs b runFnsE flatCtx? run stagedCtx? privFlat
  liftCoreM do
    let hdrB := [b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]
    let segVal := tApp "SegChunks.mk"
      (hdrB ++ [runFnsE, Lean.mkConst chunksNm, Lean.mkConst fnsEqNm, Lean.mkConst maxBLeNm])
    addCertDef segNm (tApp "SegChunks" hdrB) segVal b.compileCert

private def evalLoweredFlatTablesAux (I : Isa) (lt : LegalTarget)
    (items : List (TFlatFn × Except (Fn → I.Hints) I.Hints)) :
    Except String
      (List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry)) :=
  let tasks := mapList (fun (f, hSrc) => Task.spawn fun () =>
    if !f.wfCheck then .error (f.name ++ ": flat wfCheck failed")
    else
      let ef := earlyOptFlat f
      if !ef.supportsSourceTables lt then .error (f.name ++ ": unsupported source op for target")
      else
        let (h, mf) := match hSrc with
          | .ok h => (h, midStageFlatWithTables lt h.crossData ef)
          | .error hintsOf =>
            let mf := midStageFlatTables lt ef
            (hintsOf mf.toFn, mf)
        let ext := TFlat.ext mf.body; let ftbls := TFlat.tables mf.body
        match Rega.lowerFlatFnTables I h ext mf ftbls with
        | .ok c => .ok (f.name, h, I.postPair c, ext, ftbls, mf.sig)
        | .error e => .error (f.name ++ ": " ++ e)) items
  collectTasks tasks

private def evalLoweredPhoasTablesAux (I : Isa) (lt : LegalTarget)
    (items : List (Fn × Except (Fn → I.Hints) I.Hints)) :
    Except String
      (List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry)) :=
  let tasks := mapList (fun (f, hSrc) => Task.spawn fun () =>
    let ef0 := f.earlyOpt
    let ef : Fn := ⟨ef0.name, ef0.as, ef0.rs, denoteFunc (reifyFunc ef0.body)⟩
    if !ef.body.supportsSourceTables lt then .error (f.name ++ ": unsupported source op for target")
    else
      let (h, mf) := match hSrc with
        | .ok h => (h, Fn.midFromEarlyWithTables lt h.crossData ef)
        | .error hintsOf =>
          let mf := Fn.midFromEarlyTables lt ef
          (hintsOf mf, mf)
      let ext := mf.ext; let ftbls := mf.tables
      match Rega.lowerFn I h ext mf ftbls with
      | .ok c => .ok (f.name, h, I.postPair c, ext, ftbls, mf.sig)
      | .error e => .error (f.name ++ ": " ++ e)) items
  collectTasks tasks

private def wrapTablesRun (fnCount : Nat) (md : EvalModuleData) : List EvalSegRun :=
  [{ startIdx := 0, fnCount, isLastFull := true, data := md, chunkExts := #[] }]

@[nospecialize] def makeLinkedTablesFlatEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (tablesOpt : Option (List CallTable))
    (hs : List I.Hints) [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun fs => do
  if fs.length != hs.length then
    throw ("linked_seg_cert_tables!: fn/hints length mismatch (" ++ toString fs.length ++ " vs " ++
      toString hs.length ++ ")")
  let lowered ← evalLoweredFlatTablesAux I lt (mapList (fun (f, h) => (f, .ok h)) (fs.zip hs))
  wrapTablesRun fs.length <$>
    evalLinkedChunksTablesCore I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
      tablesOpt lowered

@[nospecialize] def makeLinkedTablesFlatLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (tablesOpt : Option (List CallTable))
    (hintsOf : Fn → I.Hints) [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun fs => do
  let lowered ← evalLoweredFlatTablesAux I lt (mapList (fun f => (f, .error hintsOf)) fs)
  wrapTablesRun fs.length <$>
    evalLinkedChunksTablesCore I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
      tablesOpt lowered

@[nospecialize] def evalLinkedTablesPhoasLive (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (tablesOpt : Option (List CallTable))
    (hintsOf : Fn → I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun _ => do
  let lowered ← evalLoweredPhoasTablesAux I lt (mapList (fun f => (f, .error hintsOf)) fs)
  wrapTablesRun fs.length <$>
    evalLinkedChunksTablesCore I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
      tablesOpt lowered

@[nospecialize] def evalLinkedTablesPhoasHints (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (tablesOpt : Option (List CallTable))
    (hs : List I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun _ => do
  if fs.length != hs.length then
    throw ("linked_seg_cert_tables!: fn/hints length mismatch (" ++ toString fs.length ++ " vs " ++
      toString hs.length ++ ")")
  let lowered ← evalLoweredPhoasTablesAux I lt (mapList (fun (f, h) => (f, .ok h)) (fs.zip hs))
  wrapTablesRun fs.length <$>
    evalLinkedChunksTablesCore I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
      tablesOpt lowered

private def emitLinkedTablesChunks (auxNs : Name) (b : CertBaseEnv) (tablesE : Lean.Expr)
    (runFnsE : Lean.Expr) (flatCtx? : Option (Lean.Expr × Name)) (md : EvalModuleData) :
    CommandElabM (Name × Name × Name) := do
  let tys := mkCertTypes
  let flatBaseE? := flatCtx?.map Prod.fst
  let thmFlatCtx? := flatCtx?.map fun (flatBaseE, fnsFlatEqNm) =>
    (runFnsE, flatBaseE, fnsFlatEqNm)
  let chunkNames ← emitChunkDefsLoop auxNs b runFnsE flatBaseE? false 0 md.chunks #[]
  liftCoreM <| emitTablesThmsLoop b tablesE thmFlatCtx? chunkNames chunkNames.size 0
  let chunkEntries ← liftCoreM <|
    emitChunkEntriesLoop b (some tablesE) chunkNames chunkNames.size 0 []
  let hdr := [b.targE, b.ltE, tablesE, b.exitsE, b.nXE]
  let chunkTy := tApp "CompiledChunkTables" hdr
  let chunksNm := auxNs ++ `chunks
  liftCoreM <| addCertDef chunksNm (listTy1 chunkTy) (mkExprList 1 chunkTy chunkEntries)
    b.compileCert
  let fnsEqNm := auxNs ++ `fns_eq; let maxBLeNm := auxNs ++ `maxBound_le
  let chunksFnsE := tApp "chunksFnsTables" (hdr ++ [Lean.mkConst chunksNm])
  let hdrB := hdr ++ [b.maxBE]
  let (fnsEqProof, maxBProof) := buildSliceMaxProofLoop tys.fnTy runFnsE chunkTy b.maxBE
    hdrB "chunksMaxBoundTables_cons" chunkNames chunkEntries.toArray chunkNames.size true default
    (listNil1 tys.fnTy) (tApp "chunksMaxBoundTables_nil" hdrB) (listNil1 chunkTy)
  liftCoreM do
    addCertThm fnsEqNm (eqTy2 tys.listFnTy runFnsE chunksFnsE) fnsEqProof
    addCertThm maxBLeNm
      (natLeProp (tApp "chunksMaxBoundTables" (hdr ++ [Lean.mkConst chunksNm])) b.maxBE) maxBProof
  return (chunksNm, fnsEqNm, maxBLeNm)

private def emitLinkedTablesCert (certNm auxRoot : Name) (b : CertBaseEnv)
    (modE fnsBaseE : Lean.Expr) (flatCtx? : Option (Lean.Expr × Name)) (md : EvalModuleData)
    (userTablesE? tCleanE? : Option Lean.Expr) : CommandElabM Unit := do
  let tys := mkCertTypes
  let listTblTy := listTy0 (tc "CallTable")
  let tables := md.tables
  let tablesLitE := Lean.toExpr tables
  let tablesDefNm := certNm ++ `tables
  liftCoreM <| addCertDef tablesDefNm listTblTy (userTablesE?.getD tablesLitE) b.compileCert
  let tablesE := Option.casesOn userTablesE?
    (if tables.isEmpty then tablesLitE else Lean.mkConst tablesDefNm) id
  let (chunksNm, fnsEqNm, maxBLeNm) ←
    emitLinkedTablesChunks auxRoot b tablesE fnsBaseE flatCtx? md
  let linkCheckNm := auxRoot ++ `link_check
  liftCoreM <| addBoolEq linkCheckNm
    (tApp "checkLinkListTables"
      [b.targE, b.layoutE, b.ltE, tablesE, b.exitsE, b.nXE, b.ext0E, Lean.mkConst chunksNm])
  let suppAllNm := auxRoot ++ `supportsAll
  let (suppAllTy, suppAllVal) ← liftTermElabM do
    let sVal ← mkAppM ``LeanQbe.T.supportsTablesAll_of_eq #[Lean.mkConst fnsEqNm,
      tApp "supportsTablesAll_of_chunks" [b.targE, b.ltE, tablesE, b.exitsE, b.nXE,
        Lean.mkConst chunksNm]]
    return (← instantiateMVars (← inferType sVal), ← instantiateMVars sVal)
  liftCoreM <| addCertThm suppAllNm suppAllTy suppAllVal
  let hdr := [b.targE, b.layoutE, b.ltE, b.clE, modE, tablesE, b.ext0E, b.exitsE, b.nXE, b.maxBE]
  let tailArgs := [Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst fnsEqNm,
    Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
  let certVal ← match tCleanE? with
    | some htclE => pure <| tApp "LinkedCertTables.ofClean" (hdr ++ htclE :: tailArgs)
    | none =>
      if tables.isEmpty && userTablesE?.isNone then
        pure <| tApp "LinkedCertTables.ofNil"
          ([b.targE, b.layoutE, b.ltE, b.clE, modE, b.ext0E, b.exitsE, b.nXE, b.maxBE] ++ tailArgs)
      else
        let nodupNm := auxRoot ++ `labels_nodup
        let nodupLhs ← liftTermElabM do
          let cCode ← mkAppM ``LeanQbe.T.chunksCodeTables #[Lean.mkConst chunksNm]
          let eTbls ← mkAppM ``LeanQbe.T.emitTables #[b.isaE, tablesE]
          let fullCode ← mkAppM ``HAppend.hAppend #[cCode, eTbls]
          let exLabels ← mkAppM ``List.map #[b.labelE, b.exitsE]
          let prog ← mkAppM ``HAppend.hAppend #[fullCode, exLabels]
          instantiateMVars (← mkAppM ``LeanQbe.T.TargetLayout.labelsNodup #[b.layoutE, prog])
        liftCoreM <| addBoolEq nodupNm nodupLhs
        pure <| tApp "LinkedCertTables.ofLabelsNodup"
          (hdr ++ [Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst nodupNm,
            Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm])
  liftCoreM do
    addCertDef certNm (tApp "LinkedCertTables" hdr) certVal b.compileCert
    addCertDef (certNm ++ `exportedExt) tys.listExtTy md.finalExtLit b.compileExt

private def mkSegRunnerCallE (isTables isLinked hasFlat liveHints : Bool)
    (b : CertBaseEnv) (chunkSize : Nat)
    (pruneExtE exclE tablesOptE hintsArgE fnsE : Lean.Expr) : TermElabM Lean.Expr := do
  let fnNm :=
    if !isTables then
      if hasFlat then
        if !liveHints then "makeSegCertEvaluator"
        else if isLinked then "makeLinkedCertLiveEvaluator" else "makeSegCertLiveEvaluator"
      else if liveHints then
        if isLinked then "evalLinkedCertPhoasLive" else "evalSegCertPhoasLive"
      else "evalSegCertPhoasHints"
    else if hasFlat then
      if liveHints then "makeLinkedTablesFlatLiveEvaluator" else "makeLinkedTablesFlatEvaluator"
    else if liveHints then "evalLinkedTablesPhoasLive" else "evalLinkedTablesPhoasHints"
  let midArg := if isTables then tablesOptE else exclE
  let baseArgs := [b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize,
    b.maxBE, b.maxDirsE, pruneExtE, midArg, hintsArgE]
  let args :=
    if hasFlat then baseArgs ++ [b.toExprHintsInst, b.toExprDirInst]
    else baseArgs ++ [fnsE, b.toExprHintsInst, b.toExprDirInst]
  instantiateMVars (tApp fnNm args)

private def emitPartRunsLoop (certNm : Name) (b : CertBaseEnv) (fnTy flatTy listFlatTy : Lean.Expr)
    (fnsBaseE : Lean.Expr) (flatCtx? : Option (Lean.Expr × Name))
    (stagedCtx? : Option StagedRunCtx) (privFlat : Bool) :
    Nat → List EvalSegRun → CommandElabM Unit
  | _, [] => pure ()
  | pi, run :: rest => do
    let pNm := certNm ++ Name.mkSimple ("part" ++ toString pi)
    let pAux := pNm ++ `aux
    let pFnsNm := pAux ++ `runFns
    let sliceFnsE := mkSliceExpr fnTy fnsBaseE run.startIdx run.fnCount false 1
    liftCoreM <| addCertDef pFnsNm (listTy1 fnTy) sliceFnsE b.compileCert
    let pFlatCtx? ← match flatCtx? with
      | some (flatFnsConstE, fnsFlatEqNm) =>
        let env ← getEnv
        let pFlatNm :=
          if privFlat then Lean.mkPrivateName env (pAux ++ `runFlat) else pAux ++ `runFlat
        let pEqNm :=
          if privFlat then Lean.mkPrivateName env (pAux ++ `run_flat_eq)
          else pAux ++ `run_flat_eq
        let sliceFlatE :=
          mkSliceExpr flatTy flatFnsConstE run.startIdx run.fnCount false .zero
        let sliceEqPf := tAppL "map_slice_eq" [.zero, .one]
          [flatTy, fnTy, tc "TFlatFn.toFn", fnsBaseE, flatFnsConstE, Lean.mkConst fnsFlatEqNm,
            mkNatLit run.startIdx, mkNatLit run.fnCount]
        let pEqTy := eqTy2 (listTy1 fnTy) (Lean.mkConst pFnsNm)
          (mapFlatToFnE flatTy fnTy (Lean.mkConst pFlatNm))
        liftCoreM do
          if privFlat then addPrivCertDef pFlatNm listFlatTy sliceFlatE
          else addCertDef pFlatNm listFlatTy sliceFlatE false
          addCertThm pEqNm pEqTy sliceEqPf
        pure (some (Lean.mkConst pFlatNm, pEqNm))
      | none => pure none
    emitSegChunksFromRun pNm pAux b (Lean.mkConst pFnsNm) pFlatCtx? run stagedCtx? privFlat
    emitPartRunsLoop certNm b fnTy flatTy listFlatTy fnsBaseE flatCtx? stagedCtx? privFlat
      (pi + 1) rest

private def elabSegCertImpl (cmd : String) (isLinked : Bool) (certId : Ident)
    (targT layoutT ltT clT targetT : Term)
    (optKeys : TSyntaxArray `ident) (optVals : TSyntaxArray `term)
    (isTables : Bool := false) : CommandElabM Unit := do
  withRef certId do
    let ns ← getCurrNamespace
    let certNm := ns ++ certId.getId
    let auxRoot := certNm ++ `aux
    let opts ← parseSegCertOptions cmd optKeys optVals
      (allowExclude := !isLinked) (allowCompileExt := isLinked) (allowTables := isTables)
    let tys := mkCertTypes
    let listTblTy := listTy0 (tc "CallTable")
    let flatTy := tc "TFlatFn"
    let listFlatTy := listTy0 flatTy
    let (b, modE?, fnsBaseE, flatOut?, runs, hasExcl, stagedCtx?, privFlat,
        userTablesE?, tCleanE?) ← liftTermElabM do
      let b ← elabCertBase targT layoutT ltT clT opts.base
      let pruneExt ← evalBoolOpt opts.base.pruneExtT? true
      let stagedOpt ← evalOptBoolOpt opts.stagedT?
      let chunkSize ← match opts.chunkSizeT? with
        | none => pure 1
        | some t =>
          let e ← Term.elabTerm t (some tys.natTy)
          Term.synthesizeSyntheticMVarsNoPostponing
          unsafe evalExpr Nat tys.natTy (← instantiateMVars e)
      let listSymTy := listTy0 tys.symTy
      let exclE ← elabOptTerm opts.excludeT? listSymTy (listNil0 tys.symTy)
      let exclNames ← unsafe evalExpr (List Sym)
        listSymTy (← instantiateMVars exclE)
      let (liveHints, hintsArgE) ← match opts.hintsT? with
        | some hintsT =>
          if isLiveHintsTerm hintsT then pure (true, ← elabSpillHintsFn b.isaE)
          else pure (false, ← instantiateMVars (← Term.elabTerm hintsT (some b.listHintsTy)))
        | none =>
          if isTables then pure (true, ← elabSpillHintsFn b.isaE)
          else failTerm (cmd ++ ": required option `(hints := ...)` missing")
      let userTablesE? ← Option.casesOn opts.tablesT? (pure none) fun t =>
        some <$> elabInstTerm t listTblTy
      let tablesOptE := Option.casesOn userTablesE?
        (mkApp (Lean.mkConst ``Option.none [.zero]) listTblTy)
        (fun te => mkApp2 (Lean.mkConst ``Option.some [.zero]) listTblTy te)
      let tCleanE? ← Option.casesOn opts.tableCleanT? (pure none) fun t =>
        some <$> elabInstTerm t (tApp "EmitTableClean" [b.isaE])
      let (modE?, fnsE) ←
        if isLinked then
          let modE ← elabInstTerm targetT (tc "Module")
          pure (some modE, tApp "Module.fns" [modE])
        else
          let fnsE ← elabInstTerm targetT tys.listFnTy
          pure (none, fnsE)
      Term.synthesizeSyntheticMVarsNoPostponing
      let fnsE ← instantiateMVars fnsE
      let flatDec? ← decodeFlatSliceExpr fnsE
      let pruneExtE := Lean.mkConst (if pruneExt then ``Bool.true else ``Bool.false)
      let runnerTy := Lean.mkForall `_ .default listFlatTy (excStrTy (listTy0 (tc "EvalSegRun")))
      let callE ← mkSegRunnerCallE isTables isLinked flatDec?.isSome liveHints b chunkSize
        pruneExtE exclE tablesOptE hintsArgE fnsE
      let evalInput := Option.casesOn flatDec? [] Prod.fst
      let evalRuns ← unsafe evalExpr (List TFlatFn → Except String (List EvalSegRun))
        runnerTy callE
      let runs ← match evalRuns evalInput with
        | .error e => failTerm (cmd ++ ": " ++ e)
        | .ok rs => pure rs
      let (flatResolved?, privFlat) :
          Option (List TFlatFn × Lean.Expr × Sum Lean.Expr (Lean.Expr × Name)) × Bool ←
        match flatDec? with
        | some (flatFns, flatListE, pf) =>
          pure (some (flatFns, flatListE, .inl pf), false)
        | none =>
          if stagedOpt != some false then
            match runs.head?.bind (·.autoFlats?) with
            | some tfs =>
              match ← tryAutoMaterializePhoas cmd auxRoot fnsE tfs stagedOpt with
              | some (flatFns, flatListE, flatFnsConstE, fnsFlatEqNm) =>
                pure (some (flatFns, flatListE, .inr (flatFnsConstE, fnsFlatEqNm)), true)
              | none => pure (none, false)
            | none =>
              if stagedOpt == some true then
                failTerm (cmd ++
                  ": (staged := true) requires a materialized TFlatFn/denoteFunc list")
              pure (none, false)
          else
            pure (none, false)
      let (flatOut?, stagedCtx?) :
          Option (Sum (Lean.Expr × Lean.Expr) (Lean.Expr × Name)) × Option StagedRunCtx ←
        match flatResolved? with
        | some (flatFns, flatListE, pfOrEmitted) =>
          let flatArr := flatFns.toArray
          let szThresh := if isLinked then 100 else stagedAutoThreshold
          let needsRunner := !isTables && Option.casesOn stagedOpt
            (runs.any fun r => r.data.chunks.any (chunkNeedsAutoStaged szThresh flatArr r.startIdx))
            id
          let stagedCtx? : Option StagedRunCtx ←
            if needsRunner then
              let some flatExprs ← tryPeelListElems flatListE
                | failTerm (cmd ++ ": failed to peel decoded TFlatFn list")
              let hintsForStagedE ←
                if liveHints then
                  let some hLit := runs.head?.bind (·.hintsLit?)
                    | failTerm (cmd ++ ": internal error (missing live hints literal)")
                  pure hLit
                else
                  pure hintsArgE
              let runner ← makeElabStagedRunner b hintsForStagedE
              pure (some { flatExprs, flatFns := flatArr, stagedOpt, szThresh, runner })
            else
              pure none
          let out : Sum (Lean.Expr × Lean.Expr) (Lean.Expr × Name) := match pfOrEmitted with
            | .inl pf => .inl (flatListE, pf)
            | .inr emitted => .inr emitted
          pure (some out, stagedCtx?)
        | none => pure (none, none)
      return (b, modE?, fnsE, flatOut?, runs, !exclNames.isEmpty, stagedCtx?, privFlat,
        userTablesE?, tCleanE?)
    let flatCtx? ← match flatOut? with
      | some (.inl (flatListE, pf)) =>
        let flatFnsNm := auxRoot ++ `flatFns
        let fnsFlatEqNm := auxRoot ++ `fns_flat_eq
        let flatFnsConstE := Lean.mkConst flatFnsNm
        let rhsE := mapFlatToFnE flatTy tys.fnTy flatFnsConstE
        liftCoreM do
          addCertDef flatFnsNm listFlatTy flatListE false
          addCertThm fnsFlatEqNm (eqTy2 tys.listFnTy fnsBaseE rhsE) pf
        pure (some (flatFnsConstE, fnsFlatEqNm))
      | some (.inr (flatFnsConstE, fnsFlatEqNm)) =>
        pure (some (flatFnsConstE, fnsFlatEqNm))
      | none => pure none
    match modE? with
    | some modE =>
      let some run := runs.head?
        | failCmd (cmd ++ ": internal error (empty run list)")
      if isTables then
        emitLinkedTablesCert certNm auxRoot b modE fnsBaseE flatCtx? run.data userTablesE? tCleanE?
      else
        let (chunksNm, fnsEqNm, maxBLeNm) ←
          emitSegChunksFromRunCore auxRoot b fnsBaseE flatCtx? run stagedCtx? privFlat
        let linkCheckNm := auxRoot ++ `link_check
        liftCoreM <| addBoolEq linkCheckNm
          (tApp "checkLinkList"
            [b.targE, b.layoutE, b.ltE, b.exitsE, b.nXE, b.ext0E, Lean.mkConst chunksNm])
        let suppAllNm := auxRoot ++ `supportsAll
        let (suppAllTy, suppAllVal) ← liftTermElabM do
          let sVal ← mkAppM ``LeanQbe.T.supportsAll_of_eq #[Lean.mkConst fnsEqNm,
            tApp "supportsAll_of_chunks" [b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]]
          return (← instantiateMVars (← inferType sVal), ← instantiateMVars sVal)
        let hdr := [b.targE, b.layoutE, b.ltE, b.clE, modE, b.ext0E, b.exitsE, b.nXE, b.maxBE]
        liftCoreM do
          addCertThm suppAllNm suppAllTy suppAllVal
          addCertDef certNm (tApp "LinkedCert" hdr)
            (tApp "LinkedCert.mk" (hdr ++ [Lean.mkConst chunksNm, Lean.mkConst linkCheckNm,
              Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm])) b.compileCert
          addCertDef (certNm ++ `exportedExt) tys.listExtTy run.data.finalExtLit b.compileExt
    | none =>
      if !hasExcl then
        let some run := runs.head?
          | failCmd (cmd ++ ": internal error (empty run list)")
        emitSegChunksFromRun certNm auxRoot b fnsBaseE flatCtx? run stagedCtx? privFlat
      else
        emitPartRunsLoop certNm b tys.fnTy flatTy listFlatTy fnsBaseE flatCtx? stagedCtx? privFlat
          0 runs

/-- `seg_cert! segCertId target layout legalTarget labelClean fnsExpr (hints := ...|live)
[(ext := ...)] [(exits := ...)] [(nX := ...)] [(maxBound := ...)] [(maxDirs := ...)]
[(chunkSize := 1)] [(pruneExt := true)] [(exclude := [...])] [(compile := false)]
[(staged := auto)]` compiles `fnsExpr` (flat `TFlatFn`s via `compileModuleFlat` or PHOAS `Fn`s
via fallback) with oracle `hints` or `(hints := live)`, emitting `segCertId : SegChunks ...` (or
`segCertId.part0`, `part1`, ... around excluded heavy fns). -/
scoped syntax "seg_cert! " ident
    term:arg term:arg term:arg term:arg term:arg ("(" ident " := " term ")")* : command

elab_rules : command
  | `(seg_cert! $certId $targT $layoutT $ltT $clT $fnsT $[($optKeys := $optVals)]*) =>
    elabSegCertImpl "seg_cert!" false certId targT layoutT ltT clT fnsT optKeys optVals

/-- `linked_seg_cert! certId target layout legalTarget labelClean modExpr (hints := ...|live)
[(ext := ...)] [(exits := ...)] [(nX := ...)] [(maxBound := ...)] [(maxDirs := ...)]
[(chunkSize := 1)] [(pruneExt := true)] [(compile := false)] [(compileExt := false)]
[(staged := auto)]` compiles `modExpr : Module` directly into `certId : LinkedCert ...` and
`certId.exportedExt`, supporting both precomputed oracle `hints` and `(hints := live)` across flat
`TFlatFn` and PHOAS modules. -/
scoped syntax "linked_seg_cert! " ident
    term:arg term:arg term:arg term:arg term:arg ("(" ident " := " term ")")* : command

elab_rules : command
  | `(linked_seg_cert! $certId $targT $layoutT $ltT $clT $modT $[($optKeys := $optVals)]*) =>
    elabSegCertImpl "linked_seg_cert!" true certId targT layoutT ltT clT modT optKeys optVals

private def emitStagedSegChunksPriv (segNm auxNs : Name) (b : CertBaseEnv)
    (runFnsE flatBaseE : Lean.Expr) (fnsFlatEqNm : Name)
    (flatFnE : Lean.Expr) (sd : EvalStagedFnData) : CommandElabM Unit :=
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
  let some ch := sd.md.chunks.head?
    | failCmd "emitStagedSegChunksPriv: empty chunk list"
  let tys := mkCertTypes
  let ac0 ← emitAcycChunkDefs auxNs "c0" b.compileCert runFnsE b.listHintsTy b.listDirTy ch
    (some flatBaseE)
  let ac ← liftCoreM <| privatizeCmFlat ac0
  liftCoreM <| emitStagedChunkThms auxNs b ac runFnsE flatBaseE fnsFlatEqNm
    #[flatFnE] #[default] 0 [] (fun _ _ _ => pure sd.pass)
  let chunkEntry ← liftCoreM <| emitAcycCompiledChunk b ac
  let hdr := [b.targE, b.ltE, b.exitsE, b.nXE]
  let hdrB := hdr ++ [b.maxBE]
  let chunkTy := tApp "CompiledChunk" hdr
  let chunksNm := auxNs ++ `chunks
  let fnsEqNm := auxNs ++ `fns_eq
  let maxBLeNm := auxNs ++ `maxBound_le
  liftCoreM do
    addCertDef chunksNm (listTy1 chunkTy) (mkExprList 1 chunkTy [chunkEntry]) b.compileCert
    let chunksFnsE := tApp "chunksFns" (hdr ++ [Lean.mkConst chunksNm])
    let fnsEqProof := tAppL "slice_last_eq" [1] [tys.fnTy, runFnsE, mkNatLit 0]
    let maxBProof := tApp "chunksMaxBound_cons"
      (hdrB ++ [chunkEntry, listNil1 chunkTy, mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE,
        tApp "chunksMaxBound_nil" hdrB])
    addCertThm fnsEqNm (eqTy2 tys.listFnTy runFnsE chunksFnsE) fnsEqProof
    addCertThm maxBLeNm (natLeProp (tApp "chunksMaxBound" (hdr ++ [Lean.mkConst chunksNm])) b.maxBE)
      maxBProof
    let segVal := tApp "SegChunks.mk"
      (hdrB ++ [runFnsE, Lean.mkConst chunksNm, Lean.mkConst fnsEqNm, Lean.mkConst maxBLeNm])
    addCertDef segNm (tApp "SegChunks" hdrB) segVal b.compileCert

/-- `fn_cert! fnCertId target layout legalTarget labelClean flatFnExpr (hints := hintExpr|live)
[(ext := ...)] [(exits := ...)] [(nX := ...)] [(maxBound := ...)] [(pruneExt := true)]
[(compile := false)] [(staged := auto)]` compiles a single isolated heavy `TFlatFn` using oracle
`hintExpr` or `(hints := live)`, emitting `fnCertId : SegChunks ...` covering
`[flatFnExpr.toFn]`. Uses staged per-pass `TFlat` kernel equalities automatically when
`tflatSize ≥ 120`, `umulw`/`smulw`/`addc`/`subb` count `≥ 16`, or `(staged := true)`. -/
scoped syntax "fn_cert! " ident
    term:arg term:arg term:arg term:arg term:arg ("(" ident " := " term ")")* : command

elab_rules : command
  | `(fn_cert! $certId $targT $layoutT $ltT $clT $flatFnT $[($optKeys := $optVals)]*) => do
    let ns ← getCurrNamespace
    let certNm := ns ++ certId.getId
    let auxNs := certNm ++ `aux
    let opts ← parseSegCertOptions "fn_cert!" optKeys optVals
    let some hintT := opts.hintsT?
      | failCmd "fn_cert!: required option `(hints := ...)` missing"
    let tys := mkCertTypes
    let flatTy := tc "TFlatFn"
    let listFlatTy := listTy0 flatTy
    let (b, flatFnE, evalRes) ← liftTermElabM do
      let b ← elabCertBase targT layoutT ltT clT opts.base
      let pruneExt ← evalBoolOpt opts.base.pruneExtT? true
      let stagedOpt ← evalOptBoolOpt opts.stagedT?
      let hintTy := tApp "Isa.Hints" [b.isaE]
      let liveHints := isLiveHintsTerm hintT
      let hintE ←
        if liveHints then elabSpillHintsFn b.isaE
        else elabInstTerm hintT hintTy
      let flatFnE ← elabInstTerm flatFnT flatTy
      Term.synthesizeSyntheticMVarsNoPostponing
      let singleFnE := mkExprList 1 tys.fnTy [tApp "TFlatFn.toFn" [flatFnE]]
      let some (flatFns, _, _) ← decodeFlatSliceExpr singleFnE
        | failTerm "fn_cert!: flatFnExpr must decode to a concrete TFlatFn literal"
      let [f] := flatFns
        | failTerm "fn_cert!: expected singleton TFlatFn"
      let useStaged := match stagedOpt with | some b => b | none => needsAutoStaged f
      if useStaged then
        let hintsE := if liveHints then hintE else mkExprList .zero hintTy [hintE]
        let sd ← runStagedFnEval "fn_cert!" b pruneExt hintsE flatFns liveHints
        return (b, flatFnE, Sum.inr sd)
      let pruneExtE := Lean.mkConst (if pruneExt then ``Bool.true else ``Bool.false)
      let runnerTy := Lean.mkForall `_ .default listFlatTy (excStrTy (tc "EvalModuleData"))
      let evalNm := if liveHints then "makeFnCertLiveEvaluator" else "makeFnCertEvaluator"
      let callE ← instantiateMVars (tApp evalNm
        [b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, b.maxBE, pruneExtE, hintE,
          b.toExprHintsInst, b.toExprDirInst])
      let runner ← unsafe evalExpr (List TFlatFn → Except String EvalModuleData) runnerTy callE
      match runner flatFns with
      | .error e => failTerm ("fn_cert!: " ++ e)
      | .ok md => return (b, flatFnE, Sum.inl md)
    let fnSingletonE := mkExprList 1 tys.fnTy [tApp "TFlatFn.toFn" [flatFnE]]
    let flatSingletonE := mkExprList .zero flatTy [flatFnE]
    let flatFnsNm := auxNs ++ `flatFns
    let fnsFlatEqNm := auxNs ++ `fns_flat_eq
    let rhsE := mapFlatToFnE flatTy tys.fnTy (Lean.mkConst flatFnsNm)
    liftCoreM do
      addCertDef flatFnsNm listFlatTy flatSingletonE false
      addKernelEqThm fnsFlatEqNm tys.listFnTy fnSingletonE rhsE .one
    match evalRes with
    | .inr sd =>
      emitStagedSegChunksPriv certNm auxNs b fnSingletonE (Lean.mkConst flatFnsNm) fnsFlatEqNm
        flatFnE sd
    | .inl md =>
      let run : EvalSegRun := {
        startIdx := 0, fnCount := 1, isLastFull := true, data := md, chunkExts := #[]
      }
      emitSegChunksFromRun certNm auxNs b fnSingletonE
        (some (Lean.mkConst flatFnsNm, fnsFlatEqNm)) run

/-! ## 4. Table-Aware `linked_seg_cert_tables!` Command Elaborator (`IC-4a`) -/

/-- `linked_seg_cert_tables! certId target layout legalTarget labelClean modExpr
[(hints := ...|live)] [(tables := ...)] [(tableClean := ...)] [(ext := ...)] [(exits := ...)]
[(nX := ...)] [(maxBound := ...)] [(maxDirs := ...)] [(chunkSize := 1)] [(pruneExt := true)]
[(compile := false)] [(compileExt := false)]` compiles `modExpr : Module` with `.text` jump-table
trampolines into `certId : LinkedCertTables ...` + `certId.exportedExt` + `certId.tables`. -/
scoped syntax "linked_seg_cert_tables! " ident
    term:arg term:arg term:arg term:arg term:arg ("(" ident " := " term ")")* : command

elab_rules : command
  | `(linked_seg_cert_tables! $certId $targT $layoutT $ltT $clT $modT $[($optKeys := $optVals)]*) =>
    elabSegCertImpl "linked_seg_cert_tables!" true certId targT layoutT ltT clT modT optKeys optVals
      (isTables := true)

end

end LeanQbe.T
