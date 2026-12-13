/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.MainCertSegFlat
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

public section

namespace LeanQbe.T

meta section

open Lean Elab Command Meta
open InlineMeta

/-! ## 1. Shared Meta Helpers (Zero `Spill` Usage) -/

private def isLiveHintsTerm (t : Term) : Bool :=
  t.raw.isIdent && t.raw.getId.eraseMacroScopes == `live

private def collectTasks {α : Type _} :
    List (Task (Except String α)) → Except String (List α)
  | [] => .ok []
  | t :: ts => do let v ← t.get; .ok (v :: (← collectTasks ts))

private def evalLoweredFlatAux (I : Isa) (lt : LegalTarget)
    (items : List (TFlatFn × Except (Fn → I.Hints) I.Hints × Bool))
    (emitCross : Bool := false) :
    Except String (List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry × Bool)) :=
  let tasks := items.map fun (f, hSrc, excluded) => Task.spawn fun () =>
    if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
    else
      let ef := earlyOptFlat f
      if !ef.supportsSource lt then .error s!"{f.name}: unsupported source op for target"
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
          | .error e => .error s!"{f.name}: {e}"
  collectTasks tasks

private def evalLoweredPhoasAux (I : Isa) (lt : LegalTarget)
    (items : List (Fn × Except (Fn → I.Hints) I.Hints × Bool)) :
    Except String (List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry × Bool)) :=
  let tasks := items.map fun (f, hSrc, excluded) => Task.spawn fun () =>
    let ef0 := f.earlyOpt
    let ef : Fn := ⟨ef0.name, ef0.as, ef0.rs, denoteFunc (reifyFunc ef0.body)⟩
    if !ef.body.supportsSource lt then .error s!"{f.name}: unsupported source op for target"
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
        | .error e => .error s!"{f.name}: {e}"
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

private def computeChunkExts (pruneExt : Bool) (initAcc : List (SigEntry × Nat))
    (fnMeta : List (SigEntry × Nat × List SigEntry)) :
    List EvalChunkData → Array (List (SigEntry × Nat)) :=
  let rec go (acc : List (SigEntry × Nat)) (rem : List (SigEntry × Nat × List SigEntry))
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
      let sigs := grp.map fun x => (x.1, x.2.1)
      go (sigs.reverse ++ acc) rest (out.push chunkExt) chs
  go initAcc fnMeta #[]

private def splitSegRuns (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool)
    (excludeNames : List Sym)
    (lowered : List (Sym × I.Hints × List I.Directive × Rega.Ext × SigEntry × Bool))
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String (List EvalSegRun) :=
  let rec go (idx : Nat) (acc : List (SigEntry × Nat))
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
        go (idx + 1) acc' (idx + 1) acc' [] [] outRev' rest
      else
        let curStart' := if curRev.isEmpty then idx else curStart
        let curAcc' := if curRev.isEmpty then acc else curAcc
        go (idx + 1) acc' curStart' curAcc' ((nm, h, c, ext, sig) :: curRev)
          ((sig, b, ext.callees) :: curMetaRev) outRev rest
  go 0 ext0 0 ext0 [] [] [] lowered

/-- Evaluate a subsystem's `TFlatFn` list with precomputed oracle `hints` and `ext0`, optionally
splitting around excluded heavy function names while threading their stack bounds accurately. -/
def evalSegCertRuns (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool)
    (excludeNames : List Sym) (fs : List TFlatFn) (hs : List I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    Except String (List EvalSegRun) := do
  if fs.length != hs.length then
    throw s!"seg_cert!: fn/hints length mismatch ({fs.length} fns vs {hs.length} hints)"
  let paired := (fs.zip hs).map fun (f, h) => (f, .ok h, excludeNames.contains f.name)
  let lowered ← evalLoweredFlatAux I lt paired
  splitSegRuns I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt excludeNames lowered

/-- Curried oracle-hint evaluator for `seg_cert!` over decoded `List TFlatFn`. -/
def makeSegCertEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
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
private def makeSegCertLiveEvaluatorCore (emitCross : Bool) (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun fs => do
  let lowered ← evalLoweredFlatAux I lt
    (fs.map fun f => (f, .error hintsOf, excludeNames.contains f.name)) emitCross
  let runs ← splitSegRuns I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
    excludeNames lowered
  let hintsLit := Lean.toExpr (lowered.map (·.2.1))
  pure <| match runs with
    | [] => []
    | r :: rs => { r with hintsLit? := some hintsLit } :: rs

def makeSegCertLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  makeSegCertLiveEvaluatorCore false I lt raBytes ext0 exits nX chunkSize maxBound maxDirs
    pruneExt excludeNames hintsOf

def makeLinkedCertLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  makeSegCertLiveEvaluatorCore true I lt raBytes ext0 exits nX chunkSize maxBound maxDirs
    pruneExt excludeNames hintsOf

/-- Reify a list of PHOAS `Fn`s into `Type 0` `TFlatFn`s for auto-materialization. -/
def evalReifyFns (fs : List Fn) : List TFlatFn :=
  fs.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

/-- PHOAS fallback live-hint evaluator (`hints := live`) for `seg_cert!` / `linked_seg_cert!`. -/
private def evalSegCertPhoasLiveCore (emitCross : Bool) (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun _ => do
  let tfs := evalReifyFns fs
  let wfOk := tfs.all TFlatFn.wfCheck
  let lowered ← if wfOk then
    evalLoweredFlatAux I lt
      (tfs.map fun f => (f, .error hintsOf, excludeNames.contains f.name)) emitCross
  else
    evalLoweredPhoasAux I lt
      (fs.map fun f => (f, .error hintsOf, excludeNames.contains f.name))
  let runs ← splitSegRuns I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
    excludeNames lowered
  let hintsLit := Lean.toExpr (lowered.map (·.2.1))
  let autoFlats? := if wfOk then some tfs else none
  pure <| match runs with
    | [] => []
    | r :: rs => { r with hintsLit? := some hintsLit, autoFlats? } :: rs

def evalSegCertPhoasLive (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  evalSegCertPhoasLiveCore false I lt raBytes ext0 exits nX chunkSize maxBound maxDirs
    pruneExt excludeNames hintsOf fs

def evalLinkedCertPhoasLive (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hintsOf : Fn → I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) :=
  evalSegCertPhoasLiveCore true I lt raBytes ext0 exits nX chunkSize maxBound maxDirs
    pruneExt excludeNames hintsOf fs

/-- PHOAS fallback oracle-hint evaluator for `seg_cert!` / `linked_seg_cert!`. -/
def evalSegCertPhoasHints (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (excludeNames : List Sym)
    (hs : List I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun _ => do
  if fs.length != hs.length then
    throw s!"seg_cert!: fn/hints length mismatch ({fs.length} fns vs {hs.length} hints)"
  let tfs := evalReifyFns fs
  let wfOk := tfs.all TFlatFn.wfCheck
  let lowered ← if wfOk then
    evalLoweredFlatAux I lt
      ((tfs.zip hs).map fun (f, h) => (f, .ok h, excludeNames.contains f.name))
  else
    evalLoweredPhoasAux I lt
      ((fs.zip hs).map fun (f, h) => (f, .ok h, excludeNames.contains f.name))
  let runs ← splitSegRuns I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
    excludeNames lowered
  let autoFlats? := if wfOk then some tfs else none
  pure <| match runs with
    | [] => []
    | r :: rs => { r with autoFlats? } :: rs

/-- Single-function oracle-hint evaluator for `fn_cert!` over a decoded `TFlatFn`. -/
def makeFnCertEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (pruneExt : Bool) (h : I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String EvalModuleData :=
  fun fs => do
    let lowered ← evalLoweredFlatAux I lt (fs.map fun f => (f, .ok h, false))
    let stripped := lowered.map fun (nm, hi, c, ext, sig, _) => (nm, hi, c, ext, sig)
    evalLinkedChunksCore I raBytes ext0 exits nX 1 maxBound 0 pruneExt stripped

/-- Single-function live-hint evaluator (`hints := live`) for unstaged `fn_cert!`. -/
def makeFnCertLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (pruneExt : Bool) (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String EvalModuleData := fun fs => do
  let lowered ← evalLoweredFlatAux I lt (fs.map fun f => (f, .error hintsOf, false))
  let stripped := lowered.map fun (nm, hi, c, ext, sig, _) => (nm, hi, c, ext, sig)
  evalLinkedChunksCore I raBytes ext0 exits nX 1 maxBound 0 pruneExt stripped

/-- Single-function live-hint evaluator (`hints := live`) for staged `fn_cert!`. -/
def makeFnCertStagedLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX maxBound : Nat)
    (pruneExt : Bool) (hintsOf : Fn → I.Hints)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)]
    (layoutRunner? : Option (List I.Directive → Option EvalLayoutStageData) := none) :
    List TFlatFn → Except String EvalStagedFnData := fun fs => do
  let [f] := fs
    | throw s!"staged fn cert: expected singleton TFlatFn list, got {fs.length}"
  if !f.wfCheck then throw s!"{f.name}: flat wfCheck failed"
  let mf := midStageFlat lt (earlyOptFlat f)
  let h := hintsOf mf.toFn
  makeStagedFnEvaluator I lt raBytes ext0 exits nX maxBound pruneExt [h] layoutRunner? [f]

/-- Peel a concrete `List` expression into element `Lean.Expr`s using `whnf` (returns `none`
if the tail is not a concrete `List.cons`/`List.nil` spine). -/
private def tryPeelListElems (listE : Lean.Expr) : MetaM (Option (Array Lean.Expr)) := do
  let mut cur := listE
  let mut out : Array Lean.Expr := #[]
  while true do
    let w ← whnf cur
    if w.isAppOfArity ``List.nil 1 then
      return some out
    else if w.isAppOfArity ``List.cons 3 then
      let args := w.getAppArgs
      out := out.push args[1]!
      cur := args[2]!
    else
      return none
  return none

/-- Build a proof of `elem ∈ [a0, a1, ..., a_{n-1}]` at index `idx` in `O(idx)` without unfolding
elements. -/
private def mkListMemAtProof (u : Level) (elemTy : Lean.Expr)
    (elems : Array Lean.Expr) (idx : Nat) : Lean.Expr :=
  let rec go (i : Nat) : Lean.Expr :=
    let tailE := mkExprList u elemTy (elems.extract (i + 1) elems.size).toList
    if h : i < idx then
      mkApp5 (Lean.mkConst ``List.mem_cons_of_mem [u]) elemTy elems[i]! elems[idx]! tailE
        (go (i + 1))
    else
      mkApp3 (Lean.mkConst ``List.mem_cons_self [u]) elemTy elems[i]! tailE
  termination_by idx - i
  decreasing_by omega
  go 0

/-- Evaluate `inlineFnsPlan` and reify each post-inline function body to `TFlatFn`. -/
def evalInlSegData (plan : InlPlan) (deps src : List Fn) : List TFlatFn :=
  (inlineFnsPlan plan deps src).map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩

/-- Curried `inline_seg!` evaluator over decoded `TFlatFn` lists. -/
def evalInlSegFlat (plan : InlPlan) (depsFns srcFns : List TFlatFn) : List TFlatFn :=
  evalInlSegData plan (depsFns.map TFlatFn.toFn) (srcFns.map TFlatFn.toFn)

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
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
    let inlPlanTy := Lean.mkConst ``LeanQbe.T.InlPlan
    let (srcFnsE, planE, depsE, exportsE?, compile, tfs) ← liftTermElabM do
      let srcFnsE ← Term.elabTerm srcFnsT (some tys.listFnTy)
      let planE ← elabOptTerm opts.planT? inlPlanTy
        (mkApp (Lean.mkConst ``List.nil [.zero])
          (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy
            (mkApp (Lean.mkConst ``List [.zero]) tys.symTy)))
      let depsE ← elabOptTerm opts.depsT? tys.listFnTy
        (mkApp (Lean.mkConst ``List.nil [1]) tys.fnTy)
      let exportsE? ← match opts.exportsT? with
        | some t => some <$> Term.elabTerm t (some tys.listFnTy)
        | none => pure none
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
          let callE := mkApp3 (Lean.mkConst ``LeanQbe.T.evalInlSegData) planE depsE srcFnsE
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
      let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
        flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst flatFnsNm)
      addKernelEqThm fnsFlatEqNm tys.listFnTy (Lean.mkConst fnsNm) mapFlatE .one
    let rhsFull := mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE depsE srcFnsE
    let srcElems? ← liftTermElabM <| tryPeelListElems srcFnsE
    match srcElems? with
    | some srcArr =>
      if srcArr.size != fnConsts.length then
        throwError "inline_seg!: peeled srcFns length {srcArr.size} != output {fnConsts.length}"
      let fnArr := fnConsts.toArray
      let mut stepNms : Array Name := #[]
      let mut candsE := depsE
      for i in [:srcArr.size] do
        let sE := srcArr[i]!
        let fnOutE := fnArr[i]!
        let csE := mkApp3 (Lean.mkConst ``LeanQbe.T.selectPlanCands) planE candsE
          (mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) sE)
        let rhsStep := mkApp (Lean.mkConst ``LeanQbe.T.Fn.renorm)
          (mkApp2 (Lean.mkConst ``LeanQbe.T.Fn.inline) csE sE)
        let stNm := segNm ++ `step ++ Name.mkSimple s!"f{i}"
        liftCoreM <| addKernelEqThm stNm tys.fnTy fnOutE rhsStep .one
        stepNms := stepNms.push stNm
        candsE := mkApp3 (Lean.mkConst ``List.cons [1]) tys.fnTy fnOutE candsE
      let mut candsPrefix : Array Lean.Expr := #[depsE]
      for i in [:srcArr.size] do
        candsPrefix := candsPrefix.push
          (mkApp3 (Lean.mkConst ``List.cons [1]) tys.fnTy fnArr[i]! candsPrefix[i]!)
      let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) tys.fnTy
      let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) tys.listFnTy nilFnE
      let mut restSrcE := nilFnE
      let mut restOutE := nilFnE
      for revIdx in [:srcArr.size] do
        let i := srcArr.size - 1 - revIdx
        let sE := srcArr[i]!
        let fnOutE := fnArr[i]!
        restProof := mkAppN (Lean.mkConst ``LeanQbe.T.inlineFnsPlan_cons_eq)
          #[planE, candsPrefix[i]!, sE, fnOutE, restSrcE, restOutE,
            Lean.mkConst stepNms[i]!, restProof]
        restSrcE := mkApp3 (Lean.mkConst ``List.cons [1]) tys.fnTy sE restSrcE
        restOutE := mkApp3 (Lean.mkConst ``List.cons [1]) tys.fnTy fnOutE restOutE
      let inlEqTy := mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy (Lean.mkConst fnsNm) rhsFull
      liftCoreM <| addCertThm inlEqNm inlEqTy restProof
    | none =>
      liftCoreM <| addKernelEqThm inlEqNm tys.listFnTy (Lean.mkConst fnsNm) rhsFull .one
    let segDefNm := segNm ++ `seg
    let segVal := mkAppN (Lean.mkConst ``LeanQbe.T.InlSeg.mk)
      #[srcFnsE, planE, depsE, Lean.mkConst flatFnsNm, Lean.mkConst fnsNm,
        Lean.mkConst fnsFlatEqNm, Lean.mkConst inlEqNm]
    liftCoreM <| addCertDef segDefNm (Lean.mkConst ``LeanQbe.T.InlSeg) segVal compile
    if let some expE := exportsE? then
      let some expElems ← liftTermElabM (tryPeelListElems expE)
        | throwError "inline_seg!: exports must be a concrete list of exported Fn constants"
      let fnArr := fnConsts.toArray
      let tfArr := tfs.toArray
      let mut expProofs : Array (Lean.Expr × Lean.Expr) := #[]
      for j in [:expElems.size] do
        let eExpr := expElems[j]!
        let eNm ← liftTermElabM do
          match ← decodeFlatSliceExpr (mkExprList 1 tys.fnTy [eExpr]) with
          | some ([tf], _, _) => pure tf.name
          | _ =>
            let nmE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) eExpr
            unsafe evalExpr Sym tys.symTy nmE
        let some idx := tfArr.findIdx? (fun tf => tf.name == eNm)
          | throwError "inline_seg!: exported fn '{eNm}' not found in segment '{segNm}'"
        let eqNm := segNm ++ `exp_eq ++ Name.mkSimple s!"e{j}"
        liftCoreM <| addKernelEqThm eqNm tys.fnTy eExpr fnArr[idx]! .one
        let memAt := mkListMemAtProof 1 tys.fnTy fnArr idx
        let memPf := mkAppN (Lean.mkConst ``LeanQbe.T.InlSeg.mem_of_eq_mem [1])
          #[tys.fnTy, eExpr, fnArr[idx]!, Lean.mkConst fnsNm, Lean.mkConst eqNm, memAt]
        expProofs := expProofs.push (eExpr, memPf)
      let (predE, subTy) ← liftTermElabM do
        let predE ← withLocalDeclD `e tys.fnTy fun e => do
          mkLambdaFVars #[e] (← mkAppM ``Membership.mem #[Lean.mkConst fnsNm, e])
        let subTy ← withLocalDeclD `e tys.fnTy fun e => do
          let hIn ← mkAppM ``Membership.mem #[expE, e]
          let hOut ← mkAppM ``Membership.mem #[Lean.mkConst fnsNm, e]
          mkForallFVars #[e] (Lean.mkForall `_ .default hIn hOut)
        return (← instantiateMVars predE, ← instantiateMVars subTy)
      let mut subPf := mkApp2 (Lean.mkConst ``LeanQbe.T.InlSeg.forall_mem_nil [1]) tys.fnTy predE
      let mut tailE := mkApp (Lean.mkConst ``List.nil [1]) tys.fnTy
      for revIdx in [:expProofs.size] do
        let j := expProofs.size - 1 - revIdx
        let (eExpr, memPf) := expProofs[j]!
        subPf := mkAppN (Lean.mkConst ``LeanQbe.T.InlSeg.forall_mem_cons [1])
          #[tys.fnTy, predE, eExpr, tailE, memPf, subPf]
        tailE := mkApp3 (Lean.mkConst ``List.cons [1]) tys.fnTy eExpr tailE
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

private def isCarryMulOp {as rs : List Ty} : OpCode as rs → Bool
  | .umulw _ | .smulw _ | .addc _ | .subb _ => true
  | _ => false

mutual
private def tflatCarryMulOps {rs : List Ty} : TFlat rs → Nat
  | .let_ op k => (if isCarryMulOp op.code then 1 else 0) + tflatCarryMulOps k
  | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    tflatCarryMulOps k
  | .stackalloc _ _ _ body k => tflatCarryMulOps body + tflatCarryMulOps k
  | .jnz _ t e => tflatCarryMulOps t + tflatCarryMulOps e
  | .group bodies k => tblocksCarryMulOps bodies + tflatCarryMulOps k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0

private def tblocksCarryMulOps {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatCarryMulOps b + tblocksCarryMulOps bs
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
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let outTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String)
    (Lean.mkConst ``LeanQbe.T.EvalStagedPassData)
  let runnerTy := Lean.mkForall `_ .default tys.natTy
    (Lean.mkForall `_ .default tys.listExtTy (Lean.mkForall `_ .default flatTy outTy))
  let layoutRunnerE ← mkLayoutRunnerExpr b
  let callE ← instantiateMVars (mkAppN (Lean.mkConst ``LeanQbe.T.makeStagedPassRunner)
    #[b.isaE, b.ltE, b.raE, b.exitsE, b.nXE, b.maxBE, hintsE,
      b.toExprHintsInst, b.toExprDirInst, layoutRunnerE])
  unsafe evalExpr
    (Nat → List (SigEntry × Nat) → TFlatFn → Except String EvalStagedPassData) runnerTy callE

private def runStagedFnEval (cmd : String) (b : CertBaseEnv) (pruneExt : Bool)
    (hintsE : Lean.Expr) (flatFns : List TFlatFn) (isLive : Bool := false) :
    TermElabM EvalStagedFnData := do
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.TFlatFn)
  let pruneExtE := Lean.mkConst (if pruneExt then ``Bool.true else ``Bool.false)
  let outTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String)
    (Lean.mkConst ``LeanQbe.T.EvalStagedFnData)
  let runnerTy := Lean.mkForall `_ .default listFlatTy outTy
  let evalFn := if isLive then ``LeanQbe.T.makeFnCertStagedLiveEvaluator
    else ``LeanQbe.T.makeStagedFnEvaluator
  let layoutRunnerE ← mkLayoutRunnerExpr b
  let callE ← instantiateMVars (mkAppN (Lean.mkConst evalFn)
    #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, b.maxBE, pruneExtE, hintsE,
      b.toExprHintsInst, b.toExprDirInst, layoutRunnerE])
  let runner ← unsafe evalExpr (List TFlatFn → Except String EvalStagedFnData) runnerTy callE
  match runner flatFns with
  | .error e => throwError "{cmd}: {e}"
  | .ok sd => return sd

private def chunkNeedsAutoStaged (szThresh : Nat) (flatFns : Array TFlatFn) (runStartIdx : Nat)
    (ch : EvalChunkData) : Bool := Id.run do
  let mut szSum : Nat := 0
  let mut carrySum : Nat := 0
  for j in [:ch.fnCount] do
    let idx := runStartIdx + ch.startIdx + j
    if h : idx < flatFns.size then
      let f := flatFns[idx]
      szSum := szSum + tflatSize f.body
      carrySum := carrySum + tflatCarryMulOps f.body
  return szSum >= szThresh || carrySum >= stagedAutoCarryOpThreshold

private def shouldStageChunk (ctx : StagedRunCtx) (runStartIdx : Nat)
    (ch : EvalChunkData) : Bool :=
  if ch.fnCount == 0 then false
  else match ctx.stagedOpt with
  | some b => b
  | none => chunkNeedsAutoStaged ctx.szThresh ctx.flatFns runStartIdx ch

private def privatizeCmFlat (ac : AcycChunkNames) : CoreM AcycChunkNames := do
  let env ← getEnv
  if env.isExporting then
    return { ac with cmFlatNm? := ac.cmFlatNm?.map fun nm =>
      if Lean.isPrivateName nm then nm else Lean.mkPrivateName env nm }
  else
    return ac

/-- Auto-materialize a raw PHOAS `List Fn` expression into private `compile := false` `TFlatFn`
definitions with isolated per-function `rfl` bridges assembled via `List.cons` congruence,
returning `(flatFns, flatListExpr, flatFnsConstExpr, fnsFlatEqNm)`. -/
private def tryAutoMaterializePhoas (cmd : String) (auxRoot : Name)
    (fnsE : Lean.Expr) (tfs : List TFlatFn) (stagedOpt : Option Bool) :
    TermElabM (Option (List TFlatFn × Lean.Expr × Lean.Expr × Name)) := do
  let tys := mkCertTypes
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let fnEs? ← match ← resolveFnListExpr fnsE with
    | some arr => pure (some arr)
    | none => tryPeelListElems fnsE
  let some fnEs := fnEs?
    | if stagedOpt == some true then
        throwError "{cmd}: (staged := true) requires a concrete or materialized TFlatFn/Fn list"
      return none
  if tfs.length != fnEs.size || !tfs.all TFlatFn.wfCheck then
    if stagedOpt == some true then
      throwError "{cmd}: auto-materialized TFlatFn count/wfCheck mismatch \
        ({tfs.length} vs {fnEs.size})"
    return none
  let savedEnv ← getEnv
  try
    let (flatConsts, _) ← emitMatFnDefs (auxRoot ++ `autoFlat) tfs false (priv := true)
    let flatArr := flatConsts.toArray
    let mut bridgeNms : Array Name := Array.mkEmpty fnEs.size
    for i in [:fnEs.size] do
      let brNm := Lean.mkPrivateName (← getEnv)
        (auxRoot ++ `autoFlat ++ `bridge ++ Name.mkSimple s!"f{i}")
      let rhsFn := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatArr[i]!
      addKernelEqThm brNm tys.fnTy fnEs[i]! rhsFn .one
      bridgeNms := bridgeNms.push brNm
    let l2 := Level.succ (.succ .zero)
    let listFnTy := tys.listFnTy
    let consFnE := mkApp (Lean.mkConst ``List.cons [.one]) tys.fnTy
    let consArrowTy := Lean.mkForall `_ .default listFnTy listFnTy
    let nilFnE := mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
    let mut consPf := mkApp2 (Lean.mkConst ``Eq.refl [l2]) listFnTy nilFnE
    let mut restLhs := nilFnE
    let mut restRhs := nilFnE
    for revIdx in [:fnEs.size] do
      let i := fnEs.size - 1 - revIdx
      let fnLhs := fnEs[i]!
      let fnRhs := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatArr[i]!
      let hCons := mkAppN (Lean.mkConst ``congrArg [l2, l2])
        #[tys.fnTy, consArrowTy, fnLhs, fnRhs, consFnE, Lean.mkConst bridgeNms[i]!]
      consPf := mkAppN (Lean.mkConst ``congr [l2, l2])
        #[listFnTy, listFnTy, mkApp consFnE fnLhs, mkApp consFnE fnRhs,
          restLhs, restRhs, hCons, consPf]
      restLhs := mkApp2 consFnE fnLhs restLhs
      restRhs := mkApp2 consFnE fnRhs restRhs
    let flatListE := mkExprList .zero flatTy flatConsts
    let env ← getEnv
    let flatFnsNm := Lean.mkPrivateName env (auxRoot ++ `flatFns)
    let fnsFlatEqNm := Lean.mkPrivateName env (auxRoot ++ `fns_flat_eq)
    let flatFnsConstE := Lean.mkConst flatFnsNm
    let rhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatFnsConstE
    let eqTy := mkApp3 (Lean.mkConst ``Eq [l2]) listFnTy fnsE rhsE
    addPrivCertDef flatFnsNm listFlatTy flatListE
    addCertThm fnsFlatEqNm eqTy consPf
    return some (tfs, flatListE, flatFnsConstE, fnsFlatEqNm)
  catch e =>
    setEnv savedEnv
    if stagedOpt == some true then
      throwError "{cmd}: PHOAS auto-materialization failed: {e.toMessageData}"
    return none

private def emitSegChunksFromRunCore (auxNs : Name) (b : CertBaseEnv)
    (runFnsE : Lean.Expr) (flatCtx? : Option (Lean.Expr × Name))
    (run : EvalSegRun) (stagedCtx? : Option StagedRunCtx := none)
    (privFlat : Bool := false) :
    CommandElabM (Name × Name × Name) := do
  let tys := mkCertTypes
  let flatBaseE? := flatCtx?.map Prod.fst
  let thmFlatCtx? := flatCtx?.map fun (flatBaseE, fnsFlatEqNm) =>
    (runFnsE, flatBaseE, fnsFlatEqNm)
  let mut chunkNames : Array AcycChunkNames := #[]
  let mut ci : Nat := 0
  for ch in run.data.chunks do
    let ac ← emitAcycChunkDefs auxNs s!"c{ci}" b.compileCert runFnsE b.listHintsTy b.listDirTy ch
      flatBaseE? privFlat
    chunkNames := chunkNames.push (← liftCoreM <| privatizeCmFlat ac)
    ci := ci + 1
  let chunksArr := run.data.chunks.toArray
  for i in [:chunkNames.size] do
    let ac := chunkNames[i]!
    let ch := chunksArr[i]!
    let stageThis := match stagedCtx? with
      | some ctx => shouldStageChunk ctx run.startIdx ch
      | none => false
    match stagedCtx?, stageThis with
    | some ctx, true =>
      let some (flatBaseE, fnsFlatEqNm) := flatCtx?
        | throwError "seg_cert!: staged chunk emission requires TFlatFn context"
      let fnIdx0 := run.startIdx + ac.startIdx
      let chunkFlatEs := ctx.flatExprs.extract fnIdx0 (fnIdx0 + ac.fnCount)
      let chunkFlats := ctx.flatFns.extract fnIdx0 (fnIdx0 + ac.fnCount)
      let chunkExt := run.chunkExts[i]!
      liftCoreM <| emitStagedChunkThms (auxNs ++ Name.mkSimple s!"c{i}") b ac
        runFnsE flatBaseE fnsFlatEqNm chunkFlatEs chunkFlats fnIdx0 chunkExt ctx.runner
    | _, _ =>
      liftCoreM <| emitAcycChunkThms b ac thmFlatCtx?
  let mut chunkEntries : List Lean.Expr := []
  for ac in chunkNames do
    chunkEntries := chunkEntries ++ [← liftCoreM <| emitAcycCompiledChunk b ac]
  let chunkTy := mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunk)
    #[b.targE, b.ltE, b.exitsE, b.nXE]
  let chunksNm := auxNs ++ `chunks
  liftCoreM <| addCertDef chunksNm (mkApp (Lean.mkConst ``List [1]) chunkTy)
    (mkExprList 1 chunkTy chunkEntries) b.compileCert
  let fnsEqNm := auxNs ++ `fns_eq
  let maxBLeNm := auxNs ++ `maxBound_le
  let chunksFnsE := mkAppN (Lean.mkConst ``LeanQbe.T.chunksFns)
    #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
  let mut fnsEqProof : Lean.Expr := default
  let mut restFnsE := mkApp (Lean.mkConst ``List.nil [1]) tys.fnTy
  let mut maxBProof := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBound_nil)
    #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]
  let mut restChunksE := mkApp (Lean.mkConst ``List.nil [1]) chunkTy
  let nChunks := chunkNames.size
  for revIdx in [:nChunks] do
    let i := nChunks - 1 - revIdx
    let ac := chunkNames[i]!
    let chunkVal := chunkEntries[i]!
    fnsEqProof := if revIdx == 0 then
      mkApp3 (Lean.mkConst ``LeanQbe.T.slice_last_eq [1]) tys.fnTy runFnsE (mkNatLit ac.startIdx)
    else mkApp6 (Lean.mkConst ``LeanQbe.T.slice_cons_eq [1])
      tys.fnTy runFnsE restFnsE (mkNatLit ac.startIdx) (mkNatLit ac.fnCount) fnsEqProof
    maxBProof := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBound_cons)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE, chunkVal, restChunksE,
        mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE, maxBProof]
    restFnsE := mkApp3 (Lean.mkConst ``List.append [1]) tys.fnTy (Lean.mkConst ac.fnsNm) restFnsE
    restChunksE := mkApp3 (Lean.mkConst ``List.cons [1]) chunkTy chunkVal restChunksE
  liftCoreM <| addCertThm fnsEqNm
    (mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy runFnsE chunksFnsE) fnsEqProof
  let maxBLeProp ← liftTermElabM do
    let lhs := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBound)
      #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
    instantiateMVars (← mkAppM ``LE.le #[lhs, b.maxBE])
  liftCoreM <| addCertThm maxBLeNm maxBLeProp maxBProof
  return (chunksNm, fnsEqNm, maxBLeNm)

private def emitSegChunksFromRun (segNm auxNs : Name) (b : CertBaseEnv)
    (runFnsE : Lean.Expr) (flatCtx? : Option (Lean.Expr × Name))
    (run : EvalSegRun) (stagedCtx? : Option StagedRunCtx := none)
    (privFlat : Bool := false) : CommandElabM Unit := do
  let (chunksNm, fnsEqNm, maxBLeNm) ←
    emitSegChunksFromRunCore auxNs b runFnsE flatCtx? run stagedCtx? privFlat
  liftCoreM do
    let segTy := mkAppN (Lean.mkConst ``LeanQbe.T.SegChunks)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]
    let segVal := mkAppN (Lean.mkConst ``LeanQbe.T.SegChunks.mk)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE,
        runFnsE, Lean.mkConst chunksNm, Lean.mkConst fnsEqNm, Lean.mkConst maxBLeNm]
    addCertDef segNm segTy segVal b.compileCert

private def evalLoweredFlatTablesAux (I : Isa) (lt : LegalTarget)
    (items : List (TFlatFn × Except (Fn → I.Hints) I.Hints)) :
    Except String
      (List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry)) :=
  let tasks := items.map fun (f, hSrc) => Task.spawn fun () =>
    if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
    else
      let ef := earlyOptFlat f
      if !ef.supportsSourceTables lt then .error s!"{f.name}: unsupported source op for target"
      else
        let (h, mf) := match hSrc with
          | .ok h => (h, midStageFlatWithTables lt h.crossData ef)
          | .error hintsOf =>
            let mf := midStageFlatTables lt ef
            (hintsOf mf.toFn, mf)
        let ext := TFlat.ext mf.body; let ftbls := TFlat.tables mf.body
        match Rega.lowerFlatFnTables I h ext mf ftbls with
        | .ok c => .ok (f.name, h, I.postPair c, ext, ftbls, mf.sig)
        | .error e => .error s!"{f.name}: {e}"
  collectTasks tasks

private def evalLoweredPhoasTablesAux (I : Isa) (lt : LegalTarget)
    (items : List (Fn × Except (Fn → I.Hints) I.Hints)) :
    Except String
      (List (Sym × I.Hints × List I.Directive × Rega.Ext × List CallTable × SigEntry)) :=
  let tasks := items.map fun (f, hSrc) => Task.spawn fun () =>
    let ef0 := f.earlyOpt
    let ef : Fn := ⟨ef0.name, ef0.as, ef0.rs, denoteFunc (reifyFunc ef0.body)⟩
    if !ef.body.supportsSourceTables lt then .error s!"{f.name}: unsupported source op for target"
    else
      let (h, mf) := match hSrc with
        | .ok h => (h, Fn.midFromEarlyWithTables lt h.crossData ef)
        | .error hintsOf =>
          let mf := Fn.midFromEarlyTables lt ef
          (hintsOf mf, mf)
      let ext := mf.ext; let ftbls := mf.tables
      match Rega.lowerFn I h ext mf ftbls with
      | .ok c => .ok (f.name, h, I.postPair c, ext, ftbls, mf.sig)
      | .error e => .error s!"{f.name}: {e}"
  collectTasks tasks

private def wrapTablesRun (fnCount : Nat) (md : EvalModuleData) : List EvalSegRun :=
  [{ startIdx := 0, fnCount, isLastFull := true, data := md, chunkExts := #[] }]

def makeLinkedTablesFlatEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (tablesOpt : Option (List CallTable))
    (hs : List I.Hints) [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun fs => do
  if fs.length != hs.length then
    throw s!"linked_seg_cert_tables!: fn/hints length mismatch ({fs.length} vs {hs.length})"
  let lowered ← evalLoweredFlatTablesAux I lt ((fs.zip hs).map fun (f, h) => (f, .ok h))
  wrapTablesRun fs.length <$>
    evalLinkedChunksTablesCore I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
      tablesOpt lowered

def makeLinkedTablesFlatLiveEvaluator (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (tablesOpt : Option (List CallTable))
    (hintsOf : Fn → I.Hints) [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun fs => do
  let lowered ← evalLoweredFlatTablesAux I lt (fs.map fun f => (f, .error hintsOf))
  wrapTablesRun fs.length <$>
    evalLinkedChunksTablesCore I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
      tablesOpt lowered

def evalLinkedTablesPhoasLive (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (tablesOpt : Option (List CallTable))
    (hintsOf : Fn → I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun _ => do
  let lowered ← evalLoweredPhoasTablesAux I lt (fs.map fun f => (f, .error hintsOf))
  wrapTablesRun fs.length <$>
    evalLinkedChunksTablesCore I raBytes ext0 exits nX chunkSize maxBound maxDirs pruneExt
      tablesOpt lowered

def evalLinkedTablesPhoasHints (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (chunkSize maxBound maxDirs : Nat) (pruneExt : Bool) (tablesOpt : Option (List CallTable))
    (hs : List I.Hints) (fs : List Fn)
    [Lean.ToExpr (List I.Hints)] [Lean.ToExpr (List I.Directive)] :
    List TFlatFn → Except String (List EvalSegRun) := fun _ => do
  if fs.length != hs.length then
    throw s!"linked_seg_cert_tables!: fn/hints length mismatch ({fs.length} vs {hs.length})"
  let lowered ← evalLoweredPhoasTablesAux I lt ((fs.zip hs).map fun (f, h) => (f, .ok h))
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
  let mut chunkNames : Array AcycChunkNames := #[]; let mut ci : Nat := 0
  for ch in md.chunks do
    let ac ← emitAcycChunkDefs auxNs s!"c{ci}" b.compileCert runFnsE b.listHintsTy b.listDirTy ch
      flatBaseE?
    chunkNames := chunkNames.push (← liftCoreM <| privatizeCmFlat ac)
    ci := ci + 1
  for ac in chunkNames do
    liftCoreM <| emitAcycChunkTablesThms b tablesE ac thmFlatCtx?
  let mut chunkEntries : List Lean.Expr := []
  for ac in chunkNames do
    chunkEntries := chunkEntries ++ [← liftCoreM <| emitAcycCompiledChunkTables b tablesE ac]
  let chunkTy := mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables)
    #[b.targE, b.ltE, tablesE, b.exitsE, b.nXE]
  let chunksNm := auxNs ++ `chunks
  liftCoreM <| addCertDef chunksNm (mkApp (Lean.mkConst ``List [1]) chunkTy)
    (mkExprList 1 chunkTy chunkEntries) b.compileCert
  let fnsEqNm := auxNs ++ `fns_eq; let maxBLeNm := auxNs ++ `maxBound_le
  let chunksFnsE := mkAppN (Lean.mkConst ``LeanQbe.T.chunksFnsTables)
    #[b.targE, b.ltE, tablesE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
  let mut fnsEqProof : Lean.Expr := default
  let mut restFnsE := mkApp (Lean.mkConst ``List.nil [1]) tys.fnTy
  let mut maxBProof := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBoundTables_nil)
    #[b.targE, b.ltE, tablesE, b.exitsE, b.nXE, b.maxBE]
  let mut restChunksE := mkApp (Lean.mkConst ``List.nil [1]) chunkTy
  let nChunks := chunkNames.size
  for revIdx in [:nChunks] do
    let i := nChunks - 1 - revIdx
    let ac := chunkNames[i]!; let chunkVal := chunkEntries[i]!
    fnsEqProof := if revIdx == 0 then
      mkApp3 (Lean.mkConst ``LeanQbe.T.slice_last_eq [1]) tys.fnTy runFnsE (mkNatLit ac.startIdx)
    else mkApp6 (Lean.mkConst ``LeanQbe.T.slice_cons_eq [1])
      tys.fnTy runFnsE restFnsE (mkNatLit ac.startIdx) (mkNatLit ac.fnCount) fnsEqProof
    maxBProof := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBoundTables_cons)
      #[b.targE, b.ltE, tablesE, b.exitsE, b.nXE, b.maxBE, chunkVal, restChunksE,
        mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE, maxBProof]
    restFnsE := mkApp3 (Lean.mkConst ``List.append [1]) tys.fnTy (Lean.mkConst ac.fnsNm) restFnsE
    restChunksE := mkApp3 (Lean.mkConst ``List.cons [1]) chunkTy chunkVal restChunksE
  liftCoreM <| addCertThm fnsEqNm
    (mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy runFnsE chunksFnsE) fnsEqProof
  let maxBLeProp ← liftTermElabM do
    let lhs := mkAppN (Lean.mkConst ``LeanQbe.T.chunksMaxBoundTables)
      #[b.targE, b.ltE, tablesE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
    instantiateMVars (← mkAppM ``LE.le #[lhs, b.maxBE])
  liftCoreM <| addCertThm maxBLeNm maxBLeProp maxBProof
  return (chunksNm, fnsEqNm, maxBLeNm)

private def emitLinkedTablesCert (certNm auxRoot : Name) (b : CertBaseEnv)
    (modE fnsBaseE : Lean.Expr) (flatCtx? : Option (Lean.Expr × Name)) (md : EvalModuleData)
    (userTablesE? tCleanE? : Option Lean.Expr) : CommandElabM Unit := do
  let tys := mkCertTypes
  let listTblTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.CallTable)
  let tables := md.tables
  let tablesLitE := Lean.toExpr tables
  let tablesDefNm := certNm ++ `tables
  liftCoreM <| addCertDef tablesDefNm listTblTy (userTablesE?.getD tablesLitE) b.compileCert
  let tablesE := match userTablesE? with
    | some ue => ue
    | none => if tables.isEmpty then tablesLitE else Lean.mkConst tablesDefNm
  let (chunksNm, fnsEqNm, maxBLeNm) ←
    emitLinkedTablesChunks auxRoot b tablesE fnsBaseE flatCtx? md
  let linkCheckNm := auxRoot ++ `link_check
  let linkLhs := mkAppN (Lean.mkConst ``LeanQbe.T.checkLinkListTables)
    #[b.targE, b.layoutE, b.ltE, tablesE, b.exitsE, b.nXE, b.ext0E, Lean.mkConst chunksNm]
  liftCoreM <| addKernelEqThm linkCheckNm (Lean.mkConst ``Bool) linkLhs
    (Lean.mkConst ``Bool.true) .zero
  let suppAllNm := auxRoot ++ `supportsAll
  let (suppAllTy, suppAllVal) ← liftTermElabM do
    let sVal ← mkAppM ``LeanQbe.T.supportsTablesAll_of_eq #[Lean.mkConst fnsEqNm,
      mkAppN (Lean.mkConst ``LeanQbe.T.supportsTablesAll_of_chunks)
        #[b.targE, b.ltE, tablesE, b.exitsE, b.nXE, Lean.mkConst chunksNm]]
    return (← instantiateMVars (← inferType sVal), ← instantiateMVars sVal)
  liftCoreM <| addCertThm suppAllNm suppAllTy suppAllVal
  let certTy := mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertTables)
    #[b.targE, b.layoutE, b.ltE, b.clE, modE, tablesE, b.ext0E, b.exitsE, b.nXE, b.maxBE]
  let certVal ← match tCleanE? with
    | some htclE =>
      pure <| mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertTables.ofClean)
        #[b.targE, b.layoutE, b.ltE, b.clE, modE, tablesE, b.ext0E, b.exitsE, b.nXE, b.maxBE,
          htclE, Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst fnsEqNm,
          Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
    | none =>
      if tables.isEmpty && userTablesE?.isNone then
        pure <| mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertTables.ofNil)
          #[b.targE, b.layoutE, b.ltE, b.clE, modE, b.ext0E, b.exitsE, b.nXE, b.maxBE,
            Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst fnsEqNm,
            Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
      else
        let nodupNm := auxRoot ++ `labels_nodup
        let nodupLhs ← liftTermElabM do
          let cCode ← mkAppM ``LeanQbe.T.chunksCodeTables #[Lean.mkConst chunksNm]
          let eTbls ← mkAppM ``LeanQbe.T.emitTables #[b.isaE, tablesE]
          let fullCode ← mkAppM ``HAppend.hAppend #[cCode, eTbls]
          let exLabels ← mkAppM ``List.map #[b.labelE, b.exitsE]
          let prog ← mkAppM ``HAppend.hAppend #[fullCode, exLabels]
          instantiateMVars (← mkAppM ``LeanQbe.T.TargetLayout.labelsNodup #[b.layoutE, prog])
        liftCoreM <| addKernelEqThm nodupNm (Lean.mkConst ``Bool) nodupLhs
          (Lean.mkConst ``Bool.true) .zero
        pure <| mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertTables.ofLabelsNodup)
          #[b.targE, b.layoutE, b.ltE, b.clE, modE, tablesE, b.ext0E, b.exitsE, b.nXE, b.maxBE,
            Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst nodupNm,
            Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
  liftCoreM do
    addCertDef certNm certTy certVal b.compileCert
    addCertDef (certNm ++ `exportedExt) tys.listExtTy md.finalExtLit b.compileExt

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
    let listTblTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.CallTable)
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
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
      let exclE ← elabOptTerm opts.excludeT?
        (mkApp (Lean.mkConst ``List [.zero]) tys.symTy)
        (mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy)
      let exclNames ← unsafe evalExpr (List Sym)
        (mkApp (Lean.mkConst ``List [.zero]) tys.symTy) (← instantiateMVars exclE)
      let (liveHints, hintsArgE) ← match opts.hintsT? with
        | some hintsT =>
          if isLiveHintsTerm hintsT then pure (true, ← elabSpillHintsFn b.isaE)
          else pure (false, ← instantiateMVars (← Term.elabTerm hintsT (some b.listHintsTy)))
        | none =>
          if isTables then pure (true, ← elabSpillHintsFn b.isaE)
          else throwError "{cmd}: required option `(hints := ...)` missing"
      let userTablesE? ← match opts.tablesT? with
        | none => pure none
        | some t => some <$> (instantiateMVars (← Term.elabTerm t (some listTblTy)))
      let tablesOptE := match userTablesE? with
        | none => mkApp (Lean.mkConst ``Option.none [.zero]) listTblTy
        | some te => mkApp2 (Lean.mkConst ``Option.some [.zero]) listTblTy te
      let tCleanE? ← match opts.tableCleanT? with
        | none => pure none
        | some t =>
          let tcTy := mkApp (Lean.mkConst ``LeanQbe.T.EmitTableClean) b.isaE
          some <$> (instantiateMVars (← Term.elabTerm t (some tcTy)))
      let (modE?, fnsE) ←
        if isLinked then
          let modE ← instantiateMVars
            (← Term.elabTerm targetT (some (Lean.mkConst ``LeanQbe.T.Module)))
          pure (some modE, mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) modE)
        else
          let fnsE ← instantiateMVars (← Term.elabTerm targetT (some tys.listFnTy))
          pure (none, fnsE)
      Term.synthesizeSyntheticMVarsNoPostponing
      let fnsE ← instantiateMVars fnsE
      let flatDec? ← decodeFlatSliceExpr fnsE
      let pruneExtE := Lean.mkConst (if pruneExt then ``Bool.true else ``Bool.false)
      let outTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String)
        (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.EvalSegRun))
      let runnerTy := Lean.mkForall `_ .default listFlatTy outTy
      let (flatInfo?, callE, evalInput) ← match isTables, flatDec?, liveHints with
        | false, some (flatFns, flatListE, pf), false =>
          let callE ← instantiateMVars (mkAppN (Lean.mkConst ``LeanQbe.T.makeSegCertEvaluator)
            #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize, b.maxBE,
              b.maxDirsE, pruneExtE, exclE, hintsArgE, b.toExprHintsInst, b.toExprDirInst])
          pure (some (flatFns, flatListE, pf), callE, flatFns)
        | false, some (flatFns, flatListE, pf), true =>
          let fnNm := if isLinked then ``LeanQbe.T.makeLinkedCertLiveEvaluator
            else ``LeanQbe.T.makeSegCertLiveEvaluator
          let callE ← instantiateMVars (mkAppN (Lean.mkConst fnNm)
            #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize, b.maxBE,
              b.maxDirsE, pruneExtE, exclE, hintsArgE, b.toExprHintsInst, b.toExprDirInst])
          pure (some (flatFns, flatListE, pf), callE, flatFns)
        | false, none, true =>
          let fnNm := if isLinked then ``LeanQbe.T.evalLinkedCertPhoasLive
            else ``LeanQbe.T.evalSegCertPhoasLive
          let callE ← instantiateMVars (mkAppN (Lean.mkConst fnNm)
            #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize, b.maxBE,
              b.maxDirsE, pruneExtE, exclE, hintsArgE, fnsE, b.toExprHintsInst, b.toExprDirInst])
          pure (none, callE, [])
        | false, none, false =>
          let callE ← instantiateMVars (mkAppN (Lean.mkConst ``LeanQbe.T.evalSegCertPhoasHints)
            #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize, b.maxBE,
              b.maxDirsE, pruneExtE, exclE, hintsArgE, fnsE, b.toExprHintsInst, b.toExprDirInst])
          pure (none, callE, [])
        | true, some (flatFns, flatListE, pf), false =>
          let callE ← instantiateMVars
            (mkAppN (Lean.mkConst ``LeanQbe.T.makeLinkedTablesFlatEvaluator)
              #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize, b.maxBE,
                b.maxDirsE, pruneExtE, tablesOptE, hintsArgE, b.toExprHintsInst, b.toExprDirInst])
          pure (some (flatFns, flatListE, pf), callE, flatFns)
        | true, some (flatFns, flatListE, pf), true =>
          let callE ← instantiateMVars
            (mkAppN (Lean.mkConst ``LeanQbe.T.makeLinkedTablesFlatLiveEvaluator)
              #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize, b.maxBE,
                b.maxDirsE, pruneExtE, tablesOptE, hintsArgE, b.toExprHintsInst, b.toExprDirInst])
          pure (some (flatFns, flatListE, pf), callE, flatFns)
        | true, none, true =>
          let callE ← instantiateMVars
            (mkAppN (Lean.mkConst ``LeanQbe.T.evalLinkedTablesPhoasLive)
              #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize, b.maxBE,
                b.maxDirsE, pruneExtE, tablesOptE, hintsArgE, fnsE,
                b.toExprHintsInst, b.toExprDirInst])
          pure (none, callE, [])
        | true, none, false =>
          let callE ← instantiateMVars
            (mkAppN (Lean.mkConst ``LeanQbe.T.evalLinkedTablesPhoasHints)
              #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, mkNatLit chunkSize, b.maxBE,
                b.maxDirsE, pruneExtE, tablesOptE, hintsArgE, fnsE,
                b.toExprHintsInst, b.toExprDirInst])
          pure (none, callE, [])
      let evalRuns ← unsafe evalExpr (List TFlatFn → Except String (List EvalSegRun))
        runnerTy callE
      let runs ← match evalRuns evalInput with
        | .error e => throwError "{cmd}: {e}"
        | .ok rs => pure rs
      let (flatResolved?, privFlat) :
          Option (List TFlatFn × Lean.Expr × Sum Lean.Expr (Lean.Expr × Name)) × Bool ←
        match flatInfo? with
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
                throwError "{cmd}: (staged := true) requires a materialized TFlatFn/denoteFunc list"
              pure (none, false)
          else
            pure (none, false)
      let (flatOut?, stagedCtx?) :
          Option (Sum (Lean.Expr × Lean.Expr) (Lean.Expr × Name)) × Option StagedRunCtx ←
        match flatResolved? with
        | some (flatFns, flatListE, pfOrEmitted) =>
          let flatArr := flatFns.toArray
          let szThresh := if isLinked then 100 else stagedAutoThreshold
          let needsRunner := !isTables && match stagedOpt with
            | some flag => flag
            | none => runs.any fun r =>
              r.data.chunks.any (chunkNeedsAutoStaged szThresh flatArr r.startIdx)
          let stagedCtx? : Option StagedRunCtx ←
            if needsRunner then
              let some flatExprs ← tryPeelListElems flatListE
                | throwError "{cmd}: failed to peel decoded TFlatFn list"
              let hintsForStagedE ←
                if liveHints then
                  let some hLit := runs.head?.bind (·.hintsLit?)
                    | throwError "{cmd}: internal error (missing live hints literal)"
                  pure hLit
                else
                  pure hintsArgE
              let runner ← makeElabStagedRunner b hintsForStagedE
              pure (some { flatExprs, flatFns := flatArr, stagedOpt, szThresh, runner })
            else
              pure none
          let out := match pfOrEmitted with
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
        let rhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
          flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatFnsConstE
        let eqTy := mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy fnsBaseE rhsE
        liftCoreM do
          addCertDef flatFnsNm listFlatTy flatListE false
          addCertThm fnsFlatEqNm eqTy pf
        pure (some (flatFnsConstE, fnsFlatEqNm))
      | some (.inr (flatFnsConstE, fnsFlatEqNm)) =>
        pure (some (flatFnsConstE, fnsFlatEqNm))
      | none => pure none
    match modE? with
    | some modE =>
      let some run := runs.head?
        | throwError "{cmd}: internal error (empty run list)"
      if isTables then
        emitLinkedTablesCert certNm auxRoot b modE fnsBaseE flatCtx? run.data userTablesE? tCleanE?
      else
        let (chunksNm, fnsEqNm, maxBLeNm) ←
          emitSegChunksFromRunCore auxRoot b fnsBaseE flatCtx? run stagedCtx? privFlat
        let linkCheckNm := auxRoot ++ `link_check
        let linkLhs := mkAppN (Lean.mkConst ``LeanQbe.T.checkLinkList)
          #[b.targE, b.layoutE, b.ltE, b.exitsE, b.nXE, b.ext0E, Lean.mkConst chunksNm]
        liftCoreM <| addKernelEqThm linkCheckNm (Lean.mkConst ``Bool) linkLhs
          (Lean.mkConst ``Bool.true) .zero
        let suppAllNm := auxRoot ++ `supportsAll
        let (suppAllTy, suppAllVal) ← liftTermElabM do
          let sVal ← mkAppM ``LeanQbe.T.supportsAll_of_eq #[Lean.mkConst fnsEqNm,
            mkAppN (Lean.mkConst ``LeanQbe.T.supportsAll_of_chunks)
              #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]]
          return (← instantiateMVars (← inferType sVal), ← instantiateMVars sVal)
        liftCoreM do
          addCertThm suppAllNm suppAllTy suppAllVal
          addCertDef certNm
            (mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCert)
              #[b.targE, b.layoutE, b.ltE, b.clE, modE, b.ext0E, b.exitsE, b.nXE, b.maxBE])
            (mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCert.mk)
              #[b.targE, b.layoutE, b.ltE, b.clE, modE, b.ext0E, b.exitsE, b.nXE, b.maxBE,
                Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst fnsEqNm,
                Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]) b.compileCert
          addCertDef (certNm ++ `exportedExt) tys.listExtTy run.data.finalExtLit b.compileExt
    | none =>
      if !hasExcl then
        let some run := runs.head?
          | throwError "{cmd}: internal error (empty run list)"
        emitSegChunksFromRun certNm auxRoot b fnsBaseE flatCtx? run stagedCtx? privFlat
      else
        let mut pi : Nat := 0
        for run in runs do
          let pNm := certNm ++ Name.mkSimple s!"part{pi}"
          let pAux := pNm ++ `aux
          let pFnsNm := pAux ++ `runFns
          let sliceFnsE := mkSliceExpr tys.fnTy fnsBaseE run.startIdx run.fnCount false 1
          liftCoreM <| addCertDef pFnsNm tys.listFnTy sliceFnsE b.compileCert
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
              let sliceEqPf := mkAppN (Lean.mkConst ``LeanQbe.T.map_slice_eq [.zero, .one])
                #[flatTy, tys.fnTy, Lean.mkConst ``LeanQbe.T.TFlatFn.toFn, fnsBaseE,
                  flatFnsConstE, Lean.mkConst fnsFlatEqNm, mkNatLit run.startIdx,
                  mkNatLit run.fnCount]
              let pEqTy := mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy (Lean.mkConst pFnsNm)
                (mkApp4 (Lean.mkConst ``List.map [.zero, .one]) flatTy tys.fnTy
                  (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst pFlatNm))
              liftCoreM do
                if privFlat then addPrivCertDef pFlatNm listFlatTy sliceFlatE
                else addCertDef pFlatNm listFlatTy sliceFlatE false
                addCertThm pEqNm pEqTy sliceEqPf
              pure (some (Lean.mkConst pFlatNm, pEqNm))
            | none => pure none
          emitSegChunksFromRun pNm pAux b (Lean.mkConst pFnsNm) pFlatCtx? run stagedCtx? privFlat
          pi := pi + 1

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
    | throwError "emitStagedSegChunksPriv: empty chunk list"
  let tys := mkCertTypes
  let ac0 ← emitAcycChunkDefs auxNs "c0" b.compileCert runFnsE b.listHintsTy b.listDirTy ch
    (some flatBaseE)
  let ac ← liftCoreM <| privatizeCmFlat ac0
  liftCoreM <| emitStagedChunkThms auxNs b ac runFnsE flatBaseE fnsFlatEqNm
    #[flatFnE] #[default] 0 [] (fun _ _ _ => pure sd.pass)
  let chunkEntry ← liftCoreM <| emitAcycCompiledChunk b ac
  let chunkTy := mkAppN (Lean.mkConst `LeanQbe.T.CompiledChunk)
    #[b.targE, b.ltE, b.exitsE, b.nXE]
  let chunksNm := auxNs ++ `chunks
  liftCoreM <| addCertDef chunksNm (mkApp (Lean.mkConst ``List [1]) chunkTy)
    (mkExprList 1 chunkTy [chunkEntry]) b.compileCert
  let fnsEqNm := auxNs ++ `fns_eq
  let maxBLeNm := auxNs ++ `maxBound_le
  let chunksFnsE := mkAppN (Lean.mkConst `LeanQbe.T.chunksFns)
    #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
  let fnsEqProof := mkApp3 (Lean.mkConst `LeanQbe.T.slice_last_eq [1])
    tys.fnTy runFnsE (mkNatLit 0)
  let maxBProof := mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound_cons)
    #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE, chunkEntry,
      mkApp (Lean.mkConst ``List.nil [1]) chunkTy, mkApp (Lean.mkConst ``Nat.le_refl) b.maxBE,
      mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound_nil)
        #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]]
  liftCoreM <| addCertThm fnsEqNm
    (mkApp3 (Lean.mkConst ``Eq [2]) tys.listFnTy runFnsE chunksFnsE) fnsEqProof
  let maxBLeProp ← liftTermElabM do
    let lhs := mkAppN (Lean.mkConst `LeanQbe.T.chunksMaxBound)
      #[b.targE, b.ltE, b.exitsE, b.nXE, Lean.mkConst chunksNm]
    instantiateMVars (← mkAppM ``LE.le #[lhs, b.maxBE])
  liftCoreM do
    addCertThm maxBLeNm maxBLeProp maxBProof
    let segTy := mkAppN (Lean.mkConst `LeanQbe.T.SegChunks)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE]
    let segVal := mkAppN (Lean.mkConst `LeanQbe.T.SegChunks.mk)
      #[b.targE, b.ltE, b.exitsE, b.nXE, b.maxBE,
        runFnsE, Lean.mkConst chunksNm, Lean.mkConst fnsEqNm, Lean.mkConst maxBLeNm]
    addCertDef segNm segTy segVal b.compileCert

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
      | throwError "fn_cert!: required option `(hints := ...)` missing"
    let tys := mkCertTypes
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
    let (b, flatFnE, evalRes) ← liftTermElabM do
      let b ← elabCertBase targT layoutT ltT clT opts.base
      let pruneExt ← evalBoolOpt opts.base.pruneExtT? true
      let stagedOpt ← evalOptBoolOpt opts.stagedT?
      let hintTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) b.isaE
      let liveHints := isLiveHintsTerm hintT
      let hintE ←
        if liveHints then
          elabSpillHintsFn b.isaE
        else
          instantiateMVars (← Term.elabTerm hintT (some hintTy))
      let flatFnE ← instantiateMVars (← Term.elabTerm flatFnT (some flatTy))
      Term.synthesizeSyntheticMVarsNoPostponing
      let singleFnE := mkExprList 1 tys.fnTy
        [mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatFnE]
      let some (flatFns, _, _) ← decodeFlatSliceExpr singleFnE
        | throwError "fn_cert!: flatFnExpr must decode to a concrete TFlatFn literal"
      let [f] := flatFns
        | throwError "fn_cert!: expected singleton TFlatFn"
      let useStaged := stagedOpt.getD (needsAutoStaged f)
      if useStaged then
        let hintsE := if liveHints then hintE else mkExprList .zero hintTy [hintE]
        let sd ← runStagedFnEval "fn_cert!" b pruneExt hintsE flatFns liveHints
        return (b, flatFnE, Sum.inr sd)
      let pruneExtE := Lean.mkConst (if pruneExt then ``Bool.true else ``Bool.false)
      let outTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String)
        (Lean.mkConst ``LeanQbe.T.EvalModuleData)
      let runnerTy := Lean.mkForall `_ .default listFlatTy outTy
      let evalFn := if liveHints then ``LeanQbe.T.makeFnCertLiveEvaluator
        else ``LeanQbe.T.makeFnCertEvaluator
      let callE ← instantiateMVars (mkAppN (Lean.mkConst evalFn)
        #[b.isaE, b.ltE, b.raE, b.ext0E, b.exitsE, b.nXE, b.maxBE, pruneExtE, hintE,
          b.toExprHintsInst, b.toExprDirInst])
      let runner ← unsafe evalExpr (List TFlatFn → Except String EvalModuleData) runnerTy callE
      match runner flatFns with
      | .error e => throwError "fn_cert!: {e}"
      | .ok md => return (b, flatFnE, Sum.inl md)
    let fnSingletonE := mkExprList 1 tys.fnTy
      [mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatFnE]
    let flatSingletonE := mkExprList .zero flatTy [flatFnE]
    let flatFnsNm := auxNs ++ `flatFns
    let fnsFlatEqNm := auxNs ++ `fns_flat_eq
    let rhsE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy tys.fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst flatFnsNm)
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
