/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkReuseCover
public meta import Lean
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.MainCertFlatDecode
public meta import LeanQbe.T.MainLinkReuseCover

/-!
# Meta Elaborators for Callee-Cover & Pruned-Ext Literals (`MainLinkReuseElab`)

Arch-neutral meta command elaborators (`eval_raw_callees!`, `eval_pruned_ext!`) emitting flat
literal `List SigEntry` and `List (SigEntry × Nat)` definitions for `MainLinkReuseCover` without
kernel `Fn.mid` evaluation or `pruneExt` allocation over large prefix tables.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T

public section

/-- `eval_raw_callees! outName legalTarget fnsExpr` computes deduplicated raw legal callees of
`fnsExpr` in compiled meta code and emits `@[expose] def outName : List SigEntry := <literal>`. -/
scoped syntax (name := evalRawCalleesCmd) "eval_raw_callees! " ident term:arg term:arg : command

/-- `eval_pruned_ext! outName calleesExpr accExpr` computes `pruneExt calleesExpr accExpr` in
compiled meta code and emits `@[expose] def outName : List (SigEntry × Nat) := <literal>`. -/
scoped syntax (name := evalPrunedExtCmd) "eval_pruned_ext! " ident term:arg term:arg : command

end

meta section

open Lean Elab Command Meta

private def hasSigEntry (g : SigEntry) : List SigEntry → Bool
  | [] => false
  | x :: xs => if SigEntry.beq g x then true else hasSigEntry g xs

private def addDedup (lt? : Option LegalTarget) (acc : List SigEntry) :
    List SigEntry → List SigEntry
  | [] => acc
  | s :: ss =>
    let g := match lt? with | some lt => sigEntryLegal lt s | none => s
    addDedup lt? (if hasSigEntry g acc then acc else g :: acc) ss

/-- Deduplicate a list of `SigEntry` values preserving first occurrence via `SigEntry.beq`. -/
public def dedupSigEntries (gs : List SigEntry) : List SigEntry :=
  (addDedup none [] gs).reverse

private def collectRawDedup (lt : LegalTarget) (acc : List SigEntry) :
    List Fn → List SigEntry
  | [] => acc.reverse
  | f :: fs => collectRawDedup lt (addDedup (some lt) acc f.rawCalls) fs

@[noinline, nospecialize] private def toExprNoSpec {α : Type} [Lean.ToExpr α] (x : α) :
    Lean.Expr :=
  Lean.toExpr x

/-- Evaluate deduplicated `(f.rawCalls.map (sigEntryLegal lt))` over `fs` in compiled meta code
and return the flat `List SigEntry` literal expression. -/
public def evalRawCalleesLit (lt : LegalTarget) (fs : List Fn) : Lean.Expr :=
  toExprNoSpec (collectRawDedup lt [] fs)

private def collectFlatDedup (lt : LegalTarget) (acc : List SigEntry) :
    List TFlatFn → List SigEntry
  | [] => acc.reverse
  | tf :: tfs => collectFlatDedup lt (addDedup (some lt) acc tf.toFn.rawCalls) tfs

/-- Flat-list variant of `evalRawCalleesLit` over `.olean`-decoded `List TFlatFn`. -/
public def evalRawCalleesFlatLit (lt : LegalTarget) (tfs : List TFlatFn) : Lean.Expr :=
  toExprNoSpec (collectFlatDedup lt [] tfs)

/-- Evaluate `pruneExt S acc` in compiled meta code and return the flat `List (SigEntry × Nat)`
literal expression. -/
public def evalPrunedExtLit (S : List SigEntry) (acc : List (SigEntry × Nat)) : Lean.Expr :=
  toExprNoSpec (pruneExt S acc)

@[noinline] private def instM (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  modifyGet fun s =>
    let (r, mctx) := Lean.instantiateMVarsCore s.mctx e
    (r, { s with mctx })

@[noinline] private def evalReuseMeta (isPruned : Bool) (aE bE : Lean.Expr) : MetaM Lean.Expr := do
  let aE ← instM aE
  let bE ← instM bE
  if !isPruned then
    match (← decodeFlatSliceExpr bE) with
    | some (flatFns, _, _) =>
        let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.TFlatFn)
        let runnerTy := Lean.mkForall `_ .default listFlatTy (Lean.mkConst ``Lean.Expr)
        let callE := mkApp (Lean.mkConst ``LeanQbe.T.evalRawCalleesFlatLit) aE
        let runner ← unsafe evalExpr (List TFlatFn → Lean.Expr) runnerTy callE
        return runner flatFns
    | none =>
        let callE := mkApp2 (Lean.mkConst ``LeanQbe.T.evalRawCalleesLit) aE bE
        unsafe evalExpr Lean.Expr (Lean.mkConst ``Lean.Expr) callE
  else
      let callE := mkApp2 (Lean.mkConst ``LeanQbe.T.evalPrunedExtLit) aE bE
      unsafe evalExpr Lean.Expr (Lean.mkConst ``Lean.Expr) callE

@[noinline] private def elabReuseCmd (isPruned : Bool) (stx : Syntax) : CommandElabM Unit := do
  unless stx.isOfKind (if isPruned then ``evalPrunedExtCmd else ``evalRawCalleesCmd)
      && stx.getNumArgs == 4 do
    throw (.internal unsupportedSyntaxExceptionId)
  let outNm := (← getCurrNamespace) ++ (stx.getArg 1).getId
  let tys := mkCertTypes
  let aTy := if isPruned then tys.listSigTy else Lean.mkConst ``LeanQbe.T.LegalTarget
  let bTy := if isPruned then tys.listExtTy else tys.listFnTy
  let outTy := if isPruned then tys.listExtTy else tys.listSigTy
  let lit ← liftTermElabM do
    let aE ← Term.elabTerm (stx.getArg 2) (some aTy)
    let bE ← Term.elabTerm (stx.getArg 3) (some bTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    evalReuseMeta isPruned aE bE
  liftCoreM <| addCertDef outNm outTy lit true

@[scoped command_elab evalRawCalleesCmd] public def elabEvalRawCallees : CommandElab :=
  elabReuseCmd false

@[scoped command_elab evalPrunedExtCmd] public def elabEvalPrunedExt : CommandElab :=
  elabReuseCmd true

end

end LeanQbe.T
