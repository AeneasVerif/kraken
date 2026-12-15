module

public import LeanQbe.T.MainLink
public meta import Lean
public meta import LeanQbe.T.MainLink
public meta import LeanQbe.T.MainSplice

/-!
# Meta Chunk Literal Splicing (`splice_chunk_literals`)

Command elaborator evaluating `compileModule` and `sigBoundsOf` in the meta interpreter via
`Lean.ToExpr` + `unsafe evalExpr` and emitting pure literal kernel definitions for `code`,
`bounds`, and `sigBounds`. Used alongside `compileCheckedLit` in `MainLink.lean` so downstream
`sigBounds`, `checkLink`, and `checkLinkList` inspect pure literals and never re-evaluate
`compileModule` in the kernel. Kept separate from `MainLink.lean` so `MainLink` stays
`Lean`-meta-free.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T

public section

/-- `splice_chunk_literals codeId boundsId sigsId isa lt raBytes ext exits nX fs hints`
evaluates `compileModule` and `sigBoundsOf` in the meta interpreter and adds three safe literal
kernel definitions (`codeId : List isa.Directive`, `boundsId : List (Sym × Nat)`,
`sigsId : List (SigEntry × Nat)`). -/
syntax (name := spliceChunkLiteralsCmd)
  "splice_chunk_literals " ident ident ident
  term:arg term:arg term:arg term:arg term:arg
  term:arg term:arg term:arg : command

end

meta section

open Lean Elab Command Term Meta

@[noinline, nospecialize] private def toExprNoSpec {α : Type} [Lean.ToExpr α] (x : α) :
    Lean.Expr :=
  Lean.toExpr x

@[nospecialize] public def evalChunkLiterals (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fs : List Fn) (hints : List I.Hints)
    [Lean.ToExpr (List I.Directive)] :
    Except String (List Lean.Expr) := do
  let (code, bounds) ← compileModule I lt raBytes extCallees exits nX fs hints
  let sigs := sigBoundsOf lt fs bounds
  pure [toExprNoSpec code, toExprNoSpec bounds, toExprNoSpec sigs]

@[noinline] private def instM (e : Lean.Expr) : MetaM Lean.Expr := do
  if !e.hasMVar then return e
  modifyGet fun s =>
    let (r, mctx) := Lean.instantiateMVarsCore s.mctx e
    (r, { s with mctx })

private def elabArgList (stx : Syntax) : List (Nat × Lean.Expr) → TermElabM (List Lean.Expr)
  | [] => return []
  | (idx, ty) :: rest => do
    let e ← elabTerm (stx.getArg idx) (some ty)
    return e :: (← elabArgList stx rest)

@[command_elab spliceChunkLiteralsCmd]
public def elabSpliceChunkLiterals : CommandElab := fun stx => do
  unless stx.isOfKind ``spliceChunkLiteralsCmd && stx.getNumArgs == 12 do
    throw (.internal unsupportedSyntaxExceptionId)
  let ns ← getCurrNamespace
  let tys := mkCertTypes
  let (codeTy, res) ← liftTermElabM do
    let listC := Lean.mkConst ``List [.zero]
    let isaE ← elabTerm (stx.getArg 4) (some (mkConst ``LeanQbe.T.Isa))
    let args ← elabArgList stx [
      (5, mkConst ``LeanQbe.T.LegalTarget),
      (6, tys.natTy),
      (7, tys.listExtTy),
      (8, mkApp listC tys.symTy),
      (9, tys.natTy),
      (10, tys.listFnTy),
      (11, mkApp listC (mkApp (mkConst ``LeanQbe.T.Isa.Hints) isaE))
    ]
    let (_, toExprInst) ← synthIsaToExpr isaE
    synthesizeSyntheticMVarsNoPostponing
    let callE ← instM <| mkApp
      (args.foldl mkApp (mkApp (mkConst ``LeanQbe.T.evalChunkLiterals) isaE)) toExprInst
    let outTy := mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String)
      (mkApp listC (mkConst ``Lean.Expr))
    let evalRes ← unsafe evalExpr (Except String (List Lean.Expr)) outTy callE
    let cTy ← instM (mkApp listC (mkApp (mkConst ``LeanQbe.T.Isa.Directive) isaE))
    return (cTy, evalRes)
  match res with
  | .ok [codeLit, boundsLit, sigsLit] =>
    liftCoreM do
      addCertDef (ns ++ (stx.getArg 1).getId) codeTy codeLit true
      addCertDef (ns ++ (stx.getArg 2).getId) tys.listBoundsTy boundsLit true
      addCertDef (ns ++ (stx.getArg 3).getId) tys.listExtTy sigsLit true
  | other =>
    let msg := match other with
      | .error e => s!"splice_chunk_literals: {e}"
      | _ => "splice_chunk_literals: unexpected evaluation result"
    throw (.error (← getRef) (MessageData.ofFormat msg))

end

end LeanQbe.T
