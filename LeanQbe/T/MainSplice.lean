module

public import LeanQbe.T.MainHints
public meta import Lean
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.MainHints

/-!
# Meta Hint Splicing (`splice_module_hints`)

Command elaborator evaluating `fns.map (Fn.computeHints isa lt)` in the meta interpreter via
`Lean.ToExpr` + `unsafe evalExpr` and adding the resulting literal hint list as a safe kernel
definition. Pure `Lean.ToExpr` instances for `Empty`, `Fmt`, and `Ty` live in `MainCertMeta`
so `MainCertMeta` never depends on `MainSplice` or `MainHints`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T

public section

/-- `splice_module_hints name isa lt fns` evaluates `fns.map (Fn.computeHints isa lt)` in the
meta interpreter using `Lean.ToExpr` and adds the resulting literal hint list as a safe kernel
definition `name : List isa.Hints`. -/
syntax (name := spliceModuleHintsCmd)
  "splice_module_hints " ident term:arg term:arg term:arg : command

end

meta section

open Lean Elab Command Term Meta

@[command_elab spliceModuleHintsCmd]
public def elabSpliceModuleHints : CommandElab := fun stx => do
  unless stx.isOfKind ``spliceModuleHintsCmd && stx.getNumArgs == 5 do
    throw (.internal unsupportedSyntaxExceptionId)
  let hDeclNm := (← getCurrNamespace) ++ (stx.getArg 1).getId
  let (hTy, hExpr) ← liftTermElabM do
    let tys := mkCertTypes
    let listC := Lean.mkConst ``List [.zero]
    let isaE ← elabTerm (stx.getArg 2) (some (mkConst ``LeanQbe.T.Isa))
    let ltE ← elabTerm (stx.getArg 3) (some (mkConst ``LeanQbe.T.LegalTarget))
    let fnsE ← elabTerm (stx.getArg 4) (some tys.listFnTy)
    let (toExprInst, _) ← synthIsaToExpr isaE
    let hintTy := mkApp (mkConst ``LeanQbe.T.Isa.Hints) isaE
    let outTy := mkApp listC hintTy
    let compFn := mkApp2 (mkConst ``LeanQbe.T.Fn.computeHints) isaE ltE
    let mapTerm := mkApp4 (mkConst ``List.map [.one, .zero]) tys.fnTy hintTy compFn fnsE
    let toExprTerm := mkApp3 (mkConst ``Lean.toExpr [.zero]) outTy toExprInst mapTerm
    let hLit ← unsafe evalExpr Lean.Expr (mkConst ``Lean.Expr) toExprTerm
    return (outTy, hLit)
  liftCoreM <| addCertDef hDeclNm hTy hExpr true

end

end LeanQbe.T
