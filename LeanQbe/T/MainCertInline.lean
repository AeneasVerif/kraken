module

public import LeanQbe.T.MainCertInlineProof
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainInline
public meta import Lean
public meta import LeanQbe.T.MainCertInlineMeta

/-!
# Certified Inlined Compilation Bridge & `inline_mod!` Materializer (`MainCertInline`)

Re-exports `LeanQbe.T.MainCertInlineProof` alongside the `inline_mod!` MetaM materializer.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

meta section

open Lean Elab Command Meta
open InlineMeta

/-- `inline_mod! inlModName srcMod policy [(compile := ...)]` evaluates
`srcMod.optInlinePolicy policy` once in MetaM, emits `(flat.f{i}, fn.f{i})` literal `TFlatFn`
and `TFlatFn.toFn` definitions (noncomputable by default unless `(compile := true)`), and proves
`inlModName.eq`, `inlModName.fns_eq`, and `inlModName.fns_flat_eq`. -/
scoped syntax "inline_mod! " ident term:arg term:arg ("(" ident " := " term ")")* : command

scoped elab_rules : command
  | `(inline_mod! $inlId $srcModT $policyT $[($optKeys := $optVals)]*) => do
    let ns ← getCurrNamespace
    let inlNm := ns ++ inlId.getId
    let mut compile := false
    for i in [:optKeys.size] do
      match optKeys[i]!.getId with
      | `compile => compile ← evalBoolInlineOpt optVals[i]!
      | k => throwErrorAt optKeys[i]! "inline_mod!: unknown option '{k}'"
    let (matData, optInlE) ← liftTermElabM do
      let (srcModE, policyE) ← elabModAndPolicy srcModT policyT
      let callE := mkApp2 (Lean.mkConst ``LeanQbe.T.evalOptInlinePolicyData) srcModE policyE
      let matData ← unsafe evalExpr MatModData (Lean.mkConst ``LeanQbe.T.MatModData) callE
      let optInlE ← instantiateMVars
        (mkApp2 (Lean.mkConst ``LeanQbe.T.Module.optInlinePolicy) srcModE policyE)
      return (matData, optInlE)
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let fnTy := Lean.mkConst ``LeanQbe.T.Fn
    let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
    let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
    let modTy := Lean.mkConst ``LeanQbe.T.Module
    liftCoreM do
      let tfs := matData.fns.map MatFnData.toTFlatFn
      let (flatConsts, fnConsts) ← emitMatFnDefs inlNm tfs compile
      let flatFnsNm := inlNm ++ `flatFns
      addCertDef flatFnsNm listFlatTy (mkListLit .zero flatTy flatConsts) compile
      addCertDef inlNm modTy (matModExpr fnConsts matData) compile
      let modFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst inlNm)
      let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
        flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst flatFnsNm)
      addKernelEqThm (inlNm ++ `fns_flat_eq) listFnTy modFnsE mapFlatE .one
      addKernelEqThm (inlNm ++ `eq) modTy (Lean.mkConst inlNm) optInlE .one
    let (fnsEqTy, fnsEqProof) ← liftTermElabM do
      let proof ← mkAppM ``congrArg
        #[Lean.mkConst ``LeanQbe.T.Module.fns, Lean.mkConst (inlNm ++ `eq)]
      return (← instantiateMVars (← inferType proof), ← instantiateMVars proof)
    liftCoreM <| addCertThm (inlNm ++ `fns_eq) fnsEqTy fnsEqProof

end

end LeanQbe.T
