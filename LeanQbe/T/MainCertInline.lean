/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertInlineProof
public meta import Lean
public meta import LeanQbe.T.MainCertInlineMeta

/-!
# Certified Inlined Compilation Bridge & `inline_mod!` Materializer (`MainCertInline`)

Re-exports `LeanQbe.T.MainCertSegApi` and `LeanQbe.T.MainCertInlineProof` alongside the
`inline_mod!` MetaM materializer (constructing `fns_eq` directly in `CoreM` without re-inferring
`optInlinePolicy`).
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
      let inlC := Lean.mkConst inlNm
      let modFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) inlC
      let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
        flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst flatFnsNm)
      addKernelEqThm (inlNm ++ `fns_flat_eq) listFnTy modFnsE mapFlatE .one
      addKernelEqThm (inlNm ++ `eq) modTy inlC optInlE .one
      let fnsEqTy := mkApp3 (Lean.mkConst ``Eq [2]) listFnTy
        modFnsE (mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) optInlE)
      let fnsEqProof := mkAppN (Lean.mkConst ``congrArg [2, 2])
        #[modTy, listFnTy, inlC, optInlE,
          Lean.mkConst ``LeanQbe.T.Module.fns, Lean.mkConst (inlNm ++ `eq)]
      addCertThm (inlNm ++ `fns_eq) fnsEqTy fnsEqProof

end

end LeanQbe.T
