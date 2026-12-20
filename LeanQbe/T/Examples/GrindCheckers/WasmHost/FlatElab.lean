/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.WasmHost.HostCompose
public import LeanQbe.T.MainCertInline
public meta import Lean
public meta import LeanQbe.T.MainCertInline
import LeanQbe.T.InlineLemmas

/-!
# `GrindCheckers.WasmHost.FlatElab`: Safe Per-Function `TFlatFn` Elaborator (`<= std3`)

Provides `materialize_flat_mod! <name> [f_0, f_1, ..., f_{k-1}]` with **zero `unsafe`**:
1. Delegates each function `f_i` independently to core `inline_mod! ... (InlinePolicy.const 0)`
   (keeping peak RAM bounded per function), emitting exposed `<name>.one_<i>.flat.f0 : TFlatFn`
   and `<name>.one_<i>.fn.f0 : Fn`.
2. Assembles `<name>.flatFns`, `<name>.fns`, `<name>.mod : Module`, and
   `<name>.fns_eq : <name>.mod.fns = [f_0, ..., f_{k-1}].map fnRenormNil` so `linked_seg_cert!`
   automatically uses `compileModuleFlat` + staged per-pass verification (`staged := true`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.WasmHost

open LeanQbe.T

public section

/-- Extract single-function `x = fnRenormNil y` from singleton `inline_mod!` `fns_eq`. -/
public theorem fn_eq_renormNil_of_singleton {x y : Fn} {M : Module}
    (h1 : M.fns = [x])
    (h2 : M.fns =
      ((Module.mk [y] [] [] []).optInlinePolicy (InlinePolicy.const 0)).fns) :
    x = fnRenormNil y := by
  have hnil : ∀ policy scs lcs, selectCandsForCallerWithSites policy scs [] y lcs = [] :=
    fun p s l => List.eq_nil_iff_forall_not_mem.mpr fun g hg =>
      nomatch (selectCandsForCallerWithSites_mem p s [] y l g hg)
  simp only [Module.optInlinePolicy, Module.inlinePolicy, inlineFnsPolicy, hnil, List.map_cons,
    List.map_nil] at h2
  have h : [x] = [fnRenormNil y] := h1.symm.trans h2
  exact (List.cons.inj h).1

/-- Cons step assembling `xs = ys.map fnRenormNil` from independent per-function equalities. -/
public theorem list_cons_map_renormNil (x y : Fn) (xs ys : List Fn)
    (hxy : x = fnRenormNil y) (hxs : xs = ys.map fnRenormNil) :
    x :: xs = (y :: ys).map fnRenormNil := by
  rw [List.map_cons, hxy, hxs]

/-- Nil base for `[] = [].map fnRenormNil`. -/
public theorem list_nil_map_renormNil :
    ([] : List Fn) = ([] : List Fn).map fnRenormNil := rfl

meta section

open Lean Elab Command Meta
open LeanQbe.T.InlineMeta

/-- `materialize_flat_mod! <name> [f_0, ...]` materializes each `Fn` via per-function
`inline_mod! ... (InlinePolicy.const 0)` (zero `unsafe`), builds `<name>.mod : Module`,
and proves `<name>.fns_eq : <name>.mod.fns = [f_0, ...].map fnRenormNil`. -/
syntax (name := materializeFlatModCmd) "materialize_flat_mod! " ident "[" term,* "]" : command

@[command_elab materializeFlatModCmd]
meta def elabMaterializeFlatMod : CommandElab := fun stx => do
  let `(materializeFlatModCmd| materialize_flat_mod! $modId:ident [$fnTerms,*]) := stx
    | throwUnsupportedSyntax
  let ns ← getCurrNamespace
  let modSym := modId.getId
  let baseName := ns ++ modSym
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let terms := fnTerms.getElems
  let mut origArr : Array Lean.Expr := #[]
  let mut flatConsts : Array Lean.Expr := #[]
  let mut fnConsts : Array Lean.Expr := #[]
  let mut subNames : Array Lean.Name := #[]
  for i in [0:terms.size] do
    let ft := terms[i]!
    let origE ← liftTermElabM do
      let e ← Term.elabTermEnsuringType ft fnTy
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    origArr := origArr.push origE
    let subRel := modSym ++ Name.mkSimple s!"one_{i}"
    let subId := mkIdent subRel
    let cmd ← `(command|
      open scoped LeanQbe.T in
      inline_mod! $subId (LeanQbe.T.Module.mk [$ft] [] [] []) (LeanQbe.T.InlinePolicy.const 0))
    elabCommand cmd
    let subFull := ns ++ subRel
    subNames := subNames.push subFull
    flatConsts := flatConsts.push (Lean.mkConst (subFull ++ `flat ++ `f0))
    fnConsts := fnConsts.push (Lean.mkConst (subFull ++ `fn ++ `f0))
  liftCoreM do
    let flatFnsNm := baseName ++ `flatFns
    let fnsNm := baseName ++ `fns
    let modNm := baseName ++ `mod
    addCertDef flatFnsNm listFlatTy (mkListLit .zero flatTy flatConsts.toList) false
    addCertDef fnsNm listFnTy (mkListLit .one fnTy fnConsts.toList) false
    let nilExt := mkListLit .zero (Lean.mkConst ``LeanQbe.T.Extern) []
    let nilSym := mkListLit .zero (Lean.mkConst ``LeanQbe.T.Sym) []
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) (Lean.mkConst fnsNm) nilExt nilSym
        (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal false
    -- Assemble `<name>.fns_eq : <name>.mod.fns = origList.map fnRenormNil`.
    let mut pf := Lean.mkConst ``list_nil_map_renormNil
    let mut xsTail : List Lean.Expr := []
    let mut ysTail : List Lean.Expr := []
    for j in [0:origArr.size] do
      let idx := origArr.size - 1 - j
      let xE := fnConsts[idx]!
      let yE := origArr[idx]!
      let subFull := subNames[idx]!
      let singletonX := mkListLit .one fnTy [xE]
      let h1 := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy singletonX
      let h2 := Lean.mkConst (subFull ++ `fns_eq)
      let eqI := mkApp5 (Lean.mkConst ``fn_eq_renormNil_of_singleton)
        xE yE (Lean.mkConst subFull) h1 h2
      pf := mkAppN (Lean.mkConst ``list_cons_map_renormNil)
        #[xE, yE, mkListLit .one fnTy xsTail, mkListLit .one fnTy ysTail, eqI, pf]
      xsTail := xE :: xsTail
      ysTail := yE :: ysTail
    let origListE := mkListLit .one fnTy origArr.toList
    let fnsEqTy := mkApp3 (Lean.mkConst ``Eq [2]) listFnTy
      (mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm))
      (mkApp4 (Lean.mkConst ``List.map [.one, .one]) fnTy fnTy
        (Lean.mkConst ``fnRenormNil) origListE)
    addCertThm (baseName ++ `fns_eq) fnsEqTy pf

end

end

end LeanQbe.T.Examples.GrindCheckers.WasmHost
