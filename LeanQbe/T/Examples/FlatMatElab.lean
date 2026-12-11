/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public meta import Lean
public meta import LeanQbe.T.MainCertInline

/-!
# Shared `TFlatFn` Module Materialization Helpers (`Examples.FlatMatElab`)

Factors the repeated `InlineMeta.emitMatFnDefs` / `addCertDef` / `addKernelEqThm` `run_cmd`
boilerplate shared across `Arisca`, `Bitblast`, and `Cec` `Build/*Flat.lean` data leaves.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FlatMatElab

open LeanQbe.T

public section

meta section

open Lean Elab Command

/-- Materialize `srcFns` into exposed, noncomputable `<modLeaf>.{flat,fn}.f{i}`, `<fnsLeaf>`,
`<modLeaf>`, and kernel-checked `rfl` bridges `<modLeaf>_fns_flat_eq` / `<modLeaf>_fns_eq`. -/
def materializeFlatFns (modLeaf fnsLeaf : Name) (srcFns : List Fn) (srcFnsExpr : Lean.Expr)
    (externsExpr? : Option Lean.Expr := none) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let modNm := ns ++ modLeaf
  let fnsNm := ns ++ fnsLeaf
  let tfs : List TFlatFn := srcFns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let extE := externsExpr?.getD
    (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs modNm tfs false
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      extE
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ modLeaf.appendAfter "_fns_flat_eq") listFnTy flatModFnsE mapFlatE .one
    addKernelEqThm (ns ++ modLeaf.appendAfter "_fns_eq") listFnTy flatModFnsE srcFnsExpr .one

/-- Materialize `srcMod.fns` against `Lean.mkConst srcModName`. -/
def materializeFlatMod (modLeaf fnsLeaf srcModName : Name) (srcMod : Module)
    (externsExpr? : Option Lean.Expr := none) : CommandElabM Unit :=
  materializeFlatFns modLeaf fnsLeaf srcMod.fns
    (mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst srcModName)) externsExpr?

/-- Materialize an arbitrary `List TFlatFn` shard into `<ns>.{flat,fn}.f{i}`, `<ns>.flats`,
and `<ns>.fns` (for sharded Wasm guest leaves such as `GuestFlatS*`). -/
def materializeFlatList (tfs : List TFlatFn) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs ns tfs false
    addCertDef (ns ++ `flats) listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    addCertDef (ns ++ `fns) listFnTy (InlineMeta.mkListLit .one fnTy fnConsts) false

end

end

end LeanQbe.T.Examples.FlatMatElab
