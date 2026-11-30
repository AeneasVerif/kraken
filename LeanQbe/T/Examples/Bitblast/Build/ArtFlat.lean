/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.Bitblast.Src.ArtSolver

/-!
# Materialized `TFlatFn` Data Leaf for `ArtSolver` (`ArtFlat`)

Materializes both:
- `bvAriscaModule` (`4` certificate-opaque functions: `bv_check_miter_root`,
  `bv_eval_miter_with_retry`, `bv_fill_miter_olit`, `bv_solve_bytes_arisca`) into exposed,
  noncomputable `bvAriscaFlatFns` and `bvAriscaFlatMod` with kernel-checked `rfl` bridges
  (`bvAriscaFlatMod_fns_flat_eq`, `bvAriscaFlatMod_fns_eq`, `bvAriscaFlatMod_eq`).
- Legacy `artSolverModule` (`6` functions) into `artFlatFns` / `artFlatMod` until PR-3b updates
  `Build/{Amd64,Arm64}/{Art,ALinked,AEmitData}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Build

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver

public section

meta section

open Lean Elab Command

private def materializeArtMod (modLeaf fnsLeaf srcModName fnsFlatEqLeaf fnsEqLeaf : Name)
    (srcMod : Module) (externsExpr? : Option Lean.Expr) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let pfx := ns ++ modLeaf
  let srcModE := Lean.mkConst srcModName
  let tfs : List TFlatFn :=
    srcMod.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let extE := match externsExpr? with
    | some e => e
    | none => mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern)
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs pfx tfs false
    let fnsNm := ns ++ fnsLeaf
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    let modNm := ns ++ modLeaf
    let modVal := mkApp3 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      extE
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ fnsFlatEqLeaf) listFnTy flatModFnsE mapFlatE .one
    let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    addKernelEqThm (ns ++ fnsEqLeaf) listFnTy flatModFnsE srcModFnsE .one

run_cmd do
  materializeArtMod `bvAriscaFlatMod `bvAriscaFlatFns ``bvAriscaModule
    `bvAriscaFlatMod_fns_flat_eq `bvAriscaFlatMod_fns_eq bvAriscaModule
    (some (Lean.mkConst ``bvAriscaExterns))
  materializeArtMod `artFlatMod `artFlatFns ``artSolverModule
    `artFlatMod_fns_flat_eq `artFlatMod_fns_eq artSolverModule none

end

/-- Whole-module equality between materialized `bvAriscaFlatMod` and `bvAriscaModule`. -/
theorem bvAriscaFlatMod_eq : bvAriscaFlatMod = bvAriscaModule :=
  congrArg (fun fs => ({ fns := fs, externs := bvAriscaExterns, exits := [] } : Module))
    bvAriscaFlatMod_fns_eq

/-- Whole-module equality between legacy materialized `artFlatMod` and `artSolverModule`. -/
theorem artFlatMod_eq : artFlatMod = artSolverModule :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    artFlatMod_fns_eq

end

end LeanQbe.T.Examples.Bitblast.Build
