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
# Materialized `TFlatFn` Data Leaf for `artSolverModule` (`ArtFlat`)

Materializes all `6` C0 bridge functions of
`LeanQbe.T.Examples.Bitblast.Src.ArtSolver.artSolverModule` into exposed, noncomputable
(`compile := false`) `TFlatFn` definitions (`artFlatFns` and `artFlatMod`) with kernel-checked
`rfl` bridges (`artFlatMod_fns_flat_eq`, `artFlatMod_fns_eq`, `artFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Build

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver

public section

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `artFlatMod
  let srcModE := Lean.mkConst ``artSolverModule
  let tfs : List TFlatFn :=
    artSolverModule.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs pfx tfs false
    let fnsNm := ns ++ `artFlatFns
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    let modNm := ns ++ `artFlatMod
    let modVal := mkApp3 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `artFlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    addKernelEqThm (ns ++ `artFlatMod_fns_eq) listFnTy flatModFnsE srcModFnsE .one

end

/-- Whole-module equality between materialized `artFlatMod` and `artSolverModule`. -/
theorem artFlatMod_eq : artFlatMod = artSolverModule :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    artFlatMod_fns_eq

end

end LeanQbe.T.Examples.Bitblast.Build
