/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module

/-!
# Materialized `TFlatFn` Data Leaf for `fullHostFns` (`Arisca.Build.WasmFullFlat`)

Proof-free, arch-free data leaf materializing the `2` Track-1B host wrapper C0 functions
(`arisca_full_solve_and_check_aig`, `arisca_full_solve_and_check_bytes`) of
`LeanQbe.T.Examples.Arisca.WasmFull.fullHostFns` into exposed, noncomputable (`compile := false`)
`TFlatFn` definitions (`wasmFullFlatFns` and `wasmFullFlatMod`) with kernel-checked `rfl` bridges
(`wasmFullFlatMod_fns_flat_eq`, `wasmFullFlatMod_fns_eq`, `wasmFullFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Build

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.WasmFull

public section

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `wasmFullFlatMod
  let srcFnsE := Lean.mkConst ``LeanQbe.T.Examples.Arisca.WasmFull.fullHostFns
  let tfs : List TFlatFn :=
    fullHostFns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs pfx tfs false
    let fnsNm := ns ++ `wasmFullFlatFns
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    let modNm := ns ++ `wasmFullFlatMod
    let modVal := mkApp3 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `wasmFullFlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    addKernelEqThm (ns ++ `wasmFullFlatMod_fns_eq) listFnTy flatModFnsE srcFnsE .one

end

/-- Whole-module equality between materialized `wasmFullFlatMod` and `{ fns := fullHostFns }`. -/
theorem wasmFullFlatMod_eq : wasmFullFlatMod = ({ fns := fullHostFns } : Module) :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    wasmFullFlatMod_fns_eq

end

end LeanQbe.T.Examples.Arisca.Build
