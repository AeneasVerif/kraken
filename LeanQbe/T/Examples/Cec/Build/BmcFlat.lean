/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.Cec.Bmc.Src.Module

/-!
# Materialized `TFlatFn` Data Leaf for `aigBmcModule` (`BmcFlat`)

Materializes the `24` C0 functions of `aigBmcModule` (`aigBmcFns`) into
exposed, noncomputable `aigBmcFlatFns` and `aigBmcFlatMod` with kernel-checked `rfl` bridges
(`aigBmcFlatMod_fns_flat_eq`, `aigBmcFlatMod_fns_eq`, `aigBmcFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Bmc.Src.Module

public section

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `aigBmcFlatMod
  let tfs : List TFlatFn :=
    aigBmcModule.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs pfx tfs false
    let fnsNm := ns ++ `aigBmcFlatFns
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    let modNm := ns ++ `aigBmcFlatMod
    let modVal := mkApp3 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      (Lean.mkConst ``aigBmcExterns)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `aigBmcFlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    let srcModFnsE :=
      mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``aigBmcModule)
    addKernelEqThm (ns ++ `aigBmcFlatMod_fns_eq) listFnTy flatModFnsE srcModFnsE .one

end

/-- Whole-module equality between materialized `aigBmcFlatMod` and `aigBmcModule`. -/
theorem aigBmcFlatMod_eq : aigBmcFlatMod = aigBmcModule :=
  congrArg
    (fun fs => ({ fns := fs, externs := aigBmcExterns, exits := [] } : Module))
    aigBmcFlatMod_fns_eq

end

end LeanQbe.T.Examples.Cec.Build
