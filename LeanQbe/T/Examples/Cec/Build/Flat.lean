/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cec.Src.Module
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.Cec.Src.Module

/-!
# Materialized `TFlatFn` Data Leaf for `cecCoreModule` (`Cec.Build.Flat`)

Arch-free (`0` `Amd64`/`Arm64` imports) materialization of all `35` C0 functions of
`LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule` into exposed, noncomputable (`compile := false`)
`TFlatFn` definitions (`cecFlatFns` and `cecFlatMod`) with kernel-checked `rfl` bridges
(`cecFlatMod_fns_flat_eq`, `cecFlatMod_fns_eq`, `cecFlatMod_eq`). Shared verbatim by both
`Cec.Build.Amd64.*` and `Cec.Build.Arm64.*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.Module

public section

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `cecFlatMod
  let srcModE := Lean.mkConst ``cecCoreModule
  let tfs : List TFlatFn :=
    cecCoreModule.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs pfx tfs false
    let fnsNm := ns ++ `cecFlatFns
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    let modNm := ns ++ `cecFlatMod
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      (Lean.mkConst ``cecCoreExterns)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `cecFlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    addKernelEqThm (ns ++ `cecFlatMod_fns_eq) listFnTy flatModFnsE srcModFnsE .one

end

/-- Whole-module equality between materialized `cecFlatMod` and `cecCoreModule`. -/
theorem cecFlatMod_eq : cecFlatMod = cecCoreModule :=
  congrArg
    (fun fs => ({ fns := fs, externs := cecCoreExterns, exits := [] } : Module))
    cecFlatMod_fns_eq

end

end LeanQbe.T.Examples.Cec.Build
