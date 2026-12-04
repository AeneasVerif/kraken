/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cec.Src.ArtBridge
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.Cec.Src.ArtBridge

/-!
# Materialized `TFlatFn` Data Leaf for `cecArtModule` (`Cec.Build.FlatArt`)

Arch-free (`0` `Amd64`/`Arm64` imports) materialization of the `10` C0 functions of
`LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_art_fns` into exposed, noncomputable (`compile := false`)
`TFlatFn` definitions (`cecArtFlatFns` and `cecArtFlatMod`) with kernel-checked `rfl` bridges
(`cecArtFlatMod_fns_flat_eq`, `cecArtFlatMod_fns_eq`, `cecArtFlatMod_eq`). Shared verbatim by both
`Cec.Build.Amd64.Art` and `Cec.Build.Arm64.Art` with zero recompilation of `Cec.Build.*.Core`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.ArtBridge

public section

/-- External callees invoked by `cec_art_fns` (`8` CEC core + `arisca_full_solve_and_check_aig`). -/
@[expose] def cecArtExterns : List Extern :=
  [ ⟨"cec_hint_u32", [i64], [.bool, i32]⟩
  , ⟨"cec_subst_lit", [i64, i32], [i32]⟩
  , ⟨"cec_mk_and", [i64, i32, i32], [i32]⟩
  , ⟨"cec_read_cone", [i64, i32], [.bool]⟩
  , ⟨"cec_clear_local", [i64, i32], []⟩
  , ⟨"cec_exec_hint_op", [i64], [.bool]⟩
  , ⟨"cec_init_ctx", [i64, i64, i64, i64, i64, i64], [i64]⟩
  , ⟨"cec_run_ctx", [i64], [i64]⟩
  , ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]⟩ ]

/-- Acyclic `11`-function sub-module for `cec_art_fns` (used by `cecArtLC`). -/
@[expose] def cecArtModule : Module :=
  { fns := cec_art_fns, externs := cecArtExterns, exits := [] }

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `cecArtFlatMod
  let srcModE := Lean.mkConst ``cecArtModule
  let tfs : List TFlatFn :=
    cecArtModule.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs pfx tfs false
    let fnsNm := ns ++ `cecArtFlatFns
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    let modNm := ns ++ `cecArtFlatMod
    let modVal := mkApp3 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      (Lean.mkConst ``cecArtExterns)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `cecArtFlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
    addKernelEqThm (ns ++ `cecArtFlatMod_fns_eq) listFnTy flatModFnsE srcModFnsE .one

end

/-- Whole-module equality between materialized `cecArtFlatMod` and `cecArtModule`. -/
theorem cecArtFlatMod_eq : cecArtFlatMod = cecArtModule :=
  congrArg
    (fun fs => ({ fns := fs, externs := cecArtExterns, exits := [] } : Module))
    cecArtFlatMod_fns_eq

end

end LeanQbe.T.Examples.Cec.Build
