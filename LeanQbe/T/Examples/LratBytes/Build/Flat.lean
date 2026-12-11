/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module

/-!
# Materialized `TFlatFn` Data Leaf for `lratBytesModule` (`LratBytes.Build.Flat`)

Proof-free, arch-free data leaf materializing all `8` C0 functions of
`LeanQbe.T.Examples.LratBytes.lratBytesModule` into exposed, noncomputable
(`compile := false`) `TFlatFn` definitions (`lratBytesFlatFns` and `lratBytesFlatMod`)
with per-function kernel `rfl` bridges (`lratBytesFlatMod_fns_flat_eq`,
`lratBytesFlatMod_fns_eq`, `lratBytesFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes.Build

open LeanQbe.T
open LeanQbe.T.Examples.LratBytes

public section

private theorem lrat_cons_eq {x y : Fn} {xs ys : List Fn} (hx : x = y) (hxs : xs = ys) :
    x :: xs = y :: ys := by
  rw [hx, hxs]

meta section

open Lean Elab Command

private def peelListElems (listE : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
  let mut cur := listE
  let mut out : Array Lean.Expr := #[]
  while true do
    let w ← Lean.Meta.whnf cur
    if w.isAppOfArity ``List.nil 1 then
      return out
    else if w.isAppOfArity ``List.cons 3 then
      let args := w.getAppArgs
      out := out.push args[1]!
      cur := args[2]!
    else
      throwError "LratBytes.Build.Flat: expected concrete List.cons/nil spine"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `lratBytesFlatMod
  let fnsNm := ns ++ `lratBytesFlatFns
  let modNm := ns ++ `lratBytesFlatMod
  let srcModE := Lean.mkConst ``lratBytesModule
  let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
  let srcArr ← liftTermElabM <| peelListElems srcModFnsE
  let tfs : List TFlatFn :=
    lratBytesModule.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  if srcArr.size != fnConsts.length then
    throwError "LratBytes.Build.Flat: srcArr length {srcArr.size} != fnConsts {fnConsts.length}"
  liftCoreM do
    addCertDef fnsNm listFlatTy (InlineMeta.mkListLit .zero flatTy flatConsts) false
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (InlineMeta.mkListLit .one fnTy fnConsts)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `lratBytesFlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    let fnArr := fnConsts.toArray
    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy
    let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut restFlat := nilFnE
    let mut restSrc := nilFnE
    for revIdx in [:srcArr.size] do
      let i := srcArr.size - 1 - revIdx
      let fFlatE := fnArr[i]!
      let fSrcE := srcArr[i]!
      let stNm := ns ++ `lratBytesFlatStep ++ Name.mkSimple s!"f{i}"
      addKernelEqThm stNm fnTy fFlatE fSrcE .one
      restProof := mkAppN (Lean.mkConst ``lrat_cons_eq)
        #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]
      restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat
      restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
    let spineEqNm := ns ++ `lratBytesFns_spine_eq
    addKernelEqThm spineEqNm listFnTy restSrc srcModFnsE .one
    let fullEq := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, flatModFnsE, restSrc, srcModFnsE, restProof, Lean.mkConst spineEqNm]
    addCertThm (ns ++ `lratBytesFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy flatModFnsE srcModFnsE) fullEq

end

/-- Whole-module equality between materialized `lratBytesFlatMod` and `lratBytesModule`. -/
theorem lratBytesFlatMod_eq : lratBytesFlatMod = lratBytesModule :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    lratBytesFlatMod_fns_eq

end

end LeanQbe.T.Examples.LratBytes.Build
