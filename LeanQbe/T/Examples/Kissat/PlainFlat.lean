/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Kissat.Plain
public import LeanQbe.T.Module
meta import Lean
meta import LeanQbe.T.Examples.Kissat.Dimacs
meta import LeanQbe.T.Examples.Kissat.Plain1
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbe.T.MainCertInline

/-!
# Materialized `TFlatFn` Data Leaf for `plainModule` (`PlainFlat`)

Proof-free data leaf materializing all `59` functions of `plainFns` (`Dimacs` + `Plain1` +
`Plain`) into exposed, noncomputable (`compile := false`) `TFlatFn` definitions (`plainFlatFns` and
`plainFlatMod`) with per-function kernel `rfl` bridges (`plainFlatMod_fns_flat_eq`,
`plainFlatMod_fns_eq`) matching `plainModule` without cascading reduction.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Plain

open LeanQbe.T

public section

private theorem plain_cons_eq {x y : Fn} {xs ys : List Fn} (hx : x = y) (hxs : xs = ys) :
    x :: xs = y :: ys := by
  rw [hx, hxs]

private meta def peelListElems (listE : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do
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
      throwError "PlainFlat: expected concrete List.cons/nil spine"
  return out

open Lean Elab Command Meta InlineMeta in
run_cmd do
  let ns ← getCurrNamespace
  let modNm := ns ++ `plainFlatMod
  let fnsNm := ns ++ `plainFlatFns
  let pfx := ns ++ `plainFlat
  let srcFnsE := Lean.mkConst ``plainFns
  let srcArr ← liftTermElabM <| peelListElems srcFnsE
  let tfs : List TFlatFn :=
    plainFns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let (flatConsts, fnConsts) ← liftCoreM <| emitMatFnDefs pfx tfs false
  if srcArr.size != fnConsts.length then
    throwError "PlainFlat: srcArr length {srcArr.size} != fnConsts {fnConsts.length}"
  liftCoreM do
    addCertDef fnsNm listFlatTy (mkListLit .zero flatTy flatConsts) false
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      (mkListLit .one fnTy fnConsts)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal false
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let mapFlatE := mkApp4 (Lean.mkConst ``List.map [.zero, .one])
      flatTy fnTy (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) (Lean.mkConst fnsNm)
    addKernelEqThm (ns ++ `plainFlatMod_fns_flat_eq) listFnTy flatModFnsE mapFlatE .one
    let fnArr := fnConsts.toArray
    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy
    let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut restFlat := nilFnE
    let mut restSrc := nilFnE
    for revIdx in [:srcArr.size] do
      let i := srcArr.size - 1 - revIdx
      let fFlatE := fnArr[i]!
      let fSrcE := srcArr[i]!
      let stNm := ns ++ `plainFlatStep ++ Name.mkSimple s!"f{i}"
      addKernelEqThm stNm fnTy fFlatE fSrcE .one
      restProof := mkAppN (Lean.mkConst ``plain_cons_eq)
        #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]
      restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat
      restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
    let spineEqNm := ns ++ `plainFns_spine_eq
    addKernelEqThm spineEqNm listFnTy restSrc srcFnsE .one
    let fullEq := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, flatModFnsE, restSrc, srcFnsE, restProof, Lean.mkConst spineEqNm]
    addCertThm (ns ++ `plainFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy flatModFnsE srcFnsE) fullEq

end

end LeanQbe.T.Examples.Kissat.Plain
