/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-!
# Materialized `TFlatFn` Data Leaf for `checkCoreExtMod` (Arm64 `NativeCheckCoreExt.SFlat`)

Materializes all `401` functions of `checkCoreExtMod` into exposed, noncomputable
(`compile := false`) slices (`fnSlice0..fnSlice59`) with per-function kernel `rfl`
bridges (`cceFlatMod_fns_eq`, `cceFlatMod_eq`) for parallel sharded `seg_cert!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

public section

private theorem cce_cons_eq {x y : Fn} {xs ys : List Fn} (hx : x = y) (hxs : xs = ys) :
    x :: xs = y :: ys := by
  rw [hx, hxs]

private theorem cce_append_eq {xs1 xs2 ys1 ys2 : List Fn}
    (h1 : xs1 = ys1) (h2 : xs2 = ys2) : xs1 ++ xs2 = ys1 ++ ys2 := by
  rw [h1, h2]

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
      throwError "SFlat (Arm64): expected concrete List.cons/nil spine"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `cceFlatMod
  let fnsNm := ns ++ `cceFlatFns
  let modNm := ns ++ `cceFlatMod
  let srcModE := Lean.mkConst ``checkCoreExtMod
  let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE
  let srcArr ← liftTermElabM <| peelListElems srcModFnsE
  let tfs : List TFlatFn :=
    checkCoreExtMod.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  if srcArr.size != fnConsts.length then
    throwError "SFlat (Arm64): srcArr length {srcArr.size} != fnConsts {fnConsts.length}"
  let flatArr := flatConsts.toArray
  let fnArr := fnConsts.toArray
  let slices : Array (Nat × Nat) :=
    #[(0, 6), (6, 8), (8, 9), (9, 10), (10, 18), (18, 25), (25, 32), (32, 42), (42, 46),
      (46, 58), (58, 62), (62, 75), (75, 83), (83, 88), (88, 95), (95, 97), (97, 99), (99, 107),
      (107, 115), (115, 128), (128, 135), (135, 148), (148, 162), (162, 171), (171, 186),
      (186, 194), (194, 202), (202, 206), (206, 222), (222, 235), (235, 239), (239, 250),
      (250, 262), (262, 268), (268, 270), (270, 275), (275, 285), (285, 290), (290, 293),
      (293, 302), (302, 307), (307, 311), (311, 315), (315, 318), (318, 326), (326, 334),
      (334, 340), (340, 346), (346, 350), (350, 357), (357, 365), (365, 367), (367, 370),
      (370, 372), (372, 375), (375, 378), (378, 384), (384, 389), (389, 392), (392, 401)]
  liftCoreM do
    let nilFlatE := mkApp (Lean.mkConst ``List.nil [.zero]) flatTy
    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy
    let mut flatParts : Array Lean.Expr := #[]
    let mut fnParts : Array Lean.Expr := #[]
    let mut srcParts : Array Lean.Expr := #[]
    let mut partEqNms : Array Name := #[]
    for si in [:slices.size] do
      let (a, b) := slices[si]!
      let fSub := (flatArr.extract a b).toList
      let fnSub := (fnArr.extract a b).toList
      let srcSub := (srcArr.extract a b).toList
      let fpNm := ns ++ Name.mkSimple s!"flatSlice{si}"
      let fnNm := ns ++ Name.mkSimple s!"fnSlice{si}"
      addCertDef fpNm listFlatTy (InlineMeta.mkListLit .zero flatTy fSub) false
      addCertDef fnNm listFnTy (InlineMeta.mkListLit 1 fnTy fnSub) false
      let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
      let mut restFlat := nilFnE
      let mut restSrc := nilFnE
      for revK in [:(b - a)] do
        let k := (b - a) - 1 - revK
        let i := a + k
        let fFlatE := fnArr[i]!
        let fSrcE := srcArr[i]!
        let stNm := ns ++ `cceFlatStep ++ Name.mkSimple s!"f{i}"
        addKernelEqThm stNm fnTy fFlatE fSrcE .one
        restProof := mkAppN (Lean.mkConst ``cce_cons_eq)
          #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]
        restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat
        restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
      let pEqNm := ns ++ Name.mkSimple s!"fnSlice{si}_eq"
      let srcListE := InlineMeta.mkListLit 1 fnTy srcSub
      addCertThm pEqNm (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy (Lean.mkConst fnNm) srcListE)
        restProof
      flatParts := flatParts.push (Lean.mkConst fpNm)
      fnParts := fnParts.push (Lean.mkConst fnNm)
      srcParts := srcParts.push srcListE
      partEqNms := partEqNms.push pEqNm
    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :
        Lean.Expr :=
      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE
    let allFlatE := catExpr .zero flatTy nilFlatE flatParts
    let allFnE := catExpr 1 fnTy nilFnE fnParts
    let allSrcE := catExpr 1 fnTy nilFnE srcParts
    addCertDef fnsNm listFlatTy allFlatE false
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)
      allFnE
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal false
    let mut catProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut accFlat := nilFnE
    let mut accSrc := nilFnE
    for revSi in [:slices.size] do
      let si := slices.size - 1 - revSi
      let fp := fnParts[si]!
      let sp := srcParts[si]!
      catProof := mkAppN (Lean.mkConst ``cce_append_eq)
        #[fp, accFlat, sp, accSrc, Lean.mkConst partEqNms[si]!, catProof]
      accFlat := mkApp3 (Lean.mkConst ``List.append [1]) fnTy fp accFlat
      accSrc := mkApp3 (Lean.mkConst ``List.append [1]) fnTy sp accSrc
    let spineEqNm := ns ++ `cceFns_spine_eq
    addKernelEqThm spineEqNm listFnTy allSrcE srcModFnsE .one
    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let fullEq := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, flatModFnsE, allSrcE, srcModFnsE, catProof, Lean.mkConst spineEqNm]
    addCertThm (ns ++ `cceFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy flatModFnsE srcModFnsE) fullEq

end

/-- Whole-module equality between materialized `cceFlatMod` and `checkCoreExtMod`. -/
theorem cceFlatMod_eq : cceFlatMod = checkCoreExtMod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    cceFlatMod_fns_eq

end

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
