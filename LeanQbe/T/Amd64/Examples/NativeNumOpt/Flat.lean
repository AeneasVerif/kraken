/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.NumOpt.Src.Checker
public import LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.NumOpt.Src.Checker
meta import LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver

/-!
# Materialized `TFlatFn` Data Leaf for `NumOpt` (`NativeNumOpt.Flat`)

Materializes all `55` functions of `bwenVerifiedSolverMod` (the first `39` of which
equal `bwenCheckerMod`) into exposed noncomputable `TFlatFn` slices
(`fnSlice0..fnSlice21`) with per-function kernel `rfl` bridges for parallel sharded
`seg_cert!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOpt

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Src

public section

private theorem numopt_cons_eq {x y : Fn} {xs ys : List Fn} (hx : x = y) (hxs : xs = ys) :
    x :: xs = y :: ys := by
  rw [hx, hxs]

private theorem numopt_append_eq {xs1 xs2 ys1 ys2 : List Fn}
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
      throwError "NativeNumOpt.Flat: expected concrete List.cons/nil spine"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `numOptFlatMod
  let solvSrcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (Lean.mkConst ``VerifiedSolver.bwenVerifiedSolverMod)
  let chkSrcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``Checker.bwenCheckerMod)
  let solvArr ← liftTermElabM <| peelListElems solvSrcE
  let chkArr ← liftTermElabM <| peelListElems chkSrcE
  let tfs : List TFlatFn :=
    VerifiedSolver.bwenVerifiedSolverMod.fns.map fun fn =>
      ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  if solvArr.size != 55 || fnConsts.length != 55 || chkArr.size != 39 then
    throwError
      "NativeNumOpt.Flat: sizes solv={solvArr.size} fn={fnConsts.length} chk={chkArr.size}"
  let flatArr := flatConsts.toArray
  let fnArr := fnConsts.toArray
  let slices : Array (Nat × Nat) :=
    #[
      (0, 12), (12, 18), (18, 20), (20, 23), (23, 24), (24, 25), (25, 27), (27, 28),
      (28, 29), (29, 30), (30, 31), (31, 34), (34, 35), (35, 39),
      (39, 43), (43, 44), (44, 45), (45, 48), (48, 49), (49, 52), (52, 54), (54, 55)]
  liftCoreM do
    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy
    let mut fnParts : Array Lean.Expr := #[]
    let mut solvSrcParts : Array Lean.Expr := #[]
    let mut solvEqNms : Array Name := #[]
    let mut chkSrcParts : Array Lean.Expr := #[]
    let mut chkEqNms : Array Name := #[]
    for si in [:slices.size] do
      let (a, b) := slices[si]!
      let fSub := (flatArr.extract a b).toList
      let fnSub := (fnArr.extract a b).toList
      let solvSub := (solvArr.extract a b).toList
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
        let fSrcE := solvArr[i]!
        let stNm := ns ++ `numOptFlatStep ++ Name.mkSimple s!"f{i}"
        addKernelEqThm stNm fnTy fFlatE fSrcE .one
        restProof := mkAppN (Lean.mkConst ``numopt_cons_eq)
          #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]
        restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat
        restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
      let pEqNm := ns ++ Name.mkSimple s!"fnSlice{si}_eq"
      let srcListE := InlineMeta.mkListLit 1 fnTy solvSub
      addCertThm pEqNm (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy (Lean.mkConst fnNm) srcListE)
        restProof
      fnParts := fnParts.push (Lean.mkConst fnNm)
      solvSrcParts := solvSrcParts.push srcListE
      solvEqNms := solvEqNms.push pEqNm
      if si < 14 then
        let chkSub := (chkArr.extract a b).toList
        let mut cProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
        let mut cFlat := nilFnE
        let mut cSrc := nilFnE
        for revK in [:(b - a)] do
          let k := (b - a) - 1 - revK
          let i := a + k
          let fFlatE := fnArr[i]!
          let fChkE := chkArr[i]!
          let stNm := ns ++ `numOptChkStep ++ Name.mkSimple s!"f{i}"
          addKernelEqThm stNm fnTy fFlatE fChkE .one
          cProof := mkAppN (Lean.mkConst ``numopt_cons_eq)
            #[fFlatE, fChkE, cFlat, cSrc, Lean.mkConst stNm, cProof]
          cFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE cFlat
          cSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fChkE cSrc
        let cpEqNm := ns ++ Name.mkSimple s!"fnSlice{si}_chk_eq"
        let chkListE := InlineMeta.mkListLit 1 fnTy chkSub
        addCertThm cpEqNm (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy (Lean.mkConst fnNm) chkListE)
          cProof
        chkSrcParts := chkSrcParts.push chkListE
        chkEqNms := chkEqNms.push cpEqNm
    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :
        Lean.Expr :=
      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE
    let mkMod (nm : Name) (allFn : Lean.Expr) :=
      let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) allFn
        (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
        (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
        (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
      addCertDef nm modTy modVal false
    -- VerifiedSolver module equality
    let solvFlatModNm := ns ++ `bwenVerifiedSolverFlatMod
    mkMod solvFlatModNm (catExpr 1 fnTy nilFnE fnParts)
    let mut sProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut sFlat := nilFnE
    let mut sSrc := nilFnE
    for revSi in [:slices.size] do
      let si := slices.size - 1 - revSi
      let fp := fnParts[si]!
      let sp := solvSrcParts[si]!
      sProof := mkAppN (Lean.mkConst ``numopt_append_eq)
        #[fp, sFlat, sp, sSrc, Lean.mkConst solvEqNms[si]!, sProof]
      sFlat := mkApp3 (Lean.mkConst ``List.append [1]) fnTy fp sFlat
      sSrc := mkApp3 (Lean.mkConst ``List.append [1]) fnTy sp sSrc
    let solvSpineNm := ns ++ `bwenVerifiedSolverFns_spine_eq
    addKernelEqThm solvSpineNm listFnTy (catExpr 1 fnTy nilFnE solvSrcParts) solvSrcE .one
    let solvFlatFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst solvFlatModNm)
    addCertThm (ns ++ `bwenVerifiedSolverFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy solvFlatFnsE solvSrcE)
      (mkAppN (Lean.mkConst ``Eq.trans [2])
        #[listFnTy, solvFlatFnsE, catExpr 1 fnTy nilFnE solvSrcParts, solvSrcE,
          sProof, Lean.mkConst solvSpineNm])
    -- Checker module equality (slices 0..13)
    let chkParts := fnParts.extract 0 14
    let chkFlatModNm := ns ++ `bwenCheckerFlatMod
    mkMod chkFlatModNm (catExpr 1 fnTy nilFnE chkParts)
    let mut cProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut cFlat := nilFnE
    let mut cSrc := nilFnE
    for revSi in [:14] do
      let si := 13 - revSi
      let fp := chkParts[si]!
      let sp := chkSrcParts[si]!
      cProof := mkAppN (Lean.mkConst ``numopt_append_eq)
        #[fp, cFlat, sp, cSrc, Lean.mkConst chkEqNms[si]!, cProof]
      cFlat := mkApp3 (Lean.mkConst ``List.append [1]) fnTy fp cFlat
      cSrc := mkApp3 (Lean.mkConst ``List.append [1]) fnTy sp cSrc
    let chkSpineNm := ns ++ `bwenCheckerFns_spine_eq
    addKernelEqThm chkSpineNm listFnTy (catExpr 1 fnTy nilFnE chkSrcParts) chkSrcE .one
    let chkFlatFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst chkFlatModNm)
    addCertThm (ns ++ `bwenCheckerFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy chkFlatFnsE chkSrcE)
      (mkAppN (Lean.mkConst ``Eq.trans [2])
        #[listFnTy, chkFlatFnsE, catExpr 1 fnTy nilFnE chkSrcParts, chkSrcE,
          cProof, Lean.mkConst chkSpineNm])

end

end

end LeanQbe.T.Amd64.Examples.NativeNumOpt
