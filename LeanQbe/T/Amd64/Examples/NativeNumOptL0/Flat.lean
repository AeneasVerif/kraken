/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.NumOpt.Src.Checker
public import LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.NumOpt.Src.Checker
meta import LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver

/-!
# Materialized `TFlatFn` Data Leaf for `NumOptL0` (`NativeNumOptL0.Flat`)

Materializes the `8` direct verified `ℓ₀` BnB solver functions (`[39..47)` of
`bwenL0VerifiedSolverMod`, on top of the `39`-function `bwenCheckerMod` prefix reused verbatim from
`NativeNumOpt`) into `5` exposed noncomputable `TFlatFn` slices (`fnSlice0..fnSlice4`) with
per-function kernel `rfl` bridges for parallel sharded `seg_cert!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptL0

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Src

public section

private theorem numoptl0_cons_eq {x y : Fn} {xs ys : List Fn} (hx : x = y) (hxs : xs = ys) :
    x :: xs = y :: ys := by
  rw [hx, hxs]

private theorem numoptl0_append_eq {xs1 xs2 ys1 ys2 : List Fn}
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
      throwError "NativeNumOptL0.Flat: expected concrete List.cons/nil spine"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `numOptL0FlatMod
  let l0SrcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (Lean.mkConst ``L0VerifiedSolver.bwenL0VerifiedSolverMod)
  let chkSrcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``Checker.bwenCheckerMod)
  let l0Arr ← liftTermElabM <| peelListElems l0SrcE
  let chkArr ← liftTermElabM <| peelListElems chkSrcE
  let l0NewFns := L0VerifiedSolver.bwenL0VerifiedSolverMod.fns.drop 39
  let tfs : List TFlatFn :=
    l0NewFns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  if l0Arr.size != 47 || chkArr.size != 39 || fnConsts.length != 8 then
    throwError
      "NativeNumOptL0.Flat: sizes l0={l0Arr.size} chk={chkArr.size} new={fnConsts.length}"
  let flatArr := flatConsts.toArray
  let fnArr := fnConsts.toArray
  let slices : Array (Nat × Nat) :=
    #[(0, 3), (3, 5), (5, 6), (6, 7), (7, 8)]
  liftCoreM do
    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy
    let mut fnParts : Array Lean.Expr := #[]
    let mut l0SrcParts : Array Lean.Expr := #[]
    let mut l0EqNms : Array Name := #[]
    for si in [:slices.size] do
      let (a, b) := slices[si]!
      let fSub := (flatArr.extract a b).toList
      let fnSub := (fnArr.extract a b).toList
      let l0Sub := (l0Arr.extract (39 + a) (39 + b)).toList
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
        let fSrcE := l0Arr[39 + i]!
        let stNm := ns ++ `numOptL0FlatStep ++ Name.mkSimple s!"f{i}"
        addKernelEqThm stNm fnTy fFlatE fSrcE .one
        restProof := mkAppN (Lean.mkConst ``numoptl0_cons_eq)
          #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]
        restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat
        restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
      let pEqNm := ns ++ Name.mkSimple s!"fnSlice{si}_eq"
      let srcListE := InlineMeta.mkListLit 1 fnTy l0Sub
      addCertThm pEqNm (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy (Lean.mkConst fnNm) srcListE)
        restProof
      fnParts := fnParts.push (Lean.mkConst fnNm)
      l0SrcParts := l0SrcParts.push srcListE
      l0EqNms := l0EqNms.push pEqNm
    -- 39-function Checker prefix equality: Checker.bwenCheckerMod.fns = l0Arr[0..39)
    let chkListE := InlineMeta.mkListLit 1 fnTy chkArr.toList
    let l0PreListE := InlineMeta.mkListLit 1 fnTy (l0Arr.extract 0 39).toList
    let chkSpineNm := ns ++ `bwenL0CheckerPrefix_spine_eq
    addKernelEqThm chkSpineNm listFnTy chkSrcE chkListE .one
    let mut preProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut preChk := nilFnE
    let mut preL0 := nilFnE
    for revI in [:39] do
      let i := 38 - revI
      let fChkE := chkArr[i]!
      let fL0E := l0Arr[i]!
      let stNm := ns ++ `numOptL0PreStep ++ Name.mkSimple s!"f{i}"
      addKernelEqThm stNm fnTy fChkE fL0E .one
      preProof := mkAppN (Lean.mkConst ``numoptl0_cons_eq)
        #[fChkE, fL0E, preChk, preL0, Lean.mkConst stNm, preProof]
      preChk := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fChkE preChk
      preL0 := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fL0E preL0
    let chkPreEqProof := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, chkSrcE, chkListE, l0PreListE, Lean.mkConst chkSpineNm, preProof]
    -- 8-function L0 suffix equality
    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :
        Lean.Expr :=
      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE
    let mut sufProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut sufFlat := nilFnE
    let mut sufSrc := nilFnE
    for revSi in [:slices.size] do
      let si := slices.size - 1 - revSi
      let fp := fnParts[si]!
      let sp := l0SrcParts[si]!
      sufProof := mkAppN (Lean.mkConst ``numoptl0_append_eq)
        #[fp, sufFlat, sp, sufSrc, Lean.mkConst l0EqNms[si]!, sufProof]
      sufFlat := mkApp3 (Lean.mkConst ``List.append [1]) fnTy fp sufFlat
      sufSrc := mkApp3 (Lean.mkConst ``List.append [1]) fnTy sp sufSrc
    let l0SufFlatE := catExpr 1 fnTy nilFnE fnParts
    let l0SufSrcE := catExpr 1 fnTy nilFnE l0SrcParts
    let lhsSplitE := mkApp3 (Lean.mkConst ``List.append [1]) fnTy chkSrcE l0SufFlatE
    let midSplitE := mkApp3 (Lean.mkConst ``List.append [1]) fnTy l0PreListE l0SufSrcE
    let wholeSpineNm := ns ++ `bwenL0VerifiedSolverFns_spine_eq
    addKernelEqThm wholeSpineNm listFnTy midSplitE l0SrcE .one
    let splitProof := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, lhsSplitE, midSplitE, l0SrcE,
        mkAppN (Lean.mkConst ``numoptl0_append_eq)
          #[chkSrcE, l0SufFlatE, l0PreListE, l0SufSrcE, chkPreEqProof, sufProof],
        Lean.mkConst wholeSpineNm]
    addCertThm (ns ++ `bwenL0VerifiedSolver_fns_split)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy lhsSplitE l0SrcE)
      splitProof

end

end

end LeanQbe.T.Amd64.Examples.NativeNumOptL0
