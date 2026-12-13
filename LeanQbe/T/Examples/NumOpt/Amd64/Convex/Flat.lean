/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
public import LeanQbe.T.Examples.NumOpt.Src.Convex.VerifiedSolver
meta import Lean
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
meta import LeanQbe.T.Examples.NumOpt.Src.Convex.VerifiedSolver

/-!
# Materialized Plan-Inlined `TFlatFn` Data Leaf for `NumOpt` (`NumOpt.Amd64.Convex.Flat`)

Materializes all `55` functions of `bwenVerifiedSolverMod.inlinePlan numOptInlPlan` (the first `39`
of which equal `bwenCheckerMod.inlinePlan numOptInlPlan`) into exposed noncomputable `TFlatFn`
slices (`fnSlice0..fnSlice21`) with per-function kernel `rfl` bridges for parallel sharded
`seg_cert!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.Convex

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Src

public section

/-- Verified post-proof `InlPlan` for Stage-2 `bwenCheckerMod` & `bwenVerifiedSolverMod`:
inlines directed-rounding `f64_*_{hi,lo}` leaves and `iv_norm_enclose_pair` into the hot
certification and verified-solver loops without exploding any shard. -/
@[expose] public def numOptInlPlan : InlPlan :=
  let nextLeaves := ["f64_next_up", "f64_next_dn"]
  [ ("f64_add_lo", nextLeaves)
  , ("f64_add_hi", nextLeaves)
  , ("f64_sub_lo", nextLeaves)
  , ("f64_sub_hi", nextLeaves)
  , ("f64_mul_lo", nextLeaves)
  , ("f64_mul_hi", nextLeaves)
  , ("f64_div_lo", nextLeaves)
  , ("f64_div_hi", nextLeaves)
  , ("f64_sqrt_lo", nextLeaves)
  , ("f64_sqrt_hi", nextLeaves)
  , ("iv_norm_dot_err_hi", ["f64_mul_hi", "f64_add_hi"])
  , ("iv_norm_enclose_pair", ["iv_norm_dot_err_hi", "f64_sub_lo", "f64_add_hi"])
  , ("bwen_half_conj_hi", ["f64_mul_hi", "f64_mul_lo", "f64_sub_hi", "f64_div_hi"])
  , ("bwen_coord_conj_hi_p", ["f64_sub_hi"])
  , ("bwen_dual_lower", ["f64_mul_hi", "f64_sub_lo", "f64_add_hi", "f64_div_hi"])
  ]

private theorem numopt_inl_cons_eq (plan : InlPlan) (cands : List Fn) (fn fn' : Fn)
    (rest out : List Fn)
    (h1 : fn' = (fn.inline (selectPlanCands plan cands fn.name)).renorm)
    (h2 : out = inlineFnsPlan plan (fn' :: cands) rest) :
    fn' :: out = inlineFnsPlan plan cands (fn :: rest) := by
  dsimp only [inlineFnsPlan]
  rw [← h1, ← h2]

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
      throwError "NumOpt.Amd64.Convex.Flat: expected concrete List.cons/nil spine"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `numOptFlatMod
  let planE := Lean.mkConst (ns ++ `numOptInlPlan)
  let solvSrcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (Lean.mkConst ``VerifiedSolver.bwenVerifiedSolverMod)
  let chkSrcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``Checker.bwenCheckerMod)
  let solvArr ← liftTermElabM <| peelListElems solvSrcE
  let chkArr ← liftTermElabM <| peelListElems chkSrcE
  let inlMod := VerifiedSolver.bwenVerifiedSolverMod.inlinePlan numOptInlPlan
  let tfs : List TFlatFn :=
    inlMod.fns.map fun fn =>
      ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  if solvArr.size != 55 || fnConsts.length != 55 || chkArr.size != 39 then
    throwError
      "NumOpt.Amd64.Convex.Flat: sizes solv={solvArr.size} fn={fnConsts.length} chk={chkArr.size}"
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
    for si in [:slices.size] do
      let (a, b) := slices[si]!
      let fSub := (flatArr.extract a b).toList
      let fnSub := (fnArr.extract a b).toList
      let fpNm := ns ++ Name.mkSimple s!"flatSlice{si}"
      let fnNm := ns ++ Name.mkSimple s!"fnSlice{si}"
      addCertDef fpNm listFlatTy (InlineMeta.mkListLit .zero flatTy fSub) false
      addCertDef fnNm listFnTy (InlineMeta.mkListLit 1 fnTy fnSub) false
      fnParts := fnParts.push (Lean.mkConst fnNm)
    -- Build candidate list prefix expressions candsArr[i] = [fnArr[i-1], ..., fnArr[0]]
    let mut candsArr : Array Lean.Expr := Array.mkEmpty 56
    let mut curCands := nilFnE
    for i in [:55] do
      candsArr := candsArr.push curCands
      curCands := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fnArr[i]! curCands
    candsArr := candsArr.push curCands
    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :
        Lean.Expr :=
      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE
    let mkMod (nm : Name) (allFn : Lean.Expr) :=
      let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) allFn
        (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
        (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
        (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
      addCertDef nm modTy modVal false
    let mkInlStep (stepPfx : Name) (srcArr : Array Lean.Expr) (count : Nat) :
        CoreM (Lean.Expr × Lean.Expr × Lean.Expr) := do
      let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
      let mut restOut := nilFnE
      let mut restSrc := nilFnE
      for revK in [:count] do
        let i := count - 1 - revK
        let fFlatE := fnArr[i]!
        let fSrcE := srcArr[i]!
        let candsE := candsArr[i]!
        let fNmE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fSrcE
        let selE := mkApp3 (Lean.mkConst ``LeanQbe.T.selectPlanCands) planE candsE fNmE
        let rhsE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.renorm)
          (mkApp2 (Lean.mkConst ``LeanQbe.T.Fn.inline) selE fSrcE)
        let stNm := stepPfx ++ Name.mkSimple s!"f{i}"
        addKernelEqThm stNm fnTy fFlatE rhsE .one
        restProof := mkAppN (Lean.mkConst ``numopt_inl_cons_eq)
          #[planE, candsE, fSrcE, fFlatE, restSrc, restOut, Lean.mkConst stNm, restProof]
        restOut := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restOut
        restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
      return (restProof, restOut, restSrc)
    -- VerifiedSolver plan-inlined module equality
    let solvFlatModNm := ns ++ `bwenVerifiedSolverFlatMod
    mkMod solvFlatModNm (catExpr 1 fnTy nilFnE fnParts)
    let (sProof, sOutList, sSrcList) ← mkInlStep (ns ++ `numOptFlatStep) solvArr 55
    let solvFlatFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst solvFlatModNm)
    let solvFlatListEqNm := ns ++ `bwenVerifiedSolverFlatList_eq
    addKernelEqThm solvFlatListEqNm listFnTy solvFlatFnsE sOutList .one
    let solvSpineNm := ns ++ `bwenVerifiedSolverFns_spine_eq
    addKernelEqThm solvSpineNm listFnTy sSrcList solvSrcE .one
    let solvInlModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (mkApp2 (Lean.mkConst ``LeanQbe.T.Module.inlinePlan)
        (Lean.mkConst ``VerifiedSolver.bwenVerifiedSolverMod) planE)
    let solvInlCongr := mkAppN (Lean.mkConst ``congrArg [2, 2])
      #[listFnTy, listFnTy, sSrcList, solvSrcE,
        mkApp2 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE,
        Lean.mkConst solvSpineNm]
    let solvStep1 := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, solvFlatFnsE, sOutList,
        mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE sSrcList,
        Lean.mkConst solvFlatListEqNm, sProof]
    addCertThm (ns ++ `bwenVerifiedSolverFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy solvFlatFnsE solvInlModFnsE)
      (mkAppN (Lean.mkConst ``Eq.trans [2])
        #[listFnTy, solvFlatFnsE,
          mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE sSrcList,
          solvInlModFnsE, solvStep1, solvInlCongr])
    -- Checker plan-inlined module equality (slices 0..13, first 39 fns)
    let chkParts := fnParts.extract 0 14
    let chkFlatModNm := ns ++ `bwenCheckerFlatMod
    mkMod chkFlatModNm (catExpr 1 fnTy nilFnE chkParts)
    let (cProof, cOutList, cSrcList) ← mkInlStep (ns ++ `numOptChkStep) chkArr 39
    let chkFlatFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst chkFlatModNm)
    let chkFlatListEqNm := ns ++ `bwenCheckerFlatList_eq
    addKernelEqThm chkFlatListEqNm listFnTy chkFlatFnsE cOutList .one
    let chkSpineNm := ns ++ `bwenCheckerFns_spine_eq
    addKernelEqThm chkSpineNm listFnTy cSrcList chkSrcE .one
    let chkInlModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (mkApp2 (Lean.mkConst ``LeanQbe.T.Module.inlinePlan)
        (Lean.mkConst ``Checker.bwenCheckerMod) planE)
    let chkInlCongr := mkAppN (Lean.mkConst ``congrArg [2, 2])
      #[listFnTy, listFnTy, cSrcList, chkSrcE,
        mkApp2 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE,
        Lean.mkConst chkSpineNm]
    let chkStep1 := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, chkFlatFnsE, cOutList,
        mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE cSrcList,
        Lean.mkConst chkFlatListEqNm, cProof]
    addCertThm (ns ++ `bwenCheckerFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy chkFlatFnsE chkInlModFnsE)
      (mkAppN (Lean.mkConst ``Eq.trans [2])
        #[listFnTy, chkFlatFnsE,
          mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE cSrcList,
          chkInlModFnsE, chkStep1, chkInlCongr])

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.Convex
