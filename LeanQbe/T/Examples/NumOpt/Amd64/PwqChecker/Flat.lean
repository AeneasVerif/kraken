/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Flat
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
meta import LeanQbe.T.MainCertMeta

/-!
# Materialized Plan-Inlined `TFlatFn` Data Leaf for `NumOptPWC1` (`NumOpt.Amd64.PwqChecker.Flat`)

Materializes the `18` generalized piecewise-quadratic `PWC1` proof-tree checker functions
(`[18..36)` of `bwenPwqL0CheckerMod.inlinePlan pwqInlPlan`, reusing the `18`-function `iv64.h`
plan-inlined prefix `Convex.{fnSlice0,fnSlice1}` verbatim) into `12` exposed noncomputable
`TFlatFn` slices (`fnSlice0..fnSlice11`) with per-function kernel `rfl` bridges for parallel
`seg_cert!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker

public section

/-- Verified post-proof `InlPlan` for `bwenPwqL0CheckerMod`: matches `Convex.numOptInlPlan`
strictly on all `18` `iv64.h` prefix functions (allowing verbatim reuse of
`Convex.{fnSlice0,fnSlice1,cert00,cert01,ext2}`) while keeping all `18` `PWC1` functions
un-inlined for compact code size and fast parallel `seg_cert!` compilation. -/
@[expose] public def pwqInlPlan : InlPlan :=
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
  ]

private theorem pwq_inl_cons_eq (plan : InlPlan) (cands : List Fn) (fn fn' : Fn)
    (rest out : List Fn)
    (h1 : fn' = (fn.inline (selectPlanCands plan cands fn.name)).renorm)
    (h2 : out = inlineFnsPlan plan (fn' :: cands) rest) :
    fn' :: out = inlineFnsPlan plan cands (fn :: rest) := by
  dsimp only [inlineFnsPlan]
  rw [← h1, ← h2]

meta section

open Lean Elab Command
open LeanQbe.T.Amd64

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
      throwError "NumOpt.Amd64.PwqChecker.Flat: expected concrete List.cons/nil spine"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `pwqFlatMod
  let planE := Lean.mkConst (ns ++ `pwqInlPlan)
  let srcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (Lean.mkConst ``LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker.bwenPwqL0CheckerMod)
  let srcArr ← liftTermElabM <| peelListElems srcE
  let inlMod := bwenPwqL0CheckerMod.inlinePlan pwqInlPlan
  let newFns := inlMod.fns.drop 18
  let tfs : List TFlatFn :=
    newFns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let (flatConsts, newFnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  if srcArr.size != 36 || newFnConsts.length != 18 then
    throwError "NumOpt.Amd64.PwqChecker.Flat: sizes src={srcArr.size} new={newFnConsts.length}"
  let flatArr := flatConsts.toArray
  let newFnArr := newFnConsts.toArray
  let ivPfx : Name := `LeanQbe.T.Examples.NumOpt.Amd64.Convex.numOptFlatMod.fn
  let mut fnArr : Array Lean.Expr := Array.mkEmpty 36
  for i in [:18] do
    fnArr := fnArr.push (Lean.mkConst (ivPfx ++ Name.mkSimple s!"f{i}"))
  for e in newFnArr do
    fnArr := fnArr.push e
  let slices : Array (Nat × Nat) :=
    #[(0, 3), (3, 5), (5, 7), (7, 8), (8, 10), (10, 11),
      (11, 12), (12, 13), (13, 14), (14, 15), (15, 17), (17, 18)]
  let hintsFn := spillHintsFn x64Isa
  let tasks := tfs.toArray.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat x64LegalTarget ef
    let h := hintsFn mf.toFn
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let baseExt : List (SigEntry × Nat) := LeanQbe.T.Examples.NumOpt.Amd64.Convex.ext2
  let mut accExt : List (SigEntry × Nat) := baseExt
  let mut allPairs : Array (SigEntry × Nat) := #[]
  let mut bi := 0
  for (sig, h, ext) in stage1 do
    match checkAndBoundExt x64Isa x64Isa.frame.raBytes [] 0 accExt h ext with
    | none => throwError "PwqChecker.Flat: bound check failed at {bi} ({sig.1})"
    | some b =>
      if b > 4096 then
        throwError "PwqChecker.Flat: stack bound {b} > 4096 at {sig.1}"
      accExt := (sig, b) :: accExt
      allPairs := allPairs.push (sig, b)
    bi := bi + 1
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  let tys := mkCertTypes
  liftCoreM do
    let mut prevExtE := Lean.toExpr baseExt
    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy
    let mut fnParts : Array Lean.Expr :=
      #[Lean.mkConst `LeanQbe.T.Examples.NumOpt.Amd64.Convex.fnSlice0,
        Lean.mkConst `LeanQbe.T.Examples.NumOpt.Amd64.Convex.fnSlice1]
    for si in [:slices.size] do
      let (a, b) := slices[si]!
      let fSub := (flatArr.extract a b).toList
      let fnSub := (newFnArr.extract a b).toList
      let fpNm := ns ++ Name.mkSimple s!"flatSlice{si}"
      let fnNm := ns ++ Name.mkSimple s!"fnSlice{si}"
      addCertDef fpNm listFlatTy (InlineMeta.mkListLit .zero flatTy fSub) false
      addCertDef fnNm listFnTy (InlineMeta.mkListLit 1 fnTy fnSub) false
      fnParts := fnParts.push (Lean.mkConst fnNm)
      let psRev : List (SigEntry × Nat) := (allPairs.extract a b).toList.reverse
      let cNm := ns ++ Name.mkSimple s!"extChunk{si}"
      let eNm := ns ++ Name.mkSimple s!"ext{si}"
      addCertDef cNm tys.listExtTy (Lean.toExpr psRev) true
      addCertDef eNm tys.listExtTy prevExtE true
      prevExtE := mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst cNm) (Lean.mkConst eNm)
    let mut candsArr : Array Lean.Expr := Array.mkEmpty 37
    let mut curCands := nilFnE
    for i in [:36] do
      candsArr := candsArr.push curCands
      curCands := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fnArr[i]! curCands
    candsArr := candsArr.push curCands
    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :
        Lean.Expr :=
      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE
    let modNm := ns ++ `bwenPwqL0CheckerFlatMod
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) (catExpr 1 fnTy nilFnE fnParts)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    addCertDef modNm modTy modVal false
    let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut restOut := nilFnE
    let mut restSrc := nilFnE
    for revK in [:36] do
      let i := 35 - revK
      let fFlatE := fnArr[i]!
      let fSrcE := srcArr[i]!
      let candsE := candsArr[i]!
      let fNmE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fSrcE
      let selE := mkApp3 (Lean.mkConst ``LeanQbe.T.selectPlanCands) planE candsE fNmE
      let rhsE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.renorm)
        (mkApp2 (Lean.mkConst ``LeanQbe.T.Fn.inline) selE fSrcE)
      let stNm := ns ++ `pwqFlatStep ++ Name.mkSimple s!"f{i}"
      addKernelEqThm stNm fnTy fFlatE rhsE .one
      restProof := mkAppN (Lean.mkConst ``pwq_inl_cons_eq)
        #[planE, candsE, fSrcE, fFlatE, restSrc, restOut, Lean.mkConst stNm, restProof]
      restOut := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restOut
      restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
    let flatFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)
    let flatListEqNm := ns ++ `bwenPwqL0CheckerFlatList_eq
    addKernelEqThm flatListEqNm listFnTy flatFnsE restOut .one
    let spineNm := ns ++ `bwenPwqL0CheckerFns_spine_eq
    addKernelEqThm spineNm listFnTy restSrc srcE .one
    let inlModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (mkApp2 (Lean.mkConst ``LeanQbe.T.Module.inlinePlan)
        (Lean.mkConst ``LeanQbe.T.Examples.NumOpt.Src.L0.PwqChecker.bwenPwqL0CheckerMod) planE)
    let inlCongr := mkAppN (Lean.mkConst ``congrArg [2, 2])
      #[listFnTy, listFnTy, restSrc, srcE,
        mkApp2 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE,
        Lean.mkConst spineNm]
    let step1 := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, flatFnsE, restOut,
        mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE restSrc,
        Lean.mkConst flatListEqNm, restProof]
    addCertThm (ns ++ `bwenPwqL0CheckerFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy flatFnsE inlModFnsE)
      (mkAppN (Lean.mkConst ``Eq.trans [2])
        #[listFnTy, flatFnsE,
          mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE restSrc,
          inlModFnsE, step1, inlCongr])

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.PwqChecker
