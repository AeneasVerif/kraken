/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Flat
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.MainCertMeta

/-!
# Plan-Inlined `TFlatFn` Data Leaf for `bwenVarProShiftMod` (`NumOpt.Amd64.VarProShift.Flat`)

Materializes all `21` functions of `bwenVarProShiftMod.inlinePlan varProShiftInlPlan` (`18` `iv64.h`
+ `3` `bwen_varpro_shift_apply.h`) into exposed noncomputable `TFlatFn` slices
(`fnSlice0..fnSlice4`) with per-function kernel `rfl` bridges for parallel sharded `seg_cert!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Src.Spectral

public section

/-- Verified post-proof `InlPlan` for `bwenVarProShiftMod`: inlines directed-rounding
`f64_next_{up,dn}` leaves into `f64_*_{lo,hi}` without bloating any shard. -/
@[expose] public def varProShiftInlPlan : InlPlan :=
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
  ]

private theorem vp_inl_cons_eq (plan : InlPlan) (cands : List Fn) (fn fn' : Fn)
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
      throwError "NumOpt.Amd64.VarProShift.Flat: expected concrete List.cons/nil spine"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `vpFlatMod
  let planE := Lean.mkConst (ns ++ `varProShiftInlPlan)
  let srcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (Lean.mkConst ``VarProShift.bwenVarProShiftMod)
  let srcArr ← liftTermElabM <| peelListElems srcE
  let inlMod := VarProShift.bwenVarProShiftMod.inlinePlan varProShiftInlPlan
  let tfs : List TFlatFn :=
    inlMod.fns.map fun fn =>
      ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  if srcArr.size != 21 || fnConsts.length != 21 then
    throwError "NumOpt.Amd64.VarProShift.Flat: sizes src={srcArr.size} fn={fnConsts.length}"
  let flatArr := flatConsts.toArray
  let fnArr := fnConsts.toArray
  let slices : Array (Nat × Nat) :=
    #[(0, 12), (12, 18), (18, 19), (19, 20), (20, 21)]
  let hintsFn := spillHintsFn x64Isa
  let tasks := tfs.toArray.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat x64LegalTarget ef
    let h := hintsFn mf.toFn
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let mut accExt : List (SigEntry × Nat) := []
  let mut allPairs : Array (SigEntry × Nat) := #[]
  let mut bi := 0
  for (sig, h, ext) in stage1 do
    match checkAndBoundExt x64Isa x64Isa.frame.raBytes [] 0 accExt h ext with
    | none => throwError "VarProShift.Flat: bound check failed at {bi} ({sig.1})"
    | some b =>
      if b > 4096 then
        throwError "VarProShift.Flat: stack bound {b} > 4096 at {sig.1}"
      accExt := (sig, b) :: accExt
      allPairs := allPairs.push (sig, b)
    bi := bi + 1
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  let tys := mkCertTypes
  liftCoreM do
    let mut prevExtE := mkApp (Lean.mkConst ``List.nil [.zero]) extElemTy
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
      let psRev : List (SigEntry × Nat) := (allPairs.extract a b).toList.reverse
      let cNm := ns ++ Name.mkSimple s!"extChunk{si}"
      let eNm := ns ++ Name.mkSimple s!"ext{si}"
      addCertDef cNm tys.listExtTy (Lean.toExpr psRev) true
      addCertDef eNm tys.listExtTy prevExtE true
      prevExtE := mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst cNm) (Lean.mkConst eNm)
    let mut candsArr : Array Lean.Expr := Array.mkEmpty 22
    let mut curCands := nilFnE
    for i in [:21] do
      candsArr := candsArr.push curCands
      curCands := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fnArr[i]! curCands
    candsArr := candsArr.push curCands
    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :
        Lean.Expr :=
      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE
    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk) (catExpr 1 fnTy nilFnE fnParts)
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))
      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))
    let flatModNm := ns ++ `bwenVarProShiftFlatMod
    addCertDef flatModNm modTy modVal false
    let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut restOut := nilFnE
    let mut restSrc := nilFnE
    for revK in [:21] do
      let i := 21 - 1 - revK
      let fFlatE := fnArr[i]!
      let fSrcE := srcArr[i]!
      let candsE := candsArr[i]!
      let fNmE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fSrcE
      let selE := mkApp3 (Lean.mkConst ``LeanQbe.T.selectPlanCands) planE candsE fNmE
      let rhsE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.renorm)
        (mkApp2 (Lean.mkConst ``LeanQbe.T.Fn.inline) selE fSrcE)
      let stNm := ns ++ Name.mkSimple s!"vpFlatStep_f{i}"
      addKernelEqThm stNm fnTy fFlatE rhsE .one
      restProof := mkAppN (Lean.mkConst ``vp_inl_cons_eq)
        #[planE, candsE, fSrcE, fFlatE, restSrc, restOut, Lean.mkConst stNm, restProof]
      restOut := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restOut
      restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc
    let flatFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst flatModNm)
    let flatListEqNm := ns ++ `bwenVarProShiftFlatList_eq
    addKernelEqThm flatListEqNm listFnTy flatFnsE restOut .one
    let spineNm := ns ++ `bwenVarProShiftFns_spine_eq
    addKernelEqThm spineNm listFnTy restSrc srcE .one
    let inlModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (mkApp2 (Lean.mkConst ``LeanQbe.T.Module.inlinePlan)
        (Lean.mkConst ``VarProShift.bwenVarProShiftMod) planE)
    let inlCongr := mkAppN (Lean.mkConst ``congrArg [2, 2])
      #[listFnTy, listFnTy, restSrc, srcE,
        mkApp2 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE,
        Lean.mkConst spineNm]
    let step1 := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, flatFnsE, restOut,
        mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE restSrc,
        Lean.mkConst flatListEqNm, restProof]
    addCertThm (ns ++ `bwenVarProShiftFlatMod_fns_eq)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy flatFnsE inlModFnsE)
      (mkAppN (Lean.mkConst ``Eq.trans [2])
        #[listFnTy, flatFnsE,
          mkApp3 (Lean.mkConst ``LeanQbe.T.inlineFnsPlan) planE nilFnE restSrc,
          inlModFnsE, step1, inlCongr])

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
