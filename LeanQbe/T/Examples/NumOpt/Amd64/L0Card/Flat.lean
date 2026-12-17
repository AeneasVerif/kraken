/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Flat
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
public import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardSolver
public import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardSolver
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.NumOpt.Src.Convex.Checker
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Flat
meta import LeanQbe.T.MainCertMeta

/-!
# Materialized Plan-Inlined `TFlatFn` Data Leaf for `NumOptL0Card` (`NumOpt.Amd64.L0Card.Flat`)

Materializes the `13` unified verified `ℓ₀`-Card / Exact-Path / Rashomon Top-`M` solver functions
(`[39..52)` of `bwenL0CardSolverMod.inlinePlan Convex.numOptInlPlan`, on top of the
`39`-function plan-inlined `bwenCheckerMod` prefix reused verbatim from `Convex`) into `8`
exposed noncomputable `TFlatFn` slices (`fnSlice0..fnSlice7`) with per-function kernel `rfl`
bridges for parallel sharded `seg_cert!`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T
open LeanQbe.T.Examples.NumOpt.Src

public section

private theorem numoptl0card_cons_eq {x y : Fn} {xs ys : List Fn} (hx : x = y) (hxs : xs = ys) :
    x :: xs = y :: ys := by
  rw [hx, hxs]

private theorem numoptl0card_append_eq {xs1 xs2 ys1 ys2 : List Fn}
    (h1 : xs1 = ys1) (h2 : xs2 = ys2) : xs1 ++ xs2 = ys1 ++ ys2 := by
  rw [h1, h2]

private theorem inlineFnsPlan_append (plan : InlPlan) (cands xs ys : List Fn) :
    inlineFnsPlan plan cands (xs ++ ys) =
      inlineFnsPlan plan cands xs ++
        inlineFnsPlan plan (inlineFnsPlanCands plan cands xs) ys := by
  induction xs generalizing cands with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [inlineFnsPlan, inlineFnsPlanCands, List.cons_append]
    rw [ih]

private theorem inlineFnsPlan_cons_noplan (plan : InlPlan) (fn fn' : Fn)
    (rest out : List Fn)
    (h0 : planFor plan fn.name = [])
    (h1 : fn' = (fn.inline []).renorm)
    (h2 : ∀ c, out = inlineFnsPlan plan c rest) :
    ∀ c, fn' :: out = inlineFnsPlan plan c (fn :: rest) := by
  intro c
  dsimp only [inlineFnsPlan, selectPlanCands]
  rw [h0]
  dsimp only [List.filterMap]
  rw [← h1, ← h2]

private theorem inlineFnsPlan_nil_const (plan : InlPlan) :
    ∀ c, ([] : List Fn) = inlineFnsPlan plan c [] := fun _ => rfl

private theorem inlineFnsPlan_split_eq (plan : InlPlan)
    (pre sufFlat sufList sufSrc whole : List Fn)
    (hwhole : pre ++ sufSrc = whole) (hflat : sufFlat = sufList)
    (hsuf : ∀ c, sufList = inlineFnsPlan plan c sufSrc) :
    inlineFnsPlan plan [] pre ++ sufFlat = inlineFnsPlan plan [] whole := by
  rw [hflat, ← hwhole, inlineFnsPlan_append, hsuf]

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
      throwError "NumOpt.Amd64.L0Card.Flat: expected concrete List.cons/nil spine"
  return out

run_cmd do
  let ns ← getCurrNamespace
  let pfx := ns ++ `numOptL0CardFlatMod
  let planE := Lean.mkConst ``LeanQbe.T.Examples.NumOpt.Amd64.Convex.numOptInlPlan
  let cardSrcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (Lean.mkConst ``L0CardSolver.bwenL0CardSolverMod)
  let chkSrcE :=
    mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst ``Checker.bwenCheckerMod)
  let cardArr ← liftTermElabM <| peelListElems cardSrcE
  let chkArr ← liftTermElabM <| peelListElems chkSrcE
  let cardInlMod :=
    L0CardSolver.bwenL0CardSolverMod.inlinePlan Convex.numOptInlPlan
  let cardNewFns := cardInlMod.fns.drop 39
  let tfs : List TFlatFn :=
    cardNewFns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  let listSymTy := mkApp (Lean.mkConst ``List [.zero]) symTy
  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false
  if cardArr.size != 55 || chkArr.size != 39 || fnConsts.length != 16 then
    throwError
      "NumOpt.Amd64.L0Card.Flat: sizes card={cardArr.size} chk={chkArr.size} new={fnConsts.length}"
  let flatArr := flatConsts.toArray
  let fnArr := fnConsts.toArray
  let slices : Array (Nat × Nat) :=
    #[(0, 3), (3, 5), (5, 7), (7, 9), (9, 10), (10, 11), (11, 14), (14, 16)]
  let hintsFn := spillHintsFn x64Isa
  let tasks := tfs.toArray.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let mf := midStageFlat x64LegalTarget ef
    let h := hintsFn mf.toFn
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let baseExt : List (SigEntry × Nat) := LeanQbe.T.Examples.NumOpt.Amd64.Convex.ext14
  let mut accExt : List (SigEntry × Nat) := baseExt
  let mut allPairs : Array (SigEntry × Nat) := #[]
  let mut bi := 0
  for (sig, h, ext) in stage1 do
    match checkAndBoundExt x64Isa x64Isa.frame.raBytes [] 0 accExt h ext with
    | none => throwError "L0Card.Flat: bound check failed at {bi} ({sig.1})"
    | some b =>
      if b > 4096 then
        throwError "L0Card.Flat: stack bound {b} > 4096 at {sig.1}"
      accExt := (sig, b) :: accExt
      allPairs := allPairs.push (sig, b)
    bi := bi + 1
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  let tys := mkCertTypes
  liftCoreM do
    let mut prevExtE := Lean.toExpr baseExt
    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy
    let nilSymE := mkApp (Lean.mkConst ``List.nil [.zero]) symTy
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
    -- 13-function L0Card suffix plan-inline equality (independent of cands since planFor = [])
    let mut sufInlProof := mkApp (Lean.mkConst ``inlineFnsPlan_nil_const) planE
    let mut sufFlatList := nilFnE
    let mut sufSrcList := nilFnE
    for revI in [:16] do
      let i := 15 - revI
      let fFlatE := fnArr[i]!
      let fSrcE := cardArr[39 + i]!
      let fNmE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fSrcE
      let pfE := mkApp2 (Lean.mkConst ``LeanQbe.T.planFor) planE fNmE
      let h0Nm := ns ++ `numOptL0CardNoPlan ++ Name.mkSimple s!"f{i}"
      addKernelEqThm h0Nm listSymTy pfE nilSymE .zero
      let rhsE := mkApp (Lean.mkConst ``LeanQbe.T.Fn.renorm)
        (mkApp2 (Lean.mkConst ``LeanQbe.T.Fn.inline) nilFnE fSrcE)
      let h1Nm := ns ++ `numOptL0CardFlatStep ++ Name.mkSimple s!"f{i}"
      addKernelEqThm h1Nm fnTy fFlatE rhsE .one
      sufInlProof := mkAppN (Lean.mkConst ``inlineFnsPlan_cons_noplan)
        #[planE, fSrcE, fFlatE, sufSrcList, sufFlatList,
          Lean.mkConst h0Nm, Lean.mkConst h1Nm, sufInlProof]
      sufFlatList := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE sufFlatList
      sufSrcList := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE sufSrcList
    -- 39-function Checker prefix equality: Checker.bwenCheckerMod.fns = cardArr[0..39)
    let chkListE := InlineMeta.mkListLit 1 fnTy chkArr.toList
    let cardPreListE := InlineMeta.mkListLit 1 fnTy (cardArr.extract 0 39).toList
    let chkSpineNm := ns ++ `bwenL0CardCheckerPrefix_spine_eq
    addKernelEqThm chkSpineNm listFnTy chkSrcE chkListE .one
    let mut preProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE
    let mut preChk := nilFnE
    let mut preCard := nilFnE
    for revI in [:39] do
      let i := 38 - revI
      let fChkE := chkArr[i]!
      let fCardE := cardArr[i]!
      let stNm := ns ++ `numOptL0CardPreStep ++ Name.mkSimple s!"f{i}"
      addKernelEqThm stNm fnTy fChkE fCardE .one
      preProof := mkAppN (Lean.mkConst ``numoptl0card_cons_eq)
        #[fChkE, fCardE, preChk, preCard, Lean.mkConst stNm, preProof]
      preChk := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fChkE preChk
      preCard := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fCardE preCard
    let chkPreEqProof := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, chkSrcE, chkListE, cardPreListE, Lean.mkConst chkSpineNm, preProof]
    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :
        Lean.Expr :=
      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE
    let cardSufFlatE := catExpr 1 fnTy nilFnE fnParts
    let sufFlatEqNm := ns ++ `bwenL0CardSufFlat_eq
    addKernelEqThm sufFlatEqNm listFnTy cardSufFlatE sufFlatList .one
    let prePlusSufE := mkApp3 (Lean.mkConst ``List.append [1]) fnTy chkSrcE sufSrcList
    let midSplitE := mkApp3 (Lean.mkConst ``List.append [1]) fnTy cardPreListE sufSrcList
    let wholeSpineNm := ns ++ `bwenL0CardSolverFns_spine_eq
    addKernelEqThm wholeSpineNm listFnTy midSplitE cardSrcE .one
    let hwholeProof := mkAppN (Lean.mkConst ``Eq.trans [2])
      #[listFnTy, prePlusSufE, midSplitE, cardSrcE,
        mkAppN (Lean.mkConst ``numoptl0card_append_eq)
          #[chkSrcE, sufSrcList, cardPreListE, sufSrcList, chkPreEqProof,
            mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy sufSrcList],
        Lean.mkConst wholeSpineNm]
    let chkInlFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (mkApp2 (Lean.mkConst ``LeanQbe.T.Module.inlinePlan)
        (Lean.mkConst ``Checker.bwenCheckerMod) planE)
    let cardInlFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns)
      (mkApp2 (Lean.mkConst ``LeanQbe.T.Module.inlinePlan)
        (Lean.mkConst ``L0CardSolver.bwenL0CardSolverMod) planE)
    let lhsSplitE := mkApp3 (Lean.mkConst ``List.append [1]) fnTy chkInlFnsE cardSufFlatE
    let splitProof := mkAppN (Lean.mkConst ``inlineFnsPlan_split_eq)
      #[planE, chkSrcE, cardSufFlatE, sufFlatList, sufSrcList, cardSrcE,
        hwholeProof, Lean.mkConst sufFlatEqNm, sufInlProof]
    addCertThm (ns ++ `bwenL0CardSolver_fns_split)
      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy lhsSplitE cardInlFnsE)
      splitProof

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card
