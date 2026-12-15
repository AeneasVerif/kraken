/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.NumOpt.Src.L0.L0CardChecker
meta import LeanQbe.T.Examples.NumOpt.Amd64.Convex.Bounds
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker.Flat

/-!
# Sharded Live Hints & Stack Bounds for `NumOptL0C1` (`NumOpt.Amd64.L0CardChecker.Bounds`)

Computes live register-allocation hints (`hints0..hints9`, with pre-synthesized `CrossPlan`
`crossData` oracle for `tflatSize ≥ 300`) and reverse-accumulated callee stack bounds
(`ext0..ext9`, extending `Convex.ext2` for the `18`-function `iv64.h` prefix) across all
`10` slices (`19` batched `B_tile = 16` `L0C1` checker functions) in parallel.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker

open LeanQbe.T LeanQbe.T.Amd64

public section

meta section

open Lean Elab Command

private def mkFlatNatListExpr (ns : Array Nat) (lo hi : Nat) : Lean.Expr :=
  let natTy := Lean.mkConst ``Nat
  Id.run do
    let mut acc := mkApp (Lean.mkConst ``List.nil [.zero]) natTy
    for revK in [:(hi - lo)] do
      let i := hi - 1 - revK
      acc := mkApp3 (Lean.mkConst ``List.cons [.zero]) natTy (Lean.mkNatLit ns[i]!) acc
    return acc

private def mkChunkedNatListExpr (pfx : Name) (ns : Array Nat) : CoreM Lean.Expr := do
  let natTy := Lean.mkConst ``Nat
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let chunkSz := 128
  if ns.size ≤ chunkSz then
    return mkFlatNatListExpr ns 0 ns.size
  let nChunks := (ns.size + chunkSz - 1) / chunkSz
  let mut chunkConsts : Array Lean.Expr := #[]
  for ci in [:nChunks] do
    let lo := ci * chunkSz
    let hi := min ns.size (lo + chunkSz)
    let cNm := pfx ++ Name.mkSimple s!"cd{ci}"
    addCertDef cNm listNatTy (mkFlatNatListExpr ns lo hi) true
    chunkConsts := chunkConsts.push (Lean.mkConst cNm)
  let rec go (lo hi : Nat) : Lean.Expr :=
    if hi - lo ≤ 1 then chunkConsts[lo]!
    else
      let mid := (lo + hi) / 2
      mkApp3 (Lean.mkConst ``List.append [.zero]) natTy (go lo mid) (go mid hi)
  termination_by hi - lo
  return go 0 chunkConsts.size

private def mkHintsExpr (pfx : Name) (h : x64Isa.Hints) : CoreM Lean.Expr := do
  let base := Lean.toExpr ({ h with crossData := [] } : x64Isa.Hints)
  if h.crossData.isEmpty then return base
  let cdE ← mkChunkedNatListExpr pfx h.crossData.toArray
  let some sInfo := Lean.getStructureInfo? (← getEnv) ``LeanQbe.T.Hints
    | throwError "mkHintsExpr: missing Hints structure info"
  let some fieldIdx := sInfo.fieldNames.idxOf? `crossData
    | throwError "mkHintsExpr: missing Hints.crossData field"
  let args := base.getAppArgs
  let argIdx := args.size - sInfo.fieldNames.size + fieldIdx
  return mkAppN base.getAppFn (args.set! argIdx cdE)

private def mkHintsListExpr (pfx : Name) (hs : List x64Isa.Hints) : CoreM Lean.Expr := do
  let hTy := Lean.toTypeExpr x64Isa.Hints
  let mut es : Array Lean.Expr := #[]
  let mut idx := 0
  for h in hs do
    es := es.push (← mkHintsExpr (pfx ++ Name.mkSimple s!"h{idx}") h)
    idx := idx + 1
  return es.foldr (fun e acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) hTy e acc)
    (mkApp (Lean.mkConst ``List.nil [.zero]) hTy)

run_cmd do
  let ns ← getCurrNamespace
  let inlMod :=
    LeanQbe.T.Examples.NumOpt.Src.L0CardChecker.bwenL0CardCheckerMod.inlinePlan l0c1InlPlan
  let flats : Array TFlatFn :=
    ((inlMod.fns.drop 18).map fun f => ⟨f.name, f.as, f.rs, reifyFunc f.body⟩).toArray
  if flats.size != 28 then
    throwError "NumOpt.Amd64.L0CardChecker.Bounds: expected 28 L0C1 functions, got {flats.size}"
  let hintsFn := spillHintsFn x64Isa
  let tasks := flats.map fun tf => Task.spawn fun () =>
    let ef := earlyOptFlat tf
    let tf4 := midStagePreCrossFlat {} x64LegalTarget ef
    let (mf, packed) :=
      midStageSynthesizeCrossFlat {} x64LegalTarget (tflatSize tf4 ≥ 300) ef tf4
    let h := { hintsFn mf.toFn with crossData := packed }
    (mf.sig, h, TFlat.ext mf.body)
  let stage1 := tasks.map Task.get
  let baseExt : List (SigEntry × Nat) := LeanQbe.T.Examples.NumOpt.Amd64.Convex.ext2
  let mut acc : List (SigEntry × Nat) := baseExt
  let mut allHints : Array x64Isa.Hints := #[]
  let mut allPairs : Array (SigEntry × Nat) := #[]
  let mut i := 0
  for (sig, h, ext) in stage1 do
    match checkAndBoundExt x64Isa x64Isa.frame.raBytes [] 0 acc h ext with
    | none => throwError "NumOpt.Amd64.L0CardChecker.Bounds: bound check failed at {i} ({sig.1})"
    | some b =>
      if b > 4096 then
        throwError "NumOpt.Amd64.L0CardChecker.Bounds: stack bound {b} > 4096 at {sig.1}"
      acc := (sig, b) :: acc
      allHints := allHints.push h
      allPairs := allPairs.push (sig, b)
    i := i + 1
  let slices : Array (Nat × Nat) :=
    #[(0, 3), (3, 6), (6, 7), (7, 9), (9, 10), (10, 11),
      (11, 12), (12, 14), (14, 16), (16, 18), (18, 21), (21, 24),
      (24, 26), (26, 28)]
  let listHintsTy := Lean.toTypeExpr (List x64Isa.Hints)
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  let tys := mkCertTypes
  liftCoreM do
    let mut prevExtE := Lean.toExpr baseExt
    for idx in [:slices.size] do
      let (a, b) := slices[idx]!
      let hs : List x64Isa.Hints := (allHints.extract a b).toList
      let psRev : List (SigEntry × Nat) := (allPairs.extract a b).toList.reverse
      let hNm := ns ++ Name.mkSimple s!"hints{idx}"
      let cNm := ns ++ Name.mkSimple s!"extChunk{idx}"
      let eNm := ns ++ Name.mkSimple s!"ext{idx}"
      let hsE ← mkHintsListExpr (ns ++ Name.mkSimple s!"hintsData{idx}") hs
      addCertDef hNm listHintsTy hsE true
      addCertDef cNm tys.listExtTy (Lean.toExpr psRev) true
      addCertDef eNm tys.listExtTy prevExtE true
      prevExtE := mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst cNm) (Lean.mkConst eNm)

end

end

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardChecker
