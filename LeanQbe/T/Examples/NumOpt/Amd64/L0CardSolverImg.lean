/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Native.RealizeCommonElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.RealizeCommonElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.L0Card.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.L0CardSolver` (`55` fns, `4` exports)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0Card

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

meta section

open Lean Elab Command Meta
open LeanQbe.T.Native.RealizeCommonElab LeanQbe.T.AsmV2.ImageCheckElabCore

run_cmd do
  let ns ← getCurrNamespace
  let imgNm := ns ++ `bwenL0CardSolverImg
  let shardNs := imgNm ++ `shards
  let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
  let dirTy := mkConst ``_root_.Directive
  let progTy := mkConst ``_root_.Program
  let (progE, exportsE, plan) ← liftTermElabM do
    let progE ← elabChecked (← `(LeanQbe.T.LinkedCert.code bwenL0CardSolverCert)) progTy
    let exportsE ← elabChecked
      (← `(["bwen_l0_card_solve_bytes", "bwen_l0_card_path_bytes", "bwen_l0_card_solve_arena",
        "bwen_l0_card_path_arena"]))
      (mkListTy (mkConst ``String))
    let plan ← planProgShards progE none defaultAutoShardDirThreshold
    return (progE, exportsE, plan)
  let shards ← liftTermElabM <| emitProgShards shardNs dirTy progTy progE plan
  let numShards := shards.dsConsts.size
  let mut shardItems : Array (Array X64SketchItem) := Array.mkEmpty numShards
  let mut sketches : Array (Nat × Nat × Array (String × Nat)) := Array.mkEmpty numShards
  for j in [:numShards] do
    let (items, byteLen, brEnd) ← liftTermElabM <|
      withCurrHeartbeats <| sketchProgram rcE shards.dsConsts[j]!
    let lbls := items.filterMap fun it => if it.kind == 0 then some (it.name, it.pc) else none
    shardItems := shardItems.push items
    sketches := sketches.push (byteLen, brEnd, lbls)
  let metaNm := shardNs ++ `meta
  let (labels, idxOf, starts) ← liftTermElabM <| withCurrHeartbeats <|
    emitX64ImgMetaFromSketches metaNm sketches exportsE (sortSlices := 1) (emitSorted := false)
      (exposeMeta := false) (emitStarts := false)
  let sortedNm := shardNs ++ `sorted
  let nSort := min (max numShards ((labels.size + 199) / 200)) labels.size
  let mut sortConsts : Array Lean.Expr := Array.mkEmpty nSort
  for j in [:nSort] do
    let sNm := shardNs ++ Name.mkSimple s!"sort{j}"
    liftTermElabM <| withCurrHeartbeats <| emitX64SortedShard sNm metaNm j nSort
    sortConsts := sortConsts.push (mkConst sNm)
  liftTermElabM <| withCurrHeartbeats <| emitX64ChainSorted sortedNm metaNm sortConsts
  let totalLen := starts[numShards]!.1
  let mut acc := 1 <<< (8 * totalLen)
  let mut encNms : Array Name := Array.mkEmpty numShards
  for j in [:numShards] do
    let encNm := shardNs ++ Name.mkSimple s!"enc{j}"
    let range := (starts[j]!, starts[j + 1]!)
    let rawVal ← liftTermElabM <| withCurrHeartbeats <|
      emitX64EncodeShardFromItems encNm rcE shardItems[j]! labels idxOf range j
    acc := acc + (rawVal <<< (8 * range.1.1))
    encNms := encNms.push encNm
  liftTermElabM <| withCurrHeartbeats <| emitX64ImgLitFromAcc imgNm metaNm acc totalLen exportsE
  let mut chkConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let chkNm := shardNs ++ Name.mkSimple s!"chk{j}"
    liftTermElabM <| withCurrHeartbeats <|
      emitX64CheckShardWithRange chkNm rcE shards.dsConsts[j]! encNms[j]! imgNm metaNm
        (starts[j]!, starts[j + 1]!)
    chkConsts := chkConsts.push (mkConst chkNm)
  liftTermElabM <| withCurrHeartbeats <|
    emitX64ChainImageWithStarts imgNm metaNm rcE progE shards.chunksListE chkConsts
      (mkConst shards.codeEqFlatNm) starts (sortedPf? := some (mkConst sortedNm))
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "abiClean" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.abiClean ``LeanQbe.T.Amd64.Native.abiClean_flatten shards
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "noBareRel" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg_flatten shards

end

public theorem bwenL0CardSolver_abiClean :
    abiClean bwenL0CardSolverCert.code = true :=
  bwenL0CardSolverImg.shards.abiClean_prog

public theorem bwenL0CardSolver_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenL0CardSolverImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenL0CardSolverImg.hostOf base).prog = true := by
  intro base _
  exact bwenL0CardSolverImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.L0Card

namespace LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolverImg

public abbrev bwenL0CardSolverImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0Card.bwenL0CardSolverImg

public noncomputable abbrev bwenL0CardSolverCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.L0Card.bwenL0CardSolverCert

end LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolverImg
