/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Native.RealizeCommonElab
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.RealizeCommonElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Spectral` (`40` fns, `2` exports)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

meta section

open Lean Elab Command Meta
open LeanQbe.T.Native.RealizeCommonElab LeanQbe.T.AsmV2.ImageCheckElabCore

run_cmd do
  let ns ← getCurrNamespace
  let imgNm := ns ++ `bwenSpectralCondImg
  let shardNs := imgNm ++ `shards
  let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
  let dirTy := mkConst ``_root_.Directive
  let progTy := mkConst ``_root_.Program
  let (progE, exportsE, plan) ← liftTermElabM do
    let progE ← elabChecked (← `(LeanQbe.T.LinkedCert.code bwenSpectralCondCert)) progTy
    let exportsE ← elabChecked
      (← `(["bwen_spectral_apply_banded_bytes", "bwen_spectral_cond_apply_bytes"]))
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

public theorem bwenSpectralCond_abiClean :
    abiClean bwenSpectralCondCert.code = true :=
  bwenSpectralCondImg.shards.abiClean_prog

public theorem bwenSpectralCond_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenSpectralCondImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenSpectralCondImg.hostOf base).prog = true := by
  intro base _
  exact bwenSpectralCondImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCondImg

public abbrev bwenSpectralCondImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.bwenSpectralCondImg

public noncomputable abbrev bwenSpectralCondCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.bwenSpectralCondCert

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCondImg
