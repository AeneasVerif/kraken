module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Native.RealizeCommonElab
public meta import Lean
public meta import LeanQbe.T.Amd64.Targ
public meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public meta import LeanQbe.T.Native.RealizeCommonElab

/-!
# x86-64 `qbe_realize` Command Macro (`LeanQbe.T.Amd64.Native.RealizeElab`)

Expands
`qbe_realize U exports [...] [(name := pfx)] [(chunkSize := n)] [(staged := b)]`
`[(cert := existingCert)] [(imageShards := k)]`
via `LeanQbe.T.Native.RealizeCommonElab` into the mechanical realization steps for `U : QbeUnit`:
1. `linked_seg_cert! ... (hints := live)` (`<pfx>Cert`) unless `(cert := existingCert)` is given,
2. `x64_native_image` (`<pfx>Img`) — automatically sharded via `x64_sketch_shard` /
   `x64_img_meta` / `x64_encode_shard` / `x64_img_lit` / `x64_check_shard` / `x64_chain_image`
   whenever `cert.code` exceeds `600` directives or `(imageShards := k)` (`k > 1`) is passed,
3. `abiClean` (`t_kernel_rfl` or sharded `abiClean_flatten`),
4. `noBareRelLabelProg` (`t_kernel_rfl` or sharded `noBareRelLabelProg_flatten`),
5. `@[expose, native_realization] public noncomputable def <pfx>Real := realizeLinked ...`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Native

/-- Compile `unit : QbeUnit` (or reuse `(cert := existingCert)`), emit a checked x86-64
`CodeImage` (auto-sharded above `600` directives or via `(imageShards := k)`), verify ABI & reloc
cleanliness, and register `@[native_realization]` `<name|unit>Real : Realization byteSem unit`. -/
syntax (name := qbeRealizeCmd)
  "qbe_realize " ident " exports " "[" str,* "]" ("(" ident " := " term ")")* : command

end LeanQbe.T.Amd64.Native

end

meta section

namespace LeanQbe.T.Amd64.Native

open Lean Elab Command Meta
open LeanQbe.T.Native.RealizeCommonElab
open LeanQbe.T.AsmV2.ImageCheckElabCore
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck

private def x64AutoShardDirThreshold : Nat := defaultAutoShardDirThreshold

/-- Emit sharded x86-64 `CodeImage` + `abiClean` + `noBareRelLabelProg` proofs for `progE`
using chunk-aligned `plan`, resetting heartbeats per shard/phase so 50–500-fn modules realize in
`O(N)` linear kernel time under default `maxHeartbeats`. -/
private def emitShardedX64ImageAndChecks (imgNm : Name) (progE exportsE : Lean.Expr)
    (plan : ProgShardPlan) : CommandElabM (Name × Name) := do
  let shardNs := imgNm ++ `shards
  let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
  let dirTy := mkConst ``Kraken.X64.Directive
  let progTy := mkConst ``Kraken.X64.Program
  let shards ← liftTermElabM <| emitProgShards shardNs dirTy progTy progE plan
  let numShards := shards.dsConsts.size
  let mut shardItems : Array (Array X64SketchItem) := Array.mkEmpty numShards
  let mut sketches : Array (Nat × Nat × Array (String × Nat)) := Array.mkEmpty numShards
  for j in [:numShards] do
    let (items, byteLen, brEnd) ← liftTermElabM <| sketchProgram rcE shards.dsConsts[j]!
    let lbls := items.filterMap fun it => if it.kind == 0 then some (it.name, it.pc) else none
    shardItems := shardItems.push items
    sketches := sketches.push (byteLen, brEnd, lbls)
  let metaNm := shardNs ++ `meta
  let (labels, idxOf, starts) ← liftTermElabM <|
    emitX64ImgMetaFromSketches metaNm sketches exportsE (sortSlices := 1) (emitSorted := false)
      (exposeMeta := false) (emitStarts := false)
  let nLabels := labels.size
  let sortedNm := shardNs ++ `sorted
  if nLabels == 0 then
    liftTermElabM <| emitX64ChainSorted sortedNm metaNm #[]
  else
    let nSort := min (max numShards ((nLabels + 199) / 200)) nLabels
    let mut sortConsts : Array Lean.Expr := Array.mkEmpty nSort
    for j in [:nSort] do
      let sNm := shardNs ++ Name.mkSimple s!"sort{j}"
      liftTermElabM <| emitX64SortedShard sNm metaNm j nSort
      sortConsts := sortConsts.push (mkConst sNm)
    liftTermElabM <| emitX64ChainSorted sortedNm metaNm sortConsts
  let totalLen := starts[numShards]!.1
  let mut acc := 1 <<< (8 * totalLen)
  let mut encNms : Array Name := Array.mkEmpty numShards
  for j in [:numShards] do
    let encNm := shardNs ++ Name.mkSimple s!"enc{j}"
    let range := (starts[j]!, starts[j + 1]!)
    let rawVal ← liftTermElabM <|
      emitX64EncodeShardFromItems encNm rcE shardItems[j]! labels idxOf range j
    acc := acc + (rawVal <<< (8 * range.1.1))
    encNms := encNms.push encNm
  liftTermElabM <| emitX64ImgLitFromAcc imgNm metaNm acc totalLen exportsE
  let mut chkConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let chkNm := shardNs ++ Name.mkSimple s!"chk{j}"
    liftTermElabM <| emitX64CheckShardWithRange chkNm rcE shards.dsConsts[j]! encNms[j]! imgNm
      metaNm (starts[j]!, starts[j + 1]!)
    chkConsts := chkConsts.push (mkConst chkNm)
  liftTermElabM <| emitX64ChainImageWithStarts imgNm metaNm rcE progE shards.chunksListE chkConsts
    (mkConst shards.codeEqFlatNm) starts (sortedPf? := some (mkConst sortedNm))
  let abiProgNm ← liftTermElabM <| emitShardedBoolPred shardNs "abiClean" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.abiClean ``LeanQbe.T.Amd64.Native.abiClean_flatten shards
  let relProgNm ← liftTermElabM <| emitShardedBoolPred shardNs "noBareRel" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg_flatten shards
  return (abiProgNm, relProgNm)

private def x64RealizeBackend : RealizeBackend where
  targ := mkIdent ``LeanQbe.T.Amd64.x64Target
  layout := mkIdent ``LeanQbe.T.Amd64.x64Layout
  legalTarget := mkIdent ``LeanQbe.T.Amd64.x64LegalTarget
  labelClean := mkIdent ``LeanQbe.T.Amd64.x64LabelClean
  relSuffix := "noBareRelLabel"
  emitImageAndReal isMod unitId certTerm imgId abiId relId realId gs imageShards? := do
    let imgHostOfId := mkIdentFrom unitId (imgId.getId ++ `hostOf)
    let imgCheckId := mkIdentFrom unitId (imgId.getId ++ `check)
    let imgValidId := mkIdentFrom unitId (imgId.getId ++ `valid)
    let imgLoadedId := mkIdentFrom unitId (imgId.getId ++ `loaded)
    let progT ← `(LeanQbe.T.LinkedCert.code $certTerm)
    let exportsT ← `([$gs,*])
    let (progE, exportsE, plan) ← liftTermElabM do
      let progE ← elabChecked progT (mkConst ``Kraken.X64.Program)
      let exportsE ← elabChecked exportsT (mkListTy (mkConst ``String))
      let plan ← planProgShards progE imageShards? x64AutoShardDirThreshold
      return (progE, exportsE, plan)
    if plan.isUnsharded then
      elabCommand <| ← `(command|
        open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
        x64_native_image $imgId := (LeanQbe.T.LinkedCert.code $certTerm) exports [$gs,*])
      emitThm isMod abiId
        (← `(LeanQbe.T.Amd64.Native.abiClean (LeanQbe.T.LinkedCert.code $certTerm) = true))
        (← `(Lean.Parser.Tactic.tacticSeq| t_kernel_rfl))
      emitThm isMod relId
        (← `(∀ base : Int64,
          base.toUInt64.toNat + (LeanQbe.T.Native.CodeImage.text $imgId).size < 2 ^ 64 →
            LeanQbe.T.Amd64.Native.noBareRelLabelProg ($imgHostOfId base).prog = true))
        (← `(Lean.Parser.Tactic.tacticSeq|
          intro base hfit
          change LeanQbe.T.Amd64.Native.noBareRelLabelProg
            (LeanQbe.T.Amd64.AsmV2.ImageCheck.x64V2HostOfCheck $imgCheckId base).prog = true
          rw [(LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_loaded $imgCheckId base hfit).1]
          t_kernel_rfl))
    else
      let imgNm := (← getCurrNamespace) ++ imgId.getId
      let (abiProgNm, relProgNm) ←
        emitShardedX64ImageAndChecks imgNm progE exportsE plan
      let abiProgId := mkIdentFrom unitId (`_root_ ++ abiProgNm)
      let relProgId := mkIdentFrom unitId (`_root_ ++ relProgNm)
      emitThm isMod abiId
        (← `(LeanQbe.T.Amd64.Native.abiClean (LeanQbe.T.LinkedCert.code $certTerm) = true))
        (← `(Lean.Parser.Tactic.tacticSeq| exact $abiProgId))
      emitThm isMod relId
        (← `(∀ base : Int64,
          base.toUInt64.toNat + (LeanQbe.T.Native.CodeImage.text $imgId).size < 2 ^ 64 →
            LeanQbe.T.Amd64.Native.noBareRelLabelProg ($imgHostOfId base).prog = true))
        (← `(Lean.Parser.Tactic.tacticSeq|
          intro base _
          exact $relProgId))
    let realTy ← `(LeanQbe.T.Native.Realization LeanQbe.T.Amd64.Native.byteSem $unitId)
    let realVal ← `(LeanQbe.T.Amd64.Native.realizeLinked $unitId $certTerm (by decide)
      $imgId [$gs,*] (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat $imgValidId)
      $imgHostOfId $imgLoadedId $abiId $relId)
    emitRealDef isMod realId realTy realVal

elab_rules : command
  | `(qbe_realize $unitId exports [$gs,*] $[($optKeys := $optVals)]*) =>
    elabQbeRealize x64RealizeBackend unitId gs optKeys optVals

end LeanQbe.T.Amd64.Native

end
