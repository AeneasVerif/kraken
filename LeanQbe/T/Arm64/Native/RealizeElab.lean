module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Targ
public import LeanQbe.T.Native.RealizeCommonElab
public meta import Lean
public meta import LeanQbe.T.Arm64.Targ
public meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public meta import LeanQbe.T.Native.RealizeCommonElab

/-!
# AArch64 `qbe_realize` Command Macro (`LeanQbe.T.Arm64.Native.RealizeElab`)

Expands
`qbe_realize U exports [...] [(name := pfx)] [(chunkSize := n)] [(staged := b)]`
`[(cert := existingCert)] [(imageShards := k)]`
via `LeanQbe.T.Native.RealizeCommonElab` into the mechanical realization steps for `U : QbeUnit`:
1. `linked_seg_cert! ... (hints := live)` (`<pfx>Cert`) unless `(cert := existingCert)` is given,
2. `arm64_image_check` (`<pfx>Img`) — automatically sharded via `arm64_meta_shard` /
   `arm64_img_meta` / `arm64_encode_shard` / `arm64_img_lit` / `arm64_walk_shard` /
   `arm64_chain_image` whenever `cert.code` exceeds `600` directives or `(imageShards := k)`
   (`k > 1`) is passed, using `O(N)` chunk-aligned sharding and `O(1)` label uniqueness from
   `linkedCert_code_labelsUnique`,
3. `abiClean` (`t_kernel_rfl` or sharded `abiClean_flatten`),
4. `noLitAddrProg` (`t_kernel_rfl` or sharded `noLitAddrProg_flatten` +
   `noLitAddrProg_imageHostOf`),
5. `@[expose, native_realization] public noncomputable def <pfx>Real := realizeLinked ...`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.Native

/-- Compile `unit : QbeUnit` (or reuse `(cert := existingCert)`), emit a checked AArch64
`ImageLit` (auto-sharded above `600` directives or via `(imageShards := k)`), verify ABI & literal
cleanliness, and register `@[native_realization]` `<name|unit>Real : Realization byteSem unit`. -/
syntax (name := qbeRealizeCmd)
  "qbe_realize " ident " exports " "[" str,* "]" ("(" ident " := " term ")")* : command

end LeanQbe.T.Arm64.Native

end

meta section

namespace LeanQbe.T.Arm64.Native

open Lean Elab Command Meta
open LeanQbe.T.Native.RealizeCommonElab
open LeanQbe.T.AsmV2.ImageCheckElabCore
open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck

private def arm64AutoShardDirThreshold : Nat := defaultAutoShardDirThreshold

/-- Emit sharded AArch64 `ImageLit` + `abiClean` + `noLitAddrProg` proofs for `progE` using
chunk-aligned `plan`, running each shard command independently so 50–500-fn modules realize in
`O(N)` linear kernel time under default `maxHeartbeats`. -/
private def emitShardedArm64ImageAndChecks (unitId imgId : Ident) (certTerm : Term)
    (progE : Lean.Expr) (gs : TSyntaxArray `str) (plan : ProgShardPlan) :
    CommandElabM (Name × Name) := do
  let imgNm := (← getCurrNamespace) ++ imgId.getId
  let shardNs := imgNm ++ `shards
  let relShardPrefix := imgId.getId ++ `shards
  let dirTy := mkConst ``_root_.Directive
  let progTy := mkConst ``_root_.Program
  let shards ← liftTermElabM <| emitProgShards shardNs dirTy progTy progE plan
  let numShards := shards.dsConsts.size
  let mut dsTerms : Array Term := Array.mkEmpty numShards
  let mut mTerms : Array Term := Array.mkEmpty numShards
  for j in [:numShards] do
    let dsId := mkIdentFrom unitId (relShardPrefix ++ Name.mkSimple s!"ds{j}")
    let dsT : Term := dsId
    dsTerms := dsTerms.push dsT
    let mId := mkIdentFrom unitId (relShardPrefix ++ Name.mkSimple s!"m{j}")
    elabCommand <| ← `(command|
      open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
      arm64_meta_shard $mId := $dsT)
    mTerms := mTerms.push (mId : Term)
  let metaId := mkIdentFrom unitId (relShardPrefix ++ `meta)
  elabCommand <| ← `(command|
    open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
    arm64_img_meta $metaId := [$mTerms,*] exports [$gs,*])
  let mut encTerms : Array Term := Array.mkEmpty numShards
  for j in [:numShards] do
    let eId := mkIdentFrom unitId (relShardPrefix ++ Name.mkSimple s!"enc{j}")
    let dsT := dsTerms[j]!
    let jLit := Syntax.mkNumLit (toString j)
    elabCommand <| ← `(command|
      open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
      arm64_encode_shard $eId := $dsT from $metaId at $jLit)
    encTerms := encTerms.push (eId : Term)
  elabCommand <| ← `(command|
    open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
    arm64_img_lit $imgId := $metaId with [$encTerms,*] exports [$gs,*])
  let mut wkTerms : Array Term := Array.mkEmpty numShards
  for j in [:numShards] do
    let wId := mkIdentFrom unitId (relShardPrefix ++ Name.mkSimple s!"wk{j}")
    let dsT := dsTerms[j]!
    let jLit := Syntax.mkNumLit (toString j)
    elabCommand <| ← `(command|
      open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
      arm64_walk_shard $wId := $dsT on $imgId using $metaId at $jLit)
    wkTerms := wkTerms.push (wId : Term)
  let codeEqFlatId := mkIdentFrom unitId (relShardPrefix ++ `code_eq_flatten)
  elabCommand <| ← `(command|
    open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
    arm64_chain_image $imgId := (LeanQbe.T.LinkedCert.code $certTerm)
      from [$dsTerms,*] with [$wkTerms,*]
      unique (LeanQbe.T.Native.RealizeCommonElab.linkedCert_code_labelsUnique $certTerm)
      proof $codeEqFlatId)
  let abiProgNm ← liftTermElabM <| emitShardedBoolPred shardNs "abiClean" dirTy progTy progE
    ``LeanQbe.T.Arm64.Native.abiClean ``LeanQbe.T.Arm64.Native.abiClean_flatten shards
  let noLitProgNm ← liftTermElabM <| emitShardedBoolPred shardNs "noLitAddr" dirTy progTy progE
    ``LeanQbe.T.Arm64.Native.noLitAddrProg ``LeanQbe.T.Arm64.Native.noLitAddrProg_flatten shards
  return (abiProgNm, noLitProgNm)

private def arm64RealizeBackend : RealizeBackend where
  targ := mkIdent ``LeanQbe.T.Arm64.armTarget
  layout := mkIdent ``LeanQbe.T.Arm64.armLayout
  legalTarget := mkIdent ``LeanQbe.T.Arm64.armLegalTarget
  labelClean := mkIdent ``LeanQbe.T.Arm64.armLabelClean
  relSuffix := "noLitAddr"
  emitImageAndReal isMod unitId certTerm imgId abiId relId realId gs imageShards? := do
    let imgImageId := mkIdentFrom unitId (imgId.getId ++ `image)
    let imgCoreId := mkIdentFrom unitId (imgId.getId ++ `core)
    let imgHostsId := mkIdentFrom unitId (imgId.getId ++ `hosts)
    let progT ← `(LeanQbe.T.LinkedCert.code $certTerm)
    let (progE, plan) ← liftTermElabM do
      let progE ← elabChecked progT (mkConst ``_root_.Program)
      let plan ← planProgShards progE imageShards? arm64AutoShardDirThreshold
      return (progE, plan)
    if plan.isUnsharded then
      elabCommand <| ← `(command|
        open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
        arm64_image_check $imgId := (LeanQbe.T.LinkedCert.code $certTerm) exports [$gs,*]
          unique (LeanQbe.T.Native.RealizeCommonElab.linkedCert_code_labelsUnique $certTerm))
      emitThm isMod abiId
        (← `(LeanQbe.T.Arm64.Native.abiClean (LeanQbe.T.LinkedCert.code $certTerm) = true))
        (← `(Lean.Parser.Tactic.tacticSeq| t_kernel_rfl))
      emitThm isMod relId
        (← `(∀ base : Int64,
          base.toUInt64.toNat + (LeanQbe.T.Native.CodeImage.text $imgImageId).size < 2 ^ 64 →
            LeanQbe.T.Arm64.Native.noLitAddrProg
              (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf $imgCoreId base).prog = true))
        (← `(Lean.Parser.Tactic.tacticSeq|
          intro base _
          rw [LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf_prog]
          t_kernel_rfl))
    else
      let (abiProgNm, noLitProgNm) ←
        emitShardedArm64ImageAndChecks unitId imgId certTerm progE gs plan
      let abiProgId := mkIdentFrom unitId (`_root_ ++ abiProgNm)
      let noLitProgId := mkIdentFrom unitId (`_root_ ++ noLitProgNm)
      emitThm isMod abiId
        (← `(LeanQbe.T.Arm64.Native.abiClean (LeanQbe.T.LinkedCert.code $certTerm) = true))
        (← `(Lean.Parser.Tactic.tacticSeq| exact $abiProgId))
      emitThm isMod relId
        (← `(∀ base : Int64,
          base.toUInt64.toNat + (LeanQbe.T.Native.CodeImage.text $imgImageId).size < 2 ^ 64 →
            LeanQbe.T.Arm64.Native.noLitAddrProg
              (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf $imgCoreId base).prog = true))
        (← `(Lean.Parser.Tactic.tacticSeq|
          intro base _
          exact LeanQbe.T.Arm64.Native.noLitAddrProg_imageHostOf $imgCoreId $noLitProgId base))
    let realTy ← `(LeanQbe.T.Native.Realization LeanQbe.T.Arm64.Native.byteSem $unitId)
    let realVal ← `(LeanQbe.T.Arm64.Native.realizeLinked $unitId $certTerm (by decide)
      $imgImageId [$gs,*]
      (LeanQbe.T.Arm64.Native.ImageOk.of_checkValidNat
        (LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_validNat $imgCoreId))
      (LeanQbe.T.Arm64.AsmV2.ImageCheck.imageHostOf $imgCoreId)
      $imgHostsId $abiId $relId)
    emitRealDef isMod realId realTy realVal

elab_rules : command
  | `(qbe_realize $unitId exports [$gs,*] $[($optKeys := $optVals)]*) =>
    elabQbeRealize arm64RealizeBackend unitId gs optKeys optVals

end LeanQbe.T.Arm64.Native

end
