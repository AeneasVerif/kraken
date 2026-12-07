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

private def x64AutoShardDirThreshold : Nat := 600

/-- Assemble `∀ ds ∈ chunks, predFn ds = true` from per-shard `predFn ds_j = true` proofs. -/
private def mkForallMemBoolPf (progTy predFnE : Lean.Expr)
    (dsConsts : Array Lean.Expr) (shardThms : Array Name) : Lean.Expr := Id.run do
  let boolTy := mkConst ``Bool
  let predLam := Lean.mkLambda `ds .default progTy
    (mkApp3 (mkConst ``Eq [.succ .zero]) boolTy (mkApp predFnE (Lean.mkBVar 0))
      (mkConst ``Bool.true))
  let mut tailE := mkApp (mkConst ``List.nil [.zero]) progTy
  let mut pf := mkApp2 (mkConst ``LeanQbe.T.Native.RealizeCommonElab.forall_mem_nil)
    progTy predLam
  for revIdx in [:dsConsts.size] do
    let j := dsConsts.size - 1 - revIdx
    let dsE := dsConsts[j]!
    pf := mkAppN (mkConst ``LeanQbe.T.Native.RealizeCommonElab.forall_mem_cons)
      #[progTy, predLam, dsE, tailE, mkConst shardThms[j]!, pf]
    tailE := mkApp3 (mkConst ``List.cons [.zero]) progTy dsE tailE
  return pf

/-- Emit sharded x86-64 `CodeImage` + `abiClean` + `noBareRelLabelProg` proofs for `progE`
partitioned into `numShards ≥ 2` slices, returning the assembled `abiClean` and
`noBareRelLabelProg` theorem names. -/
private def emitShardedX64ImageAndChecks (imgNm : Name) (progE exportsE : Lean.Expr)
    (nDirs numShards : Nat) : MetaM (Name × Name) := do
  let shardNs := imgNm ++ `shards
  let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
  let dirTy := mkConst ``_root_.Directive
  let progTy := mkConst ``_root_.Program
  let mut slices : Array (Nat × Nat) := Array.mkEmpty numShards
  let mut pos := 0
  for j in [:numShards] do
    let rem := nDirs - pos
    let remS := numShards - j
    let cnt := (rem + remS - 1) / remS
    slices := slices.push (pos, cnt)
    pos := pos + cnt
  let mut dsConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let (st, cnt) := slices[j]!
    let dsNm := shardNs ++ Name.mkSimple s!"ds{j}"
    let sliceE := LeanQbe.T.mkSliceExpr dirTy progE st cnt (j + 1 == numShards) .zero
    addDef dsNm progTy sliceE false
    dsConsts := dsConsts.push (mkConst dsNm)
  let chunksListE := mkListExpr progTy dsConsts.toList
  let mut flatPf : Lean.Expr := default
  let mut restE := mkApp (mkConst ``List.nil [.zero]) dirTy
  for revIdx in [:numShards] do
    let j := numShards - 1 - revIdx
    let (st, cnt) := slices[j]!
    flatPf := if revIdx == 0 then
      mkApp3 (mkConst ``LeanQbe.T.slice_last_eq [.zero]) dirTy progE (lit st)
    else
      mkApp6 (mkConst ``LeanQbe.T.slice_cons_eq [.zero])
        dirTy progE restE (lit st) (lit cnt) flatPf
    restE := mkApp3 (mkConst ``List.append [.zero]) dirTy dsConsts[j]! restE
  let codeEqFlatNm := shardNs ++ `code_eq_flatten
  let flatEqTy := mkApp3 (mkConst ``Eq [.succ .zero]) progTy progE
    (mkApp2 (mkConst ``List.flatten [.zero]) dirTy chunksListE)
  addThm codeEqFlatNm flatPf (some flatEqTy)
  let mut skConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let skNm := shardNs ++ Name.mkSimple s!"sk{j}"
    emitX64SketchShard skNm rcE dsConsts[j]!
    skConsts := skConsts.push (mkConst skNm)
  let metaNm := shardNs ++ `meta
  let sksE := mkListExpr (mkConst ``X64ChunkSketch) skConsts.toList
  emitX64ImgMeta metaNm sksE exportsE (sortSlices := numShards)
  let mut encNms : Array Name := Array.mkEmpty numShards
  let mut encRawConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let encNm := shardNs ++ Name.mkSimple s!"enc{j}"
    emitX64EncodeShard encNm rcE dsConsts[j]! metaNm j
    encNms := encNms.push encNm
    encRawConsts := encRawConsts.push (mkConst (encNm ++ `rawNat))
  let encsE := mkListExpr (mkConst ``Nat) encRawConsts.toList
  emitX64ImgLit imgNm metaNm encsE exportsE
  let mut chkConsts : Array Lean.Expr := Array.mkEmpty numShards
  for j in [:numShards] do
    let chkNm := shardNs ++ Name.mkSimple s!"chk{j}"
    emitX64CheckShard chkNm rcE dsConsts[j]! encNms[j]! imgNm metaNm j
    chkConsts := chkConsts.push (mkConst chkNm)
  emitX64ChainImage imgNm metaNm rcE progE chunksListE chkConsts (mkConst codeEqFlatNm)
  let abiFnE := mkConst ``LeanQbe.T.Amd64.Native.abiClean
  let relFnE := mkConst ``LeanQbe.T.Amd64.Native.noBareRelLabelProg
  let mut abiShards : Array Name := Array.mkEmpty numShards
  let mut relShards : Array Name := Array.mkEmpty numShards
  for j in [:numShards] do
    let aNm := shardNs ++ Name.mkSimple s!"abiClean_{j}"
    let rNm := shardNs ++ Name.mkSimple s!"noBareRel_{j}"
    addEqTrue aNm (mkApp abiFnE dsConsts[j]!)
    addEqTrue rNm (mkApp relFnE dsConsts[j]!)
    abiShards := abiShards.push aNm
    relShards := relShards.push rNm
  let abiAllPf := mkForallMemBoolPf progTy abiFnE dsConsts abiShards
  let relAllPf := mkForallMemBoolPf progTy relFnE dsConsts relShards
  let flatE := mkApp2 (mkConst ``List.flatten [.zero]) dirTy chunksListE
  let abiFlatPf := mkApp2 (mkConst ``LeanQbe.T.Amd64.Native.abiClean_flatten) chunksListE abiAllPf
  let relFlatPf := mkApp2 (mkConst ``LeanQbe.T.Amd64.Native.noBareRelLabelProg_flatten)
    chunksListE relAllPf
  let abiProgNm := shardNs ++ `abiClean_prog
  let relProgNm := shardNs ++ `noBareRel_prog
  addThm abiProgNm
    (mkAppN (mkConst ``LeanQbe.T.Native.RealizeCommonElab.bool_pred_of_eq)
      #[progTy, abiFnE, progE, flatE, mkConst codeEqFlatNm, abiFlatPf])
  addThm relProgNm
    (mkAppN (mkConst ``LeanQbe.T.Native.RealizeCommonElab.bool_pred_of_eq)
      #[progTy, relFnE, progE, flatE, mkConst codeEqFlatNm, relFlatPf])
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
    let (progE, exportsE, nDirs) ← liftTermElabM do
      let progE ← elabChecked progT (mkConst ``_root_.Program)
      let exportsE ← elabChecked exportsT (mkListTy (mkConst ``String))
      let dirs ← exprListOf "qbe_realize" "program" progE
      return (progE, exportsE, dirs.size)
    let numShards : Nat := match imageShards? with
      | some k => if k ≤ 1 || nDirs == 0 then 1 else min k nDirs
      | none =>
        if nDirs > x64AutoShardDirThreshold then
          (nDirs + x64AutoShardDirThreshold - 1) / x64AutoShardDirThreshold
        else 1
    if numShards ≤ 1 then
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
      let (abiProgNm, relProgNm) ← liftTermElabM <|
        emitShardedX64ImageAndChecks imgNm progE exportsE nDirs numShards
      let abiProgId := mkIdentFrom unitId abiProgNm
      let relProgId := mkIdentFrom unitId relProgNm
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
