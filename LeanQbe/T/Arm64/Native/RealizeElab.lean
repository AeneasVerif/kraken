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
`[(cert := existingCert)]`
via `LeanQbe.T.Native.RealizeCommonElab` into the mechanical realization steps for `U : QbeUnit`:
1. `linked_seg_cert! ... (hints := live)` (`<pfx>Cert`) unless `(cert := existingCert)` is given,
2. `arm64_image_check` (`<pfx>Img`),
3. `abiClean := by t_kernel_rfl`,
4. `noLitAddrProg := by t_kernel_rfl`,
5. `@[expose, native_realization] public noncomputable def <pfx>Real := realizeLinked ...`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.Native

/-- Compile `unit : QbeUnit` (or reuse `(cert := existingCert)`), emit a checked AArch64
`ImageLit`, verify ABI & literal cleanliness, and register `@[native_realization]`
`<name|unit>Real : Realization byteSem unit`. -/
syntax (name := qbeRealizeCmd)
  "qbe_realize " ident " exports " "[" str,* "]" ("(" ident " := " term ")")* : command

end LeanQbe.T.Arm64.Native

end

meta section

namespace LeanQbe.T.Arm64.Native

open Lean Elab Command
open LeanQbe.T.Native.RealizeCommonElab
open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck

private def arm64RealizeBackend : RealizeBackend where
  targ := mkIdent ``LeanQbe.T.Arm64.armTarget
  layout := mkIdent ``LeanQbe.T.Arm64.armLayout
  legalTarget := mkIdent ``LeanQbe.T.Arm64.armLegalTarget
  labelClean := mkIdent ``LeanQbe.T.Arm64.armLabelClean
  relSuffix := "noLitAddr"
  emitImageAndReal isMod unitId certTerm imgId abiId relId realId gs _imageShards? := do
    let imgImageId := mkIdentFrom unitId (imgId.getId ++ `image)
    let imgCoreId := mkIdentFrom unitId (imgId.getId ++ `core)
    let imgHostsId := mkIdentFrom unitId (imgId.getId ++ `hosts)
    elabCommand <| ← `(command|
      open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
      arm64_image_check $imgId := (LeanQbe.T.LinkedCert.code $certTerm) exports [$gs,*])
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
