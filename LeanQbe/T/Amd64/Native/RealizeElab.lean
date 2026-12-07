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

Expands `qbe_realize U exports [...] [(name := pfx)] [(chunkSize := n)]` via
`LeanQbe.T.Native.RealizeCommonElab` into the 5 mechanical realization steps for `U : QbeUnit`:
1. `linked_seg_cert! ... (hints := live)` (`<pfx>Cert`),
2. `x64_native_image` (`<pfx>Img`),
3. `abiClean := by t_kernel_rfl`,
4. `noBareRelLabelProg := by t_kernel_rfl`,
5. `@[expose, native_realization] public noncomputable def <pfx>Real := realizeLinked ...`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Native

/-- Compile `unit : QbeUnit`, emit a checked x86-64 `CodeImage`, verify ABI & reloc cleanliness,
and register `@[native_realization]` `<name|unit>Real : Realization byteSem unit`. -/
syntax (name := qbeRealizeCmd)
  "qbe_realize " ident " exports " "[" str,* "]"
  (" (" &"name" " := " ident ")")? (" (" &"chunkSize" " := " num ")")? : command

end LeanQbe.T.Amd64.Native

end

meta section

namespace LeanQbe.T.Amd64.Native

open Lean Elab Command
open LeanQbe.T.Native.RealizeCommonElab
open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck

private def x64RealizeBackend : RealizeBackend where
  targ := mkIdent ``LeanQbe.T.Amd64.x64Target
  layout := mkIdent ``LeanQbe.T.Amd64.x64Layout
  legalTarget := mkIdent ``LeanQbe.T.Amd64.x64LegalTarget
  labelClean := mkIdent ``LeanQbe.T.Amd64.x64LabelClean
  relSuffix := "noBareRelLabel"
  emitImageAndReal isMod unitId certId imgId abiId relId realId gs := do
    let imgHostOfId := mkIdentFrom unitId (imgId.getId ++ `hostOf)
    let imgCheckId := mkIdentFrom unitId (imgId.getId ++ `check)
    let imgValidId := mkIdentFrom unitId (imgId.getId ++ `valid)
    let imgLoadedId := mkIdentFrom unitId (imgId.getId ++ `loaded)
    elabCommand <| ← `(command|
      open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
      x64_native_image $imgId := (LeanQbe.T.LinkedCert.code $certId) exports [$gs,*])
    emitThm isMod abiId
      (← `(LeanQbe.T.Amd64.Native.abiClean (LeanQbe.T.LinkedCert.code $certId) = true))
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
    let realTy ← `(LeanQbe.T.Native.Realization LeanQbe.T.Amd64.Native.byteSem $unitId)
    let realVal ← `(LeanQbe.T.Amd64.Native.realizeLinked $unitId $certId (by decide)
      $imgId [$gs,*] (LeanQbe.T.Amd64.Native.ImageOk.of_checkValidNat $imgValidId)
      $imgHostOfId $imgLoadedId $abiId $relId)
    emitRealDef isMod realId realTy realVal

elab_rules : command
  | `(qbe_realize $unitId exports [$gs,*] $[(name := $name?)]? $[(chunkSize := $chunk?)]?) =>
    elabQbeRealize x64RealizeBackend unitId gs name? chunk?

end LeanQbe.T.Amd64.Native

end
