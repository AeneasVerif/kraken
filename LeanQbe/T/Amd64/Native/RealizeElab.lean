module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.MainCertSeg
public meta import Lean
public meta import LeanQbe.T.MainCertSegElab
public meta import LeanQbe.T.MainHints
public meta import LeanQbe.T.Amd64.Targ
public meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.FlatLemmas

/-!
# x86-64 `qbe_realize` Command Macro (`LeanQbe.T.Amd64.Native.RealizeElab`)

Expands `qbe_realize U exports [...]` into the 5 mechanical realization steps for `U : QbeUnit`:
1. `linked_seg_cert!` (`<U>Cert`),
2. `x64_native_image` (`<U>Img`),
3. `abiClean := by t_kernel_rfl`,
4. `noBareRelLabelProg := by t_kernel_rfl`,
5. `@[expose, native_realization] public noncomputable def <U>Real := realizeLinked ...`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Native

/-- Compile `unit : QbeUnit`, emit a checked x86-64 `CodeImage`, verify ABI & reloc cleanliness,
and register `@[native_realization]` `<unit>Real : Realization byteSem unit`. -/
syntax (name := qbeRealizeCmd)
  "qbe_realize " ident " exports " "[" str,* "]" (" (" &"chunkSize" " := " num ")")? : command

end LeanQbe.T.Amd64.Native

end

meta section

namespace LeanQbe.T.Amd64.Native

open Lean Elab Command
open scoped LeanQbe.T LeanQbe.T.Amd64.AsmV2.ImageCheck

private def unitBaseName (unitId : Ident) : String :=
  match unitId.getId.eraseMacroScopes with
  | .str _ s => s
  | n => n.toString

private def emitThm (isMod : Bool) (id : Ident) (ty : Term)
    (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let cmd ← if isMod then `(command| public theorem $id : $ty := by $tac)
    else `(command| theorem $id : $ty := by $tac)
  elabCommand cmd

elab_rules : command
  | `(qbe_realize $unitId exports [$gs,*] $[(chunkSize := $chunk?)]?) => do
    let base := unitBaseName unitId
    let certId := mkIdentFrom unitId (.mkSimple s!"{base}Cert")
    let imgId := mkIdentFrom unitId (.mkSimple s!"{base}Img")
    let abiId := mkIdentFrom unitId (.mkSimple s!"{base}_abiClean")
    let relId := mkIdentFrom unitId (.mkSimple s!"{base}_noBareRelLabel")
    let realId := mkIdentFrom unitId (.mkSimple s!"{base}Real")
    let imgHostOfId := mkIdentFrom unitId (imgId.getId ++ `hostOf)
    let imgCheckId := mkIdentFrom unitId (imgId.getId ++ `check)
    let imgValidId := mkIdentFrom unitId (imgId.getId ++ `valid)
    let imgLoadedId := mkIdentFrom unitId (imgId.getId ++ `loaded)
    let cs : TSyntax `num := chunk?.getD (Syntax.mkNumLit "1")
    let isMod := (← getEnv).header.isModule
    elabCommand <| ← `(command|
      open scoped LeanQbe.T in
      linked_seg_cert! $certId
        LeanQbe.T.Amd64.x64Target LeanQbe.T.Amd64.x64Layout
        LeanQbe.T.Amd64.x64LegalTarget LeanQbe.T.Amd64.x64LabelClean
        (LeanQbe.T.Native.QbeUnit.mod $unitId) (hints := live) (chunkSize := $cs))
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
    let realCmd ← if isMod then
      `(command| @[expose, native_realization] public noncomputable def $realId : $realTy :=
        $realVal)
    else
      `(command| @[native_realization] noncomputable def $realId : $realTy := $realVal)
    elabCommand realCmd

end LeanQbe.T.Amd64.Native

end
