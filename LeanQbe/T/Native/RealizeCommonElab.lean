module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import LeanQbe.T.MainCertSegElab
public meta import LeanQbe.T.MainHints
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.Native.Portable
public meta import LeanQbe.T.FlatLemmas

/-!
# Shared `qbe_realize` Command Elaboration Helpers (`LeanQbe.T.Native.RealizeCommonElab`)

Arch-free command elaborator infrastructure powering `LeanQbe.T.Amd64.Native.RealizeElab` and
`LeanQbe.T.Arm64.Native.RealizeElab`: derives certificate/image/theorem/realization names from
`unitId` (with optional `(name := pfx)` override), runs `linked_seg_cert! ... (hints := live)`,
runs the target image checker, proves ABI cleanliness & reloc/literal cleanliness, and registers
`@[native_realization]` `<base>Real`.
-/

set_option autoImplicit false

public section

meta section

namespace LeanQbe.T.Native.RealizeCommonElab

open Lean Elab Command
open scoped LeanQbe.T

/-- Default base identifier prefix derived from `unitId` when `(name := ...)` is omitted. -/
def unitBaseName (unitId : Ident) : String :=
  match unitId.getId.eraseMacroScopes with
  | .str _ s => s
  | n => n.toString

/-- Emit a public (inside `module`) or private-header theorem proved by `tac`. -/
def emitThm (isMod : Bool) (id : Ident) (ty : Term)
    (tac : TSyntax `Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let cmd ← if isMod then `(command| public theorem $id : $ty := by $tac)
    else `(command| theorem $id : $ty := by $tac)
  elabCommand cmd

/-- Emit `@[expose, native_realization] public noncomputable def <realId> : <realTy> := <realVal>`
(or non-`public` outside `module` files). -/
def emitRealDef (isMod : Bool) (realId : Ident) (realTy realVal : Term) :
    CommandElabM Unit := do
  let realCmd ← if isMod then
    `(command| @[expose, native_realization] public noncomputable def $realId : $realTy :=
      $realVal)
  else
    `(command| @[native_realization] noncomputable def $realId : $realTy := $realVal)
  elabCommand realCmd

/-- Target-specific configuration supplied by each architecture's `RealizeElab`. -/
structure RealizeBackend where
  targ : Ident
  layout : Ident
  legalTarget : Ident
  labelClean : Ident
  relSuffix : String
  emitImageAndReal : Bool → Ident → Ident → Ident → Ident → Ident → Ident →
    TSyntaxArray `str → CommandElabM Unit

/-- Shared `qbe_realize` elaboration driver: compiles `unitId.mod` via
`linked_seg_cert! ... (hints := live)`, invokes `B.emitImageAndReal`, and registers `<base>Real`.
-/
def elabQbeRealize (B : RealizeBackend) (unitId : Ident) (gs : TSyntaxArray `str)
    (name? : Option Ident) (chunk? : Option (TSyntax `num)) : CommandElabM Unit := do
  let base := match name? with
    | some nid => nid.getId.eraseMacroScopes.toString
    | none => unitBaseName unitId
  let certId := mkIdentFrom unitId (.mkSimple s!"{base}Cert")
  let imgId := mkIdentFrom unitId (.mkSimple s!"{base}Img")
  let abiId := mkIdentFrom unitId (.mkSimple s!"{base}_abiClean")
  let relId := mkIdentFrom unitId (.mkSimple s!"{base}_{B.relSuffix}")
  let realId := mkIdentFrom unitId (.mkSimple s!"{base}Real")
  let cs : TSyntax `num := chunk?.getD (Syntax.mkNumLit "1")
  let isMod := (← getEnv).header.isModule
  let tId := B.targ
  let lId := B.layout
  let ltId := B.legalTarget
  let clId := B.labelClean
  let hintsKey := mkIdent `hints
  let liveId := mkIdent `live
  let csKey := mkIdent `chunkSize
  elabCommand <| ← `(command|
    open scoped LeanQbe.T in
    linked_seg_cert! $certId $tId $lId $ltId $clId
      (LeanQbe.T.Native.QbeUnit.mod $unitId) ($hintsKey := $liveId) ($csKey := $cs))
  B.emitImageAndReal isMod unitId certId imgId abiId relId realId gs

end LeanQbe.T.Native.RealizeCommonElab
