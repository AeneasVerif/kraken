/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public meta import Lean
public meta import BvDecideQbe.InterpFast
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Examples.Kissat.Src.Full
public meta import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
public meta import LeanQbe.T.Examples.Bitblast.Src.Split
public meta import LeanQbe.T.Examples.Cec.Src.Module

/-!
# Sharded `InterpRealization` Elaboration for `cecUnit` (`BvDecideQbe.CecInterp.Elab`)

Computes per-shard `ByteChunk` literals (`encodeFnSliceChunk`) from computable
`(kissatModule.inlinePlan fullPlan).fns`, `bbCoreModule.fns`, and `cecCoreModule.fns`
(`0` `noncomputable`, `0` `unsafe`, `0` `evalExpr`) and emits them via `Lean.mkRawNatLit` as
`noncomputable` kernel constants, while each `Slice00..Slice12` kernel-checks
`encodeFnSliceChunk sliceXX = chunk` via `t_kernel_rfl`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.CecInterp.Elab

meta section

open Lean Meta Elab Command
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec.Src.Module

private def kissatSliceLens : Array Nat :=
  #[44, 51, 36, 44, 32, 40, 50, 35, 48, 38]

private def computableSlices : Array (List Fn) := Id.run do
  let mut rem := (kissatModule.inlinePlan fullPlan).fns
  let mut out : Array (List Fn) := Array.mkEmpty 13
  for cnt in kissatSliceLens do
    out := out.push (rem.take cnt)
    rem := rem.drop cnt
  out := out.push (bbCoreModule.fns.take 32)
  out := out.push (bbCoreModule.fns.drop 32)
  out := out.push cecCoreModule.fns
  return out

private def addNoncompDef (declNm : Name) (ty val : Lean.Expr) : CoreM Unit := do
  addDecl (.defnDecl {
    name := declNm
    levelParams := []
    type := ty
    value := val
    hints := .abbrev
    safety := .safe
  }) (forceExpose := true)
  modifyEnv (Lean.addNoncomputable · declNm)

private def readByteChunkConst (declNm : Name) : MetaM ByteChunk := do
  let env := (← getEnv).setExporting false
  let some ci := env.find? declNm
    | throwError "cec_combine_chunks: unknown constant `{declNm}`"
  let some val := ci.value?
    | throwError "cec_combine_chunks: constant `{declNm}` has no value"
  let e := val.consumeMData
  if e.isAppOfArity ``ByteChunk.mk 2 then
    match (e.getArg! 0).consumeMData.rawNatLit?, (e.getArg! 1).consumeMData.rawNatLit? with
    | some l, some v => return ⟨l, v⟩
    | _, _ => throwError "cec_combine_chunks: expected raw Nat literals in `{declNm}`"
  throwError "cec_combine_chunks: expected `ByteChunk.mk` in `{declNm}`"

/-- Emit `noncomputable def <id> : ByteChunk` for `encodeFnSliceChunk (computableSlices[idx]!)`. -/
syntax (name := cecSliceChunkCmd) "cec_slice_chunk " ident " := " num : command

@[command_elab cecSliceChunkCmd]
def elabCecSliceChunk : CommandElab
  | `(cec_slice_chunk $id:ident := $idxStx:num) => do
    let idx := idxStx.getNat
    let some slice := computableSlices[idx]?
      | throwError "cec_slice_chunk: slice index {idx} out of bounds ({computableSlices.size})"
    let bc := encodeFnSliceChunk slice
    let valE := mkApp2 (mkConst ``ByteChunk.mk) (mkRawNatLit bc.len) (mkRawNatLit bc.val)
    let fullNm := (← getCurrNamespace) ++ id.getId
    liftCoreM <| addNoncompDef fullNm (mkConst ``ByteChunk) valE
  | _ => throwUnsupportedSyntax

/-- Emit `noncomputable def <id> : Nat` combining existing `ByteChunk` shard constants. -/
syntax (name := cecCombineChunksCmd)
  "cec_combine_chunks " ident num " := " sepBy(ident, ",") : command

@[command_elab cecCombineChunksCmd]
def elabCecCombineChunks : CommandElab
  | `(cec_combine_chunks $id:ident $totStx:num := $[$cs:ident],*) => do
    let tot := totStx.getNat
    let chunks ← liftTermElabM do
      let mut out : List ByteChunk := []
      for c in cs do
        let cNm ← Lean.resolveGlobalConstNoOverload c
        out := out.concat (← readByteChunkConst cNm)
      pure out
    let combined := combineFnSliceChunks tot chunks
    let fullNm := (← getCurrNamespace) ++ id.getId
    liftCoreM <| addNoncompDef fullNm (mkConst ``Nat) (mkRawNatLit combined)
  | _ => throwUnsupportedSyntax

end

end BvDecideQbe.CecInterp.Elab
