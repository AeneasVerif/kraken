/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.InterpCodec
public meta import Lean
public meta import LeanQbe.T.AsmV2.ImageCheckElabCore
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Wasm.Lower
public meta import LeanQbe.T.Examples.Arisca.Build.GuestWm
public meta import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-!
# Sharded `InterpRealization` Elaboration (`AriscaWasmInterp.Elab`)

Computes `ByteChunk` literals and combined `flatNat` in safe compiled Lean (`0` `unsafe`, `0`
`evalExpr`) and emits them via `mkRawNatLit` as `noncomputable` kernel constants (avoiding decimal
source bloat and C codegen), while every `encodeFnSliceChunk` equality theorem remains 100%
kernel-checked via `t_kernel_rfl` at each shard.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

meta section

open Lean Meta Elab Command
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Native LeanQbe.T.AsmV2.ImageCheckElabCore
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

private def addNoncompByteChunk (declNm : Name) (bc : ByteChunk) : CoreM Unit := do
  let valE := mkApp2 (mkConst ``ByteChunk.mk) (lit bc.len) (lit bc.val)
  addDef declNm (mkConst ``ByteChunk) valE false

private def readChunkDecl (declNm : Name) : MetaM ByteChunk := do
  let env ← getEnv
  let some ci := env.find? declNm
    | throwError "arisca_combine_chunks: unknown constant `{declNm}`"
  let some val := ci.value?
    | throwError "arisca_combine_chunks: constant `{declNm}` has no value"
  let e := val.consumeMData
  if e.isAppOfArity ``ByteChunk.mk 2 then
    match (e.getArg! 0).consumeMData, (e.getArg! 1).consumeMData with
    | .lit (.natVal l), .lit (.natVal v) => return ⟨l, v⟩
    | lE, vE => return ⟨← natOf "arisca_combine_chunks" "chunk len" lE,
      ← natOf "arisca_combine_chunks" "chunk val" vE⟩
  let lE := mkApp (mkConst ``ByteChunk.len) (mkConst declNm)
  let vE := mkApp (mkConst ``ByteChunk.val) (mkConst declNm)
  return ⟨← natOf "arisca_combine_chunks" "chunk len" lE,
    ← natOf "arisca_combine_chunks" "chunk val" vE⟩

/-- Emit `noncomputable def <id> : ByteChunk` matching `encodeFnSliceChunk` of `guestWm` slices. -/
syntax (name := ariscaGuestChunkCmd)
  "arisca_guest_chunk " ident " := " sepBy(num, ",") : command

@[command_elab ariscaGuestChunkCmd]
def elabAriscaGuestChunk : CommandElab
  | `(arisca_guest_chunk $id:ident := $[$ns:num],*) => do
      let idxs := ns.toList.map (·.getNat)
      let slice : List Fn := (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm)
      let bc := encodeFnSliceChunk slice
      let fullNm := (← getCurrNamespace) ++ id.getId
      liftCoreM <| addNoncompByteChunk fullNm bc
  | _ => throwUnsupportedSyntax

/-- Emit `noncomputable def <id> : ByteChunk` matching `encodeFnSliceChunk` of a host slice. -/
syntax (name := ariscaHostChunkCmd)
  "arisca_host_chunk " ident " := " num "," num : command

@[command_elab ariscaHostChunkCmd]
def elabAriscaHostChunk : CommandElab
  | `(arisca_host_chunk $id:ident := $offStx:num, $cntStx:num) => do
      let off := offStx.getNat
      let cnt := cntStx.getNat
      let fns : List Fn := baNativeHostMod.fns
      let slice : List Fn := if cnt == 0 then fns.drop off else (fns.drop off).take cnt
      let bc := encodeFnSliceChunk slice
      let fullNm := (← getCurrNamespace) ++ id.getId
      liftCoreM <| addNoncompByteChunk fullNm bc
  | _ => throwUnsupportedSyntax

/-- Emit `noncomputable def <id> : Nat` combining existing `ByteChunk` shard constants. -/
syntax (name := ariscaCombineChunksCmd)
  "arisca_combine_chunks " ident num " := " sepBy(ident, ",") : command

@[command_elab ariscaCombineChunksCmd]
def elabAriscaCombineChunks : CommandElab
  | `(arisca_combine_chunks $id:ident $totStx:num := $[$cs:ident],*) => do
      let tot := totStx.getNat
      let chunks ← liftTermElabM do
        let mut out : List ByteChunk := []
        for c in cs do
          let cNm ← Lean.resolveGlobalConstNoOverload c
          out := out.concat (← readChunkDecl cNm)
        pure out
      let combined := combineFnSliceChunks tot chunks
      let fullNm := (← getCurrNamespace) ++ id.getId
      liftCoreM <| addDef fullNm (mkConst ``Nat) (lit combined) false
  | _ => throwUnsupportedSyntax

end

end LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab
