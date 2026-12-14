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
source bloat and C codegen), while every `encodeFnSliceChunk` and `filterMap`-slice equality
theorem remains 100% kernel-checked via `t_kernel_rfl` and direct `fm_map_cons_aux` proof terms.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Native.AriscaWasmInterp.Elab

universe u v w

/-- One step of `(idxs.filterMap f).map g = slice` without expanding `g` (internal shard helper). -/
public theorem fm_map_cons_aux {α : Type u} {β : Type v} {γ : Type w}
    (f : γ → Option α) (g : α → β)
    (i : γ) (is : List γ) (x : α) (xs : List β)
    (hx : f i = some x)
    (hrest : (is.filterMap f).map g = xs) :
    ((i :: is).filterMap f).map g = g x :: xs := by
  simp only [List.filterMap_cons, hx, List.map_cons, hrest]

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

private def findGuestWfConst (env : Environment) (i : Nat) : Option Name := Id.run do
  let base := `LeanQbe.T.Examples.Arisca.Build
  for s in [:9] do
    let nm := Name.mkStr (Name.mkStr base s!"GuestWmWasmS0{s}") s!"wf_{i}"
    if env.contains nm then
      return some nm
  return none

private def buildGuestFnsPf (fE gE : Lean.Expr) :
    List (Nat × Lean.Expr) → Lean.Expr × Lean.Expr × Lean.Expr
  | [] =>
    let natTy := mkConst ``Nat
    let fnTy := mkConst ``Fn
    let listFnTy := mkApp (mkConst ``List [.succ .zero]) fnTy
    let listFnNil := mkApp (mkConst ``List.nil [.succ .zero]) fnTy
    (mkListNil natTy, listFnNil,
      mkApp2 (mkConst ``Eq.refl [.succ (.succ .zero)]) listFnTy listFnNil)
  | (i, wfE) :: rest =>
    let (isE, xsE, hrest) := buildGuestFnsPf fE gE rest
    let natTy := mkConst ``Nat
    let wfuncTy := mkConst ``WFunc
    let fnTy := mkConst ``Fn
    let optWFuncTy := mkOptionTy wfuncTy
    let iE := lit i
    let hx := mkEqRefl optWFuncTy (mkSomeExpr wfuncTy wfE)
    let pf := mkAppN (mkConst ``fm_map_cons_aux [.zero, .succ .zero, .zero])
      #[wfuncTy, fnTy, natTy, fE, gE, iE, isE, wfE, xsE, hx, hrest]
    (mkListCons natTy iE isE,
      mkApp3 (mkConst ``List.cons [.succ .zero]) fnTy (mkApp gE wfE) xsE,
      pf)

/-- Emit `stem.{idxs, slice, chunk, fns_eq}` for a guest Wasm function slice with
`noncomputable` `slice`/`chunk` (0 compiled IR) and direct kernel-checked `fm_map_cons_aux` proof.
The caller proves `stem.chunk_eq : encodeFnSliceChunk stem.slice = stem.chunk := by t_kernel_rfl`
as a top-level theorem so Lean's `Elab.async` checks chunks in parallel. -/
syntax (name := ariscaGuestSliceCmd)
  "arisca_guest_slice " ident " := " sepBy(num, ",") : command

@[command_elab ariscaGuestSliceCmd]
def elabAriscaGuestSlice : CommandElab
  | `(arisca_guest_slice $stem:ident := $[$ns:num],*) => do
      let idxs := ns.toList.map (·.getNat)
      let stemNm := (← getCurrNamespace) ++ stem.getId
      let idxsNm := stemNm ++ `idxs
      let sliceNm := stemNm ++ `slice
      let chunkNm := stemNm ++ `chunk
      let (fE, wfPairs) ← liftTermElabM do
        let env ← getEnv
        let guestWmFuncsE := mkApp (mkConst ``WModule.funcs) (mkConst ``guestWm)
        let fE ← withLocalDeclD `i (mkConst ``Nat) fun iVar => do
          let body ← mkAppM ``GetElem?.getElem? #[guestWmFuncsE, iVar]
          mkLambdaFVars #[iVar] body
        let pairs ← idxs.mapM fun i => do
          let some wfNm := findGuestWfConst env i
            | throwError "arisca_guest_slice: missing GuestWmWasmS0*.wf_{i}"
          pure (i, mkConst wfNm)
        pure (fE, pairs)
      let gE := mkApp (mkConst ``lowerFn) (mkConst ``guestWm)
      let (idxsValE, sliceValE, fnsPf) := buildGuestFnsPf fE gE wfPairs
      let slice : List Fn := (idxs.filterMap (fun i => guestWm.funcs[i]?)).map (lowerFn guestWm)
      let bc := encodeFnSliceChunk slice
      let natTy := mkConst ``Nat
      let wfuncTy := mkConst ``WFunc
      let fnTy := mkConst ``Fn
      let listFnTy := mkApp (mkConst ``List [.succ .zero]) fnTy
      liftCoreM do
        addDef idxsNm (mkListTy natTy) idxsValE true
        addDef sliceNm listFnTy sliceValE false
        addNoncompByteChunk chunkNm bc
        let fnsLhs := mkApp4 (mkConst ``List.map [.zero, .succ .zero]) wfuncTy fnTy gE
          (mkApp4 (mkConst ``List.filterMap [.zero, .zero]) natTy wfuncTy fE (mkConst idxsNm))
        let fnsEqTy := mkApp3 (mkConst ``Eq [.succ (.succ .zero)]) listFnTy fnsLhs
          (mkConst sliceNm)
        addDecl (.thmDecl {
          name := stemNm ++ `fns_eq
          levelParams := []
          type := fnsEqTy
          value := fnsPf
        })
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
