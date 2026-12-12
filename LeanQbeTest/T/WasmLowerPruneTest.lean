module

import LeanQbe.T.Wasm.Safety
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainFlat
import LeanQbe.T.Driver
import LeanQbeTest.T.WasmCertKit
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Wasm.Safety
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Module
meta import LeanQbeTest.T.WasmCertKit

/-!
# WebAssembly Lowering Written-Local Phi-Pruning Test & Preservation Certificate

Verifies local-variable phi-blowup pruning in `LeanQbe.T.Wasm.Lower`:
1. A 20-local guest function (`fnPruneLoop`) whose nested `block`/`loop`/`if_` only writes `2`
   locals (`2` and `19`, while reading unmodified outer locals `0`, `5`, `12`) lowers to `.group`
   join/header signatures of length `1 + 2 = 3` (`fuel + 2 modified locals`), never `1 + 20 = 21`,
   with return join `jRet` signature length `1 + 1 = 2`.
2. A 20-local mixed `.i32`/`.i64` guest function (`fnPruneBrTable`) exercises `br_table` across
   nested labels with distinct `modMask` sets (`[]`, `{5}`, `{1, 2, 19}`).
3. Dual-architecture (`LegalTarget.x64` and `LegalTarget.aarch64`) `compileModuleFlat`,
   `wasmCheckCompile`, and `wasmCheckBudgetRecCompile` succeed, and full `ModuleOk`, `ModuleSccOk`,
   and `wasm_preserves_host_mem` proofs hold under `<= std3` axioms (`0` `sorry`).

This module imports neither `Kraken.X64` nor `Kraken.AArch64`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.WasmLowerPruneTest

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.LinkScc

/-! ## 1. 20-Local Wasm Guest Functions With Sparse Written Locals -/

/-- 20-local function (`params := [.i32, .i32]`, `18` locals) where an outer `local_set 5` precedes
a nested `block`/`loop`/`if_` that reads outer locals (`0`, `5`, `12`) and writes only `2` locals
(`2` and `19`). -/
def fnPruneLoop : WFunc :=
  { name := "prune_loop"
    typeIdx := 0
    locals := List.replicate 18 .i32
    body :=
      [ .local_get 0
      , .local_get 1
      , .binop .i32 .add
      , .local_set 5
      , .block .empty
          [ .loop .empty
              [ .local_get 2
              , .local_get 0
              , .relop .i32 .ge_u
              , .br_if 1
              , .local_get 2
              , .i32_const 1#32
              , .binop .i32 .and
              , .if_ .empty
                  [ .local_get 19
                  , .local_get 5
                  , .binop .i32 .add
                  , .local_set 19
                  ]
                  [ .local_get 19
                  , .local_get 12
                  , .binop .i32 .xor
                  , .local_set 19
                  ]
              , .local_get 2
              , .i32_const 1#32
              , .binop .i32 .add
              , .local_set 2
              , .br 0
              ]
          ]
      , .local_get 19
      , .local_get 5
      , .binop .i32 .add
      ] }

/-- 20-local mixed-width function exercising `br_table` across `3` nested blocks writing `0`, `1`
(`{5}`), and `3` (`{1, 2, 19}` including `.i64` local `1`) locals respectively. -/
def fnPruneBrTable : WFunc :=
  { name := "prune_br_table"
    typeIdx := 1
    locals := List.replicate 18 .i32
    body :=
      [ .block .empty
          [ .block .empty
              [ .block .empty
                  [ .local_get 0
                  , .br_table [0, 1] 2
                  ]
              , .i32_const 7#32
              , .local_set 5
              ]
          , .local_get 1
          , .i64_const 1#64
          , .binop .i64 .add
          , .local_set 1
          , .i32_const 9#32
          , .local_set 2
          , .i32_const 11#32
          , .local_set 19
          ]
      , .local_get 19
      , .local_get 5
      , .binop .i32 .add
      , .local_get 2
      , .binop .i32 .add
      , .local_get 1
      , .wrap_i64
      , .binop .i32 .add
      ] }

/-- Test module pairing `fnPruneLoop` and `fnPruneBrTable` (`20` locals each). -/
def pruneMod : WModule :=
  { types :=
      [ { params := [.i32, .i32], results := [.i32] }
      , { params := [.i32, .i64], results := [.i32] } ]
    funcs := [fnPruneLoop, fnPruneBrTable]
    memory := none
    globals := [] }

/-- Lowered `LeanQbe.T.Module` produced by `lowerModule pruneMod`. -/
def pruneQbe : Module := lowerModule pruneMod

/-! ## 2. Structural `.group` Signature Pruning Assertions (`#guard`) -/

mutual
/-- Collect every `.group` block-signature list inside a `TFlat`. -/
def collectGroupSigs {rs : List Ty} : TFlat rs → List (List (List Ty))
  | .let_ _ k => collectGroupSigs k
  | .load _ _ k => collectGroupSigs k
  | .store _ _ k => collectGroupSigs k
  | .call _ _ _ k _ => collectGroupSigs k
  | .jnz _ t e => collectGroupSigs t ++ collectGroupSigs e
  | .jump _ _ => []
  | .ret _ => []
  | .exit _ _ => []
  | .hlt => []
  | @TFlat.group _ sig bodies k =>
    sig :: (collectBlocksGroupSigs bodies ++ collectGroupSigs k)
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => collectGroupSigs k
  | .stackalloc _ _ _ body k => collectGroupSigs body ++ collectGroupSigs k

/-- Collect `.group` signatures across `TBlocks`. -/
def collectBlocksGroupSigs {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List (List (List Ty))
  | _, .nil => []
  | _, .cons b bs => collectGroupSigs b ++ collectBlocksGroupSigs bs
end

private def loopFnGroupSigLens : List (List Nat) :=
  let ff := Driver.toFlatFn (lowerFn pruneMod fnPruneLoop)
  (collectGroupSigs ff.body).map (·.map List.length)

private def brTableFnGroupSigLens : List (List Nat) :=
  let ff := Driver.toFlatFn (lowerFn pruneMod fnPruneBrTable)
  (collectGroupSigs ff.body).map (·.map List.length)

-- `fnPruneLoop` has `20` locals; outer block & loop emit `1 + 2 = 3`, `if_` gives `1 + 1 = 2`,
-- and return `jRet` emits `1 + 1 = 2`. Zero `.group` signatures have length `1 + 20 = 21`.
#guard loopFnGroupSigLens == [[2], [3], [3], [3], [2]]
#guard loopFnGroupSigLens.all fun sig => sig.all (· ≤ 3)
#guard (loopFnGroupSigLens.filter (· == [3])).length == 3

-- `fnPruneBrTable` emits `jRet` (`2`), outer `block` (`5` = `1 + 4`, since `{1, 2, 5, 19}` are
-- written across the nested tree), middle `block` (`2` = `1 + 1`), inner `block` (`1` = `1 + 0`).
#guard brTableFnGroupSigLens == [[2], [5], [2], [1]]

private def isOfBoolCode {ins outs : List Ty} : OpCode ins outs → Nat
  | .ofBool _ => 1
  | _ => 0

mutual
/-- Count materialized `.ofBool` ops remaining in a lowered `TFlat` term. -/
def countOfBool {rs : List Ty} : TFlat rs → Nat
  | .let_ (.mk code _) k => isOfBoolCode code + countOfBool k
  | .load _ _ k => countOfBool k
  | .store _ _ k => countOfBool k
  | .call _ _ _ k _ => countOfBool k
  | .jnz _ t e => countOfBool t + countOfBool e
  | .jump _ _ => 0
  | .ret _ => 0
  | .exit _ _ => 0
  | .hlt => 0
  | .group bodies k => countBlocksOfBool bodies + countOfBool k
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countOfBool k
  | .stackalloc _ _ _ body k => countOfBool body + countOfBool k

/-- Count materialized `.ofBool` ops across `TBlocks`. -/
def countBlocksOfBool {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => countOfBool b + countBlocksOfBool bs
end

/-- Test function exercising `W1` comparison+branch/select fusion across `i32`/`i64` `.relop`
and `.eqz` paired with `.br_if`, `.if_`, and `.select`. -/
def fnCmpFuse : WFunc :=
  { name := "cmp_fuse"
    typeIdx := 1
    locals := []
    body :=
      [ .block .empty
          [ .local_get 1, .eqz .i64, .br_if 0
          , .local_get 0, .i32_const 7#32, .relop .i32 .ge_s, .br_if 0
          ]
      , .i64_const 10#64
      , .i64_const 20#64
      , .local_get 1, .i64_const 0#64, .relop .i64 .eq, .select
      , .eqz .i64
      , .if_ (.val .i32)
          [ .local_get 0
          , .local_get 0, .i32_const 1#32, .binop .i32 .add
          , .local_get 0, .i32_const 5#32, .relop .i32 .lt_u, .select
          ]
          [ .local_get 0
          , .local_get 0, .i32_const 2#32, .binop .i32 .add
          , .local_get 0, .eqz .i32, .select
          ]
      ] }

/-- Single-function module for `W1` comparison+branch/select fusion regression checks. -/
def cmpFuseMod : WModule :=
  { types := pruneMod.types, funcs := [fnCmpFuse], memory := none, globals := [] }

/-- Lowered `LeanQbe.T.Module` produced by `lowerModule cmpFuseMod`. -/
def cmpFuseQbe : Module := lowerModule cmpFuseMod

-- Every fused `[.relop/.eqz, .br_if/.if_/.select]` emits zero `.ofBool` instructions.
#guard countOfBool (Driver.toFlatFn (lowerFn pruneMod fnPruneLoop)).body == 0
#guard countOfBool (Driver.toFlatFn (lowerFn cmpFuseMod fnCmpFuse)).body == 0

mutual
/-- Count direct `i64` loads from `vmCtx` (`[vmCtx + 0]`, de Bruijn index `nv - 1` = `memBase`). -/
def countVmCtxBaseLoads {rs : List Ty} (nv : Nat) : TFlat rs → Nat
  | .let_ (ts := ts) _ k => countVmCtxBaseLoads (nv + ts.length) k
  | .load (.bits 64) (.var idx) k =>
    (if idx + 1 == nv then 1 else 0) + countVmCtxBaseLoads (nv + 1) k
  | .load _ _ k => countVmCtxBaseLoads (nv + 1) k
  | .store _ _ k => countVmCtxBaseLoads nv k
  | .call _ (bs := bs) _ k _ => countVmCtxBaseLoads (nv + bs.length) k
  | .jnz _ t e => countVmCtxBaseLoads nv t + countVmCtxBaseLoads nv e
  | .jump _ _ => 0
  | .ret _ => 0
  | .exit _ _ => 0
  | .hlt => 0
  | .group bodies k => countBlocksVmCtxBaseLoads nv bodies + countVmCtxBaseLoads nv k
  | .roAddr _ k | .fnAddr _ k => countVmCtxBaseLoads (nv + 1) k
  | .callTable _ bs _ _ k | .callInd _ bs _ k => countVmCtxBaseLoads (nv + bs.length) k
  | .stackalloc _ _ ts body k =>
    countVmCtxBaseLoads (nv + 1) body + countVmCtxBaseLoads (nv + ts.length) k

/-- Count direct `vmCtx` base loads across `TBlocks`. -/
def countBlocksVmCtxBaseLoads {rs : List Ty} (nv : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | ts :: _, .cons b bs =>
    countVmCtxBaseLoads (nv + ts.length) b + countBlocksVmCtxBaseLoads nv bs
end

/-- Test function exercising `V1` per-function `memBase` hoisting across multiple loads, stores,
`memory.grow`, `memory.fill`, and `memory.copy`. -/
def fnMemBaseHoist : WFunc :=
  { name := "membase_hoist"
    typeIdx := 0
    locals := []
    body :=
      [ .local_get 0, .load .i32 .w32 false { offset := 0 }
      , .local_get 0, .local_get 1, .store .i32 .w32 { offset := 4 }
      , .local_get 0, .load .i32 .w32 false { offset := 4 }
      , .binop .i32 .add
      , .local_get 0, .local_get 1, .store .i32 .w32 { offset := 8 }
      , .i32_const 0#32, .memory_grow, .drop
      , .i32_const 0#32, .i32_const 0xAA#32, .i32_const 4#32, .memory_fill
      , .i32_const 4#32, .i32_const 0#32, .i32_const 4#32, .memory_copy
      ] }

/-- Memory-enabled module verifying `V1` per-function `memBase` hoisting. -/
def memBaseHoistMod : WModule :=
  { types := pruneMod.types
    funcs := [fnMemBaseHoist]
    memory := some { initPages := 1, maxPages := some 4 }
    globals := [] }

/-- Lowered `LeanQbe.T.Module` produced by `lowerModule memBaseHoistMod`. -/
def memBaseHoistQbe : Module := lowerModule memBaseHoistMod

-- `hasMem = false` emits `0` `[vmCtx + 0]` loads; `hasMem = true` with 7 mem/bulk ops emits `1`.
#guard
  let ff := Driver.toFlatFn (lowerFn pruneMod fnPruneLoop)
  countVmCtxBaseLoads ff.as.length ff.body == 0
#guard
  let ff := Driver.toFlatFn (lowerFn memBaseHoistMod fnMemBaseHoist)
  countVmCtxBaseLoads ff.as.length ff.body == 1

/-! ## 3. Dual-Architecture `compileModuleFlat` & Full Driver `#guard`s -/

private meta def checkCompileModuleFlat (lt : LegalTarget) (qm : Module) : Bool :=
  let ffs := qm.fns.map Driver.toFlatFn
  let hints : List WasmCertKit.wasmTestIsa.Hints := ffs.map fun ff =>
    let mf := midStageFlat lt (earlyOptFlat ff)
    Spill.hints WasmCertKit.wasmTestIsa mf.toFn
  (compileModuleFlat WasmCertKit.wasmTestIsa lt WasmCertKit.wasmTestIsa.frame.raBytes
    [] [] 0 ffs hints).isOk

#guard checkCompileModuleFlat LegalTarget.x64 pruneQbe
#guard checkCompileModuleFlat LegalTarget.aarch64 pruneQbe
#guard WasmCertKit.wasmCheckCompile LegalTarget.x64 pruneQbe
#guard WasmCertKit.wasmCheckCompile LegalTarget.aarch64 pruneQbe
#guard WasmCertKit.wasmCheckBudgetRecCompile LegalTarget.x64 pruneQbe
#guard WasmCertKit.wasmCheckBudgetRecCompile LegalTarget.aarch64 pruneQbe

#guard checkCompileModuleFlat LegalTarget.x64 cmpFuseQbe
#guard checkCompileModuleFlat LegalTarget.aarch64 cmpFuseQbe
#guard WasmCertKit.wasmCheckCompile LegalTarget.x64 cmpFuseQbe
#guard WasmCertKit.wasmCheckCompile LegalTarget.aarch64 cmpFuseQbe

#guard checkCompileModuleFlat LegalTarget.x64 memBaseHoistQbe
#guard checkCompileModuleFlat LegalTarget.aarch64 memBaseHoistQbe
#guard WasmCertKit.wasmCheckCompile LegalTarget.x64 memBaseHoistQbe
#guard WasmCertKit.wasmCheckCompile LegalTarget.aarch64 memBaseHoistQbe

/-! ## 4. End-to-End Safety Proofs & Standard Axiom Audit (`<= std3`) -/

theorem pruneMod_valid : validateModule pruneMod = true := by decide

theorem pruneMod_acyclic : wasmAcyclic pruneMod = true := by decide

theorem pruneQbe_acyclic : pruneQbe.checkAcyclic = true :=
  lowerModule_checkAcyclic pruneMod_valid pruneMod_acyclic

theorem pruneQbe_wf : ∀ fn ∈ pruneQbe.fns, fn.Wf :=
  lowerModule_wf pruneMod

theorem pruneQbe_moduleOk : ModuleOk (WasmSandboxEnvAny pruneMod) pruneQbe :=
  lowerModule_moduleOk pruneMod_valid rfl pruneQbe_acyclic

theorem pruneQbe_moduleSccOk (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmSandboxLexEnv pruneMod) Γext false pruneQbe :=
  lowerModule_moduleSccOk pruneMod_valid rfl Γext

theorem pruneQbe_preserves_host (Γext : Env) {f : WFunc} (hf : f ∈ pruneMod.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((pruneMod.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv false vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((pruneMod.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmPost false vmCtx memBase memLen memCap fuel
      ((pruneMod.types[f.typeIdx]?).getD {}).results R ys mem' → Q ys mem') :
    Env.semScc pruneQbe Γext f.name
      (wasmAbiParams ((pruneMod.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((pruneMod.types[f.typeIdx]?).getD {}))
      (vmCtx, fuel, args) mem Q X :=
  wasm_preserves_host_mem pruneMod_valid rfl Γext hf vmCtx memBase memLen memCap fuel args
    hmem Q X hpost

theorem cmpFuseMod_valid : validateModule cmpFuseMod = true := by decide

theorem cmpFuseQbe_preserves_host (Γext : Env) {f : WFunc} (hf : f ∈ cmpFuseMod.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((cmpFuseMod.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv false vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((cmpFuseMod.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmPost false vmCtx memBase memLen memCap fuel
      ((cmpFuseMod.types[f.typeIdx]?).getD {}).results R ys mem' → Q ys mem') :
    Env.semScc cmpFuseQbe Γext f.name
      (wasmAbiParams ((cmpFuseMod.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((cmpFuseMod.types[f.typeIdx]?).getD {}))
      (vmCtx, fuel, args) mem Q X :=
  wasm_preserves_host_mem cmpFuseMod_valid rfl Γext hf vmCtx memBase memLen memCap fuel args
    hmem Q X hpost

theorem memBaseHoistMod_valid : validateModule memBaseHoistMod = true := by decide

theorem memBaseHoistQbe_preserves_host (Γext : Env) {f : WFunc} (hf : f ∈ memBaseHoistMod.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((memBaseHoistMod.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv true vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((memBaseHoistMod.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmPost true vmCtx memBase memLen memCap fuel
      ((memBaseHoistMod.types[f.typeIdx]?).getD {}).results R ys mem' → Q ys mem') :
    Env.semScc memBaseHoistQbe Γext f.name
      (wasmAbiParams ((memBaseHoistMod.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((memBaseHoistMod.types[f.typeIdx]?).getD {}))
      (vmCtx, fuel, args) mem Q X :=
  wasm_preserves_host_mem memBaseHoistMod_valid rfl Γext hf vmCtx memBase memLen memCap fuel args
    hmem Q X hpost

#assert_std3 pruneMod_valid
#assert_std3 pruneQbe_acyclic
#assert_std3 pruneQbe_wf
#assert_std3 pruneQbe_moduleOk
#assert_std3 pruneQbe_moduleSccOk
#assert_std3 pruneQbe_preserves_host
#assert_std3 cmpFuseMod_valid
#assert_std3 cmpFuseQbe_preserves_host
#assert_std3 memBaseHoistMod_valid
#assert_std3 memBaseHoistQbe_preserves_host

end LeanQbeTest.T.WasmLowerPruneTest

end
