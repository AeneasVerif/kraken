/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.Driver
meta import LeanQbe.T.TopoSort
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Wasm.Pipeline
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import LeanQbeTest.T.WasmAriscaFullCompileGuardCommon

/-!
# SysV x86-64 Compilation `#guard`s for Track-1B Full Wasm-ARiSCA

Kept strictly separate from `WasmAriscaFullCompileGuardArm64.lean` (`Kraken.X64` isolation).
Verifies `hostAriscaFullMod` (`47/47` fns) via `Driver.compileFns` + `compileModuleFlat` on SysV
x86-64, plus cached `arisca_certgen_cpp.wasm` lowering/acyclicity and optional `ARISCA_REQUIRE_770`
guest codegen.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaFullCompileGuardX64

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbeTest.T.WasmAriscaFullCompileGuardCommon

meta def compileFlatModOk (ext : List (SigEntry × Nat)) (fs : List Fn) : Bool :=
  let ffs := fs.map Driver.toFlatFn
  let hints := ffs.map fun ff =>
    Spill.hints x64Isa (midStageFlat x64LegalTarget (earlyOptFlat ff)).toFn
  (compileModuleFlat x64Isa x64LegalTarget x64Isa.frame.raBytes ext [] 0 ffs hints).isOk

#guard
  match Driver.compileFns x64Isa x64LegalTarget hostAriscaFullMod.fns with
  | .ok ds =>
    !ds.isEmpty && hostAriscaShapeOk &&
      compileFlatModOk [(wasmGuestExtern.sig, 32768)] hostAriscaFullMod.fns
  | .error _ => false

#eval show IO Unit from do
  if let some bs ← verifyCachedAriscaGuest "WasmAriscaFullCompileGuardX64" then
    let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
    let .ok (_, mod) := decodeNormalizeAndLowerWasm cfg bs | unreachable!
    let .ok topoFns := topoSortFns mod.fns | unreachable!
    let okCnt := topoFns.foldl (fun n f =>
      if (Driver.compileFns x64Isa x64LegalTarget [f]).isOk then n + 1 else n) 0
    if okCnt != topoFns.length then
      throw <| IO.userError s!"x64 guest codegen {okCnt}/{topoFns.length}"

end LeanQbeTest.T.WasmAriscaFullCompileGuardX64
