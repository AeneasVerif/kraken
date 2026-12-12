/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.Driver
meta import LeanQbe.T.TopoSort
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Wasm.Pipeline
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import LeanQbeTest.T.WasmAriscaFullCompileGuardCommon

/-!
# AAPCS64 Arm64 Compilation `#guard`s for Track-1B Full Wasm-ARiSCA

Kept strictly separate from `WasmAriscaFullCompileGuardX64.lean` (`Kraken.AArch64` isolation).
Verifies `hostAriscaFullMod` (`47/47` fns) via `Driver.compileFns` + `compileModuleFlat` on AAPCS64
Arm64, plus cached `arisca_certgen_cpp.wasm` lowering/acyclicity and optional `ARISCA_REQUIRE_770`
guest codegen.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaFullCompileGuardArm64

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbeTest.T.WasmAriscaFullCompileGuardCommon

meta def compileFlatModOk (ext : List (SigEntry × Nat)) (fs : List Fn) : Bool :=
  let ffs := fs.map Driver.toFlatFn
  let hints := ffs.map fun ff =>
    Spill.hints armIsa (midStageFlat armLegalTarget (earlyOptFlat ff)).toFn
  (compileModuleFlat armIsa armLegalTarget armIsa.frame.raBytes ext [] 0 ffs hints).isOk

#guard
  match Driver.compileFns armIsa armLegalTarget hostAriscaFullMod.fns with
  | .ok ds =>
    !ds.isEmpty && hostAriscaShapeOk &&
      compileFlatModOk [(wasmGuestExtern.sig, 32768)] hostAriscaFullMod.fns
  | .error _ => false

#eval show IO Unit from do
  if let some bs ← verifyCachedAriscaGuest "WasmAriscaFullCompileGuardArm64" then
    let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
    let .ok (_, mod) := decodeNormalizeAndLowerWasm cfg bs | unreachable!
    let .ok topoFns := topoSortFns mod.fns | unreachable!
    let okCnt := topoFns.foldl (fun n f =>
      if (Driver.compileFns armIsa armLegalTarget [f]).isOk then n + 1 else n) 0
    if okCnt != topoFns.length then
      throw <| IO.userError s!"arm64 guest codegen {okCnt}/{topoFns.length}"

end LeanQbeTest.T.WasmAriscaFullCompileGuardArm64
