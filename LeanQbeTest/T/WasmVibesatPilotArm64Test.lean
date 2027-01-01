/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.Examples.Vibesat.Src.Full
import LeanQbe.T.Examples.Kissat.Src.InlPolicy
import LeanQbe.T.CompileGuard
import LeanQbe.T.Driver
import LeanQbe.T.MainFlat
import LeanQbe.T.Spill
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
meta import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
meta import LeanQbe.T.Examples.Vibesat.Src.Search
meta import LeanQbe.T.Examples.Vibesat.Src.Full
meta import LeanQbe.T.Examples.Kissat.Src.InlPolicy
meta import LeanQbe.T.CompileGuard
meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign

/-!
# AAPCS64 Arm64 Compilation & Stack-Bound Checks for Vibesat Pilot (`WasmVibesatPilotArm64Test`)

Kept strictly separate from `WasmVibesatPilotX64Test.lean` so `Kraken.X64` and
`Kraken.AArch64` stay isolated. Verifies:
1. `Driver.compileFns` and `compileModuleFlat` (`maxBound <= 2048`) on lowered `valid`
   and `hostile` Wasm modules (`topoSortFns` callees-first).
2. `Driver.compileFns` and `Driver.emitAsm` across all `23` `XorGaussWasm ++ Search`
   functions.
3. Full `CompileGuard.runModuleGuard` (`maxBound <= 2048`) across all `483` functions of
   closed `Full.vibesatAllModule` under `kissatInlPolicy` (`entryFn := vibesat_solve_bytes`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmVibesatPilotArm64Test

open Kraken.AArch64
open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Src

private def compileFlatModOk (ext : List (SigEntry × Nat)) (fns : List Fn) : Bool :=
  let ffs : List TFlatFn := fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let hints := ffs.map fun ff =>
    Spill.hints armIsa (midStageFlat armLegalTarget (earlyOptFlat ff)).toFn
  match compileModuleFlat armIsa armLegalTarget armIsa.frame.raBytes ext [] 0 ffs hints with
  | .ok (code, bounds) =>
    !code.isEmpty && bounds.length == fns.length &&
    bounds.all (fun (_, b) => b ≤ 2048)
  | .error _ => false

#guard match validLoweredRes with
  | .ok (_, qm) =>
    let sorted := Full.topoSortFns qm.fns
    (Driver.compileFns armIsa armLegalTarget sorted).isOk &&
    compileFlatModOk [] sorted
  | .error _ => false

#guard match hostileLoweredRes with
  | .ok (_, qm) =>
    let sorted := Full.topoSortFns qm.fns
    (Driver.compileFns armIsa armLegalTarget sorted).isOk &&
    compileFlatModOk [] sorted
  | .error _ => false

private meta def vibesatOwnFns : List Fn :=
  XorGaussWasm.fns ++ Search.fns

private meta def armGuardDirSize : armIsa.Directive → Nat
  | .instr _ => 4
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word bytes _ => bytes
  | .align _ _ => 0
  | .nop _ => 4
  | .nops bytes => bytes

#eval show IO Unit from do
  match Driver.compileFns armIsa armLegalTarget vibesatOwnFns with
  | .error e => throw <| IO.userError s!"Driver.compileFns failed: {e}"
  | .ok ds =>
    let s := Driver.emitAsm toAsm vibesatOwnFns ds
    if ds.isEmpty || !s.contains "vibesat_xorgauss_wasm:" ||
        !s.contains "vibesat_xorgauss_wasm_fuel:" ||
        !s.contains "vibesat_solve_bytes_wasm:" ||
        !s.contains "vibesat_solve_bytes:" then
      throw <| IO.userError "emitAsm missing expected Vibesat entry symbols"
  CompileGuard.runModuleGuard
    armIsa
    armLegalTarget
    armGuardDirSize
    Full.vibesatAllModule
    LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy
    { label := "VibesatPilot-arm64"
      maxBound := 2048
      entryFn? := some "vibesat_solve_bytes" }

end LeanQbeTest.T.WasmVibesatPilotArm64Test
