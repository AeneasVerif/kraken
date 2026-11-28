/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Wasm.Decode
meta import LeanQbe.T.Examples.Arisca.WasmPilot.GuestBytes
meta import LeanQbe.T.Examples.Arisca.WasmPilot.Module

/-!
# AAPCS64 Arm64 Dual-Arch Compilation `#guard`s for Wasm-ARiSCA Pilot (`WasmAriscaPilotArm64Test`)

Kept strictly separate from `WasmAriscaPilotX64Test.lean` so `Kraken.X64` and
`Kraken.AArch64` stay isolated. Verifies that `Driver.compileFns` and `compileModuleFlat` succeed
(`.isOk`) on `validGuestWasmBytes`, `hostileGuestWasmBytes`, and `hostAriscaMod` (`47` fns).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaPilotArm64Test

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64 LeanQbe.T.Examples.Arisca.WasmPilot

meta def compileFlatModOk (ext : List (SigEntry × Nat)) (fs : List Fn) : Bool :=
  let ffs := fs.map Driver.toFlatFn
  let hints := ffs.map fun ff =>
    Spill.hints armIsa (midStageFlat armLegalTarget (earlyOptFlat ff)).toFn
  match compileModuleFlat armIsa armLegalTarget armIsa.frame.raBytes ext [] 0 ffs hints with
  | .ok _ => true
  | .error _ => false

#guard
  match decodeAndLowerWasm validGuestWasmBytes with
  | .ok (_, qm) =>
    (Driver.compileFns armIsa armLegalTarget qm.fns).isOk &&
    compileFlatModOk [] qm.fns
  | .error _ => false

#guard
  match decodeAndLowerWasm hostileGuestWasmBytes with
  | .ok (_, qm) =>
    (Driver.compileFns armIsa armLegalTarget qm.fns).isOk &&
    compileFlatModOk [] qm.fns
  | .error _ => false

#guard
  match Driver.compileFns armIsa armLegalTarget hostAriscaMod.fns with
  | .ok ds =>
    let s := Driver.emitAsm toAsm hostAriscaMod.fns ds
    s.contains "arisca_solve_and_check_aig:" &&
    s.contains "arisca_solve_and_check_bytes:" &&
    s.contains "arisca_check_aig:" &&
    compileFlatModOk [(wasmGuestExtern.sig, 2048)] hostAriscaMod.fns
  | .error _ => false

end LeanQbeTest.T.WasmAriscaPilotArm64Test
