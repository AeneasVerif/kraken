/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import LeanQbe.T.Driver
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.PrintAsm0
meta import LeanQbe.T.Wasm.Decode
meta import LeanQbe.T.Examples.Arisca.WasmPilot.GuestBytes
meta import LeanQbe.T.Examples.Arisca.WasmPilot.Module

/-!
# SysV x86-64 Dual-Arch Compilation `#guard`s for Wasm-ARiSCA Pilot (`WasmAriscaPilotX64Test`)

Kept strictly separate from `WasmAriscaPilotArm64Test.lean` so `Kraken.X64` and
`Kraken.AArch64` stay isolated. Verifies that `Driver.compileFns` and `compileModuleFlat` succeed
(`.isOk`) on `validGuestWasmBytes`, `hostileGuestWasmBytes`, and `hostAriscaMod` (`47` fns).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.WasmAriscaPilotX64Test

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.WasmPilot

meta def compileFlatModOk (ext : List (SigEntry × Nat)) (fs : List Fn) : Bool :=
  let ffs := fs.map Driver.toFlatFn
  let hints := ffs.map fun ff =>
    Spill.hints x64Isa (midStageFlat x64LegalTarget (earlyOptFlat ff)).toFn
  match compileModuleFlat x64Isa x64LegalTarget x64Isa.frame.raBytes ext [] 0 ffs hints with
  | .ok _ => true
  | .error _ => false

#guard
  match decodeAndLowerWasm validGuestWasmBytes with
  | .ok (_, qm) =>
    (Driver.compileFns x64Isa x64LegalTarget qm.fns).isOk &&
    compileFlatModOk [] qm.fns
  | .error _ => false

#guard
  match decodeAndLowerWasm hostileGuestWasmBytes with
  | .ok (_, qm) =>
    (Driver.compileFns x64Isa x64LegalTarget qm.fns).isOk &&
    compileFlatModOk [] qm.fns
  | .error _ => false

#guard
  match Driver.compileFns x64Isa x64LegalTarget hostAriscaMod.fns with
  | .ok ds =>
    let s := Driver.emitAsm printAsm0 hostAriscaMod.fns ds
    s.contains "arisca_solve_and_check_aig:" &&
    s.contains "arisca_solve_and_check_bytes:" &&
    s.contains "arisca_check_aig:" &&
    compileFlatModOk [(wasmGuestExtern.sig, 2048)] hostAriscaMod.fns
  | .error _ => false

end LeanQbeTest.T.WasmAriscaPilotX64Test
