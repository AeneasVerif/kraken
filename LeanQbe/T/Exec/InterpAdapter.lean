/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Exec.Core
public import LeanQbe.T.Exec.Abi

/-!
# Shared Execution Adapter for `InterpVM` (`LeanQbe.T.Exec.InterpAdapter`)

Wraps a compiled `FlatModule`, `InterpRealization U`, or pure `QbeUnit` into the shared
`CompiledProgram` interface (`ExecEngine.interpVM`) with structured pre-flight error checks
(`.unknownEntry`, `.badAbi`, `.arenaTooLarge`, `.badProbe`, `.outOfFuel`, `.runtimeError`),
`ioBarrierEq` timing brackets (`initNs` + `execNs`), and dynamic probe slice support.
-/

set_option autoImplicit false

namespace LeanQbe.T.Exec

open LeanQbe.T LeanQbe.T.Native

public section

private def validateProbeSlices (scratch : ScratchSpec) (reads : ExecProbeSlices) :
    Except ExecError Unit := do
  for (idx, off, len) in reads do
    match scratch[idx]? with
    | none => throw (.badProbe idx off len 0)
    | some cap =>
      if off + len > cap then
        throw (.badProbe idx off len cap)

private def interpPreflight (fm : FlatModule) (fn : String) (abi : NativeAbi)
    (inputs : Array ByteArray) (probes? : Option ExecProbeSlices) : Except ExecError Unit := do
  if fm.index[fn]?.isNone then
    throw (.unknownEntry fn)
  if !abi.wellFormed inputs.size then
    throw (.badAbi s!"ABI ill-formed for {fn} ({inputs.size} inputs)")
  if (lookupFnFast fm fn (nativeSig abi.args.toList) [i64]).isNone then
    throw (.badAbi s!"signature mismatch for {fn}")
  if !nativeArenaDomBA abi inputs || !arenaFits inputs abi.scratch then
    throw (.arenaTooLarge (arenaEnd inputs abi.scratch))
  if let some reads := probes? then
    validateProbeSlices abi.scratch reads

private def liftInterpBAResult (fn : String) (fuel initNs execNs : Nat)
    (fallbackReason? : Option String) : InterpBAResult → Except ExecError ExecOutcome
  | .ok rc outs =>
    .ok {
      rc
      outputs := outs
      telemetry := {
        engineUsed := .interpVM
        initNs
        execNs
        fallbackReason?
      }
    }
  | .outOfFuel => .error (.outOfFuel fuel)
  | .ub => .error (.runtimeError s!"InterpVM UB in {fn}")
  | .badAbi => .error (.badAbi s!"InterpVM rejected ABI for {fn}")

/-- Wrap an already-built `FlatModule` as a reusable `CompiledProgram` running on
`ExecEngine.interpVM`. -/
def _root_.LeanQbe.T.Native.FlatModule.toCompiledProgram (fm : FlatModule) (initNs : Nat := 0)
    (fallbackReason? : Option String := none) (fuel : Nat := 10_000_000) : CompiledProgram where
  engine := .interpVM
  initNs
  fallbackReason?
  exports := fm.fns.map (·.name)
  runRaw fn abi inputs probes? := do
    match interpPreflight fm fn abi inputs probes? with
    | .error e => return .error e
    | .ok () =>
      let ⟨inputsB, _⟩ ← ioBarrierEq inputs
      let t0 ← IO.monoNanosNow
      let res ← match probes? with
        | none => (·.1) <$> ioBarrierEq (interpFlatCallBA fm fn abi inputsB fuel)
        | some reads => (·.1) <$> ioBarrierEq (interpFlatProbeBA fm fn abi inputsB reads fuel)
      let t1 ← IO.monoNanosNow
      return liftInterpBAResult fn fuel initNs (t1 - t0) fallbackReason? res

/-- Wrap a certified `InterpRealization U` synchronously as a `CompiledProgram` (using pre-computed
`flatNat` decoding with `FlatModule.ofModule U.mod` as unreachable fallback). -/
def _root_.LeanQbe.T.Native.InterpRealization.toCompiledProgram {U : QbeUnit}
    (ir : InterpRealization U) (initNs : Nat := 0) (fallbackReason? : Option String := none)
    (fuel : Nat := 10_000_000) : CompiledProgram :=
  let fm := (decodeFlatModule ir.flatNat).getD (FlatModule.ofModule U.mod)
  fm.toCompiledProgram initNs fallbackReason? fuel

/-- Decode and time one `InterpRealization U` into a reusable `CompiledProgram`. -/
def loadInterpRealization {U : QbeUnit} (ir : InterpRealization U)
    (fallbackReason? : Option String := none) (fuel : Nat := 10_000_000) :
    IO (Except ExecError CompiledProgram) := do
  let t0 ← IO.monoNanosNow
  let ⟨fm?, _⟩ ← ioBarrierEq (decodeFlatModule ir.flatNat)
  let t1 ← IO.monoNanosNow
  match fm? with
  | none => return .error (.invalidImage "InterpRealization.flatNat failed to decode")
  | some fm => return .ok (fm.toCompiledProgram (t1 - t0) fallbackReason? fuel)

/-- Load any extern-free `QbeUnit` into a reusable `InterpVM` `CompiledProgram` (measuring single
`FlatModule.ofModule U.mod` reification time as `initNs`). -/
def loadInterpProgram (U : QbeUnit) (fallbackReason? : Option String := none)
    (fuel : Nat := 10_000_000) : IO (Except ExecError CompiledProgram) := do
  if !U.mod.externs.isEmpty then
    return .error (.unsupportedHost
      s!"InterpVM does not support QBE externs ({U.mod.externs.length})")
  let t0 ← IO.monoNanosNow
  let ⟨fm, _⟩ ← ioBarrierEq (FlatModule.ofModule U.mod)
  let t1 ← IO.monoNanosNow
  return .ok (fm.toCompiledProgram (t1 - t0) fallbackReason? fuel)

end

end LeanQbe.T.Exec
