/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe.AriscaRunExecBridge
public import BvDecideQbe.AriscaRunExec
public meta import Std.Sync.Mutex
public meta import BvDecideQbe.AriscaRunExecBridge
public meta import BvDecideQbe.AriscaRunExec

/-!
# Thin Compatibility Facade Delegating to `BvDecideQbe.AriscaRunExec` (`BvDecideQbe.AriscaFFI`)

Re-exports `BvDecideQbe.AriscaRunExecBridge` tier constants and delegates all ARiSCA probing and
certification directly to `BvDecideQbe.AriscaRunExec` (`LeanQbe.Attest.runExec` / `probeExec` over
`shippedAriscaWasmUnit`, with zero `@[extern]` ARiSCA FFI wrappers).
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.AriscaFFI

export BvDecideQbe.AriscaRunExecBridge (
  minWasmMemBytes
  minWorkBytes
  maxWasmMemCap
  defaultMaxWorkBytes
  ariscaAcceptRc
  AriscaTier
  ariscaTiers
  cappedAriscaTiers
  AriscaStats
)

end BvDecideQbe.AriscaFFI

end

public meta section

namespace BvDecideQbe.AriscaFFI

open Lean.Meta
open LeanQbe.T.Native
open BvDecideQbe.AriscaRunExecBridge

private def bvp1Magic : UInt32 := 0x31505642
private def bvp1Version : UInt32 := 1

@[inline] private def readU32LE (ba : ByteArray) (off : Nat) : UInt32 :=
  if off + 4 ≤ ba.size then
    let b0 := (ba.get! off).toUInt32
    let b1 := (ba.get! (off + 1)).toUInt32
    let b2 := (ba.get! (off + 2)).toUInt32
    let b3 := (ba.get! (off + 3)).toUInt32
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  else
    0

private def hasValidBvp1Header (prog : ByteArray) : Bool :=
  prog.size >= 32 && (prog.size &&& 3) == 0 &&
    readU32LE prog 0 == bvp1Magic && readU32LE prog 4 == bvp1Version

private initialize gAriscaStats : Std.Mutex AriscaStats ← Std.Mutex.new {}

/-- Read current compatibility ARiSCA `probeExec` invocation counters. -/
def getAriscaStats : IO AriscaStats :=
  gAriscaStats.atomically get

/-- Reset compatibility ARiSCA diagnostic counters. -/
def resetAriscaStats : IO Unit :=
  gAriscaStats.atomically (set ({} : AriscaStats))

/-- Probe a packed `BVP1` miter via `LeanQbe.Attest.probeExec` over `shippedAriscaWasmUnit`
(`0` axioms minted). Returns `(accepted, workBytesUsed, attempts)`. -/
def solveBVBytesAriscaWithStats (prog : ByteArray)
    (maxWorkBytes : UInt64 := BvDecideQbe.AriscaRunExecBridge.defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) : MetaM (Bool × Nat × Nat) := do
  if !hasValidBvp1Header prog then
    return (false, 0, 0)
  let (accepted, workUsed, attempts) ←
    BvDecideQbe.AriscaRunExec.probeAriscaBytesWithStats prog maxWorkBytes policyOverride?
  (gAriscaStats.atomically do
    modify fun s => {
      calls := s.calls + attempts
      accepts := s.accepts + (if accepted then 1 else 0)
    } : IO Unit)
  return (accepted, workUsed, attempts)

/-- Probe a packed `BVP1` miter via `LeanQbe.Attest.probeExec` over `shippedAriscaWasmUnit`. -/
def solveBVBytesArisca (prog : ByteArray)
    (maxWorkBytes : UInt64 := BvDecideQbe.AriscaRunExecBridge.defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) : MetaM Bool := do
  return (← solveBVBytesAriscaWithStats prog maxWorkBytes policyOverride?).1

end BvDecideQbe.AriscaFFI

end
