/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xOssBusNetlist.OssBusNetlistLocate

/-!
# CI-Safe Self-Test for `OssBusNetlistLocate` (`oss_bus_netlist_test`)

Passes unconditionally in CI with `BAOCHIP_OSS_BUS_NETLIST_DIR` unset:
1. Validates all 20 `OssBus.Artifacts.allOssSynthPins` invariants (unique file names, 64-char
   lowercase hex SHA-256 digests, positive byte sizes and flop counts).
2. Confirms fail-closed rejection on:
   - unknown netlist file name,
   - wrong byte size (`validateOssBusNetlistBytes`),
   - matching byte size with corrupted byte / wrong SHA-256 (`validateOssBusNetlistBytes`),
   - unset `BAOCHIP_OSS_BUS_NETLIST_DIR` (`ossBusNetlistPath` / `readOssBusNetlist`).
3. When `BAOCHIP_OSS_BUS_NETLIST_DIR` IS set, additionally loads and verifies exact byte size and
   SHA-256 on all 12 Path 1 channel netlists (`ahb2apb_bio_sfr`, `axil_cdc`, `axi2ahb`, and all 9
   per-port `oss_bio_chan*` netlists).
-/

set_option autoImplicit false

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open Bao1xOssBusNetlist.OssBusNetlistLocate

public section

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  unless cond do
    throw <| IO.userError s!"oss_bus_netlist_test FAIL: {label}"

private def assertExpectErr {α : Type} (label : String) (r : Except String α) : IO Unit := do
  match r with
  | .ok _ => throw <| IO.userError s!"oss_bus_netlist_test FAIL ({label}): expected error"
  | .error _ => pure ()

def main : IO UInt32 := do
  -- 1. Check all 20 pinned artifact records are well-formed and uniquely named.
  assertTrue "20 pinned OSS synth netlists" (allOssSynthPins.length == 20)
  let mut seen : List String := []
  for pin in allOssSynthPins do
    assertTrue s!"unique fileName {pin.fileName}" (!seen.contains pin.fileName)
    seen := pin.fileName :: seen
    assertTrue s!"nonzero size {pin.fileName}" (pin.byteSize > 0)
    assertTrue s!"nonzero flops {pin.fileName}" (pin.flopCount > 0)
    assertTrue s!"64-char hex sha {pin.fileName}"
      (pin.sha256Hex.length == 64 && pin.sha256Hex.toList.all isLowerHexChar)
    assertTrue s!"lookupOssSynthPin {pin.fileName}" (lookupOssSynthPin pin.fileName == some pin)

  -- 2. Pure fail-closed unit checks (no external directory required).
  assertExpectErr "unknown file name" (lookupOssBusPinOrError "nonexistent_netlist_gl.v")
  assertExpectErr "wrong byte size"
    (validateOssBusNetlistBytes ahb2ApbSynthPin "synthetic_short" (ByteArray.mk #[0x41, 0x42]))
  let bogusSameSize := ByteArray.mk (Array.replicate ahb2ApbSynthPin.byteSize 0x20)
  assertExpectErr "same size wrong SHA-256"
    (validateOssBusNetlistBytes ahb2ApbSynthPin "synthetic_corrupt" bogusSameSize true)

  -- 3. Environment-sensitive check: unset => fail-closed; set => live verify all 12 channel pins.
  match ← ossBusExternalDir with
  | none =>
    let mut rejected := false
    try
      let _ ← readOssBusNetlist ahb2ApbSynthPin.fileName
    catch _ =>
      rejected := true
    assertTrue "unset env fails closed" rejected
    IO.println "[oss_bus_netlist_test] PASS (CI mode: env unset, fail-closed + 20 pins verified)"
  | some dir =>
    IO.println s!"[oss_bus_netlist_test] Live mode: {ossBusNetlistEnvVar}={dir}"
    for pin in ossChannelSynthPins do
      let (bs, p) ← readOssBusNetlist pin.fileName true
      assertTrue s!"size match {pin.fileName}" (bs.size == p.byteSize)
      IO.println s!"  [OK] {pin.fileName}: {bs.size} B, {pin.flopCount} FF, sha256={pin.sha256Hex}"
    IO.println "[oss_bus_netlist_test] PASS (live mode: all 12 channel netlists SHA-256 verified)"
  return 0

end
