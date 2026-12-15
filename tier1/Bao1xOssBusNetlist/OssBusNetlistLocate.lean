/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioNetlistLocate
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts

/-!
# Baochip-1x Open-Source BIO Bus Gate-Level Netlist Fail-Closed Loader (`OssBusNetlistLocate`)

CI-safe, architecture-independent `IO` loader for the external Yosys `0.65` synthesized gate-level
Verilog netlists (`*_gl.v`) of the open-source `baochip/baochip-1x` (`oss-sim`) BIO simulation bus
(never checked into git; reproducible via `tier1/Bao1xOssBusNetlist/synth_oss_bus.sh`).

## Lookup & Fail-Closed Invariants
- Reads strictly from `$BAOCHIP_OSS_BUS_NETLIST_DIR/<fileName>` (fails closed with an actionable
  error when `BAOCHIP_OSS_BUS_NETLIST_DIR` is unset or empty).
- Rejects any `<fileName>` not pinned in `OssBus.Artifacts.allOssSynthPins`.
- Enforces exact byte size (`pin.byteSize`) and (when `checkSha := true`) exact 64-hex SHA-256
  digest (`pin.sha256Hex`) via pure-Lean `BioNetlistLocate.sha256Hex` (zero external `sha256sum`
  subprocesses). Live Tier-1 proof modules additionally attest the loaded buffer in-process with
  verified x86-64 `NativeHmacHkdf.sha256HashProc`.
-/

set_option autoImplicit false

namespace Bao1xOssBusNetlist.OssBusNetlistLocate

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Artifacts
open BioNetlistLocate

public section

/-- Environment variable pointing to the external directory of Yosys `0.65` `*_gl.v` netlists. -/
def ossBusNetlistEnvVar : String := "BAOCHIP_OSS_BUS_NETLIST_DIR"

/-- All 12 Path 1 BIO-channel gate-level netlist pins (`ahb2apb`, `axil_cdc`, `axi2ahb`, plus
all 9 per-port `oss_bio_chan*` slices across `0x124000..0x12C000`). -/
def ossChannelSynthPins : List OssSynthPin :=
  [ ahb2ApbSynthPin
  , axilCdcSynthPin
  , axi2AhbSynthPin
  , ossBioChanSynthPin
  , ossBioChanImem0SynthPin
  , ossBioChanImem1SynthPin
  , ossBioChanImem2SynthPin
  , ossBioChanImem3SynthPin
  , ossBioChanFifo0SynthPin
  , ossBioChanFifo1SynthPin
  , ossBioChanFifo2SynthPin
  , ossBioChanFifo3SynthPin ]

/-- Read `BAOCHIP_OSS_BUS_NETLIST_DIR` from the environment (`none` if unset or empty). -/
def ossBusExternalDir : IO (Option System.FilePath) := do
  match ← IO.getEnv ossBusNetlistEnvVar with
  | some s =>
    if s.isEmpty then return none else return some (System.FilePath.mk s)
  | none => return none

/-- Resolve the pinned `OssSynthPin` for `fileName`, failing closed on unknown file names. -/
def lookupOssBusPinOrError (fileName : String) : Except String OssSynthPin :=
  match lookupOssSynthPin fileName with
  | some pin => .ok pin
  | none =>
    let valid := String.intercalate ", " (allOssSynthPins.map (·.fileName))
    .error <|
      s!"OssBusNetlistLocate: unknown OSS bus netlist `{fileName}` (expected one of: {valid})"

/-- Resolve `$BAOCHIP_OSS_BUS_NETLIST_DIR/<fileName>`, failing closed if `fileName` is unpinned
or `BAOCHIP_OSS_BUS_NETLIST_DIR` is unset / empty. -/
def ossBusNetlistPath (fileName : String) : IO (System.FilePath × OssSynthPin) := do
  let pin ← IO.ofExcept (lookupOssBusPinOrError fileName)
  let some dir ← ossBusExternalDir
    | throw <| IO.userError <|
        s!"OssBusNetlistLocate: {ossBusNetlistEnvVar} is not set; cannot locate `{fileName}` " ++
        s!"(expected {pin.byteSize} bytes, sha256 {pin.sha256Hex}). Generate netlists with " ++
        "tier1/Bao1xOssBusNetlist/synth_oss_bus.sh and export " ++
        s!"{ossBusNetlistEnvVar}=<out_dir>. NEVER commit synthesized netlists into git."
  return (dir / fileName, pin)

/-- Pure fail-closed validation of candidate gate-level Verilog bytes against `pin.byteSize` and
(when `checkSha = true`) `pin.sha256Hex`. -/
def validateOssBusNetlistBytes (pin : OssSynthPin) (sourceLabel : String) (bytes : ByteArray)
    (checkSha : Bool := true) : Except String ByteArray := do
  if bytes.size != pin.byteSize then
    .error <|
      s!"OssBusNetlistLocate: `{pin.fileName}` at `{sourceLabel}` has unexpected size " ++
      s!"{bytes.size} bytes (expected {pin.byteSize} bytes)"
  if checkSha then
    let got := sha256Hex bytes
    if got != pin.sha256Hex then
      .error <|
        s!"OssBusNetlistLocate: `{pin.fileName}` at `{sourceLabel}` SHA-256 mismatch: " ++
        s!"got {got}, expected {pin.sha256Hex}"
  .ok bytes

/-- Read and fail-closed-validate one pinned Yosys `0.65` OSS BIO bus gate-level netlist from
`$BAOCHIP_OSS_BUS_NETLIST_DIR/<fileName>`. Returns `(bytes, pin)`. -/
def readOssBusNetlist (fileName : String) (checkSha : Bool := true) :
    IO (ByteArray × OssSynthPin) := do
  let (path, pin) ← ossBusNetlistPath fileName
  unless ← path.pathExists do
    throw <| IO.userError <|
      s!"OssBusNetlistLocate: `{path}` does not exist (expected {pin.byteSize} bytes, " ++
      s!"sha256 {pin.sha256Hex}); synthesize via tier1/Bao1xOssBusNetlist/synth_oss_bus.sh."
  let bytes ← IO.FS.readBinFile path
  let valid ← IO.ofExcept (validateOssBusNetlistBytes pin path.toString bytes checkSha)
  return (valid, pin)

end

end Bao1xOssBusNetlist.OssBusNetlistLocate
