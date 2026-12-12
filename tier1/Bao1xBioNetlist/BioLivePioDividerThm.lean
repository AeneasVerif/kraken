/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioModuleCec
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
import Tier1.Host.None
meta import Lean
meta import LeanQbeAttest
meta import Tier1.Host.None
meta import Bao1xBioNetlist.BioNetlistLocate
meta import Bao1xBioNetlist.BioElab
meta import Bao1xBioNetlist.BioModuleCec
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign

/-!
# Opt-in Live `MetaM` Theorem Target for Fabricated BIO Leaves (`BioLivePioDividerThm`)

Opt-in Tier-1 theorem module (NOT in `defaultTargets` in `tier1/lakefile.toml`, so CI without the
external netlist stays green). When built with `BAOCHIP_BIO_NETLIST_DIR` pointing at the external
SHA-256-pinned `bio_netlist_redacted.v`:

1. Reads the external netlist **once** fail-closed via S0's `BioNetlistLocate.readBioNetlist`
   (rejecting the in-repo placeholder and checking exact byte size `9,992,158`), then verifies the
   SHA-256 digest of the **exact in-memory `nlBytes` buffer** vs `BioArtifacts.bioNetlistSha256`
   (streaming `nlBytes` to `sha256sum`'s stdin with zero TOCTOU file re-open).
2. Slices the already-verified byte buffer directly (`extractWantedModulesFast`) down to
   `cdc_blinded` (`9` FF, dual-clock `clk_a↑`/`clk_b↑`) and `pio_divider0` (`26` FF + child
   `SNPS_CLOCK_GATE_HIGH_pio_divider00`), lowers each via S1's `BioElab`, reorders PIs/POs directly
   on `ElabNetlist` (`reorderElabToGoldIo`), proves `fastCheckElabWf`, `fastCompileQSeqToAigSeq`,
   `fastElabToAigerSeq`, `PackedPerm16k.checkPermBijective`, and `fastBuildStepMiterProb` in Lean's
   kernel, and declares:
   - **`Live.cdcBlinded_bv_traceEquiv_of_cecPost`** (`<= std3`, `0` custom axioms; verified live at
     compile time via `cecInterpRealization`, `mode=std3_cond+verified_interp`)
   - **`Live.pioDivider0_bv_traceEquiv_of_cecPost`** (`<= std3`, `0` custom axioms; conditional-only
     at compile time when `runInterpCheck := false`, honestly logged as `mode=std3_cond_no_cec`,
     while `bio_live_leaf_cec` executes compiled `cecInterpRealization` over all 17 leaf modules
     including `pio_divider0..3`).
   Flipping `Tier1.Host.None` → `Tier1.Host.CecX64` closes both unconditionally via `runExec`
   (`mode=native_obs`, `<= std3 + 1 _native_obs`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace BioLivePioDividerThm

open Lean Lean.Meta
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open BioNetlistLocate
open Bao1xBioNetlist.BioElab
open Bao1xBioNetlist.BioModuleCec

meta section

/-- Verify SHA-256 of an already-loaded `ByteArray` in memory by streaming it to `sha256sum`
stdin (zero TOCTOU file re-open and ~15 ms even inside `run_meta`'s Lean bytecode VM). -/
private def verifyBytesSha256 (bytes : ByteArray) (expectedHex : String) : IO Unit := do
  let child0 ← IO.Process.spawn
    { cmd := "sha256sum", args := #["-"], stdin := .piped, stdout := .piped, stderr := .piped }
  -- Close stdin handle on inner block exit so `sha256sum` sees EOF before reading stdout
  let child ← do
    let (stdinH, child1) ← child0.takeStdin
    stdinH.write bytes
    stdinH.flush
    pure child1
  let out ← child.stdout.readToEnd
  let rc ← child.wait
  unless rc == 0 do
    throw <| IO.userError s!"verifyBytesSha256: sha256sum exited with {rc}"
  let got := (out.trimAscii.toString.splitOn " ").headD ""
  unless got == expectedHex do
    throw <| IO.userError s!"verifyBytesSha256: SHA-256 mismatch: got {got}, expected {expectedHex}"

/-- Fast native-`String.splitOn` extractor isolating `module <name> ... endmodule` blocks directly
from the in-memory verified `nlBytes` buffer (zero TOCTOU file re-open, ~968 module chunks instead
of 10M-byte bytecode loops). -/
private def extractWantedModulesFast (bytes : ByteArray) (wanted : List String) : String :=
  Id.run do
  let txt := "\n" ++ String.fromUTF8! bytes
  let parts := txt.splitOn "\nmodule "
  let mut out : Array String := #[]
  for seg in parts.drop 1 do
    let modNm := String.ofList (seg.toList.takeWhile fun c => c.isAlphanum || c == '_')
    if wanted.contains modNm then
      match seg.splitOn "\nendmodule" with
      | body :: _ => out := out.push ("module " ++ body ++ "\nendmodule\n")
      | [] => pure ()
  return String.join out.toList

end

run_meta do
  let t0 ← IO.monoMsNow
  -- 1. Single-read fail-closed locate + byte-size check + in-memory SHA-256 verification
  --    (zero TOCTOU file re-open)
  let nlBytes ← readBioNetlist (checkSha := false)
  unless nlBytes.size == bioNetlistSize do
    throwError "BioLivePioDividerThm: size mismatch {nlBytes.size} != {bioNetlistSize}"
  verifyBytesSha256 nlBytes bioNetlistSha256
  let tRead ← IO.monoMsNow
  -- 2. Slice target leaves directly from SHA-256-verified `nlBytes` (no TOCTOU re-open)
  let wanted := ["cdc_blinded", "pio_divider0", "SNPS_CLOCK_GATE_HIGH_pio_divider00"]
  let sliced := extractWantedModulesFast nlBytes wanted
  let rawDesign ← IO.ofExcept (parseDesign sliced)
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  let tParse ← IO.monoMsNow
  IO.println s!"BioLivePioDividerThm [Slice]: verified SHA-256 on {nlBytes.size} B \
({tRead - t0} ms), parsed {rawDesign.modules.length} modules ({tParse - tRead} ms)"
  -- 3. Live theorem #1: `cdc_blinded` (9 FF, dual-clock clk_a/clk_b) vs `qCdcBlinded`
  let lowCdc ← IO.ofExcept <| lowerBioSubmoduleFromDesign rawDesign classified "cdc_blinded"
    { tieDftZero := true, dropScanOuts := true
    , autoAliasCtsTo? := some "clk_b", multiClock := true, rebuildIcg := false }
  let regCdc := disambiguateReportRegKeys lowCdc.report
  let alCdc ← IO.ofExcept <| alignModule
    CdcBlindedIn.qtype CdcBlindedState.qtype CdcBlindedOut.qtype cdcBlindedAlignSpec
    lowCdc.elabBase lowCdc.domains lowCdc.multiClock
    lowCdc.piBitKeysMsb lowCdc.poBitKeysMsb regCdc
  let nlCdc ← IO.ofExcept <|
    reorderElabToGoldIo CdcBlindedIn.qtype CdcBlindedOut.qtype lowCdc.elabNet alCdc
  let some gGoldCdc := fastCompileQSeqToAigSeq qCdcBlinded
    | throwError "BioLivePioDividerThm: fastCompileQSeqToAigSeq qCdcBlinded failed"
  let some gImplCdc := fastElabToAigerSeq nlCdc
    | throwError "BioLivePioDividerThm: fastElabToAigerSeq nlCdc failed"
  let (invCdc, invCntCdc, misCdc) := inferFlopPolarities gGoldCdc gImplCdc alCdc.flopPerm []
  unless misCdc == 0 do
    throwError "BioLivePioDividerThm: cdc_blinded simulation mismatch ({misCdc})"
  let rmCdc ← IO.ofExcept <| buildSignedRMap alCdc.flopPerm invCdc []
  let (cdcThm, cdcMode) ← declareElabTraceEquivLive
    `BioLivePioDividerThm.Live "cdcBlinded"
    ``CdcBlindedIn.qtype ``CdcBlindedState.qtype ``CdcBlindedOut.qtype
    ``qCdcBlinded ``qCdcBlinded_wf
    qCdcBlinded nlCdc rmCdc
  let tCdc ← IO.monoMsNow
  IO.println s!"BioLivePioDividerThm [cdc_blinded]: declared `{cdcThm}` \
(9 FF, inv={invCntCdc}, mode={cdcMode.describe}, {tCdc - tParse} ms)"
  -- 4. Live theorem #2: `pio_divider0` (26 FF, single-clock clk) vs `qPioDivider`
  let lowPio ← IO.ofExcept <| lowerBioSubmoduleFromDesign rawDesign classified "pio_divider0"
    { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
  let regPio := disambiguateReportRegKeys lowPio.report
  let alPio ← IO.ofExcept <| alignModule
    PioDividerIn.qtype PioDividerState.qtype PioDividerOut.qtype
    (pioDividerAlignSpec "pio_divider0")
    lowPio.elabBase lowPio.domains lowPio.multiClock
    lowPio.piBitKeysMsb lowPio.poBitKeysMsb regPio
  let nlPio ← IO.ofExcept <|
    reorderElabToGoldIo PioDividerIn.qtype PioDividerOut.qtype lowPio.elabNet alPio
  let some gGoldPio := fastCompileQSeqToAigSeq qPioDivider
    | throwError "BioLivePioDividerThm: fastCompileQSeqToAigSeq qPioDivider failed"
  let some gImplPio := fastElabToAigerSeq nlPio
    | throwError "BioLivePioDividerThm: fastElabToAigerSeq nlPio failed"
  let (invPio, invCntPio, misPio) := inferFlopPolarities gGoldPio gImplPio alPio.flopPerm []
  unless misPio == 0 do
    throwError "BioLivePioDividerThm: pio_divider0 simulation mismatch ({misPio})"
  let rmPio ← IO.ofExcept <| buildSignedRMap alPio.flopPerm invPio []
  let (pioThm, pioMode) ← declareElabTraceEquivLive
    `BioLivePioDividerThm.Live "pioDivider0"
    ``PioDividerIn.qtype ``PioDividerState.qtype ``PioDividerOut.qtype
    ``qPioDivider ``qPioDivider_wf
    qPioDivider nlPio rmPio (shardSize := 2) (runInterpCheck := false)
  let tEnd ← IO.monoMsNow
  IO.println s!"BioLivePioDividerThm [pio_divider0]: declared `{pioThm}` \
(26 FF, inv={invCntPio}, mode={pioMode.describe}, {tEnd - tCdc} ms, total={tEnd - t0} ms)"

end BioLivePioDividerThm
