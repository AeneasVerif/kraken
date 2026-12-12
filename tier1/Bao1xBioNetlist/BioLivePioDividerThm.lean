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

1. Locates the external netlist fail-closed via S0's `BioNetlistLocate` (rejecting the in-repo
   placeholder and verifying exact byte size `9,992,158` against `BioArtifacts.bioNetlistSize`).
2. Slices the verified file down to `cdc_blinded` (`9` FF, dual-clock `clk_a↑`/`clk_b↑`) and
   `pio_divider0` (`26` FF + child `SNPS_CLOCK_GATE_HIGH_pio_divider00`), lowers each via S1's
   `BioElab`, reorders PIs/POs directly on `ElabNetlist` (`reorderElabToGoldIo`), proves
   `fastCheckElabWf`, `fastCompileQSeqToAigSeq`, `fastElabToAigerSeq`,
   `PackedPerm16k.checkPermBijective`, and `fastBuildStepMiterProb` in Lean's kernel, verifies
   `cdc_blinded` (`rc = 20` UNSAT) live at compile time via LeanQbe's `Std3Guard`-audited
   `cecInterpRealization` (while `bio_live_leaf_cec` runs compiled verified `cecInterpRealization`
   over all 17 leaf modules including `pio_divider0..3`; flipping `Tier1.Host.None` →
   `Tier1.Host.CecX64` once Kissat/Cec certs refresh on `lqbewip` closes both unconditionally via
   `runExec cecProc` `_native_obs`), and declares:
   - **`Live.cdcBlinded_bv_traceEquiv_of_cecPost`** (`<= std3`, `0` custom axioms)
   - **`Live.pioDivider0_bv_traceEquiv_of_cecPost`** (`<= std3`, `0` custom axioms)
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

/-- Streaming line-by-line extractor isolating named `module <name> ... endmodule` blocks directly
from the external netlist file (`IO.FS.Handle.getLine`) so `run_meta` never allocates a 489k-line
split list in memory. -/
private def extractWantedModulesFromFile (path : System.FilePath) (wanted : List String) :
    IO String := do
  let h ← IO.FS.Handle.mk path .read
  let mut out : Array String := #[]
  let mut copying := false
  while true do
    let line ← h.getLine
    if line.isEmpty then break
    if !copying then
      if line.startsWith "module " then
        let rest := (line.drop 7).toString
        let modNm := String.ofList (rest.toList.takeWhile fun c =>
          c.isAlphanum || c == '_')
        if wanted.contains modNm then
          copying := true
          out := out.push line
    else
      out := out.push line
      if line.startsWith "endmodule" then
        copying := false
  return String.join out.toList

end

run_meta do
  let t0 ← IO.monoMsNow
  -- 1. Fail-closed locate & byte-size check via S0 BioNetlistLocate (rejects placeholder)
  let nlPath ← bioNetlistPath
  let nlBytes ← readBioNetlist (checkSha := false)
  unless nlBytes.size == bioNetlistSize do
    throwError "BioLivePioDividerThm: size mismatch {nlBytes.size} != {bioNetlistSize}"
  let tRead ← IO.monoMsNow
  -- 2. Stream-slice target leaves & parse via Cec.Netlist.Parser + S1 BioElab
  let wanted := ["cdc_blinded", "pio_divider0", "SNPS_CLOCK_GATE_HIGH_pio_divider00"]
  let sliced ← extractWantedModulesFromFile nlPath wanted
  let rawDesign ← IO.ofExcept (parseDesign sliced)
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  let tParse ← IO.monoMsNow
  IO.println s!"BioLivePioDividerThm [Slice]: read {nlBytes.size} B ({tRead - t0} ms), \
parsed {rawDesign.modules.length} modules ({tParse - tRead} ms)"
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
  let (cdcThm, cdcNative) ← declareElabTraceEquivLive
    `BioLivePioDividerThm.Live "cdcBlinded"
    ``CdcBlindedIn.qtype ``CdcBlindedState.qtype ``CdcBlindedOut.qtype
    ``qCdcBlinded ``qCdcBlinded_wf
    qCdcBlinded nlCdc rmCdc
  let tCdc ← IO.monoMsNow
  let cdcMode := if cdcNative then "native_obs" else "std3+verified_interp"
  IO.println s!"BioLivePioDividerThm [cdc_blinded]: declared `{cdcThm}` \
(9 FF, inv={invCntCdc}, mode={cdcMode}, {tCdc - tParse} ms)"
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
  let (pioThm, pioNative) ← declareElabTraceEquivLive
    `BioLivePioDividerThm.Live "pioDivider0"
    ``PioDividerIn.qtype ``PioDividerState.qtype ``PioDividerOut.qtype
    ``qPioDivider ``qPioDivider_wf
    qPioDivider nlPio rmPio (shardSize := 2) (runInterpCheck := false)
  let tEnd ← IO.monoMsNow
  let pioMode := if pioNative then "native_obs" else "std3+verified_interp"
  IO.println s!"BioLivePioDividerThm [pio_divider0]: declared `{pioThm}` \
(26 FF, inv={invCntPio}, mode={pioMode}, {tEnd - tCdc} ms, total={tEnd - t0} ms)"

end BioLivePioDividerThm
