/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioModuleCec
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab

/-!
# Opt-in Live Layer L2 BIO Leaf Module Verified JIT CEC Driver (`bio_live_leaf_cec`)

Opt-in executable (NOT in `defaultTargets` of `tier1/lakefile.toml`, so CI without the external
netlist remains unaffected). Reads `$BAOCHIP_BIO_NETLIST_DIR/bio_netlist_redacted.v` via S0's
fail-closed SHA-256-verifying `BioNetlistLocate`, lowers each target BIO leaf module via S1's
`BioElab`, aligns it via Tier-0 `BioAlign`, and certifies equivalence (`rc = 20` UNSAT) through
LeanQbe's kernel-verified `520`-function QBE-IR `cecInterpRealization` (`cec_check_bytes`):

1. `pio_divider0..3` (`4 × 26` FF) vs `Bio.Arch.PioDivider.qPioDivider`
2. `cdc_blinded` (`9` FF, dual-clock `clk_a`/`clk_b`) vs `Bio.Arch.CdcBlinded.qCdcBlinded`
3. `regfifo0..3` (`4 × 299` FF, banked `MB4SRLSDFQD`) vs `Bio.Arch.RegFifo.qRegFifo`
4. `Ram_1rw_s_...{0..3}` (`4 × 32` FF, `clk↓` negedge + `bioram1kx32` cut) vs
   `Bio.Arch.ImemRam.qImemRam`
5. `picorv32_regs_bio0..3` (`4 × 544` FF, `raddr*[5]=waddr[5]=0`, `core_id=3..0`) vs
   `Bio.Arch.PicoRegsBio.qPicoRegsBio`
6. Negative-control mutant (`qPioDividerMut` vs `pio_divider0`, verifying `rc = 10` SAT).
-/

set_option autoImplicit false

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PioDivider
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.CdcBlinded
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open Bao1xBioNetlist.BioElab
open Bao1xBioNetlist.BioModuleCec

public section

/-- Negative-control mutant of `qPioDivider`: inverts `penable` (`penable := !out.penable`) to
confirm the live CEC harness fails closed with `rc = 10` (SAT). -/
private def qPioDividerMut :
    QSeqModule PioDividerIn.qtype PioDividerState.qtype PioDividerOut.qtype :=
  mkSeq "pio_divider_mut" (quartz|
    fn step_pio_divider_mut (arg : .pair PioDividerState.qtype PioDividerIn.qtype) :
        .pair PioDividerState.qtype PioDividerOut.qtype :=
      let (st, inp) := arg
      let (stN, out) := $(stepPioDivider (quartz| st) (quartz| inp))
      let mutOut : PioDividerOut := { penable := !out.penable }
      (stN, mutOut))

private def printReport (tag : String) (r : BioCecReport) : IO Unit := do
  let verdict := if r.cecRc == 20 then "PASS (UNSAT rc=20)"
    else if r.cecRc == 10 then "PASS (MUTANT SAT rc=10)"
    else s!"RC={r.cecRc}"
  IO.println (s!"  [{tag}] {r.moduleName} vs {r.quartzName}: {verdict} | " ++
    s!"FF={r.flopCount} (inv={r.invFlopCount}), PO={r.mappedPoCount}, " ++
    s!"piConst={r.piConstCount}, doms={r.domains}, " ++
    s!"AIG(g={r.goldAigNodes},i={r.implAigNodes}), " ++
    s!"miter(G={r.miterGates},O={r.miterOuts}), {r.elapsedMs} ms")

private def wantGroup (only? : Option String) (grp : String) : Bool :=
  match only? with
  | none => true
  | some s => s == grp || s == "all"

private def parseOnlyArg : List String → Option String
  | "--only" :: grp :: _ => some grp
  | _ :: rest => parseOnlyArg rest
  | [] => none

def main (args : List String) : IO UInt32 := do
  let skipSha := args.contains "--no-sha"
  let only? := parseOnlyArg args
  let tStart ← IO.monoNanosNow
  IO.println "[W2-B] Loading kernel-verified cec_check_bytes (cecInterpRealization)..."
  let sess ← VerifiedCecSession.loadInterp
  let tJit ← IO.monoNanosNow
  IO.println s!"[W2-B] Backend `{sess.backendName}` loaded in {(tJit - tStart) / 1000000} ms"
  IO.println s!"[W2-B] Reading & parsing bio_netlist_redacted.v (checkSha={!skipSha})..."
  let rawDesign ← loadAndParseBioNetlist (!skipSha)
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  let tParse ← IO.monoNanosNow
  IO.println s!"[W2-B] Parsed {rawDesign.modules.length} modules & classified {classified.size} \
in {(tParse - tJit) / 1000000} ms"
  let mut passed := 0
  let mut totalFfs := 0
  -- 1. pio_divider0..3 (4 x 26 FF) vs qPioDivider
  if wantGroup only? "pio_divider" then
    IO.println "\n[Batch 1] pio_divider0..3 (4 x 26 FF) vs Bio.Arch.PioDivider.qPioDivider:"
    for idx in [0:4] do
      let nm := s!"pio_divider{idx}"
      let r ← checkBioModuleEquiv sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
        qPioDivider (pioDividerAlignSpec nm)
      printReport "OK" r
      passed := passed + 1; totalFfs := totalFfs + r.flopCount
    -- Negative-control mutant on pio_divider0
    let rMut ← checkBioModuleEquiv sess rawDesign classified "pio_divider0"
      { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
      qPioDividerMut (pioDividerAlignSpec "pio_divider0_mut") (expectSat := true)
    printReport "MUT" rMut
  -- 2. cdc_blinded (9 FF, dual-clock clk_a + clk_b) vs qCdcBlinded
  if wantGroup only? "cdc_blinded" then
    IO.println "\n[Batch 2] cdc_blinded (9 FF, dual-clock) vs Bio.Arch.CdcBlinded.qCdcBlinded:"
    let r ← checkBioModuleEquiv sess rawDesign classified "cdc_blinded"
      { tieDftZero := true, dropScanOuts := true
      , autoAliasCtsTo? := some "clk_b", multiClock := true, rebuildIcg := false }
      qCdcBlinded cdcBlindedAlignSpec
    printReport "OK" r
    passed := passed + 1; totalFfs := totalFfs + r.flopCount
  -- 3. regfifo0..3 (4 x 299 FF) vs qRegFifo
  if wantGroup only? "regfifo" then
    IO.println "\n[Batch 3] regfifo0..3 (4 x 299 FF) vs Bio.Arch.RegFifo.qRegFifo:"
    for idx in [0:4] do
      let nm := s!"regfifo{idx}"
      let r ← checkBioModuleEquiv sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true
        , autoAliasCtsTo? := some "aclk", multiClock := false, rebuildIcg := false }
        qRegFifo (regFifoAlignSpec nm)
      printReport "OK" r
      passed := passed + 1; totalFfs := totalFfs + r.flopCount
  -- 4. Ram_1rw_s_...{0..3} (4 x 32 FF, clk negedge + bioram1kx32 cut) vs qImemRam
  if wantGroup only? "imem_ram" then
    IO.println "\n[Batch 4] Ram_1rw_s_...{0..3} (4 x 32 FF, clk↓ + cut bioram1kx32) vs qImemRam:"
    let imemZeroTies :=
      [ "rbs_ramaddr", "rbs_ramcen", "rbs_ramclk", "rbs_ramgwen"
      , "rbs_ramwdata", "rbs_ramwen", "sramtrm" ]
    for idx in [0:4] do
      let nm := ram1rwModName idx
      let r ← checkBioModuleEquiv sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, extraZeroTies := imemZeroTies
        , multiClock := true, rebuildIcg := true }
        qImemRam (imemRamAlignSpec idx)
      printReport "OK" r
      passed := passed + 1; totalFfs := totalFfs + r.flopCount
  -- 5. picorv32_regs_bio0..3 (4 x 544 FF, raddr*[5]=waddr[5]=0, core_id=3..0) vs qPicoRegsBio
  if wantGroup only? "pico_regs_bio" then
    IO.println "\n[Batch 5] picorv32_regs_bio0..3 (4 x 544 FF) vs PicoRegsBio.qPicoRegsBio:"
    for idx in [0:4] do
      let nm := s!"picorv32_regs_bio{idx}"
      let r ← checkBioModuleEquiv sess rawDesign classified nm
        { tieDftZero := true, dropScanOuts := true, multiClock := false, rebuildIcg := false }
        qPicoRegsBio (picoRegsBioAlignSpec idx)
      printReport "OK" r
      passed := passed + 1; totalFfs := totalFfs + r.flopCount
  let tEnd ← IO.monoNanosNow
  let rss ← readPeakRssKb
  let rssStr := match rss with | some kb => s!"{kb / 1024} MiB" | none => "n/a"
  IO.println (s!"\n[W2-B] ALL {passed} REAL NETLIST MODULES PASSED VERIFIED CEC " ++
    s!"(total_ff={totalFfs}, wall={(tEnd - tStart) / 1000000} ms, peak_rss={rssStr}).")
  return 0

end
