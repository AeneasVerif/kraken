/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xBioNetlist.BioElab
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells

/-!
# Opt-in Live BIO Netlist Parse, Flatten & Census Driver (`bio_census`)

Milestone M1/M3 verification executable: parses `$BAOCHIP_BIO_NETLIST_DIR/bio_netlist_redacted.v`
via S0's fail-closed `BioNetlistLocate`, prints the exact hierarchical leaf census and syntax
inventory, flattens the entire `bio_bdma` hierarchy (expanding the `12` composite sequential
wrappers), reports wall time and peak RSS (`VmHWM`), and checks all M1 invariants.
-/

set_option autoImplicit false

open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioCells
open Bao1xBioNetlist.BioElab

public section

private def countFlatKinds (flatMod : NetlistModule) (lib : CellLib) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut comb := 0
  let mut dff := 0
  let mut icg := 0
  let mut latch := 0
  let mut ram := 0
  let mut bridge := 0
  let mut other := 0
  for inst in flatMod.insts do
    match lib.lookup inst.cellType with
    | some (.comb _) => comb := comb + 1
    | some (.dff spec) => dff := dff + spec.lanes.length
    | some (.icg _) => icg := icg + 1
    | some (.latch _) => latch := latch + 1
    | some (.blackbox _) =>
      if inst.cellType == "bioram1kx32" then ram := ram + 1
      else if inst.cellType == "CM7AAB_DW_640" then bridge := bridge + 1
      else other := other + 1
    | none => other := other + 1
  return (comb, dff, icg, latch, ram, bridge, other)

private def elapsedMs (t0 t1 : Nat) : Nat :=
  (t1 - t0) / 1000000

def main (args : List String) : IO UInt32 := do
  let skipSha := args.contains "--no-sha"
  let doTrace := args.contains "--trace"
  let doM3 := args.contains "--m3"
  let doM4 := args.contains "--m4"
  let tStart ← IO.monoNanosNow
  let bytes ← BioNetlistLocate.readBioNetlist (!skipSha)
  let tRead ← IO.monoNanosNow
  IO.println s!"[M1] readBioNetlist (checkSha={!skipSha}): {bytes.size} bytes in \
{elapsedMs tStart tRead} ms"
  let design ← IO.ofExcept (parseDesign (String.fromUTF8! bytes))
  let tParse ← IO.monoNanosNow
  IO.println s!"[M1] parseDesign: {design.modules.length} modules in {elapsedMs tRead tParse} ms"
  let census ← IO.ofExcept (computeRawBioCensus design bioTopModName)
  let tCensus ← IO.monoNanosNow
  IO.println s!"[M1] raw census computed in {elapsedMs tParse tCensus} ms"
  IO.println s!"  modules_in_file       = {census.totalModulesInFile}"
  IO.println s!"  uninstantiated_mods   = {census.uninstantiatedModules.length} \
(1 top + {census.uninstantiatedModules.length - 1} orphaned clock-gate modules)"
  IO.println s!"  top_ports             = {census.topPortCount} \
(in_bits={census.topInputBits}, out_bits={census.topOutputBits})"
  IO.println s!"  leaf_cells            = {census.leafCellCount}"
  IO.println s!"  distinct_cell_types   = {census.distinctLeafCellTypes}"
  IO.println s!"  ff_bits               = {census.ffBits}"
  IO.println s!"  latches               = {census.latches}"
  IO.println s!"  clock_gates           = {census.clockGates}"
  IO.println s!"  ram_macros            = {census.ramMacros}"
  IO.println s!"  bridge_blackboxes     = {census.bridgeBlackboxes}"
  IO.println s!"  unknown_cell_types    = {census.unknownCellTypes}"
  IO.println s!"  unused_lib_cell_types = {census.unusedLibCellTypes}"
  let sf := census.syntaxFeatures
  IO.println s!"  syntax: assigns={sf.totalAssigns}, escaped_idents={sf.escapedIdentCount}, \
unconn_pins={sf.unconnectedPinCount}, const_conns={sf.constConnCount}, \
blackbox_attrs={sf.blackboxAttrCount}"
  IO.println s!"  banked_flops: mb2={sf.mb2InstCount}, mb4={sf.mb4InstCount}, \
double_us={sf.mbDoubleUnderscoreCount}, triple_us={sf.mbTripleUnderscoreCount}"
  let (classified, tiedCnt, tiedEx) ← IO.ofExcept (classifyBioDesign design true)
  let tClass ← IO.monoNanosNow
  IO.println s!"[M1] classifyBioDesign: {classified.size} modules (incl. 12 wrappers), \
tied_undriven_out_bits={tiedCnt} in {elapsedMs tCensus tClass} ms"
  if tiedCnt > 0 && !doM3 && !doM4 then
    IO.println s!"  first tied undriven output bits (up to 25): {repr tiedEx}"
  let (flatMod, flatLib) ← IO.ofExcept (flattenBioModule classified bioTopModName)
  let tFlat ← IO.monoNanosNow
  let (fComb, fDff, fIcg, fLatch, fRam, fBridge, fOther) := countFlatKinds flatMod flatLib
  IO.println s!"[M1] flattenDesign(bio_bdma): {flatMod.insts.length} primitive insts, \
{flatMod.assigns.length} assigns, {flatMod.decls.length} decls in {elapsedMs tClass tFlat} ms"
  IO.println s!"  post_flatten: comb={fComb}, dff_1bit={fDff}, icg={fIcg}, latch={fLatch}, \
ram={fRam}, bridge={fBridge}, other={fOther}"
  if doTrace then
    let (cutMod, cutPorts) ← IO.ofExcept (cutBlackboxes flatMod flatLib)
    let tCut ← IO.monoNanosNow
    IO.println s!"[M1/M3] cutBlackboxes: {cutPorts.length} cut ports, \
{cutMod.insts.length} insts in {elapsedMs tFlat tCut} ms"
    match traceModuleClocks cutMod flatLib with
    | .ok rep =>
      let tTr ← IO.monoNanosNow
      IO.println s!"[M1/M3] traceModuleClocks: {rep.flops.length} flops \
(async={rep.asyncResetCount}, sync={rep.syncResetCount}, none={rep.noResetCount}) \
in {elapsedMs tCut tTr} ms"
    | .error e =>
      IO.println s!"[M1/M3] traceModuleClocks ERROR: {e}"
  if doM3 then
    let some rawTop := design.findModule? bioTopModName
      | throw <| IO.userError "bioTopModName not found"
    -- First pass: unaliased CTS ports to prove exact flop assignment of ZCTSNET_7 & ctosc_gls_5
    let tM3a ← IO.monoNanosNow
    let rawCfg := bioTopHarnessCfg rawTop (aliasCtsHclk := false)
    let lowRaw ← IO.ofExcept (lowerBioSubmoduleFromDesign design classified bioTopModName rawCfg)
    let repRaw ← IO.ofExcept (computeBioM3Report design lowRaw)
    IO.println s!"\n[M3] Raw pre-CTS-alias clock domains ({repRaw.totalFlops} flops):"
    for (c, p, n) in repRaw.domainCounts do
      IO.println s!"  {c} ({p}): {n} flops"
    -- Second pass: canonical functional harness with ZCTSNET_7 & ctosc_gls_5 aliased to hclk
    let canonCfg := bioTopHarnessCfg rawTop (aliasCtsHclk := true)
    let lowCanon ← IO.ofExcept
      (lowerBioSubmoduleFromDesign design classified bioTopModName canonCfg)
    let rep ← IO.ofExcept (computeBioM3Report design lowCanon)
    let tM3b ← IO.monoNanosNow
    IO.println s!"\n[M3] Canonical functional bio_bdma elaboration ({elapsedMs tM3a tM3b} ms):"
    IO.println s!"  checkAllNetsDrivenFast: base={checkAllNetsDrivenFast lowCanon.elabBase}, \
final={checkAllNetsDrivenFast lowCanon.elabNet}, numNets={lowCanon.elabBase.numNets}"
    IO.println s!"  AigerSeq: I={lowCanon.aigerSeq.I} (ticks={lowCanon.domains.size} + \
pi={lowCanon.elabBase.piIds.size}), L={lowCanon.aigerSeq.L}, O={lowCanon.aigerSeq.O}, \
A={lowCanon.aigerSeq.A}"
    IO.println s!"  Clock domains ({rep.domainCounts.size}):"
    for (c, p, n) in rep.domainCounts do
      IO.println s!"    {c} ({p}): {n} flops"
    IO.println s!"  ICG hierarchy breakdown:"
    for (k, n) in rep.icgHierarchyCounts do
      IO.println s!"    {k}: {n}"
    IO.println s!"  Reset/preset kinds:"
    for (k, n) in rep.resetKindCounts do
      IO.println s!"    {k}: {n}"
    IO.println s!"  Async reset/preset root nets:"
    for (k, n) in rep.resetRootCounts do
      IO.println s!"    {k}: {n}"
    IO.println s!"  Cuts: CM7AAB_DW_640={rep.bridgeCutPorts} ports \
(in={rep.bridgeCutInBits} bits, out={rep.bridgeCutOutBits} bits); \
4x bioram1kx32={rep.ramCutPorts} ports \
(in={rep.ramCutInBits} bits, out={rep.ramCutOutBits} bits)"
    IO.println s!"  RAM clk cut cones:"
    for s in rep.ramClkDrivers do IO.println s!"    {s}"
    IO.println s!"  Top-level undriven output bits (raw netlist): {rep.topUndrivenOutBits} \
across {rep.topUndrivenOutPorts.length} ports"
    for (p, n) in rep.topUndrivenOutPorts do
      IO.println s!"    UNDRIVEN: {p} ({n} bits)"
    IO.println s!"  Functional primary outputs ({rep.poDomainSummaries.size} non-scan ports):"
    for ps in rep.poDomainSummaries do
      IO.println s!"    {ps.portName} [{ps.width}b]: dyn={ps.dynamicBits} const={ps.constBits} \
undrv={ps.undrivenBits} doms={ps.clockDomains} ram={ps.touchesRamOut} \
bridge={ps.touchesBridgeOut} pi={ps.touchesPi}"
  if doM4 then
    let tM4a ← IO.monoNanosNow
    -- Worked example 1: pio_divider0 (26 FF, single clock)
    let pio ← IO.ofExcept (lowerBioSubmoduleFromDesign design classified "pio_divider0"
      { tieDftZero := true, dropScanOuts := true, multiClock := false })
    IO.println s!"\n[M4] Worked example `pio_divider0`:"
    IO.println s!"  flops={pio.flopCount}, piBits={pio.piBitCount}, poBits={pio.poBitCount}, \
domains={pio.domains.size}, aigNodes={pio.aig.nodes.size}"
    IO.println s!"  AigerSeq: I={pio.aigerSeq.I}, L={pio.aigerSeq.L}, O={pio.aigerSeq.O}, \
A={pio.aigerSeq.A}"
    IO.println s!"  piBitKeysMsb ({pio.piBitKeysMsb.size}): \
{pio.piBitKeysMsb.toList.map Prod.fst |>.eraseDups}"
    IO.println s!"  poBitKeysMsb ({pio.poBitKeysMsb.size}): \
{pio.poBitKeysMsb.toList.map Prod.fst |>.eraseDups}"
    IO.println s!"  flopRegKeys ({pio.flopRegKeys.size}):"
    for idx in [0:pio.flopRegKeys.size] do
      let tf := pio.report.flops[idx]!
      IO.println s!"    [{idx}] {pio.flopRegKeys[idx]!}  (inst={tf.instName}, \
clk={tf.rootClock.describe}/{tf.polarity.describe}, rst={tf.resetKind.describe})"
    -- Bonus checks: regfifo0 (single clock + autoAliasCtsTo? := some "aclk") & cdc_blinded (2 clk)
    let rf0 ← IO.ofExcept (lowerBioSubmoduleFromDesign design classified "regfifo0"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "aclk"
      , multiClock := false })
    IO.println s!"[M4] Bonus `regfifo0`: flops={rf0.flopCount}, I={rf0.aigerSeq.I}, \
O={rf0.aigerSeq.O}, A={rf0.aigerSeq.A}, domains={rf0.domains.size}"
    let mul0 ← IO.ofExcept (lowerBioSubmoduleFromDesign design classified "picorv32_pcpi_fast_mul0"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false })
    IO.println s!"[M4] Bonus `picorv32_pcpi_fast_mul0`: flops={mul0.flopCount}, \
I={mul0.aigerSeq.I}, \
O={mul0.aigerSeq.O}, A={mul0.aigerSeq.A}, domains={mul0.domains.size}"
    let cdc ← IO.ofExcept (lowerBioSubmoduleFromDesign design classified "cdc_blinded"
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk_b"
      , multiClock := true })
    let tM4b ← IO.monoNanosNow
    IO.println s!"[M4] Bonus `cdc_blinded` (multi-clock): flops={cdc.flopCount}, \
I={cdc.aigerSeq.I} (ticks={cdc.domains.size}), O={cdc.aigerSeq.O}, A={cdc.aigerSeq.A} \
(M4 elapsed={elapsedMs tM4a tM4b} ms)"
  let tEnd ← IO.monoNanosNow
  let rss ← readPeakRssKb
  let rssStr := match rss with | some kb => s!"{kb} KiB ({kb / 1024} MiB)" | none => "n/a"
  IO.println s!"[M1] total_wall={elapsedMs tStart tEnd} ms, peak_rss={rssStr}"
  let ok :=
    census.totalModulesInFile == 968 &&
    census.leafCellCount == 69665 &&
    census.distinctLeafCellTypes == 130 &&
    census.ffBits == 11849 &&
    census.latches == 22 &&
    census.clockGates == 535 &&
    census.ramMacros == 4 &&
    census.bridgeBlackboxes == 1 &&
    census.unknownCellTypes.isEmpty &&
    census.unusedLibCellTypes.isEmpty &&
    fDff == 11849 &&
    fIcg == 535 &&
    fLatch == 22 &&
    fRam == 4 &&
    fBridge == 1 &&
    fOther == 0
  if ok then
    IO.println "[M1] ALL CENSUS INVARIANTS MATCH EXACTLY."
    return 0
  else
    IO.eprintln "[M1] CENSUS MISMATCH!"
    return 1

end
