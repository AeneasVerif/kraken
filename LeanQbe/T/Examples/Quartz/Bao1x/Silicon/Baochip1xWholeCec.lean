/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Data.Json
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.ClockTrace
public import LeanQbe.T.Examples.Cec.Netlist.Hier
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipWiringSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SocRMapRules

@[expose] public section

/-!
# Grand Finale: 100%-V2 Whole-Chip Baochip-1x (`11,548` FF + ALL Connected POs) Native Silicon CEC
  (`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Baochip1xWholeCec`)

Directly verifies the 100%-V2 closed-loop `11,548`-FF `Baochip1x.qBaochip1xSiliconWrap`
(`VexCore` `4,625` FF + `16 × VexCacheSrams` `1,120` FF + `CramAxiSoc` `5,803` FF = `11,548` FF)
against Baochip-1x's **full uncut 5-clock-domain taped-out `cram_axi`** silicon netlist
(`WholeChipInfra.elabFullCramAxi11548`, cutting ONLY the `18` `rdram*` SRAM macros, `0` uncut
blackboxes):

1. **Compile-time `Lean.collectAxioms` audit (`<= std3`, `0` custom axioms, `0` `sorry`).**
2. **Unified `11,548`-FF Bijective `RMap` (`checkBijectivePermRMap rm 11548 == true`):**
   combines `SocRMapRules.mapNonCoreFlop` (`6,923` FF) + `VexCore` rules (`4,625` FF).
3. **16-Way Parallel Native Silicon CEC (`WholeChipInfra.runCecShardsParallel`, `maxJobs := 16`):**
   - **ALL `11,548 / 11,548` FFs (`100.00%`)** across all `5` unconstrained clock domains
     (`8,853 aclk↑ + 1,362 aon↑ + 1,248 aclk↓ + 84 tck↑ + 1 tck↓`, `MulStage1` 4-lane `--art-cut`),
     - **ALL connected external + 18 cut-SRAM POs** (`WholeChipInfra.buildNamedPoShards`, `0`
     uncovered),
   - **`6` cross-subsystem wiring & PO mutants (`rc = 10 COUNTEREXAMPLE`)**.
4. **Summary JSON:** written to `native_cec/results/baochip1x_whole_cec_summary.json`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Baochip1xWholeCec

open Lean
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipWiringSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SocRMapRules

def summaryOutPath : String := "./native_cec/results/baochip1x_whole_cec_summary.json"
def cecBinPath     : String := "./native_cec/bin/cec_pair_cli"
def sweepBinPath   : String := "./native_cec/bin/cec_sweep_gen"
def cec2BinPath    : String := "./native_cec/bin/cec_cli"
def hybGenPath     : String := "./native_cec/bin/cec_hyb_gen"
def hybCliPath     : String := "./native_cec/bin/cec_hyb_cli"


/-! ## 2. Six Cross-Subsystem Wiring & PO Mutants (Isolated Strictly in CEC Harness) -/

/-- Mutant 1 (`VexCore → AxiFabric` DBus): flips `vexCore.cpuAclk.dbusAxi.s2m.payload.address[28]`.
-/
def qChipMutVexToXbar : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_vex_to_xbar" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_vex_to_xbar" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let vc := st.vexCore; let cpu := vc.cpuAclk; let ax := cpu.dbusAxi; let s2m := ax.s2m;
          let pay := s2m.payload
        let pay' := { pay with address := pay.address ^^^ 0x10000000#32 }
        let st' := { st with vexCore := { vc with cpuAclk := { cpu with dbusAxi := { ax with s2m :=
          { s2m with payload := pay' } } } } }
        chipFn((st', inp)))

/-- Mutant 2 (`CramAxiSoc → VexCore` IRQ): flips `soc.csrSubsys.irqBanks[0].aon.pending[0]`. -/
def qChipMutSocToVexIrq : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_soc_to_vex_irq" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_soc_to_vex_irq" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let sc := st.soc; let cs := sc.csrSubsys; let arr := cs.irqBanks; let b0 := arr[0#5];
          let ao := b0.aon
        let b0' := { b0 with aon := { ao with pending := ao.pending ^^^ 1#16 } }
        let st' := { st with soc := { sc with csrSubsys := { cs with irqBanks := arr[0#5 :=
          b0'] } } }
        chipFn((st', inp)))

/-- Mutant 3 (`VexCore → VexCacheSrams` cmd): flips `vexCore.cpuAclk.icache.loader.lineAddr[0]`. -/
def qChipMutVexToCacheSram : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_vex_to_cache_sram" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_vex_to_cache_sram" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let vc := st.vexCore; let cpu := vc.cpuAclk; let ic := cpu.icache; let ld := ic.loader
        let ld' := { ld with lineAddr := ld.lineAddr ^^^ 1#27 }
        let st' := { st with vexCore := { vc with cpuAclk := { cpu with icache :=
          { ic with loader := ld' } } } }
        chipFn((st', inp)))

/-- Mutant 4 (`VexCore.inWfi → IdleSleep → sleepReq`): inverts `vexCore.cpuAclk.stages.ex.valid`. -/
def qChipMutWfiToSleepReq : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_wfi_to_sleep" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_wfi_to_sleep" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let vc := st.vexCore; let cpu := vc.cpuAclk; let sg := cpu.stages; let ex := sg.ex
        let st' := { st with vexCore := { vc with cpuAclk := { cpu with stages := { sg with ex :=
          { ex with valid := !ex.valid } } } } }
        chipFn((st', inp)))

/-- Mutant 5 (`VexCore.dbgResetOut → DebugResetSync`): inverts
  `vexCore.debugAclk.plugin.resetItRegNext`. -/
def qChipMutDbgRstSync : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_dbg_rst_sync" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_dbg_rst_sync" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let vc := st.vexCore; let dbg := vc.debugAclk; let pl := dbg.plugin
        let st' := { st with vexCore := { vc with debugAclk := { dbg with plugin :=
          { pl with resetItRegNext := !pl.resetItRegNext } } } }
        chipFn((st', inp)))

/-- Mutant 6 (External PO-only wiring mutant): flips `out.ibusCmd.cmdAddr[5]` (`0` FF diff). -/
def qChipMutPoIbus : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut :=
  mkSeq "baochip1x_mut_po_ibus" fun {_var _fn} =>
    FastWf.bindQFns (qBaochip1xSiliconWrap.step _ _) fun chipFn =>
    .retFn "mut_po_ibus" "arg" fun arg =>
      (quartz|
        let (stN, out) := chipFn(arg)
        let ib := out.ibusCmd
        let out' := { out with ibusCmd := { ib with cmdAddr := ib.cmdAddr ^^^ 0x20#32 } }
        (stN, out'))

/-! ## 5B. Full `11,548`-FF `cram_axi` Elaboration with Combinational SRAM ICG Drivers -/

structure IcgConnSigs where
  CP : Signal
  E  : Signal
  TE : Signal
  Q  : Signal

def extractIcgConns (m : NetlistModule) : Except String (List IcgConnSigs) := do
  let declMap : Std.HashMap String NetDecl := m.decls.foldl (fun mp d => mp.insert d.name d) {}
  let resolvePin (ci : CellInst) (pin : String) : Except String Signal := do
    let some c := ci.conns.find? (·.port == pin) | .error s!"ICG {ci.instName} missing pin {pin}"
    match c.expr with
    | none => .ok (.const false)
    | some (.bitSelect nm bit) => .ok (.net { name := nm, bit := bit })
    | some (.ident nm) =>
      let bit := match declMap.get? nm with | some d => (d.range.map (·.lsb)).getD 0 | none => 0
      .ok (.net { name := nm, bit := bit })
    | some (.const [v]) => .ok (.const v)
    | some e => .error s!"ICG {ci.instName} pin {pin} unsupported expr {repr e}"
  let mut res : List IcgConnSigs := []
  for ci in m.insts do
    if ci.cellType.startsWith "CKLNQ" then
      res := res ++ [{ CP := ← resolvePin ci "CP", E := ← resolvePin ci "E"
                     , TE := ← resolvePin ci "TE", Q := ← resolvePin ci "Q" }]
  .ok res

def topoSortDrivers (ds : List CombNetDriver) : Except String (List CombNetDriver) := do
  let drvMap : Std.HashMap NetId CombNetDriver := ds.foldl (fun m d => m.insert d.outId d) {}
  let mut indeg : Std.HashMap NetId Nat := {}
  let mut revEdges : Std.HashMap NetId (List NetId) := {}
  for d in ds do indeg := indeg.insert d.outId 0
  for d in ds do
    let mut seenDeps : Std.HashSet NetId := {}
    let mut cnt := 0
    for dep in d.expr.deps do
      if dep != d.outId && drvMap.contains dep && !seenDeps.contains dep then
        seenDeps := seenDeps.insert dep
        cnt := cnt + 1
        revEdges := revEdges.insert dep (d.outId :: (revEdges.getD dep []))
    indeg := indeg.insert d.outId cnt
  let mut q : List NetId := []
  for d in ds do
    if indeg.getD d.outId 0 == 0 then q := d.outId :: q
  let mut out : List CombNetDriver := []
  while !q.isEmpty do
    let cur := q.head!
    q := q.tail!
    if let some d := drvMap.get? cur then out := d :: out
    for nxt in revEdges.getD cur [] do
      let c := indeg.getD nxt 0 - 1
      indeg := indeg.insert nxt c
      if c == 0 then q := nxt :: q
  if out.length != ds.length then .error s!"topoSortDrivers cycle: {out.length}/{ds.length}"
  .ok out.reverse

def collectPortBitKeysMsb (m : NetlistModule) :
    (Array (String × Nat) × Array (String × Nat)) := Id.run do
  let dt := buildDeclTable m
  let mut ins : Array (String × Nat) := #[]
  let mut outs : Array (String × Nat) := #[]
  for p in m.ports do
    if let some d := dt.get? p then
      if d.dir == some .input then
        for b in d.indices do ins := ins.push (p, if d.range.isSome then b else 0)
      else if d.dir == some .output then
        for b in d.indices do outs := outs.push (p, if d.range.isSome then b else 0)
  return (ins, outs)

structure FullChipIcgElab where
  nlTicks          : ElabNetlist
  report           : ClockTraceReport
  domains          : Array ClockDomain
  cutSramPorts     : List CutBlackboxPort
  piBitKeysMsb     : Array (String × Nat)
  poBitKeysMsb     : Array (String × Nat)
  domainAudit      : Array ClockDomainAuditEntry

def elabFullCramAxi11548WithSramIcgs : IO FullChipIcgElab := do
  let pinPath ← if ← System.FilePath.pathExists "PIN.json"
    then pure "PIN.json" else pure "../lean_proof_q/PIN.json"
  let ctx ← loadSiliconDesignCtx "../vex-sim/lib/netlist/vex-redacted-clean.v"
    "Cells/tsmc_seq_wrappers.v" "Cells/tsmc_seq_wrappers_vendor_sync.v" "audit/flop_table.jsonl"
      pinPath
  let harness ← IO.ofExcept (buildCramAxiTopHarness ctx.rawDesign "H_cram_axi_11548")
  let designH ← IO.ofExcept (appendHarnessToDesign ctx.canonDesign tsmcLib harness.harnessVerilog)
  let (flatMod0, flatLib) ← IO.ofExcept (Hier.flattenDesign designH harness.harnessName tsmcLib {})
  let (cutMod, cutPorts) ← IO.ofExcept (cutBlackboxes flatMod0 flatLib)
  let icgs ← IO.ofExcept (extractIcgConns cutMod)
  let sigToVerilogExpr : Signal → LeanQbe.T.Examples.Cec.Netlist.Expr
    | .const b => .const [b] | .net nb => .bitSelect nb.name nb.bit
  let mut probePorts : List String := []
  let mut probeDecls : List NetDecl := []
  let mut probeAssigns : List AssignStmt := []
  let mut idx := 0
  for icg in icgs do
    for (tag, s) in [("cp", icg.CP), ("e", icg.E), ("te", icg.TE), ("q", icg.Q)] do
      let pname := s!"__chip_icg_probe_{idx}_{tag}"
      probePorts := probePorts ++ [pname]
      probeDecls := probeDecls ++ [{ name := pname, dir := some .output, range := none }]
      probeAssigns := probeAssigns ++ [{ lhs := .ident pname, rhs := sigToVerilogExpr s }]
    idx := idx + 1
  let probeMod : NetlistModule :=
    { cutMod with ports := cutMod.ports ++ probePorts, decls := cutMod.decls ++ probeDecls
                , assigns := cutMod.assigns ++ probeAssigns }
  let (nlProbe, report) ← IO.ofExcept (elaborateModuleMultiClock probeMod flatLib false)
  if nlProbe.flops.size != 11548 then
    throw <| IO.userError s!"expected 11548 elaborated flops, got {nlProbe.flops.size}"
  if !nlProbe.blackboxes.isEmpty then
    throw <| IO.userError s!"expected 0 uncut blackboxes, got {nlProbe.blackboxes.length}"
  let numRealPo := nlProbe.poSigs.size - probePorts.length
  let realPoSigs := nlProbe.poSigs.extract 0 numRealPo
  let probeSigs := nlProbe.poSigs.extract numRealPo nlProbe.poSigs.size
  let mut probeOutIds : Std.HashSet NetId := {}
  for s in probeSigs do for d in s.deps do probeOutIds := probeOutIds.insert d
  let drvByOut : Std.HashMap NetId CombNetDriver :=
    nlProbe.drivers.foldl (fun m d => m.insert d.outId d) {}
  let resolveProbe (pIdx : Nat) : Except String NetSig := do
    match probeSigs[pIdx]? with
    | some (.const b) => .ok (.const b)
    | some (.net id) =>
      match drvByOut.get? id with
      | some d =>
        match d.expr with
        | .const b => .ok (.const b) | .net x => .ok (.net x) | e =>
          .error s!"unexpected probe {repr e}"
      | none => .error s!"missing probe drv {id}"
    | none => .error s!"missing probe sig {pIdx}"
  let keptDrvs := nlProbe.drivers.filter fun d => !probeOutIds.contains d.outId
  let mut existingOutIds : Std.HashSet NetId := keptDrvs.foldl (fun s d => s.insert d.outId) {}
  let mut extraDrvs : List CombNetDriver := []
  let mut nextNetId := nlProbe.numNets
  for k in [:icgs.length] do
    let cpNs ← IO.ofExcept (resolveProbe (4 * k + 0))
    let eNs  ← IO.ofExcept (resolveProbe (4 * k + 1))
    let teNs ← IO.ofExcept (resolveProbe (4 * k + 2))
    let qNs  ← IO.ofExcept (resolveProbe (4 * k + 3))
    match qNs with
    | .net qId =>
      if !existingOutIds.contains qId then
        existingOutIds := existingOutIds.insert qId
        let orId := nextNetId; nextNetId := nextNetId + 1
        extraDrvs := extraDrvs ++
          [ { outId := orId, expr := .or (netSigToCombExpr eNs) (netSigToCombExpr teNs) }
          , { outId := qId,  expr := .and (netSigToCombExpr cpNs) (.net orId) } ]
    | _ => pure ()
  let sortedDrvs ← IO.ofExcept (topoSortDrivers (keptDrvs ++ extraDrvs))
  let nlBase : ElabNetlist :=
    { nlProbe with numNets := nextNetId, poSigs := realPoSigs, drivers := sortedDrvs }
  unless fastCheckElabWf nlBase do throw <| IO.userError "fastCheckElabWf failed on nlBase"
  let domains := nlBase.clockDomains
  if domains.size != 5 then throw <| IO.userError s!"expected 5 clock domains, got {domains.size}"
  let nlTicks := ticksToEnables nlBase domains
  unless fastCheckElabWf nlTicks do throw <| IO.userError "fastCheckElabWf failed on nlTicks"
  let (piKeys, poKeys) := collectPortBitKeysMsb cutMod
  let mut piNameById : Std.HashMap NetId String := {}
  for i in [0:min piKeys.size nlBase.piIds.size] do
    piNameById := piNameById.insert nlBase.piIds[i]! (piKeys[i]!).1
  let mut domAudit : Array ClockDomainAuditEntry := #[]
  for i in [0:domains.size] do
    let d := domains[i]!
    let clkNm :=
      match d.rootClock with
      | .net nid => piNameById.getD nid s!"net#{nid}"
      | .const b => s!"<const:{b}>"
    let polStr := match d.clkPol with | .posedge => "posedge" | .negedge => "negedge"
    domAudit := domAudit.push { domainIdx := i, clockRoot := clkNm, polarity := polStr
                              , elabCount := 0, flopTableCount := 0, exactMatch := true }
  return { nlTicks := nlTicks, report := report, domains := domains, cutSramPorts := cutPorts
         , piBitKeysMsb := piKeys, poBitKeysMsb := poKeys, domainAudit := domAudit }

/-! ## 3. Unified `11,548`-FF Bijective `RMap` (`VexCore 4,625` + `SocRMapRules 6,923`) -/

def medelegTags : Array String :=
  #["IAM", "IAF", "II", "LAM", "LAF", "SAM", "SAF", "EU", "ES", "IPF", "LPF", "SPF"]

def csrAddrs37Arr : Array Nat :=
  #[ 256, 260, 261, 320, 321, 322, 323, 324, 384
   , 768, 769, 770, 771, 772, 773, 832, 833, 834, 835, 836
   , 2496, 2816, 2818, 2944, 2946, 3008
   , 3072, 3074, 3200, 3202, 3264, 3520, 3857, 3858, 3859, 3860, 4032 ]

def stripRegSuffix (s : String) : String :=
  if s.endsWith "_reg" then String.ofList (s.toList.take (s.length - 4)) else s

def stripU (s : String) : String := if s.startsWith "u/" then (s.drop 2).toString else s

def stripVexPfx (s : String) : String :=
  if s.startsWith "VexRiscvAxi4/" then (s.drop "VexRiscvAxi4/".length).toString else s

def stripLaneInst (inst : String) : String :=
  let parts := inst.splitOn "/"
  match parts.reverse with
  | "f" :: uN :: rest =>
    if uN.startsWith "u" &&
      (uN.drop 1).toString.toNat?.isSome then String.intercalate "/" rest.reverse
    else String.intercalate "/" rest.reverse ++ "/" ++ uN
  | uN :: rest =>
    if uN.startsWith "u" &&
      (uN.drop 1).toString.toNat?.isSome then String.intercalate "/" rest.reverse
    else inst
  | _ => inst

def parseBracketBit? (k pfx : String) : Option Nat :=
  match k.dropPrefix? pfx with
  | none => none
  | some rest =>
    let s := rest.toString
    if s.endsWith "]" then (String.ofList s.toList.dropLast).toNat? else none

def parseVexHierFlopKeys (report : ClockTraceReport)
  : Except String (Std.HashMap Nat (String × Nat)) := do
  let rptArr := report.flops.toArray
  let mut vexIdxs : Array Nat := #[]
  let mut unwrapped : Array (String × Nat) := #[]
  for i in [0:rptArr.size] do
    let (orig, ln) := SocRMapRules.unwrapHarnessFlopInst rptArr[i]!.instName
    if (classifyNonCoreFlop orig).isNone then
      vexIdxs := vexIdxs.push i
      unwrapped := unwrapped.push (stripVexPfx orig, ln)
  let mut laneCount : Std.HashMap String Nat := {}
  for (orig, ln) in unwrapped do
    laneCount := laneCount.insert orig (max (laneCount.getD orig 0) (ln + 1))
  let mut claimed : Std.HashSet (String × Nat) := {}
  for (orig, _) in unwrapped do
    let nl := laneCount.getD orig 1
    let (base0, nums) := trailingNums orig
    let base := (stripSuffix? base0 "_").getD base0
    if nums.length == nl then
      for b in nums do claimed := claimed.insert (base, b)
    else if nums.length == 2 && nums[0]! ≥ nums[1]! && nums[0]! - nums[1]! + 1 == nl then
      for k in [0:nl] do claimed := claimed.insert (base, nums[0]! - k)
  let mut out : Std.HashMap Nat (String × Nat) := {}
  let mut seen : Std.HashSet (String × Nat) := {}
  for j in [0:unwrapped.size] do
    let (orig, ln) := unwrapped[j]!
    let nl := laneCount.getD orig 1
    let (base0, nums) := trailingNums orig
    let base := (stripSuffix? base0 "_").getD base0
    let cleanBase := stripRegSuffix base
    let key ←
      if nums.isEmpty then
        if nl == 1 then .ok (cleanBase,
          0) else .error s!"unexpected multi-lane scalar flop `{orig}`"
      else if nums.length == nl then .ok (cleanBase, nums.getD ln 0)
      else if nums.length == 2 && nums[0]! ≥ nums[1]! && nums[0]! - nums[1]! + 1 == nl then
        .ok (cleanBase, nums[0]! - ln)
      else if nums.length == 3 && nl == 4 then
        let a := nums[0]!; let b := nums[1]!; let c := nums[2]!
        let cand1? := if b ≥ c && b - c + 1 == 3 then some [a, b, b - 1, c] else none
        let cand2? := if a ≥ b && a - b + 1 == 3 then some [a, a - 1, b, c] else none
        match cand1?, cand2? with
        | some c1, _ =>
          if c1.all (fun x => !claimed.contains (base, x)) then .ok (cleanBase, c1.getD ln 0)
          else match cand2? with
            | some c2 => .ok (cleanBase, c2.getD ln 0)
            | none => .error s!"ambiguous `{orig}`"
        | none, some c2 => .ok (cleanBase, c2.getD ln 0)
        | none, none => .error s!"unrecognized 3-num MB4 `{orig}`"
      else .error s!"unrecognized flop pattern `{orig}`"
    if seen.contains key then .error s!"duplicate Vex flop key `{key}`"
    seen := seen.insert key
    out := out.insert vexIdxs[j]! key
  .ok out

def mapJtagRegKey (rk : String) : Option String := Id.run do
  let leaf := (rk.splitOn "/").getLastD rk
  for c in candidateSpecKeys leaf do
    match c with
    | "inputArea_target"                      => return some "vexCore.jtagTckPos.flowCcSrc.target"
    | "inputArea_data_last"                   =>
      return some "vexCore.jtagTckPos.flowCcSrc.data.last"
    | "inputArea_data_fragment"               =>
      return some "vexCore.jtagTckPos.flowCcSrc.data.fragment"
    | "buffers_0"                             =>
      return some "vexCore.debugAclk.jtagAclk.flowCcDst.buf0"
    | "buffers_1"                             =>
      return some "vexCore.debugAclk.jtagAclk.flowCcDst.buf1"
    | "outputArea_hit"                        =>
      return some "vexCore.debugAclk.jtagAclk.flowCcDst.hit"
    | "outputArea_flow_m2sPipe_valid"         =>
      return some "vexCore.debugAclk.jtagAclk.flowCcDst.m2sValid"
    | "outputArea_flow_m2sPipe_payload_last"  =>
      return some "vexCore.debugAclk.jtagAclk.flowCcDst.m2sPayload.last"
    | "outputArea_flow_m2sPipe_payload_fragment" =>
      return some "vexCore.debugAclk.jtagAclk.flowCcDst.m2sPayload.fragment"
    | "system_rsp_valid"                      => return some "vexCore.debugAclk.jtagAclk.rsp.valid"
    | "system_rsp_payload_error"              => return some "vexCore.debugAclk.jtagAclk.rsp.error"
    | "jtag_tap_bypass"                       => return some "vexCore.jtagTckPos.tap.bypass"
    | "jtag_tap_tdoUnbufferd_regNext"         => return some "vexCore.jtagTckNeg.tdoReg"
    | "jtag_writeArea_data"                   => return some "vexCore.jtagTckPos.tap.writeData"
    | "jtag_writeArea_valid"                  => return some "vexCore.jtagTckPos.tap.writeValid"
    | _ =>
      if let some rest :=
        c.dropPrefix? "system_rsp_payload_data["
          then return some s!"vexCore.debugAclk.jtagAclk.rsp.data[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_tap_fsm_state["
          then return some s!"vexCore.jtagTckPos.tap.fsmState[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_tap_instruction["
          then return some s!"vexCore.jtagTckPos.tap.instruction[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_tap_instructionShift["
          then return some s!"vexCore.jtagTckPos.tap.instructionShift[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_idcodeArea_shifter["
          then return some s!"vexCore.jtagTckPos.tap.idcodeShifter[{rest}"
      else if let some rest :=
        c.dropPrefix? "jtag_readArea_full_shifter["
          then return some s!"vexCore.jtagTckPos.tap.readShifter[{rest}"
  return none

def mapIcacheFlopKey (k : String) : Except String String := do
  let leaf := (k.splitOn "/").getLastD k
  if leaf == "decodeStage_hit_error_reg" then return "decode.hitError"
  if leaf == "decodeStage_hit_valid_reg" then return "decode.hitValid"
  if leaf == "decodeStage_mmuRsp_allowExecute_reg" then return "decode.mmu.tlb.allowExec"
  if leaf == "decodeStage_mmuRsp_exception_reg" then return "decode.mmu.tlb.exception"
  if leaf == "decodeStage_mmuRsp_isPaging_reg" then return "decode.mmu.tlb.isPaging"
  if leaf == "decodeStage_mmuRsp_refilling_reg" then return "decode.mmu.tlb.refilling"
  if leaf == "lineLoader_cmdSent_reg" then return "loader.cmdSent"
  if leaf == "lineLoader_flushPending_reg" then return "loader.flushPending"
  if leaf == "lineLoader_hadError_reg" then return "loader.hadError"
  if leaf == "lineLoader_valid_reg" then return "loader.valid"
  if leaf == "u_zz_when_InstructionCache_l342_reg" then return "loader.flushReadyPrev"
  if let some b := parseBracketBit? leaf "decodeStage_mmuRsp_physicalAddress_reg_[" then
    if b < 12 then return s!"decode.mmu.pageOff[{b}]"
    else return s!"decode.mmu.tlb.ppn[{b - 12}]"
  if let some rest :=
    leaf.dropPrefix? "io_cpu_fetch_data_regNextWhen_reg_[" then return s!"decode.fetchData[{rest}"
  if let some rest :=
    leaf.dropPrefix? "lineLoader_flushCounter_reg_[" then return s!"loader.flushCounter[{rest}"
  if let some rest :=
    leaf.dropPrefix? "lineLoader_wayToAllocate_value_reg_["
      then return s!"loader.wayToAllocate[{rest}"
  if let some rest :=
    leaf.dropPrefix? "lineLoader_wordIndex_reg_[" then return s!"loader.wordIndex[{rest}"
  if let some b := parseBracketBit? leaf "lineLoader_address_reg_[" then
    if b ≥ 5 then return s!"loader.lineAddr[{b - 5}]"
  .error s!"unmapped InstructionCache flop: {k}"

def mapDataCacheFlopKey (k : String) : Except String String := do
  let rk := (k.splitOn "/").getLastD k
  if rk == "stageA_request_wr_reg"           then return "stageA.req.wr"
  if rk == "stageA_request_isLrsc_reg"       then return "stageA.req.isLrsc"
  if rk == "stageA_request_isAmo_reg"        then return "stageA.req.isAmo"
  if rk == "stageA_request_amoCtrl_swap_reg" then return "stageA.req.amoSwap"
  if let some b :=
    parseBracketBit? rk "stageA_request_size_reg_[" then return s!"stageA.req.size[{b}]"
  if let some b :=
    parseBracketBit? rk "stageA_request_amoCtrl_alu_reg_[" then return s!"stageA.req.amoAlu[{b}]"
  if let some b := parseBracketBit? rk "stageA_mask_reg_[" then return s!"stageA.mask[{b}]"
  if let some b :=
    parseBracketBit? rk "stage0_dataColisions_regNextWhen_reg_["
      then return s!"stageA.collisions[{b}]"
  if rk == "stageB_mmuRsp_isIoAccess_reg" then return "stageBMmu.isIoAccess"
  if rk == "stageB_mmuRsp_isPaging_reg"   then return "stageBMmu.isPaging"
  if rk == "stageB_mmuRsp_allowRead_reg"  then return "stageBMmu.allowRead"
  if rk == "stageB_mmuRsp_allowWrite_reg" then return "stageBMmu.allowWrite"
  if rk == "stageB_mmuRsp_exception_reg"  then return "stageBMmu.exception"
  if rk == "stageB_mmuRsp_refilling_reg"  then return "stageBMmu.refilling"
  if let some b :=
    parseBracketBit? rk "stageB_mmuRsp_physicalAddress_reg_["
      then return s!"stageBMmu.physicalAddress[{b}]"
  for w in [0:4] do
    if let some b :=
      parseBracketBit? rk s!"stageB_dataReadRsp_{w}_reg_[" then return s!"stageB.ways[{w}][{b}]"
    if rk == s!"stageB_tagsReadRsp_{w}_error_reg" then return s!"stageB.tagErrs[{w}]"
  if rk == "stageB_request_wr_reg"           then return "stageB.req.wr"
  if rk == "stageB_request_isLrsc_reg"       then return "stageB.req.isLrsc"
  if rk == "stageB_request_isAmo_reg"        then return "stageB.req.isAmo"
  if rk == "stageB_request_amoCtrl_swap_reg" then return "stageB.req.amoSwap"
  if let some b :=
    parseBracketBit? rk "stageB_request_size_reg_[" then return s!"stageB.req.size[{b}]"
  if let some b :=
    parseBracketBit? rk "stageB_request_amoCtrl_alu_reg_[" then return s!"stageB.req.amoAlu[{b}]"
  if let some b :=
    parseBracketBit? rk "stageB_dataColisions_reg_[" then return s!"stageB.collisions[{b}]"
  if rk == "stageB_unaligned_reg" then return "stageB.unaligned"
  if let some b :=
    parseBracketBit? rk "stageB_waysHitsBeforeInvalidate_reg_[" then return s!"stageB.waysHits[{b}]"
  if let some b := parseBracketBit? rk "stageB_mask_reg_[" then return s!"stageB.mask[{b}]"
  if let some b :=
    parseBracketBit? rk "stageB_amo_resultReg_reg_[" then return s!"ctrl.amoResultReg[{b}]"
  if rk == "stageB_amo_internal_resultRegValid_reg" then return "ctrl.amoResultValid"
  if rk == "stageB_flusher_waitDone_reg" then return "ctrl.flusherWaitDone"
  if let some b :=
    parseBracketBit? rk "stageB_flusher_counter_reg_[" then return s!"ctrl.flusherCounter[{b}]"
  if rk == "stageB_flusher_start_reg"   then return "ctrl.flusherStart"
  if rk == "stageB_lrSc_reserved_reg"   then return "ctrl.lrScReserved"
  if rk == "memCmdSent_reg"             then return "ctrl.memCmdSent"
  if rk == "loader_valid_reg"           then return "ctrl.loaderValid"
  if let some b :=
    parseBracketBit? rk "loader_counter_value_reg_[" then return s!"ctrl.loaderCounter[{b}]"
  if let some b :=
    parseBracketBit? rk "loader_waysAllocator_reg_[" then return s!"ctrl.loaderWays[{b}]"
  if rk == "loader_error_reg"           then return "ctrl.loaderError"
  if rk == "loader_valid_regNext_reg"   then return "ctrl.loaderValidPrev"
  .error s!"unmapped DataCache flop: `{k}`"

def vexDebugFlopKey (f : ElabFlop) (tf : TracedFlop) : String × Nat :=
  let qn := stripVexPfx (stripU tf.qBit.name)
  let instNoU := stripVexPfx (stripU (stripLaneInst f.instName))
  if qn.startsWith "__flop_q_" || qn.startsWith "net" || qn.startsWith "u/n" ||
    qn.startsWith "o_resetOut" then
    let (stem, nums) := trailingNums instNoU
    let field :=
      if stem.endsWith "_reg_" then String.ofList (stem.toList.take (stem.length - 5))
      else if stem.endsWith "_reg" then String.ofList (stem.toList.take (stem.length - 4))
      else stem
    (field, nums.reverse.headD 0)
  else if qn.endsWith "_" && tf.qBit.bit == 0 then
    let (stem, nums) := trailingNums qn
    match nums.reverse with
    | b :: _ =>
      let f0 :=
        if stem.endsWith "_" then String.ofList (stem.toList.take (stem.length - 1)) else stem
      (f0, b)
    | [] => (qn, 0)
  else
    let qClean := if qn.startsWith "n_zz_" then ("u_zz_" ++ (qn.drop 5).toString) else qn
    (qClean, tf.qBit.bit)

def mapDebugPluginStateName (raw : String × Nat) : String :=
  let (nm, b) := raw
  if nm == "debug_resetOut" || nm == "DebugPlugin_resetIt_regNext" then "resetItRegNext"
  else if nm == "DebugPlugin_resetIt" then "resetIt"
  else if nm == "DebugPlugin_haltedByBreak" then "haltedByBreak"
  else if nm == "DebugPlugin_isPipBusy" then "isPipBusy"
  else if nm == "debug_bus_cmd_fire_regNext" then "busCmdFireReg"
  else if nm == "u_zz_when_DebugPlugin_l257" then "readDataLoSel"
  else if nm == "DebugPlugin_debugUsed" then "debugUsed"
  else if nm == "DebugPlugin_disableEbreak" then "disableEbreak"
  else if nm == "DebugPlugin_godmode" then "godmode"
  else if nm == "DebugPlugin_haltIt" then "haltIt"
  else if nm == "DebugPlugin_stepIt" then "stepIt"
  else if nm == "debug_bus_rsp_data" ||
    nm == "DebugPlugin_busReadDataReg" then s!"busReadDataReg[{b}]"
  else if nm.startsWith "DebugPlugin_hardwareBreakpoints_" then
    let rest := (nm.drop "DebugPlugin_hardwareBreakpoints_".length).toString
    match rest.splitOn "_" with
    | [way, "pc"]    => s!"breakpoints[{way}].pcHi[{b}]"
    | [way, "valid"] => s!"breakpoints[{way}].valid"
    | _ => s!"{nm}[{b}]"
  else nm

def resolveVexDirectStateBit (path : List String) (b : Nat) : Except String (String × Nat) :=
  match path with
  | ["debugAclk", "inject", "injectFsm"]   => .ok ("switch_Fetcher_l365", b)
  | ["debugAclk", "inject", "stepInhibit"] => .ok ("u_zz_3", 0)
  | ["debugAclk", "inject",
    "injectInst"]  => .ok ("IBusCachedPlugin_injectionPort_payload_regNext", b)
  | ["cpuAclk", "fetch", "booted"]    => .ok ("IBusCachedPlugin_fetchPc_booted", 0)
  | ["cpuAclk", "fetch", "inc"]       => .ok ("IBusCachedPlugin_fetchPc_inc", 0)
  | ["cpuAclk", "fetch", "pcReg"]     => .ok ("IBusCachedPlugin_fetchPc_pcReg", b)
  | ["cpuAclk", "fetch",
    "s1InValid"] => .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_input_valid_1", 0)
  | ["cpuAclk", "fetch",
    "s2Valid"]   => .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_output_m2sPipe_valid", 0)
  | ["cpuAclk", "fetch",
    "s2Pc"]      => .ok ("u_zz_IBusCachedPlugin_iBusRsp_stages_1_output_m2sPipe_payload", b)
  | ["cpuAclk", "decomp", "decodePc"]      => .ok ("IBusCachedPlugin_decodePc_pcReg", b)
  | ["cpuAclk", "decomp", "bufData"]       => .ok ("IBusCachedPlugin_decompressor_bufferData", b)
  | ["cpuAclk", "decomp", "bufValid"]      => .ok ("IBusCachedPlugin_decompressor_bufferValid", 0)
  | ["cpuAclk", "decomp",
    "bufValidLatch"] => .ok ("IBusCachedPlugin_decompressor_bufferValidLatch", 0)
  | ["cpuAclk", "decomp",
    "throw2Latch"]   => .ok ("IBusCachedPlugin_decompressor_throw2BytesLatch", 0)
  | ["cpuAclk", "decomp", "throw2Reg"]     => .ok ("IBusCachedPlugin_decompressor_throw2BytesReg",
    0)
  | ["cpuAclk", "stages", "ex", "valid"] => .ok ("execute_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "ex", "pc"]    => .ok ("decode_to_execute_PC", b)
  | ["cpuAclk", "stages", "ex", "inst"]  => .ok ("decode_to_execute_INSTRUCTION", b)
  | ["cpuAclk", "stages", "ex", "isRvc"] => .ok ("decode_to_execute_IS_RVC", 0)
  | ["cpuAclk", "stages", "ex", "rs1"]   => .ok ("decode_to_execute_RS1", b)
  | ["cpuAclk", "stages", "ex", "rs2"]   => .ok ("decode_to_execute_RS2", b)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "aluBwCtrl"]     => .ok ("decode_to_execute_ALU_BITWISE_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl", "aluCtrl"]       => .ok ("decode_to_execute_ALU_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl", "branchCtrl"]    => .ok ("decode_to_execute_BRANCH_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "bypEx"]         => .ok ("decode_to_execute_BYPASSABLE_EXECUTE_STAGE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "csrRdOp"]       => .ok ("decode_to_execute_CSR_READ_OPCODE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "csrWrOp"]       => .ok ("decode_to_execute_CSR_WRITE_OPCODE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "doEbreak"]      => .ok ("decode_to_execute_DO_EBREAK", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "isRs1Signed"]   => .ok ("decode_to_execute_IS_RS1_SIGNED",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl", "isRs2Signed"]   => .ok ("decode_to_execute_IS_RS2_SIGNED",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl", "isSfenceVma"]   => .ok ("decode_to_execute_IS_SFENCE_VMA",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "isSfenceVma2"]  => .ok ("decode_to_execute_IS_SFENCE_VMA2", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "memAmo"]        => .ok ("decode_to_execute_MEMORY_AMO", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "memForceCons"]  => .ok ("decode_to_execute_MEMORY_FORCE_CONSTISTENCY", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "memMgmt"]       => .ok ("decode_to_execute_MEMORY_MANAGMENT", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "predBranched"]  => .ok ("decode_to_execute_PREDICTION_HAD_BRANCHED2", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "src1Ctrl"]      => .ok ("decode_to_execute_SRC1_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl", "src2Ctrl"]      => .ok ("decode_to_execute_SRC2_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "src2ForceZero"] => .ok ("decode_to_execute_SRC2_FORCE_ZERO", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "srcLessUns"]    => .ok ("decode_to_execute_SRC_LESS_UNSIGNED", 0)
  | ["cpuAclk", "stages", "ex", "ctrl",
    "srcUseSubLess"] => .ok ("decode_to_execute_SRC_USE_SUB_LESS", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem",
    "bypMem"]    => .ok ("decode_to_execute_BYPASSABLE_MEMORY_STAGE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "isCsr"]     => .ok ("decode_to_execute_IS_CSR", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "isDiv"]     => .ok ("decode_to_execute_IS_DIV", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "shiftCtrl"] => .ok ("decode_to_execute_SHIFT_CTRL",
    b)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "envCtrl"] => .ok ("decode_to_execute_ENV_CTRL", b)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb", "isAes"]   => .ok ("decode_to_execute_IS_AES",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb", "isMul"]   => .ok ("decode_to_execute_IS_MUL",
    0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "memEn"]   => .ok ("decode_to_execute_MEMORY_ENABLE", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "memLrsc"] => .ok ("decode_to_execute_MEMORY_LRSC", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "memWr"]   => .ok ("decode_to_execute_MEMORY_WR", 0)
  | ["cpuAclk", "stages", "ex", "ctrl", "mem", "wb",
    "rfWe"]    => .ok ("decode_to_execute_REGFILE_WRITE_VALID", 0)
  | ["cpuAclk", "stages", "mem", "valid"]          => .ok ("memory_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "mem", "pc"]             => .ok ("execute_to_memory_PC", b)
  | ["cpuAclk", "stages", "mem", "inst", "rd"]       => .ok ("execute_to_memory_INSTRUCTION", b + 7)
  | ["cpuAclk", "stages", "mem", "inst", "funct3"]   => .ok ("execute_to_memory_INSTRUCTION",
    b + 12)
  | ["cpuAclk", "stages", "mem", "inst", "opLo2"]    => .ok ("execute_to_memory_INSTRUCTION",
    b + 26)
  | ["cpuAclk", "stages", "mem", "inst", "xretPriv"] => .ok ("execute_to_memory_INSTRUCTION",
    b + 28)
  | ["cpuAclk", "stages", "mem", "inst", "hi2"]      => .ok ("execute_to_memory_INSTRUCTION",
    b + 30)
  | ["cpuAclk", "stages", "mem", "rs1"]            => .ok ("execute_to_memory_RS1", b)
  | ["cpuAclk", "stages", "mem", "branchDo"]       => .ok ("execute_to_memory_BRANCH_DO", 0)
  | ["cpuAclk", "stages", "mem", "rfData"]         => .ok ("execute_to_memory_REGFILE_WRITE_DATA",
    b)
  | ["cpuAclk", "stages", "mem",
    "storeData"]      => .ok ("execute_to_memory_MEMORY_STORE_DATA_RF", b)
  | ["cpuAclk", "stages", "mem", "shiftRight"]     => .ok ("execute_to_memory_SHIFT_RIGHT", b)
  | ["cpuAclk", "stages", "mem", "branchCalcHi31"] => .ok ("execute_to_memory_BRANCH_CALC", b + 1)
  | ["cpuAclk", "stages", "mem", "ctrl",
    "bypMem"]    => .ok ("execute_to_memory_BYPASSABLE_MEMORY_STAGE", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "isCsr"]     => .ok ("execute_to_memory_IS_CSR", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "isDiv"]     => .ok ("execute_to_memory_IS_DIV", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "shiftCtrl"] => .ok ("execute_to_memory_SHIFT_CTRL", b)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "envCtrl"] => .ok ("execute_to_memory_ENV_CTRL", b)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "isAes"]   => .ok ("execute_to_memory_IS_AES", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "isMul"]   => .ok ("execute_to_memory_IS_MUL", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb",
    "memEn"]   => .ok ("execute_to_memory_MEMORY_ENABLE", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "memLrsc"] => .ok ("execute_to_memory_MEMORY_LRSC",
    0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb", "memWr"]   => .ok ("execute_to_memory_MEMORY_WR", 0)
  | ["cpuAclk", "stages", "mem", "ctrl", "wb",
    "rfWe"]    => .ok ("execute_to_memory_REGFILE_WRITE_VALID", 0)
  | ["cpuAclk", "stages", "wb", "valid"]     => .ok ("writeBack_arbitration_isValid", 0)
  | ["cpuAclk", "stages", "wb", "pc"]        => .ok ("memory_to_writeBack_PC", b)
  | ["cpuAclk", "stages", "wb", "inst", "rd"]       => .ok ("memory_to_writeBack_INSTRUCTION",
    b + 7)
  | ["cpuAclk", "stages", "wb", "inst", "funct3"]   => .ok ("memory_to_writeBack_INSTRUCTION",
    b + 12)
  | ["cpuAclk", "stages", "wb", "inst", "xretPriv"] => .ok ("memory_to_writeBack_INSTRUCTION",
    b + 28)
  | ["cpuAclk", "stages", "wb", "rfData"]    => .ok ("memory_to_writeBack_REGFILE_WRITE_DATA", b)
  | ["cpuAclk", "stages", "wb", "storeData"] => .ok ("memory_to_writeBack_MEMORY_STORE_DATA_RF", b)
  | ["cpuAclk", "stages", "wb", "ctrl", "envCtrl"] => .ok ("memory_to_writeBack_ENV_CTRL", b)
  | ["cpuAclk", "stages", "wb", "ctrl", "isAes"]   => .ok ("memory_to_writeBack_IS_AES", 0)
  | ["cpuAclk", "stages", "wb", "ctrl", "isMul"]   => .ok ("memory_to_writeBack_IS_MUL", 0)
  | ["cpuAclk", "stages", "wb", "ctrl", "memEn"]   => .ok ("memory_to_writeBack_MEMORY_ENABLE", 0)
  | ["cpuAclk", "stages", "wb", "ctrl", "memLrsc"] => .ok ("memory_to_writeBack_MEMORY_LRSC", 0)
  | ["cpuAclk", "stages", "wb", "ctrl", "memWr"]   => .ok ("memory_to_writeBack_MEMORY_WR", 0)
  | ["cpuAclk", "stages", "wb", "ctrl",
    "rfWe"]    => .ok ("memory_to_writeBack_REGFILE_WRITE_VALID", 0)
  | ["cpuAclk", "stages", "ptwShare", "mem"] => .ok ("execute_to_memory_IS_DBUS_SHARING", 0)
  | ["cpuAclk", "stages", "ptwShare", "wb"]  => .ok ("memory_to_writeBack_IS_DBUS_SHARING", 0)
  | ["cpuAclk", "regFile", "bootX0Clr"]        => .ok ("u_zz_2", 0)
  | ["cpuAclk", "regFile", "wbBuf", "valid"]   => .ok ("HazardSimplePlugin_writeBackBuffer_valid",
    0)
  | ["cpuAclk", "regFile", "wbBuf",
    "address"] => .ok ("HazardSimplePlugin_writeBackBuffer_payload_address", b)
  | ["cpuAclk", "regFile", "wbBuf",
    "data"]    => .ok ("HazardSimplePlugin_writeBackBuffer_payload_data", b)
  | ["cpuAclk", "regFile", "regFile", rIdx]    => .ok (s!"RegFilePlugin_regFile_reg_{rIdx}_", b)
  | ["cpuAclk", "mulDiv", "div", "rs2"]         => .ok ("memory_DivPlugin_rs2", b)
  | ["cpuAclk", "mulDiv", "div", "rs1"]         => .ok ("memory_DivPlugin_rs1", b)
  | ["cpuAclk", "mulDiv", "div", "divResult"]   => .ok ("memory_DivPlugin_div_result", b)
  | ["cpuAclk", "mulDiv", "div", "needRevert"]  => .ok ("memory_DivPlugin_div_needRevert", 0)
  | ["cpuAclk", "mulDiv", "div", "divDone"]     => .ok ("memory_DivPlugin_div_done", 0)
  | ["cpuAclk", "mulDiv", "div", "counter"]     => .ok ("memory_DivPlugin_div_counter_value", b)
  | ["cpuAclk", "mulDiv", "div", "accumulator"] => .ok ("memory_DivPlugin_accumulator", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulHH"] => .ok ("execute_to_memory_MUL_HH", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulHL"] => .ok ("execute_to_memory_MUL_HL", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulLH"] => .ok ("execute_to_memory_MUL_LH", b)
  | ["cpuAclk", "mulDiv", "mulStage1", "mulLL"] => .ok ("execute_to_memory_MUL_LL", b)
  | ["cpuAclk", "mulDiv", "mulWb", "mulLow"]    => .ok ("memory_to_writeBack_MUL_LOW", b)
  | ["cpuAclk", "mulDiv", "mulWb", "mulHH"]     => .ok ("memory_to_writeBack_MUL_HH", b)
  | ["cpuAclk", "aesZkn", "romOut"]  => .ok ("memory_AesZknPlugin_rom_storage/data", b)
  | ["cpuAclk", "aesZkn", "m2wCalc"] => .ok ("memory_to_writeBack_CALC", b)
  | ["cpuAclk", "csrTrap", "file", "privilege"]       => .ok ("u_zz_CsrPlugin_privilege", b)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mpp"]  => .ok ("CsrPlugin_mstatus_MPP", b)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "spp"]  => .ok ("CsrPlugin_sstatus_SPP", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mie"]  => .ok ("CsrPlugin_mstatus_MIE", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mpie"] => .ok ("CsrPlugin_mstatus_MPIE", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "sie"]  => .ok ("CsrPlugin_sstatus_SIE", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "spie"] => .ok ("CsrPlugin_sstatus_SPIE", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mxr"]  => .ok ("MmuPlugin_status_mxr", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "sum"]  => .ok ("MmuPlugin_status_sum", 0)
  | ["cpuAclk", "csrTrap", "file", "mstatus", "mprv"] => .ok ("MmuPlugin_status_mprv", 0)
  | ["cpuAclk", "csrTrap", "file", "satp", "mode"]    => .ok ("MmuPlugin_satp_mode", 0)
  | ["cpuAclk", "csrTrap", "file", "satp", "asid"]    => .ok ("MmuPlugin_satp_asid", b)
  | ["cpuAclk", "csrTrap", "file", "satp", "ppn"]     => .ok ("MmuPlugin_satp_ppn", b)
  | ["cpuAclk", "csrTrap", "file",
    "medeleg"]         => .ok (s!"CsrPlugin_medeleg_{medelegTags[b]!}", 0)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "tvecBase"]  => .ok ("CsrPlugin_mtvec_base", b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "tvecMode"]  => .ok ("CsrPlugin_mtvec_mode", b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "epc"]       => .ok ("CsrPlugin_mepc", b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "causeIrq"]  => .ok ("CsrPlugin_mcause_interrupt", 0)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "causeCode"] => .ok ("CsrPlugin_mcause_exceptionCode",
    b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "tval"]      => .ok ("CsrPlugin_mtval", b)
  | ["cpuAclk", "csrTrap", "file", "mTrap", "scratch"]   => .ok ("CsrPlugin_mscratch", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "tvecBase"]  => .ok ("CsrPlugin_stvec_base", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "tvecMode"]  => .ok ("CsrPlugin_stvec_mode", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "epc"]       => .ok ("CsrPlugin_sepc", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "causeIrq"]  => .ok ("CsrPlugin_scause_interrupt", 0)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "causeCode"] => .ok ("CsrPlugin_scause_exceptionCode",
    b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "tval"]      => .ok ("CsrPlugin_stval", b)
  | ["cpuAclk", "csrTrap", "file", "sTrap", "scratch"]   => .ok ("CsrPlugin_sscratch", b)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs",
    "extIrqPending"] => .ok ("externalInterruptArray_regNext", b)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs",
    "mExtIrqMask"]   => .ok ("u_zz_CsrPlugin_csrMapping_readDataInit", b)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs",
    "sExtIrqMask"]   => .ok ("u_zz_CsrPlugin_csrMapping_readDataInit_1", b)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "mideleg"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_mideleg_SS"
      | 1 => "CsrPlugin_mideleg_ST"
      | _ => "CsrPlugin_mideleg_SE"), 0)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "mie"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_mie_MSIE"
      | 1 => "CsrPlugin_mie_MTIE"
      | _ => "CsrPlugin_mie_MEIE"), 0)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "mip"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_mip_MSIP"
      | 1 => "CsrPlugin_mip_MTIP"
      | _ => "CsrPlugin_mip_MEIP"), 0)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "sie"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_sie_SSIE"
      | 1 => "CsrPlugin_sie_STIE"
      | _ => "CsrPlugin_sie_SEIE"), 0)
  | ["cpuAclk", "csrTrap", "file", "irqCsrs", "sip"] =>
    .ok ((match b with
      | 0 => "CsrPlugin_sip_SSIP"
      | 1 => "CsrPlugin_sip_STIP"
      | 2 => "CsrPlugin_sip_SEIP_SOFT"
      | _ => "CsrPlugin_sip_SEIP_INPUT"), 0)
  | ["cpuAclk", "csrTrap", "file", "misa", "base"]  => .ok ("CsrPlugin_misa_base", b)
  | ["cpuAclk", "csrTrap", "file", "misa", "ext"]   => .ok ("CsrPlugin_misa_extensions", b)
  | ["cpuAclk", "csrTrap", "file", "mcycle"]        => .ok ("CsrPlugin_mcycle", b)
  | ["cpuAclk", "csrTrap", "file", "minstret"]      => .ok ("CsrPlugin_minstret", b)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq",
    "valid"]       => .ok ("CsrPlugin_interrupt_valid", 0)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq",
    "targetPrivM"] => .ok ("CsrPlugin_interrupt_targetPrivilege", 1)
  | ["cpuAclk", "csrTrap", "micro", "pendingIrq",
    "code"]        => .ok ("CsrPlugin_interrupt_code", b + 1)
  | ["cpuAclk", "csrTrap", "micro",
    "wfiWake"]                   => .ok ("execute_CsrPlugin_wfiWake", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "excValids"] =>
    .ok (match b with
      | 0 => "CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_decode"
      | 1 => "CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_execute"
      | 2 => "CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_memory"
      | _ => "CsrPlugin_exceptionPortCtrl_exceptionValidsRegs_writeBack", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe",
    "excCode"]      => .ok ("CsrPlugin_exceptionPortCtrl_exceptionContext_code", b)
  | ["cpuAclk", "csrTrap", "micro", "excPipe",
    "excBadAddr"]   => .ok ("CsrPlugin_exceptionPortCtrl_exceptionContext_badAddr", b)
  | ["cpuAclk", "csrTrap", "micro", "excPipe", "hadException"] => .ok ("CsrPlugin_hadException", 0)
  | ["cpuAclk", "csrTrap", "micro", "excPipe",
    "libPcValids"]  => .ok (s!"CsrPlugin_pipelineLiberator_pcValids_{b}", 0)
  | ["cpuAclk", "csrTrap", "micro",
    "csrDecOh"]                => .ok (s!"execute_CsrPlugin_csr_{csrAddrs37Arr[b]!}", 0)
  | ["cpuAclk", "csrTrap", "micro",
    "pipelinedRead"]           => .ok ("execute_to_memory_PIPELINED_CSR_READ", b)
  | ["cpuAclk", "mmu", "ptw", "state"]        => .ok ("MmuPlugin_shared_state_1", b)
  | ["cpuAclk", "mmu", "ptw", "portSortedOh"] => .ok ("MmuPlugin_shared_portSortedOh", b)
  | ["cpuAclk", "mmu", "ptw", "vpn1"]         => .ok ("MmuPlugin_shared_vpn_1", b)
  | ["cpuAclk", "mmu", "ptw", "vpn0"]         => .ok ("MmuPlugin_shared_vpn_0", b)
  | ["cpuAclk", "mmu", "ptw", "ptePpn1"]      => .ok ("MmuPlugin_shared_pteBuffer_PPN1", b)
  | ["cpuAclk", "mmu", "ptw", "ptePpn0"]      => .ok ("MmuPlugin_shared_pteBuffer_PPN0", b)
  | ["cpuAclk", "mmu", "ptw", "rsp", "valid"] => .ok ("MmuPlugin_shared_dBusRspStaged_valid", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp",
    "error"] => .ok ("MmuPlugin_shared_dBusRspStaged_payload_error", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp",
    "redo"]  => .ok ("MmuPlugin_shared_dBusRspStaged_payload_redo", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "v"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 0)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "r"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 1)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "w"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 2)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "x"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 3)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "u"]    => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", 4)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "ppn0"] => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", b + 10)
  | ["cpuAclk", "mmu", "ptw", "rsp", "pte",
    "ppn1"] => .ok ("MmuPlugin_shared_dBusRspStaged_payload_data", b + 20)
  | ["cpuAclk", "mmu", "itlb", "entryToReplace"] => .ok ("MmuPlugin_ports_0_entryToReplace_value",
    b)
  | ["cpuAclk", "mmu", "dtlb", "entryToReplace"] => .ok ("MmuPlugin_ports_1_entryToReplace_value",
    b)
  | ["cpuAclk", "mmu", bank, "ways", w, "tag", fld] =>
    let pIdx := if bank == "itlb" then 0 else 1
    let pfx := s!"MmuPlugin_ports_{pIdx}_cache_{w}_"
    match fld with
    | "valid" => .ok (s!"{pfx}valid", 0) | "superPage" => .ok (s!"{pfx}superPage", 0)
    | "vpn1"  => .ok (s!"{pfx}virtualAddress_1", b) | "vpn0" => .ok (s!"{pfx}virtualAddress_0", b)
    | _ => .error s!"unmapped TLB tag {path}"
  | ["cpuAclk", "mmu", bank, "ways", w, fld] =>
    let pIdx := if bank == "itlb" then 0 else 1
    let pfx := s!"MmuPlugin_ports_{pIdx}_cache_{w}_"
    match fld with
    | "exception" => .ok (s!"{pfx}exception", 0) | "allowExecute" => .ok (s!"{pfx}allowExecute", 0)
    | "allowWrite" => .ok (s!"{pfx}allowWrite", 0) | "allowRead" => .ok (s!"{pfx}allowRead", 0)
    | "allowUser" => .ok (s!"{pfx}allowUser", 0)
    | "ppn1" => .ok (s!"{pfx}physicalAddress_1", b) | "ppn0" => .ok (s!"{pfx}physicalAddress_0", b)
    | _ => .error s!"unmapped TLB way {path}"
  | ["cpuAclk", "dbusAxi", "m2s",
    "valid"]             => .ok ("toplevel_dataCache_1_io_mem_cmd_rValid", 0)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "wr"]      => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_wr", 0)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "address"] => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_address", b)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "data"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_data", b)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "mask"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_mask", b)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "size"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_size", b)
  | ["cpuAclk", "dbusAxi", "m2s", "payload",
    "last"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_rData_last", 0)
  | ["cpuAclk", "dbusAxi", "s2m",
    "valid"]             => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rValid", 0)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "wr"]      => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_wr", 0)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "address"] => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_address", b)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "data"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_data", b)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "mask"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_mask", b)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "size"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_size", b)
  | ["cpuAclk", "dbusAxi", "s2m", "payload",
    "last"]    => .ok ("toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_last", 0)
  | ["cpuAclk", "dbusAxi", "pendingWrites"] => .ok ("u_zz_dBus_cmd_ready", b)
  | ["cpuAclk", "dbusAxi", "inBurst"]       => .ok ("u_zz_4", 0)
  | ["cpuAclk", "dbusAxi", "forkAddrEn"]    => .ok ("u_zz_when_Stream_l992_2", 0)
  | ["cpuAclk", "dbusAxi", "forkDataEn"]    => .ok ("u_zz_when_Stream_l992_3", 0)
  | ["cpuAclk", "dbusAxi", "rsp", "valid"]  => .ok ("dBus_rsp_regNext_valid", 0)
  | ["cpuAclk", "dbusAxi", "rsp", "error"]  => .ok ("dBus_rsp_regNext_payload_error", 0)
  | ["cpuAclk", "dbusAxi", "rsp", "data"]   => .ok ("dBus_rsp_regNext_payload_data", b)
  | _ => .error s!"resolveVexDirectStateBit: unmapped {path}[{b}]"

def buildFull11548RMap (e : FullChipIcgElab) : Except String (Array Nat × RMap) := do
  let stNames  := qtypeBitNamesLsb "" Baochip1xState
  let stLeaves := flattenLeafBitPathsArr Baochip1xState
  let mut specIdxOfName : Std.HashMap String Nat := {}
  for i in [0:stNames.size] do specIdxOfName := specIdxOfName.insert stNames[i]! i

  let mut leafOfVexHierKey : Std.HashMap (String × Nat) (List String × Nat) := {}
  for i in [0:stLeaves.size] do
    let (lp, b) := stLeaves[i]!
    match lp with
    | "vexCore" :: rest =>
      let isDirect :=
        match rest with
        | "cpuAclk" :: "icache" :: _ | "cpuAclk" :: "dcache" :: _ => false
        | "cpuAclk" :: _ => true
        | "debugAclk" :: "inject" :: _ => true
        | _ => false
      if isDirect then
        let hk ← resolveVexDirectStateBit rest b
        leafOfVexHierKey := leafOfVexHierKey.insert hk (lp, b)
    | _ => pure ()

  let vexHierByIdx ← parseVexHierFlopKeys e.report
  let regKeys := reportRegKeys e.report
  let rptArr  := e.report.flops.toArray
  let mount : SocMountConfig := { defaultNonCoreMount with vexCacheSramsPrefix := ["cacheSrams"] }

  let leafOfSpecName (tgt : String) : Except String (List String × Nat × Bool) :=
    match specIdxOfName.get? tgt with
    | some idx => let (lp, b) := stLeaves[idx]!; .ok (lp, b, false)
    | none => .error s!"missing Baochip1xState spec bit `{tgt}`"

  let items : Array Nat := Array.range e.nlTicks.flops.size
  buildPermFromNetlistFlops Baochip1xState items (fun idx => do
    let f  := e.nlTicks.flops[idx]!
    let tf := rptArr[idx]!
    let rk := regKeys[idx]!
    let (orig, lane) := SocRMapRules.unwrapHarnessFlopInst tf.instName
    if (classifyNonCoreFlop orig).isSome then
      mapNonCoreFlop mount orig rk lane
    else
      if f.instName.contains "jtagBridge_1/" then
        let some tgt := mapJtagRegKey rk | .error s!"unmatched jtagBridge_1 flop `{rk}`"
        leafOfSpecName tgt
      else if f.instName.contains "systemDebugger_1/" then
        let tgt ←
          if f.instName.endsWith "dispatcher_counter_reg_2_1_/u2/f"
            then .ok "vexCore.debugAclk.sysDbg.counter[1]"
          else if f.instName.endsWith "dispatcher_counter_reg_2_1_/u1/f"
            then .ok "vexCore.debugAclk.sysDbg.counter[2]"
          else
            let leaf := (rk.splitOn "/").getLastD rk
            let mut hit? : Option String := none
            for c in candidateSpecKeys leaf do
              let c' := (c.dropPrefix? "dispatcher_").map (·.toString) |>.getD c
              if hit?.isNone && specIdxOfName.contains s!"vexCore.debugAclk.sysDbg.{c'}" then
                hit? := some s!"vexCore.debugAclk.sysDbg.{c'}"
            match hit? with
            | some t => .ok t | none => .error s!"unmatched systemDebugger_1 flop `{rk}`"
        leafOfSpecName tgt
      else if f.instName.contains "dataCache_1/" then
        let sub ← mapDataCacheFlopKey rk
        leafOfSpecName s!"vexCore.cpuAclk.dcache.{sub}"
      else if f.instName.contains "IBusCachedPlugin_cache/" then
        let sub ← mapIcacheFlopKey rk
        leafOfSpecName s!"vexCore.cpuAclk.icache.{sub}"
      else if f.instName.contains "DebugPlugin" || f.instName.contains "debug_bus" ||
        f.instName.contains "debug_resetOut" then
        leafOfSpecName s!"vexCore.debugAclk.plugin.{mapDebugPluginStateName (vexDebugFlopKey f tf)}"
      else
        let some hk := vexHierByIdx.get? idx | .error s!"missing vexHierByIdx[{idx}]"
        match leafOfVexHierKey.get? hk with
        | some (lp, b) => .ok (lp, b, false)
        | none =>
          .error s!"unmapped direct VexRiscvAxi4 flop: hk=`{hk}` rk=`{rk}` inst=`{f.instName}`")
            false

/-! ## 4. Exact `Baochip1xSiliconWrapIn` / `Baochip1xOut` ↔ `cram_axi` PI/PO Alignment -/

def findCutPort (cutPorts : List CutBlackboxPort) (instPfx pinName : String)
    (expDir : PortDir) : Except String String :=
  match cutPorts.find? fun cp =>
      (cp.instName == instPfx || cp.instName.startsWith (instPfx ++ "/")) &&
      cp.pinName == pinName && cp.exposedDir == expDir with
  | some cp => .ok cp.exposedPort
  | none => .error s!"missing cut blackbox port ({instPfx}, .{pinName}, {repr expDir})"

def buildFullPiAlignment (e : FullChipIcgElab) :
    Except String (Array (Option Nat) × Std.HashMap Nat Nat × List (Nat × Bool)) := do
  let mut siPiIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:e.piBitKeysMsb.size] do
    siPiIdx := siPiIdx.insert e.piBitKeysMsb[i]! (e.domains.size + i)
  let findTickIdx (clkNm : String) (pol : String) : Except String Nat := do
    for d in e.domainAudit do
      if d.clockRoot == clkNm && d.polarity == pol then return d.domainIdx
    .error s!"missing silicon clock domain ({clkNm}, {pol})"
  let tickAclkPos ← findTickIdx "aclk" "posedge"
  let tickAonPos  ← findTickIdx "always_on" "posedge"
  let tickAclkNeg ← findTickIdx "aclk" "negedge"
  let tickTckPos  ← findTickIdx "jtag_tck" "posedge"
  let tickTckNeg  ← findTickIdx "jtag_tck" "negedge"

  let lookupSi (port : String) (b : Nat) : Except String Nat :=
    match siPiIdx.get? (port, b) with
    | some idx => .ok idx | none => .error s!"silicon input bit `({port}, {b})` not found"
  let qaPort (instPfx : String) : Except String String :=
    findCutPort e.cutSramPorts instPfx "qa" .input

  let goldPis := flattenLeafBitPathsArr Baochip1xSiliconWrapIn
  let mut implToGold : Array (Option Nat) := Array.replicate e.nlTicks.piIds.size none
  let mut goldPiAlias : Std.HashMap Nat Nat := {}
  let mut piConsts : Array (Nat × Bool) := #[]

  let bindSi (siIdx gIdx : Nat) (mp : Array (Option Nat)) (al : Std.HashMap Nat Nat) :
      Except String (Array (Option Nat) × Std.HashMap Nat Nat) := do
    if siIdx >= mp.size then .error s!"PI index {siIdx} out of bounds ({mp.size})"
    match mp[siIdx]! with
    | none => .ok (mp.set! siIdx (some gIdx), al)
    | some prevG => .ok (mp, al.insert gIdx prevG)

  for gIdx in [0:goldPis.size] do
    let (path, b) := goldPis[gIdx]!
    match path with
    | ["ticks", "aclkPos"] =>
      let (m, a) ← bindSi tickAclkPos gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    | ["ticks", "aonPos"]  =>
      let (m, a) ← bindSi tickAonPos  gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    | ["ticks", "aclkNeg"] =>
      let (m, a) ← bindSi tickAclkNeg gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    | ["ticks", "tckPos"]  =>
      let (m, a) ← bindSi tickTckPos  gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    | ["ticks", "tckNeg"]  =>
      let (m, a) ← bindSi tickTckNeg  gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    | ["testSe"] => piConsts := piConsts.push (gIdx, false)
    | ["func", "rst"]       =>
      let (m, a) ← bindSi (← lookupSi "rst" 0) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "jtagTrstN"] =>
      let (m, a) ← bindSi (← lookupSi "jtag_trst_n" 0) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "jtag", "tms"] =>
      let (m, a) ← bindSi (← lookupSi "jtag_tms" 0) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "jtag", "tdi"] =>
      let (m, a) ← bindSi (← lookupSi "jtag_tdi" 0) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "ibusRsp", "cmdReady"] =>
      let (m, a) ← bindSi (← lookupSi "ibus_axi_arready" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "ibusRsp", "rspValid"] =>
      let (m, a) ← bindSi (← lookupSi "ibus_axi_rvalid" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "ibusRsp", "rspData"]  =>
      let (m, a) ← bindSi (← lookupSi "ibus_axi_rdata" b) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "ibusRsp", "rspResp"]  =>
      let (m, a) ← bindSi (← lookupSi "ibus_axi_rresp" b) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "ibusMon", "rlast"]    =>
      let (m, a) ← bindSi (← lookupSi "ibus_axi_rlast" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "pAxiRsp", "awready"]    =>
      let (m, a) ← bindSi (← lookupSi "p_axi_awready" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "pAxiRsp", "wready"]     =>
      let (m, a) ← bindSi (← lookupSi "p_axi_wready" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "pAxiRsp", "b", "resp"]  =>
      let (m, a) ← bindSi (← lookupSi "p_axi_bresp" b) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "pAxiRsp", "b", "valid"] =>
      let (m, a) ← bindSi (← lookupSi "p_axi_bvalid" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "pAxiRsp", "arready"]    =>
      let (m, a) ← bindSi (← lookupSi "p_axi_arready" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "pAxiRsp", "r", "data"]  =>
      let (m, a) ← bindSi (← lookupSi "p_axi_rdata" b) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "pAxiRsp", "r", "resp"]  =>
      let (m, a) ← bindSi (← lookupSi "p_axi_rresp" b) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "pAxiRsp", "r", "valid"] =>
      let (m, a) ← bindSi (← lookupSi "p_axi_rvalid" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "m2WrIn", "buser"] | ["func", "m2RdIn", "ruser"] => piConsts := piConsts.push (gIdx,
      false)
    | ["func", "m2WrIn", fld] =>
      let (m, a) ← bindSi (← lookupSi s!"dbus_axi_{fld}" b) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "m2RdIn", fld] =>
      let (m, a) ← bindSi (← lookupSi s!"dbus_axi_{fld}" b) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "irqBanks", kStr] =>
      let (m, a) ← bindSi (← lookupSi s!"irqarray_bank{kStr}" b) gIdx implToGold goldPiAlias;
        implToGold := m; goldPiAlias := a
    | ["func", "extMbox", "wValid"] =>
      let (m, a) ← bindSi (← lookupSi "mbox_w_valid" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "extMbox", "wDone"]  =>
      let (m, a) ← bindSi (← lookupSi "mbox_w_done" 0) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "extMbox", "wAbort"] =>
      let (m, a) ← bindSi (← lookupSi "mbox_w_abort" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "extMbox", "rReady"] =>
      let (m, a) ← bindSi (← lookupSi "mbox_r_ready" 0) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "extMbox", "wDat"]   =>
      let (m, a) ← bindSi (← lookupSi "mbox_w_dat" b) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "defaultUser"]       =>
      let (m, a) ← bindSi (← lookupSi "default_user" b) gIdx implToGold goldPiAlias
      implToGold := m;
        goldPiAlias := a
    | ["func", "defaultMm"]         =>
      let (m, a) ← bindSi (← lookupSi "default_mm" 0) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "trimmingReset"]     =>
      let (m, a) ← bindSi (← lookupSi "trimming_reset" (14 + b)) gIdx implToGold goldPiAlias;
        implToGold := m; goldPiAlias := a
    -- Cache SRAM external pins (`16` macros)
    | ["func", "cacheSramExt", "cmBist"] | ["func", "cacheSramExt",
      "cmAtpg"] => piConsts := piConsts.push (gIdx, false)
    | ["func", "cacheSramExt", "aclk"]    =>
      let (m, a) ← bindSi (← lookupSi "aclk" 0) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "cacheSramExt", "sramTrm"] =>
      let (m, a) ← bindSi (← lookupSi "vexsramtrm" b) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "cacheSramExt", "icBankRbif", wStr, fld] =>
      let pNm :=
        if fld == "ramclk" ||
          fld == "ramclkb" then s!"rbif_rdram1kx32_0__{fld}" else s!"rbif_rdram512x64_{wStr}__{fld}"
      let (m,
        a) ← bindSi (← lookupSi pNm b) gIdx implToGold goldPiAlias; implToGold := m;
          goldPiAlias := a
    | ["func", "cacheSramExt", "icTagRbif", wStr, fld] =>
      let w := wStr.toNat! + 4
      let pNm :=
        if fld == "ramclk" ||
          fld == "ramclkb" then s!"rbif_rdram1kx32_0__{fld}" else s!"rbif_rdram128x22_{w}__{fld}"
      let (m,
        a) ← bindSi (← lookupSi pNm b) gIdx implToGold goldPiAlias; implToGold := m;
          goldPiAlias := a
    | ["func", "cacheSramExt", "dcTagRbif", wStr, fld] =>
      let pNm :=
        if fld == "ramclk" ||
          fld == "ramclkb" then s!"rbif_rdram1kx32_0__{fld}" else s!"rbif_rdram128x22_{wStr}__{fld}"
      let (m,
        a) ← bindSi (← lookupSi pNm b) gIdx implToGold goldPiAlias; implToGold := m;
          goldPiAlias := a
    | ["func", "cacheSramExt", "dcDataRbif", wStr, fld] =>
      let w := wStr.toNat! + 2
      let pNm :=
        if fld == "ramclk" ||
          fld == "ramclkb" then s!"rbif_rdram1kx32_0__{fld}" else s!"rbif_rdram1kx32_{w}__{fld}"
      let (m,
        a) ← bindSi (← lookupSi pNm b) gIdx implToGold goldPiAlias; implToGold := m;
          goldPiAlias := a
    | ["func", "cacheSramExt", "icBankQa", wStr] =>
      let p ← qaPort s!"u/VexRiscvAxi4/IBusCachedPlugin_cache/banks_{wStr}"
      let (m,
        a) ← bindSi (← lookupSi p b) gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    | ["func", "cacheSramExt", "icTagQa", wStr] =>
      let p ← qaPort s!"u/VexRiscvAxi4/IBusCachedPlugin_cache/ways_{wStr}_tags"
      let (m,
        a) ← bindSi (← lookupSi p b) gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    | ["func", "cacheSramExt", "dcTagQa", wStr] =>
      let p ← qaPort s!"u/VexRiscvAxi4/dataCache_1/ways_{wStr}_tags"
      let (m,
        a) ← bindSi (← lookupSi p b) gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    | ["func", "cacheSramExt", "dcDataQa", wStr] =>
      let p ← qaPort s!"u/VexRiscvAxi4/dataCache_1/ways_{wStr}_data"
      let (m,
        a) ← bindSi (← lookupSi p b) gIdx implToGold goldPiAlias; implToGold := m; goldPiAlias := a
    -- Mailbox SRAM external pins (`2` macros)
    | ["func", "mboxSramExt", "cmBist"] | ["func", "mboxSramExt",
      "cmAtpg"] => piConsts := piConsts.push (gIdx, false)
    | ["func", "mboxSramExt", "aclk"]         =>
      let (m, a) ← bindSi (← lookupSi "aclk" 0) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "mboxSramExt", "sramTrm"]      =>
      let (m, a) ← bindSi (← lookupSi "vexsramtrm" b) gIdx implToGold goldPiAlias; implToGold := m;
        goldPiAlias := a
    | ["func", "mboxSramExt", "rbif0Ramclk"]  =>
      let (m, a) ← bindSi (← lookupSi "rbif_rdram1kx32_0__ramclk" 0) gIdx implToGold goldPiAlias;
        implToGold := m; goldPiAlias := a
    | ["func", "mboxSramExt", "rbif0Ramclkb"] =>
      let (m, a) ← bindSi (← lookupSi "rbif_rdram1kx32_0__ramclkb" 0) gIdx implToGold goldPiAlias;
        implToGold := m; goldPiAlias := a
    | ["func", "mboxSramExt", "rbif0", fld]   =>
      let (m, a) ← bindSi (← lookupSi s!"rbif_rdram1kx32_0__{fld}" b) gIdx implToGold goldPiAlias;
        implToGold := m; goldPiAlias := a
    | ["func", "mboxSramExt", "rbif1", fld]   =>
      let (m, a) ← bindSi (← lookupSi s!"rbif_rdram1kx32_1__{fld}" b) gIdx implToGold goldPiAlias;
        implToGold := m; goldPiAlias := a
    | ["func", "mboxSramExt", "bbOutQa0"] =>
      let p ← qaPort "u/Ram_1w_1rs"
      let (m, a) ← bindSi (← lookupSi p b) gIdx implToGold goldPiAlias
      implToGold := m; goldPiAlias := a
    | ["func", "mboxSramExt", "bbOutQa1"] =>
      let p ← qaPort "u/Ram_1w_1rs_1"
      let (m, a) ← bindSi (← lookupSi p b) gIdx implToGold goldPiAlias
      implToGold := m; goldPiAlias := a
    | other => .error s!"unmapped Baochip1xSiliconWrapIn leaf path: {other} bit {b}"
  .ok (implToGold, goldPiAlias, piConsts.toList)

def buildFullPoAlignment (e : FullChipIcgElab) :
    Except String (Array (Option Nat) × Array String × Nat) := do
  let mut siPoIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:e.poBitKeysMsb.size] do siPoIdx := siPoIdx.insert e.poBitKeysMsb[i]! i
  let lookupSi (port : String) (b : Nat) : Except String (Nat × String) :=
    match siPoIdx.get? (port, b) with
    | some idx => .ok (idx, port)
    | none => .error s!"silicon output bit `({port}, {b})` not found"
  let ramIn (instPfx pin : String) : Except String String :=
    findCutPort e.cutSramPorts instPfx pin .output

  let goldPos := flattenLeafBitPathsArr Baochip1xOut
  let mut goldToImpl : Array (Option Nat) := Array.mkEmpty goldPos.size
  let mut poNamesForShards : Array String := Array.mkEmpty goldPos.size
  let mut connCount : Nat := 0

  for j in [0:goldPos.size] do
    let (path, b) := goldPos[j]!
    let hit? : Option (Nat × String) ← match path with
      | ["ibusCmd", "cmdValid"] => some <$> lookupSi "ibus_axi_arvalid" 0
      | ["ibusCmd", "cmdAddr"]  => some <$> lookupSi "ibus_axi_araddr" b
      | ["ibusCmd", "cmdSize"]  => pure none
      | ["jtagTdo"]             => some <$> lookupSi "jtag_tdo" 0
      | ["pAxiReq", "aw",
        "prot"] => if b == 1 then pure none else some <$> lookupSi "p_axi_awprot" b
      | ["pAxiReq", "aw", fld]    => some <$> lookupSi s!"p_axi_aw{fld}" b
      | ["pAxiReq", "w",  fld]    => some <$> lookupSi s!"p_axi_w{fld}" b
      | ["pAxiReq", "bready"]     => some <$> lookupSi "p_axi_bready" 0
      | ["pAxiReq", "ar",
        "prot"] => if b == 1 then pure none else some <$> lookupSi "p_axi_arprot" b
      | ["pAxiReq", "ar", fld]    => some <$> lookupSi s!"p_axi_ar{fld}" b
      | ["pAxiReq", "rready"]     => some <$> lookupSi "p_axi_rready" 0
      | ["m2Aw", "user"] | ["m2Aw", "payload", "region"] => pure none
      | ["m2Aw", "payload",
        "qos"] => if b == 0 then some <$> lookupSi "dbus_axi_awqos" 0 else pure none
      | ["m2Aw", "payload", fld]   => some <$> lookupSi s!"dbus_axi_aw{fld}" b
      | ["m2Aw", "valid"]          => some <$> lookupSi "dbus_axi_awvalid" 0
      | ["m2W", "payload", fld]    => some <$> lookupSi s!"dbus_axi_w{fld}" b
      | ["m2W", "user"]            => some <$> lookupSi "dbus_axi_wuser" 0
      | ["m2W", "valid"]           => some <$> lookupSi "dbus_axi_wvalid" 0
      | ["m2Bready"]               => some <$> lookupSi "dbus_axi_bready" 0
      | ["m2Ar", "user"] | ["m2Ar", "payload", "region"] | ["m2Ar", "payload", "qos"] => pure none
      | ["m2Ar", "payload", fld]   => some <$> lookupSi s!"dbus_axi_ar{fld}" b
      | ["m2Ar", "valid"]          => some <$> lookupSi "dbus_axi_arvalid" 0
      | ["m2Rready"]               => some <$> lookupSi "dbus_axi_rready" 0
      | ["coreuserVex"] => some <$> lookupSi "coreuser_vex" b
      | ["vexMm"]       => some <$> lookupSi "vex_mm" 0
      | ["sleepReq"]    => some <$> lookupSi "sleep_req" 0
      | ["mboxWReady"]  => some <$> lookupSi "mbox_w_ready" 0
      | ["mboxRValid"]  => some <$> lookupSi "mbox_r_valid" 0
      | ["mboxRDone"]   => some <$> lookupSi "mbox_r_done" 0
      | ["mboxRAbort"]  => some <$> lookupSi "mbox_r_abort" 0
      | ["mboxRDat"]    => some <$> lookupSi "mbox_r_dat" b
      | ["testSo122"] | ["testSo123"] => pure none
      | ["mboxRam0", "rdData"] | ["mboxRam0", "rbsRamRdatab"]
      | ["mboxRam1", "rdData"] | ["mboxRam1", "rbsRamRdatab"] => pure none
      | ["mboxRam0", "rbsRamRdata"] => some <$> lookupSi "rbif_rdram1kx32_0__ramrdata" b
      | ["mboxRam1", "rbsRamRdata"] => some <$> lookupSi "rbif_rdram1kx32_1__ramrdata" b
      | ["mboxRam0", "macroA", pin] | ["mboxRam0", "macroB", pin] | ["mboxRam0", "macroTrim",
        pin] =>
        some <$> lookupSi (← ramIn "u/Ram_1w_1rs" pin) b
      | ["mboxRam1", "macroA", pin] | ["mboxRam1", "macroB", pin] | ["mboxRam1", "macroTrim",
        pin] =>
        some <$> lookupSi (← ramIn "u/Ram_1w_1rs_1" pin) b
      | ["cacheSramsOut", _, _, "rdData"] | ["cacheSramsOut", _, _, "rbsRamRdatab"] => pure none
      | ["cacheSramsOut", "icacheBanks", wStr, "rbsRamRdata"] =>
        some <$> lookupSi s!"rbif_rdram512x64_{wStr}__ramrdata" b
      | ["cacheSramsOut", "icacheTags", wStr, "rbsRamRdata"] =>
        some <$> lookupSi s!"rbif_rdram128x22_{wStr.toNat! + 4}__ramrdata" b
      | ["cacheSramsOut", "dcacheTags", wStr, "rbsRamRdata"] =>
        some <$> lookupSi s!"rbif_rdram128x22_{wStr}__ramrdata" b
      | ["cacheSramsOut", "dcacheData", wStr, "rbsRamRdata"] =>
        some <$> lookupSi s!"rbif_rdram1kx32_{wStr.toNat! + 2}__ramrdata" b
      | ["cacheSramsOut", "icacheBanks", wStr, _, pin] =>
        some <$> lookupSi (← ramIn s!"u/VexRiscvAxi4/IBusCachedPlugin_cache/banks_{wStr}" pin) b
      | ["cacheSramsOut", "icacheTags", wStr, _, pin] =>
        some <$> lookupSi (← ramIn s!"u/VexRiscvAxi4/IBusCachedPlugin_cache/ways_{wStr}_tags" pin) b
      | ["cacheSramsOut", "dcacheTags", wStr, _, pin] =>
        some <$> lookupSi (← ramIn s!"u/VexRiscvAxi4/dataCache_1/ways_{wStr}_tags" pin) b
      | ["cacheSramsOut", "dcacheData", wStr, _, pin] =>
        some <$> lookupSi (← ramIn s!"u/VexRiscvAxi4/dataCache_1/ways_{wStr}_data" pin) b
      | other => .error s!"unmapped Baochip1xOut leaf path: {other} bit {b}"
    match hit? with
    | some (siIdx, siPort) =>
      goldToImpl := goldToImpl.push (some siIdx)
      poNamesForShards := poNamesForShards.push siPort
      connCount := connCount + 1
    | none =>
      goldToImpl := goldToImpl.push none
      poNamesForShards := poNamesForShards.push "__unconnected__"
  .ok (goldToImpl, poNamesForShards, connCount)

/-- Remap shared Gold PI aliases (e.g. `mboxSramExt.aclk -> cacheSramExt.aclk`) inside a Gold
  `AigerSeq`. -/
def applyGoldPiAliases (g : AigerSeq) (aliases : Std.HashMap Nat Nat) : AigerSeq := Id.run do
  if aliases.isEmpty then return g
  let nI := g.I
  let mapLit (lit : UInt32) : UInt32 :=
    let v := (lit >>> 1).toNat
    if v ≥ 1 && v ≤ nI then
      match aliases.get? (v - 1) with
      | some tgt => UInt32.ofNat ((2 * (tgt + 1)) ||| (lit.toNat &&& 1))
      | none => lit
    else lit
  let newAnds := g.ands.map fun (a, b) =>
    let a' := mapLit a; let b' := mapLit b
    if a' ≤ b' then (a', b') else (b', a')
  { g with
    latchNext := g.latchNext.map mapLit
    outs := g.outs.map mapLit
    ands := newAnds }

/-- Remap silicon `AigerSeq` PIs/POs to match Gold's exact `I` and `O` numbering. -/
def remapImplAigerToGoldIo (gImplRaw : AigerSeq) (goldI goldO : Nat)
    (implPiToGoldPi : Array (Option Nat)) (goldPoToImplPo : Array (Option Nat))
    (piNames : Array (String × Nat)) (numTicks : Nat) : Except String AigerSeq := do
  let nI := gImplRaw.I; let nL := gImplRaw.L
  if implPiToGoldPi.size != nI then .error s!"PI size mismatch {implPiToGoldPi.size} != {nI}"
  if goldPoToImplPo.size != goldO then .error s!"PO size mismatch {goldPoToImplPo.size} != {goldO}"
  let mut roots : Array UInt32 := Array.mkEmpty (nL + goldO)
  for l in gImplRaw.latchNext do roots := roots.push l
  for optPo in goldPoToImplPo do
    if let some poIdx := optPo then roots := roots.push (gImplRaw.outs.getD poIdx 0)
  let mut visited : Std.HashSet Nat := {}
  let mut andOrder : Array Nat := #[]
  let mut stack : Array (Nat × Bool) := Array.mkEmpty (roots.size * 2)
  for lit in roots do
    let v := (lit >>> 1).toNat
    if v != 0 then stack := stack.push (v, false)
  while !stack.isEmpty do
    let (v, expanded) := stack.back!; stack := stack.pop
    if v == 0 then continue
    if expanded then
      if v > nI + nL then andOrder := andOrder.push (v - (nI + nL + 1))
    else
      if visited.contains v then continue
      visited := visited.insert v
      if v ≤ nI then
        let piIdx := v - 1
        if implPiToGoldPi[piIdx]!.isNone then
          let nm :=
            if piIdx < numTicks
              then s!"tick#{piIdx}" else s!"{piNames.getD (piIdx - numTicks) ("?", 0)}"
          .error s!"active silicon COI touches unmapped PI #{piIdx} ({nm})"
      else if v > nI + nL then
        let aIdx := v - (nI + nL + 1)
        let (aLit, bLit) := gImplRaw.ands.getD aIdx (0, 0)
        stack := stack.push (v, true)
        let vb := (bLit >>> 1).toNat; let va := (aLit >>> 1).toNat
        if vb != 0 && !visited.contains vb then stack := stack.push (vb, false)
        if va != 0 && !visited.contains va then stack := stack.push (va, false)
  let mut varLit : Std.HashMap Nat Nat := {}
  varLit := varLit.insert 0 0
  for p in [0:nI] do
    if let some gp := implPiToGoldPi[p]! then varLit := varLit.insert (p + 1) (2 * (gp + 1))
  for u in [0:nL] do varLit := varLit.insert (nI + 1 + u) (2 * (goldI + 1 + u))
  let evalLit (mp : Std.HashMap Nat Nat) (oldLit : UInt32) : Nat :=
    let base := mp.getD (oldLit >>> 1).toNat 0
    if (oldLit &&& 1) == 1 then base ^^^ 1 else base
  let mut newAnds : Array (UInt32 × UInt32) := Array.mkEmpty andOrder.size
  let mut strash : Std.HashMap (UInt32 × UInt32) Nat := {}
  for aIdx in andOrder do
    let oldV := nI + nL + 1 + aIdx
    let (aOld, bOld) := gImplRaw.ands.getD aIdx (0, 0)
    let la := evalLit varLit aOld; let lb := evalLit varLit bOld
    let mut resLit : Nat := 0
    if la == 0 || lb == 0 || la == (lb ^^^ 1) then resLit := 0
    else if la == 1 then resLit := lb
    else if lb == 1 || la == lb then resLit := la
    else
      let lo := if la ≤ lb then la else lb; let hi := if la ≤ lb then lb else la
      let key : UInt32 × UInt32 := (UInt32.ofNat lo, UInt32.ofNat hi)
      match strash.get? key with
      | some hit => resLit := hit
      | none =>
        let freshLit := 2 * (goldI + nL + 1 + newAnds.size)
        newAnds := newAnds.push key; strash := strash.insert key freshLit; resLit := freshLit
    varLit := varLit.insert oldV resLit
  let newLatchNext := gImplRaw.latchNext.map fun l => UInt32.ofNat (evalLit varLit l)
  let newOuts := goldPoToImplPo.map fun optPo =>
    match optPo with
    | some poIdx => UInt32.ofNat (evalLit varLit (gImplRaw.outs.getD poIdx 0))
    | none => 0
  .ok { I := goldI, L := nL, O := goldO, A := newAnds.size
      , latchNext := newLatchNext, latchReset := Array.replicate nL .undef, outs := newOuts,
        ands := newAnds }

/-! ## 5. Constant-Folded `MulStage1` 4-Lane `--art-cut` Helper (`132` FF) -/

def slicePairConstLatches (gGold gImpl : AigerSeq) (rm : RMap)
    (implLatchIdxs : Array Nat)
    (constPis : List (Nat × Bool)) (constGoldLatches : List (Nat × Bool)) :
    Except String (AigerSeq × AigerSeq × RMap) := do
  -- Constant-fold selected PIs and Gold latches (mapped to Impl latches via `rm`) in BOTH halves,
  -- then slice via `WholeChipInfra.slicePairCoi`!
  let invArr ← invertBijectivePermRMap rm gImpl.L
  let foldAiger (src : AigerSeq) (cPis : Std.HashMap Nat Bool) (cLats : Std.HashMap Nat Bool)
    : AigerSeq := Id.run do
    let nI := src.I; let nL := src.L
    let mut varLit : Array UInt32 := Array.mkEmpty (nI + nL + src.A + 1)
    varLit := varLit.push 0
    for i in [0:nI] do
      match cPis.get? i with
      | some b => varLit := varLit.push (if b then 1 else 0)
      | none   => varLit := varLit.push (UInt32.ofNat (2 * (i + 1)))
    for l in [0:nL] do
      match cLats.get? l with
      | some b => varLit := varLit.push (if b then 1 else 0)
      | none   => varLit := varLit.push (UInt32.ofNat (2 * (nI + 1 + l)))
    let eval (vl : Array UInt32) (lit : UInt32) : UInt32 :=
      let base := vl[(lit >>> 1).toNat]!
      if (lit &&& 1) == 1 then base ^^^ 1 else base
    let mut newAnds : Array (UInt32 × UInt32) := Array.mkEmpty src.A
    for (aOld, bOld) in src.ands do
      let la := eval varLit aOld; let lb := eval varLit bOld
      let mut res : UInt32 := 0
      if la == 0 || lb == 0 || la == (lb ^^^ 1) then res := 0
      else if la == 1 then res := lb
      else if lb == 1 || la == lb then res := la
      else
        let id := UInt32.ofNat (2 * (nI + nL + 1 + newAnds.size))
        let lo := if la ≤ lb then la else lb; let hi := if la ≤ lb then lb else la
        newAnds := newAnds.push (lo, hi)
        res := id
      varLit := varLit.push res
    { src with
      A := newAnds.size, latchNext := src.latchNext.map (eval varLit)
      outs := src.outs.map (eval varLit), ands := newAnds }
  let mut cPiMap : Std.HashMap Nat Bool := {}
  for (p, b) in rm.piConsts ++ constPis do cPiMap := cPiMap.insert p b
  let mut cGoldMap : Std.HashMap Nat Bool := {}
  let mut cImplMap : Std.HashMap Nat Bool := {}
  for (gL, b) in constGoldLatches do
    let (iL, inv) := invArr[gL]!
    cGoldMap := cGoldMap.insert gL b
    cImplMap := cImplMap.insert iL (if inv then !b else b)
  let gG' := foldAiger gGold cPiMap cGoldMap
  let gI' := foldAiger gImpl cPiMap cImplMap
  let rm0 : RMap := { rm with piConsts := [] }
  let sp ← slicePairCoi gG' gI' rm0 implLatchIdxs #[]
  return (sp.gGold, sp.gImpl, sp.rm)


/-! ## 6. Main 16-Way Parallel Whole-Chip `11,548`-FF Native Silicon CEC Driver -/

def isIrqGroup (lo hi : Nat) (p : List String) : Bool :=
  match p with
  | "soc" :: "csrSubsys" :: "irqBanks" :: kStr :: _ =>
    match kStr.toNat? with | some k => k ≥ lo && k ≤ hi | none => false
  | _ => false

def runAll : IO UInt32 := do
  let tAll0 ← IO.monoMsNow
  IO.FS.createDirAll "./native_cec/results"
  IO.println "=== [Baochip1xWholeCec] 100%-V2 Whole-Chip 11,548-FF + PO Native Silicon CEC ==="

  -- 1. Concurrently lower Gold `qBaochip1xSiliconWrap` + 6 mutants AND elaborate 11,548-FF
  -- `cram_axi`!
  let tPrep0 ← IO.monoMsNow
  let lowerChip (lbl : String) (m : QSeqModule Baochip1xSiliconWrapIn Baochip1xState Baochip1xOut)
    : IO AigerSeq := do
    let some g :=
      fastCompileQSeqToAigSeq m | throw <| IO.userError s!"fastCompileQSeqToAigSeq {lbl} failed"
    if g.L != 11548 then throw <| IO.userError s!"{lbl} L={g.L} != 11548"
    pure g
  let tGold ← IO.asTask (lowerChip "qBaochip1xSiliconWrap" qBaochip1xSiliconWrap)
    Task.Priority.dedicated

  let e ← elabFullCramAxi11548WithSramIcgs
  if e.nlTicks.flops.size != 11548 then
    throw <| IO.userError s!"elabFullCramAxi11548 FF count = {e.nlTicks.flops.size} != 11548"

  -- 2. Build & verify unified 11,548-FF bijective `RMap` (`checkBijectivePermRMap rm 11548 ==
  -- true`)
  let (_, rmBase) ← IO.ofExcept <| buildFull11548RMap e
  unless checkBijectivePermRMap rmBase 11548 do
    throw <| IO.userError "checkBijectivePermRMap rmBase 11548 FAILED!"

  -- 3. Align silicon PIs/POs with `Baochip1xSiliconWrapIn` / `Baochip1xOut`
  let (implPiToGoldPi, goldPiAlias, piConsts) ← IO.ofExcept <| buildFullPiAlignment e
  let (goldPoToImplPo, poNamesForShards, connPoCount) ← IO.ofExcept <| buildFullPoAlignment e
  let fullRMap : RMap := { rmBase with piConsts := piConsts }
  unless checkBijectivePermRMap fullRMap 11548 do
    throw <| IO.userError "checkBijectivePermRMap fullRMap 11548 FAILED!"

  let some gImplRaw := fastElabToAigerSeq e.nlTicks
    | throw <| IO.userError "fastElabToAigerSeq e.nlTicks failed"
  let gGoldRaw ← IO.ofExcept tGold.get
  let gGold := applyGoldPiAliases gGoldRaw goldPiAlias
  -- Spawn the 6 mutant lowerings now that PI/PO alignment succeeded, overlapping with `tMain`!
  let tM1 ← IO.asTask (lowerChip "mut1_vex_to_xbar"   qChipMutVexToXbar) Task.Priority.dedicated
  let tM2 ← IO.asTask (lowerChip "mut2_soc_to_vex"    qChipMutSocToVexIrq) Task.Priority.dedicated
  let tM3 ← IO.asTask (lowerChip "mut3_vex_to_sram"   qChipMutVexToCacheSram)
    Task.Priority.dedicated
  let tM4 ← IO.asTask (lowerChip "mut4_wfi_to_sleep"  qChipMutWfiToSleepReq) Task.Priority.dedicated
  let tM5 ← IO.asTask (lowerChip "mut5_dbg_rst_sync"  qChipMutDbgRstSync) Task.Priority.dedicated
  let tM6 ← IO.asTask (lowerChip "mut6_po_ibus"       qChipMutPoIbus) Task.Priority.dedicated

  let gImpl ← IO.ofExcept <|
    remapImplAigerToGoldIo gImplRaw gGold.I gGold.O implPiToGoldPi goldPoToImplPo e.piBitKeysMsb
      e.domains.size
  let tPrep1 ← IO.monoMsNow
  IO.println (
    s!"[PREP] gGold=(I={gGold.I},L={gGold.L},O={gGold.O},A={gGold.A}) " ++
      s!"gImpl=(I={gImpl.I},L={gImpl.L},O={gImpl.O},A={gImpl.A}) | connPOs={connPoCount} | " ++
      s!"checkBijectivePermRMap(11548)=TRUE ({tPrep1 - tPrep0} ms)")

  -- 4. Build ALL disjoint latch shards (11,548 - 132 MulStage1 = 11,416 FF) + ALL connected PO
  -- shards!
  let implIdxsFor (path : List String) : IO (Array Nat) := do
    let gIdxs ← IO.ofExcept <| selectPathRangeIndices Baochip1xState path
    IO.ofExcept <| goldLatchesToImplLatches fullRMap 11548 gIdxs
  let implIdxsByPred (pred : List String → Bool) : IO (Array Nat) := do
    let gIdxs := selectPathBitIndices Baochip1xState pred
    IO.ofExcept <| goldLatchesToImplLatches fullRMap 11548 gIdxs

  let ffShards : Array CecShardSpec :=
    #[ -- VexCore (`4,625 - 132 = 4,493` FF)
       { name := "vex_aes_rom_32",       latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
         "aesZkn", "romOut"] }
     , { name := "vex_aes_calc_32",      latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "aesZkn", "m2wCalc"] }
     , { name := "vex_mul_wb_84",        latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "mulDiv", "mulWb"] }
     , { name := "vex_div_136",          latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "mulDiv", "div"] }
     , { name := "vex_regfile_1063",     latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "regFile"] }
     , { name := "vex_fetch_decomp_120", latchIdxs := (← implIdxsFor ["vexCore", "cpuAclk",
       "fetch"]) ++ (← implIdxsFor ["vexCore", "cpuAclk", "decomp"]) }
     , { name := "vex_stage_regs_508",   latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "stages"] }
     , { name := "vex_csr_trap_709",     latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "csrTrap"] }
     , { name := "vex_mmu_831",          latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk", "mmu"] }
     , { name := "vex_icache_114",       latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "icache"] }
     , { name := "vex_dcache_264",       latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "dcache"] }
     , { name := "vex_dbus_axi_188",     latchIdxs := ← implIdxsFor ["vexCore", "cpuAclk",
       "dbusAxi"] }
     , { name := "vex_debug_aclk_327",   latchIdxs := ← implIdxsFor ["vexCore", "debugAclk"] }
     , { name := "vex_jtag_tck_85",      latchIdxs := (← implIdxsFor ["vexCore",
       "jtagTckPos"]) ++ (← implIdxsFor ["vexCore", "jtagTckNeg"]) }
     -- 16 × VexCacheSrams (`1,120` FF `aclk↓`)
     , { name := "sram_icache_banks_512", latchIdxs := ← implIdxsFor ["cacheSrams", "icacheBanks"] }
     , { name := "sram_icache_tags_176",  latchIdxs := ← implIdxsFor ["cacheSrams", "icacheTags"] }
     , { name := "sram_dcache_tags_176",  latchIdxs := ← implIdxsFor ["cacheSrams", "dcacheTags"] }
     , { name := "sram_dcache_data_256",  latchIdxs := ← implIdxsFor ["cacheSrams", "dcacheData"] }
     -- CramAxiSoc (`5,803` FF)
     , { name := "soc_crossbar_754",     latchIdxs := ← implIdxsFor ["soc", "crossbar"] }
     , { name := "soc_adapter0_248",     latchIdxs := ← implIdxsFor ["soc", "adapter0"] }
     , { name := "soc_adapter1_248",     latchIdxs := ← implIdxsFor ["soc", "adapter1"] }
     , { name := "soc_srams_129",        latchIdxs := (← implIdxsFor ["soc",
       "fdreCosim"]) ++ (← implIdxsFor ["soc", "mboxSram0"]) ++ (← implIdxsFor ["soc",
         "mboxSram1"]) }
     , { name := "soc_csr_bridge_21",    latchIdxs := ← implIdxsFor ["soc", "csrSubsys", "bridge"] }
     , { name := "soc_irq_0_4_650",      latchIdxs := ← implIdxsByPred (isIrqGroup 0 4) }
     , { name := "soc_irq_5_9_650",      latchIdxs := ← implIdxsByPred (isIrqGroup 5 9) }
     , { name := "soc_irq_10_14_650",    latchIdxs := ← implIdxsByPred (isIrqGroup 10 14) }
     , { name := "soc_irq_15_19_650",    latchIdxs := ← implIdxsByPred (isIrqGroup 15 19) }
     , { name := "soc_mailbox_250",      latchIdxs := ← implIdxsFor ["soc", "csrSubsys",
       "mailbox"] }
     , { name := "soc_ticktimer_926",    latchIdxs := ← implIdxsFor ["soc", "csrSubsys",
       "ticktimerSusres"] }
     , { name := "soc_timers_265",       latchIdxs := (← implIdxsFor ["soc", "csrSubsys",
       "cramsocTimer"]) ++ (← implIdxsFor ["soc", "csrSubsys", "d11cTime"]) }
     , { name := "soc_sysctrl_362",      latchIdxs := (← implIdxsFor ["soc", "csrSubsys",
       "coreUser"]) ++ (← implIdxsFor ["soc", "csrSubsys", "idleSleep"]) ++
                                                      (← implIdxsFor ["soc", "csrSubsys",
                                                        "resetStatus"]) ++ (← implIdxsFor ["soc",
                                                          "csrSubsys", "debugResetSync"]) ++
                                                      (← implIdxsFor ["soc", "csrSubsys",
                                                        "csrWtest"]) } ]

  -- Build named PO shards via `WholeChipInfra.buildNamedPoShards` using
  -- `cramAxiCanonicalPoShardGroups`!
  let poGroupsNonEmpty := cramAxiCanonicalPoShardGroups.filter fun (_, pred, _) =>
    poNamesForShards.any fun nm => nm != "__unconnected__" && pred nm
  let (poShards, uncoveredPosRaw) ← IO.ofExcept <|
    buildNamedPoShards poNamesForShards poGroupsNonEmpty .pairFd
  let uncoveredConnPos := uncoveredPosRaw.filter fun j => poNamesForShards[j]! != "__unconnected__"
  if !uncoveredConnPos.isEmpty then
    throw <| IO.userError (
      s!"PO coverage gap: {uncoveredConnPos.size} connected POs uncovered " ++
        s!"(first={poNamesForShards[uncoveredConnPos[0]!]!})")
  IO.println (
    s!"[PO] Built {poShards.size} named PO shards covering {connPoCount}/{connPoCount} " ++
      s!"connected POs (0 uncovered).")

  let optsMain : ParallelCecOpts :=
    { maxJobs := 16, pairFdBin := cecBinPath, pairCliFallbackBin := cecBinPath
    , sweepGenBin := sweepBinPath, hybGenBin := hybGenPath, hybCliBin := hybCliPath
    , cec2CliBin := cec2BinPath, defaultWorkMb := 256, requireBijectiveRMap := true,
      verbose := true }
  let optsMut : ParallelCecOpts := { optsMain with maxJobs := 2, requireBijectiveRMap := false }

  -- 5. Dispatch ALL FF + PO shards + 5 MulStage1 shards + 6 cross-subsystem mutants IN PARALLEL!
  let tMain ← IO.asTask (runCecShardsParallel optsMain gGold gImpl fullRMap (ffShards ++
    poShards)) Task.Priority.dedicated

  -- 5 MulStage1 shards (`en` + 4 `--art-cut` lanes) via `slicePairConstLatches` +
  -- `runCecShardsParallel`
  let goldPiIdxOf (p : List String) : IO Nat := do
    match pathBitIndex Baochip1xSiliconWrapIn p 0 with
    | some idx => pure idx | none => throw <| IO.userError s!"missing PI path {p}"
  let aclkTickPi ← goldPiIdxOf ["ticks", "aclkPos"]
  let goldLatchIdxsFor (p : List String) : IO (Array Nat) :=
    IO.ofExcept <| selectPathRangeIndices Baochip1xState p
  let wbValG  ← goldLatchIdxsFor ["vexCore", "cpuAclk", "stages", "wb", "valid"]
  let memValG ← goldLatchIdxsFor ["vexCore", "cpuAclk", "stages", "mem", "valid"]
  let exRs1G  ← goldLatchIdxsFor ["vexCore", "cpuAclk", "stages", "ex", "rs1"]
  let exRs2G  ← goldLatchIdxsFor ["vexCore", "cpuAclk", "stages", "ex", "rs2"]
  let mulEn1Pis := [(aclkTickPi, true)]
  let mulEn1Sts := (wbValG.toList ++ memValG.toList).map (·, false)
  let mulZeroOps := (exRs1G.toList ++ exRs2G.toList).map (·, false)
  let runMul1 (name : String) (useHyb : Bool) (path : List String)
      (cPis : List (Nat × Bool)) (cSts : List (Nat × Bool)) (notes : String) : IO ShardCecResult :=
        do
    let implL ← implIdxsFor path
    let (gGs, gIs, rmS) ← IO.ofExcept <| slicePairConstLatches gGold gImpl fullRMap implL cPis cSts
    let sh : CecShardSpec :=
      { name := name, latchIdxs := Array.range gIs.L
      , backend := if useHyb then .hybArtCut else .pairFd
      , expectedRc := 20, workMb? := if useHyb then some 1024 else some 256, notes := notes }
    let optsOne := { optsMain with maxJobs := 1, requireBijectiveRMap := false }
    let sum ← runCecShardsParallel optsOne gGs gIs rmS #[sh]
    pure sum.shards[0]!
  let tMEn ← IO.asTask (runMul1 "vex_mul_stage1_en_132" false ["vexCore", "cpuAclk", "mulDiv",
    "mulStage1"] [] mulZeroOps "132 FF MulStage1 enable/shell") Task.Priority.dedicated
  let tMLL ← IO.asTask (runMul1 "vex_mul_stage1_ll_32"  true  ["vexCore", "cpuAclk", "mulDiv",
    "mulStage1",
      "mulLL"] mulEn1Pis mulEn1Sts "32 FF MulStage1 LL --art-cut") Task.Priority.dedicated
  let tMLH ← IO.asTask (runMul1 "vex_mul_stage1_lh_34"  true  ["vexCore", "cpuAclk", "mulDiv",
    "mulStage1",
      "mulLH"] mulEn1Pis mulEn1Sts "34 FF MulStage1 LH --art-cut") Task.Priority.dedicated
  let tMHL ← IO.asTask (runMul1 "vex_mul_stage1_hl_34"  true  ["vexCore", "cpuAclk", "mulDiv",
    "mulStage1",
      "mulHL"] mulEn1Pis mulEn1Sts "34 FF MulStage1 HL --art-cut") Task.Priority.dedicated
  let tMHH ← IO.asTask (runMul1 "vex_mul_stage1_hh_32"  true  ["vexCore", "cpuAclk", "mulDiv",
    "mulStage1",
      "mulHH"] mulEn1Pis mulEn1Sts "32 FF MulStage1 HH --art-cut") Task.Priority.dedicated

  -- 6 Cross-Subsystem & PO Mutants (`rc = 10`)
  let xbarIdxs   ← implIdxsFor ["soc", "crossbar"]
  let csrIdxs    ← implIdxsFor ["vexCore", "cpuAclk", "csrTrap"]
  let icSramIdxs ← implIdxsFor ["cacheSrams", "icacheBanks"]
  let dbgSyncIdxs ← implIdxsFor ["soc", "csrSubsys", "debugResetSync"]
  let poSleepIdxs :=
    (Array.range poNamesForShards.size).filter fun j => poNamesForShards[j]! == "sleep_req"
  let poIbusIdxs  :=
    (Array.range poNamesForShards.size).filter fun j => poNamesForShards[j]!.startsWith "ibus_axi_"
  let runMutTask (tM : Task (Except IO.Error AigerSeq)) (sh : CecShardSpec) :=
    IO.asTask (do
      let gM := applyGoldPiAliases (← IO.ofExcept tM.get) goldPiAlias
      runCecShardsParallel optsMut gM gImpl fullRMap #[sh]) Task.Priority.dedicated
  let tX1 ← runMutTask tM1
    { name := "mut1_vex_to_xbar_dbus", latchIdxs := xbarIdxs, expectedRc := 10 }
  let tX2 ← runMutTask tM2 { name := "mut2_soc_to_vex_irq", latchIdxs := csrIdxs, expectedRc := 10 }
  let tX3 ← runMutTask tM3
    { name := "mut3_vex_to_cache_sram", latchIdxs := icSramIdxs, expectedRc := 10 }
  let tX4 ← runMutTask tM4
    { name := "mut4_wfi_to_sleep_req", poIdxs := poSleepIdxs, expectedRc := 10 }
  let tX5 ← runMutTask tM5
    { name := "mut5_dbg_rst_to_sync", latchIdxs := dbgSyncIdxs, expectedRc := 10 }
  let tX6 ← runMutTask tM6 { name := "mut6_po_only_ibus", poIdxs := poIbusIdxs, expectedRc := 10 }

  let mainSum ← IO.ofExcept tMain.get
  let mulRes : Array ShardCecResult :=
    #[ ← IO.ofExcept tMEn.get, ← IO.ofExcept tMLL.get, ← IO.ofExcept tMLH.get
     , ← IO.ofExcept tMHL.get, ← IO.ofExcept tMHH.get ]
  let mutRes : Array ShardCecResult :=
    (← IO.ofExcept tX1.get).shards ++ (← IO.ofExcept tX2.get).shards ++
    (← IO.ofExcept tX3.get).shards ++ (← IO.ofExcept tX4.get).shards ++
    (← IO.ofExcept tX5.get).shards ++ (← IO.ofExcept tX6.get).shards

  let tAll1 ← IO.monoMsNow
  let allPos := mainSum.shards ++ mulRes
  let allRecs := allPos ++ mutRes
  let posPass := (allPos.filter (·.passed)).size
  let mutPass := (mutRes.filter (·.passed)).size
  let verifiedFf : Nat :=
    allPos.foldl (fun acc r => acc + (if r.name == "vex_mul_stage1_en_132" then 0 else r.latches)) 0
  let verifiedPo : Nat := allPos.foldl (fun acc r => acc + r.pos) 0
  let allPassed :=
    posPass == allPos.size && mutPass == mutRes.size && verifiedFf == 11548 &&
      verifiedPo == connPoCount

  let summaryJson := Json.mkObj
    [ ("spec_module", Json.str "LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x")
    , ("cec_module", Json.str "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Baochip1xWholeCec")
    , ("chip_total_functional_ff", Json.num gGold.L)
    , ("chip_gold_aig_ands", Json.num gGold.A)
    , ("chip_impl_aig_ands", Json.num gImpl.A)
    , ("bijective_rmap_11548", Json.bool true)
    , ("verified_closed_loop_ff", Json.num verifiedFf)
    , ("verified_connected_pos", Json.num verifiedPo)
    , ("all_passed", Json.bool allPassed)
    , ("positive_equiv_count", Json.num posPass)
    , ("mutant_caught_count", Json.num mutPass)
    , ("total_checks", Json.num allRecs.size)
    , ("wall_ms", Json.num (tAll1 - tAll0))
    , ("checks", Json.arr (allRecs.map shardResultToJson)) ]
  IO.FS.writeFile summaryOutPath (summaryJson.pretty 2 ++ "\n")
  IO.println (
    s!"\n=== Baochip1xWholeCec SUMMARY: {posPass}/{allPos.size} positive EQUIVALENT (rc=20, " ++
      s!"{verifiedFf}/11548 FF = 100.0%, {verifiedPo} connected POs), {mutPass}/{mutRes.size} " ++
      s!"cross-subsystem/PO mutants COUNTEREXAMPLE (rc=10) | wall_ms={tAll1 - tAll0} -> " ++
      s!"{summaryOutPath} ===")
  return if allPassed then 0 else 1

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Baochip1xWholeCec

def main : IO UInt32 := LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Baochip1xWholeCec.runAll

end
