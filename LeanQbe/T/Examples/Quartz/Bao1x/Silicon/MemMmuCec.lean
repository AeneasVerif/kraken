/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Data.Json
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.NativeCecRunner
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi

@[expose] public section

/-!
# Native Silicon CEC Proof of Stage-2/3/4 V2 Memory & MMU Modules (`2,646` FF)
  (`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.MemMmuCec`)

Proves **100% Native CEC equivalence (`rc = 20 EQUIVALENT`)** against taped-out TSMC 22ULP silicon
(`../vex-sim/lib/netlist/vex-redacted-clean.v`) using `RMapBuilder` (`checkBijectivePermRMap ==
true`)
and `WholeChipInfra.runCecShardsParallel`:

1. **`SramWrappers` (`1,249` FF):** all `18` `Ram_1w_1rs_*` SRAM wrappers (`4×512×64`, `8×128×22`,
   `4×1024×32m4`, `2×1024×32` = `1,248` FF) + `fdre_cosim` (`1` FF, single-clock + `tick_C` with
   `fdreAsyncRst` overlay) + mutant (`mut_fdre_sync_rst`).
2. **`Mmu` (`831` FF + cones):** full `831`-FF Sv32 MMU (`itlb` 379 + `dtlb` 379 + `ptw` 73,
   `QVec TlbWay 8`) + `mmuLookup` `ptwCmdAddr` (`30`b) + Decision-17 `itlbFault`/`dtlbFault`
   equivalence against `ICache`/`DataCache` + mutant (`mut_mmu_no_flush`).
3. **`ICache` (`114` FF + `665` POs):** Wave-2 `icacheLookup` + Wave-4 `icacheNext` vs taped-out
   `InstructionCache_*` + mutant (`mut_icache_sram_addr`).
4. **`DataCache` (`264` FF + `508` POs):** Wave-2 `dcacheWbCombFn` + Wave-4 `dcacheNextFn`
   (`stageB.ways : QVec (BitVec 32) 4`) vs taped-out `DataCache_*` + mutant (`mut_dcache_wrmask`).
5. **`DbusAxi` (`188` FF + `193` POs):** `dbusAxiStep` vs taped-out `VexRiscvAxi4_*` DBus AXI4
   bridge + mutant (`mut_dbus_fence`).

Total: `27` positive checks (`25` silicon + `2` Decision-17 fault checks) + `5` negative-control
mutants = **`32/32` Native CEC checks**.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.MemMmuCec

open Lean (Json)
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.StdCellsSeq
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.SeqBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.ProveSeqSilicon
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.NativeCecRunner
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Mmu
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DataCache
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu

def workRoot    : String := "native_cec/work/mem_mmu"
def resultsPath : System.FilePath := "native_cec/results/mem_mmu_cec_summary.json"

/-- Local 4-way struct shim matching legacy silicon wrapper port ordering. -/
abbrev Ways4 (T : QType) : QType := .struct "Ways4"
  [ ("w0", T), ("w1", T), ("w2", T), ("w3", T) ]

def bindQFns {var fn} {A B C D : QType} :
    QFns var fn A B → (fn A B → QFns var fn C D) → QFns var fn C D
  | .retFn nm argNm body, k => .letFn nm argNm body k
  | .letFn nm argNm body rest, k => .letFn nm argNm body fun f => bindQFns (rest f) k

def compileSeq {In St Out : QType} (m : QSeqModule In St Out) : IO AigerSeq := do
  match fastCompileQSeqToAigSeq m with
  | some g => pure g
  | none   => throw <| IO.userError s!"fastCompileQSeqToAigSeq failed on {m.name}"

def compileComb {In Out : QType} (m : QCombModule In Out) : IO AigerSeq := do
  match fastCompileQFnsToAigSeq m.body with
  | some g => pure g
  | none   => throw <| IO.userError s!"fastCompileQFnsToAigSeq failed on {m.name}"

def runSinglePairCec (tag : String) (expectedRc : Nat) (sweepFirst : Bool)
    (gGold gImpl : AigerSeq) (rm : RMap) (requireBijective : Bool := true) : IO ShardCecResult := do
  let opts : ParallelCecOpts :=
    { workDir? := none
    , maxJobs := 1
    , maxWorkers := 1
    , defaultWorkMb := 128
    , sweepGenBin := "../lean_proof_q/native_cec/ram_bin/cec_sweep_gen"
    , verbose := false
    , requireBijectiveRMap := requireBijective && gImpl.L > 0 }
  let shard : CecShardSpec :=
    { name := tag
    , latchIdxs := Array.range gImpl.L
    , poIdxs := Array.range gImpl.O
    , backend := .pairFd
    , expectedRc := expectedRc
    , sweepFirst := sweepFirst }
  let summary ← runCecShardsParallel opts gGold gImpl rm #[shard]
  let some res := summary.shards[0]? | throw <| IO.userError s!"[{tag}] missing shard result"
  IO.println (
    s!"  [{if res.passed then "PASS" else "FAIL"}] {tag}: rc={res.actualRc} {res.verdict} " ++
      s!"(exp {expectedRc}) L={gImpl.L} I={gImpl.I} O={gImpl.O} A=({gGold.A},{gImpl.A}) " ++
      s!"solver={res.solverInternalMs}ms wall={res.wallMs}ms")
  if !res.passed then
    IO.println s!"    output: {res.outputSnippet}"
  return res

/-! ## 1. Unit 1: `SramWrappers` (`1,249` FF = `18` `Ram_1w_1rs_*` + `1` `fdre_cosim`) -/

abbrev SilRamIn (g : SramGeom) : QType := .struct "SilRamIn"
  [ ("tick_rd_clk_neg", .bool), ("wr_clk", .bool)
  , ("wr", RamWritePort g.addrW g.dataW (if g.hasWrMask then g.maskW else 1))
  , ("rd_clk", .bool), ("rd", RamReadPort g.addrW)
  , ("sramtrm", .bits 3)
  , ("rbs_a", RbsPort g.addrW g.dataW), ("rbs_b", RbsPort g.addrW g.dataW)
  , ("rbs_ramtrm", .bits 16), ("cmbist", .bool), ("cmatpg", .bool), ("bb_out_qa", .bits g.dataW) ]

def qRam1w1rsSil (g : SramGeom) :
    QSeqModule (SilRamIn g) (RamObsState g.dataW) (RamOut g) :=
  mkSeq s!"{g.name}_sil" <|
    bindQFns ((qRam1w1rs g).step _ _) fun baseFn =>
    .retFn "ramSil" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let wrMask : .bits g.maskW := $(if g.hasWrMask then (quartz| zext(g.maskW,
          inp.wr.wr_mask)) else (quartz| 0#(g.maskW)))
        let wr : RamWritePort g.addrW g.dataW g.maskW :=
          { wr_en := inp.wr.wr_en, wr_mask := wrMask, wr_addr := inp.wr.wr_addr,
            wr_data := inp.wr.wr_data }
        let cmd : Ram1w1rsCmd g.addrW g.dataW g.maskW := { wr := wr, rd := inp.rd }
        let v2In : RamIn g :=
          { tickRdClkNeg := inp.tick_rd_clk_neg, wrClk := inp.wr_clk, rdClk := inp.rd_clk
          , cmd := cmd, sramTrm := inp.sramtrm
          , rbsA := inp.rbs_a, rbsB := inp.rbs_b, rbsRamTrm := inp.rbs_ramtrm
          , cmBist := inp.cmbist, cmAtpg := inp.cmatpg, bbOutQa := inp.bb_out_qa }
        baseFn(st, v2In))

abbrev SilFdreIn : QType := .struct "SilFdreIn"
  [ ("R", .bool), ("C", .bool), ("CE", .bool), ("D", .bool) ]

abbrev SilFdreTicksIn : QType := .struct "SilFdreTicksIn"
  [ ("tick_C", .bool), ("R", .bool), ("C", .bool), ("CE", .bool), ("D", .bool) ]

def qFdreCosimSil : QSeqModule SilFdreIn FdreState.qtype .bool :=
  mkSeq "fdre_cosim_sil" <|
    bindQFns (qFdreCosim.step _ _) fun baseFn =>
    .retFn "fdreSil" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let v2In : FdreIn.qtype := { rst := inp.R, ce := inp.CE, d := inp.D }
        baseFn(st, v2In))

def qFdreCosimSilTicks : QSeqModule SilFdreTicksIn FdreState.qtype .bool :=
  mkSeq "fdre_cosim_sil_ticks" <|
    bindQFns (qFdreCosim.step _ _) fun baseFn =>
    .retFn "fdreSilTicks" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let v2In : FdreIn.qtype := { rst := inp.R, ce := inp.CE, d := inp.D }
        let (stTick, outV) := baseFn(st, v2In)
        let stN := if inp.tick_C then stTick else if inp.R then $fdreAsyncRst else st
        (stN, outV))

/-- Mutant 1 (FDRE): synchronous-only reset (drops async `fdreAsyncRst` when `!tick_C && R`). -/
def qFdreCosimMut : QSeqModule SilFdreTicksIn FdreState.qtype .bool :=
  mkSeq "fdre_cosim_mut_sync_rst" <|
    bindQFns (qFdreCosim.step _ _) fun baseFn =>
    .retFn "fdreMut" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let v2In : FdreIn.qtype := { rst := inp.R, ce := inp.CE, d := inp.D }
        let (stTick, outV) := baseFn(st, v2In)
        let stN := if inp.tick_C then stTick else st
        (stN, outV))

structure RamTargetSpec where
  tag        : String
  family     : String
  moduleName : String
  dataW      : Nat

def ramInstances : List RamTargetSpec :=
  let m4 :=
    "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW_1" ++
      "0_DW_32"
  let m0 := "Ram_1w_1rs_RAM_DP_1024_32_400_20_0_a_20_0_a_20_I_rbs_rbif_slavedp_AW_10_DW_32"
  let t0 :=
    "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_22"
  let b0 :=
    "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_64"
  [ { tag := "dcache_ways_3_data", family := "1024x32_wrmask1", moduleName := m4 ++ "0",
      dataW := 32 }
  , { tag := "dcache_ways_2_data", family := "1024x32_wrmask1", moduleName := m4 ++ "1",
      dataW := 32 }
  , { tag := "dcache_ways_1_data", family := "1024x32_wrmask1", moduleName := m4 ++ "2",
      dataW := 32 }
  , { tag := "dcache_ways_0_data", family := "1024x32_wrmask1", moduleName := m4 ++ "3",
      dataW := 32 }
  , { tag := "mbox_bank_0",        family := "1024x32_wrmask0", moduleName := m0 ++ "0",
      dataW := 32 }
  , { tag := "mbox_bank_1",        family := "1024x32_wrmask0", moduleName := m0 ++ "1",
      dataW := 32 }
  , { tag := "dcache_ways_3_tags", family := "128x22",          moduleName := t0 ++ "0",
      dataW := 22 }
  , { tag := "dcache_ways_2_tags", family := "128x22",          moduleName := t0 ++ "1",
      dataW := 22 }
  , { tag := "dcache_ways_1_tags", family := "128x22",          moduleName := t0 ++ "2",
      dataW := 22 }
  , { tag := "dcache_ways_0_tags", family := "128x22",          moduleName := t0 ++ "3",
      dataW := 22 }
  , { tag := "icache_ways_0_tags", family := "128x22",          moduleName := t0 ++ "4",
      dataW := 22 }
  , { tag := "icache_ways_1_tags", family := "128x22",          moduleName := t0 ++ "5",
      dataW := 22 }
  , { tag := "icache_ways_2_tags", family := "128x22",          moduleName := t0 ++ "6",
      dataW := 22 }
  , { tag := "icache_ways_3_tags", family := "128x22",          moduleName := t0 ++ "7",
      dataW := 22 }
  , { tag := "icache_banks_3",     family := "512x64",          moduleName := b0 ++ "0",
      dataW := 64 }
  , { tag := "icache_banks_2",     family := "512x64",          moduleName := b0 ++ "1",
      dataW := 64 }
  , { tag := "icache_banks_1",     family := "512x64",          moduleName := b0 ++ "2",
      dataW := 64 }
  , { tag := "icache_banks_0",     family := "512x64",          moduleName := b0 ++ "3",
      dataW := 64 } ]

def isRamScanInPort (p : String) : Bool :=
  p == "test_se" || p.startsWith "test_si" ||
  p == "Internal_scan_in" || p == "ScanCompression_mode_in"

def tieOffScanPorts (m : NetlistModule) : NetlistModule :=
  let scanIns := m.ports.filter isRamScanInPort
  let ports' :=
    m.ports.filter fun p =>
      !isRamScanInPort p && !LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness.isScanOutPort p
  let decls' := m.decls.map fun d =>
    if isRamScanInPort d.name ||
      LeanQbe.T.Examples.Quartz.Bao1x.Silicon.Harness.isScanOutPort d.name then { d with dir :=
        none } else d
  let newAssigns := scanIns.map fun p => { lhs := .ident p, rhs := .const [false] : AssignStmt }
  { m with ports := ports', decls := decls', assigns := newAssigns ++ m.assigns }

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

def topoSortDriversLocal (ds : List CombNetDriver) : Except String (List CombNetDriver) := do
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
  let mut q : Array NetId := #[]
  for d in ds do
    if indeg.getD d.outId 0 == 0 then q := q.push d.outId
  let mut out : Array CombNetDriver := #[]
  let mut idx := 0
  while idx < q.size do
    let cur := q[idx]!; idx := idx + 1
    if let some d := drvMap[cur]? then out := out.push d
    for nxt in revEdges.getD cur [] do
      let prev := indeg.getD nxt 0
      if prev > 0 then
        let c := prev - 1
        indeg := indeg.insert nxt c
        if c == 0 then q := q.push nxt
  if out.size != ds.length then .error s!"topoSortDrivers cycle: {out.size}/{ds.length}"
  .ok out.toList

def buildRamSiliconBundle (canonDesign : Array Hier.NetModule) (modName : String) :
    Except String (ClockTraceReport × AigerSeq) := do
  let (flatMod, flatLib) ← Hier.flattenDesign canonDesign modName tsmcLib
  let (cutModRaw, _) ← cutBlackboxes flatMod flatLib
  let cutMod := tieOffScanPorts cutModRaw
  let icgs ← extractIcgConns cutMod
  let sigToVerilogExpr : Signal → LeanQbe.T.Examples.Cec.Netlist.Expr
    | .const b => .const [b]
    | .net nb  => .bitSelect nb.name nb.bit
  let mut probePorts : List String := []
  let mut probeDecls : List NetDecl := []
  let mut probeAssigns : List AssignStmt := []
  let mut idx := 0
  for icg in icgs do
    for (tag, s) in [("cp", icg.CP), ("e", icg.E), ("te", icg.TE), ("q", icg.Q)] do
      let pname := s!"__ram_icg_probe_{idx}_{tag}"
      probePorts := probePorts ++ [pname]
      probeDecls := probeDecls ++ [{ name := pname, dir := some .output, range := none }]
      probeAssigns := probeAssigns ++ [{ lhs := .ident pname, rhs := sigToVerilogExpr s }]
    idx := idx + 1
  let probeMod : NetlistModule :=
    { cutMod with ports := cutMod.ports ++ probePorts, decls := cutMod.decls ++ probeDecls
                , assigns := cutMod.assigns ++ probeAssigns }
  let (nlProbe, rep) ← buildRawElabCore probeMod flatLib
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
        | .const b => .ok (.const b)
        | .net x => .ok (.net x)
        | e => .error s!"unexpected probe drv expr {repr e}"
      | none => .error s!"missing probe drv for id {id}"
    | none => .error s!"missing probe sig {pIdx}"
  let mut extraDrvs : List CombNetDriver := []
  let mut nextNetId := nlProbe.numNets
  for k in [:icgs.length] do
    let cpNs ← resolveProbe (4 * k + 0)
    let eNs  ← resolveProbe (4 * k + 1)
    let teNs ← resolveProbe (4 * k + 2)
    let qNs  ← resolveProbe (4 * k + 3)
    let qId ← match qNs with
      | .net id => .ok id
      | other => .error s!"expected net for icg Q, got {repr other}"
    let orId := nextNetId; nextNetId := nextNetId + 1
    extraDrvs := extraDrvs ++
      [ { outId := orId, expr := .or (netSigToCombExpr eNs) (netSigToCombExpr teNs) }
      , { outId := qId,  expr := .and (netSigToCombExpr cpNs) (.net orId) } ]
  let keptDrvs := nlProbe.drivers.filter fun d => !probeOutIds.contains d.outId
  let sortedDrvs ← topoSortDriversLocal (keptDrvs ++ extraDrvs)
  let nlBase : ElabNetlist :=
    { nlProbe with numNets := nextNetId, poSigs := realPoSigs, drivers := sortedDrvs }
  let mut doms : Array ClockDomain := #[]
  for f in nlBase.flops do
    let d : ClockDomain := { rootClock := f.rootClock, clkPol := f.clkPol }
    if !doms.contains d then doms := doms.push d
  let nlRev := revElabIo (ticksToEnables nlBase doms)
  let some aig := fastElabToAigerSeq nlRev | .error s!"fastElabToAigerSeq failed on {modName}"
  .ok (rep, aig)

def tracedFlopKeys (rep : ClockTraceReport) : Array String := Id.run do
  let mut laneCounts : Std.HashMap String Nat := {}
  for tf in rep.flops do
    let (instClean, _) := unwrapFlopInst tf.instName
    laneCounts := laneCounts.insert instClean (laneCounts.getD instClean 0 + 1)
  let mut keys : Array String := #[]
  for tf in rep.flops do
    let (instClean, subLane) := unwrapFlopInst tf.instName
    let nLanes := laneCounts.getD instClean 1
    let lane := if nLanes > 1 then subLane else tf.laneIdx
    keys := keys.push (regKey instClean lane nLanes)
  return keys

def ramSiKeyToPath (rk : String) : Except String (List String × Nat × Bool) := do
  let parseBit (pfx : String) : Option Nat :=
    (rk.dropPrefix? pfx).bind fun rest => (rest.dropSuffix? "]").bind fun s => s.toString.toNat?
  if let some b := (parseBit "rbmux/undft_qa_reg_[" <|> parseBit "rbmux/undft_qa_reg[") then
    return (["undftQa"], b, false)
  else if let some b := (parseBit "rbmux/undft_qb_reg_[" <|> parseBit "rbmux/undft_qb_reg[") then
    return (["undftQb"], b, false)
  else
    .error s!"unexpected Ram_1w_1rs flop regKey: {rk}"

def verifySramWrappers (ctx : SiliconDesignCtx) : IO (Array ShardCecResult) := do
  IO.println "=== [1/5] SramWrappers (`1,249` FF = 18 SRAM + 1 fdre_cosim) ==="
  let gRamM4  ← compileSeq (qRam1w1rsSil geom1024x32m4)
  let gRamM0  ← compileSeq (qRam1w1rsSil geom1024x32)
  let gRam128 ← compileSeq (qRam1w1rsSil geom128x22)
  let gRam512 ← compileSeq (qRam1w1rsSil geom512x64)
  let ramSpec (fam : String) : AigerSeq :=
    if fam == "1024x32_wrmask1" then gRamM4
    else if fam == "1024x32_wrmask0" then gRamM0
    else if fam == "128x22" then gRam128
    else gRam512

  let mut tasks : Array (Task (Except IO.Error ShardCecResult)) := #[]
  for m in ramInstances do
    let (rep, gImpl) ← IO.ofExcept <| buildRamSiliconBundle ctx.canonDesign m.moduleName
    let gSpec := ramSpec m.family
    let (_,
      rm) ← IO.ofExcept <| buildPermFromNetlistFlops (RamObsState m.dataW) (tracedFlopKeys rep)
        ramSiKeyToPath false
    let t ← IO.asTask (prio :=
      .dedicated) (runSinglePairCec s!"sram_{m.tag}" 20 false gSpec gImpl rm)
    tasks := tasks.push t

  -- `fdre_cosim` (`1` FF: single-clock + multi-clock ticks with `fdreAsyncRst` + sync-rst mutant)
  let lowerFdre := fun (useTicks : Bool) => do
    let hu ← IO.ofExcept <| buildModuleHarness ctx.rawDesign ctx.canonDesign ctx.flopTable
      "fdre_cosim"
      (if useTicks then "H_fdre_ticks" else "H_fdre") (some "fdre_cosim") {}
    let dH ← IO.ofExcept <| appendHarnessToDesign ctx.canonDesign tsmcLib hu.harnessVerilog
    let (fm0, flib) ← IO.ofExcept <| Hier.flattenDesign dH hu.harnessName tsmcLib {}
    let (fm, _) ← IO.ofExcept <| cutBlackboxes fm0 flib
    let (nlRaw, rep, doms) ←
      if useTicks then
        let (n, r) ← IO.ofExcept <| elaborateModuleMultiClock fm flib false
        pure (n, r, n.clockDomains)
      else
        let (n, r) ← IO.ofExcept <| elaborateModule fm flib
        pure (n, r, n.clockDomains)
    let nlStep := if useTicks then ticksToEnables nlRaw doms else nlRaw
    let some aig := fastElabToAigerSeq (revElabIo nlStep) | throw <| IO.userError "fdre aig failed"
    pure (hu.poMaskLsb, rep, aig)

  let (mask1, rep1, gImplF1) ← lowerFdre false
  let (maskT, repT, gImplFT) ← lowerFdre true
  let gSpecF1 ← compileSeq qFdreCosimSil
  let gSpecFT ← compileSeq qFdreCosimSilTicks
  let gMutFT  ← compileSeq qFdreCosimMut
  let fdreMap := fun (_ : String) => Except.ok (["q"], 0, false)
  let (_,
    rmF1) ← IO.ofExcept <| buildPermFromNetlistFlops FdreState.qtype (tracedFlopKeys rep1) fdreMap
      false
  let (_,
    rmFT) ← IO.ofExcept <| buildPermFromNetlistFlops FdreState.qtype (tracedFlopKeys repT) fdreMap
      false

  tasks := tasks.push (← IO.asTask (prio := .dedicated)
    (runSinglePairCec "fdre_single" 20 false (maskAigerOutputs mask1 gSpecF1) (maskAigerOutputs
      mask1 gImplF1) rmF1))
  tasks := tasks.push (← IO.asTask (prio := .dedicated)
    (runSinglePairCec "fdre_ticks_async_rst" 20 false (maskAigerOutputs maskT gSpecFT)
      (maskAigerOutputs maskT gImplFT) rmFT))
  tasks := tasks.push (← IO.asTask (prio := .dedicated)
    (runSinglePairCec "mut_fdre_sync_rst" 10 true (maskAigerOutputs maskT gMutFT) (maskAigerOutputs
      maskT gImplFT) rmFT))

  let mut out : Array ShardCecResult := #[]
  for t in tasks do
    out := out.push (← IO.ofExcept t.get)
  return out

/-! ## 2. Unit 2: `Mmu` (`831` FF + `ptwCmdAddr` + Decision-17 Fault Classifiers) -/

abbrev SilMmuIn : QType := .struct "SilMmuIn"
  [ ("reset", .bool), ("flushAll", .bool), ("contextSwitching", .bool)
  , ("pipeNoExcPending", .bool), ("execNotStuck", .bool), ("dcacheExecRefill", .bool)
  , ("dbusIsWrite", .bool), ("execValid", .bool), ("memValid", .bool), ("memEnable", .bool)
  , ("lastStageValid", .bool), ("satpMode", .bool), ("statusSum", .bool), ("statusMxr", .bool)
  , ("statusMprv", .bool), ("priv", .bits 2), ("mpp", .bits 2), ("godmode", .bool)
  , ("ibusValid", .bool), ("dbusBypass", .bool), ("ibusVaHi", .bits 20), ("dbusVaHi", .bits 20)
  , ("dBusRsp", PtwRsp.qtype) ]

abbrev SilMmuOut : QType := .struct "SilMmuOut"
  [ ("itlb", ItlbOut.qtype), ("dtlb", DtlbOut.qtype) ]

def qMmuSil : QSeqModule SilMmuIn MmuState.qtype SilMmuOut :=
  mkSeq "MmuSilicon" <|
    bindQFns (mmuLookup.body _ _) fun lkpFn =>
    bindQFns (mmuNext.body _ _) fun nxtFn =>
    .retFn "mmuSil" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let csr : MmuCsrCtrl.qtype :=
          { satpMode := inp.satpMode, satpPpn20 := 0#20
          , sum := inp.statusSum, mxr := inp.statusMxr, mprv := inp.statusMprv }
        let lkpIn : MmuLookupIn.qtype :=
          { st := st, csr := csr, priv := inp.priv, mpp := inp.mpp
          , godmode := inp.godmode, dbusBypass := inp.dbusBypass
          , dbusIsWrite := inp.dbusIsWrite, ibusVaHi := inp.ibusVaHi, dbusVaHi := inp.dbusVaHi }
        let lkp := lkpFn(lkpIn)
        let late : MmuLateIn.qtype :=
          { flushAll := inp.flushAll, contextSwitching := inp.contextSwitching
          , pipeNoExcPending := inp.pipeNoExcPending, execNotStuck := inp.execNotStuck
          , dcacheExecRefill := inp.dcacheExecRefill, execValid := inp.execValid
          , memValid := inp.memValid, memEnable := inp.memEnable
          , lastStageValid := inp.lastStageValid, ibusValid := inp.ibusValid
          , ibusVaHi := inp.ibusVaHi, dbusVaHi := inp.dbusVaHi, dBusRsp := inp.dBusRsp }
        let stN := nxtFn(inp.reset, (st, (lkp, late)))
        (stN, { itlb := lkp.itlb, dtlb := lkp.dtlb : SilMmuOut }))

/-- Mutant 2 (MMU 831 FF): drops `SFENCE.VMA` (`flushAll`) TLB invalidation. -/
def qMmuMut : QSeqModule SilMmuIn MmuState.qtype SilMmuOut :=
  mkSeq "MmuMutNoFlush" <|
    bindQFns (qMmuSil.step _ _) fun baseFn =>
    .retFn "mmuMut" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        baseFn(st, { inp with flushAll := false }))

abbrev SilPtwCmdIn : QType := .struct "SilPtwCmdIn"
  [ ("state", .bits 3), ("satp_ppn20", .bits 20)
  , ("pte_ppn1", .bits 10), ("pte_ppn0", .bits 10)
  , ("vpn1", .bits 10), ("vpn0", .bits 10) ]

def qMmuPtwCmd : QCombModule SilPtwCmdIn (.bits 30) :=
  mkCombE "MmuPtwCmd" fun i =>
    (quartz|
      let ptw : PtwStateRec.qtype :=
        { state := i.state, portSortedOh := 0#2, vpn1 := i.vpn1, vpn0 := i.vpn0
        , ptePpn1 := i.pte_ppn1, ptePpn0 := i.pte_ppn0
        , rsp := const(PtwRsp.qtype.default) }
      $sv32PtwAddr(ptw, i.satp_ppn20))

-- Decision-17 cross-module equivalence checks (`Mmu.itlbFault` vs `ICache.itlbFaultClass`,
-- `Mmu.dtlbFault` vs `DataCache.dcacheBadPerm`)
abbrev FaultCmpItlbIn : QType := .struct "FaultCmpItlbIn"
  [ ("tlb", ITlbLatch), ("hitError", .bool) ]

def qItlbFaultFromMmu : QCombModule FaultCmpItlbIn ItlbFaultOut.qtype :=
  mkCombE "itlbFault_from_Mmu" fun i =>
    (quartz| $itlbFault(i.tlb.isPaging, i.tlb.allowExec, i.tlb.exception, i.tlb.refilling,
      i.hitError))

def qItlbFaultFromICache : QCombModule FaultCmpItlbIn ItlbFaultOut.qtype :=
  mkCombE "itlbFault_from_ICache" fun i =>
    (quartz|
      let f := $itlbFaultClass(i.tlb)
      { mmuFault := f.mmuFault, accessErr := i.hitError || f.nonPagingErr
      , pageFault := f.mmuException : ItlbFaultOut.qtype })

abbrev FaultCmpDtlbIn : QType := .struct "FaultCmpDtlbIn"
  [ ("wbValid", .bool), ("mmu", DCacheMmuRsp), ("isWrite", .bool), ("isAmo", .bool) ]

def qDtlbFaultFromMmu : QCombModule FaultCmpDtlbIn DtlbFaultOut.qtype :=
  mkCombE "dtlbFault_from_Mmu" fun i =>
    (quartz| $dtlbFault(i.wbValid, i.mmu.isPaging, i.mmu.isIoAccess, i.mmu.allowRead,
                        i.mmu.allowWrite, i.mmu.exception, i.isWrite, i.isAmo))

def qDtlbFaultFromDataCache : QCombModule FaultCmpDtlbIn DtlbFaultOut.qtype :=
  mkCombE "dtlbFault_from_DataCache" fun i =>
    (quartz|
      let badPerm := $dcacheBadPerm(i.mmu, i.isWrite, i.isAmo)
      let lsFault := i.wbValid && (i.mmu.exception || badPerm)
      { badPerm := badPerm, lsFault := lsFault
      , accessFault := lsFault && !i.mmu.isPaging && !i.mmu.isIoAccess
      , pageFault := lsFault && i.mmu.isPaging : DtlbFaultOut.qtype })

def vexModName : String :=
  "VexRiscvAxi4_I_rbif_rdram512x64_rbif_slavedp_AW_9_DW_64I_rbif_rdram128x22_rbif_slavedp_AW_7" ++
    "_DW_22I_rbif_rdram1kx32_rbif_slavedp_AW_10_DW_32"

def vexMmuCutMods : Std.HashSet String := Std.HashSet.ofList
  [ "InstructionCache_I_rbif_rdram512x64_rbif_slavedp_AW_9_DW_64I_rbif_rdram128x22_rbif_slaved" ++
    "p_AW_7_DW_22"
  , "DataCache_I_rbif_rdram1kx32_rbif_slavedp_AW_10_DW_32I_rbif_rdram128x22_rbif_slavedp_AW_7_DW_22"
  , "VexRiscvAxi4_clint_1_I_clint_4096"
  , "rbif_rdram1kx32_rbif_slavedp_AW_10_DW_32"
  , "rbif_rdram128x22_rbif_slavedp_AW_7_DW_22"
  , "rbif_rdram512x64_rbif_slavedp_AW_9_DW_64" ]

def stripPfx (s pfx : String) : String :=
  if s.startsWith pfx then (s.drop pfx.length).toString else s

def stripFlopSuffix (instName : String) : String × Nat :=
  let noU := stripPfx instName "u/"
  let base := if noU.endsWith "/f" then (noU.dropEnd 2).toString else noU
  let len := base.length
  if len >= 3 then
    let tail3 := (base.drop (len - 3)).toString
    if tail3 == "/u1" then ((base.dropEnd 3).toString, 1)
    else if tail3 == "/u2" then ((base.dropEnd 3).toString, 2)
    else if tail3 == "/u3" then ((base.dropEnd 3).toString, 3)
    else if tail3 == "/u4" then ((base.dropEnd 3).toString, 4)
    else (base, 0)
  else (base, 0)

def parseWireBitSuffix (wname : String) : Option (String × Nat) := Id.run do
  let parts := wname.splitOn "_"
  if parts.length >= 3 && parts.getLast! == "" then
    let bitStr := parts[parts.length - 2]!
    if let some b := bitStr.toNat? then
      return some (String.intercalate "_" (parts.take (parts.length - 2)), b)
  return none

def mapMmuFlopKey (rtlNet : String) (bitIdx : Nat) : Option (List String × Nat) := do
  let s := stripPfx rtlNet "MmuPlugin_"
  if s.startsWith "ports_" then
    let rest := (s.drop 6).toString
    let side ← if rest.startsWith "0_" then some "itlb" else if rest.startsWith "1_"
      then some "dtlb" else none
    let afterPort := (rest.drop 2).toString
    if afterPort.startsWith "cache_" then
      let cRest := (afterPort.drop 6).toString
      let wayIdx := cRest.front.toNat - '0'.toNat
      if wayIdx >= 8 || ((cRest.drop 1).take 1).toString != "_" then none
      let w := toString wayIdx
      match (cRest.drop 2).toString with
      | "valid"             => some ([side, "ways", w, "tag", "valid"], 0)
      | "superPage"         => some ([side, "ways", w, "tag", "superPage"], 0)
      | "virtualAddress_1"  => some ([side, "ways", w, "tag", "vpn1"], bitIdx)
      | "virtualAddress_0"  => some ([side, "ways", w, "tag", "vpn0"], bitIdx)
      | "exception"         => some ([side, "ways", w, "exception"], 0)
      | "allowExecute"      => some ([side, "ways", w, "allowExecute"], 0)
      | "allowWrite"        => some ([side, "ways", w, "allowWrite"], 0)
      | "allowRead"         => some ([side, "ways", w, "allowRead"], 0)
      | "allowUser"         => some ([side, "ways", w, "allowUser"], 0)
      | "physicalAddress_1" => some ([side, "ways", w, "ppn1"], bitIdx)
      | "physicalAddress_0" => some ([side, "ways", w, "ppn0"], bitIdx)
      | _ => none
    else if afterPort == "entryToReplace_value" then
      some ([side, "entryToReplace"], bitIdx)
    else none
  else if s.startsWith "shared_" then
    match (s.drop 7).toString with
    | "state_1"                     => some (["ptw", "state"], bitIdx)
    | "portSortedOh"                => some (["ptw", "portSortedOh"], bitIdx)
    | "vpn_1"                       => some (["ptw", "vpn1"], bitIdx)
    | "vpn_0"                       => some (["ptw", "vpn0"], bitIdx)
    | "pteBuffer_PPN1"              => some (["ptw", "ptePpn1"], bitIdx)
    | "pteBuffer_PPN0"              => some (["ptw", "ptePpn0"], bitIdx)
    | "dBusRspStaged_valid"         => some (["ptw", "rsp", "valid"], 0)
    | "dBusRspStaged_payload_error" => some (["ptw", "rsp", "error"], 0)
    | "dBusRspStaged_payload_redo"  => some (["ptw", "rsp", "redo"], 0)
    | "dBusRspStaged_payload_data"  =>
      match bitIdx with
      | 0 => some (["ptw", "rsp", "pte", "v"], 0)
      | 1 => some (["ptw", "rsp", "pte", "r"], 0)
      | 2 => some (["ptw", "rsp", "pte", "w"], 0)
      | 3 => some (["ptw", "rsp", "pte", "x"], 0)
      | 4 => some (["ptw", "rsp", "pte", "u"], 0)
      | b =>
        if 10 <= b && b <= 19 then some (["ptw", "rsp", "pte", "ppn0"], b - 10)
        else if 20 <= b && b <= 29 then some (["ptw", "rsp", "pte", "ppn1"], b - 20)
        else none
    | _ => none
  else none

def mapExtFlopKey (rtlNet : String) (bitIdx : Nat) : Option String :=
  match rtlNet with
  | "MmuPlugin_satp_mode"  => some "satpMode"
  | "MmuPlugin_status_sum" => some "statusSum"
  | "MmuPlugin_status_mxr" => some "statusMxr"
  | "MmuPlugin_status_mprv" => some "statusMprv"
  | "DebugPlugin_godmode"  => some "godmode"
  | "u_zz_CsrPlugin_privilege" => some s!"priv[{bitIdx}]"
  | "CsrPlugin_mstatus_MPP"    => some s!"mpp[{bitIdx}]"
  | "u_zz_IBusCachedPlugin_iBusRsp_stages_1_input_valid_1" => some "ibusValid"
  | "IBusCachedPlugin_fetchPc_pcReg" =>
    if 12 <= bitIdx && bitIdx <= 31 then some s!"ibusVaHi[{bitIdx - 12}]" else none
  | "execute_to_memory_IS_DBUS_SHARING" => some "dbusBypass"
  | "memory_REGFILE_WRITE_DATA" =>
    if 12 <= bitIdx && bitIdx <= 31 then some s!"dbusVaHi[{bitIdx - 12}]"
    else if 2 <= bitIdx && bitIdx <= 31 then some s!"regfileData[{bitIdx}]"
    else none
  | "execute_arbitration_isValid" => some "execValid"
  | "memory_arbitration_isValid"  => some "memValid"
  | "execute_to_memory_MEMORY_ENABLE" => some "memEnable"
  | "writeBack_arbitration_isValid"   => some "lastStageValid"
  | "MmuPlugin_satp_ppn" => some s!"satpPpn[{bitIdx}]"
  | _ => none

def resolveRawCellQ (srcMod : NetlistModule) :
    Except String (Std.HashMap (String × Nat) (String × Nat)) := do
  let mut res : Std.HashMap (String × Nat) (String × Nat) := {}
  for inst in srcMod.insts do
    let hasQ := inst.conns.any fun c => c.port == "Q" || c.port == "Q1"
    for conn in inst.conns do
      let laneOpt : Option Nat :=
        match conn.port with
        | "Q" => some 0 | "QN" => if !hasQ then some 0 else none
        | "Q1" => some 1 | "Q2" => some 2 | "Q3" => some 3 | "Q4" => some 4 | _ => none
      if let some lane := laneOpt then
        let stem := (inst.instName.splitOn "_reg").headD inst.instName
        if let some expr := conn.expr then
          let bit? : Option Nat :=
            match expr with
            | .bitSelect nm b =>
              if nm == "MmuPlugin_shared_dBusRsp_pte_PPN0" then some (b + 10)
              else if nm == "MmuPlugin_shared_dBusRsp_pte_PPN1" then some (b + 20)
              else if !nm.startsWith "MmuPlugin_" && nm.endsWith "_physical" then
                some (if stem.endsWith "_1" then b - 22 else b - 12)
              else if nm == "n" && lane >= 1 then
                match inst.instName.splitOn "_reg_" with
                | [_, tail] =>
                  match (tail.splitOn "_").filter (· != "") with
                  | [hiS, _] => hiS.toNat?.map (fun hi => hi + 1 - lane)
                  | _ => none
                | _ => none
              else some b
            | .ident nm =>
              match parseWireBitSuffix nm with
              | some (_, b) => some b
              | none =>
                if inst.instName == "MmuPlugin_ports_1_cache_2_virtualAddress_0_reg_8_4_2_" &&
                  lane == 4 then some 2
                else
                  match inst.instName.splitOn "_reg_" with
                  | [_, tail] =>
                    match (tail.splitOn "_").filter (· != "") with
                    | [bs] => bs.toNat? | _ => some 0
                  | _ => some 0
            | _ => none
          if let some bitIdx := bit? then
            res := res.insert (inst.instName, lane) (stem, bitIdx)
  .ok res

structure MmuSilCtx where
  nlRaw          : ElabNetlist
  drvMap         : Std.HashMap NetId CombNetDriver
  piByName       : Std.HashMap String NetId
  poByName       : Std.HashMap String NetSig
  probeByName    : Std.HashMap String NetId
  mmuFlopByPath  : Std.HashMap (List String × Nat) ElabFlop
  extFlopMap     : Std.HashMap String ElabFlop

def buildMmuSilCtx (design : SiliconDesignCtx) : IO MmuSilCtx := do
  let some srcMod := design.rawDesign.modules.find? (·.name.startsWith "VexRiscvAxi4_")
    | throw <| IO.userError "VexRiscvAxi4_* not found"
  let vexNm := srcMod.name
  let rawQMap ← IO.ofExcept (resolveRawCellQ srcMod)
  let hu ← IO.ofExcept (buildModuleHarness design.rawDesign design.canonDesign design.flopTable
    vexNm (cutMods := vexMmuCutMods))
  let design' ← IO.ofExcept (appendHarnessToDesign design.canonDesign tsmcLib hu.harnessVerilog)
  let (flatMod,
    flatLib) ← IO.ofExcept (Hier.flattenDesign design' hu.harnessName tsmcLib vexMmuCutMods)
  let (cutMod0, _) ← IO.ofExcept (cutBlackboxes flatMod flatLib)
  let probeWires := #["u/n12552", "u/n12599", "u/n5129", "u/n12550", "u/n11748"]
  let mut probePorts : List String := []
  let mut probeDecls : List NetDecl := []
  let mut probeAssigns : List AssignStmt := []
  for i in [:probeWires.size] do
    let pname := s!"__pr_{i}"
    probePorts := probePorts ++ [pname]
    probeDecls := probeDecls ++ [{ name := pname, dir := some .output, range := none }]
    probeAssigns := probeAssigns ++ [{ lhs := .ident pname, rhs := .bitSelect probeWires[i]! 0 }]
  let cutMod : NetlistModule :=
    { cutMod0 with ports := cutMod0.ports ++ probePorts, decls := cutMod0.decls ++ probeDecls
                 , assigns := cutMod0.assigns ++ probeAssigns }
  let (nlRaw, _) ← IO.ofExcept (elaborateModuleMultiClock cutMod flatLib false)
  let drvMap : Std.HashMap NetId CombNetDriver :=
    nlRaw.drivers.foldl (fun mp d => mp.insert d.outId d) {}
  let declMap : Std.HashMap String NetDecl := cutMod.decls.foldl (fun mp d => mp.insert d.name d) {}
  let mut piByName : Std.HashMap String NetId := {}
  let mut poByName : Std.HashMap String NetSig := {}
  let mut piIdx := 0; let mut poIdx := 0
  for p in cutMod.ports do
    let d := declMap[p]!
    for idx in d.indices do
      let bname := s!"{p}[{idx}]"
      match d.dir with
      | some .input  => piByName := piByName.insert bname nlRaw.piIds[piIdx]!; piIdx := piIdx + 1
      | some .output => poByName := poByName.insert bname nlRaw.poSigs[poIdx]!; poIdx := poIdx + 1
      | _ => pure ()
  let unwrapProbe (sig : NetSig) : NetId :=
    match sig with
    | .const _ => 0
    | .net nid =>
      match drvMap[nid]? with
      | some d => (match d.expr with | .net o => o | _ => nid)
      | none => nid
  let mut probeByName : Std.HashMap String NetId := {}
  for i in [:probeWires.size] do
    probeByName :=
      probeByName.insert (stripPfx probeWires[i]! "u/") (unwrapProbe poByName[s!"__pr_{i}[0]"]!)
  let mut mmuFlopByPath : Std.HashMap (List String × Nat) ElabFlop := {}
  let mut extFlopMap : Std.HashMap String ElabFlop := {}
  for f in nlRaw.flops do
    let (rawInst, lane) := stripFlopSuffix f.instName
    if let some (rtlNm, bitIdx) := rawQMap[(rawInst, lane)]? then
      if rtlNm.startsWith "MmuPlugin_" then
        if let some k := mapMmuFlopKey rtlNm bitIdx then
          mmuFlopByPath := mmuFlopByPath.insert k f
        if let some k := mapExtFlopKey rtlNm bitIdx then
          extFlopMap := extFlopMap.insert k f
      else
        let rtlNmNorm :=
          if rawInst.startsWith "execute_to_memory_REGFILE_WRITE_DATA"
            then "memory_REGFILE_WRITE_DATA"
          else if rawInst.startsWith "execute_to_memory_MEMORY_ENABLE"
            then "execute_to_memory_MEMORY_ENABLE"
          else if rawInst.startsWith "execute_to_memory_IS_DBUS_SHARING"
            then "execute_to_memory_IS_DBUS_SHARING"
          else if rawInst.startsWith "execute_arbitration_isValid"
            then "execute_arbitration_isValid"
          else if rawInst.startsWith "memory_arbitration_isValid" then "memory_arbitration_isValid"
          else if rawInst.startsWith "writeBack_arbitration_isValid"
            then "writeBack_arbitration_isValid"
          else if rawInst.startsWith "DebugPlugin_godmode" then "DebugPlugin_godmode"
          else if rawInst.startsWith "CsrPlugin_mstatus_MPP" then "CsrPlugin_mstatus_MPP"
          else if rawInst.startsWith "u_zz_CsrPlugin_privilege" then "u_zz_CsrPlugin_privilege"
          else if rawInst.startsWith "u_zz_IBusCachedPlugin_iBusRsp_stages_1_input_valid_1"
            then "u_zz_IBusCachedPlugin_iBusRsp_stages_1_input_valid_1"
          else if rawInst.startsWith "IBusCachedPlugin_fetchPc_pcReg"
            then "IBusCachedPlugin_fetchPc_pcReg"
          else rtlNm
        if let some k := mapExtFlopKey rtlNmNorm bitIdx then
          extFlopMap := extFlopMap.insert k f
  return { nlRaw, drvMap, piByName, poByName, probeByName, mmuFlopByPath, extFlopMap }

def simplifyCombExpr (cm : Std.HashMap NetId Bool) : CombNetExpr → CombNetExpr
  | .const b => .const b
  | .net nid => match cm[nid]? with | some b => .const b | none => .net nid
  | .not e => match simplifyCombExpr cm e with | .const b => .const (!b) | e' => .not e'
  | .and a b =>
    match simplifyCombExpr cm a, simplifyCombExpr cm b with
    | .const false, _ | _, .const false => .const false
    | .const true, b' => b' | a', .const true => a' | a', b' => .and a' b'
  | .or a b =>
    match simplifyCombExpr cm a, simplifyCombExpr cm b with
    | .const true, _ | _, .const true => .const true
    | .const false, b' => b' | a', .const false => a' | a', b' => .or a' b'
  | .xor a b =>
    match simplifyCombExpr cm a, simplifyCombExpr cm b with
    | .const c1, .const c2 => .const (c1 != c2)
    | .const false, b' => b' | a', .const false => a'
    | .const true, b' => .not b' | a', .const true => .not a' | a', b' => .xor a' b'
  | .ite c t f =>
    let t' := simplifyCombExpr cm t; let f' := simplifyCombExpr cm f
    match simplifyCombExpr cm c with
    | .const true => t' | .const false => f' | c' => if t' == f' then t' else .ite c' t' f'

def simplifyNetSig (cm : Std.HashMap NetId Bool) : NetSig → NetSig
  | .const b => .const b | .net nid => match cm[nid]? with | some b => .const b | none => .net nid

def evalConst? : CombNetExpr → Option Bool
  | .const b => some b
  | .not e => (evalConst? e).map (!·)
  | .and a b =>
    match evalConst? a, evalConst? b with
    | some false, _ | _, some false => some false
    | some true, y => y | x, some true => x | _, _ => none
  | .or a b =>
    match evalConst? a, evalConst? b with
    | some true, _ | _, some true => some true
    | some false, y => y | x, some false => x | _, _ => none
  | .xor a b =>
    match evalConst? a, evalConst? b with | some x, some y => some (x != y) | _, _ => none
  | .ite c t f =>
    match evalConst? c with | some true => evalConst? t | some false => evalConst? f | none => none
  | .net _ => none

structure CutNetBinding where
  bitName     : String
  targetNetId : NetId
  inverted    : Bool := false

def sliceElabSubcircuit (ctx : MmuSilCtx) (label : String)
    (inBitNames : Array String) (bindings : Array CutNetBinding)
    (keptFlops : Array ElabFlop) (poSigsIn : Array NetSig)
    (constOverrides : List (NetId × Bool) := []) : Except String ElabNetlist := do
  let mut nextId := ctx.nlRaw.numNets
  let bindMap : Std.HashMap String CutNetBinding :=
    bindings.foldl (fun m b => m.insert b.bitName b) {}
  let mut piIds : Array NetId := Array.mkEmpty inBitNames.size
  let mut piSet : Std.HashSet NetId := {}
  let mut extraDrvMap : Std.HashMap NetId CombNetExpr := {}
  let mut seenTarget : Std.HashSet NetId := {}
  for nm in inBitNames do
    if let some b := bindMap[nm]? then
      if seenTarget.contains b.targetNetId
        then .error s!"[{label}] duplicate targetNetId {b.targetNetId} for `{nm}`"
      seenTarget := seenTarget.insert b.targetNetId
      if b.inverted then
        let freshPi := nextId; nextId := nextId + 1
        piIds := piIds.push freshPi; piSet := piSet.insert freshPi
        extraDrvMap := extraDrvMap.insert b.targetNetId (.not (.net freshPi))
      else
        piIds := piIds.push b.targetNetId; piSet := piSet.insert b.targetNetId
    else
      let freshPi := nextId; nextId := nextId + 1
      piIds := piIds.push freshPi; piSet := piSet.insert freshPi
  let keptQSet : Std.HashSet NetId := keptFlops.foldl (fun s f => s.insert f.qId) {}
  let mut constMap : Std.HashMap NetId Bool := constOverrides.foldl (fun m (cid,
    bv) => m.insert cid bv) {}
  let mut simpDrvMap : Std.HashMap NetId CombNetExpr := extraDrvMap.toList.foldl (fun m (oid,
    e) => m.insert oid e) {}
  for d in ctx.nlRaw.drivers do
    if !piSet.contains d.outId && !keptQSet.contains d.outId && !extraDrvMap.contains d.outId &&
      !constMap.contains d.outId then
      let se := simplifyCombExpr constMap d.expr
      match evalConst? se with
      | some cv => constMap := constMap.insert d.outId cv
      | none    => simpDrvMap := simpDrvMap.insert d.outId se
  let poSigs := poSigsIn.map (simplifyNetSig constMap)
  let flops := keptFlops.map fun f =>
    { f with
      dSig := simplifyNetSig constMap f.dSig
      enConds := f.enConds.map fun e =>
        { e with enSig := simplifyNetSig constMap e.enSig
                 teSig? := e.teSig?.map (simplifyNetSig constMap) }
      rst :=
        { f.rst with sig? := f.rst.sig?.map (simplifyNetSig constMap)
                     setSig? := f.rst.setSig?.map (simplifyNetSig constMap) } }
  let mut roots : Array NetId := #[]
  for s in poSigs do for d in s.deps do roots := roots.push d
  for f in flops do
    for d in f.dSig.deps do roots := roots.push d
    for ec in f.enConds do
      for d in ec.enSig.deps do roots := roots.push d
      if let some ts := ec.teSig? then for d in ts.deps do roots := roots.push d
    for d in f.rst.deps do roots := roots.push d
  let allFlopMap : Std.HashMap NetId ElabFlop :=
    ctx.nlRaw.flops.foldl (fun mp f => mp.insert f.qId f) {}
  let mut visited : Std.HashSet NetId := {}
  let mut work := roots
  let mut neededIds : Std.HashSet NetId := {}
  let mut leakedFlops : Array String := #[]
  while !work.isEmpty do
    let nid := work.back!; work := work.pop
    if !visited.contains nid then
      visited := visited.insert nid
      if piSet.contains nid || keptQSet.contains nid then pure ()
      else if let some expr := simpDrvMap[nid]? then
        neededIds := neededIds.insert nid
        for dep in expr.deps do work := work.push dep
      else if let some badF := allFlopMap[nid]? then
        leakedFlops := leakedFlops.push s!"{badF.instName}#L{badF.laneIdx}"
      else .error s!"[{label}] undriven internal netId {nid}"
  if !leakedFlops.isEmpty then .error s!"[{label}] cone leaked into {leakedFlops.size} uncut flops"
  let mut rawOutDrivers : Array CombNetDriver := #[]
  let mut seenOutIds : Std.HashSet NetId := {}
  for (oid, expr) in extraDrvMap.toList do
    if neededIds.contains oid && !seenOutIds.contains oid then
      seenOutIds := seenOutIds.insert oid
      rawOutDrivers := rawOutDrivers.push { outId := oid, expr := expr }
  for d in ctx.nlRaw.drivers do
    if neededIds.contains d.outId && !seenOutIds.contains d.outId then
      if let some expr := simpDrvMap[d.outId]? then
        seenOutIds := seenOutIds.insert d.outId;
          rawOutDrivers := rawOutDrivers.push { outId := d.outId, expr := expr }
  let outDrivers ← topoSortDriversLocal rawOutDrivers.toList
  let res : ElabNetlist :=
    { numNets := nextId, piIds, poSigs, flops, drivers := outDrivers, blackboxes := [] }
  if !fastCheckElabWf res then .error s!"[{label}] fastCheckElabWf failed"
  .ok res

def verifyMmu (ctx : SiliconDesignCtx) : IO (Array ShardCecResult) := do
  IO.println "=== [2/5] Mmu (`831` FF + ptwCmdAddr + Decision-17 Fault Classifiers) ==="
  let mctx ← buildMmuSilCtx ctx
  let extB := fun (bn ek : String) => match mctx.extFlopMap[ek]? with
    | some f => Except.ok { bitName := bn, targetNetId := f.qId : CutNetBinding }
    | none => .error s!"missing ext flop `{ek}`"
  let piB := fun (bn pn : String) => match mctx.piByName[pn]? with
    | some nid => Except.ok { bitName := bn, targetNetId := nid : CutNetBinding }
    | none => .error s!"missing PI `{pn}`"
  let poS := fun (pn : String) => match mctx.poByName[pn]? with
    | some s => Except.ok s | none => .error s!"missing PO `{pn}`"

  -- 2a. Full 831-FF sequential Mmu (`RMapBuilder` over `QVec TlbWay 8`)
  let some rstId := mctx.piByName["reset[0]"]? | throw <| IO.userError "missing reset[0]"
  let some fVal := mctx.mmuFlopByPath[(["ptw", "rsp", "valid"],
    0)]? | throw <| IO.userError "missing ptw.rsp.valid"
  let preValidId ← IO.ofExcept <| do
    let .net dId := fVal.dSig | .error "const dSig on ptw.rsp.valid"
    let some dr := mctx.drvMap[dId]? | .error "missing drv for ptw.rsp.valid"
    let rec hasRst : Nat → CombNetExpr → Bool
      | 0, _ | _, .const _ => false
      | d + 1,
        .net n => if n == rstId then true else match mctx.drvMap[n]? with
          | some sub =>
            hasRst d sub.expr | none => false
      | d + 1, .not e => hasRst d e
      | d + 1, .and a b | d + 1, .or a b | d + 1, .xor a b => hasRst d a || hasRst d b
      | d + 1, .ite c t f => hasRst d c || hasRst d t || hasRst d f
    match dr.expr with
    | .and (.net a) (.net b) =>
      if hasRst 20 (.net b) && !hasRst 20 (.net a) then .ok a
      else if hasRst 20 (.net a) && !hasRst 20 (.net b) then .ok b
      else .error "cannot isolate pre-reset dBusRsp.valid"
    | other => .error s!"unexpected rsp.valid dSig {repr other}"

  let pfx := "in"
  let mut bs : Array CutNetBinding := #[]
  bs := bs.push (← IO.ofExcept <| piB s!"{pfx}.reset" "reset[0]")
  bs := bs.push
    { bitName := s!"{pfx}.flushAll", targetNetId := mctx.probeByName["n12552"]! }
  bs := bs.push
    { bitName := s!"
      {pfx}.contextSwitching", targetNetId := mctx.probeByName["n12599"]!,
        inverted := true }
  bs := bs.push { bitName := s!"{pfx}.pipeNoExcPending", targetNetId := mctx.probeByName["n5129"]! }
  bs := bs.push
    { bitName := s!"{pfx}.execNotStuck", targetNetId := mctx.probeByName["n12550"]! }
  bs := bs.push (← IO.ofExcept <| piB s!"{pfx}.dcacheExecRefill"
    "bb_out__u_dataCache_1__io_cpu_execute_refilling[0]")
  bs := bs.push (← IO.ofExcept <| piB s!"{pfx}.dbusIsWrite"
    "bb_out__u_dataCache_1__io_cpu_memory_isWrite[0]")
  for (fnm, ek) in
      [ ("execValid", "execValid"), ("memValid", "memValid"), ("memEnable", "memEnable")
      , ("lastStageValid", "lastStageValid"), ("satpMode", "satpMode")
      , ("statusSum", "statusSum"), ("statusMxr", "statusMxr"), ("statusMprv", "statusMprv")
      , ("priv[0]", "priv[0]"), ("priv[1]", "priv[1]"), ("mpp[0]", "mpp[0]"), ("mpp[1]", "mpp[1]")
      , ("godmode", "godmode"), ("ibusValid", "ibusValid"), ("dbusBypass", "dbusBypass") ] do
    bs := bs.push (← IO.ofExcept <| extB s!"{pfx}.{fnm}" ek)
  for k in [:20] do
    bs := bs.push (← IO.ofExcept <| extB s!"{pfx}.ibusVaHi[{k}]" s!"ibusVaHi[{k}]")
    bs := bs.push (← IO.ofExcept <| extB s!"{pfx}.dbusVaHi[{k}]" s!"dbusVaHi[{k}]")
  bs := bs.push { bitName := s!"{pfx}.dBusRsp.valid", targetNetId := preValidId }
  let cutFlopIn := fun (path : List String) (bit : Nat) (inField : String) => do
    let some f := mctx.mmuFlopByPath[(path,
      bit)]? | throw <| IO.userError s!"missing flop {path}[{bit}]"
    let .net dId := f.dSig | throw <| IO.userError s!"const dSig on {path}[{bit}]"
    pure ({ bitName := s!"{pfx}.{inField}", targetNetId := dId : CutNetBinding })
  bs := bs.push (← cutFlopIn ["ptw", "rsp", "error"] 0 "dBusRsp.error")
  bs := bs.push (← cutFlopIn ["ptw", "rsp", "redo"]  0 "dBusRsp.redo")
  for (fld, b) in [("v", 0), ("r", 0), ("w", 0), ("x", 0), ("u", 0)] do
    bs := bs.push (← cutFlopIn ["ptw", "rsp", "pte", fld] b s!"dBusRsp.pte.{fld}")
  for k in [:10] do
    bs := bs.push (← cutFlopIn ["ptw", "rsp", "pte", "ppn0"] k s!"dBusRsp.pte.ppn0[{k}]")
    bs := bs.push (← cutFlopIn ["ptw", "rsp", "pte", "ppn1"] k s!"dBusRsp.pte.ppn1[{k}]")

  -- Collect all 831 silicon flops in deterministic order and map mechanically via `RMapBuilder`
  let leafPaths := flattenLeafBitPaths MmuState.qtype
  let mut keptFlops : Array ElabFlop := Array.mkEmpty leafPaths.length
  let mut flopLabels : Array String := Array.mkEmpty leafPaths.length
  let mut labelToPath : Std.HashMap String (List String × Nat) := {}
  for (p, b) in leafPaths do
    let some f := mctx.mmuFlopByPath[(p, b)]? | throw <| IO.userError s!"missing Mmu flop {p}[{b}]"
    let lbl := String.intercalate "." p ++ s!"#{b}"
    keptFlops := keptFlops.push f
    flopLabels := flopLabels.push lbl
    labelToPath := labelToPath.insert lbl (p, b)
  let (_, rmMmu) ← IO.ofExcept <| buildPermFromNetlistFlops MmuState.qtype flopLabels
    (fun lbl => match labelToPath[lbl]? with
      | some (p, b) => .ok (p, b, false)
      | none => .error s!"missing {lbl}") false

  let mut poMap : Std.HashMap String NetSig := {}
  let bi := "bb_in__u_IBusCachedPlugin_cache__io_cpu_fetch_mmuRsp_"
  let bd := "bb_in__u_dataCache_1__io_cpu_memory_mmuRsp_"
  poMap := poMap.insert "out.itlb.allowExecute" (← IO.ofExcept <| poS s!"{bi}allowExecute[0]")
  poMap := poMap.insert "out.itlb.isPaging"     (← IO.ofExcept <| poS s!"{bi}isPaging[0]")
  poMap := poMap.insert "out.itlb.exception"    (← IO.ofExcept <| poS s!"{bi}exception[0]")
  poMap := poMap.insert "out.itlb.refilling"    (← IO.ofExcept <| poS s!"{bi}refilling[0]")
  poMap := poMap.insert "out.dtlb.isIoAccess"   (← IO.ofExcept <| poS s!"{bd}isIoAccess[0]")
  poMap := poMap.insert "out.dtlb.isPaging"     (← IO.ofExcept <| poS s!"{bd}isPaging[0]")
  poMap := poMap.insert "out.dtlb.allowWrite"   (← IO.ofExcept <| poS s!"{bd}allowWrite[0]")
  poMap := poMap.insert "out.dtlb.allowRead"    (← IO.ofExcept <| poS s!"{bd}allowRead[0]")
  poMap := poMap.insert "out.dtlb.exception"    (← IO.ofExcept <| poS s!"{bd}exception[0]")
  poMap := poMap.insert "out.dtlb.refilling"    (← IO.ofExcept <| poS s!"{bd}refilling[0]")
  for k in [:20] do
    poMap :=
      poMap.insert s!"out.itlb.paddrHi[{k}]" (← IO.ofExcept <| poS
        s!"{bi}physicalAddress[{k + 12}]")
    poMap :=
      poMap.insert s!"out.dtlb.paddrHi[{k}]" (← IO.ofExcept <| poS
        s!"{bd}physicalAddress[{k + 12}]")
  let mut poSigs : Array NetSig := #[]
  for nm in qtypeBitNamesLsb "out" SilMmuOut do
    let some s := poMap[nm]? | throw <| IO.userError s!"missing PO `{nm}`"
    poSigs := poSigs.push s
  let nlMmu ← IO.ofExcept <| sliceElabSubcircuit mctx "mmu_831ff" (qtypeBitNamesLsb pfx SilMmuIn) bs
    keptFlops poSigs
  let some gImplMmu := fastElabToAigerSeq nlMmu | throw <| IO.userError "Mmu impl AIGER failed"
  let gSpecMmu ← compileSeq qMmuSil
  let gMutMmu  ← compileSeq qMmuMut

  -- 2b. `mmuLookup` `ptwCmdAddr` (`30`b) vs silicon `mmu_ptw_cmd`
  let mut bsCmd : Array CutNetBinding := #[]
  let some fSt1 := mctx.mmuFlopByPath[(["ptw", "state"],
    1)]? | throw <| IO.userError "missing ptw.state[1]"
  bsCmd := bsCmd.push { bitName := "in.state[1]", targetNetId := fSt1.qId }
  for k in [:20] do
    bsCmd := bsCmd.push (← IO.ofExcept <| extB s!"in.satp_ppn20[{k}]" s!"satpPpn[{k}]")
  for k in [:10] do
    bsCmd := bsCmd.push
      { bitName := s!"in.pte_ppn1[{k}]",
        targetNetId := mctx.mmuFlopByPath[(["ptw", "ptePpn1"], k)]!.qId }
    bsCmd := bsCmd.push
      { bitName := s!"in.pte_ppn0[{k}]",
        targetNetId := mctx.mmuFlopByPath[(["ptw", "ptePpn0"], k)]!.qId }
    bsCmd := bsCmd.push
      { bitName := s!"in.vpn1[{k}]", targetNetId := mctx.mmuFlopByPath[(["ptw", "vpn1"], k)]!.qId }
    bsCmd := bsCmd.push
      { bitName := s!"in.vpn0[{k}]", targetNetId := mctx.mmuFlopByPath[(["ptw", "vpn0"], k)]!.qId }
  let mut poCmd : Array NetSig := #[]
  for k in [:30] do
    let b := k + 2
    let key := if b >= 12 then s!"dbusVaHi[{b - 12}]" else s!"regfileData[{b}]"
    poCmd := poCmd.push mctx.extFlopMap[key]!.dSig
  let nlCmd ← IO.ofExcept <| sliceElabSubcircuit mctx "mmu_ptw_cmd" (qtypeBitNamesLsb "in"
    SilPtwCmdIn) bsCmd #[] poCmd
    (constOverrides := [(mctx.probeByName["n11748"]!, false)])
  let some gImplCmd :=
    fastElabToAigerSeq nlCmd | throw <| IO.userError "Mmu ptwCmd impl AIGER failed"
  let gSpecCmd ← compileComb qMmuPtwCmd

  -- 2c. Decision-17 `itlbFault` / `dtlbFault` equivalence
  let gItlbF1 ← compileComb qItlbFaultFromMmu
  let gItlbF2 ← compileComb qItlbFaultFromICache
  let gDtlbF1 ← compileComb qDtlbFaultFromMmu
  let gDtlbF2 ← compileComb qDtlbFaultFromDataCache
  let rmEmpty : RMap := { entries := #[], piConsts := [] }

  let t1 ← IO.asTask (prio :=
    .dedicated) (runSinglePairCec "mmu_831ff" 20 false gSpecMmu gImplMmu rmMmu)
  let t2 ← IO.asTask (prio :=
    .dedicated) (runSinglePairCec "mmu_ptw_cmd_30b" 20 false gSpecCmd gImplCmd rmEmpty false)
  let t3 ← IO.asTask (prio :=
    .dedicated) (runSinglePairCec "mmu_itlbFault_eq_icache" 20 false gItlbF1 gItlbF2 rmEmpty false)
  let t4 ← IO.asTask (prio :=
    .dedicated) (runSinglePairCec "mmu_dtlbFault_eq_dcache" 20 false gDtlbF1 gDtlbF2 rmEmpty false)
  let t5 ← IO.asTask (prio :=
    .dedicated) (runSinglePairCec "mut_mmu_no_flush" 10 true gMutMmu gImplMmu rmMmu)
  return #[← IO.ofExcept t1.get, ← IO.ofExcept t2.get, ← IO.ofExcept t3.get, ← IO.ofExcept t4.get,
    ← IO.ofExcept t5.get]

/-! ## 3. Unit 3: `ICache` (`114` FF + `665` POs) -/

abbrev SilMmuWay : QType := .struct "SilMmuWay" [ ("sel", .bool), ("physical", .bits 32) ]
abbrev SilMmuRsp : QType := .struct "SilMmuRsp"
  [ ("physicalAddress", .bits 32), ("isIoAccess", .bool), ("isPaging", .bool)
  , ("allowRead", .bool), ("allowWrite", .bool), ("allowExecute", .bool)
  , ("exception", .bool), ("refilling", .bool), ("bypassTranslation", .bool)
  , ("ways_lo", Ways4 SilMmuWay), ("ways_hi", Ways4 SilMmuWay) ]

abbrev SilBankRamCmd : QType := Ram1w1rsCmd 9 64 1
abbrev SilTagRamCmd  : QType := Ram1w1rsCmd 7 22 1

def liftMask1 {var fn} {a d : Nat} (c : QExpr var fn (Ram1w1rsCmd a d 0)) :
    QEExpr var fn (Ram1w1rsCmd a d 1) :=
  (quartz|
    let cmd := $c
    let wr1 : RamWritePort a d 1 :=
      { wr_en := cmd.wr.wr_en, wr_mask := 1#1, wr_addr := cmd.wr.wr_addr,
        wr_data := cmd.wr.wr_data }
    { wr := wr1, rd := cmd.rd : Ram1w1rsCmd a d 1 })

abbrev SilICacheIn : QType := .struct "SilICacheIn"
  [ ("io_flush", .bool), ("io_cpu_prefetch_isValid", .bool), ("io_cpu_prefetch_pc", .bits 32)
  , ("io_cpu_fetch_isValid", .bool), ("io_cpu_fetch_isStuck", .bool)
  , ("io_cpu_fetch_isRemoved", .bool), ("io_cpu_fetch_pc", .bits 32), ("mmuRsp", SilMmuRsp)
  , ("io_cpu_decode_isValid", .bool), ("io_cpu_decode_isStuck", .bool)
  , ("io_cpu_decode_pc", .bits 32), ("io_cpu_decode_isUser", .bool)
  , ("io_cpu_fill_valid", .bool), ("io_cpu_fill_payload", .bits 32)
  , ("io_mem_cmd_ready", .bool), ("io_mem_rsp_valid", .bool)
  , ("io_mem_rsp_payload_data", .bits 64), ("io_mem_rsp_payload_error", .bool)
  , ("clk", .bool), ("reset", .bool)
  , ("banksRd", Ways4 (.bits 64)), ("tagsRd", Ways4 (.bits 22)) ]

abbrev SilICacheCpuMemOut : QType := .struct "SilICacheCpuMemOut"
  [ ("prefetchHalt", .bool), ("fetchData", .bits 32), ("fetchPhysAddr", .bits 32)
  , ("decodePhysAddr", .bits 32), ("decodeData", .bits 32)
  , ("decodeCacheMiss", .bool), ("decodeError", .bool)
  , ("decodeMmuRefilling", .bool), ("decodeMmuException", .bool)
  , ("memCmdValid", .bool), ("memCmdAddr", .bits 32), ("memCmdSize", .bits 3) ]

abbrev SilICacheOut : QType := .struct "SilICacheOut"
  [ ("cpuMem", SilICacheCpuMemOut), ("banksOut", Ways4 SilBankRamCmd), ("tagsOut",
    Ways4 SilTagRamCmd) ]

def qICacheSil : QSeqModule SilICacheIn ICacheState SilICacheOut :=
  mkSeq "ICacheSilicon" <|
    bindQFns (qICacheLookup.body _ _) fun lkpFn =>
    bindQFns (qICacheNext.body _ _) fun nxtFn =>
    .retFn "icacheSil" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let bArr0 : .array (.bits 64) 4 := const((QType.array (.bits 64) 4).default)
        let bArr := bArr0[0#2 := inp.banksRd.w0][1#2 := inp.banksRd.w1][2#2 :=
          inp.banksRd.w2][3#2 := inp.banksRd.w3]
        let tArr0 : .array (.bits 22) 4 := const((QType.array (.bits 22) 4).default)
        let tArr := tArr0[0#2 := inp.tagsRd.w0][1#2 := inp.tagsRd.w1][2#2 := inp.tagsRd.w2][3#2 :=
          inp.tagsRd.w3]
        let mmu : ICacheMmuLatch :=
          { tlb := { ppn := inp.mmuRsp.physicalAddress[31:12], isPaging := inp.mmuRsp.isPaging
                   , allowExec := inp.mmuRsp.allowExecute, exception := inp.mmuRsp.exception
                   , refilling := inp.mmuRsp.refilling }
          , pageOff := inp.mmuRsp.physicalAddress[11:0] }
        let lkpIn : ICacheLookupIn :=
          { state := st, flush := inp.io_flush, fetchPc := inp.io_cpu_fetch_pc
          , mmu := mmu, banksRd := bArr, tagsRd := tArr }
        let lkp := lkpFn(lkpIn)
        let ctrl : ICacheNextCtrlIn :=
          { flush := inp.io_flush, prefetchPc := inp.io_cpu_prefetch_pc
          , fetchValid := inp.io_cpu_fetch_isValid, fetchStuck := inp.io_cpu_fetch_isStuck
          , decodeStuck := inp.io_cpu_decode_isStuck, fillValid := inp.io_cpu_fill_valid
          , fillAddr := inp.io_cpu_fill_payload, memCmdReady := inp.io_mem_cmd_ready
          , memRspValid := inp.io_mem_rsp_valid, memRspData := inp.io_mem_rsp_payload_data
          , memRspError := inp.io_mem_rsp_payload_error }
        let nxtIn : ICacheNextModIn :=
          { rst := inp.reset, state := st, hit := lkp.hit, mmu := mmu, ctrl := ctrl }
        let (stN, (bOutArr, tOutArr)) := nxtFn(nxtIn)
        let dp := lkp.decodePhysAddr
        let cmSil : SilICacheCpuMemOut :=
          { prefetchHalt := lkp.prefetchHalt, fetchData := 0#32, fetchPhysAddr := 0#32
          , decodePhysAddr := dp[31:5] ++ 0#4 ++ dp[0], decodeData := lkp.decodeData
          , decodeCacheMiss := lkp.decodeCacheMiss, decodeError := lkp.decodeError
          , decodeMmuRefilling := lkp.decodeMmuRefilling,
            decodeMmuException := lkp.decodeMmuException
          , memCmdValid := lkp.memCmdValid, memCmdAddr := lkp.memCmdAddr, memCmdSize := 0#3 }
        let bOut : Ways4 SilBankRamCmd :=
          { w0 := $(liftMask1 (quartz| bOutArr[0#2])), w1 := $(liftMask1 (quartz| bOutArr[1#2]))
          , w2 := $(liftMask1 (quartz| bOutArr[2#2])), w3 := $(liftMask1 (quartz| bOutArr[3#2])) }
        let tOut : Ways4 SilTagRamCmd :=
          { w0 := $(liftMask1 (quartz| tOutArr[0#2])), w1 := $(liftMask1 (quartz| tOutArr[1#2]))
          , w2 := $(liftMask1 (quartz| tOutArr[2#2])), w3 := $(liftMask1 (quartz| tOutArr[3#2])) }
        (stN, { cpuMem := cmSil, banksOut := bOut, tagsOut := tOut : SilICacheOut }))

/-- Mutant 3 (ICache 114 FF): flips `banksOut.w0.wr.wr_addr[0]`. -/
def qICacheMut : QSeqModule SilICacheIn ICacheState SilICacheOut :=
  mkSeq "ICacheMutSram" <|
    bindQFns (qICacheSil.step _ _) fun baseFn =>
    .retFn "icacheMut" "arg" fun arg =>
      (quartz|
        let (stN, out) := baseFn(arg)
        let bw0 := out.banksOut.w0
        let bw0' : SilBankRamCmd := { bw0 with wr := { bw0.wr with wr_addr :=
          bw0.wr.wr_addr ^^^ 1#9 } }
        (stN, { out with banksOut := { out.banksOut with w0 := bw0' } }))

def keepFuncBbPin (pin : String) : Bool :=
  pin == "wr_en" || pin == "wr_mask" || pin == "wr_addr" || pin == "wr_data" ||
  pin == "rd_en" || pin == "rd_addr" || pin == "rd_data"

def filterToFunctionalCutSram (m : NetlistModule) (cutPorts : List CutBlackboxPort)
  : NetlistModule :=
  let dropCutOut : Std.HashSet String :=
    cutPorts.foldl (fun s cp =>
      if cp.exposedDir == .output &&
        !keepFuncBbPin cp.pinName then s.insert cp.exposedPort else s) {}
  let tieCutIn : List (String × Nat) :=
    cutPorts.filterMap fun cp =>
      if cp.exposedDir == .input && !keepFuncBbPin cp.pinName then some (cp.exposedPort,
        cp.width) else none
  let tieCutInSet : Std.HashSet String := tieCutIn.foldl (fun s p => s.insert p.1) {}
  let declMap : Std.HashMap String NetDecl := m.decls.foldl (fun mp d => mp.insert d.name d) {}
  let isDroppedPort (p : String) : Bool :=
    p.startsWith "rbif_" || p == "sramtrm" || dropCutOut.contains p || tieCutInSet.contains p
  let ports' := m.ports.filter (!isDroppedPort ·)
  let decls' := m.decls.map fun d => if isDroppedPort d.name then { d with dir := none } else d
  let extraTieIn := m.ports.filterMap fun p =>
    if p.startsWith "rbif_" || p == "sramtrm" then
      match declMap.get? p with
      | some d => if d.dir == some .input then some (p, d.width) else none
      | none => none
    else none
  let allTies := (tieCutIn ++ extraTieIn).map fun (p, w) =>
    { lhs := .ident p, rhs := .const (List.replicate w false) : AssignStmt }
  { m with ports := ports', decls := decls', assigns := allTies ++ m.assigns }

def parseBracketBit? (s pfx : String) : Option Nat :=
  (s.dropPrefix? pfx).bind fun rest => (rest.dropSuffix? "]").bind fun inner =>
    inner.toString.toNat?

def mapICacheFlopPath (k : String) : Except String (List String × Nat × Bool) := do
  if k == "decodeStage_hit_error_reg" then return (["decode", "hitError"], 0, false)
  if k == "decodeStage_hit_valid_reg" then return (["decode", "hitValid"], 0, false)
  if k == "decodeStage_mmuRsp_allowExecute_reg" then return (["decode", "mmu", "tlb", "allowExec"],
    0, false)
  if k == "decodeStage_mmuRsp_exception_reg" then return (["decode", "mmu", "tlb", "exception"], 0,
    false)
  if k == "decodeStage_mmuRsp_isPaging_reg" then return (["decode", "mmu", "tlb", "isPaging"], 0,
    false)
  if k == "decodeStage_mmuRsp_refilling_reg" then return (["decode", "mmu", "tlb", "refilling"], 0,
    false)
  if k == "lineLoader_cmdSent_reg" then return (["loader", "cmdSent"], 0, false)
  if k == "lineLoader_flushPending_reg" then return (["loader", "flushPending"], 0, false)
  if k == "lineLoader_hadError_reg" then return (["loader", "hadError"], 0, false)
  if k == "lineLoader_valid_reg" then return (["loader", "valid"], 0, false)
  if k == "u_zz_when_InstructionCache_l342_reg" then return (["loader", "flushReadyPrev"], 0, false)
  if let some b := parseBracketBit? k "decodeStage_mmuRsp_physicalAddress_reg_[" then
    if b >= 12 then return (["decode", "mmu", "tlb", "ppn"], b - 12, false)
    else return (["decode", "mmu", "pageOff"], b, false)
  if let some b := parseBracketBit? k "io_cpu_fetch_data_regNextWhen_reg_[" then return (["decode",
    "fetchData"], b, false)
  if let some b := parseBracketBit? k "lineLoader_flushCounter_reg_[" then return (["loader",
    "flushCounter"], b, false)
  if let some b :=
    parseBracketBit? k "lineLoader_wayToAllocate_value_reg_[" then return (["loader",
      "wayToAllocate"], b, false)
  if let some b := parseBracketBit? k "lineLoader_wordIndex_reg_[" then return (["loader",
    "wordIndex"], b, false)
  if let some b := parseBracketBit? k "lineLoader_address_reg_[" then
    if b >= 5 then return (["loader", "lineAddr"], b - 5, false)
  .error s!"unmapped ICache flop: `{k}`"

def verifyICache (ctx : SiliconDesignCtx) : IO (Array ShardCecResult) := do
  IO.println "=== [3/5] ICache (`114` FF + 665 POs) ==="
  let icModName :=
    "InstructionCache_I_rbif_rdram512x64_rbif_slavedp_AW_9_DW_64I_rbif_rdram128x22_rbif_slaved" ++
      "p_AW_7_DW_22"
  let icCutMods : Std.HashSet String := Std.HashSet.ofList
    [ "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_643"
    , "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_642"
    , "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_641"
    , "Ram_1w_1rs_RAM_DP_512_64_512_64_0_auto_dontCare_9_64_1_0_9_64_I_rbs_rbif_slavedp_AW_9_DW_640"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_227"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_226"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_225"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_D" ++
      "W_224" ]
  let hu ← IO.ofExcept <| buildModuleHarness ctx.rawDesign ctx.canonDesign ctx.flopTable
    icModName "H_ICache" (some "VexRiscvAxi4/IBusCachedPlugin_cache") icCutMods
  let dH ← IO.ofExcept <| appendHarnessToDesign ctx.canonDesign tsmcLib hu.harnessVerilog
  let (fm0, flib) ← IO.ofExcept <| Hier.flattenDesign dH hu.harnessName tsmcLib icCutMods
  let (fmCut, cutPorts) ← IO.ofExcept <| cutBlackboxes fm0 flib
  let (nlRaw, rep) ← IO.ofExcept <| elaborateModule (filterToFunctionalCutSram fmCut cutPorts) flib
  let some gImpl :=
    fastElabToAigerSeq (revElabIo nlRaw) | throw <| IO.userError "ICache impl AIGER failed"
  let gSpec ← compileSeq qICacheSil
  let gMut  ← compileSeq qICacheMut
  let (_,
    rm) ← IO.ofExcept <| buildPermFromNetlistFlops ICacheState (reportRegKeys rep) mapICacheFlopPath
      false
  let t0 ← IO.asTask (prio := .dedicated) (runSinglePairCec "icache_114ff" 20 false gSpec gImpl rm)
  let t1 ← IO.asTask (prio :=
    .dedicated) (runSinglePairCec "mut_icache_sram_addr" 10 true gMut gImpl rm)
  return #[← IO.ofExcept t0.get, ← IO.ofExcept t1.get]

/-! ## 4. Unit 4: `DataCache` (`264` FF + `508` POs) -/

abbrev SilDCacheExecIn : QType := .struct "SilDCacheExecIn"
  [ ("isValid", .bool), ("address", .bits 32), ("req", LsuDcReq), ("totalyConsistent", .bool) ]

abbrev SilDCacheMemIn : QType := .struct "SilDCacheMemIn"
  [ ("isValid", .bool), ("isStuck", .bool), ("address", .bits 32), ("mmuRsp", SilMmuRsp) ]

abbrev SilDCacheWbIn : QType := .struct "SilDCacheWbIn"
  [ ("isValid", .bool), ("isStuck", .bool), ("isFiring", .bool), ("isUser", .bool)
  , ("storeData", .bits 32), ("address", .bits 32), ("fence", .bits 12) ]

abbrev SilDCacheFlushMemIn : QType := .struct "SilDCacheFlushMemIn"
  [ ("flush_valid", .bool), ("flush_singleLine", .bool), ("flush_lineId", .bits 7)
  , ("mem_cmd_ready", .bool), ("mem_rsp_valid", .bool), ("mem_rsp_last", .bool)
  , ("mem_rsp_data", .bits 32), ("mem_rsp_error", .bool), ("clk", .bool), ("reset", .bool) ]

abbrev SilDCacheWayRd : QType := .struct "SilDCacheWayRd"
  [ ("data", .bits 32), ("tags", .bits 22) ]

abbrev SilDataCacheIn : QType := .struct "SilDataCacheIn"
  [ ("exec", SilDCacheExecIn), ("memStage", SilDCacheMemIn), ("wb", SilDCacheWbIn)
  , ("flushMem", SilDCacheFlushMemIn), ("sramRd", Ways4 SilDCacheWayRd) ]

abbrev SilDCacheWayCmd : QType := .struct "SilDCacheWayCmd"
  [ ("data", DCacheDataRamCmd), ("tags", SilTagRamCmd) ]

abbrev SilDataCacheOut : QType := .struct "SilDataCacheOut"
  [ ("cpu", DCacheCpuOut), ("mem", DCacheMemCmdOut), ("sram", Ways4 SilDCacheWayCmd) ]

def qDataCacheSil : QSeqModule SilDataCacheIn DataCacheState SilDataCacheOut :=
  mkSeq "DataCacheSilicon" <|
    bindQFns (dcacheWbCombMod.body _ _) fun wbFn =>
    bindQFns (dcacheNextMod.body _ _) fun nxtFn =>
    .retFn "dcacheSil" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let fm := inp.flushMem
        let wbIn : DCacheWbCombIn :=
          { state := st, wbValid := inp.wb.isValid, wbStoreData := inp.wb.storeData
          , memCmdReady := fm.mem_cmd_ready, memRspValid := fm.mem_rsp_valid
          , memRspData := fm.mem_rsp_data, memRspError := fm.mem_rsp_error }
        let wbRes := wbFn(wbIn)
        let ms := inp.memStage
        let mmu : DCacheMmuRsp :=
          { physicalAddress := ms.mmuRsp.physicalAddress, isIoAccess := ms.mmuRsp.isIoAccess
          , isPaging := ms.mmuRsp.isPaging, allowRead := ms.mmuRsp.allowRead
          , allowWrite := ms.mmuRsp.allowWrite, exception := ms.mmuRsp.exception
          , refilling := ms.mmuRsp.refilling }
        let dArr0 : .array (.bits 32) 4 := const((QType.array (.bits 32) 4).default)
        let dArr := dArr0[0#2 := inp.sramRd.w0.data][1#2 := inp.sramRd.w1.data][2#2 :=
          inp.sramRd.w2.data][3#2 := inp.sramRd.w3.data]
        let tArr0 : .array (.bits 22) 4 := const((QType.array (.bits 22) 4).default)
        let tArr := tArr0[0#2 := inp.sramRd.w0.tags][1#2 := inp.sramRd.w1.tags][2#2 :=
          inp.sramRd.w2.tags][3#2 := inp.sramRd.w3.tags]
        let nxtIn : DCacheNextIn :=
          { rst := fm.reset, state := st, wbComb := wbRes.internal
          , exec :=
            { isValid := inp.exec.isValid, addrLo12 := inp.exec.address[11:0],
              req := inp.exec.req }
          , memStage :=
            { isValid := ms.isValid, isStuck := ms.isStuck,
              addrLo12 := ms.address[11:0], mmuRsp := mmu }
          , wb :=
            { isValid := inp.wb.isValid, isStuck := inp.wb.isStuck,
              isFiring := inp.wb.isFiring, storeData := inp.wb.storeData }
          , flushMem := { flushValid := fm.flush_valid, flushSingleLine := fm.flush_singleLine
                        , flushLineId := fm.flush_lineId, memCmdReady := fm.mem_cmd_ready
                        , memRspValid := fm.mem_rsp_valid, memRspData := fm.mem_rsp_data
                        , memRspError := fm.mem_rsp_error }
          , sramRd := { dataWays := dArr, tagWays := tArr } }
        let nxtRes := nxtFn(nxtIn)
        let dw := nxtRes.sram.dataWays
        let tw := nxtRes.sram.tagWays
        let sramSil : Ways4 SilDCacheWayCmd :=
          { w0 := { data := dw[0#2], tags := $(liftMask1 (quartz| tw[0#2])) }
          , w1 := { data := dw[1#2], tags := $(liftMask1 (quartz| tw[1#2])) }
          , w2 := { data := dw[2#2], tags := $(liftMask1 (quartz| tw[2#2])) }
          , w3 := { data := dw[3#2], tags := $(liftMask1 (quartz| tw[3#2])) } }
        (nxtRes.state, { cpu := wbRes.cpu, mem := wbRes.mem, sram := sramSil : SilDataCacheOut }))

/-- Mutant 4 (DataCache 264 FF): flips `sram.w0.data.wr.wr_mask[0]`. -/
def qDataCacheMut : QSeqModule SilDataCacheIn DataCacheState SilDataCacheOut :=
  mkSeq "DataCacheMutMask" <|
    bindQFns (qDataCacheSil.step _ _) fun baseFn =>
    .retFn "dcacheMut" "arg" fun arg =>
      (quartz|
        let (stN, out) := baseFn(arg)
        let w0 := out.sram.w0
        let d0' : DCacheDataRamCmd := { w0.data with wr := { w0.data.wr with wr_mask :=
          w0.data.wr.wr_mask ^^^ 1#4 } }
        (stN, { out with sram := { out.sram with w0 := { w0 with data := d0' } } }))

def mapDataCacheFlopPath (rk : String) : Except String (List String × Nat × Bool) := do
  if rk == "stageA_request_wr_reg"           then return (["stageA", "req", "wr"], 0, false)
  if rk == "stageA_request_isLrsc_reg"       then return (["stageA", "req", "isLrsc"], 0, false)
  if rk == "stageA_request_isAmo_reg"        then return (["stageA", "req", "isAmo"], 0, false)
  if rk == "stageA_request_amoCtrl_swap_reg" then return (["stageA", "req", "amoSwap"], 0, false)
  if let some b := parseBracketBit? rk "stageA_request_size_reg_[" then return (["stageA", "req",
    "size"], b, false)
  if let some b := parseBracketBit? rk "stageA_request_amoCtrl_alu_reg_[" then return (["stageA",
    "req", "amoAlu"], b, false)
  if let some b := parseBracketBit? rk "stageA_mask_reg_[" then return (["stageA", "mask"], b,
    false)
  if let some b :=
    parseBracketBit? rk "stage0_dataColisions_regNextWhen_reg_[" then return (["stageA",
      "collisions"], b, false)
  if rk == "stageB_mmuRsp_isIoAccess_reg" then return (["stageBMmu", "isIoAccess"], 0, false)
  if rk == "stageB_mmuRsp_isPaging_reg"   then return (["stageBMmu", "isPaging"], 0, false)
  if rk == "stageB_mmuRsp_allowRead_reg"  then return (["stageBMmu", "allowRead"], 0, false)
  if rk == "stageB_mmuRsp_allowWrite_reg" then return (["stageBMmu", "allowWrite"], 0, false)
  if rk == "stageB_mmuRsp_exception_reg"  then return (["stageBMmu", "exception"], 0, false)
  if rk == "stageB_mmuRsp_refilling_reg"  then return (["stageBMmu", "refilling"], 0, false)
  if let some b :=
    parseBracketBit? rk "stageB_mmuRsp_physicalAddress_reg_[" then return (["stageBMmu",
      "physicalAddress"], b, false)
  for w in [0:4] do
    if let some b := parseBracketBit? rk s!"stageB_dataReadRsp_{w}_reg_[" then return (["stageB",
      "ways", toString w], b, false)
    if rk == s!"stageB_tagsReadRsp_{w}_error_reg" then return (["stageB", "tagErrs"], w, false)
  if rk == "stageB_request_wr_reg"           then return (["stageB", "req", "wr"], 0, false)
  if rk == "stageB_request_isLrsc_reg"       then return (["stageB", "req", "isLrsc"], 0, false)
  if rk == "stageB_request_isAmo_reg"        then return (["stageB", "req", "isAmo"], 0, false)
  if rk == "stageB_request_amoCtrl_swap_reg" then return (["stageB", "req", "amoSwap"], 0, false)
  if let some b := parseBracketBit? rk "stageB_request_size_reg_[" then return (["stageB", "req",
    "size"], b, false)
  if let some b := parseBracketBit? rk "stageB_request_amoCtrl_alu_reg_[" then return (["stageB",
    "req", "amoAlu"], b, false)
  if let some b := parseBracketBit? rk "stageB_dataColisions_reg_[" then return (["stageB",
    "collisions"], b, false)
  if rk == "stageB_unaligned_reg" then return (["stageB", "unaligned"], 0, false)
  if let some b :=
    parseBracketBit? rk "stageB_waysHitsBeforeInvalidate_reg_[" then return (["stageB",
      "waysHits"], b, false)
  if let some b := parseBracketBit? rk "stageB_mask_reg_[" then return (["stageB", "mask"], b,
    false)
  if let some b := parseBracketBit? rk "stageB_amo_resultReg_reg_[" then return (["ctrl",
    "amoResultReg"], b, false)
  if rk == "stageB_amo_internal_resultRegValid_reg" then return (["ctrl", "amoResultValid"], 0,
    false)
  if rk == "stageB_flusher_waitDone_reg" then return (["ctrl", "flusherWaitDone"], 0, false)
  if let some b := parseBracketBit? rk "stageB_flusher_counter_reg_[" then return (["ctrl",
    "flusherCounter"], b, false)
  if rk == "stageB_flusher_start_reg"   then return (["ctrl", "flusherStart"], 0, false)
  if rk == "stageB_lrSc_reserved_reg"   then return (["ctrl", "lrScReserved"], 0, false)
  if rk == "memCmdSent_reg"             then return (["ctrl", "memCmdSent"], 0, false)
  if rk == "loader_valid_reg"           then return (["ctrl", "loaderValid"], 0, false)
  if let some b := parseBracketBit? rk "loader_counter_value_reg_[" then return (["ctrl",
    "loaderCounter"], b, false)
  if let some b := parseBracketBit? rk "loader_waysAllocator_reg_[" then return (["ctrl",
    "loaderWays"], b, false)
  if rk == "loader_error_reg"           then return (["ctrl", "loaderError"], 0, false)
  if rk == "loader_valid_regNext_reg"   then return (["ctrl", "loaderValidPrev"], 0, false)
  .error s!"unmapped DataCache V2 flop: `{rk}`"

def verifyDataCache (ctx : SiliconDesignCtx) : IO (Array ShardCecResult) := do
  IO.println "=== [4/5] DataCache (`264` FF + 508 POs) ==="
  let dcModName :=
    "DataCache_I_rbif_rdram1kx32_rbif_slavedp_AW_10_DW_32I_rbif_rdram128x22_rbif_slavedp_AW_7_DW_22"
  let dcCutMods : Std.HashSet String := Std.HashSet.ofList
    [ "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
      "_10_DW_320"
    , "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
      "_10_DW_321"
    , "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
      "_10_DW_322"
    , "Ram_1w_1rs_RAM_DP_1024_32_1024_32_0_auto_dontCare_10_32_4_1_10_32_I_rbs_rbif_slavedp_AW" ++
      "_10_DW_323"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_220"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_221"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_DW_222"
    , "Ram_1w_1rs_RAM_DP_128_22_128_22_0_auto_dontCare_7_22_1_0_7_22_I_rbs_rbif_slavedp_AW_7_D" ++
      "W_223" ]
  let dcHu ← IO.ofExcept <| buildModuleHarness ctx.rawDesign ctx.canonDesign ctx.flopTable
    dcModName "H_DataCache" (some "VexRiscvAxi4/dataCache_1") dcCutMods
  let dcDes ← IO.ofExcept <| appendHarnessToDesign ctx.canonDesign tsmcLib dcHu.harnessVerilog
  let (dcFlat0, dcLib) ← IO.ofExcept <| Hier.flattenDesign dcDes dcHu.harnessName tsmcLib dcCutMods
  let (dcFlatCut, dcCutPorts) ← IO.ofExcept <| cutBlackboxes dcFlat0 dcLib
  let (dcNlRaw,
    dcRep) ← IO.ofExcept <| elaborateModule (filterToFunctionalCutSram dcFlatCut dcCutPorts) dcLib
  let some gImplDc :=
    fastElabToAigerSeq (revElabIo dcNlRaw) | throw <| IO.userError "DataCache impl AIGER failed"
  let gSpecDc ← compileSeq qDataCacheSil
  let gMutDc  ← compileSeq qDataCacheMut
  let (_,
    rmDc) ← IO.ofExcept <| buildPermFromNetlistFlops DataCacheState (reportRegKeys dcRep)
      mapDataCacheFlopPath false
  let mut dcHdrMaskMsb : Array Bool := #[]
  for i in [0:dcHu.funcOutputBitNamesMsb.size] do
    if !dcHu.funcOutputBitNamesMsb[i]!.startsWith "rbif_" then
      dcHdrMaskMsb := dcHdrMaskMsb.push dcHu.poMaskMsb[i]!
  let dcPoMask :=
    Array.replicate (dcNlRaw.poSigs.size - dcHdrMaskMsb.size) true ++ dcHdrMaskMsb.reverse
  let t0 ← IO.asTask (prio := .dedicated)
    (runSinglePairCec "datacache_264ff" 20 false (maskAigerOutputs dcPoMask gSpecDc)
      (maskAigerOutputs dcPoMask gImplDc) rmDc)
  let t1 ← IO.asTask (prio := .dedicated)
    (runSinglePairCec "mut_dcache_wrmask" 10 true (maskAigerOutputs dcPoMask gMutDc)
      (maskAigerOutputs dcPoMask gImplDc) rmDc)
  return #[← IO.ofExcept t0.get, ← IO.ofExcept t1.get]

/-! ## 5. Unit 5: `DbusAxi` (`188` FF + `193` POs) -/

abbrev SilDbusAxiIn : QType := .pair .bool DbusAxiIn

def qDbusAxiSil : QSeqModule SilDbusAxiIn DbusAxiState DbusAxiOut :=
  mkSeq "DbusAxiSilicon" <|
    bindQFns (dbusAxiStep.body _ _) fun stepFn =>
    .retFn "dbusSil" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        stepFn(inp.1, (st, inp.2)))

/-- Mutant 5 (DbusAxi 188 FF): weakens write-before-read ordering fence on `axiAr.valid`. -/
def qDbusAxiMut : QSeqModule SilDbusAxiIn DbusAxiState DbusAxiOut :=
  mkSeq "DbusAxiMutFence" <|
    bindQFns (qDbusAxiSil.step _ _) fun baseFn =>
    .retFn "dbusMut" "arg" fun arg =>
      (quartz|
        let (st, inp) := arg
        let (stN, out) := baseFn(st, inp)
        let leakAr :=
          st.s2m.valid && !st.s2m.payload.wr && st.forkAddrEn && !st.inBurst &&
            (st.pendingWrites != 7#3)
        (stN, { out with axiAr := { out.axiAr with valid := leakAr } }))

def mapDbusAxiFlopPath (rk : String) : Except String (List String × Nat × Bool) := do
  if rk == "toplevel_dataCache_1_io_mem_cmd_rValid_reg"     then return (["m2s", "valid"], 0, false)
  if rk == "toplevel_dataCache_1_io_mem_cmd_rData_wr_reg"   then return (["m2s", "payload", "wr"],
    0, false)
  if rk == "toplevel_dataCache_1_io_mem_cmd_rData_last_reg" then return (["m2s", "payload",
    "last"], 0, false)
  if let some b :=
    parseBracketBit? rk "toplevel_dataCache_1_io_mem_cmd_rData_address_reg_[" then return (["m2s",
      "payload", "address"], b, false)
  if let some b :=
    parseBracketBit? rk "toplevel_dataCache_1_io_mem_cmd_rData_data_reg_["    then return (["m2s",
      "payload", "data"], b, false)
  if let some b :=
    parseBracketBit? rk "toplevel_dataCache_1_io_mem_cmd_rData_mask_reg_["    then return (["m2s",
      "payload", "mask"], b, false)
  if let some b :=
    parseBracketBit? rk "toplevel_dataCache_1_io_mem_cmd_rData_size_reg_["    then return (["m2s",
      "payload", "size"], b, false)
  if rk == "toplevel_dataCache_1_io_mem_cmd_s2mPipe_rValid_reg"     then return (["s2m", "valid"],
    0, false)
  if rk == "toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_wr_reg"   then return (["s2m", "payload",
    "wr"], 0, false)
  if rk == "toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_last_reg" then return (["s2m", "payload",
    "last"], 0, false)
  if let some b :=
    parseBracketBit? rk "toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_address_reg_["
      then return (["s2m", "payload", "address"], b, false)
  if let some b :=
    parseBracketBit? rk "toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_data_reg_["
      then return (["s2m", "payload", "data"], b, false)
  if let some b :=
    parseBracketBit? rk "toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_mask_reg_["
      then return (["s2m", "payload", "mask"], b, false)
  if let some b :=
    parseBracketBit? rk "toplevel_dataCache_1_io_mem_cmd_s2mPipe_rData_size_reg_["
      then return (["s2m", "payload", "size"], b, false)
  if let some b := parseBracketBit? rk "u_zz_dBus_cmd_ready_reg_[" then return (["pendingWrites"],
    b, false)
  if rk == "u_zz_4_reg"                  then return (["inBurst"], 0, false)
  if rk == "u_zz_when_Stream_l992_2_reg" then return (["forkAddrEn"], 0, false)
  if rk == "u_zz_when_Stream_l992_3_reg" then return (["forkDataEn"], 0, false)
  if rk == "dBus_rsp_regNext_valid_reg"          then return (["rsp", "valid"], 0, false)
  if rk == "dBus_rsp_regNext_payload_error_reg"  then return (["rsp", "error"], 0, false)
  if let some b := parseBracketBit? rk "dBus_rsp_regNext_payload_data_reg_[" then return (["rsp",
    "data"], b, false)
  .error s!"unmapped DbusAxi V2 flop: `{rk}`"

-- Lightweight gate-level slicer for `VexRiscvAxi4_*` DBus AXI4 bridge (188 FF)
def findPortExpr? (conns : List PortConn) (port : String)
  : Option LeanQbe.T.Examples.Cec.Netlist.Expr :=
  (conns.find? (·.port == port)).bind (·.expr)

def exprToSignal? : LeanQbe.T.Examples.Cec.Netlist.Expr → Option Signal
  | .ident n => some (.net { name := n, bit := 0 })
  | .bitSelect n b => some (.net { name := n, bit := b })
  | .const [v] => some (.const v)
  | _ => none

def exprToNetBit? (e : LeanQbe.T.Examples.Cec.Netlist.Expr) : Option NetBit :=
  match exprToSignal? e with
  | some (.net nb) => if nb.name.startsWith "SYNOPSYS_UNCONNECTED" then none else some nb
  | _ => none

def netBitToExpr (decls : NetDeclTable) (nb : NetBit) : LeanQbe.T.Examples.Cec.Netlist.Expr :=
  match decls.get? nb.name with
  | some d => if d.range.isSome then .bitSelect nb.name nb.bit else .ident nb.name
  | none => if nb.bit == 0 then .ident nb.name else .bitSelect nb.name nb.bit

def collectExprNames : LeanQbe.T.Examples.Cec.Netlist.Expr → List String
  | .ident n => [n] | .bitSelect n _ => [n] | .partSelect n _ _ => [n]
  | .concat es => es.flatMap collectExprNames | .const _ => []

def rewritePortConn (conns : List PortConn) (pin : String) (newExpr
  : LeanQbe.T.Examples.Cec.Netlist.Expr) : List PortConn :=
  conns.map fun pc => if pc.port == pin then { pc with expr := some newExpr } else pc

def isDataOrResetFlopPin (pin : String) : Bool :=
  pin == "D" || pin == "D1" || pin == "D2" || pin == "D3" || pin == "D4" ||
  pin == "CN" || pin == "SN" || pin == "CDN" || pin == "SDN" || pin == "EN" || pin == "E"

partial def traceCombGo (combDrvOf : Std.HashMap NetBit (Nat × CellInst × CombCellSpec))
    (stopSet : Std.HashSet NetBit) (nb : NetBit)
    (vis : Std.HashSet NetBit) (keptIdxSet : Std.HashSet Nat)
    (keptInsts : Array CellInst) (leaves : Array NetBit) :
    Std.HashSet NetBit × Std.HashSet Nat × Array CellInst × Array NetBit :=
  if stopSet.contains nb || vis.contains nb then (vis, keptIdxSet, keptInsts, leaves)
  else
    let vis1 := vis.insert nb
    match combDrvOf.get? nb with
    | none => (vis1, keptIdxSet, keptInsts, leaves.push nb)
    | some (idx, inst, spec) =>
      if keptIdxSet.contains idx then (vis1, keptIdxSet, keptInsts, leaves)
      else
        let (vis2, ks2, ki2, lf2) := spec.inputs.foldl (fun (v, ks, ki, lf) ip =>
          match findPortExpr? inst.conns ip >>= exprToSignal? with
          | some (.net inNb) => traceCombGo combDrvOf stopSet inNb v ks ki lf
          | _ => (v, ks, ki, lf)) (vis1, keptIdxSet, keptInsts, leaves)
        (vis2, ks2.insert idx, ki2.push inst, lf2)

partial def traceIcgChain (combDrvOf : Std.HashMap NetBit (Nat × CellInst × CombCellSpec))
    (icgDrvOf : Std.HashMap NetBit (Nat × CellInst)) (fuel : Nat) (nb : NetBit)
      : List (Nat × CellInst) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if let some (idx, icg) := icgDrvOf.get? nb then
      let rest := match findPortExpr? icg.conns "CLK" >>= exprToNetBit? with
        | some clkNb => traceIcgChain combDrvOf icgDrvOf fuel' clkNb | none => []
      (idx, icg) :: rest
    else if let some (_, inst, spec) := combDrvOf.get? nb then
      if spec.inputs.length == 1 then
        match findPortExpr? inst.conns spec.inputs[0]! >>= exprToNetBit? with
        | some inNb => traceIcgChain combDrvOf icgDrvOf fuel' inNb | none => []
      else []
    else []

def verifyDbusAxi (ctx : SiliconDesignCtx) : IO (Array ShardCecResult) := do
  IO.println "=== [5/5] DbusAxi (`188` FF + 193 POs) ==="
  let some vexMod := ctx.rawDesign.modules.find? (·.name.startsWith "VexRiscvAxi4_")
    | throw <| IO.userError "VexRiscvAxi4_* not found"
  let decls := buildDeclTable vexMod
  let instArr := vexMod.insts.toArray
  let mut combDrvOf : Std.HashMap NetBit (Nat × CellInst × CombCellSpec) := {}
  let mut icgDrvOf  : Std.HashMap NetBit (Nat × CellInst) := {}
  let mut dcacheConns : Std.HashMap String (List NetBit) := {}
  for idx in [0:instArr.size] do
    let inst := instArr[idx]!
    if inst.instName == "dataCache_1" then
      for pc in inst.conns do
        if let some e := pc.expr then
          if let .ok sigs := flattenExpr decls e then
            let nbs :=
              sigs.filterMap fun
                | .net nb =>
                  if nb.name.startsWith "SYNOPSYS_UNCONNECTED" then none else some nb | .const _ =>
                  none
            dcacheConns := dcacheConns.insert pc.port nbs
    else if let some (.comb spec) := tsmcLib.lookup inst.cellType then
      for (outPin, _) in spec.outputs do
        if let some outNb := findPortExpr? inst.conns outPin >>= exprToNetBit? then
          combDrvOf := combDrvOf.insert outNb (idx, inst, spec)
    else if inst.cellType.startsWith "SNPS_CLOCK_GATE_" then
      if let some enclkNb := findPortExpr? inst.conns "ENCLK" >>= exprToNetBit? then
        icgDrvOf := icgDrvOf.insert enclkNb (idx, inst)
  let supportMods :=
    ctx.canonDesign.filter fun m =>
      m.name.startsWith "SNPS_CLOCK_GATE_" || compositeWrapperNames.contains m.name
  let mut supportNames : Std.HashSet String := {}
  for m in supportMods do supportNames := supportNames.insert m.name

  let mkWireVec := fun (nm : String) (w : Nat) =>
    (List.range w).map fun k => ({ name := nm, bit := w - 1 - k } : NetBit)
  let getDc := fun (port : String) =>
    match dcacheConns.get? port with
    | some nbs => Except.ok nbs
    | none => .error s!"missing dataCache_1.{port}"
  let inPorts : List (String × List NetBit) :=
    [ ("reset", [{ name := "reset", bit := 0 }])
    , ("cmd_valid", ← IO.ofExcept <| getDc "io_mem_cmd_valid")
    , ("cmd_wr",    ← IO.ofExcept <| getDc "io_mem_cmd_payload_wr")
    , ("cmd_address", mkWireVec "dataCache_1_io_mem_cmd_payload_address" 32)
    , ("cmd_data",    mkWireVec "dataCache_1_io_mem_cmd_payload_data" 32)
    , ("cmd_mask",    mkWireVec "dataCache_1_io_mem_cmd_payload_mask" 4)
    , ("cmd_size",    mkWireVec "dataCache_1_io_mem_cmd_payload_size" 3)
    , ("cmd_last",  ← IO.ofExcept <| getDc "io_mem_cmd_payload_last")
    , ("aw_ready", [{ name := "dBusAxi_aw_ready", bit := 0 }]), ("w_ready",
      [{ name := "dBusAxi_w_ready", bit := 0 }])
    , ("b_valid",  [{ name := "dBusAxi_b_valid", bit := 0 }]),  ("ar_ready",
      [{ name := "dBusAxi_ar_ready", bit := 0 }])
    , ("r_valid",  [{ name := "dBusAxi_r_valid", bit := 0 }])
    , ("r_resp",   mkWireVec "dBusAxi_r_payload_resp" 2)
    , ("r_data",   mkWireVec "dBusAxi_r_payload_data" 32) ]
  let mkAxiAddrOut := fun (ch : String) =>
    [ (s!"{ch}_valid", [{ name := s!"dBusAxi_{ch}_valid", bit := 0 }])
    , (s!"{ch}_id",    [{ name := s!"dBusAxi_{ch}_payload_id", bit := 0 }])
    , (s!"{ch}_addr",  mkWireVec s!"dBusAxi_{ch}_payload_addr" 32)
    , (s!"{ch}_len",   mkWireVec s!"dBusAxi_{ch}_payload_len" 8)
    , (s!"{ch}_size",  mkWireVec s!"dBusAxi_{ch}_payload_size" 3)
    , (s!"{ch}_burst", mkWireVec s!"dBusAxi_{ch}_payload_burst" 2)
    , (s!"{ch}_lock",  [{ name := s!"dBusAxi_{ch}_payload_lock", bit := 0 }])
    , (s!"{ch}_cache", mkWireVec s!"dBusAxi_{ch}_payload_cache" 4)
    , (s!"{ch}_prot",  mkWireVec s!"dBusAxi_{ch}_payload_prot" 3)
    , (s!"{ch}_qos",   mkWireVec s!"dBusAxi_{ch}_payload_qos" 4) ]
  let outPorts : List (String × List NetBit) :=
    [ ("cmd_ready", ← IO.ofExcept <| getDc "io_mem_cmd_ready")
    , ("rsp_valid", ← IO.ofExcept <| getDc "io_mem_rsp_valid")
    , ("rsp_error", ← IO.ofExcept <| getDc "io_mem_rsp_payload_error")
    , ("rsp_data",  ← IO.ofExcept <| getDc "io_mem_rsp_payload_data") ] ++
    mkAxiAddrOut "aw" ++
    [ ("w_valid", [{ name := "dBusAxi_w_valid", bit := 0 }])
    , ("w_data",  mkWireVec "dBusAxi_w_payload_data" 32)
    , ("w_strb",  mkWireVec "dBusAxi_w_payload_strb" 4)
    , ("w_last",  [{ name := "dBusAxi_w_payload_last", bit := 0 }])
    , ("b_ready", [{ name := "dBusAxi_b_ready", bit := 0 }]) ] ++
    mkAxiAddrOut "ar" ++ [ ("r_ready", [{ name := "dBusAxi_r_ready", bit := 0 }]) ]
  let s4Filter := fun (nm : String) =>
    nm.startsWith "toplevel_dataCache_1_io_mem_cmd_" || nm.startsWith "u_zz_dBus_cmd_ready" ||
    nm == "u_zz_4_reg" || nm == "u_zz_when_Stream_l992_2_reg" ||
    nm == "u_zz_when_Stream_l992_3_reg" || nm.startsWith "dBus_rsp_regNext"

  let mut ownRaw : Array (Nat × CellInst) := #[]
  for idx in [0:instArr.size] do
    let inst := instArr[idx]!
    if s4Filter inst.instName && !inst.instName.startsWith "clk_gate" then
      ownRaw := ownRaw.push (idx, inst)
  let mut ownQSet : Std.HashSet NetBit := {}
  for (_, inst) in ownRaw do
    for qp in ["Q", "QN", "Q1", "Q2", "Q3", "Q4", "QN1", "QN2", "QN3", "QN4"] do
      if let some qnb := findPortExpr? inst.conns qp >>= exprToNetBit? then
        ownQSet := ownQSet.insert qnb
  let canonClk := "aclk"
  let mut keptIcgMap : Std.HashMap Nat CellInst := {}
  let mut rewrittenFlops : Array CellInst := Array.mkEmpty ownRaw.size
  let mut combSeeds : Array NetBit := #[]
  for (_, inst) in ownRaw do
    let cpPin := if (findPortExpr? inst.conns "CP").isSome then "CP" else "CPN"
    let cpExpr ← match findPortExpr? inst.conns cpPin >>= exprToNetBit? with
      | some cpNb =>
        let chain := traceIcgChain combDrvOf icgDrvOf 32 cpNb
        match chain with
        | [] => pure (.ident canonClk)
        | (_, innerIcg) :: _ => do
          let rec addChain : List (Nat × CellInst) → Array NetBit → Std.HashMap Nat CellInst →
            Array NetBit × Std.HashMap Nat CellInst
            | [], seeds, m => (seeds, m)
            | (idx, icgInst) :: rest, seeds, m =>
              let (seeds', m') := if m.contains idx then (seeds, m) else
                let seeds1 :=
                  match findPortExpr? icgInst.conns "EN" >>= exprToNetBit? with
                    | some enNb =>
                      seeds.push enNb | none => seeds
                let clkExpr : LeanQbe.T.Examples.Cec.Netlist.Expr := match rest with
                  | (_, pIcg) :: _ =>
                    (match findPortExpr? pIcg.conns "ENCLK" >>= exprToNetBit? with
                      | some nb =>
                        netBitToExpr decls nb | none => .ident canonClk)
                  | [] => .ident canonClk
                let c1 :=
                  rewritePortConn (rewritePortConn icgInst.conns "CLK" clkExpr) "TE" (.const
                    [false])
                (seeds1, m.insert idx { icgInst with conns := c1 })
              addChain rest seeds' m'
          let (s', m') := addChain chain combSeeds keptIcgMap
          combSeeds := s'; keptIcgMap := m'
          pure (match findPortExpr? innerIcg.conns "ENCLK" >>= exprToNetBit? with
            | some nb =>
              netBitToExpr decls nb | none => .ident canonClk)
      | none => pure (.ident canonClk)
    let conns1 :=
      rewritePortConn (rewritePortConn (rewritePortConn inst.conns cpPin cpExpr) "SE" (.const
        [false])) "SI" (.const [false])
    for pc in conns1 do
      if isDataOrResetFlopPin pc.port then
        if let some (.net nb) := pc.expr >>= exprToSignal? then combSeeds := combSeeds.push nb
    rewrittenFlops := rewrittenFlops.push { inst with conns := conns1 }
  for (_, nbs) in outPorts do for nb in nbs do combSeeds := combSeeds.push nb
  let mut stopSet : Std.HashSet NetBit := ownQSet.insert { name := "test_se", bit := 0 }
  for (_, bits) in inPorts do for nb in bits do stopSet := stopSet.insert nb
  let mut vis : Std.HashSet NetBit := {}
  let mut keptIdxSet : Std.HashSet Nat := {}
  let mut keptCombInsts : Array CellInst := #[]
  let mut badLeaves : Array NetBit := #[]
  for seed in combSeeds do
    let (v', ks', ki',
      lf') := traceCombGo combDrvOf stopSet seed vis keptIdxSet keptCombInsts badLeaves
    vis := v'; keptIdxSet := ks'; keptCombInsts := ki'; badLeaves := lf'
  if !badLeaves.isEmpty then
    throw <| IO.userError
      (s!"DbusAxi slice unexpected leaves: {reprStr (badLeaves.toList.take 8)}")
  let mut allInsts : Array CellInst := rewrittenFlops ++ keptCombInsts
  for (_, icgInst) in keptIcgMap.toList do allInsts := allInsts.push icgInst
  let mut modAssigns : List AssignStmt := [{ lhs := .ident "test_se", rhs := .const [false] }]
  let mut hdrPorts : Array String := #[]
  let mut portDecls : Array NetDecl := #[]
  let mut boundNbs : Std.HashSet NetBit :=
    ({} : Std.HashSet NetBit).insert { name := "test_se", bit := 0 }
  let mut usedWireNames : Std.HashSet String := ({} : Std.HashSet String).insert "test_se"
  let mut inIdx := 0
  for (pNm, bits) in inPorts do
    let w := bits.length; let synNm := s!"__in_{inIdx}_{pNm}"; inIdx := inIdx + 1
    hdrPorts := hdrPorts.push synNm
    let rng := if w > 1 then some { msb := w - 1, lsb := 0 } else none
    portDecls := portDecls.push { dir := some .input, range := rng, name := synNm }
    for k in [0:w] do
      let b := w - 1 - k; let tgtNb := bits[k]!
      usedWireNames := usedWireNames.insert tgtNb.name
      if !boundNbs.contains tgtNb then
        boundNbs := boundNbs.insert tgtNb
        modAssigns :=
          { lhs := netBitToExpr decls tgtNb,
            rhs := if w > 1 then .bitSelect synNm b else .ident synNm } :: modAssigns
  let mut outIdx := 0
  for (oNm, nbs) in outPorts do
    let w := nbs.length; let synNm := s!"__out_{outIdx}_{oNm}"; outIdx := outIdx + 1
    hdrPorts := hdrPorts.push synNm
    let rng := if w > 1 then some { msb := w - 1, lsb := 0 } else none
    portDecls := portDecls.push { dir := some .output, range := rng, name := synNm }
    for k in [0:w] do
      let b := w - 1 - k; let srcNb := nbs[k]!
      usedWireNames := usedWireNames.insert srcNb.name
      let ma : AssignStmt :=
        { lhs := if w > 1 then .bitSelect synNm b else .ident synNm,
          rhs := netBitToExpr decls srcNb }
      modAssigns := ma :: modAssigns
  for inst in allInsts do
    for pc in inst.conns do
      if let some e := pc.expr then
        for nm in collectExprNames e do usedWireNames := usedWireNames.insert nm
  for a in modAssigns do
    for nm in collectExprNames a.lhs ++ collectExprNames a.rhs do
      usedWireNames := usedWireNames.insert nm
  let mut wireDecls : Array NetDecl := #[{ dir := none, range := none, name := canonClk }]
  for nm in usedWireNames.toList do
    if nm != canonClk && !hdrPorts.contains nm then
      match decls.get? nm with
      | some d => wireDecls := wireDecls.push { d with dir := none }
      | none => wireDecls := wireDecls.push { dir := none, range := none, name := nm }
  let rawSlice : NetlistModule :=
    { name := "VexDbusAxi188", ports := hdrPorts.toList, decls := (portDecls ++ wireDecls).toList
    , assigns := modAssigns, insts := allInsts.toList, isBlackbox := false }
  let hierMod ← IO.ofExcept <| Hier.Detail.classifyModuleInsts supportNames tsmcLib rawSlice
  let (flatMod,
    flatLib) ← IO.ofExcept <| Hier.flattenDesign (supportMods.push hierMod) "VexDbusAxi188" tsmcLib
      {}
  let (nlRaw, repS4) ← IO.ofExcept <| elaborateModule flatMod flatLib
  let some gImplS4 :=
    fastElabToAigerSeq (revElabIo nlRaw) | throw <| IO.userError "DbusAxi impl AIGER failed"
  let gSpecS4 ← compileSeq qDbusAxiSil
  let gMutS4  ← compileSeq qDbusAxiMut
  let (_,
    rmS4) ← IO.ofExcept <| buildPermFromNetlistFlops DbusAxiState (reportRegKeys repS4)
      mapDbusAxiFlopPath false
  let t0 ← IO.asTask (prio :=
    .dedicated) (runSinglePairCec "dbus_axi_188ff" 20 false gSpecS4 gImplS4 rmS4)
  let t1 ← IO.asTask (prio :=
    .dedicated) (runSinglePairCec "mut_dbus_fence" 10 true gMutS4 gImplS4 rmS4)
  return #[← IO.ofExcept t0.get, ← IO.ofExcept t1.get]

/-! ## 6. Unified Main Entrypoint (`27` Positive + `5` Mutants = `32/32`) -/

def runAll : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let outPath ← resolveNativeCecResultsPath "mem_mmu_cec_summary.json"
  IO.FS.createDirAll workRoot
  if let some p := (System.FilePath.mk outPath).parent then
    IO.FS.createDirAll p
  let ctx ← loadSiliconDesignCtx
  let r1 ← verifySramWrappers ctx
  let r2 ← verifyMmu ctx
  let r3 ← verifyICache ctx
  let r4 ← verifyDataCache ctx
  let r5 ← verifyDbusAxi ctx
  let all := r1 ++ r2 ++ r3 ++ r4 ++ r5
  let posPass : Nat :=
    all.foldl (fun acc r => if r.expectedRc == 20 && r.passed then acc + 1 else acc) 0
  let posTot  : Nat := all.foldl (fun acc r => if r.expectedRc == 20 then acc + 1 else acc) 0
  let mutPass : Nat :=
    all.foldl (fun acc r => if r.expectedRc == 10 && r.passed then acc + 1 else acc) 0
  let mutTot  : Nat := all.foldl (fun acc r => if r.expectedRc == 10 then acc + 1 else acc) 0
  let allOk   := all.all (·.passed)
  let wallMs  := (← IO.monoMsNow) - t0
  let summary := Json.mkObj
    [ ("suite", Json.str "LeanQbe.T.Examples.Quartz.Bao1x.Silicon.MemMmuCec")
    , ("total_flops", Json.num 2646)
    , ("sram_flops", Json.num 1249)
    , ("mmu_flops", Json.num 831)
    , ("icache_flops", Json.num 114)
    , ("datacache_flops", Json.num 264)
    , ("dbus_axi_flops", Json.num 188)
    , ("positive_passed", Json.num posPass), ("positive_total", Json.num posTot)
    , ("mutant_passed", Json.num mutPass), ("mutant_total", Json.num mutTot)
    , ("all_passed", Json.bool allOk), ("wall_ms", Json.num wallMs) ]
  IO.FS.writeFile outPath (Json.pretty summary ++ "\n")
  IO.println (
    s!"=== SUMMARY: all_passed={allOk}, positive={posPass}/{posTot} (2,646 FF + cones), " ++
      s!"mutants={mutPass}/{mutTot}, wall={wallMs}ms -> {outPath} ===")
  return if allOk then 0 else 1

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.MemMmuCec

def main : IO UInt32 := LeanQbe.T.Examples.Quartz.Bao1x.Silicon.MemMmuCec.runAll

end
