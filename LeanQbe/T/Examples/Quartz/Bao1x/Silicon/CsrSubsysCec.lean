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
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder

@[expose] public section

/-!
# Closed-Loop Clean V2 `4,424`-FF CSR Subsystem Parallel Native CEC
(`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CsrSubsysCec`)

Directly verifies the clean V2 `4,424`-FF `qCsrSubsys` module
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch/Soc/CsrSubsys.lean`,
composing `CsrBus`, `Cdc`, `IrqArray`, `Mailbox`, `TicktimerSusres`, `Timers`, `CoreUser`, and
`SysCtrl`) against Baochip-1x's taped-out `cram_axi` silicon netlist
(`../vex-sim/lib/netlist/vex-redacted-clean.v`, cutting the `7` non-CSR submodules: `VexRiscvAxi4`,
`axi_crossbar`, `axi_axil_adapter`, `axi_axil_adapter_1`, `Ram_1w_1rs`, `Ram_1w_1rs_1`,
`fdre_cosim`;
`0` uncut blackboxes):

1. **Compile-Time `Lean.collectAxioms` Audit:** enforces `<= std3` (`0` custom axioms, `0` `sorry`,
   `0` `native_decide`) on every theorem across all clean V2 CSR subsystem modules.
2. **Full `4,424`-FF 2-Clock-Domain Elaboration & Bijective `RMap` Verification:**
     - Elaborates `cram_axi`'s CSR subsystem (`3,062 aclk↑ + 1,362 always_on↑ = 4,424` FF, `0` async
     resets),
     verifies `fastCheckElabWf == true`, and builds the single mechanical `4,424`-FF bijective
     `RMap` via
     `RMapBuilder.buildPermFromNetlistFlops` enforcing `WholeChipInfra.checkBijectivePermRMap rm
     4424 == true`.
   - Remaps silicon PIs/POs directly to `CsrSubsysIn`/`CsrSubsysOut` while asserting **0**
     unmapped PIs inside any active flop/PO cone.
3. **100% (`4,424 / 4,424` FF) + 100% (`81` Connected Boundary PO Bits) Parallel COI-Sharded Native
CEC
   (`WholeChipInfra.runCecShardsParallel`, up to `16` workers):**
   - `12` strictly disjoint latch shards partitioning `0 .. 4423` (`rc = 20 EQUIVALENT`),
   - `1` boundary PO shard covering all `81` CSR subsystem outputs (`rc = 20 EQUIVALENT`).
4. **4 Cross-Peripheral Wiring Mutants (`rc = 10 COUNTEREXAMPLE`, strictly isolated in this
harness).**
5. **Summary JSON:** written to `native_cec/results/csr_subsys_cec_summary.json`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CsrSubsysCec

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
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder

def summaryJsonPath : String := "native_cec/results/csr_subsys_cec_summary.json"
def netlistPath     : String := "../vex-sim/lib/netlist/vex-redacted-clean.v"
def canonWrapPath   : String := "Cells/tsmc_seq_wrappers.v"
def vsyncWrapPath   : String := "Cells/tsmc_seq_wrappers_vendor_sync.v"
def flopTablePath   : String := "audit/flop_table.jsonl"

def xbarModName  : String :=
  "axi_crossbar_1_3_20_20_1_1_0_1_0_1_0_1_0_1_0_1_0_0_0_0_0_15_2a_15_15_2a_152255"
def adp0ModName  : String := "axi_axil_adapter_20_20_1_20_1_01"
def adp1ModName  : String := "axi_axil_adapter_20_20_1_20_1_00"
def ram0ModName  : String :=
  "Ram_1w_1rs_RAM_DP_1024_32_400_20_0_a_20_0_a_20_I_rbs_rbif_slavedp_AW_10_DW_320"
def ram1ModName  : String :=
  "Ram_1w_1rs_RAM_DP_1024_32_400_20_0_a_20_0_a_20_I_rbs_rbif_slavedp_AW_10_DW_321"
def fdreModName  : String := "fdre_cosim"


/-! ## 2. Cross-Peripheral Wiring Mutants (Strictly Isolated in CEC Harness) -/

/-- Mutant 1 (`CsrBridge` → `csrWtest`): invert `csrBus.wValid` entering `qCsrSubsys`. -/
def qMutBridgeToWtest : QSeqModule CsrSubsysIn.qtype CsrSubsysState CsrSubsysOut.qtype :=
  mkSeq "csr_mut_bridge_to_wtest" fun {_var _fn} =>
    bindQFns (qCsrSubsys.step _ _) fun subFn =>
    (quartz|
      fn mut_bridge_to_wtest (arg : .pair CsrSubsysState CsrSubsysIn.qtype) :
          .pair CsrSubsysState CsrSubsysOut.qtype :=
        let (st, inp) := arg
        let b := inp.csrBus
        let inp' := { inp with csrBus := { b with wValid := !b.wValid } }
        subFn((st, inp')))

/-- Mutant 2 (`csrWtest.readBank` → OR-bus → `CsrBridge.rData`): flip `csrWtest.readBank[0]`. -/
def qMutReadBankToBridge : QSeqModule CsrSubsysIn.qtype CsrSubsysState CsrSubsysOut.qtype :=
  mkSeq "csr_mut_readbank_to_bridge" fun {_var _fn} =>
    bindQFns (qCsrSubsys.step _ _) fun subFn =>
    (quartz|
      fn mut_readbank_to_bridge (arg : .pair CsrSubsysState CsrSubsysIn.qtype) :
          .pair CsrSubsysState CsrSubsysOut.qtype :=
        let (st, inp) := arg
        let wt := st.csrWtest
        let st' := { st with csrWtest := { wt with readBank := wt.readBank ^^^ 1#32 } }
        subFn((st', inp)))

/-- Mutant 3 (`irqBanks[0]` → `extIrq23_0` → `idleSleep.noIrqPending`): flip
  `irqBanks[0].aon.pending[0]`. -/
def qMutIrqToIdleSleep : QSeqModule CsrSubsysIn.qtype CsrSubsysState CsrSubsysOut.qtype :=
  mkSeq "csr_mut_irq_to_idle_sleep" fun {_var _fn} =>
    bindQFns (qCsrSubsys.step _ _) fun subFn =>
    (quartz|
      fn mut_irq_to_idle_sleep (arg : .pair CsrSubsysState CsrSubsysIn.qtype) :
          .pair CsrSubsysState CsrSubsysOut.qtype :=
        let (st, inp) := arg
        let arr := st.irqBanks; let b0 := arr[0#5]; let ao := b0.aon
        let b0' := { b0 with aon := { ao with pending := ao.pending ^^^ 1#16 } }
        let arr' := arr[0#5 := b0']
        let st' := { st with irqBanks := arr' }
        subFn((st', inp)))

/-- Mutant 4 (`susres`/`Cdc` → `ticktimer`): invert `ticktimerSusres.aon.cdc.pauseSync.stage1`. -/
def qMutSusresCdcToTicktimer : QSeqModule CsrSubsysIn.qtype CsrSubsysState CsrSubsysOut.qtype :=
  mkSeq "csr_mut_susres_cdc_to_ticktimer" fun {_var _fn} =>
    bindQFns (qCsrSubsys.step _ _) fun subFn =>
    (quartz|
      fn mut_susres_cdc_to_ticktimer (arg : .pair CsrSubsysState CsrSubsysIn.qtype) :
          .pair CsrSubsysState CsrSubsysOut.qtype :=
        let (st, inp) := arg
        let ts := st.ticktimerSusres; let ao := ts.aon; let cdc := ao.cdc; let ps := cdc.pauseSync
        let st' := { st with ticktimerSusres := { ts with aon := { ao with cdc :=
          { cdc with pauseSync := { ps with stage1 := !ps.stage1 } } } } }
        subFn((st', inp)))

/-! ## 3. Full `4,424`-FF 2-Clock Silicon `cram_axi` CSR Subsystem Elaboration -/

def collectPortBitKeysMsb (m : NetlistModule) :
    (Array (String × Nat) × Array (String × Nat)) := Id.run do
  let dt := buildDeclTable m
  let mut ins : Array (String × Nat) := #[]
  let mut outs : Array (String × Nat) := #[]
  for p in m.ports do
    if let some d := dt.get? p then
      if d.dir == some .input then
        for b in d.indices do
          ins := ins.push (p, if d.range.isSome then b else 0)
      else if d.dir == some .output then
        for b in d.indices do
          outs := outs.push (p, if d.range.isSome then b else 0)
  return (ins, outs)

structure CsrSiliconElab where
  nlTicks : ElabNetlist
  report : ClockTraceReport
  domains : Array ClockDomain
  cutPorts : List CutBlackboxPort
  piBitKeysMsb : Array (String × Nat) -- WITHOUT the 2 prepended tick PIs
  poBitKeysMsb : Array (String × Nat)
  tickDomainLabels : Array (String × ClockPolarity)
  elabMs : Nat

def elabCramAxiCsr4424 (ctx : SiliconDesignCtx) : IO CsrSiliconElab := do
  let t0 ← IO.monoMsNow
  let harness ← IO.ofExcept (buildCramAxiTopHarness ctx.rawDesign "H_cram_axi_csr_4424")
  let designH ← IO.ofExcept (appendHarnessToDesign ctx.canonDesign tsmcLib harness.harnessVerilog)
  let cutSet : Std.HashSet String := Std.HashSet.ofList
    [vexRiscvModuleName, xbarModName, adp0ModName, adp1ModName, ram0ModName, ram1ModName,
      fdreModName]
  let (flatMod0,
    flatLib) ← IO.ofExcept (Hier.flattenDesign designH harness.harnessName tsmcLib cutSet)

  let mut bbCount := 0
  for inst in flatMod0.insts do
    if let some (.blackbox _) := flatLib.lookup inst.cellType then
      bbCount := bbCount + 1
  if bbCount != 7 then
    throw <| IO.userError
      s!"expected 7 cut blackboxes (Vex, xbar, adp0, adp1, ram0, ram1, fdre), found {bbCount}"

  let (cutMod, cutPorts) ← IO.ofExcept (cutBlackboxes flatMod0 flatLib)
  let (nlBase, report) ← IO.ofExcept (elaborateModuleMultiClock cutMod flatLib false)
  if nlBase.flops.size != 4424 then
    throw <| IO.userError s!"expected 4424 elaborated CSR flops, got {nlBase.flops.size}"
  if !nlBase.blackboxes.isEmpty then
    throw <| IO.userError s!"expected 0 uncut blackboxes, got {nlBase.blackboxes.length}"
  unless fastCheckElabWf nlBase do
    throw <| IO.userError "fastCheckElabWf failed on nlBase"

  let domains := nlBase.clockDomains
  if domains.size != 2 then
    throw <| IO.userError s!"expected 2 CSR clock domains (aclk↑, always_on↑), got {domains.size}"
  let nlTicks := ticksToEnables nlBase domains
  unless fastCheckElabWf nlTicks do
    throw <| IO.userError "fastCheckElabWf failed on nlTicks"

  let (piKeys, poKeys) := collectPortBitKeysMsb cutMod
  if piKeys.size != nlBase.piIds.size || poKeys.size != nlBase.poSigs.size then
    throw <| IO.userError (
      s!"port key mismatch: pi=({piKeys.size} vs {nlBase.piIds.size}) po=({poKeys.size} vs " ++
        s!"{nlBase.poSigs.size})")

  let mut netToPi : Std.HashMap NetId String := {}
  for i in [0:nlBase.piIds.size] do
    let (pNm, _) := piKeys[i]!
    netToPi := netToPi.insert nlBase.piIds[i]! pNm
  let tickLabels := domains.map fun d =>
    match d.rootClock with
    | .net nid => (netToPi.getD nid s!"net#{nid}", d.clkPol)
    | .const b => (s!"const_{b}", d.clkPol)

  let t1 ← IO.monoMsNow
  return {
    nlTicks := nlTicks, report := report, domains := domains, cutPorts := cutPorts
    piBitKeysMsb := piKeys, poBitKeysMsb := poKeys, tickDomainLabels := tickLabels
    elabMs := t1 - t0
  }

/-! ## 4. Mechanical `4,424`-FF Bijective `RMap` via `RMapBuilder` -/

def splitRegKeyBit (rk : String) : String × Nat :=
  if rk.endsWith "]" then
    match rk.splitOn "[" with
    | [stem, tail] =>
      let digits := tail.takeWhile (· != ']') |>.toString
      match digits.toNat? with
      | some b => (stem, b)
      | none => (rk, 0)
    | _ => (rk, 0)
  else (rk, 0)

def stripRegSuffix (stem : String) : String :=
  if stem.endsWith "_reg_" then (stem.dropEnd 5).toString
  else if stem.endsWith "_reg" then (stem.dropEnd 4).toString
  else stem

def irqIfIdxToArrayIdx (ifIdx : Nat) : Option Nat :=
  (irqArrayTable.find? fun e => e.ifIdx == ifIdx).map (·.idx)

def multiRegToPath (j : Nat) (stage : String) : Except String (List String) :=
  let base := ["ticktimerSusres", "aon", "cdc"]
  match j with
  | 0  => .ok (base ++ ["pauseSync", stage])
  | 1  => .ok (base ++ ["loadXfer", "fwd", "sync", stage])
  | 2  => .ok (base ++ ["loadXfer", "ack", "sync", stage])
  | 3  => .ok (base ++ ["pausedSync", stage])
  | 4  => .ok (base ++ ["timerSync", "ping", "sync", stage])
  | 5  => .ok (base ++ ["timerSync", "pong", "sync", stage])
  | 6  => .ok (base ++ ["timerSync", "bufSync", stage])
  | 7  => .ok (base ++ ["resumeSync", "ping", "sync", stage])
  | 8  => .ok (base ++ ["resumeSync", "pong", "sync", stage])
  | 9  => .ok (base ++ ["resumeSync", "bufSync", stage])
  | 10 => .ok (base ++ ["resetXfer", "fwd", "sync", stage])
  | 11 => .ok (base ++ ["resetXfer", "ack", "sync", stage])
  | 12 => .ok (base ++ ["ping", "fwd", "sync", stage])
  | 13 => .ok (base ++ ["ping", "ack", "sync", stage])
  | 14 => .ok (base ++ ["pong", "fwd", "sync", stage])
  | 15 => .ok (base ++ ["pong", "ack", "sync", stage])
  | _  => .error s!"out-of-range multiregimpl index {j}"

def topCsrKeyTo (rk : String) : Except String (List String × Nat) := do
  let (rawStem, bit) := splitRegKeyBit rk
  let stem := stripRegSuffix rawStem

  match stem with
  -- 1. Shared 21-FF CsrBridge
  | "cramsoc_axilite2csr_state" => return (["bridge", "axiliteState"], bit)
  | "cramsoc_last_was_read"     => return (["bridge", "lastWasRead"], 0)
  | "socbushandler_slave_sel_reg0" => return (["bridge", "awSel"], 0)
  | "socbushandler_slave_sel_reg1" => return (["bridge", "arSel"], 0)
  | "socbushandler_axiliterequestcounter0_counter" => return (["bridge", "awReqCnt"], bit)
  | "socbushandler_axiliterequestcounter1_counter" => return (["bridge", "arReqCnt"], bit)
  -- 2. SysCtrl & Timers
  | "csr_wtest_storage"         => return (["csrWtest", "wtest"], bit)
  | "latched_value"             => return (["resetStatus", "latchedValue"], bit)
  | "debug_reset"               => return (["debugResetSync", "debugReset"], 0)
  | "reset_debug_logic"         => return (["debugResetSync", "resetDebugLogic"], 0)
  | "cpu_int_active"            => return (["idleSleep", "noIrqPending"], 0)
  | "active_timeout"            => return (["idleSleep", "timeout", "activeTimeout"], bit)
  | "ibus_r_active"             => return (["idleSleep", "timeout", "ibusRActive"], 0)
  | "dbus_r_active"             => return (["idleSleep", "timeout", "dbusRActive"], 0)
  | "dbus_w_active"             => return (["idleSleep", "timeout", "dbusWActive"], 0)
  | "pbus_r_active"             => return (["idleSleep", "timeout", "pbusRActive"], 0)
  | "pbus_w_active"             => return (["idleSleep", "timeout", "pbusWActive"], 0)
  | "d11ctime_control_storage"  => return (["d11cTime", "csr", "control"], bit)
  | "d11ctime_counter"          => return (["d11cTime", "aon", "counter"], bit)
  | "d11ctime_heartbeat"        => return (["d11cTime", "aon", "heartbeat"], 0)
  -- 3. `cramsoc_timer` (136 FF)
  | "cramsoc_load_storage"         => return (["cramsocTimer", "csr", "load"], bit)
  | "cramsoc_reload_storage"       => return (["cramsocTimer", "csr", "reload"], bit)
  | "cramsoc_en_storage"           => return (["cramsocTimer", "csr", "en"], 0)
  | "cramsoc_update_value_storage" => return (["cramsocTimer", "csr", "updateValueStorage"], 0)
  | "cramsoc_update_value_re"      => return (["cramsocTimer", "csr", "updateValueRe"], 0)
  | "cramsoc_pending_re"           => return (["cramsocTimer", "csr", "pendingRe"], 0)
  | "cramsoc_pending_r"            => return (["cramsocTimer", "csr", "pendingR"], 0)
  | "cramsoc_enable_storage"       => return (["cramsocTimer", "csr", "enable"], 0)
  | "cramsoc_value_status"         => return (["cramsocTimer", "core", "valueStatus"], bit)
  | "cramsoc_zero_pending"         => return (["cramsocTimer", "core", "zeroPending"], 0)
  | "cramsoc_zero_trigger_d"       => return (["cramsocTimer", "core", "zeroTriggerD"], 0)
  | "cramsoc_value"                => return (["cramsocTimer", "core", "value"], bit)
  -- 4. `coreuser` (187 FF)
  | "coreuser_control_storage"   => return (["coreUser", "csr", "control"], bit)
  | "coreuser_map_lo_storage"    => return (["coreUser", "csr", "mapLo"], bit)
  | "coreuser_map_hi_storage"    => return (["coreUser", "csr", "mapHi"], bit)
  | "coreuser_uservalue_storage" => return (["coreUser", "csr", "userValue"], bit)
  | "coreuser_protect_storage"   => return (["coreUser", "csr", "protect"], 0)
  | "coreuser_enable1"           => return (["coreUser", "pipe", "enable1"], 0)
  | "coreuser_invert_priv1"      => return (["coreUser", "pipe", "invertPriv1"], 0)
  | "coreuser_vex"               => return (["coreUser", "pipe", "coreuserVex"], bit)
  | "vex_mm"                     => return (["coreUser", "pipe", "vexMm"], 0)
  | "coreuser_coreuser"          => return (["coreUser", "pipe", "coreuserRd"], bit)
  | "coreuser_mm"                => return (["coreUser", "pipe", "mmRd"], 0)
  | "coreuser_user_default"      => return (["coreUser", "cam", "fallbackUser"], bit)
  -- 5. `susres` (76 FF)
  | "susres_control_storage"     => return (["ticktimerSusres", "aclk", "susres", "control",
    "storage"], bit)
  | "susres_control_re"          => return (["ticktimerSusres", "aclk", "susres", "control", "re"],
    0)
  | "susres_resume_time_storage" => return (["ticktimerSusres", "aclk", "susres", "resumeTime"],
    bit)
  | "susres_state_storage"       => return (["ticktimerSusres", "aclk", "susres", "state"], bit)
  | "susres_interrupt_storage"   => return (["ticktimerSusres", "aclk", "susres", "interrupt",
    "storage"], 0)
  | "susres_interrupt_re"        => return (["ticktimerSusres", "aclk", "susres", "interrupt",
    "re"], 0)
  | "susres_pending_r"           => return (["ticktimerSusres", "aclk", "susres", "pendingWr",
    "storage"], 0)
  | "susres_pending_re"          => return (["ticktimerSusres", "aclk", "susres", "pendingWr",
    "re"], 0)
  | "susres_enable_storage"      => return (["ticktimerSusres", "aclk", "susres", "enable"], 0)
  | "susres_soft_int_pending"    => return (["ticktimerSusres", "aon", "susresEv", "pending"], 0)
  | "susres_soft_int_trigger_d"  => return (["ticktimerSusres", "aon", "susresEv", "triggerD"], 0)
  -- 6. `ticktimer` core + CSR (198 FF)
  | "ticktimer_control_storage"         => return (["ticktimerSusres", "aclk", "ticktimer",
    "control", "storage"], 0)
  | "ticktimer_control_re"              => return (["ticktimerSusres", "aclk", "ticktimer",
    "control", "re"], 0)
  | "ticktimer_msleep_target_storage"   => return (["ticktimerSusres", "aclk", "ticktimer",
    "msleepTarget"], bit)
  | "ticktimer_msleep_target_re"        => return (["ticktimerSusres", "aclk", "ticktimer",
    "msleepTargetRe"], 0)
  | "ticktimer_enable_storage"          => return (["ticktimerSusres", "aclk", "ticktimer",
    "enable"], 0)
  | "ticktimer_clocks_per_tick_storage" => return (["ticktimerSusres", "aclk", "ticktimer",
    "clocksPerTick"], bit)
  | "ticktimer_prescaler"               => return (["ticktimerSusres", "aon", "ticktimer",
    "prescaler"], bit)
  | "ticktimer_timer0"                  => return (["ticktimerSusres", "aon", "ticktimer",
    "timer0"], bit)
  | "ticktimer_paused1"                 => return (["ticktimerSusres", "aon", "ticktimer",
    "paused1"], 0)
  | "ticktimer_lockout_alarm"           => return (["ticktimerSusres", "aon", "ticktimer",
    "lockoutAlarm"], 0)
  -- 7. `mailbox` + `mb_client` (186 FF)
  | "cramsoc_mailbox_state"       => return (["mailbox", "mailbox", "endpoint", "fsm", "phase"],
    bit)
  | "cramsoc_mailboxclient_state" => return (["mailbox", "mbClient", "endpoint", "fsm", "phase"],
    bit)
  | "mailbox_loopback_storage"    => return (["mailbox", "mailbox", "loopback"], 0)
  | "mb_client_w_pending"         => return (["mailbox", "mbClient", "wPending"], 0)
  | "mailbox_w_over_bit"          => return (["mailbox", "mailbox", "endpoint", "ev", "txErr"], 0)
  | "mailbox_r_over_bit"          => return (["mailbox", "mailbox", "endpoint", "ev", "rxErr"], 0)
  | "mailbox_syncfifobufferedmacro0_syncfifobufferedmacro0_readable" => return (["mailbox",
    "mailbox", "txFifo", "readable"], 0)
  | "mailbox_syncfifobufferedmacro0_fifo_level"   => return (["mailbox", "mailbox", "txFifo",
    "level"], bit)
  | "mailbox_syncfifobufferedmacro0_fifo_produce" => return (["mailbox", "mailbox", "txFifo",
    "produce"], bit)
  | "mailbox_syncfifobufferedmacro0_fifo_consume" => return (["mailbox", "mailbox", "txFifo",
    "consume"], bit)
  | "mailbox_syncfifobufferedmacro1_syncfifobufferedmacro1_readable" => return (["mailbox",
    "mailbox", "rxFifo", "readable"], 0)
  | "mailbox_syncfifobufferedmacro1_fifo_level"   => return (["mailbox", "mailbox", "rxFifo",
    "level"], bit)
  | "mailbox_syncfifobufferedmacro1_fifo_produce" => return (["mailbox", "mailbox", "rxFifo",
    "produce"], bit)
  | "mailbox_syncfifobufferedmacro1_fifo_consume" => return (["mailbox", "mailbox", "rxFifo",
    "consume"], bit)
  | _ => pure ()

  -- 4b. `coreuser_lut{0..7}1` & `coreuser_user{0..7}1`
  if stem.startsWith "coreuser_lut" && stem.endsWith "1" && stem.length == 14 then
    let idxStr := (stem.drop 12).take 1 |>.toString
    if let some i := idxStr.toNat? then
      if i < 8 then return (["coreUser", "cam", "lut", toString i], bit)
  if stem.startsWith "coreuser_user" && stem.endsWith "1" && stem.length == 15 then
    let idxStr := (stem.drop 13).take 1 |>.toString
    if let some i := idxStr.toNat? then
      if i < 8 then return (["coreUser", "cam", "users", toString i], bit)

  -- 6b. `ticktimer` BlindXfer pulses & BusSync64 buses
  for (pName, v2Name) in [("ticktimer_load_xfer", "loadXfer"), ("ticktimer_reset_xfer",
    "resetXfer"),
                          ("ticktimer_ping", "ping"), ("ticktimer_pong", "pong")] do
    let pfx := pName ++ "_"
    if stem.startsWith pfx then
      let sub := (stem.drop pfx.length).toString
      let base := ["ticktimerSusres", "aon", "cdc", v2Name]
      match sub with
      | "blind"           => return (base ++ ["blind"], 0)
      | "ps_toggle_i"     => return (base ++ ["fwd", "toggleI"], 0)
      | "ps_toggle_o_r"   => return (base ++ ["fwd", "toggleOR"], 0)
      | "ps_ack_toggle_i" => return (base ++ ["ack", "toggleI"], 0)
      | "ps_ack_toggle_o_r" => return (base ++ ["ack", "toggleOR"], 0)
      | _ => pure ()
  for (bName, v2Name) in [("ticktimer_timer_sync", "timerSync"), ("ticktimer_resume_sync",
    "resumeSync")] do
    let pfx := bName ++ "_"
    if stem.startsWith pfx then
      let sub := (stem.drop pfx.length).toString
      let base := ["ticktimerSusres", "aon", "cdc", v2Name]
      match sub with
      | "o"               => return (base ++ ["o"], bit)
      | "ibuffer"         => return (base ++ ["ibuffer"], bit)
      | "count"           => return (base ++ ["count"], bit)
      | "starter"         => return (base ++ ["starter"], 0)
      | "ping_o1"         => return (base ++ ["pingO1"], 0)
      | "ping_toggle_i"   => return (base ++ ["ping", "toggleI"], 0)
      | "ping_toggle_o_r" => return (base ++ ["ping", "toggleOR"], 0)
      | "pong_toggle_i"   => return (base ++ ["pong", "toggleI"], 0)
      | "pong_toggle_o_r" => return (base ++ ["pong", "toggleOR"], 0)
      | _ => pure ()

  -- 7b. `mailbox_*` & `mb_client_*` endpoint fields
  for (pfx, basePath) in [("mailbox_", ["mailbox", "mailbox", "endpoint"]),
                          ("mb_client_", ["mailbox", "mbClient", "endpoint"])] do
    if stem.startsWith pfx then
      let sub := (stem.drop pfx.length).toString
      match sub with
      | "wdata_storage"   => return (basePath ++ ["csr", "wdata", "storage"], bit)
      | "wdata_re"        => return (basePath ++ ["csr", "wdata", "re"], 0)
      | "pending_r"       => return (basePath ++ ["csr", "pendingWr", "storage"], bit)
      | "pending_re"      => return (basePath ++ ["csr", "pendingWr", "re"], 0)
      | "enable_storage"  => return (basePath ++ ["csr", "enable"], bit)
      | "control_storage" => return (basePath ++ ["csr", "control", "storage"], 0)
      | "control_re"      => return (basePath ++ ["csr", "control", "re"], 0)
      | "done_storage"    => return (basePath ++ ["csr", "done", "storage"], 0)
      | "done_re"         => return (basePath ++ ["csr", "done", "re"], 0)
      | "available_pending"    => return (basePath ++ ["ev", "availablePending"], 0)
      | "abort_init_pending"   => return (basePath ++ ["ev", "abortInit", "pending"], 0)
      | "abort_init_trigger_d" => return (basePath ++ ["ev", "abortInit", "triggerD"], 0)
      | "abort_done_pending"   => return (basePath ++ ["ev", "abortDone", "pending"], 0)
      | "abort_done_trigger_d" => return (basePath ++ ["ev", "abortDone", "triggerD"], 0)
      | "error_pending"        => return (basePath ++ ["ev", "error", "pending"], 0)
      | "error_trigger_d"      => return (basePath ++ ["ev", "error", "triggerD"], 0)
      | "tx_err"               => return (basePath ++ ["ev", "txErr"], 0)
      | "rx_err"               => return (basePath ++ ["ev", "rxErr"], 0)
      | "abort_ack1"           => return (basePath ++ ["fsm", "abortAck"], 0)
      | "abort_in_progress1"   => return (basePath ++ ["fsm", "abortInProgress"], 0)
      | "w_abort"              => return (basePath ++ ["fsm", "wAbort"], 0)
      | _ => pure ()

  -- 8. `interface{0..28}_bank_bus_dat_r` (`608` FF, co-owned inside each peripheral!)
  if stem.startsWith "interface" && stem.endsWith "_bank_bus_dat_r" then
    let numPart := (stem.drop 9).dropEnd 15 |>.toString
    if let some ifIdx := numPart.toNat? then
      match ifIdx with
      | 0  => return (["coreUser", "readBank"], bit)
      | 1  => return (["csrWtest", "readBank"], bit)
      | 2  => return (["d11cTime", "readBank"], bit)
      | 23 => return (["mailbox", "mailbox", "readBank", "datR"], bit)
      | 24 => return (["mailbox", "mbClient", "readBank", "datR"], bit)
      | 25 => return (["resetStatus", "readBank"], bit)
      | 26 => return (["ticktimerSusres", "aclk", "readBank26", "datR"], bit)
      | 27 => return (["ticktimerSusres", "aclk", "readBank27", "datR"], bit)
      | 28 => return (["cramsocTimer", "readBank"], bit)
      | _  =>
        if let some k := irqIfIdxToArrayIdx ifIdx then
          return (["irqBanks", toString k, "aclk", "readBank", "datR"], bit)

  -- 9. `multiregimpl{0..15}_{regs0|regs1}` (`284` FF, co-owned inside `ticktimerSusres.aon.cdc`!)
  if stem.startsWith "multiregimpl" then
    let rest := (stem.drop 12).toString
    match rest.splitOn "_" with
    | [idxStr, regs] =>
      if let some j := idxStr.toNat? then
        let stage := if regs == "regs0" then "stage0" else "stage1"
        let p ← multiRegToPath j stage
        return (p, bit)
    | _ => pure ()

  -- 10. `irqarray{0..19}_*` (`2,280` FF)
  if stem.startsWith "irqarray" then
    let rest := (stem.drop 8).toString
    match rest.splitOn "_" with
    | idxStr :: subParts =>
      if let some k := idxStr.toNat? then
        let sub := "_".intercalate subParts
        let baseAclk := ["irqBanks", toString k, "aclk", "csr"]
        match sub with
        | "soft_storage"           => return (baseAclk ++ ["soft", "storage"], bit)
        | "soft_re"                => return (baseAclk ++ ["soft", "re"], 0)
        | "edge_triggered_storage" => return (baseAclk ++ ["edgeTriggered"], bit)
        | "polarity_storage"       => return (baseAclk ++ ["polarity"], bit)
        | "pending_r"              => return (baseAclk ++ ["pendingWr", "storage"], bit)
        | "pending_re"             => return (baseAclk ++ ["pendingWr", "re"], 0)
        | "enable_storage"         => return (baseAclk ++ ["enable"], bit)
        | _ =>
          if sub.startsWith "eventsourceflex" then
            let fRest := (sub.drop 15).toString
            match fRest.splitOn "_" with
            | chStr :: fldParts =>
              if let some ch := chStr.toNat? then
                let fld := "_".intercalate fldParts
                if ch ≥ 16 * k && ch < 16 * (k + 1) then
                  if fld == "pending" then return (["irqBanks", toString k, "aon", "pending"],
                    ch - 16 * k)
                  else if fld == "trigger_d" then return (["irqBanks", toString k, "aon",
                    "triggerD"], ch - 16 * k)
            | _ => pure ()
    | _ => pure ()

  .error s!"unmapped CSR flop key: `{rk}` (stem=`{stem}`, bit={bit})"

def buildCsr4424RMap (rep : ClockTraceReport) : Except String (Array Nat × RMap) := do
  let rawKeys := reportRegKeys rep
  if rawKeys.size != 4424 then
    .error s!"buildCsr4424RMap: expected 4424 flops, got {rawKeys.size}"
  let (perm, rm) ← buildPermFromNetlistFlops CsrSubsysState rawKeys (fun rk => do
    let (p, b) ← topCsrKeyTo rk
    .ok (p, b, false)) false
  unless checkBijectivePermRMap rm 4424 do
    .error "buildCsr4424RMap: checkBijectivePermRMap failed"
  .ok (perm, rm)

/-! ## 5. Exact `CsrSubsysIn` / `CsrSubsysOut` ↔ Silicon PI/PO Alignment -/

def findCutPort (cutPorts : List CutBlackboxPort) (instPfx pinName : String)
    (expDir : PortDir) : Except String String :=
  match cutPorts.find? fun cp =>
      (cp.instName == instPfx || cp.instName.startsWith (instPfx ++ "/")) &&
      cp.pinName == pinName && cp.exposedDir == expDir with
  | some cp => .ok cp.exposedPort
  | none => .error s!"missing cut blackbox port ({instPfx}, .{pinName}, {repr expDir})"

def buildCsrPiAlignment (el : CsrSiliconElab) : Except String (Array (Option Nat)) := do
  let mut siPiIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:el.piBitKeysMsb.size] do
    siPiIdx := siPiIdx.insert el.piBitKeysMsb[i]! (el.domains.size + i)

  let findTickIdx (clkNm : String) (pol : ClockPolarity) : Except String Nat := do
    for i in [0:el.tickDomainLabels.size] do
      let (nm, p) := el.tickDomainLabels[i]!
      if nm == clkNm && p == pol then return i
    .error (s!"missing silicon clock domain ({clkNm}, {repr pol}) in " ++
      s!"{repr el.tickDomainLabels.toList}")

  let tickAclkPos ← findTickIdx "aclk" .posedge
  let tickAonPos  ← findTickIdx "always_on" .posedge

  let cutOut (inst pin : String) : Except String String := findCutPort el.cutPorts inst pin .input
  let lookupSi (port : String) (b : Nat) : Except String Nat :=
    match siPiIdx.get? (port, b) with
    | some idx => .ok idx
    | none => .error s!"silicon input bit `({port}, {b})` not found"

  let goldPis := flattenLeafBitPathsArr CsrSubsysIn.qtype
  let mut implToGold : Array (Option Nat) := Array.replicate el.nlTicks.piIds.size none

  let bindSi (siIdx gIdx : Nat) (mp : Array (Option Nat)) : Except String (Array (Option Nat)) := do
    if siIdx >= mp.size then .error s!"PI index {siIdx} out of bounds ({mp.size})"
    if mp[siIdx]!.isSome then .error s!"duplicate binding on silicon PI {siIdx}"
    .ok (mp.set! siIdx (some gIdx))

  for gIdx in [0:goldPis.size] do
    let (path, b) := goldPis[gIdx]!
    match path with
    | ["ticks", "tickAclk"] => implToGold ← bindSi tickAclkPos gIdx implToGold
    | ["ticks", "tickAon"]  => implToGold ← bindSi tickAonPos  gIdx implToGold
    | ["rst"]               => implToGold ← bindSi (← lookupSi "rst" 0) gIdx implToGold
    -- AXI4-Lite CSR bus from `axi_axil_adapter_1`
    | ["csrBus",
      "awValid"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_awvalid") 0) gIdx
          implToGold
    | ["csrBus",
      "wValid"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_wvalid") 0) gIdx
          implToGold
    | ["csrBus",
      "bReady"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_bready") 0) gIdx
          implToGold
    | ["csrBus",
      "arValid"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_arvalid") 0) gIdx
          implToGold
    | ["csrBus",
      "rReady"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_rready") 0) gIdx
          implToGold
    | ["csrBus",
      "awAddr"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_awaddr") (b +
          2)) gIdx implToGold
    | ["csrBus",
      "arAddr"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_araddr") (b +
          2)) gIdx implToGold
    | ["csrBus",
      "wStrb"]   =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_wstrb") b) gIdx
          implToGold
    | ["csrBus",
      "wData"]   =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter_1" "m_axil_wdata") b) gIdx
          implToGold
    -- 20 raw IRQ banks
    | ["irqBanks",
      kStr]    => implToGold ← bindSi (← lookupSi s!"irqarray_bank{kStr}" b) gIdx implToGold
    -- Mailbox sideband + cut SRAM rd_data
    | ["mboxSide",
      "wValid"]       => implToGold ← bindSi (← lookupSi "mbox_w_valid" 0) gIdx implToGold
    | ["mboxSide",
      "wDone"]        => implToGold ← bindSi (← lookupSi "mbox_w_done" 0) gIdx implToGold
    | ["mboxSide",
      "wAbort"]       => implToGold ← bindSi (← lookupSi "mbox_w_abort" 0) gIdx implToGold
    | ["mboxSide",
      "rReady"]       => implToGold ← bindSi (← lookupSi "mbox_r_ready" 0) gIdx implToGold
    | ["mboxSide",
      "mailboxRdata"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/Ram_1w_1rs_1" "rd_data") b) gIdx implToGold
    | ["mboxSide",
      "mbClientRdat"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/Ram_1w_1rs" "rd_data") b) gIdx implToGold
    -- CoreUser sideband
    | ["coreUserSide",
      "protect"]     =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/fdre_cosim" "Q") 0) gIdx implToGold
    | ["coreUserSide",
      "satpAsid"]    =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/VexRiscvAxi4" "MmuPlugin_satp_asid") b) gIdx
          implToGold
    | ["coreUserSide",
      "privilege"]   =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/VexRiscvAxi4" "CsrPlugin_privilege") b) gIdx
          implToGold
    | ["coreUserSide",
      "defaultUser"] => implToGold ← bindSi (← lookupSi "default_user" b) gIdx implToGold
    | ["coreUserSide",
      "defaultMm"]   => implToGold ← bindSi (← lookupSi "default_mm" 0) gIdx implToGold
    -- ResetStatus & DebugResetSync
    | ["trimmingReset"] =>
      implToGold ← bindSi (← lookupSi "trimming_reset" (14 + b)) gIdx implToGold
    | ["debugResetOut"] =>
      implToGold ← bindSi (← lookupSi (← cutOut "u/VexRiscvAxi4" "debug_resetOut") 0) gIdx
        implToGold
    -- IdleSleep monitors
    | ["idleMon",
      "wfiActive"]        =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/VexRiscvAxi4" "CsrPlugin_inWfi") 0) gIdx
          implToGold
    | ["idleMon", "ibusR",
      "arValid"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/VexRiscvAxi4" "iBusAxi_ar_valid") 0) gIdx
          implToGold
    | ["idleMon", "ibusR",
      "rValid"]  => implToGold ← bindSi (← lookupSi "ibus_axi_rvalid" 0) gIdx implToGold
    | ["idleMon", "ibusR",
      "rReady"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/VexRiscvAxi4" "iBusAxi_r_ready") 0) gIdx
          implToGold
    | ["idleMon", "ibusR",
      "rLast"]   => implToGold ← bindSi (← lookupSi "ibus_axi_rlast" 0) gIdx implToGold
    | ["idleMon", "dbusR",
      "arValid"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_crossbar" "m_axi_arvalid") 2) gIdx
          implToGold
    | ["idleMon", "dbusR",
      "rValid"]  => implToGold ← bindSi (← lookupSi "dbus_axi_rvalid" 0) gIdx implToGold
    | ["idleMon", "dbusR",
      "rReady"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_crossbar" "m_axi_rready") 2) gIdx
          implToGold
    | ["idleMon", "dbusR",
      "rLast"]   => implToGold ← bindSi (← lookupSi "dbus_axi_rlast" 0) gIdx implToGold
    | ["idleMon", "dbusW",
      "awValid"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_crossbar" "m_axi_awvalid") 2) gIdx
          implToGold
    | ["idleMon", "dbusW",
      "wValid"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_crossbar" "m_axi_wvalid") 2) gIdx
          implToGold
    | ["idleMon", "dbusW",
      "bValid"]  => implToGold ← bindSi (← lookupSi "dbus_axi_bvalid" 0) gIdx implToGold
    | ["idleMon", "dbusW",
      "bReady"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_crossbar" "m_axi_bready") 2) gIdx
          implToGold
    | ["idleMon", "pbusR",
      "arValid"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter" "m_axil_arvalid") 0) gIdx
          implToGold
    | ["idleMon", "pbusR",
      "rValid"]  => implToGold ← bindSi (← lookupSi "p_axi_rvalid" 0) gIdx implToGold
    | ["idleMon", "pbusR",
      "rReady"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter" "m_axil_rready") 0) gIdx
          implToGold
    | ["idleMon", "pbusW",
      "awValid"] =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter" "m_axil_awvalid") 0) gIdx
          implToGold
    | ["idleMon", "pbusW",
      "wValid"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter" "m_axil_wvalid") 0) gIdx
          implToGold
    | ["idleMon", "pbusW",
      "bValid"]  => implToGold ← bindSi (← lookupSi "p_axi_bvalid" 0) gIdx implToGold
    | ["idleMon", "pbusW",
      "bReady"]  =>
        implToGold ← bindSi (← lookupSi (← cutOut "u/axi_axil_adapter" "m_axil_bready") 0) gIdx
          implToGold
    | other => .error s!"unmapped Gold PI leaf path: {other} bit {b}"

  .ok implToGold

def buildCsrPoAlignment (el : CsrSiliconElab) :
    Except String (Array (Option Nat) × Array Nat) := do
  let mut siPoIdx : Std.HashMap (String × Nat) Nat := {}
  for i in [0:el.poBitKeysMsb.size] do
    siPoIdx := siPoIdx.insert el.poBitKeysMsb[i]! i

  let lookupSi (port : String) (b : Nat) : Except String Nat :=
    match siPoIdx.get? (port, b) with
    | some idx => .ok idx
    | none => .error s!"silicon output bit `({port}, {b})` not found"

  let cutIn (inst pin : String) : Except String String := findCutPort el.cutPorts inst pin .output

  let goldPos := flattenLeafBitPathsArr CsrSubsysOut.qtype
  let mut goldToImpl : Array (Option Nat) := Array.mkEmpty goldPos.size
  let mut allPoIdxs : Array Nat := Array.mkEmpty goldPos.size

  for j in [0:goldPos.size] do
    let (path, b) := goldPos[j]!
    let siIdx : Nat ← match path with
      | ["csrRsp", "awReady"] => lookupSi (← cutIn "u/axi_axil_adapter_1" "m_axil_awready") 0
      | ["csrRsp", "wReady"]  => lookupSi (← cutIn "u/axi_axil_adapter_1" "m_axil_wready") 0
      | ["csrRsp", "bValid"]  => lookupSi (← cutIn "u/axi_axil_adapter_1" "m_axil_bvalid") 0
      | ["csrRsp", "bResp"]   => lookupSi (← cutIn "u/axi_axil_adapter_1" "m_axil_bresp") b
      | ["csrRsp", "arReady"] => lookupSi (← cutIn "u/axi_axil_adapter_1" "m_axil_arready") 0
      | ["csrRsp", "rValid"]  => lookupSi (← cutIn "u/axi_axil_adapter_1" "m_axil_rvalid") 0
      | ["csrRsp", "rResp"]   => lookupSi (← cutIn "u/axi_axil_adapter_1" "m_axil_rresp") b
      | ["csrRsp", "rData"]   => lookupSi (← cutIn "u/axi_axil_adapter_1" "m_axil_rdata") b
      | ["extIrq23_0"]        => lookupSi (← cutIn "u/VexRiscvAxi4" "externalInterruptArray") b
      | ["extIrq30"]          => lookupSi (← cutIn "u/VexRiscvAxi4" "externalInterruptArray") 30
      | ["vexReset"]          => lookupSi (← cutIn "u/VexRiscvAxi4" "reset") 0
      | ["coreuserVex"]       => lookupSi "coreuser_vex" b
      | ["vexMm"]             => lookupSi "vex_mm" 0
      | ["sleepReq"]          => lookupSi "sleep_req" 0
      | ["mboxWReady"]        => lookupSi "mbox_w_ready" 0
      | ["mboxRValid"]        => lookupSi "mbox_r_valid" 0
      | ["mboxRDone"]         => lookupSi "mbox_r_done" 0
      | ["mboxRAbort"]        => lookupSi "mbox_r_abort" 0
      | ["coreuserProtectCe"] => lookupSi (← cutIn "u/fdre_cosim" "CE") 0
      | other => .error s!"unmapped Gold PO leaf path: {other} bit {b}"
    goldToImpl := goldToImpl.push (some siIdx)
    allPoIdxs := allPoIdxs.push j

  .ok (goldToImpl, allPoIdxs)

def remapImplAigerToGoldIo (gImplRaw : AigerSeq) (goldI goldO : Nat)
    (implPiToGoldPi : Array (Option Nat)) (goldPoToImplPo : Array (Option Nat))
    (piNames : Array (String × Nat)) (numTicks : Nat) : Except String AigerSeq := do
  let nI := gImplRaw.I
  let nL := gImplRaw.L
  if implPiToGoldPi.size != nI then
    .error s!"remapImplAigerToGoldIo: implPiToGoldPi.size={implPiToGoldPi.size} != gImplRaw.I={nI}"
  if goldPoToImplPo.size != goldO then
    .error s!"remapImplAigerToGoldIo: goldPoToImplPo.size={goldPoToImplPo.size} != goldO={goldO}"

  let mut roots : Array UInt32 := Array.mkEmpty (nL + goldO)
  for l in gImplRaw.latchNext do roots := roots.push l
  for optPo in goldPoToImplPo do
    if let some poIdx := optPo then
      roots := roots.push (gImplRaw.outs.getD poIdx 0)

  let mut visited : Std.HashSet Nat := {}
  let mut andOrder : Array Nat := #[]
  let mut stack : Array (Nat × Bool) := Array.mkEmpty (roots.size * 2)
  for lit in roots do
    let v := (lit >>> 1).toNat
    if v != 0 then stack := stack.push (v, false)
  while !stack.isEmpty do
    let (v, expanded) := stack.back!
    stack := stack.pop
    if v == 0 then continue
    if expanded then
      if v > nI + nL then andOrder := andOrder.push (v - (nI + nL + 1))
    else
      if visited.contains v then continue
      visited := visited.insert v
      if v ≤ nI then
        let piIdx := v - 1
        if implPiToGoldPi[piIdx]!.isNone then
          let nm := if piIdx < numTicks then s!"tick#{piIdx}"
                    else s!"{piNames.getD (piIdx - numTicks) ("?", 0)}"
          .error s!"active silicon COI touches unmapped PI #{piIdx} ({nm})"
      else if v > nI + nL then
        let aIdx := v - (nI + nL + 1)
        let (aLit, bLit) := gImplRaw.ands.getD aIdx (0, 0)
        stack := stack.push (v, true)
        let vb := (bLit >>> 1).toNat
        let va := (aLit >>> 1).toNat
        if vb != 0 && !visited.contains vb then stack := stack.push (vb, false)
        if va != 0 && !visited.contains va then stack := stack.push (va, false)

  let mut varLit : Std.HashMap Nat Nat := {}
  varLit := varLit.insert 0 0
  for p in [0:nI] do
    if let some gp := implPiToGoldPi[p]! then
      varLit := varLit.insert (p + 1) (2 * (gp + 1))
  for u in [0:nL] do
    varLit := varLit.insert (nI + 1 + u) (2 * (goldI + 1 + u))

  let evalLit (mp : Std.HashMap Nat Nat) (oldLit : UInt32) : Nat :=
    let v := (oldLit >>> 1).toNat
    let base := mp.getD v 0
    if (oldLit &&& 1) == 1 then base ^^^ 1 else base

  let mut newAnds : Array (UInt32 × UInt32) := Array.mkEmpty andOrder.size
  let mut strash : Std.HashMap (UInt32 × UInt32) Nat := {}
  for aIdx in andOrder do
    let oldV := nI + nL + 1 + aIdx
    let (aOld, bOld) := gImplRaw.ands.getD aIdx (0, 0)
    let la := evalLit varLit aOld
    let lb := evalLit varLit bOld
    let mut resLit : Nat := 0
    if la == 0 || lb == 0 || la == (lb ^^^ 1) then resLit := 0
    else if la == 1 then resLit := lb
    else if lb == 1 || la == lb then resLit := la
    else
      let lo := if la ≤ lb then la else lb
      let hi := if la ≤ lb then lb else la
      let key : UInt32 × UInt32 := (UInt32.ofNat lo, UInt32.ofNat hi)
      match strash.get? key with
      | some hit => resLit := hit
      | none =>
        let lhsVar := goldI + nL + 1 + newAnds.size
        let freshLit := 2 * lhsVar
        newAnds := newAnds.push key
        strash := strash.insert key freshLit
        resLit := freshLit
    varLit := varLit.insert oldV resLit

  let newLatchNext := gImplRaw.latchNext.map fun l => UInt32.ofNat (evalLit varLit l)
  let newOuts := goldPoToImplPo.map fun optPo =>
    match optPo with
    | some poIdx => UInt32.ofNat (evalLit varLit (gImplRaw.outs.getD poIdx 0))
    | none => (0 : UInt32)

  .ok {
    I := goldI, L := nL, O := goldO, A := newAnds.size
    latchNext := newLatchNext, latchReset := Array.replicate nL .undef
    outs := newOuts, ands := newAnds
  }

/-! ## 6. 16-Way Parallel Native CEC Driver (`4,424` FF + `81` POs + `4` Mutants) -/

def selectImplLatchesByGoldPred (rm : RMap) (pred : List String → Bool) :
    Except String (Array Nat) := do
  let goldIdxs := selectPathBitIndices CsrSubsysState pred
  goldLatchesToImplLatches rm 4424 goldIdxs

def isIrqGroup (lo hi : Nat) (p : List String) : Bool :=
  match p with
  | "irqBanks" :: kStr :: _ =>
    match kStr.toNat? with
    | some k => lo ≤ k && k ≤ hi
    | none => false
  | _ => false

def runCsrSubsysCec (maxJobs : Nat := 16) : IO UInt32 := do
  let tAll0 ← IO.monoMsNow
  IO.println "=== Clean V2 Closed-Loop 4,424-FF CSR Subsystem Parallel Native CEC ==="

  let pinPath ← if ← System.FilePath.pathExists "PIN.json"
    then pure "PIN.json" else pure "../lean_proof_q/PIN.json"
  let tLoad0 ← IO.monoMsNow
  let ctx ← loadSiliconDesignCtx netlistPath canonWrapPath vsyncWrapPath flopTablePath pinPath
  let tLoad1 ← IO.monoMsNow
  let el ← elabCramAxiCsr4424 ctx
  IO.println (
    s!"[ELAB] Silicon cram_axi CSR subsystem: flops={el.nlTicks.flops.size} " ++
      s!"domains={el.domains.size} ({repr el.tickDomainLabels.toList}) " ++
      s!"load={tLoad1 - tLoad0}ms elab={el.elabMs}ms")

  let tComp0 ← IO.monoMsNow
  let some gGold := fastCompileQSeqToAigSeq qCsrSubsys
    | throw <| IO.userError "fastCompileQSeqToAigSeq qCsrSubsys failed!"
  let tComp1 ← IO.monoMsNow
  let some gImplRaw := fastElabToAigerSeq el.nlTicks
    | throw <| IO.userError "fastElabToAigerSeq nlTicks failed!"
  let tImpl1 ← IO.monoMsNow
  IO.println (
    s!"[AIG]  Gold qCsrSubsys: I={gGold.I} L={gGold.L} O={gGold.O} A={gGold.A} " ++
      s!"({tComp1 - tComp0}ms)")
  IO.println (
    s!"[AIG]  Silicon nlTicks:   I={gImplRaw.I} L={gImplRaw.L} O={gImplRaw.O} A={gImplRaw.A} " ++
      s!"({tImpl1 - tComp1}ms)")

  let implPiToGoldPi ← IO.ofExcept (buildCsrPiAlignment el)
  let (goldPoToImplPo, allPoIdxs) ← IO.ofExcept (buildCsrPoAlignment el)
  let gImpl ← IO.ofExcept (remapImplAigerToGoldIo gImplRaw gGold.I gGold.O implPiToGoldPi
    goldPoToImplPo el.piBitKeysMsb el.domains.size)
  let (_perm, rm) ← IO.ofExcept (buildCsr4424RMap el.report)
  let (bijCount, invCount) ← IO.ofExcept (verifyBijectivePermRMap rm 4424 false)
  IO.println (
    s!"[RMAP] checkBijectivePermRMap(4424)={checkBijectivePermRMap rm 4424} " ++
      s!"(verified={bijCount}, inv={invCount}) | gImplRemap A={gImpl.A} | " ++
      s!"connectedPos={allPoIdxs.size}")

  -- Partition ALL 4,424 FFs into 12 strictly disjoint latch shards + 1 PO shard
  let lBridge    ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p => p.take 1 == ["bridge"])
  let lSysCtrl   ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p =>
    p.take 1 == ["csrWtest"] || p.take 1 == ["resetStatus"] ||
    p.take 1 == ["debugResetSync"] || p.take 1 == ["idleSleep"])
  let lWtestOnly ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p => p.take 1 == ["csrWtest"])
  let lIdleOnly  ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p => p.take 1 == ["idleSleep"])
  let lTimers    ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p =>
    p.take 1 == ["cramsocTimer"] || p.take 1 == ["d11cTime"])
  let lCoreUser  ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p => p.take 1 == ["coreUser"])
  let lMailbox   ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p => p.take 1 == ["mailbox"])
  let lTtSrAclk  ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p =>
    p.take 2 == ["ticktimerSusres", "aclk"])
  let lTtSrAon   ← IO.ofExcept (selectImplLatchesByGoldPred rm fun p =>
    p.take 2 == ["ticktimerSusres", "aon"])
  let lIrq0_3    ← IO.ofExcept (selectImplLatchesByGoldPred rm (isIrqGroup 0 3))
  let lIrq4_7    ← IO.ofExcept (selectImplLatchesByGoldPred rm (isIrqGroup 4 7))
  let lIrq8_11   ← IO.ofExcept (selectImplLatchesByGoldPred rm (isIrqGroup 8 11))
  let lIrq12_15  ← IO.ofExcept (selectImplLatchesByGoldPred rm (isIrqGroup 12 15))
  let lIrq16_19  ← IO.ofExcept (selectImplLatchesByGoldPred rm (isIrqGroup 16 19))

  let posShards : Array CecShardSpec :=
    #[ { name := "v2_csr_bridge",        latchIdxs := lBridge,   notes := "21 FF CsrBridge" }
     , { name := "v2_sysctrl",           latchIdxs := lSysCtrl,
         notes := "143 FF csrWtest + resetStatus + debugResetSync + idleSleep" }
     , { name := "v2_timers",            latchIdxs := lTimers,
         notes := "265 FF cramsocTimer (168) + d11cTime (97)" }
     , { name := "v2_coreuser",          latchIdxs := lCoreUser,
         notes := "219 FF coreUser + readBank" }
     , { name := "v2_mailbox",           latchIdxs := lMailbox,
         notes := "250 FF mailbox + mbClient + SyncFIFOs + readBanks" }
     , { name := "v2_ticktimer_sr_aclk", latchIdxs := lTtSrAclk,
         notes := "238 FF ticktimer + susres aclk CSR + readBanks" }
     , { name := "v2_ticktimer_sr_aon",  latchIdxs := lTtSrAon,
         notes := "688 FF ticktimer + susres aon + 588-FF Cdc MultiRegs" }
     , { name := "v2_irq_banks_0_3",     latchIdxs := lIrq0_3,
         notes := "520 FF irqarray0..3 + readBanks" }
     , { name := "v2_irq_banks_4_7",     latchIdxs := lIrq4_7,
         notes := "520 FF irqarray4..7 + readBanks" }
     , { name := "v2_irq_banks_8_11",    latchIdxs := lIrq8_11,
         notes := "520 FF irqarray8..11 + readBanks" }
     , { name := "v2_irq_banks_12_15",   latchIdxs := lIrq12_15,
         notes := "520 FF irqarray12..15 + readBanks" }
     , { name := "v2_irq_banks_16_19",   latchIdxs := lIrq16_19,
         notes := "520 FF irqarray16..19 + readBanks" }
     , { name := "v2_csr_boundary_pos",  poIdxs := allPoIdxs,
         notes := "81 POs: csrRsp + extIrq + vexReset + coreuser + sleepReq + mbox" } ]

  let mut seenL : Std.HashSet Nat := {}
  for s in posShards do
    for u in s.latchIdxs do
      if seenL.contains u then
        throw <| IO.userError s!"duplicate latch {u} in shard `{s.name}`"
      seenL := seenL.insert u
  if seenL.size != 4424 then
    throw <| IO.userError s!"positive shards cover {seenL.size}/4424 latches (must be 4424!)"
  IO.println (
    s!"[PLAN] Verified strict disjoint coverage: {seenL.size}/4424 FFs across 12 latch shards " ++
      s!"+ {allPoIdxs.size} POs.")

  let opts : ParallelCecOpts :=
    { maxJobs := maxJobs, requireBijectiveRMap := true, verbose := true }

  IO.println s!"\n=== Running {posShards.size} Positive Shards (maxJobs={maxJobs}) ==="
  let posSum ← runCecShardsParallel opts gGold gImpl rm posShards

  IO.println "\n=== Running 4 Cross-Peripheral Wiring Mutants (expected rc=10 COUNTEREXAMPLE) ==="
  let mutSpecs
    : Array (String × QSeqModule CsrSubsysIn.qtype CsrSubsysState CsrSubsysOut.qtype × Array Nat ×
      Array Nat × String) :=
    #[ ("mut1_bridge_to_wtest",        qMutBridgeToWtest,        lWtestOnly, #[],
      "invert csrBus.wValid -> checked on csrWtest")
     , ("mut2_readbank_to_bridge",     qMutReadBankToBridge,     #[],        allPoIdxs,
       "flip csrWtest.readBank[0] -> checked on csrRsp.rData PO")
     , ("mut3_irq_to_idle_sleep",      qMutIrqToIdleSleep,       lIdleOnly,  allPoIdxs,
       "flip irqBanks[0].aon.pending[0] -> checked on idleSleep + extIrq23_0")
     , ("mut4_susres_cdc_to_ticktimer", qMutSusresCdcToTicktimer, lTtSrAon,  #[],
       "invert pauseSync.stage1 -> checked on ticktimerSusres.aon") ]

  let mut mutResults : Array ShardCecResult := #[]
  let mut mutWallMs : Nat := 0
  let mut mutMaxRss : Nat := 0
  let mut mutPassed : Nat := 0
  let mut mutFailed : Nat := 0
  for (mName, mMod, mLatches, mPos, mNotes) in mutSpecs do
    let some gMut := fastCompileQSeqToAigSeq mMod
      | throw <| IO.userError s!"fastCompileQSeqToAigSeq failed on mutant `{mName}`"
    let s ← runCecShardsParallel opts gMut gImpl rm
      #[{ name := mName, latchIdxs := mLatches, poIdxs := mPos, expectedRc := 10, notes := mNotes }]
    mutResults := mutResults ++ s.shards
    mutWallMs := mutWallMs + s.totalWallMs
    mutMaxRss := max mutMaxRss s.maxRssKib
    mutPassed := mutPassed + s.passedShards
    mutFailed := mutFailed + s.failedShards

  let tAll1 ← IO.monoMsNow
  let allPassed := posSum.allPassed && mutFailed == 0
  let totalWallMs := tAll1 - tAll0

  let summaryJson := Json.mkObj
    [ ("unit", Json.str "csr_subsys_4424")
    , ("all_passed", Json.bool allPassed)
    , ("flops_verified", Json.num 4424)
    , ("connected_pos_verified", Json.num allPoIdxs.size)
    , ("bijective_rmap_checked", Json.bool true)
    , ("clock_domains", Json.num el.domains.size)
    , ("positive_shards_passed", Json.num posSum.passedShards)
    , ("positive_shards_total", Json.num posSum.totalShards)
    , ("mutant_shards_passed", Json.num mutPassed)
    , ("mutant_shards_total", Json.num mutResults.size)
    , ("max_jobs", Json.num maxJobs)
    , ("total_wall_ms", Json.num totalWallMs)
    , ("positive_cec_wall_ms", Json.num posSum.totalWallMs)
    , ("mutant_cec_wall_ms", Json.num mutWallMs)
    , ("max_rss_kib", Json.num (Nat.max posSum.maxRssKib mutMaxRss))
    , ("positive_shards", Json.arr (posSum.shards.map shardResultToJson))
    , ("mutant_shards", Json.arr (mutResults.map shardResultToJson)) ]
  let fp := System.FilePath.mk summaryJsonPath
  if let some parent := fp.parent then IO.FS.createDirAll parent
  IO.FS.writeFile fp (summaryJson.pretty 2 ++ "\n")

  IO.println
    s!"\n=== CLEAN V2 CSR SUBSYSTEM CEC VERDICT: {if allPassed then "PASS" else "FAIL"} ==="
  IO.println (
    s!"  FFs: {seenL.size}/4424 | Connected POs: {allPoIdxs.size} | Positive: " ++
      s!"{posSum.passedShards}/{posSum.totalShards} | Mutants: {mutPassed}/{mutResults.size} " ++
      s!"| Total wall: {totalWallMs}ms (posCEC={posSum.totalWallMs}ms, mutCEC={mutWallMs}ms)")
  IO.println s!"  Summary JSON: {summaryJsonPath}"
  return if allPassed then 0 else 1

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CsrSubsysCec

def main : IO UInt32 := LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CsrSubsysCec.runCsrSubsysCec 16

end
