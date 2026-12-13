/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ChipTraceSpec
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Bao1x Hardware Timing Observations, Public Microarchitectural State & Unit Data-Independence
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtHwObsBase`)

100% Kraken-free (`0` `Kraken.*` imports, `0` `import all`, `<= std3`, `0` `sorry`, `0` warnings)
physical/microarchitectural side-channel observation model and per-unit live RTL data-independence
lemmas for Baochip-1x (`Core.stepCpuAclk`, `qBaochip1xSiliconWrap`, and CEC-verified silicon
netlists `(siliconStep, rmap, invBit)`):

1. **Physical Hardware Timing & Address Observations (`CoreTimingObs`, `ChipTimingObs`):**
   - `CoreTimingObs`: Port-E1 IBus command (`valid`, `addr`, `size`), Port-E2 DBus AXI4
     address/control pins (valid-gated `aw.{addr,len,size}`, `w.{strb,last}`, `ar.{addr,len,size}`,
     `rReady`, `bReady` — explicitly excluding `w.data`!), and architectural WriteBack retirement
     (`wbFire`, `wbPc`).
   - `ChipTimingObs`: Port-E1 IBus command (`valid`, `addr`) + Port-E2 M2 AXI4 address/control
     pins (explicitly excluding `m2W.payload.data`!), with exact silicon-pin factorization
     `chipTimingObsOfSiliconOut_projSiliconOut` and bit-for-bit silicon trace equality
     `siliconChipTimingTrace_eq_quartz` / `siliconChipTimingTrace_of_cert`.
2. **Public Microarchitectural Equivalence (`CorePubStateEq`, `VexPubStateEq`, `ChipPubStateEq`):**
   Cleanly partitions the `4,625` FF of `VexCore` + `16` cache SRAMs + `Bao1xBusEnvState` into
   public control/address/tag/PC state vs. secret architectural registers, `dcacheData` SRAMs,
   `extMem`, `MulDiv` datapath, `AesZkn` datapath, and AXI write/read data payloads, with
   `corePubStateEq_of_cleanEntry`.
3. **Live RTL Per-Unit Data-Independence Lemmas:**
   Standalone data-independence theorems directly on live `DbusAxi`, `DataCache`, `MulDiv`,
   `RegFile`, `StageRegs`, `AluBranchShift`, `CsrTrap`, `Mmu`, `SyncRamStep`, and
   `Bao1xBusEnvState.step`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz Elab Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc AxiTypes AxiFabric CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify QuartzSimp SramModel CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants Rv32IsaSpec CoreInv CoreBridge
  CoreInvConcrete Baochip1xChipRams18

public section

/-! ## 1. Physical Hardware Timing & Address Observations (100% Kraken-Free) -/

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- Single-cycle physical timing & address observation at the `VexRiscvAxi4` core boundary:
Port-E1 IBus fetch command, Port-E2 DBus AXI4 address/control channels (valid-gated, explicitly
excluding `dbusW.payload.data`!), and architectural WriteBack retirement timing & PC. -/
structure CoreTimingObs where
  ibusCmdValid : BitVec 1
  ibusCmdAddr  : BitVec 32
  ibusCmdSize  : BitVec 3
  dbusAwValid  : BitVec 1
  dbusAwAddr   : BitVec 32
  dbusAwLen    : BitVec 8
  dbusAwSize   : BitVec 3
  dbusWValid   : BitVec 1
  dbusWStrb    : BitVec 4
  dbusWLast    : BitVec 1
  dbusArValid  : BitVec 1
  dbusArAddr   : BitVec 32
  dbusArLen    : BitVec 8
  dbusArSize   : BitVec 3
  dbusRReady   : BitVec 1
  dbusBReady   : BitVec 1
  wbFire       : BitVec 1
  wbPc         : BitVec 32
  deriving DecidableEq, Repr

/-- Extract `CoreTimingObs` from start-of-cycle `CpuAclkState` and `VexCoreOut`.
AXI4 DBus address/strobe/size/len/last fields are gated by their respective channel `valid` bit
(matching AXI4 protocol semantics and excluding idle unlatched payload wires and `w.data`). -/
@[expose]
def coreTimingObsOfCoreOut (st : CpuAclkState.interp) (out : VexCoreOut.interp) : CoreTimingObs :=
  let awV := qget(out.dbusAxi.axiAw.valid)
  let wV  := qget(out.dbusAxi.axiW.valid)
  let arV := qget(out.dbusAxi.axiAr.valid)
  { ibusCmdValid := qget(out.ibusCmd.cmdValid)
  , ibusCmdAddr  := qget(out.ibusCmd.cmdAddr)
  , ibusCmdSize  := qget(out.ibusCmd.cmdSize)
  , dbusAwValid  := awV
  , dbusAwAddr   := if awV == 1#1 then qget(out.dbusAxi.axiAw.addr) else 0#32
  , dbusAwLen    := if awV == 1#1 then qget(out.dbusAxi.axiAw.len) else 0#8
  , dbusAwSize   := if awV == 1#1 then qget(out.dbusAxi.axiAw.size) else 0#3
  , dbusWValid   := wV
  , dbusWStrb    := if wV == 1#1 then qget(out.dbusAxi.axiW.payload.strb) else 0#4
  , dbusWLast    := if wV == 1#1 then qget(out.dbusAxi.axiW.payload.last) else 0#1
  , dbusArValid  := arV
  , dbusArAddr   := if arV == 1#1 then qget(out.dbusAxi.axiAr.addr) else 0#32
  , dbusArLen    := if arV == 1#1 then qget(out.dbusAxi.axiAr.len) else 0#8
  , dbusArSize   := if arV == 1#1 then qget(out.dbusAxi.axiAr.size) else 0#3
  , dbusRReady   := qget(out.dbusAxi.axiRReady)
  , dbusBReady   := qget(out.dbusAxi.axiBReady)
  , wbFire       := qget((coreWbCommit st) .fire)
  , wbPc         := qget(st.stages.wb.pc) }

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- Single-cycle physical timing & address observation at the taped-out whole-chip Baochip-1x
external pins (`Baochip1xOut` / `SiliconOut : BitVec 2319`): Port-E1 IBus command + Port-E2 M2
AXI4 address/control pins (valid-gated, explicitly excluding `m2W.payload.data`!). -/
structure ChipTimingObs where
  ibusCmdValid : BitVec 1
  ibusCmdAddr  : BitVec 32
  m2AwValid    : BitVec 1
  m2AwAddr     : BitVec 32
  m2AwLen      : BitVec 8
  m2AwSize     : BitVec 3
  m2WValid     : BitVec 1
  m2WStrb      : BitVec 4
  m2WLast      : BitVec 1
  m2ArValid    : BitVec 1
  m2ArAddr     : BitVec 32
  m2ArLen      : BitVec 8
  m2ArSize     : BitVec 3
  m2Rready     : BitVec 1
  m2Bready     : BitVec 1
  deriving DecidableEq, Repr

/-- Extract `ChipTimingObs` from whole-chip Quartz output `Baochip1xOut`. -/
@[expose] def chipTimingObsOfChipOut (out : Baochip1xOut.interp) : ChipTimingObs :=
  let awV := qget(out.m2Aw.valid)
  let wV  := qget(out.m2W.valid)
  let arV := qget(out.m2Ar.valid)
  { ibusCmdValid := qget(out.ibusCmd.cmdValid)
  , ibusCmdAddr  := qget(out.ibusCmd.cmdAddr)
  , m2AwValid    := awV
  , m2AwAddr     := if awV == 1#1 then qget(out.m2Aw.payload.addr) else 0#32
  , m2AwLen      := if awV == 1#1 then qget(out.m2Aw.payload.len) else 0#8
  , m2AwSize     := if awV == 1#1 then qget(out.m2Aw.payload.size) else 0#3
  , m2WValid     := wV
  , m2WStrb      := if wV == 1#1 then qget(out.m2W.payload.strb) else 0#4
  , m2WLast      := if wV == 1#1 then qget(out.m2W.payload.last) else 0#1
  , m2ArValid    := arV
  , m2ArAddr     := if arV == 1#1 then qget(out.m2Ar.payload.addr) else 0#32
  , m2ArLen      := if arV == 1#1 then qget(out.m2Ar.payload.len) else 0#8
  , m2ArSize     := if arV == 1#1 then qget(out.m2Ar.payload.size) else 0#3
  , m2Rready     := qget(out.m2Rready)
  , m2Bready     := qget(out.m2Bready) }

/-- Extract `ChipTimingObs` directly from the packed `2,319`-bit connected silicon primary output
`SiliconOut`. -/
@[expose] def chipTimingObsOfSiliconOut (out2319 : BitVec 2319) : ChipTimingObs :=
  let _s  := SiliconOut.unpack out2319
  let awV := qget(_s.m2Aw.valid)
  let wV  := qget(_s.m2W.valid)
  let arV := qget(_s.m2Ar.valid)
  { ibusCmdValid := qget(_s.ibusValid)
  , ibusCmdAddr  := qget(_s.ibusAddr)
  , m2AwValid    := awV
  , m2AwAddr     := if awV == 1#1 then qget(_s.m2Aw.addr) else 0#32
  , m2AwLen      := if awV == 1#1 then qget(_s.m2Aw.len) else 0#8
  , m2AwSize     := if awV == 1#1 then qget(_s.m2Aw.size) else 0#3
  , m2WValid     := wV
  , m2WStrb      := if wV == 1#1 then qget(_s.m2W.payload.strb) else 0#4
  , m2WLast      := if wV == 1#1 then qget(_s.m2W.payload.last) else 0#1
  , m2ArValid    := arV
  , m2ArAddr     := if arV == 1#1 then qget(_s.m2Ar.addr) else 0#32
  , m2ArLen      := if arV == 1#1 then qget(_s.m2Ar.len) else 0#8
  , m2ArSize     := if arV == 1#1 then qget(_s.m2Ar.size) else 0#3
  , m2Rready     := qget(_s.m2Rready)
  , m2Bready     := qget(_s.m2Bready) }

/-- Exact silicon-pin projection: `ChipTimingObs` factors 100% through `projSiliconOut`. -/
theorem chipTimingObsOfSiliconOut_projSiliconOut (out : Baochip1xOut.interp) :
    chipTimingObsOfSiliconOut (projSiliconOut out) = chipTimingObsOfChipOut out := by
  unfold chipTimingObsOfSiliconOut projSiliconOut
  rw [QType.unpack_pack]
  rfl

/-- Cycle-by-cycle `CoreTimingObs` trace over cycles `0 .. k - 1`. -/
@[expose]
def coreTimingTrace (stTrace : Nat → CpuAclkState.interp) (outTrace : Nat → VexCoreOut.interp)
    (k : Nat) : List CoreTimingObs :=
  (List.range k).map fun t => coreTimingObsOfCoreOut (stTrace t) (outTrace t)

/-- Cycle-by-cycle `ChipTimingObs` trace of closed-loop `qBaochip1xSiliconWrap`
over `0 .. k - 1`. -/
@[expose] def quartzChipTimingTrace (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat) :
    List ChipTimingObs :=
  let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
  (List.range k).map fun t => chipTimingObsOfChipOut (qBaochip1xSiliconWrap.outAt q0 effIn t)

/-- Cycle-by-cycle `ChipTimingObs` trace of any closed-loop silicon netlist `siliconStep` over
`0 .. k - 1`. -/
@[expose] def siliconChipTimingTrace
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat) :
    List ChipTimingObs :=
  let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
  (List.range k).map fun t => chipTimingObsOfSiliconOut (siliconOutAt siliconStep a0 effIn t)

/-- **Bit-for-Bit Silicon ↔ Quartz Timing-Trace Equality (`siliconChipTimingTrace_eq_quartz`):**
Under `SiliconStepEquiv` alone (zero `AuditCaveats` / `Kraken` / artifact hashes), any
CEC-verified silicon netlist emits the exact same `List ChipTimingObs` bit-for-bit as
`qBaochip1xSiliconWrap`. -/
theorem siliconChipTimingTrace_eq_quartz
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    {q0 : Baochip1xState.interp} {a0 : BitVec Baochip1xState.size}
    (hInit : StatesRelated rmap invBit q0 a0) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t)) :
    siliconChipTimingTrace siliconStep a0 inputs ramTrace envTrace k =
      quartzChipTimingTrace q0 inputs ramTrace envTrace k := by
  have hOut := (siliconChipClosedRun_iff_quartz hStep hInit inputs ramTrace envTrace k hPins).2.2.1
  unfold siliconChipTimingTrace quartzChipTimingTrace
  apply List.map_congr_left
  intro t ht
  have hlt : t < k := List.mem_range.mp ht
  rw [← hOut t hlt, chipTimingObsOfSiliconOut_projSiliconOut]

/-- **Master-Certificate Silicon Timing-Trace Transfer (`siliconChipTimingTrace_of_cert`):**
Specializes `siliconChipTimingTrace_eq_quartz` to any `Baochip1xSiliconCorrectness` certificate. -/
theorem siliconChipTimingTrace_of_cert {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t)) :
    siliconChipTimingTrace siliconStep a0 inputs ramTrace envTrace k =
      quartzChipTimingTrace (unpackSiliconState hBij invBit a0)
        inputs ramTrace envTrace k :=
  siliconChipTimingTrace_eq_quartz (siliconStepEquiv_of_cert hCert)
    (statesRelated_unpackSiliconState hBij invBit a0)
    inputs ramTrace envTrace k hPins

/-! ## 2. Public Microarchitectural Equivalence Partition (`CorePubStateEq`) -/

/-- Public partition of `RegFileState` (`bootX0Clr`, `wbBuf.{valid, address}` — excludes
`regFile` 1,024 FF and `wbBuf.data` 32 FF). -/
@[expose] def RegFilePubEq (rf₁ rf₂ : RegFile.RegFileState.interp) : Prop :=
  let r₁ := RegFile.RegFileStateRec.ofQ rf₁
  let r₂ := RegFile.RegFileStateRec.ofQ rf₂
  r₁.bootX0Clr = r₂.bootX0Clr ∧
  r₁.wbBuf.valid = r₂.wbBuf.valid ∧
  r₁.wbBuf.address = r₂.wbBuf.address

/-- Public partition of `MulDivState` (**ONLY `div.divDone` and `div.counter`** — excludes
345 of 352 FF: `div.{rs1,rs2,divResult,needRevert,accumulator}`, `mulStage1`, `mulWb`). -/
@[expose] def MulDivPubEq (md₁ md₂ : MulDiv.MulDivState.qtype.interp) : Prop :=
  let d₁ := MulDiv.DivRegsState.ofQ md₁.1
  let d₂ := MulDiv.DivRegsState.ofQ md₂.1
  d₁.divDone = d₂.divDone ∧ d₁.counter = d₂.counter

/-- Public partition of `MmuState` (`itlb`, `dtlb`, `ptw.{state,portSortedOh,vpn1,vpn0,ptePpn1,
ptePpn0,rsp.valid}` — excludes `ptw.rsp.{error,redo,pte}` which unconditionally latches WB load
data!). -/
@[expose] def MmuPubEq (m₁ m₂ : Mmu.MmuState.qtype.interp) : Prop :=
  qget(m₁.itlb) = qget(m₂.itlb) ∧
  qget(m₁.dtlb) = qget(m₂.dtlb) ∧
  qget(m₁.ptw.state) = qget(m₂.ptw.state) ∧
  qget(m₁.ptw.portSortedOh) = qget(m₂.ptw.portSortedOh) ∧
  qget(m₁.ptw.vpn1) = qget(m₂.ptw.vpn1) ∧
  qget(m₁.ptw.vpn0) = qget(m₂.ptw.vpn0) ∧
  qget(m₁.ptw.ptePpn1) = qget(m₂.ptw.ptePpn1) ∧
  qget(m₁.ptw.ptePpn0) = qget(m₂.ptw.ptePpn0) ∧
  qget(m₁.ptw.rsp.valid) = qget(m₂.ptw.rsp.valid)

/-- Public partition of `PipeStagesState`:
- `ex`: `valid`, `pc`, `inst`, `isRvc`, `ctrl` (excludes `rs1`, `rs2`),
- `mem`: `valid`, `pc`, `inst`, `ctrl`, conditional `branchDo`/`branchCalcHi31`, and effective
  memory address `rfData` when `mem.valid = 1#1 ∧ mem.ctrl.wb.memEn = 1#1` (excludes `rs1`,
  `storeData`, `shiftRight`, and non-memory `rfData`),
- `wb`: `valid`, `pc`, `inst`, `ctrl`, and effective memory address `rfData` when
  `wb.valid = 1#1 ∧ wb.ctrl.memEn = 1#1` (excludes `storeData` and non-memory `rfData`),
- `ptwShare`: full `ptwShare`. -/
@[expose] def StageRegsPubEq (st₁ st₂ : StageRegs.PipeStagesState.interp) : Prop :=
  let s₁ := StageRegs.PipeStagesStateRec.ofQ st₁
  let s₂ := StageRegs.PipeStagesStateRec.ofQ st₂
  (s₁.ex.valid = s₂.ex.valid ∧ s₁.ex.pc = s₂.ex.pc ∧ s₁.ex.inst = s₂.ex.inst ∧
   s₁.ex.isRvc = s₂.ex.isRvc ∧ s₁.ex.ctrl = s₂.ex.ctrl) ∧
  (s₁.mem.valid = s₂.mem.valid ∧ s₁.mem.pc = s₂.mem.pc ∧ s₁.mem.inst = s₂.mem.inst ∧
   s₁.mem.ctrl = s₂.mem.ctrl ∧
   (s₁.mem.valid = 1#1 → s₁.mem.branchDo = s₂.mem.branchDo ∧
     (s₁.mem.branchDo = 1#1 → s₁.mem.branchCalcHi31 = s₂.mem.branchCalcHi31)) ∧
   (s₁.mem.valid = 1#1 → s₁.mem.ctrl.wb.memEn = 1#1 → s₁.mem.rfData = s₂.mem.rfData)) ∧
  (s₁.wb.valid = s₂.wb.valid ∧ s₁.wb.pc = s₂.wb.pc ∧ s₁.wb.inst = s₂.wb.inst ∧
   s₁.wb.ctrl = s₂.wb.ctrl ∧
   (s₁.wb.valid = 1#1 → s₁.wb.ctrl.memEn = 1#1 → s₁.wb.rfData = s₂.wb.rfData)) ∧
  s₁.ptwShare = s₂.ptwShare

/-- Public partition of `DCacheStageBRec` (excludes `ways : QVec (BitVec 32) 4` — 128 FF!). -/
@[expose] def DCacheStageBPubEq (b₁ b₂ : DataCache.DCacheStageBRec) : Prop :=
  b₁.req = b₂.req ∧ b₁.tagErrs = b₂.tagErrs ∧ b₁.collisions = b₂.collisions ∧
  b₁.unaligned = b₂.unaligned ∧ b₁.waysHits = b₂.waysHits ∧ b₁.mask = b₂.mask

/-- Public partition of `DCacheCtrlRec` (excludes `amoResultReg` — 32 FF!). -/
@[expose] def DCacheCtrlPubEq (c₁ c₂ : DataCache.DCacheCtrlRec) : Prop :=
  c₁.amoResultValid = c₂.amoResultValid ∧ c₁.flusherWaitDone = c₂.flusherWaitDone ∧
  c₁.flusherCounter = c₂.flusherCounter ∧ c₁.flusherStart = c₂.flusherStart ∧
  c₁.lrScReserved = c₂.lrScReserved ∧ c₁.memCmdSent = c₂.memCmdSent ∧
  c₁.loaderValid = c₂.loaderValid ∧ c₁.loaderCounter = c₂.loaderCounter ∧
  c₁.loaderWays = c₂.loaderWays ∧ c₁.loaderError = c₂.loaderError ∧
  c₁.loaderValidPrev = c₂.loaderValidPrev

/-- Public partition of `DataCacheState` (relative to pipeline stages):
- `ctrl`: all control/FSM/flusher/loader fields (excluding `amoResultReg`),
- `stageA`: full `stageA` whenever `mem.valid = 1#1 ∧ mem.ctrl.wb.memEn = 1#1`,
- `stageBMmu` & `DCacheStageBPubEq stageB`: whenever `(wb.valid = 1#1 ∧ wb.ctrl.memEn = 1#1)` or
  `ctrl.loaderValid = 1#1` (excluding `stageB.ways`!). -/
@[expose] def DataCachePubEq (st₁ _st₂ : StageRegs.PipeStagesState.interp)
    (dc₁ dc₂ : DataCache.DataCacheState.interp) : Prop :=
  let s₁ := StageRegs.PipeStagesStateRec.ofQ st₁
  let d₁ := DataCache.DataCacheStateRec.ofQ dc₁
  let d₂ := DataCache.DataCacheStateRec.ofQ dc₂
  DCacheCtrlPubEq d₁.ctrl d₂.ctrl ∧
  (s₁.mem.valid = 1#1 → s₁.mem.ctrl.wb.memEn = 1#1 → d₁.stageA = d₂.stageA) ∧
  ((s₁.wb.valid = 1#1 ∧ s₁.wb.ctrl.memEn = 1#1) ∨ d₁.ctrl.loaderValid = 1#1 →
    d₁.stageBMmu = d₂.stageBMmu) ∧
  (s₁.wb.valid = 1#1 → s₁.wb.ctrl.memEn = 1#1 → DCacheStageBPubEq d₁.stageB d₂.stageB)

/-- Public partition of `DbusCmdPayloadRec` (excludes `data : BitVec 32`!). -/
@[expose] def DbusCmdPayloadPubEq (p₁ p₂ : DbusAxi.DbusCmdPayloadRec) : Prop :=
  p₁.wr = p₂.wr ∧ p₁.address = p₂.address ∧ p₁.mask = p₂.mask ∧
  p₁.size = p₂.size ∧ p₁.last = p₂.last

/-- Public partition of `DbusAxiState` (excludes `m2s.payload.data`, `s2m.payload.data`,
`rsp.data`, and idle invalid stage payloads!). -/
@[expose] def DbusAxiPubEq (a₁ a₂ : DbusAxi.DbusAxiState.interp) : Prop :=
  let x₁ := DbusAxi.DbusAxiStateRec.ofQ a₁
  let x₂ := DbusAxi.DbusAxiStateRec.ofQ a₂
  x₁.m2s.valid = x₂.m2s.valid ∧
  (x₁.m2s.valid = 1#1 → DbusCmdPayloadPubEq x₁.m2s.payload x₂.m2s.payload) ∧
  x₁.s2m.valid = x₂.s2m.valid ∧
  (x₁.s2m.valid = 1#1 → DbusCmdPayloadPubEq x₁.s2m.payload x₂.s2m.payload) ∧
  x₁.pendingWrites = x₂.pendingWrites ∧ x₁.inBurst = x₂.inBurst ∧
  x₁.forkAddrEn = x₂.forkAddrEn ∧ x₁.forkDataEn = x₂.forkDataEn ∧
  x₁.rsp.valid = x₂.rsp.valid ∧ x₁.rsp.error = x₂.rsp.error

/-- Public partition of `Bao1xBusEnvState` (excludes `extMem` data bytes and `rData`!). -/
@[expose] def BusEnvPubEq (env₁ env₂ : Bao1xBusEnvState) : Prop :=
  env₁.codeMem = env₂.codeMem ∧
  env₁.burstActive = env₂.burstActive ∧
  (env₁.burstActive = true → env₁.burstAddr = env₂.burstAddr ∧ env₁.beatIdx = env₂.beatIdx) ∧
  env₁.awPending = env₂.awPending ∧
  (env₁.awPending = true → env₁.awAddr = env₂.awAddr ∧ env₁.awId = env₂.awId) ∧
  env₁.rValid = env₂.rValid ∧
  (env₁.rValid = 1#1 → env₁.rRem = env₂.rRem ∧ env₁.rAddr = env₂.rAddr ∧ env₁.rId = env₂.rId) ∧
  env₁.bValid = env₂.bValid ∧
  (env₁.bValid = 1#1 → env₁.bId = env₂.bId)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Public Hardware Microarchitectural Equivalence (`CorePubStateEq`):**
Two live `(CoreWithRams, Bao1xBusEnvState)` states agree on all public microarchitectural
control, PC, instruction, cache-tag, ICache-bank, and bus-FSM state while allowing ARBITRARILY
DIFFERENT secret registers, `dcacheData` SRAMs, `extMem` data bytes, `MulDiv`/`AesZkn` datapaths,
and AXI write/read data payloads. -/
structure CorePubStateEq (s₁ : CoreBridge.CoreWithRams) (env₁ : Bao1xBusEnvState)
    (s₂ : CoreBridge.CoreWithRams) (env₂ : Bao1xBusEnvState) : Prop where
  fetchEq       : cpuFetch s₁.1 = cpuFetch s₂.1
  decompEq      : cpuDecomp s₁.1 = cpuDecomp s₂.1
  stagesEq      : StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1)
  regFileEq     : RegFilePubEq (cpuRegFile s₁.1) (cpuRegFile s₂.1)
  mulDivEq      : MulDivPubEq (cpuMulDiv s₁.1) (cpuMulDiv s₂.1)
  csrTrapEq     : cpuCsrTrap s₁.1 = cpuCsrTrap s₂.1
  mmuEq         : MmuPubEq (cpuMmu s₁.1) (cpuMmu s₂.1)
  icacheEq      : cpuICache s₁.1 = cpuICache s₂.1
  dcacheEq      : DataCachePubEq (cpuStages s₁.1) (cpuStages s₂.1) (cpuDCache s₁.1) (cpuDCache s₂.1)
  dbusAxiEq     : DbusAxiPubEq (cpuDbusAxi s₁.1) (cpuDbusAxi s₂.1)
  icacheBanksEq : s₁.2.icacheBanks = s₂.2.icacheBanks
  icacheTagsEq  : s₁.2.icacheTags = s₂.2.icacheTags
  dcacheTagsEq  : s₁.2.dcacheTags = s₂.2.dcacheTags
  busEnvEq      : BusEnvPubEq env₁ env₂

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Public microarchitectural equivalence lifted to 3-clock-domain `Core.VexCoreState`. -/
structure VexPubStateEq (s₁ : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₁ : Bao1xBusEnvState)
    (s₂ : CoreInv.CoreWithRams Core.VexCoreState.interp)
    (env₂ : Bao1xBusEnvState) : Prop where
  corePub       : CorePubStateEq (qget(s₁.1 .cpuAclk), s₁.2) env₁ (qget(s₂.1 .cpuAclk), s₂.2) env₂
  debugAclkEq   : qget(s₁.1 .debugAclk) = qget(s₂.1 .debugAclk)
  jtagTckPosEq  : qget(s₁.1 .jtagTckPos) = qget(s₂.1 .jtagTckPos)
  jtagTckNegEq  : qget(s₁.1 .jtagTckNeg) = qget(s₂.1 .jtagTckNeg)

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Public microarchitectural equivalence lifted to whole-chip `Baochip1xState × ChipRams18`. -/
structure ChipPubStateEq (s₁ : Baochip1xState.interp × ChipRams18) (env₁ : Bao1xBusEnvState)
    (s₂ : Baochip1xState.interp × ChipRams18) (env₂ : Bao1xBusEnvState) : Prop where
  vexPub : VexPubStateEq (qget(s₁.1 .vexCore), s₁.2.cache) env₁
                         (qget(s₂.1 .vexCore), s₂.2.cache) env₂
  socEq  : qget(s₁.1 .soc) = qget(s₂.1 .soc)

/-- Deterministic RDW resolution agreement on the 12 public cache SRAM macros (`icacheBanks`,
`icacheTags`, `dcacheTags`): when both executions issue the identical command to an identical
public SRAM macro and hit `isRdwHazard`, both macros resolve `rdReg'` identically (trivially
satisfied by any deterministic physical SRAM macro). -/
@[expose] def PublicSramRdwAgree (s₁' s₂' : CacheRams16) (cmd : CacheRams16Cmd) : Prop :=
  (∀ w : Fin 4, isRdwHazard (cmd.icacheBanks w) →
    (s₁'.icacheBanks w).rdReg = (s₂'.icacheBanks w).rdReg) ∧
  (∀ w : Fin 4, isRdwHazard (cmd.icacheTags w) →
    (s₁'.icacheTags w).rdReg = (s₂'.icacheTags w).rdReg) ∧
  (∀ w : Fin 4, isRdwHazard (cmd.dcacheTags w) →
    (s₁'.dcacheTags w).rdReg = (s₂'.dcacheTags w).rdReg)

/-- Two `Ram1w1rsCmd` bundles are functionally identical for `SyncRamStep`:
matching `wr_en`, matching `(wr_mask, wr_addr, wr_data)` whenever `wr_en = 1#1`, matching `rd_en`,
and matching `rd_addr` whenever `rd_en = 1#1`. -/
@[expose] def RamCmdPubEq {a d m : Nat} (c₁ c₂ : (Ram1w1rsCmd a d m).interp) : Prop :=
  ramWrEn (ramCmdWr c₁) = ramWrEn (ramCmdWr c₂) ∧
  (ramWrEn (ramCmdWr c₁) = 1#1 →
    ramWrMask (ramCmdWr c₁) = ramWrMask (ramCmdWr c₂) ∧
    ramWrAddr (ramCmdWr c₁) = ramWrAddr (ramCmdWr c₂) ∧
    ramWrData (ramCmdWr c₁) = ramWrData (ramCmdWr c₂)) ∧
  ramRdEn (ramCmdRd c₁) = ramRdEn (ramCmdRd c₂) ∧
  (ramRdEn (ramCmdRd c₁) = 1#1 → ramRdAddr (ramCmdRd c₁) = ramRdAddr (ramCmdRd c₂))

theorem ramCmdPubEq_refl {a d m : Nat} (c : (Ram1w1rsCmd a d m).interp) : RamCmdPubEq c c :=
  ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩

/-- Two `SyncRamStep` transitions with identical start state, `RamCmdPubEq` commands, and matching
RDW resolution produce bit-for-bit identical next `SyncRamState`. -/
theorem syncRamStep_eq_of_cmdPubEq {a d m : Nat} {expandMask : BitVec m → BitVec d}
    {cmd₁ cmd₂ : (Ram1w1rsCmd a d m).interp} {s s₁' s₂' : SyncRamState a d}
    (hCmd : RamCmdPubEq cmd₁ cmd₂)
    (h1 : SyncRamStep expandMask cmd₁ s s₁') (h2 : SyncRamStep expandMask cmd₂ s s₂')
    (hRdw : isRdwHazard cmd₁ → s₁'.rdReg = s₂'.rdReg) :
    s₁' = s₂' := by
  rcases s₁' with ⟨m1, r1⟩; rcases s₂' with ⟨m2, r2⟩
  rcases h1 with ⟨hm1, hr0_1, hr1_1⟩; rcases h2 with ⟨hm2, hr0_2, hr1_2⟩
  dsimp only at hm1 hm2 hr0_1 hr0_2 hr1_1 hr1_2
  rcases hCmd with ⟨hWe, hWp, hRe, hRa⟩
  have hMem : m1 = m2 := by
    funext addr
    rw [hm1 addr, hm2 addr, ← hWe]
    rcases bv1_cases (ramWrEn (ramCmdWr cmd₁)) with h0 | h1
    · simp [h0]
    · obtain ⟨hMk, hWa, hWd⟩ := hWp h1
      simp [h1, hMk, hWa, hWd]
  have hRd : r1 = r2 := by
    rcases bv1_cases (ramRdEn (ramCmdRd cmd₁)) with h0 | h1
    · exact (hr0_1 h0).trans (hr0_2 (hRe.symm.trans h0)).symm
    · have hRa' := hRa h1
      by_cases hHz : ramWrEn (ramCmdWr cmd₁) = 1#1 ∧
          ramRdAddr (ramCmdRd cmd₁) = ramWrAddr (ramCmdWr cmd₁)
      · exact hRdw ⟨h1, hHz.1, hHz.2⟩
      · have hHz2 : ¬(ramWrEn (ramCmdWr cmd₂) = 1#1 ∧
            ramRdAddr (ramCmdRd cmd₂) = ramWrAddr (ramCmdWr cmd₂)) := by
          intro ⟨hw2, ha2⟩
          have hw1 : ramWrEn (ramCmdWr cmd₁) = 1#1 := hWe.trans hw2
          obtain ⟨_, hWa, _⟩ := hWp hw1
          exact hHz ⟨hw1, hRa'.trans (ha2.trans hWa.symm)⟩
        rw [hr1_1 h1 hHz, hr1_2 (hRe.symm.trans h1) hHz2, hRa']
  subst hMem; subst hRd; rfl

/-- Any two `Bao1xCleanCoreEntry` states sharing public initial PC, code image, control/cache-tag
state, and idle bus state satisfy `CorePubStateEq` — even with ARBITRARILY DIFFERENT secret
registers (`regFile.regFile`), secret `dcacheData` SRAMs, and secret `extMem` data bytes! -/
theorem corePubStateEq_of_cleanEntry
    {img : ByteArray} {baseAddr pc0 : BitVec 32}
    {s₁ s₂ : CoreBridge.CoreWithRams} {env₁ env₂ : Bao1xBusEnvState}
    (h1 : Bao1xCleanCoreEntry img baseAddr s₁ env₁ pc0)
    (h2 : Bao1xCleanCoreEntry img baseAddr s₂ env₂ pc0)
    (hFetch : cpuFetch s₁.1 = cpuFetch s₂.1)
    (hDecomp : cpuDecomp s₁.1 = cpuDecomp s₂.1)
    (hStages : StageRegsPubEq (cpuStages s₁.1) (cpuStages s₂.1))
    (hWbBufAddr : (RegFile.RegFileStateRec.ofQ (cpuRegFile s₁.1)).wbBuf.address =
                  (RegFile.RegFileStateRec.ofQ (cpuRegFile s₂.1)).wbBuf.address)
    (hCsr : cpuCsrTrap s₁.1 = cpuCsrTrap s₂.1)
    (hMmu : MmuPubEq (cpuMmu s₁.1) (cpuMmu s₂.1))
    (hIc : cpuICache s₁.1 = cpuICache s₂.1)
    (hDcCtrl : DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ (cpuDCache s₁.1)).ctrl
                               (DataCache.DataCacheStateRec.ofQ (cpuDCache s₂.1)).ctrl)
    (hAxiRspErr : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s₁.1)).rsp.error =
                  (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s₂.1)).rsp.error)
    (hIcBanks : s₁.2.icacheBanks = s₂.2.icacheBanks)
    (hIcTags : s₁.2.icacheTags = s₂.2.icacheTags)
    (hDcTags : s₁.2.dcacheTags = s₂.2.dcacheTags)
    (hCode : env₁.codeMem = env₂.codeMem) :
    CorePubStateEq s₁ env₁ s₂ env₂ where
  fetchEq := hFetch
  decompEq := hDecomp
  stagesEq := hStages
  regFileEq := ⟨h1.bareMMode.bootX0ClrZero.trans h2.bareMMode.bootX0ClrZero.symm,
    h1.wbBufInvalid.trans h2.wbBufInvalid.symm, hWbBufAddr⟩
  mulDivEq := ⟨h1.divIdle.1.trans h2.divIdle.1.symm, h1.divIdle.2.trans h2.divIdle.2.symm⟩
  csrTrapEq := hCsr
  mmuEq := hMmu
  icacheEq := hIc
  dcacheEq := by
    refine ⟨hDcCtrl, fun hM _ => absurd (h1.memInvalid.symm.trans hM) (by decide),
      fun hOr => ?_, fun hW _ => absurd (h1.wbInvalid.symm.trans hW) (by decide)⟩
    rcases hOr with ⟨hW, _⟩ | hL
    · exact absurd (h1.wbInvalid.symm.trans hW) (by decide)
    · exact absurd (h1.loadersIdle.2.symm.trans hL) (by decide)
  dbusAxiEq := by
    rcases h1.dbusAxiIdle with ⟨hS1, hM1, hP1, hB1, hR1⟩
    rcases h2.dbusAxiIdle with ⟨hS2, hM2, hP2, hB2, hR2⟩
    refine ⟨hM1.trans hM2.symm, fun h => absurd (hM1.symm.trans h) (by decide),
      hS1.trans hS2.symm, fun h => absurd (hS1.symm.trans h) (by decide),
      hP1.trans hP2.symm, hB1.trans hB2.symm,
      h1.bareMMode.dbusForkEnOne.1.trans h2.bareMMode.dbusForkEnOne.1.symm,
      h1.bareMMode.dbusForkEnOne.2.trans h2.bareMMode.dbusForkEnOne.2.symm,
      hR1.trans hR2.symm, hAxiRspErr⟩
  icacheBanksEq := hIcBanks
  icacheTagsEq := hIcTags
  dcacheTagsEq := hDcTags
  busEnvEq := by
    rcases h1.busEnvIdle with ⟨hBa1, hAp1, hRv1, hBv1⟩
    rcases h2.busEnvIdle with ⟨hBa2, hAp2, hRv2, hBv2⟩
    refine ⟨hCode, hBa1.trans hBa2.symm, fun h => absurd (hBa1.symm.trans h) (by decide),
      hAp1.trans hAp2.symm, fun h => absurd (hAp1.symm.trans h) (by decide),
      hRv1.trans hRv2.symm, fun h => absurd (hRv1.symm.trans h) (by decide),
      hBv1.trans hBv2.symm, fun h => absurd (hBv1.symm.trans h) (by decide)⟩

/-! ## 3. Live RTL Per-Unit Data-Independence Lemmas -/

/-- `AluBranchShift.intAluFn` with `aluCtrl = addSub` returns `srcOut.addSub` identically. -/
theorem intAluFn_addSub_eq (bwCtrl : BitVec 2) (srcOut : AluBranchShift.SrcOut.qtype.interp) :
    evalQFns AluBranchShift.intAluFn (AluCtrl.addSub.toQ, bwCtrl, srcOut, ()) = srcOut.2.2.1 := by
  rcases srcOut with ⟨s1, s2, addS, less, ⟨⟩⟩
  dsimp only [evalQFns, AluBranchShift.intAluFn, AluBranchShift.intAluCore, AluCtrl.toQ,
    AluBranchShift.IntAluIn.qtype, AluBranchShift.SrcOut.qtype, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QType.structGetAt]
  rfl

/-- `AluBranchShift.branchUnitFn` with `brCtrl = inc` is 100% independent of `(rs1, srcOut)`. -/
theorem branchUnitFn_inc_indep (pred isRvc : BitVec 1) (pcHi : BitVec 31) (instHi : BitVec 25)
    (rs1₁ rs1₂ : BitVec 32) (src₁ src₂ : AluBranchShift.SrcOut.qtype.interp) :
    evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.inc.toQ, pred, isRvc, rs1₁, pcHi, instHi, src₁, ()) =
    evalQFns AluBranchShift.branchUnitFn
      (BranchCtrl.inc.toQ, pred, isRvc, rs1₂, pcHi, instHi, src₂, ()) := by
  rcases src₁ with ⟨a1, b1, c1, d1, ⟨⟩⟩; rcases src₂ with ⟨a2, b2, c2, d2, ⟨⟩⟩
  dsimp only [evalQFns, AluBranchShift.branchUnitFn, AluBranchShift.branchUnitCore,
    BranchCtrl.toQ, AluBranchShift.BranchUnitIn.qtype, AluBranchShift.BranchOut.qtype,
    AluBranchShift.SrcOut.qtype, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
    QBinop.interp, QPath.get, QType.structGetAt, QType.default, QType.defaultStruct]
  rfl

/-- `AluBranchShift.memResultMuxFn` for a memory instruction (`isCsr = 0`, `isDiv = 0`,
`shiftCtrl = disable`) returns `exRfData` identically (independent of `shiftRight`, `divResult`,
`csrRead`). -/
theorem memResultMuxFn_memEn_eq (memValid : BitVec 1) (shR exRf divR csrR : BitVec 32) :
    evalQFns AluBranchShift.memResultMuxFn
      (memValid, ShiftCtrl.disable.toQ, 0#1, 0#1, shR, exRf, divR, csrR, ()) = exRf := by
  rcases bv1_cases memValid with rfl | rfl <;>
  · dsimp only [evalQFns, AluBranchShift.memResultMuxFn, AluBranchShift.memResultMuxCore,
      AluBranchShift.shiftStage2Core, ShiftCtrl.toQ, AluBranchShift.MemResultMuxIn.qtype,
      AluBranchShift.ShiftStage2In.qtype, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QType.structGetAt]
    rfl

/-- `RegFile.resolveOperand` hazard bit is 100% independent of register file values, `wbBuf`,
and stage data words. -/
theorem resolveOperand_hazard_pubEq
    (rf₁ rf₂ : RegFile.RegFileState.interp) (rsUse : BitVec 1) (rsAddr : BitVec 5)
    (exV exWr exByp memV memWr memByp wbV wbWr : BitVec 1)
    (exRd memRd wbRd : BitVec 5)
    (exD₁ exD₂ memD₁ memD₂ wbD₁ wbD₂ : BitVec 32) :
    (RegFile.resolveOperand.eval (rf₁, rsUse, rsAddr,
      (exV, exWr, exByp, exRd, exD₁, ()), (memV, memWr, memByp, memRd, memD₁, ()),
      (wbV, wbWr, wbRd, wbD₁, ()), ())).1 =
    (RegFile.resolveOperand.eval (rf₂, rsUse, rsAddr,
      (exV, exWr, exByp, exRd, exD₂, ()), (memV, memWr, memByp, memRd, memD₂, ()),
      (wbV, wbWr, wbRd, wbD₂, ()), ())).1 := by
  dsimp only [QCombModule.eval, RegFile.resolveOperand, RegFile.resolveOperandBody,
    RegFile.ResolveOperandIn, RegFile.ResolveOperandInRec.qtype, RegFile.ResolveOperandOut,
    RegFile.ResolveOperandOutRec.qtype, RegFile.BypassTap, RegFile.BypassTapRec.qtype,
    RegFile.WbTap, RegFile.WbTapRec.qtype, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QType.structGetAt]
  rfl

/-- `RegFile.qRegFileNext` preserves `RegFilePubEq` regardless of `wbFinal` data. -/
theorem regFileNext_pubEq {rf₁ rf₂ : RegFile.RegFileState.interp}
    (_hPub : RegFilePubEq rf₁ rf₂) (rst wbFire : BitVec 1) (wbRd : BitVec 5)
    (wbFinal₁ wbFinal₂ : BitVec 32) :
    RegFilePubEq
      (RegFile.qRegFileNext.stepFn rf₁ (rst, wbRd, wbFinal₁, wbFire, ())).1
      (RegFile.qRegFileNext.stepFn rf₂ (rst, wbRd, wbFinal₂, wbFire, ())).1 := by
  dsimp only [RegFilePubEq, RegFile.RegFileStateRec.ofQ, RegFile.WbBypassBufRec.ofQ,
    QSeqModule.stepFn, RegFile.qRegFileNext, mkSeq, RegFile.regFileNext,
    RegFile.RegFileState, RegFile.RegFileStateRec.qtype, RegFile.WbBypassBuf,
    RegFile.WbBypassBufRec.qtype, RegFile.RegFileNextIn, RegFile.RegFileNextInRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QType.structGetAt]
  exact ⟨rfl, rfl, rfl⟩

/-- `RegFile.wbStageCombFn` control outputs (`wbRedo`, `wbExc`, `wbStuck`, `wbFire`) are 100%
independent of all data operands (`wbRfData`, `wbAesCalc`, `wbMulLow`, `wbMulHh`, `dcWbData`),
and when `wbValid && wbMemEn = 0#1` also independent of `dcWbAccErr`/`dcWbMmuExc`/`dcWbUnalign`. -/
theorem wbStageComb_ctrl_pubEq
    (wbV isAes isMul memEn lrsc wr dcExcl dcRedo dcHalt ptw rfWe : BitVec 1)
    (f3 : BitVec 3)
    (rfD₁ rfD₂ aes₁ aes₂ dcD₁ dcD₂ mHh₁ mHh₂ : BitVec 32) (mLo₁ mLo₂ : BitVec 52)
    (acc₁ acc₂ mmu₁ mmu₂ una₁ una₂ : BitVec 1)
    (hFault : (wbV &&& memEn) = 1#1 → acc₁ = acc₂ ∧ mmu₁ = mmu₂ ∧ una₁ = una₂) :
    let o₁ := evalQFns RegFile.wbStageCombFn
      (wbV, f3, rfD₁, isAes, aes₁, isMul, mLo₁, mHh₁, memEn, lrsc, wr, dcD₁, dcExcl,
       dcRedo, acc₁, mmu₁, una₁, ptw, dcHalt, rfWe, ())
    let o₂ := evalQFns RegFile.wbStageCombFn
      (wbV, f3, rfD₂, isAes, aes₂, isMul, mLo₂, mHh₂, memEn, lrsc, wr, dcD₂, dcExcl,
       dcRedo, acc₂, mmu₂, una₂, ptw, dcHalt, rfWe, ())
    o₁.2.1 = o₂.2.1 ∧ o₁.2.2.1 = o₂.2.2.1 ∧ o₁.2.2.2.1 = o₂.2.2.2.1 ∧
    o₁.2.2.2.2.1 = o₂.2.2.2.2.1 := by
  dsimp only [evalQFns, RegFile.wbStageCombFn, RegFile.wbStageComb,
    RegFile.WbStageIn, RegFile.WbStageInRec.qtype, RegFile.WbStageOut, RegFile.WbStageOutRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
  rcases bv1_cases (wbV &&& memEn) with h0 | h1
  · rcases bv1_cases wbV with rfl | rfl <;> rcases bv1_cases memEn with rfl | rfl
    · simp
    · simp
    · simp
    · exact absurd h0 (by decide)
  · obtain ⟨hA, hM, hU⟩ := hFault h1
    subst hA; subst hM; subst hU
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `MulDiv.qMulDiv` preserves `MulDivPubEq` (`div.divDone`, `div.counter`) with ZERO dependence
on `rs1`, `rs2`, `accumulator`, `divResult`, `needRevert`, `mulStage1`, `mulWb`, or operands! -/
theorem mulDiv_pubEq {md₁ md₂ : MulDiv.MulDivState.qtype.interp}
    (hPub : MulDivPubEq md₁ md₂)
    (rst wbStuck memValid memIsDiv memInst13 exIsDiv exInst13 exRs1S exRs2S memStuck : BitVec 1)
    (exMulOp wbMulOp : BitVec 2)
    (exRs1₁ exRs1₂ exRs2₁ exRs2₂ : BitVec 32) :
    MulDivPubEq
      (MulDiv.qMulDiv.stepFn md₁
        ((rst, wbStuck, memValid, memIsDiv, memInst13, exIsDiv, exInst13, exRs1S, exRs2S,
          exRs1₁, exRs2₁, ()), memStuck, exMulOp, wbMulOp, ())).1
      (MulDiv.qMulDiv.stepFn md₂
        ((rst, wbStuck, memValid, memIsDiv, memInst13, exIsDiv, exInst13, exRs1S, exRs2S,
          exRs1₂, exRs2₂, ()), memStuck, exMulOp, wbMulOp, ())).1 := by
  rcases md₁ with ⟨⟨r2_1, r1_1, dr_1, nr_1, dd_1, cnt_1, acc_1, ⟨⟩⟩, m1_1, mw_1, ⟨⟩⟩
  rcases md₂ with ⟨⟨r2_2, r1_2, dr_2, nr_2, dd_2, cnt_2, acc_2, ⟨⟩⟩, m1_2, mw_2, ⟨⟩⟩
  rcases hPub with ⟨hDd, hCnt⟩
  dsimp only [MulDiv.DivRegsState.ofQ] at hDd hCnt
  subst hDd; subst hCnt
  let iter := memValid &&& (memIsDiv &&& BitVec.ofBool (dd_1 == 0#1))
  let launch := BitVec.ofBool ((wbStuck ||| iter) == 0#1)
  let at32 := BitVec.ofBool (cnt_1 == 32#6)
  let cntInc := if (BitVec.ofBool (cnt_1 == 33#6) != 0#1) = true then 0#6 else cnt_1 + 1#6
  have hD : ∀ (r2 r1 dr nr acc : BitVec 32) (nr1 : BitVec 1)
      (m1 : MulDiv.MulStage1State.qtype.interp) (mw : MulDiv.MulWbState.qtype.interp)
      (er1 er2 : BitVec 32),
      let res := (MulDiv.qMulDiv.stepFn ((r2, r1, dr, nr1, dd_1, cnt_1, acc, ()), m1, mw, ())
        ((rst, wbStuck, memValid, memIsDiv, memInst13, exIsDiv, exInst13, exRs1S, exRs2S,
          er1, er2, ()), memStuck, exMulOp, wbMulOp, ())).1
      (MulDiv.DivRegsState.ofQ res.1).divDone =
        (if (launch != 0#1) = true then 0#1 else if (at32 != 0#1) = true then 1#1 else dd_1) ∧
      (MulDiv.DivRegsState.ofQ res.1).counter =
        (if ((rst ||| launch) != 0#1) = true then 0#6
         else if (iter != 0#1) = true then cntInc else cnt_1) :=
    fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  have h1 := hD r2_1 r1_1 dr_1 0#32 acc_1 nr_1 m1_1 mw_1 exRs1₁ exRs2₁
  have h2 := hD r2_2 r1_2 dr_2 0#32 acc_2 nr_2 m1_2 mw_2 exRs1₂ exRs2₂
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- `DbusAxi.dbusAxiFullOut` data-independence: `DbusAxiPubEq` implies identical `cmdReady`,
`rsp.{valid, error}`, AXI `valid` flags, `axiBReady`/`axiRReady`, and valid-gated AXI
`aw`/`w`/`ar` control/address fields. -/
theorem dbusAxiFullOut_pubEq {a₁ a₂ : DbusAxi.DbusAxiState.interp}
    (hPub : DbusAxiPubEq a₁ a₂) :
    let o₁ := DbusAxi.dbusAxiFullOut.eval a₁
    let o₂ := DbusAxi.dbusAxiFullOut.eval a₂
    o₁.1 = o₂.1 ∧
    o₁.2.1.1 = o₂.2.1.1 ∧ o₁.2.1.2.1 = o₂.2.1.2.1 ∧
    qget(o₁.axiAw.valid) = qget(o₂.axiAw.valid) ∧
    (qget(o₁.axiAw.valid) = 1#1 →
      qget(o₁.axiAw.addr) = qget(o₂.axiAw.addr) ∧
      qget(o₁.axiAw.len) = qget(o₂.axiAw.len) ∧
      qget(o₁.axiAw.size) = qget(o₂.axiAw.size) ∧
      qget(o₁.axiAw.id) = qget(o₂.axiAw.id)) ∧
    qget(o₁.axiW.valid) = qget(o₂.axiW.valid) ∧
    (qget(o₁.axiW.valid) = 1#1 →
      qget(o₁.axiW.payload.strb) = qget(o₂.axiW.payload.strb) ∧
      qget(o₁.axiW.payload.last) = qget(o₂.axiW.payload.last)) ∧
    qget(o₁.axiBReady) = qget(o₂.axiBReady) ∧
    qget(o₁.axiAr.valid) = qget(o₂.axiAr.valid) ∧
    (qget(o₁.axiAr.valid) = 1#1 →
      qget(o₁.axiAr.addr) = qget(o₂.axiAr.addr) ∧
      qget(o₁.axiAr.len) = qget(o₂.axiAr.len) ∧
      qget(o₁.axiAr.size) = qget(o₂.axiAr.size) ∧
      qget(o₁.axiAr.id) = qget(o₂.axiAr.id)) ∧
    qget(o₁.axiRReady) = qget(o₂.axiRReady) := by
  rcases a₁ with ⟨⟨mv1, ⟨mwr1, mad1, mda1, mmk1, msz1, mls1, ⟨⟩⟩, ⟨⟩⟩,
                  ⟨sv1, ⟨swr1, sad1, sda1, smk1, ssz1, sls1, ⟨⟩⟩, ⟨⟩⟩,
                  pw1, ib1, fa1, fd1, ⟨rv1, re1, rd1, ⟨⟩⟩, ⟨⟩⟩
  rcases a₂ with ⟨⟨mv2, ⟨mwr2, mad2, mda2, mmk2, msz2, mls2, ⟨⟩⟩, ⟨⟩⟩,
                  ⟨sv2, ⟨swr2, sad2, sda2, smk2, ssz2, sls2, ⟨⟩⟩, ⟨⟩⟩,
                  pw2, ib2, fa2, fd2, ⟨rv2, re2, rd2, ⟨⟩⟩, ⟨⟩⟩
  rcases hPub with ⟨hMv, _, hSv, hSp, hPw, hIb, hFa, hFd, hRv, hRe⟩
  dsimp only [DbusAxi.DbusAxiStateRec.ofQ, DbusAxi.DbusCmdStageRec.ofQ,
    DbusAxi.DbusCmdPayloadRec.ofQ, DbusAxi.DbusRspRec.ofQ, DbusCmdPayloadPubEq] at *
  subst hMv; subst hSv; subst hPw; subst hIb; subst hFa; subst hFd; subst hRv; subst hRe
  rcases bv1_cases sv1 with rfl | rfl
  · dsimp only [DbusAxi.dbusAxiFullOut, QCombModule.eval, mkCombE, DbusAxi.dbusAxiFullOutBody,
      DbusAxi.haltWhen, DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
      DbusAxi.DbusAxiOut, DbusAxi.DbusAxiOutRec.qtype,
      DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype,
      DbusAxi.DbusCmdPayload, DbusAxi.DbusCmdPayloadRec.qtype,
      DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype, AxiSlaveAddrChan.qtype, AxiWChan.qtype,
      AxiWPayload.qtype, AxiBurst.toQ,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
      QExpr.interp, QUnop.interp, QBinop.interp, QExpr.btrue, QExpr.bfalse,
      QType.default, QType.defaultStruct]
    refine ⟨rfl, rfl, rfl, by simp, fun h => by simp at h, by simp, fun h => by simp at h,
      rfl, by simp, fun h => by simp at h, rfl⟩
  · obtain ⟨hWr, hAd, hMk, hSz, hLs⟩ := hSp rfl
    subst hWr; subst hAd; subst hMk; subst hSz; subst hLs
    dsimp only [DbusAxi.dbusAxiFullOut, QCombModule.eval, mkCombE, DbusAxi.dbusAxiFullOutBody,
      DbusAxi.haltWhen, DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
      DbusAxi.DbusAxiOut, DbusAxi.DbusAxiOutRec.qtype,
      DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype,
      DbusAxi.DbusCmdPayload, DbusAxi.DbusCmdPayloadRec.qtype,
      DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype, AxiSlaveAddrChan.qtype, AxiWChan.qtype,
      AxiWPayload.qtype, AxiBurst.toQ,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
      QExpr.interp, QUnop.interp, QBinop.interp, QExpr.btrue, QExpr.bfalse,
      QType.default, QType.defaultStruct]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩,
      rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- `DbusAxi.dbusAxiNext` preserves `DbusAxiPubEq` under matching public command/bus inputs
(independent of write/read data words and invalid command payloads). -/
theorem dbusAxiNext_pubEq {a₁ a₂ : DbusAxi.DbusAxiState.interp}
    (hPub : DbusAxiPubEq a₁ a₂)
    (rst cmdV bV rV : BitVec 1) (rResp : BitVec 2)
    (p₁ p₂ : DbusAxi.DbusCmdPayload.interp)
    (hCmdP : cmdV = 1#1 →
      DbusCmdPayloadPubEq (DbusAxi.DbusCmdPayloadRec.ofQ p₁) (DbusAxi.DbusCmdPayloadRec.ofQ p₂))
    (rData₁ rData₂ : BitVec 32) :
    DbusAxiPubEq
      (DbusAxi.dbusAxiNext.eval
        (rst, (a₁, (cmdV, p₁, 1#1, 1#1, bV, 1#1, rV, rResp, rData₁, ()))))
      (DbusAxi.dbusAxiNext.eval
        (rst, (a₂, (cmdV, p₂, 1#1, 1#1, bV, 1#1, rV, rResp, rData₂, ())))) := by
  rcases a₁ with ⟨⟨mv1, ⟨mwr1, mad1, mda1, mmk1, msz1, mls1, ⟨⟩⟩, ⟨⟩⟩,
                  ⟨sv1, ⟨swr1, sad1, sda1, smk1, ssz1, sls1, ⟨⟩⟩, ⟨⟩⟩,
                  pw1, ib1, fa1, fd1, ⟨rv1, re1, rd1, ⟨⟩⟩, ⟨⟩⟩
  rcases a₂ with ⟨⟨mv2, ⟨mwr2, mad2, mda2, mmk2, msz2, mls2, ⟨⟩⟩, ⟨⟩⟩,
                  ⟨sv2, ⟨swr2, sad2, sda2, smk2, ssz2, sls2, ⟨⟩⟩, ⟨⟩⟩,
                  pw2, ib2, fa2, fd2, ⟨rv2, re2, rd2, ⟨⟩⟩, ⟨⟩⟩
  rcases p₁ with ⟨cwr1, cad1, cda1, cmk1, csz1, cls1, ⟨⟩⟩
  rcases p₂ with ⟨cwr2, cad2, cda2, cmk2, csz2, cls2, ⟨⟩⟩
  rcases hPub with ⟨hMv, hMp, hSv, hSp, hPw, hIb, hFa, hFd, hRv, hRe⟩
  dsimp only [DbusAxi.DbusAxiStateRec.ofQ, DbusAxi.DbusCmdStageRec.ofQ,
    DbusAxi.DbusCmdPayloadRec.ofQ, DbusAxi.DbusRspRec.ofQ, DbusCmdPayloadPubEq] at *
  subst hMv; subst hSv; subst hPw; subst hIb; subst hFa; subst hFd; subst hRv; subst hRe
  dsimp only [DbusAxiPubEq, DbusAxi.dbusAxiNext, QCombModule.eval, mkCombE, DbusAxi.dbusAxiNextBody,
    DbusAxi.haltWhen, DbusAxi.stepFork2, DbusAxi.stepM2sPipe, DbusAxi.stepS2mPipe, qStepUpDown,
    DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype, DbusAxi.DbusAxiIn,
    DbusAxi.DbusAxiInRec.qtype, DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype,
    DbusAxi.DbusCmdPayload, DbusAxi.DbusCmdPayloadRec.qtype, DbusAxi.DbusRsp,
    DbusAxi.DbusRspRec.qtype, DbusAxi.Fork2StepOut, DbusAxi.Fork2StepOutRec.qtype,
    DbusAxi.DbusAxiStateRec.ofQ, DbusAxi.DbusCmdStageRec.ofQ, DbusAxi.DbusCmdPayloadRec.ofQ,
    DbusAxi.DbusRspRec.ofQ, DbusCmdPayloadPubEq, QPath.get, QPath.upd, QType.structGetAt,
    QType.structUpdAt, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct, Soc.AxiTypes.AxiResp.toQ]
  rcases bv1_cases mv1 with rfl | rfl <;> rcases bv1_cases sv1 with rfl | rfl <;>
    rcases bv1_cases cmdV with rfl | rfl
  · refine ⟨by simp [bv1_or_one], fun h => by simp [bv1_or_one] at h,
      by simp [bv1_or_one], fun h => by simp [bv1_or_one] at h,
      by simp [bv1_or_one], by simp [bv1_or_one], by simp [bv1_or_one],
      by simp [bv1_or_one], rfl, rfl⟩
  · obtain ⟨hcw, hca, hcm, hcs, hcl⟩ := hCmdP rfl
    subst hcw; subst hca; subst hcm; subst hcs; subst hcl
    refine ⟨by simp [bv1_or_one], fun h => by simp [bv1_or_one] at h,
      by simp [bv1_or_one], fun _ => by simp [bv1_or_one],
      by simp [bv1_or_one], by simp [bv1_or_one], by simp [bv1_or_one],
      by simp [bv1_or_one], rfl, rfl⟩
  · obtain ⟨hsw, hsa, hsm, hss, hsl⟩ := hSp rfl
    subst hsw; subst hsa; subst hsm; subst hss; subst hsl
    refine ⟨by simp [bv1_or_one], fun h => by simp [bv1_or_one] at h,
      by simp [bv1_or_one], fun h => by
        rcases bv1_cases (BitVec.ofBool ((if swr1 = 0#1 then
          BitVec.ofBool (BitVec.ofBool (pw1 == 0#3) == 0#1)
          else BitVec.ofBool (pw1 == 7#3)) == 0#1)) with hC | hC <;>
          simp [bv1_or_one, hC] at h ⊢,
      by simp [bv1_or_one], by simp [bv1_or_one], by simp [bv1_or_one],
      by simp [bv1_or_one], rfl, rfl⟩
  · obtain ⟨hsw, hsa, hsm, hss, hsl⟩ := hSp rfl
    obtain ⟨hcw, hca, hcm, hcs, hcl⟩ := hCmdP rfl
    subst hsw; subst hsa; subst hsm; subst hss; subst hsl
    subst hcw; subst hca; subst hcm; subst hcs; subst hcl
    refine ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => by
      simp [apply_ite Prod.fst, apply_ite Prod.snd],
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨hmw, hma, hmm, hms, hml⟩ := hMp rfl
    subst hmw; subst hma; subst hmm; subst hms; subst hml
    refine ⟨by simp [bv1_or_one], fun h => by simp [bv1_or_one] at h,
      by simp [bv1_or_one], fun _ => by simp [bv1_or_one],
      by simp [bv1_or_one], by simp [bv1_or_one], by simp [bv1_or_one],
      by simp [bv1_or_one], rfl, rfl⟩
  · obtain ⟨hmw, hma, hmm, hms, hml⟩ := hMp rfl
    obtain ⟨hcw, hca, hcm, hcs, hcl⟩ := hCmdP rfl
    subst hmw; subst hma; subst hmm; subst hms; subst hml
    subst hcw; subst hca; subst hcm; subst hcs; subst hcl
    refine ⟨by simp [bv1_or_one], fun _ => by simp,
      by simp [bv1_or_one], fun _ => by simp [bv1_or_one],
      by simp [bv1_or_one], by simp [bv1_or_one], by simp [bv1_or_one],
      by simp [bv1_or_one], rfl, rfl⟩
  · obtain ⟨hmw, hma, hmm, hms, hml⟩ := hMp rfl
    obtain ⟨hsw, hsa, hsm, hss, hsl⟩ := hSp rfl
    subst hmw; subst hma; subst hmm; subst hms; subst hml
    subst hsw; subst hsa; subst hsm; subst hss; subst hsl
    refine ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => by
      simp [apply_ite Prod.fst, apply_ite Prod.snd],
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨hmw, hma, hmm, hms, hml⟩ := hMp rfl
    obtain ⟨hsw, hsa, hsm, hss, hsl⟩ := hSp rfl
    obtain ⟨hcw, hca, hcm, hcs, hcl⟩ := hCmdP rfl
    subst hmw; subst hma; subst hmm; subst hms; subst hml
    subst hsw; subst hsa; subst hsm; subst hss; subst hsl
    subst hcw; subst hca; subst hcm; subst hcs; subst hcl
    refine ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => by
      simp [apply_ite Prod.fst, apply_ite Prod.snd],
      rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `DataCache.dcacheWbCombMod` data-independence: matching `DCacheCtrlPubEq` (and matching
`stageBMmu`/`DCacheStageBPubEq` when `dcWbValid = 1#1`) produces identical control outputs,
refill/redo/halt flags, and public DBus command fields (independent of `stageB.ways`,
`amoResultReg`, `wbStoreData`, and `memRspData`). -/
theorem dcacheWbComb_pubEq
    {dc₁ dc₂ : DataCache.DataCacheState.interp}
    (hCtrl : DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ dc₁).ctrl
                             (DataCache.DataCacheStateRec.ofQ dc₂).ctrl)
    (dcWbValid memCmdReady memRspValid memRspError : BitVec 1)
    (hStageB : dcWbValid = 1#1 →
      (DataCache.DataCacheStateRec.ofQ dc₁).stageBMmu =
        (DataCache.DataCacheStateRec.ofQ dc₂).stageBMmu ∧
      DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ dc₁).stageB
                        (DataCache.DataCacheStateRec.ofQ dc₂).stageB)
    (stD₁ stD₂ rspD₁ rspD₂ : BitVec 32) :
    let o₁ := DataCache.dcacheWbCombMod.eval
      (dc₁, dcWbValid, stD₁, memCmdReady, memRspValid, rspD₁, memRspError, ())
    let o₂ := DataCache.dcacheWbCombMod.eval
      (dc₂, dcWbValid, stD₂, memCmdReady, memRspValid, rspD₂, memRspError, ())
    o₁.1.1 = o₂.1.1 ∧ o₁.1.2.1 = o₂.1.2.1 ∧
    o₁.1.2.2.2.1 = o₂.1.2.2.2.1 ∧
    o₁.1.2.2.2.2.2.2.2.2.2.1 = o₂.1.2.2.2.2.2.2.2.2.2.1 ∧
    o₁.1.2.2.2.2.2.2.2.2.2.2.1 = o₂.1.2.2.2.2.2.2.2.2.2.2.1 ∧
    o₁.1.2.2.2.2.2.2.2.2.2.2.2.1 = o₂.1.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    o₁.2.1.1 = o₂.2.1.1 ∧
    o₁.2.2.1.2.2.1 = o₂.2.2.1.2.2.1 ∧
    o₁.2.2.1.2.2.2.2.2.1 = o₂.2.2.1.2.2.2.2.2.1 ∧
    o₁.2.2.1.2.2.2.2.2.2.1 = o₂.2.2.1.2.2.2.2.2.2.1 ∧
    (dcWbValid = 1#1 →
      o₁.1.2.2.2.2.1 = o₂.1.2.2.2.2.1 ∧
      o₁.1.2.2.2.2.2.2.1 = o₂.1.2.2.2.2.2.2.1 ∧
      o₁.1.2.2.2.2.2.2.2.1 = o₂.1.2.2.2.2.2.2.2.1 ∧
      o₁.1.2.2.2.2.2.2.2.2.1 = o₂.1.2.2.2.2.2.2.2.2.1 ∧
      o₁.2.1.2.1 = o₂.2.1.2.1 ∧
      o₁.2.1.2.2.1 = o₂.2.1.2.2.1 ∧
      o₁.2.1.2.2.2.1 = o₂.2.1.2.2.2.1 ∧
      o₁.2.1.2.2.2.2.2.1 = o₂.2.1.2.2.2.2.2.1 ∧
      o₁.2.1.2.2.2.2.2.2.1 = o₂.2.1.2.2.2.2.2.2.1 ∧
      o₁.2.1.2.2.2.2.2.2.2.1 = o₂.2.1.2.2.2.2.2.2.2.1 ∧
      o₁.2.2.1.2.1 = o₂.2.2.1.2.1 ∧
      o₁.2.2.1.2.2.2.1 = o₂.2.2.1.2.2.2.1 ∧
      o₁.2.2.1.2.2.2.2.1 = o₂.2.2.1.2.2.2.2.1) := by
  rcases dc₁ with ⟨sA1, sM1, ⟨w1, rq1, te1, cl1, un1, wh1, mk1, ⟨⟩⟩,
                   ⟨ar1, av1, fw1, fc1, fs1, lr1, ms1, lv1, lc1, lw1, le1, lp1, ⟨⟩⟩, ⟨⟩⟩
  rcases dc₂ with ⟨sA2, sM2, ⟨w2, rq2, te2, cl2, un2, wh2, mk2, ⟨⟩⟩,
                   ⟨ar2, av2, fw2, fc2, fs2, lr2, ms2, lv2, lc2, lw2, le2, lp2, ⟨⟩⟩, ⟨⟩⟩
  rcases hCtrl with ⟨hAv, hFw, hFc, hFs, hLr, hMs, hLv, hLc, hLw, hLe, hLp⟩
  dsimp only [DataCache.DataCacheStateRec.ofQ, DataCache.DCacheCtrlRec.ofQ,
    DataCache.DCacheStageBRec.ofQ, DataCache.DCacheMmuRspRec.ofQ, DCacheStageBPubEq] at *
  subst hAv; subst hFw; subst hFc; subst hFs; subst hLr; subst hMs
  subst hLv; subst hLc; subst hLw; subst hLe; subst hLp
  dsimp only [DataCache.dcacheWbCombMod, QCombModule.eval, DataCache.dcacheWbCombFn, QFns.interp]
  generalize (fun y => (Lsu.amoAluBody (var := QType.interp) (fn := QType.interpFn)
    (QExpr.var y)).interp) = fAmo
  dsimp only [DataCache.dcacheWbCombBody, Mmu.dtlbFault, DataCache.DataCacheState,
    DataCache.DataCacheStateRec.qtype, DataCache.DCacheWbCombIn, DataCache.DCacheWbCombInRec.qtype,
    DataCache.DCacheWbCombOut, DataCache.DCacheWbCombOutRec.qtype,
    DataCache.DCacheStageB, DataCache.DCacheStageBRec.qtype,
    DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
    DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype,
    DataCache.DCacheCpuOut, DataCache.DCacheCpuOutRec.qtype,
    DataCache.DCacheMemCmdOut, DataCache.DCacheMemCmdOutRec.qtype,
    DataCache.DCacheWbInternal, DataCache.DCacheWbInternalRec.qtype,
    Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype, Lsu.AmoAluIn, Lsu.AmoAluInRec.qtype,
    Mmu.DtlbFaultOut.qtype,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QExpr.btrue, QExpr.bfalse, QType.default,
    QType.defaultStruct]
  rcases bv1_cases dcWbValid with rfl | rfl
  · refine ⟨rfl, rfl, by simp [bv1_one_or], rfl, by simp, rfl, by simp, by simp, by simp, by simp,
      fun h => absurd h (by decide)⟩
  · obtain ⟨hMmu, hRq, hTe, hCl, hUn, hWh, hMk⟩ := hStageB rfl
    rcases sM1 with ⟨pa1, io1, pg1, ar_1, aw_1, ex1, rf1, ⟨⟩⟩
    rcases sM2 with ⟨pa2, io2, pg2, ar_2, aw_2, ex2, rf2, ⟨⟩⟩
    dsimp only [DataCache.DCacheMmuRspRec.ofQ] at hMmu
    have hMmu' : pa1 = pa2 ∧ io1 = io2 ∧ pg1 = pg2 ∧ ar_1 = ar_2 ∧ aw_1 = aw_2 ∧
        ex1 = ex2 ∧ rf1 = rf2 := by
      cases hMmu; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMmu'
    rcases rq1 with ⟨q1, q2, q3, q4, q5, q6, ⟨⟩⟩
    rcases rq2 with ⟨p1, p2, p3, p4, p5, p6, ⟨⟩⟩
    have hRq' : q1 = p1 ∧ q2 = p2 ∧ q3 = p3 ∧ q4 = p4 ∧ q5 = p5 ∧ q6 = p6 := by
      cases hRq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hRq'
    subst hTe; subst hCl; subst hUn; subst hWh; subst hMk
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end

private theorem dcacheNext_ctrl_eval
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (exReq : Lsu.LsuDcReq.interp)
    (av1 fw1 : BitVec 1) (fc1 : BitVec 8) (fs1 lr1 ms1 lv1 : BitVec 1)
    (lc1 : BitVec 3) (lw1 : BitVec 4) (le1 lp1 flSingle : BitVec 1)
    (tWays : QVec (BitVec 22) 4)
    (sA : DataCache.DCacheStageA.interp) (sM : DataCache.DCacheMmuRsp.interp)
    (sB : DataCache.DCacheStageB.interp) (ar : BitVec 32)
    (wbc : DataCache.DCacheWbInternal.interp) (ea ma : BitVec 12)
    (mm : DataCache.DCacheMmuRsp.interp) (wsd rsd : BitVec 32) (flL : BitVec 7)
    (dw : QVec (BitVec 32) 4) :
    let c := (DataCache.DataCacheStateRec.ofQ (DataCache.dcacheNextMod.eval
      (rst, (sA, sM, sB, (ar, av1, fw1, fc1, fs1, lr1, ms1, lv1, lc1, lw1, le1, lp1, ()), ()),
       wbc, (exValid, ea, exReq, ()), (memValid, memStuck, ma, mm, ()),
       (wbValid, wbStuck, wbFire, wsd, ()),
       (0#1, flSingle, flL, memCmdRdy, memRspV, rsd, memRspE, ()), (dw, tWays, ()), ())).1).ctrl
    c.amoResultValid = wbStuck ∧
    c.flusherWaitDone = (BitVec.ofBool (rst == 0#1) &&&
      (fs1 ||| (BitVec.ofBool ((fw1 &&& fc1.extractLsb' 7 1) == 0#1) &&& fw1))) ∧
    c.flusherCounter = (if (rst != 0#1) = true then 0#8
      else if (fs1 != 0#1) = true then 0#8
      else if (BitVec.ofBool (fc1.extractLsb' 7 1 == 0#1) != 0#1) = true then fc1 + 1#8
      else fc1) ∧
    c.flusherStart = (rst ||| (BitVec.ofBool (fw1 == 0#1) &&& (BitVec.ofBool (fs1 == 0#1) &&&
      0#1))) ∧
    c.lrScReserved = (BitVec.ofBool (rst == 0#1) &&&
      (if ((wbValid &&& (wbFire &&& BitVec.ofBool (wbc.2.1 == 0#1))) != 0#1) = true then
        BitVec.ofBool (sB.2.1.1 == 0#1) &&& (sB.2.1.2.2.1 ||| lr1) else lr1)) ∧
    c.memCmdSent = (BitVec.ofBool ((rst ||| BitVec.ofBool (wbStuck == 0#1)) == 0#1) &&&
      ((wbc.2.2.2.2.2.1 &&& memCmdRdy) ||| ms1)) ∧
    c.loaderValid = (BitVec.ofBool ((rst ||| ((lv1 &&& memRspV) &&&
      BitVec.ofBool (lc1 == 7#3))) == 0#1) &&& (wbc.2.2.1 ||| lv1)) ∧
    c.loaderCounter = (if (rst != 0#1) = true then 0#3
      else if ((lv1 &&& memRspV) != 0#1) = true then lc1 + 1#3 else lc1) ∧
    c.loaderWays = (if (rst != 0#1) = true then 1#4
      else if (lv1 != 0#1) = true then lw1
      else BitVec.cast (by decide : 3 + 1 = 4) (lw1.extractLsb' 0 3 ++ lw1.extractLsb' 3 1)) ∧
    c.loaderError = (BitVec.ofBool ((rst ||| ((lv1 &&& memRspV) &&&
      BitVec.ofBool (lc1 == 7#3))) == 0#1) &&& (((lv1 &&& memRspV) &&& memRspE) ||| le1)) ∧
    c.loaderValidPrev = lv1 := by
  dsimp only [DataCache.dcacheNextMod, QCombModule.eval, DataCache.dcacheNextFn,
    DataCache.dcacheNextBody, CacheCommon.stepFlushCounter, CacheCommon.beatStep,
    CacheCommon.beatLast, CacheCommon.victimStep, CacheCommon.dcacheCfg]
  simp only [↓reduceIte]
  dsimp only [DataCache.DataCacheStateRec.ofQ, DataCache.DCacheCtrlRec.ofQ,
    DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype,
    DataCache.DCacheNextIn, DataCache.DCacheNextInRec.qtype,
    DataCache.DCacheNextOut, DataCache.DCacheNextOutRec.qtype,
    DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype,
    DataCache.DCacheStageB, DataCache.DCacheStageBRec.qtype,
    DataCache.DCacheWbInternal, DataCache.DCacheWbInternalRec.qtype,
    DataCache.DCacheExecIn, DataCache.DCacheExecInRec.qtype,
    DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype,
    DataCache.DCacheWbCtrlIn, DataCache.DCacheWbCtrlInRec.qtype,
    DataCache.DCacheFlushMemIn, DataCache.DCacheFlushMemInRec.qtype,
    Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
  simp only [↓reduceIte, bv1_zero_and, show (0#1 != 0#1) = false by decide,
    Bool.false_eq_true]
  exact ⟨trivial, trivial, trivial, trivial, rfl, rfl, rfl, rfl,
    by rcases bv1_cases lv1 with rfl | rfl <;> rfl, rfl, trivial⟩

private theorem dcacheNext_tagCmds_eval
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (exReq : Lsu.LsuDcReq.interp)
    (av1 fw1 : BitVec 1) (fc1 : BitVec 8) (fs1 lr1 ms1 lv1 : BitVec 1)
    (lc1 : BitVec 3) (lw1 : BitVec 4) (le1 lp1 flSingle : BitVec 1)
    (tWays : QVec (BitVec 22) 4)
    (hFlAct0 : BitVec.ofBool (fc1.extractLsb' 7 1 == 0#1) = 0#1)
    (sA : DataCache.DCacheStageARec.qtype.interp)
    (sM : DataCache.DCacheMmuRspRec.qtype.interp)
    (sB : DataCache.DCacheStageBRec.qtype.interp) (ar : BitVec 32)
    (wbc : DataCache.DCacheWbInternalRec.qtype.interp)
    (exA memA : BitVec 12) (mR : DataCache.DCacheMmuRsp.interp)
    (stD rD : BitVec 32) (flL : BitVec 7) (dW : QVec (BitVec 32) 4) :
    let ldrDone := (lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3)
    let tw := if (ldrDone != 0#1) = true then lw1 else 0xF#4
    let ta := if (ldrDone != 0#1) = true then sM.1.extractLsb' 5 7 else fc1.extractLsb' 0 7
    let td := BitVec.cast (by decide : 20 + (1 + 1) = 22) (sM.1.extractLsb' 12 20 ++
      BitVec.cast (by decide : 1 + 1 = 2) ((le1 ||| (memRspV &&& memRspE)) ++ ldrDone))
    let tCmds := (DataCache.dcacheNextMod.eval
      (rst, (sA, sM, sB, (ar, av1, fw1, fc1, fs1, lr1, ms1, lv1, lc1, lw1, le1, lp1, ()), ()),
       wbc, (exValid, exA, exReq, ()), (memValid, memStuck, memA, mR, ()),
       (wbValid, wbStuck, wbFire, stD, ()),
       (0#1, flSingle, flL, memCmdRdy, memRspV, rD, memRspE, ()), (dW, tWays, ()), ())).2.1.2.1
    tCmds = QVec.cons
      ((ldrDone &&& tw.extractLsb' 0 1, 0#0, ta, td, ()),
       (exValid &&& BitVec.ofBool (memStuck == 0#1), exA.extractLsb' 5 7, ()), ())
      (QVec.cons
        ((ldrDone &&& tw.extractLsb' 1 1, 0#0, ta, td, ()),
         (exValid &&& BitVec.ofBool (memStuck == 0#1), exA.extractLsb' 5 7, ()), ())
        (QVec.cons
          ((ldrDone &&& tw.extractLsb' 2 1, 0#0, ta, td, ()),
           (exValid &&& BitVec.ofBool (memStuck == 0#1), exA.extractLsb' 5 7, ()), ())
          (QVec.cons
            ((ldrDone &&& tw.extractLsb' 3 1, 0#0, ta, td, ()),
             (exValid &&& BitVec.ofBool (memStuck == 0#1), exA.extractLsb' 5 7, ()), ())
            QVec.nil))) := by
  dsimp only [DataCache.dcacheNextMod, QCombModule.eval, DataCache.dcacheNextFn,
    DataCache.dcacheNextBody, CacheCommon.stepFlushCounter, CacheCommon.beatLast,
    CacheCommon.dcacheCfg, CacheCommon.mkWayRamFanout4, DataCache.DCacheNextIn,
    DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut, DataCache.DCacheNextOutRec.qtype,
    DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype, DataCache.DCacheCtrl,
    DataCache.DCacheCtrlRec.qtype, DataCache.DCacheMmuRsp, DataCache.DCacheMmuRspRec.qtype,
    DataCache.DCacheExecIn, DataCache.DCacheExecInRec.qtype, DataCache.DCacheMemIn,
    DataCache.DCacheMemInRec.qtype, DataCache.DCacheFlushMemIn,
    DataCache.DCacheFlushMemInRec.qtype, DataCache.DCacheSramCmds,
    DataCache.DCacheSramCmdsRec.qtype, QPath.get, QPath.upd, QType.structGetAt,
    QType.structUpdAt, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QVec.getD, QVec.replicate, QVec.modify, QExpr.btrue, QExpr.bfalse, QType.default,
    QType.defaultStruct]
  simp only [hFlAct0, bv1_zero_and, bv1_or_zero]; rfl

private theorem dcacheNext_stageA_eval
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (exReq : Lsu.LsuDcReq.interp)
    (av1 fw1 : BitVec 1) (fc1 : BitVec 8) (fs1 lr1 ms1 lv1 : BitVec 1)
    (lc1 : BitVec 3) (lw1 : BitVec 4) (le1 lp1 slv1 mcv1 crd1 flSingle : BitVec 1)
    (tWays : QVec (BitVec 22) 4)
    (sA : DataCache.DCacheStageARec.qtype.interp)
    (sM : DataCache.DCacheMmuRspRec.qtype.interp)
    (w_ : ((QType.bits 32).array 4).interp) (rq : Lsu.LsuDcReqRec.qtype.interp)
    (te cl : BitVec 4) (un : BitVec 1) (wh mk : BitVec 4) (ar : BitVec 32)
    (amo : BitVec 32) (abf amw scf : BitVec 1)
    (exA memA : BitVec 12) (mR : DataCache.DCacheMmuRsp.interp)
    (stD rD : BitVec 32) (flL : BitVec 7) (dW : QVec (BitVec 32) 4) :
    (DataCache.DataCacheStateRec.ofQ
      (DataCache.dcacheNextMod.eval (rst, (sA, sM, (w_, rq, te, cl, un, wh, mk, ()),
        (ar, av1, fw1, fc1, fs1, lr1, ms1, lv1, lc1, lw1, le1, lp1, ()), ()),
        (amo, abf, slv1, amw, scf, mcv1, crd1, ()), (exValid, exA, exReq, ()),
        (memValid, memStuck, memA, mR, ()), (wbValid, wbStuck, wbFire, stD, ()),
        (0#1, flSingle, flL, memCmdRdy, memRspV, rD, memRspE, ()),
        (dW, tWays, ()), ())).1).stageA =
      DataCache.DCacheStageARec.ofQ
        (if (BitVec.ofBool (memStuck == 0#1) != 0#1) = true then
          let exMask := (if (exReq.2.1.extractLsb' 1 1 != 0#1) = true then 15#4
            else if (exReq.2.1.extractLsb' 0 1 != 0#1) = true then 3#4 else 1#4) <<<
            (BitVec.setWidth 4 (exA.extractLsb' 0 2)).toNat
          (exReq, exMask,
           if (((((lv1 &&& memRspV) ||| (wbValid &&& (BitVec.ofBool (sM.2.1 == 0#1) &&&
             (rq.1 &&& (BitVec.ofBool (BitVec.ofBool (wh == 0#4) == 0#1) &&&
               (BitVec.ofBool (amw == 0#1) &&&
                 (BitVec.ofBool (scf == 0#1) &&& BitVec.ofBool (abf == 0#1)))))))) &&&
             (BitVec.ofBool ((if ((lv1 &&& memRspV) != 0#1) = true then
               BitVec.cast (by decide : 7 + 3 = 10) (sM.1.extractLsb' 5 7 ++ lc1)
               else sM.1.extractLsb' 2 10) == exA.extractLsb' 2 10) &&&
              BitVec.ofBool (BitVec.ofBool ((exMask &&&
               (if ((lv1 &&& memRspV) != 0#1) = true then 0xF#4 else mk)) == 0#4) == 0#1))) !=
             0#1) = true) then (if ((lv1 &&& memRspV) != 0#1) = true then lw1 else wh)
           else 0#4, ())
         else sA) := by
  dsimp only [DataCache.dcacheNextMod, QCombModule.eval, DataCache.dcacheNextFn,
    DataCache.dcacheNextBody, DataCache.DataCacheStateRec.ofQ, DataCache.DCacheNextIn,
    DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut, DataCache.DCacheNextOutRec.qtype,
    DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype, DataCache.DCacheStageA,
    DataCache.DCacheStageARec.qtype, DataCache.DCacheStageB, DataCache.DCacheStageBRec.qtype,
    DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype, DataCache.DCacheMmuRsp,
    DataCache.DCacheMmuRspRec.qtype, DataCache.DCacheWbInternal,
    DataCache.DCacheWbInternalRec.qtype, DataCache.DCacheExecIn,
    DataCache.DCacheExecInRec.qtype, DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype,
    DataCache.DCacheWbCtrlIn, DataCache.DCacheWbCtrlInRec.qtype, DataCache.DCacheFlushMemIn,
    DataCache.DCacheFlushMemInRec.qtype, Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QExpr.btrue, QExpr.bfalse, QType.default,
    QType.defaultStruct]
  rfl

private theorem dcacheNext_stageBMmu_eval
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (exReq : Lsu.LsuDcReq.interp)
    (av1 fw1 : BitVec 1) (fc1 : BitVec 8) (fs1 lr1 ms1 lv1 : BitVec 1)
    (lc1 : BitVec 3) (lw1 : BitVec 4) (le1 lp1 slv1 mcv1 crd1 flSingle : BitVec 1)
    (tWays : QVec (BitVec 22) 4)
    (sA : DataCache.DCacheStageARec.qtype.interp)
    (sM : DataCache.DCacheMmuRspRec.qtype.interp)
    (sB : DataCache.DCacheStageBRec.qtype.interp) (ar : BitVec 32)
    (amo : BitVec 32) (abf amw scf : BitVec 1)
    (exA memA : BitVec 12) (mR : DataCache.DCacheMmuRsp.interp)
    (stD rD : BitVec 32) (flL : BitVec 7) (dW : QVec (BitVec 32) 4) :
    (DataCache.DataCacheStateRec.ofQ
      (DataCache.dcacheNextMod.eval (rst, (sA, sM, sB,
        (ar, av1, fw1, fc1, fs1, lr1, ms1, lv1, lc1, lw1, le1, lp1, ()), ()),
        (amo, abf, slv1, amw, scf, mcv1, crd1, ()), (exValid, exA, exReq, ()),
        (memValid, memStuck, memA, mR, ()), (wbValid, wbStuck, wbFire, stD, ()),
        (0#1, flSingle, flL, memCmdRdy, memRspV, rD, memRspE, ()),
        (dW, tWays, ()), ())).1).stageBMmu =
      DataCache.DCacheMmuRspRec.ofQ
        (if ((BitVec.ofBool (wbStuck == 0#1) &&&
              BitVec.ofBool ((slv1 ||| lv1) == 0#1)) != 0#1) = true
         then mR else sM) := by
  dsimp only [DataCache.dcacheNextMod, QCombModule.eval, DataCache.dcacheNextFn,
    DataCache.dcacheNextBody, DataCache.DataCacheStateRec.ofQ, DataCache.DCacheNextIn,
    DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut, DataCache.DCacheNextOutRec.qtype,
    DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype, DataCache.DCacheCtrl,
    DataCache.DCacheCtrlRec.qtype, DataCache.DCacheWbInternal,
    DataCache.DCacheWbInternalRec.qtype, DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype,
    DataCache.DCacheWbCtrlIn, DataCache.DCacheWbCtrlInRec.qtype,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QFns.interp, QEExpr.interp,
    QExpr.interp, QUnop.interp, QBinop.interp, QExpr.btrue, QExpr.bfalse, QType.default,
    QType.defaultStruct]
  rfl

private theorem dcacheNext_stageB_eval
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (exReq : Lsu.LsuDcReq.interp)
    (av1 fw1 : BitVec 1) (fc1 : BitVec 8) (fs1 lr1 ms1 lv1 : BitVec 1)
    (lc1 : BitVec 3) (lw1 : BitVec 4) (le1 lp1 slv1 mcv1 crd1 flSingle : BitVec 1)
    (tWays : QVec (BitVec 22) 4)
    (sA : DataCache.DCacheStageARec.qtype.interp)
    (sM : DataCache.DCacheMmuRspRec.qtype.interp)
    (w_ : ((QType.bits 32).array 4).interp) (rq : Lsu.LsuDcReqRec.qtype.interp)
    (te cl : BitVec 4) (un : BitVec 1) (wh mk : BitVec 4) (ar : BitVec 32)
    (amo : BitVec 32) (abf amw scf : BitVec 1)
    (exA memA : BitVec 12) (mR : DataCache.DCacheMmuRsp.interp)
    (stD rD : BitVec 32) (flL : BitVec 7) (dW : QVec (BitVec 32) 4) :
    (DataCache.DataCacheStateRec.ofQ
      (DataCache.dcacheNextMod.eval (rst, (sA, sM, (w_, rq, te, cl, un, wh, mk, ()),
        (ar, av1, fw1, fc1, fs1, lr1, ms1, lv1, lc1, lw1, le1, lp1, ()), ()),
        (amo, abf, slv1, amw, scf, mcv1, crd1, ()), (exValid, exA, exReq, ()),
        (memValid, memStuck, memA, mR, ()), (wbValid, wbStuck, wbFire, stD, ()),
        (0#1, flSingle, flL, memCmdRdy, memRspV, rD, memRspE, ()),
        (dW, tWays, ()), ())).1).stageB =
      DataCache.DCacheStageBRec.ofQ
        (if (BitVec.ofBool (wbStuck == 0#1) != 0#1) = true then
          let refillWr := lv1 &&& memRspV
          let cWr := wbValid &&& (BitVec.ofBool (sM.2.1 == 0#1) &&& (rq.1 &&&
            (BitVec.ofBool (BitVec.ofBool (wh == 0#4) == 0#1) &&& (BitVec.ofBool (amw == 0#1) &&&
              (BitVec.ofBool (scf == 0#1) &&& BitVec.ofBool (abf == 0#1))))))
          let dWrV := refillWr ||| cWr
          let dWrW := if (refillWr != 0#1) = true then lw1 else wh
          let dWrA := if (refillWr != 0#1) = true then
              BitVec.cast (by decide : 7 + 3 = 10) (sM.1.extractLsb' 5 7 ++ lc1)
            else sM.1.extractLsb' 2 10
          let dWrM := if (refillWr != 0#1) = true then 0xF#4 else mk
          let colA := dWrV &&& (BitVec.ofBool (dWrA == memA.extractLsb' 2 10) &&&
            BitVec.ofBool (BitVec.ofBool ((sA.2.1 &&& dWrM) == 0#4) == 0#1))
          let sACols := sA.2.2.1 ||| (if (colA != 0#1) = true then dWrW else 0#4)
          let wh4 := (CacheCommon.wayHits4 (var := QType.interp) (fn := QType.interpFn)
            (.var tWays) (.var (mR.1.extractLsb' 12 20))).interp
          let te4 := (CacheCommon.wayTagErrors4 (var := QType.interp) (fn := QType.interpFn)
            (.var tWays)).interp
          let unal := (Lsu.lsuIsMisaligned (var := QType.interp) (fn := QType.interpFn)
            (.var (memA.extractLsb' 0 2)) (.var sA.1.2.1)).interp
          (dW, sA.1, te4, sACols, unal, wh4, sA.2.1, ())
        else (w_, rq, te, cl, un, wh, mk, ())) := by
  dsimp only [DataCache.dcacheNextMod, QCombModule.eval, DataCache.dcacheNextFn,
    DataCache.dcacheNextBody, DataCache.DataCacheStateRec.ofQ, DataCache.DCacheNextIn,
    DataCache.DCacheNextInRec.qtype, DataCache.DCacheNextOut, DataCache.DCacheNextOutRec.qtype,
    DataCache.DataCacheState, DataCache.DataCacheStateRec.qtype, DataCache.DCacheStageA,
    DataCache.DCacheStageARec.qtype, DataCache.DCacheStageB, DataCache.DCacheStageBRec.qtype,
    DataCache.DCacheCtrl, DataCache.DCacheCtrlRec.qtype, DataCache.DCacheMmuRsp,
    DataCache.DCacheMmuRspRec.qtype, DataCache.DCacheWbInternal,
    DataCache.DCacheWbInternalRec.qtype,
    DataCache.DCacheMemIn, DataCache.DCacheMemInRec.qtype, DataCache.DCacheWbCtrlIn,
    DataCache.DCacheWbCtrlInRec.qtype, DataCache.DCacheFlushMemIn,
    DataCache.DCacheFlushMemInRec.qtype, DataCache.DCacheSramRdIn,
    DataCache.DCacheSramRdInRec.qtype, Lsu.LsuDcReq, Lsu.LsuDcReqRec.qtype,
    CacheCommon.victimWayMask4, CacheCommon.dcacheCfg, QPath.get, QPath.upd, QType.structGetAt,
    QType.structUpdAt, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
  rfl

public section

/-- `DataCache.dcacheNextMod` data-independence (post-flush bare M-mode):
preserves `DCacheCtrlPubEq`, produces identical `dcacheTags` SRAM commands, preserves `stageA`
agreement when `ex` is a memory op (or held), and preserves `stageBMmu`/`DCacheStageBPubEq`
whenever `wb'` is a memory op or `loaderValid' = 1#1`. -/
private theorem dcacheNext_pubEq
    {dc₁ dc₂ : DataCache.DataCacheState.interp}
    (hCtrl : DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ dc₁).ctrl
                             (DataCache.DataCacheStateRec.ofQ dc₂).ctrl)
    (hFlDone : (DataCache.DataCacheStateRec.ofQ dc₁).ctrl.flusherCounter.extractLsb' 7 1 = 1#1)
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (exReq : Lsu.LsuDcReq.interp)
    (exAddrLo₁ exAddrLo₂ memAddrLo₁ memAddrLo₂ : BitVec 12)
    (mmuRsp₁ mmuRsp₂ : DataCache.DCacheMmuRsp.interp)
    (wbStD₁ wbStD₂ rspD₁ rspD₂ : BitVec 32)
    (wbComb₁ wbComb₂ : DataCache.DCacheWbInternal.interp)
    (dWays₁ dWays₂ : QVec (BitVec 32) 4) (tWays : QVec (BitVec 22) 4)
    (hWbComb : wbComb₁.2.2.1 = wbComb₂.2.2.1 ∧ wbComb₁.2.2.2.2.2.1 = wbComb₂.2.2.2.2.2.1 ∧
               wbComb₁.2.2.2.2.2.2.1 = wbComb₂.2.2.2.2.2.2.1 ∧
               (wbComb₁.2.2.1 = 1#1 → wbValid = 1#1) ∧
               (wbValid = 1#1 → wbComb₁.2.1 = wbComb₂.2.1 ∧
                 wbComb₁.2.2.2.1 = wbComb₂.2.2.2.1 ∧ wbComb₁.2.2.2.2.1 = wbComb₂.2.2.2.2.1))
    (hExAddr : exValid = 1#1 → exAddrLo₁ = exAddrLo₂)
    (hMem : memValid = 1#1 →
      (DataCache.DataCacheStateRec.ofQ dc₁).stageA =
        (DataCache.DataCacheStateRec.ofQ dc₂).stageA ∧
      memAddrLo₁ = memAddrLo₂ ∧ mmuRsp₁ = mmuRsp₂)
    (hWbMmu : wbValid = 1#1 ∨ (DataCache.DataCacheStateRec.ofQ dc₁).ctrl.loaderValid = 1#1 →
      (DataCache.DataCacheStateRec.ofQ dc₁).stageBMmu =
        (DataCache.DataCacheStateRec.ofQ dc₂).stageBMmu)
    (hWbStageB : wbValid = 1#1 →
      DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ dc₁).stageB
                        (DataCache.DataCacheStateRec.ofQ dc₂).stageB)
    (flLine₁ flLine₂ : BitVec 7) (flSingle : BitVec 1) :
    let in₁ : DataCache.DCacheNextIn.interp :=
      (rst, dc₁, wbComb₁, (exValid, exAddrLo₁, exReq, ()),
       (memValid, memStuck, memAddrLo₁, mmuRsp₁, ()),
       (wbValid, wbStuck, wbFire, wbStD₁, ()),
       (0#1, flSingle, flLine₁, memCmdRdy, memRspV, rspD₁, memRspE, ()), (dWays₁, tWays, ()), ())
    let in₂ : DataCache.DCacheNextIn.interp :=
      (rst, dc₂, wbComb₂, (exValid, exAddrLo₂, exReq, ()),
       (memValid, memStuck, memAddrLo₂, mmuRsp₂, ()),
       (wbValid, wbStuck, wbFire, wbStD₂, ()),
       (0#1, flSingle, flLine₂, memCmdRdy, memRspV, rspD₂, memRspE, ()), (dWays₂, tWays, ()), ())
    let r₁ := DataCache.dcacheNextMod.eval in₁
    let r₂ := DataCache.dcacheNextMod.eval in₂
    DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl
                    (DataCache.DataCacheStateRec.ofQ r₂.1).ctrl ∧
    (∀ w : Fin 4, RamCmdPubEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
    (((memStuck = 0#1 ∧ exValid = 1#1) ∨ (memStuck = 1#1 ∧ memValid = 1#1)) →
      (DataCache.DataCacheStateRec.ofQ r₁.1).stageA =
        (DataCache.DataCacheStateRec.ofQ r₂.1).stageA) ∧
    (((wbStuck = 0#1 ∧ memValid = 1#1) ∨ (wbStuck = 1#1 ∧ wbValid = 1#1) ∨
      (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl.loaderValid = 1#1) →
      (DataCache.DataCacheStateRec.ofQ r₁.1).stageBMmu =
        (DataCache.DataCacheStateRec.ofQ r₂.1).stageBMmu) ∧
    (((wbStuck = 0#1 ∧ memValid = 1#1) ∨ (wbStuck = 1#1 ∧ wbValid = 1#1)) →
      DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).stageB
                        (DataCache.DataCacheStateRec.ofQ r₂.1).stageB) := by
  rcases dc₁ with ⟨sA1, sM1, ⟨w1, rq1, te1, cl1, un1, wh1, mk1, ⟨⟩⟩,
                   ⟨ar1, av1, fw1, fc1, fs1, lr1, ms1, lv1, lc1, lw1, le1, lp1, ⟨⟩⟩, ⟨⟩⟩
  rcases dc₂ with ⟨sA2, sM2, ⟨w2, rq2, te2, cl2, un2, wh2, mk2, ⟨⟩⟩,
                   ⟨ar2, av2, fw2, fc2, fs2, lr2, ms2, lv2, lc2, lw2, le2, lp2, ⟨⟩⟩, ⟨⟩⟩
  rcases wbComb₁ with ⟨amo1, abf1, slv1, amw1, scf1, mcv1, crd1, ⟨⟩⟩
  rcases wbComb₂ with ⟨amo2, abf2, slv2, amw2, scf2, mcv2, crd2, ⟨⟩⟩
  rcases hCtrl with ⟨hAv, hFw, hFc, hFs, hLr, hMs, hLv, hLc, hLw, hLe, hLp⟩
  rcases hWbComb with ⟨hSlv, hMcv, hCrd, hSlvWb, hWbC⟩
  dsimp only [DataCache.DataCacheStateRec.ofQ, DataCache.DCacheCtrlRec.ofQ,
    DataCache.DCacheStageBRec.ofQ, DataCache.DCacheMmuRspRec.ofQ, DCacheStageBPubEq]
    at hAv hFw hFc hFs hLr hMs hLv hLc hLw hLe hLp hSlv hMcv hCrd hSlvWb hWbC
      hFlDone hMem hWbMmu hWbStageB
  subst hAv; subst hFw; subst hFc; subst hFs; subst hLr; subst hMs
  subst hLv; subst hLc; subst hLw; subst hLe; subst hLp
  subst hSlv; subst hMcv; subst hCrd
  have hFlAct0 : BitVec.ofBool (fc1.extractLsb' 7 1 == 0#1) = 0#1 := by rw [hFlDone]; decide
  have hDW :
      let refillWr := lv1 &&& memRspV
      let cWr1 := wbValid &&& (BitVec.ofBool (sM1.2.1 == 0#1) &&& (rq1.1 &&&
        (BitVec.ofBool (BitVec.ofBool (wh1 == 0#4) == 0#1) &&& (BitVec.ofBool (amw1 == 0#1) &&&
          (BitVec.ofBool (scf1 == 0#1) &&& BitVec.ofBool (abf1 == 0#1))))))
      let cWr2 := wbValid &&& (BitVec.ofBool (sM2.2.1 == 0#1) &&& (rq2.1 &&&
        (BitVec.ofBool (BitVec.ofBool (wh2 == 0#4) == 0#1) &&& (BitVec.ofBool (amw2 == 0#1) &&&
          (BitVec.ofBool (scf2 == 0#1) &&& BitVec.ofBool (abf2 == 0#1))))))
      (refillWr ||| cWr1) = (refillWr ||| cWr2) ∧
      ((refillWr ||| cWr1) = 1#1 →
        (if (refillWr != 0#1) = true then lw1 else wh1) =
          (if (refillWr != 0#1) = true then lw1 else wh2) ∧
        (if (refillWr != 0#1) = true then
          BitVec.cast (by decide : 7 + 3 = 10) (sM1.1.extractLsb' 5 7 ++ lc1)
          else sM1.1.extractLsb' 2 10) =
        (if (refillWr != 0#1) = true then
          BitVec.cast (by decide : 7 + 3 = 10) (sM2.1.extractLsb' 5 7 ++ lc1)
          else sM2.1.extractLsb' 2 10) ∧
        (if (refillWr != 0#1) = true then 0xF#4 else mk1) =
          (if (refillWr != 0#1) = true then 0xF#4 else mk2)) := by
    rcases bv1_cases wbValid with rfl | rfl
    · refine ⟨by simp, fun h => ?_⟩
      have hRef1 : (lv1 &&& memRspV) = 1#1 := by simpa using h
      have hLv1 : lv1 = 1#1 := ((bv1_and_eq_one_iff _ _).mp hRef1).1
      have hM := hWbMmu (Or.inr hLv1)
      have hPa : sM1.1 = sM2.1 := congrArg DataCache.DCacheMmuRspRec.physicalAddress hM
      simp [hRef1, hPa]
    · have hM := hWbMmu (Or.inl rfl)
      obtain ⟨hRq, _, _, _, hWh, hMk⟩ := hWbStageB rfl
      obtain ⟨hAbf, hAmw, hScf⟩ := hWbC rfl
      have hPa : sM1.1 = sM2.1 := congrArg DataCache.DCacheMmuRspRec.physicalAddress hM
      have hIo : sM1.2.1 = sM2.2.1 := congrArg DataCache.DCacheMmuRspRec.isIoAccess hM
      have hWr : rq1.1 = rq2.1 := congrArg Lsu.LsuDcReqRec.wr hRq
      subst hAbf; subst hAmw; subst hScf; subst hWh; subst hMk
      simp [hPa, hIo, hWr]
  have hWrCol : ∀ (addr : BitVec 10) (mask : BitVec 4),
      let refillWr := lv1 &&& memRspV
      let cWr1 := wbValid &&& (BitVec.ofBool (sM1.2.1 == 0#1) &&& (rq1.1 &&&
        (BitVec.ofBool (BitVec.ofBool (wh1 == 0#4) == 0#1) &&& (BitVec.ofBool (amw1 == 0#1) &&&
          (BitVec.ofBool (scf1 == 0#1) &&& BitVec.ofBool (abf1 == 0#1))))))
      let cWr2 := wbValid &&& (BitVec.ofBool (sM2.2.1 == 0#1) &&& (rq2.1 &&&
        (BitVec.ofBool (BitVec.ofBool (wh2 == 0#4) == 0#1) &&& (BitVec.ofBool (amw2 == 0#1) &&&
          (BitVec.ofBool (scf2 == 0#1) &&& BitVec.ofBool (abf2 == 0#1))))))
      let wv1 := refillWr ||| cWr1; let wv2 := refillWr ||| cWr2
      let ww1 := if (refillWr != 0#1) = true then lw1 else wh1
      let ww2 := if (refillWr != 0#1) = true then lw1 else wh2
      let wa1 := if (refillWr != 0#1) = true then
          BitVec.cast (by decide : 7 + 3 = 10) (sM1.1.extractLsb' 5 7 ++ lc1)
          else sM1.1.extractLsb' 2 10
      let wa2 := if (refillWr != 0#1) = true then
          BitVec.cast (by decide : 7 + 3 = 10) (sM2.1.extractLsb' 5 7 ++ lc1)
          else sM2.1.extractLsb' 2 10
      let wm1 := if (refillWr != 0#1) = true then 0xF#4 else mk1
      let wm2 := if (refillWr != 0#1) = true then 0xF#4 else mk2
      (if ((wv1 &&& (BitVec.ofBool (wa1 == addr) &&&
            BitVec.ofBool (BitVec.ofBool ((mask &&& wm1) == 0#4) == 0#1))) != 0#1) = true
        then ww1 else 0#4) =
      (if ((wv2 &&& (BitVec.ofBool (wa2 == addr) &&&
            BitVec.ofBool (BitVec.ofBool ((mask &&& wm2) == 0#4) == 0#1))) != 0#1) = true
        then ww2 else 0#4) := by
    intro addr mask
    dsimp only
    rcases hDW with ⟨hWv, hWp⟩
    rw [← hWv]
    rcases bv1_cases ((lv1 &&& memRspV) ||| (wbValid &&& (BitVec.ofBool (sM1.2.1 == 0#1) &&&
      (rq1.1 &&& (BitVec.ofBool (BitVec.ofBool (wh1 == 0#4) == 0#1) &&&
        (BitVec.ofBool (amw1 == 0#1) &&&
        (BitVec.ofBool (scf1 == 0#1) &&& BitVec.ofBool (abf1 == 0#1)))))))) with h0 | h1
    · rw [h0]; simp
    · obtain ⟨hW, hA, hM⟩ := hWp h1
      rw [h1, hW, hA, hM]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `DCacheCtrlPubEq`
    have hLrSc :
        (if ((wbValid &&& (wbFire &&& BitVec.ofBool (abf1 == 0#1))) != 0#1) = true then
          BitVec.ofBool (rq1.1 == 0#1) &&& (rq1.2.2.1 ||| lr1) else lr1) =
        (if ((wbValid &&& (wbFire &&& BitVec.ofBool (abf2 == 0#1))) != 0#1) = true then
          BitVec.ofBool (rq2.1 == 0#1) &&& (rq2.2.2.1 ||| lr1) else lr1) := by
      rcases bv1_cases wbValid with rfl | rfl
      · simp
      · obtain ⟨hRq, _⟩ := hWbStageB rfl
        obtain ⟨hAbf, _⟩ := hWbC rfl
        have h1 : rq1.1 = rq2.1 := congrArg Lsu.LsuDcReqRec.wr hRq
        have h2 : rq1.2.2.1 = rq2.2.2.1 := congrArg Lsu.LsuDcReqRec.isLrsc hRq
        rw [hAbf, h1, h2]
    have h1 := dcacheNext_ctrl_eval rst exValid memValid memStuck wbValid wbStuck wbFire
      memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 flSingle tWays
      sA1 sM1 (w1, rq1, te1, cl1, un1, wh1, mk1, ()) ar1
      (amo1, abf1, slv1, amw1, scf1, mcv1, crd1, ()) exAddrLo₁ memAddrLo₁ mmuRsp₁
      wbStD₁ rspD₁ flLine₁ dWays₁
    have h2 := dcacheNext_ctrl_eval rst exValid memValid memStuck wbValid wbStuck wbFire
      memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 flSingle tWays
      sA2 sM2 (w2, rq2, te2, cl2, un2, wh2, mk2, ()) ar2
      (amo2, abf2, slv1, amw2, scf2, mcv1, crd1, ()) exAddrLo₂ memAddrLo₂ mmuRsp₂
      wbStD₂ rspD₂ flLine₂ dWays₂
    dsimp only [DCacheCtrlPubEq]
    refine ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm,
      h1.2.2.1.trans h2.2.2.1.symm,
      h1.2.2.2.1.trans h2.2.2.2.1.symm,
      h1.2.2.2.2.1.trans (by rw [hLrSc]; exact h2.2.2.2.2.1.symm),
      h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm,
      h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1.symm,
      h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1.symm,
      h1.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.1.symm,
      h1.2.2.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.2.2.1.symm,
      h1.2.2.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2.2.2.symm⟩
  · -- 2. `RamCmdPubEq` on all 4 `dcacheTags` SRAM commands
    intro w
    have hTagEn : ∀ (b : BitVec 1),
        (((lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3)) |||
          (BitVec.ofBool (fc1.extractLsb' 7 1 == 0#1) &&& b)) =
        ((lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3)) := by
      intro b; rw [hFlAct0]; simp
    have hWay : ∀ (j : Nat),
        let ldrDone := (lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3)
        let tw := if (ldrDone != 0#1) = true then lw1 else 0xF#4
        let ta1 := if (ldrDone != 0#1) = true then sM1.1.extractLsb' 5 7 else fc1.extractLsb' 0 7
        let ta2 := if (ldrDone != 0#1) = true then sM2.1.extractLsb' 5 7 else fc1.extractLsb' 0 7
        let td1 := BitVec.cast (by decide : 20 + (1 + 1) = 22) (sM1.1.extractLsb' 12 20 ++
          BitVec.cast (by decide : 1 + 1 = 2) ((le1 ||| (memRspV &&& memRspE)) ++ ldrDone))
        let td2 := BitVec.cast (by decide : 20 + (1 + 1) = 22) (sM2.1.extractLsb' 12 20 ++
          BitVec.cast (by decide : 1 + 1 = 2) ((le1 ||| (memRspV &&& memRspE)) ++ ldrDone))
        RamCmdPubEq
          ((ldrDone &&& tw.extractLsb' j 1, 0#0, ta1, td1, ()),
           (exValid &&& BitVec.ofBool (memStuck == 0#1), exAddrLo₁.extractLsb' 5 7, ()), ())
          ((ldrDone &&& tw.extractLsb' j 1, 0#0, ta2, td2, ()),
           (exValid &&& BitVec.ofBool (memStuck == 0#1), exAddrLo₂.extractLsb' 5 7, ()), ()) := by
      intro j
      refine ⟨rfl, fun hWr => ?_, rfl, fun hRd => ?_⟩
      · have hLdr : ((lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3)) = 1#1 :=
          ((bv1_and_eq_one_iff _ _).mp hWr).1
        have hLv1 : lv1 = 1#1 := ((bv1_and_eq_one_iff _ _).mp
          ((bv1_and_eq_one_iff _ _).mp hLdr).1).1
        have hM := hWbMmu (Or.inr hLv1)
        have hPa : sM1.1 = sM2.1 := congrArg DataCache.DCacheMmuRspRec.physicalAddress hM
        exact ⟨rfl, by
          change (if (((lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3)) != 0#1) = true
                  then sM1.1.extractLsb' 5 7 else fc1.extractLsb' 0 7) =
                 (if (((lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3)) != 0#1) = true
                  then sM2.1.extractLsb' 5 7 else fc1.extractLsb' 0 7)
          rw [hPa], by
          change BitVec.cast (by decide : 20 + (1 + 1) = 22) (sM1.1.extractLsb' 12 20 ++
              BitVec.cast (by decide : 1 + 1 = 2) ((le1 ||| (memRspV &&& memRspE)) ++
                ((lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3)))) =
            BitVec.cast (by decide : 20 + (1 + 1) = 22) (sM2.1.extractLsb' 12 20 ++
              BitVec.cast (by decide : 1 + 1 = 2) ((le1 ||| (memRspV &&& memRspE)) ++
                ((lv1 &&& memRspV) &&& BitVec.ofBool (lc1 == 7#3))))
          rw [hPa]⟩
      · have hEx1 : exValid = 1#1 := ((bv1_and_eq_one_iff _ _).mp hRd).1
        exact congrArg (fun a : BitVec 12 => a.extractLsb' 5 7) (hExAddr hEx1)
    rw [dcacheNext_tagCmds_eval rst exValid memValid memStuck wbValid wbStuck wbFire
          memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 flSingle
          tWays hFlAct0 sA1 sM1 (w1, rq1, te1, cl1, un1, wh1, mk1, ()) ar1
          (amo1, abf1, slv1, amw1, scf1, mcv1, crd1, ()) exAddrLo₁ memAddrLo₁ mmuRsp₁
          wbStD₁ rspD₁ flLine₁ dWays₁,
        dcacheNext_tagCmds_eval rst exValid memValid memStuck wbValid wbStuck wbFire
          memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 flSingle
          tWays hFlAct0 sA2 sM2 (w2, rq2, te2, cl2, un2, wh2, mk2, ()) ar2
          (amo2, abf2, slv1, amw2, scf2, mcv1, crd1, ()) exAddrLo₂ memAddrLo₂ mmuRsp₂
          wbStD₂ rspD₂ flLine₂ dWays₂]
    rcases w with ⟨wv, hw⟩
    match wv, hw with
    | 0, _ => exact hWay 0
    | 1, _ => exact hWay 1
    | 2, _ => exact hWay 2
    | 3, _ => exact hWay 3
  · -- 3. `stageA` agreement
    intro hCase
    have hA1 := dcacheNext_stageA_eval rst exValid memValid memStuck wbValid wbStuck wbFire
      memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 slv1 mcv1 crd1
      flSingle tWays sA1 sM1 w1 rq1 te1 cl1 un1 wh1 mk1 ar1 amo1 abf1 amw1 scf1 exAddrLo₁
      memAddrLo₁ mmuRsp₁ wbStD₁ rspD₁ flLine₁ dWays₁
    have hA2 := dcacheNext_stageA_eval rst exValid memValid memStuck wbValid wbStuck wbFire
      memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 slv1 mcv1 crd1
      flSingle tWays sA2 sM2 w2 rq2 te2 cl2 un2 wh2 mk2 ar2 amo2 abf2 amw2 scf2 exAddrLo₂
      memAddrLo₂ mmuRsp₂ wbStD₂ rspD₂ flLine₂ dWays₂
    rw [hA1, hA2]
    rcases hCase with ⟨hMs0, hEx1⟩ | ⟨hMs1, hMem1⟩
    · subst hMs0
      have hEa := hExAddr hEx1
      subst hEa
      have hCol := hWrCol (exAddrLo₁.extractLsb' 2 10)
        ((if (exReq.2.1.extractLsb' 1 1 != 0#1) = true then 15#4
          else if (exReq.2.1.extractLsb' 0 1 != 0#1) = true then 3#4 else 1#4) <<<
          (BitVec.setWidth 4 (exAddrLo₁.extractLsb' 0 2)).toNat)
      simp only [show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide, ↓reduceIte, hCol]
    · subst hMs1
      simp only [show (BitVec.ofBool (1#1 == 0#1) != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact (hMem hMem1).1
  · -- 4. `stageBMmu` agreement
    have hM1 := dcacheNext_stageBMmu_eval rst exValid memValid memStuck wbValid wbStuck wbFire
      memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 slv1 mcv1 crd1
      flSingle tWays sA1 sM1 (w1, rq1, te1, cl1, un1, wh1, mk1, ()) ar1 amo1 abf1 amw1 scf1
      exAddrLo₁ memAddrLo₁ mmuRsp₁ wbStD₁ rspD₁ flLine₁ dWays₁
    have hM2 := dcacheNext_stageBMmu_eval rst exValid memValid memStuck wbValid wbStuck wbFire
      memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 slv1 mcv1 crd1
      flSingle tWays sA2 sM2 (w2, rq2, te2, cl2, un2, wh2, mk2, ()) ar2 amo2 abf2 amw2 scf2
      exAddrLo₂ memAddrLo₂ mmuRsp₂ wbStD₂ rspD₂ flLine₂ dWays₂
    intro hCase
    refine hM1.trans (Eq.trans ?_ hM2.symm)
    rcases hCase with ⟨hWs0, hMem1⟩ | ⟨hWs1, hWb1⟩ | hLdr'
    · subst hWs0
      obtain ⟨_, _, hMm⟩ := hMem hMem1
      subst hMm
      rcases bv1_cases (slv1 ||| lv1) with h0 | h1
      · rw [h0]; simp
      · have hM := hWbMmu (by
          rcases bv1_cases lv1 with hL0 | hL1
          · rw [hL0, bv1_or_zero] at h1; exact Or.inl (hSlvWb h1)
          · exact Or.inr hL1)
        rw [h1]
        simp only [show (BitVec.ofBool (0#1 == 0#1) &&& BitVec.ofBool (1#1 == 0#1) != 0#1) = false
          by decide, Bool.false_eq_true, ↓reduceIte]
        exact hM
    · subst hWs1
      simp only [show (BitVec.ofBool (1#1 == 0#1) &&& BitVec.ofBool ((slv1 ||| lv1) == 0#1) != 0#1)
        = false by rcases bv1_cases (slv1 ||| lv1) with h | h <;> simp [h],
        Bool.false_eq_true, ↓reduceIte]
      exact hWbMmu (Or.inl hWb1)
    · have hDef := (dcacheNext_ctrl_eval rst exValid memValid memStuck wbValid wbStuck wbFire
        memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 flSingle tWays
        sA1 sM1 (w1, rq1, te1, cl1, un1, wh1, mk1, ()) ar1
        (amo1, abf1, slv1, amw1, scf1, mcv1, crd1, ()) exAddrLo₁ memAddrLo₁ mmuRsp₁
        wbStD₁ rspD₁ flLine₁ dWays₁).2.2.2.2.2.2.1
      have hLdr'' : (BitVec.ofBool ((rst ||| ((lv1 &&& memRspV) &&&
          BitVec.ofBool (lc1 == 7#3))) == 0#1) &&& (slv1 ||| lv1)) = 1#1 := hDef.symm.trans hLdr'
      have hOr1 : (slv1 ||| lv1) = 1#1 := ((bv1_and_eq_one_iff _ _).mp hLdr'').2
      have hM := hWbMmu (by
        rcases bv1_cases lv1 with hL0 | hL1
        · rw [hL0, bv1_or_zero] at hOr1; exact Or.inl (hSlvWb hOr1)
        · exact Or.inr hL1)
      rw [hOr1]
      simp only [show (BitVec.ofBool (wbStuck == 0#1) &&& BitVec.ofBool (1#1 == 0#1) != 0#1)
        = false by rcases bv1_cases wbStuck with rfl | rfl <;> decide,
        Bool.false_eq_true, ↓reduceIte]
      exact hM
  · -- 5. `DCacheStageBPubEq stageB` agreement
    have hB1 := dcacheNext_stageB_eval rst exValid memValid memStuck wbValid wbStuck wbFire
      memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 slv1 mcv1 crd1
      flSingle tWays sA1 sM1 w1 rq1 te1 cl1 un1 wh1 mk1 ar1 amo1 abf1 amw1 scf1
      exAddrLo₁ memAddrLo₁ mmuRsp₁ wbStD₁ rspD₁ flLine₁ dWays₁
    have hB2 := dcacheNext_stageB_eval rst exValid memValid memStuck wbValid wbStuck wbFire
      memCmdRdy memRspV memRspE exReq av1 fw1 fc1 fs1 lr1 ms1 lv1 lc1 lw1 le1 lp1 slv1 mcv1 crd1
      flSingle tWays sA2 sM2 w2 rq2 te2 cl2 un2 wh2 mk2 ar2 amo2 abf2 amw2 scf2
      exAddrLo₂ memAddrLo₂ mmuRsp₂ wbStD₂ rspD₂ flLine₂ dWays₂
    intro hCase
    rw [hB1, hB2]
    rcases hCase with ⟨hWs0, hMem1⟩ | ⟨hWs1, hWb1⟩
    · subst hWs0
      obtain ⟨hSa, hMa, hMm⟩ := hMem hMem1
      subst hMa; subst hMm
      have hSaEq : sA1 = sA2 := by
        have h := congrArg DataCache.DCacheStageARec.toQ hSa
        simpa [DataCache.DCacheStageARec.toQ_ofQ] using h
      subst hSaEq
      rcases sA1 with ⟨aRq1, aMk1, aCl1, ⟨⟩⟩
      have hCol := hWrCol (memAddrLo₁.extractLsb' 2 10) aMk1
      simp only [show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide, ↓reduceIte]
      dsimp only [DCacheStageBPubEq, DataCache.DCacheStageBRec.ofQ]
      exact ⟨rfl, rfl, congrArg (aCl1 ||| ·) hCol, rfl, rfl, rfl⟩
    · subst hWs1
      simp only [show (BitVec.ofBool (1#1 == 0#1) != 0#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact hWbStageB hWb1

/-- Write-only `RamCmd` agreement (`wr_en`, and `(wr_mask, wr_addr, wr_data)` when `wr_en = 1#1`):
preserves `(SyncRamState).mem` unconditionally, even when `rd_addr` differs! -/
@[expose] def RamCmdWrEq {a d m : Nat} (c₁ c₂ : (Ram1w1rsCmd a d m).interp) : Prop :=
  ramWrEn (ramCmdWr c₁) = ramWrEn (ramCmdWr c₂) ∧
  (ramWrEn (ramCmdWr c₁) = 1#1 →
    ramWrMask (ramCmdWr c₁) = ramWrMask (ramCmdWr c₂) ∧
    ramWrAddr (ramCmdWr c₁) = ramWrAddr (ramCmdWr c₂) ∧
    ramWrData (ramCmdWr c₁) = ramWrData (ramCmdWr c₂))

theorem syncRamStep_mem_eq_of_wrEq {a d m : Nat} {expandMask : BitVec m → BitVec d}
    {cmd₁ cmd₂ : (Ram1w1rsCmd a d m).interp} {s₁ s₂ s₁' s₂' : SramModel.SyncRamState a d}
    (hMem : s₁.mem = s₂.mem) (hWr : RamCmdWrEq cmd₁ cmd₂)
    (h1 : SyncRamStep expandMask cmd₁ s₁ s₁') (h2 : SyncRamStep expandMask cmd₂ s₂ s₂') :
    s₁'.mem = s₂'.mem := by
  rcases h1 with ⟨hm1, _, _⟩; rcases h2 with ⟨hm2, _, _⟩
  funext addr
  rw [hm1 addr, hm2 addr, hMem, ← hWr.1]
  rcases bv1_cases (ramWrEn (ramCmdWr cmd₁)) with h0 | h1e
  · simp [h0]
  · obtain ⟨hMk, hWa, hWd⟩ := hWr.2 h1e
    simp [h1e, hMk, hWa, hWd]

theorem syncRamStep_rdReg_eq_of_cmdPubEq {a d m : Nat} {expandMask : BitVec m → BitVec d}
    {cmd₁ cmd₂ : (Ram1w1rsCmd a d m).interp} {s₁ s₂ s₁' s₂' : SramModel.SyncRamState a d}
    (hMem : s₁.mem = s₂.mem)
    (hRdHold : ramRdEn (ramCmdRd cmd₁) = 0#1 → s₁.rdReg = s₂.rdReg)
    (hCmd : RamCmdPubEq cmd₁ cmd₂)
    (h1 : SyncRamStep expandMask cmd₁ s₁ s₁') (h2 : SyncRamStep expandMask cmd₂ s₂ s₂')
    (hRdw : isRdwHazard cmd₁ → s₁'.rdReg = s₂'.rdReg) :
    s₁'.rdReg = s₂'.rdReg := by
  rcases h1 with ⟨_, hr0_1, hr1_1⟩; rcases h2 with ⟨_, hr0_2, hr1_2⟩
  rcases hCmd with ⟨hWe, hWp, hRe, hRa⟩
  rcases bv1_cases (ramRdEn (ramCmdRd cmd₁)) with h0 | h1e
  · exact (hr0_1 h0).trans ((hRdHold h0).trans (hr0_2 (hRe.symm.trans h0)).symm)
  · have hRa' := hRa h1e
    by_cases hHz : ramWrEn (ramCmdWr cmd₁) = 1#1 ∧
        ramRdAddr (ramCmdRd cmd₁) = ramWrAddr (ramCmdWr cmd₁)
    · exact hRdw ⟨h1e, hHz.1, hHz.2⟩
    · have hHz2 : ¬(ramWrEn (ramCmdWr cmd₂) = 1#1 ∧
          ramRdAddr (ramCmdRd cmd₂) = ramWrAddr (ramCmdWr cmd₂)) := by
        intro ⟨hw2, ha2⟩
        have hw1 : ramWrEn (ramCmdWr cmd₁) = 1#1 := hWe.trans hw2
        obtain ⟨_, hWa, _⟩ := hWp hw1
        exact hHz ⟨hw1, hRa'.trans (ha2.trans hWa.symm)⟩
      rw [hr1_1 h1e hHz, hr1_2 (hRe.symm.trans h1e) hHz2, hMem, hRa']

end

private theorem dcacheNext_sameDc_diff_ex_tWays
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (dc : DataCache.DataCacheState.interp)
    (hFlDone : (DataCache.DataCacheStateRec.ofQ dc).ctrl.flusherCounter.extractLsb' 7 1 = 1#1)
    (wbc : DataCache.DCacheWbInternal.interp)
    (exReq : Lsu.LsuDcReq.interp) (exA₁ exA₂ memA : BitVec 12)
    (mmuRsp : DataCache.DCacheMmuRsp.interp) (wbStD rspD : BitVec 32)
    (flSingle : BitVec 1) (flLine : BitVec 7)
    (dWays : QVec (BitVec 32) 4) (tWays₁ tWays₂ : QVec (BitVec 22) 4) :
    let inA : DataCache.DCacheNextIn.interp :=
      (rst, dc, wbc, (exValid, exA₁, exReq, ()), (memValid, memStuck, memA, mmuRsp, ()),
       (wbValid, wbStuck, wbFire, wbStD, ()),
       (0#1, flSingle, flLine, memCmdRdy, memRspV, rspD, memRspE, ()), (dWays, tWays₁, ()), ())
    let inB : DataCache.DCacheNextIn.interp :=
      (rst, dc, wbc, (exValid, exA₂, exReq, ()), (memValid, memStuck, memA, mmuRsp, ()),
       (wbValid, wbStuck, wbFire, wbStD, ()),
       (0#1, flSingle, flLine, memCmdRdy, memRspV, rspD, memRspE, ()), (dWays, tWays₂, ()), ())
    let rA := DataCache.dcacheNextMod.eval inA
    let rB := DataCache.dcacheNextMod.eval inB
    DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ rA.1).ctrl
                    (DataCache.DataCacheStateRec.ofQ rB.1).ctrl ∧
    (∀ w : Fin 4, RamCmdWrEq (qvec4Get rA.2.1.2.1 w) (qvec4Get rB.2.1.2.1 w)) ∧
    ((exValid = 1#1 → exA₁ = exA₂) →
      ∀ w : Fin 4, RamCmdPubEq (qvec4Get rA.2.1.2.1 w) (qvec4Get rB.2.1.2.1 w)) ∧
    ((exA₁ = exA₂ ∨ memStuck = 1#1) →
      (DataCache.DataCacheStateRec.ofQ rA.1).stageA =
        (DataCache.DataCacheStateRec.ofQ rB.1).stageA) ∧
    (DataCache.DataCacheStateRec.ofQ rA.1).stageBMmu =
      (DataCache.DataCacheStateRec.ofQ rB.1).stageBMmu ∧
    ((tWays₁ = tWays₂ ∨ wbStuck = 1#1) →
      (DataCache.DataCacheStateRec.ofQ rA.1).stageB =
        (DataCache.DataCacheStateRec.ofQ rB.1).stageB) := by
  rcases dc with ⟨sA, sM, ⟨w_, rq, te, cl, un, wh, mk, ⟨⟩⟩,
                  ⟨ar, av, fw, fc, fs, lr, ms, lv, lc, lw, le, lp, ⟨⟩⟩, ⟨⟩⟩
  rcases wbc with ⟨amo, abf, slv, amw, scf, mcv, crd, ⟨⟩⟩
  have hFlAct0 : BitVec.ofBool (fc.extractLsb' 7 1 == 0#1) = 0#1 := by
    have hF : fc.extractLsb' 7 1 = 1#1 := hFlDone; rw [hF]; decide
  have hC1 := dcacheNext_ctrl_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp flSingle tWays₁
    sA sM (w_, rq, te, cl, un, wh, mk, ()) ar (amo, abf, slv, amw, scf, mcv, crd, ())
    exA₁ memA mmuRsp wbStD rspD flLine dWays
  have hC2 := dcacheNext_ctrl_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp flSingle tWays₂
    sA sM (w_, rq, te, cl, un, wh, mk, ()) ar (amo, abf, slv, amw, scf, mcv, crd, ())
    exA₂ memA mmuRsp wbStD rspD flLine dWays
  have hT1 := dcacheNext_tagCmds_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp flSingle tWays₁ hFlAct0
    sA sM (w_, rq, te, cl, un, wh, mk, ()) ar (amo, abf, slv, amw, scf, mcv, crd, ())
    exA₁ memA mmuRsp wbStD rspD flLine dWays
  have hT2 := dcacheNext_tagCmds_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp flSingle tWays₂ hFlAct0
    sA sM (w_, rq, te, cl, un, wh, mk, ()) ar (amo, abf, slv, amw, scf, mcv, crd, ())
    exA₂ memA mmuRsp wbStD rspD flLine dWays
  have hA1 := dcacheNext_stageA_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp slv mcv crd flSingle tWays₁
    sA sM w_ rq te cl un wh mk ar amo abf amw scf exA₁ memA mmuRsp wbStD rspD flLine dWays
  have hA2 := dcacheNext_stageA_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp slv mcv crd flSingle tWays₂
    sA sM w_ rq te cl un wh mk ar amo abf amw scf exA₂ memA mmuRsp wbStD rspD flLine dWays
  have hM1 := dcacheNext_stageBMmu_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp slv mcv crd flSingle tWays₁
    sA sM (w_, rq, te, cl, un, wh, mk, ()) ar amo abf amw scf
    exA₁ memA mmuRsp wbStD rspD flLine dWays
  have hM2 := dcacheNext_stageBMmu_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp slv mcv crd flSingle tWays₂
    sA sM (w_, rq, te, cl, un, wh, mk, ()) ar amo abf amw scf
    exA₂ memA mmuRsp wbStD rspD flLine dWays
  have hB1 := dcacheNext_stageB_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp slv mcv crd flSingle tWays₁
    sA sM w_ rq te cl un wh mk ar amo abf amw scf exA₁ memA mmuRsp wbStD rspD flLine dWays
  have hB2 := dcacheNext_stageB_eval rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq av fw fc fs lr ms lv lc lw le lp slv mcv crd flSingle tWays₂
    sA sM w_ rq te cl un wh mk ar amo abf amw scf exA₂ memA mmuRsp wbStD rspD flLine dWays
  dsimp only
  refine ⟨⟨hC1.1.trans hC2.1.symm, hC1.2.1.trans hC2.2.1.symm, hC1.2.2.1.trans hC2.2.2.1.symm,
      hC1.2.2.2.1.trans hC2.2.2.2.1.symm, hC1.2.2.2.2.1.trans hC2.2.2.2.2.1.symm,
      hC1.2.2.2.2.2.1.trans hC2.2.2.2.2.2.1.symm,
      hC1.2.2.2.2.2.2.1.trans hC2.2.2.2.2.2.2.1.symm,
      hC1.2.2.2.2.2.2.2.1.trans hC2.2.2.2.2.2.2.2.1.symm,
      hC1.2.2.2.2.2.2.2.2.1.trans hC2.2.2.2.2.2.2.2.2.1.symm,
      hC1.2.2.2.2.2.2.2.2.2.1.trans hC2.2.2.2.2.2.2.2.2.2.1.symm,
      hC1.2.2.2.2.2.2.2.2.2.2.trans hC2.2.2.2.2.2.2.2.2.2.2.symm⟩,
    fun w => ?_, fun hEx w => ?_, fun hOr => ?_, hM1.trans hM2.symm, fun hOr => ?_⟩
  · rw [hT1, hT2]
    rcases fin4_cases w with rfl | rfl | rfl | rfl <;> exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · rw [hT1, hT2]
    have hRd : exValid &&& BitVec.ofBool (memStuck == 0#1) = 1#1 →
        exA₁.extractLsb' 5 7 = exA₂.extractLsb' 5 7 := fun h =>
      congrArg (BitVec.extractLsb' 5 7) (hEx ((bv1_and_eq_one_iff _ _).mp h).1)
    rcases fin4_cases w with rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, hRd⟩
  · rw [hA1, hA2]
    rcases hOr with rfl | rfl
    · rfl
    · simp
  · rw [hB1, hB2]
    rcases hOr with rfl | rfl
    · rfl
    · simp

public section

/-- `DataCache.dcacheNextMod` with speculative-shadow tolerance. -/
theorem dcacheNext_pubEq_ns
    {dc₁ dc₂ : DataCache.DataCacheState.interp}
    (hCtrl : DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ dc₁).ctrl
                             (DataCache.DataCacheStateRec.ofQ dc₂).ctrl)
    (hFlDone : (DataCache.DataCacheStateRec.ofQ dc₁).ctrl.flusherCounter.extractLsb' 7 1 = 1#1)
    (rst exValid memValid memStuck wbValid wbStuck wbFire memCmdRdy memRspV memRspE : BitVec 1)
    (exReq : Lsu.LsuDcReq.interp)
    (exAddrLo₁ exAddrLo₂ memAddrLo₁ memAddrLo₂ : BitVec 12)
    (mmuRsp₁ mmuRsp₂ : DataCache.DCacheMmuRsp.interp)
    (wbStD₁ wbStD₂ rspD₁ rspD₂ : BitVec 32)
    (wbComb₁ wbComb₂ : DataCache.DCacheWbInternal.interp)
    (dWays₁ dWays₂ : QVec (BitVec 32) 4)
    (tWays₁ tWays₂ : QVec (BitVec 22) 4)
    (hTagWays : memValid = 1#1 → tWays₁ = tWays₂)
    (hWbComb : wbComb₁.2.2.1 = wbComb₂.2.2.1 ∧ wbComb₁.2.2.2.2.2.1 = wbComb₂.2.2.2.2.2.1 ∧
               wbComb₁.2.2.2.2.2.2.1 = wbComb₂.2.2.2.2.2.2.1 ∧
               (wbComb₁.2.2.1 = 1#1 → wbValid = 1#1) ∧
               (wbValid = 1#1 → wbComb₁.2.1 = wbComb₂.2.1 ∧
                 wbComb₁.2.2.2.1 = wbComb₂.2.2.2.1 ∧ wbComb₁.2.2.2.2.1 = wbComb₂.2.2.2.2.1))
    (hMem : memValid = 1#1 →
      (DataCache.DataCacheStateRec.ofQ dc₁).stageA =
        (DataCache.DataCacheStateRec.ofQ dc₂).stageA ∧
      memAddrLo₁ = memAddrLo₂ ∧ mmuRsp₁ = mmuRsp₂)
    (hWbMmu : wbValid = 1#1 ∨ (DataCache.DataCacheStateRec.ofQ dc₁).ctrl.loaderValid = 1#1 →
      (DataCache.DataCacheStateRec.ofQ dc₁).stageBMmu =
        (DataCache.DataCacheStateRec.ofQ dc₂).stageBMmu)
    (hWbStageB : wbValid = 1#1 →
      DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ dc₁).stageB
                        (DataCache.DataCacheStateRec.ofQ dc₂).stageB)
    (flLine₁ flLine₂ : BitVec 7) (flSingle : BitVec 1) :
    let in₁ : DataCache.DCacheNextIn.interp :=
      (rst, dc₁, wbComb₁, (exValid, exAddrLo₁, exReq, ()),
       (memValid, memStuck, memAddrLo₁, mmuRsp₁, ()),
       (wbValid, wbStuck, wbFire, wbStD₁, ()),
       (0#1, flSingle, flLine₁, memCmdRdy, memRspV, rspD₁, memRspE, ()), (dWays₁, tWays₁, ()), ())
    let in₂ : DataCache.DCacheNextIn.interp :=
      (rst, dc₂, wbComb₂, (exValid, exAddrLo₂, exReq, ()),
       (memValid, memStuck, memAddrLo₂, mmuRsp₂, ()),
       (wbValid, wbStuck, wbFire, wbStD₂, ()),
       (0#1, flSingle, flLine₂, memCmdRdy, memRspV, rspD₂, memRspE, ()), (dWays₂, tWays₂, ()), ())
    let r₁ := DataCache.dcacheNextMod.eval in₁
    let r₂ := DataCache.dcacheNextMod.eval in₂
    DCacheCtrlPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl
                    (DataCache.DataCacheStateRec.ofQ r₂.1).ctrl ∧
    (∀ w : Fin 4, RamCmdWrEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
    ((exValid = 1#1 → exAddrLo₁ = exAddrLo₂) →
      ∀ w : Fin 4, RamCmdPubEq (qvec4Get r₁.2.1.2.1 w) (qvec4Get r₂.2.1.2.1 w)) ∧
    (((memStuck = 0#1 ∧ exValid = 1#1 ∧ exAddrLo₁ = exAddrLo₂) ∨
      (memStuck = 1#1 ∧ memValid = 1#1)) →
      (DataCache.DataCacheStateRec.ofQ r₁.1).stageA =
        (DataCache.DataCacheStateRec.ofQ r₂.1).stageA) ∧
    (((wbStuck = 0#1 ∧ memValid = 1#1) ∨ (wbStuck = 1#1 ∧ wbValid = 1#1) ∨
      (DataCache.DataCacheStateRec.ofQ r₁.1).ctrl.loaderValid = 1#1) →
      (DataCache.DataCacheStateRec.ofQ r₁.1).stageBMmu =
        (DataCache.DataCacheStateRec.ofQ r₂.1).stageBMmu) ∧
    (((wbStuck = 0#1 ∧ memValid = 1#1) ∨ (wbStuck = 1#1 ∧ wbValid = 1#1)) →
      DCacheStageBPubEq (DataCache.DataCacheStateRec.ofQ r₁.1).stageB
                        (DataCache.DataCacheStateRec.ofQ r₂.1).stageB) := by
  have hMid := dcacheNext_pubEq hCtrl hFlDone rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE exReq exAddrLo₁ exAddrLo₁ memAddrLo₁ memAddrLo₂ mmuRsp₁ mmuRsp₂
    wbStD₁ wbStD₂ rspD₁ rspD₂ wbComb₁ wbComb₂ dWays₁ dWays₂ tWays₁ hWbComb (fun _ => rfl)
    hMem hWbMmu hWbStageB flLine₁ flLine₂ flSingle
  have hFlDone₂ :
      (DataCache.DataCacheStateRec.ofQ dc₂).ctrl.flusherCounter.extractLsb' 7 1 = 1#1 := by
    rw [← hCtrl.2.2.1]; exact hFlDone
  have hDiff := dcacheNext_sameDc_diff_ex_tWays rst exValid memValid memStuck wbValid wbStuck wbFire
    memCmdRdy memRspV memRspE dc₂ hFlDone₂ wbComb₂ exReq exAddrLo₁ exAddrLo₂ memAddrLo₂ mmuRsp₂
    wbStD₂ rspD₂ flSingle flLine₂ dWays₂ tWays₁ tWays₂
  obtain ⟨c1, d1⟩ := hMid; obtain ⟨c2, d2⟩ := hDiff
  refine ⟨⟨c1.1.trans c2.1, c1.2.1.trans c2.2.1, c1.2.2.1.trans c2.2.2.1,
      c1.2.2.2.1.trans c2.2.2.2.1, c1.2.2.2.2.1.trans c2.2.2.2.2.1,
      c1.2.2.2.2.2.1.trans c2.2.2.2.2.2.1, c1.2.2.2.2.2.2.1.trans c2.2.2.2.2.2.2.1,
      c1.2.2.2.2.2.2.2.1.trans c2.2.2.2.2.2.2.2.1,
      c1.2.2.2.2.2.2.2.2.1.trans c2.2.2.2.2.2.2.2.2.1,
      c1.2.2.2.2.2.2.2.2.2.1.trans c2.2.2.2.2.2.2.2.2.2.1,
      c1.2.2.2.2.2.2.2.2.2.2.trans c2.2.2.2.2.2.2.2.2.2.2⟩,
    fun w => ?_, fun hEx w => ?_, fun hOr => ?_,
    fun hOr => (d1.2.2.1 hOr).trans d2.2.2.2.1, fun hOr => ?_⟩
  · have h1 := d1.1 w; have h2 := d2.1 w
    exact ⟨h1.1.trans h2.1, fun hW => by
      obtain ⟨a1, b1, e1⟩ := h1.2.1 hW; obtain ⟨a2, b2, e2⟩ := h2.2 (h1.1.symm.trans hW)
      exact ⟨a1.trans a2, b1.trans b2, e1.trans e2⟩⟩
  · have h1 := d1.1 w; have h2 := d2.2.1 hEx w
    exact ⟨h1.1.trans h2.1, fun hW => by
      obtain ⟨a1, b1, e1⟩ := h1.2.1 hW; obtain ⟨a2, b2, e2⟩ := h2.2.1 (h1.1.symm.trans hW)
      exact ⟨a1.trans a2, b1.trans b2, e1.trans e2⟩,
      h1.2.2.1.trans h2.2.2.1, fun hR => (h1.2.2.2 hR).trans (h2.2.2.2 (h1.2.2.1.symm.trans hR))⟩
  · rcases hOr with ⟨hMs0, hEv1, hExEq⟩ | ⟨hMs1, hMv1⟩
    · exact (d1.2.1 (Or.inl ⟨hMs0, hEv1⟩)).trans (d2.2.2.1 (Or.inl hExEq))
    · exact (d1.2.1 (Or.inr ⟨hMs1, hMv1⟩)).trans (d2.2.2.1 (Or.inr hMs1))
  · have h1 := d1.2.2.2 hOr
    rcases hOr with ⟨_, hMv1⟩ | ⟨hWs1, _⟩
    · rw [← d2.2.2.2.2 (Or.inl (hTagWays hMv1))]; exact h1
    · rw [← d2.2.2.2.2 (Or.inr hWs1)]; exact h1

end

private theorem stageRegsStep_tuple_eval
    (rst dV dM exS exM exR mS mM mR wS wR wE : BitVec 1)
    (decPc decInst : BitVec 32) (decIsRvc : BitVec 1) (decCtrl : StageRegs.ExCtrl.interp)
    (ptwAddr : BitVec 32) (dcRef mmuClr : BitVec 1)
    (ev1 : BitVec 1) (ep1 ei1 : BitVec 32) (er1 : BitVec 1)
    (e1 : BitVec 3) (e2 e3 e4 e5 e6 e7 : BitVec 1) (e8 e9 e10 : BitVec 1) (e11 : BitVec 2)
    (erest : _)
    (mv1 : BitVec 1) (mp1 : BitVec 32) (mi1 : StageRegs.MemInstFieldsRec.qtype.interp)
    (mc1 : StageRegs.MemCtrlRec.qtype.interp)
    (wv1 : BitVec 1) (wp1 : BitVec 32) (wi1 : StageRegs.WbInstFieldsRec.qtype.interp)
    (wc1 : StageRegs.WbCtrlRec.qtype.interp)
    (psh1 : StageRegs.PtwDbusShareRec.qtype.interp)
    (ers1 ers2 mrs1 mrf msd msh wrf wsd rs1 rs2 alu sh sd mRf : BitVec 32)
    (mbd brDo : BitVec 1) (mbh brHi : BitVec 31) :
    let ec : StageRegs.ExCtrlRec.qtype.interp :=
      (((e1, e2, e3, e4, e5, e6, e7, ()), e8, e9, e10, e11, ()), erest)
    let exV' := if (rst != 0#1) = true then 0#1
      else if (BitVec.ofBool (exS == 0#1) != 0#1) = true then dV &&& dM
      else BitVec.ofBool (exR == 0#1) &&& ev1
    let memV' := if (rst != 0#1) = true then 0#1
      else if (BitVec.ofBool (mS == 0#1) != 0#1) = true then ev1 &&& exM
      else BitVec.ofBool (mR == 0#1) &&& mv1
    let wbV' := if (rst != 0#1) = true then 0#1
      else if (BitVec.ofBool (wS == 0#1) != 0#1) = true then mv1 &&& mM
      else BitVec.ofBool (wR == 0#1) &&& wv1
    let exN : StageRegs.ExStageRec.qtype.interp :=
      (exV',
       if (BitVec.ofBool (exS == 0#1) != 0#1) = true then
         (exV', decPc, decInst, decIsRvc, decCtrl, rs1, rs2, ()).2
       else (ev1, ep1, ei1, er1, ec, ers1, ers2, ()).2)
    let memN : StageRegs.MemStageRec.qtype.interp :=
      (memV',
       if (BitVec.ofBool (mS == 0#1) != 0#1) = true then
         (memV', ep1,
          (ei1.extractLsb' 30 2, ei1.extractLsb' 28 2, ei1.extractLsb' 26 2,
           ei1.extractLsb' 12 3, ei1.extractLsb' 7 5, ()),
          ((e1, e2, e3, e4, 1#1 &&& e5, e6, e7, ()), e8, e9, e10, e11, ()),
          ers1, brDo, if (0#1 != 0#1) = true then ptwAddr else alu, sd, sh, brHi, ()).2
       else (mv1, mp1, mi1, mc1, mrs1, mbd, mrf, msd, msh, mbh, ()).2)
    let wbN : StageRegs.WbStageRec.qtype.interp :=
      (wbV',
       if ((BitVec.ofBool (wS == 0#1) &&& BitVec.ofBool (wE == 0#1)) != 0#1) = true then mp1
       else wp1,
       if (BitVec.ofBool (wS == 0#1) != 0#1) = true then
         (wbV', mp1, (mi1.2.1, mi1.2.2.2.1, mi1.2.2.2.2.1, ()), mc1.1, mRf, msd, ()).2.2
       else (wv1, wp1, wi1, wc1, wrf, wsd, ()).2.2)
    let pshN : StageRegs.PtwDbusShareRec.qtype.interp :=
      (BitVec.ofBool (rst == 0#1) &&&
        (if (BitVec.ofBool (mS == 0#1) != 0#1) = true then
          (0#1 &&& (BitVec.ofBool (dcRef == 0#1) &&& BitVec.ofBool (exS == 0#1))) else psh1.1),
       BitVec.ofBool (rst == 0#1) &&&
        (BitVec.ofBool (mmuClr == 0#1) &&&
          (if (BitVec.ofBool (wS == 0#1) != 0#1) = true then psh1.1 else psh1.2.1)), ())
    (StageRegs.qStageRegsStep.stepFn
      ((ev1, ep1, ei1, er1, ec, ers1, ers2, ()),
       (mv1, mp1, mi1, mc1, mrs1, mbd, mrf, msd, msh, mbh, ()),
       (wv1, wp1, wi1, wc1, wrf, wsd, ()), psh1, ())
      (rst, (dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ()),
       (decPc, decInst, decIsRvc, decCtrl, rs1, rs2, alu, brDo, brHi, sh, sd, mRf,
        0#1, ptwAddr, dcRef, mmuClr, ()), ())).1 = (exN, memN, wbN, pshN, ()) := by
  dsimp only [QSeqModule.stepFn, StageRegs.qStageRegsStep, mkSeq, StageRegs.stageRegsNext,
    PipeArb.qPipeValid, StageRegs.PipeStagesState, StageRegs.PipeStagesStateRec.qtype,
    StageRegs.ExStage, StageRegs.ExStageRec.qtype, StageRegs.MemStage,
    StageRegs.MemStageRec.qtype, StageRegs.WbStage, StageRegs.WbStageRec.qtype,
    StageRegs.PtwDbusShare, StageRegs.PtwDbusShareRec.qtype, StageRegs.StageArbCtrl,
    StageRegs.StageArbCtrlRec.qtype, StageRegs.StageDatapathIn, StageRegs.StageDatapathInRec.qtype,
    StageRegs.StageRegsStepIn, StageRegs.StageRegsStepInRec.qtype, StageRegs.MemInstFields,
    StageRegs.MemInstFieldsRec.qtype, StageRegs.WbInstFields, StageRegs.WbInstFieldsRec.qtype,
    StageRegs.ExCtrl, StageRegs.ExCtrlRec.qtype, StageRegs.MemCtrl, StageRegs.MemCtrlRec.qtype,
    StageRegs.WbCtrl, StageRegs.WbCtrlRec.qtype, StageRegs.sliceMemInst, StageRegs.sliceWbInst,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse]
  exact Prod.ext (Prod.ext rfl (by rcases bv1_cases exS with rfl | rfl <;> rfl))
    (Prod.ext (Prod.ext rfl (by rcases bv1_cases mS with rfl | rfl <;> rfl))
      (Prod.ext (Prod.ext rfl (Prod.ext
        (by rcases bv1_cases wS with rfl | rfl <;> rcases bv1_cases wE with rfl | rfl <;> rfl)
        (by rcases bv1_cases wS with rfl | rfl <;> rfl)))
        (Prod.ext rfl rfl)))

public section

/-- `StageRegs.qStageRegsStep` preserves `StageRegsPubEq` under matching arbitration,
public instruction/PC/control inputs, and conditional branch/memory-address agreement. -/
private theorem stageRegsNext_pubEq
    {st₁ st₂ : StageRegs.PipeStagesState.interp}
    (hPub : StageRegsPubEq st₁ st₂)
    (rst : BitVec 1) (arb : StageRegs.StageArbCtrl.interp)
    (decPc decInst : BitVec 32) (decIsRvc : BitVec 1) (decCtrl : StageRegs.ExCtrl.interp)
    (rs1₁ rs1₂ rs2₁ rs2₂ alu₁ alu₂ sh₁ sh₂ sd₁ sd₂ mRf₁ mRf₂ : BitVec 32)
    (brDo₁ brDo₂ : BitVec 1) (brHi₁ brHi₂ : BitVec 31)
    (ptwAddr : BitVec 32) (dcRef mmuClr : BitVec 1)
    (hExBr : (StageRegs.PipeStagesStateRec.ofQ st₁).ex.valid = 1#1 →
      brDo₁ = brDo₂ ∧ (brDo₁ = 1#1 → brHi₁ = brHi₂))
    (hExAlu : (StageRegs.PipeStagesStateRec.ofQ st₁).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ st₁).ex.ctrl.mem.wb.memEn = 1#1 → alu₁ = alu₂)
    (hMemRf : (StageRegs.PipeStagesStateRec.ofQ st₁).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ st₁).mem.ctrl.wb.memEn = 1#1 → mRf₁ = mRf₂) :
    let dp₁ : StageRegs.StageDatapathIn.interp :=
      (decPc, decInst, decIsRvc, decCtrl, rs1₁, rs2₁, alu₁, brDo₁, brHi₁, sh₁, sd₁, mRf₁,
       0#1, ptwAddr, dcRef, mmuClr, ())
    let dp₂ : StageRegs.StageDatapathIn.interp :=
      (decPc, decInst, decIsRvc, decCtrl, rs1₂, rs2₂, alu₂, brDo₂, brHi₂, sh₂, sd₂, mRf₂,
       0#1, ptwAddr, dcRef, mmuClr, ())
    StageRegsPubEq
      (StageRegs.qStageRegsStep.stepFn st₁ (rst, arb, dp₁, ())).1
      (StageRegs.qStageRegsStep.stepFn st₂ (rst, arb, dp₂, ())).1 := by
  rcases st₁ with ⟨⟨ev1, ep1, ei1, er1, ec1, ers1_1, ers2_1, ⟨⟩⟩,
                   ⟨mv1, mp1, mi1, mc1, mrs1_1, mbd1, mrf1, msd1, msh1, mbh1, ⟨⟩⟩,
                   ⟨wv1, wp1, wi1, wc1, wrf1, wsd1, ⟨⟩⟩, psh1, ⟨⟩⟩
  rcases st₂ with ⟨⟨ev2, ep2, ei2, er2, ec2, ers1_2, ers2_2, ⟨⟩⟩,
                   ⟨mv2, mp2, mi2, mc2, mrs1_2, mbd2, mrf2, msd2, msh2, mbh2, ⟨⟩⟩,
                   ⟨wv2, wp2, wi2, wc2, wrf2, wsd2, ⟨⟩⟩, psh2, ⟨⟩⟩
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases hPub with ⟨⟨hEv, hEp, hEi, hEr, hEc⟩, ⟨hMv, hMp, hMi, hMc, hMbr, hMrf⟩,
    ⟨hWv, hWp, hWi, hWc, hWrf⟩, hPsh⟩
  dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.WbStageRec.ofQ, StageRegs.PtwDbusShareRec.ofQ] at *
  subst hEv; subst hEp; subst hEi; subst hEr
  have hEc' : ec1 = ec2 := by
    have := congrArg StageRegs.ExCtrlRec.toQ hEc
    simpa [StageRegs.ExCtrlRec.toQ_ofQ] using this
  subst hEc'; subst hMv; subst hMp
  have hMi' : mi1 = mi2 := by
    have := congrArg StageRegs.MemInstFieldsRec.toQ hMi
    simpa [StageRegs.MemInstFieldsRec.toQ_ofQ] using this
  have hMc' : mc1 = mc2 := by
    have := congrArg StageRegs.MemCtrlRec.toQ hMc
    simpa [StageRegs.MemCtrlRec.toQ_ofQ] using this
  subst hMi'; subst hMc'; subst hWv; subst hWp
  have hWi' : wi1 = wi2 := by
    have := congrArg StageRegs.WbInstFieldsRec.toQ hWi
    simpa [StageRegs.WbInstFieldsRec.toQ_ofQ] using this
  have hWc' : wc1 = wc2 := by
    have := congrArg StageRegs.WbCtrlRec.toQ hWc
    simpa [StageRegs.WbCtrlRec.toQ_ofQ] using this
  have hPsh' : psh1 = psh2 := by
    rcases psh1 with ⟨pm1, pw1, ⟨⟩⟩; rcases psh2 with ⟨pm2, pw2, ⟨⟩⟩
    cases hPsh; rfl
  subst hWi'; subst hWc'; subst hPsh'
  rcases ec1 with ⟨⟨⟨e1, e2, e3, e4, e5, e6, e7, ⟨⟩⟩, e8, e9, e10, e11, ⟨⟩⟩, erest⟩
  rw [stageRegsStep_tuple_eval rst dV dM exS exM exR mS mM mR wS wR wE decPc decInst decIsRvc
        decCtrl ptwAddr dcRef mmuClr ev1 ep1 ei1 er1 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 erest
        mv1 mp1 mi1 mc1 wv1 wp1 wi1 wc1 psh1
        ers1_1 ers2_1 mrs1_1 mrf1 msd1 msh1 wrf1 wsd1 rs1₁ rs2₁ alu₁ sh₁ sd₁ mRf₁
        mbd1 brDo₁ mbh1 brHi₁,
      stageRegsStep_tuple_eval rst dV dM exS exM exR mS mM mR wS wR wE decPc decInst decIsRvc
        decCtrl ptwAddr dcRef mmuClr ev1 ep1 ei1 er1 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 erest
        mv1 mp1 mi1 mc1 wv1 wp1 wi1 wc1 psh1
        ers1_2 ers2_2 mrs1_2 mrf2 msd2 msh2 wrf2 wsd2 rs1₂ rs2₂ alu₂ sh₂ sd₂ mRf₂
        mbd2 brDo₂ mbh2 brHi₂]
  dsimp only [StageRegsPubEq, StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.WbStageRec.ofQ, StageRegs.PtwDbusShareRec.ofQ]
  refine ⟨⟨rfl, by rcases bv1_cases exS with rfl | rfl <;> rfl,
    by rcases bv1_cases exS with rfl | rfl <;> rfl,
    by rcases bv1_cases exS with rfl | rfl <;> rfl,
    by rcases bv1_cases exS with rfl | rfl <;> rfl⟩,
    ⟨rfl, by rcases bv1_cases mS with rfl | rfl <;> rfl,
     by rcases bv1_cases mS with rfl | rfl <;> rfl,
     by rcases bv1_cases mS with rfl | rfl <;> rfl, ?_, ?_⟩,
    ⟨rfl, rfl, by rcases bv1_cases wS with rfl | rfl <;> rfl,
     by rcases bv1_cases wS with rfl | rfl <;> rfl, ?_⟩, rfl⟩
  · intro hMv'
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases mS with rfl | rfl
      · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide] at hMv' ⊢
        obtain ⟨hBd, hBh⟩ := hExBr ((bv1_and_eq_one_iff _ _).mp hMv').1
        exact ⟨hBd, hBh⟩
      · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (BitVec.ofBool (1#1 == 0#1) != 0#1) = false by decide] at hMv' ⊢
        exact hMbr ((bv1_and_eq_one_iff _ _).mp hMv').2
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hMv'
      exact absurd hMv' (by decide)
  · intro hMv' hMen'
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases mS with rfl | rfl
      · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide] at hMv' hMen' ⊢
        exact hExAlu ((bv1_and_eq_one_iff _ _).mp hMv').1 hMen'
      · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (BitVec.ofBool (1#1 == 0#1) != 0#1) = false by decide] at hMv' hMen' ⊢
        exact hMrf ((bv1_and_eq_one_iff _ _).mp hMv').2 hMen'
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hMv'
      exact absurd hMv' (by decide)
  · intro hWv' hWen'
    rcases bv1_cases rst with rfl | rfl
    · rcases bv1_cases wS with rfl | rfl
      · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide] at hWv' hWen' ⊢
        exact hMemRf ((bv1_and_eq_one_iff _ _).mp hWv').1 hWen'
      · simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          show (BitVec.ofBool (1#1 == 0#1) != 0#1) = false by decide] at hWv' hWen' ⊢
        exact hWrf ((bv1_and_eq_one_iff _ _).mp hWv').2 hWen'
    · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hWv'
      exact absurd hWv' (by decide)

end

private theorem stageRegsPubEq_trans {a b c : StageRegs.PipeStagesState.interp}
    (h1 : StageRegsPubEq a b) (h2 : StageRegsPubEq b c) : StageRegsPubEq a c :=
  ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.1.trans h2.1.2.1, h1.1.2.2.1.trans h2.1.2.2.1,
    h1.1.2.2.2.1.trans h2.1.2.2.2.1, h1.1.2.2.2.2.trans h2.1.2.2.2.2⟩,
   ⟨h1.2.1.1.trans h2.2.1.1, h1.2.1.2.1.trans h2.2.1.2.1, h1.2.1.2.2.1.trans h2.2.1.2.2.1,
    h1.2.1.2.2.2.1.trans h2.2.1.2.2.2.1,
    fun hV => by
      have p1 := h1.2.1.2.2.2.2.1 hV
      have p2 := h2.2.1.2.2.2.2.1 (h1.2.1.1.symm.trans hV)
      exact ⟨p1.1.trans p2.1, fun hB => (p1.2 hB).trans (p2.2 (p1.1.symm.trans hB))⟩,
    fun hV hM => (h1.2.1.2.2.2.2.2 hV hM).trans
      (h2.2.1.2.2.2.2.2 (h1.2.1.1.symm.trans hV) (by rw [← h1.2.1.2.2.2.1]; exact hM))⟩,
   ⟨h1.2.2.1.1.trans h2.2.2.1.1, h1.2.2.1.2.1.trans h2.2.2.1.2.1,
    h1.2.2.1.2.2.1.trans h2.2.2.1.2.2.1, h1.2.2.1.2.2.2.1.trans h2.2.2.1.2.2.2.1,
    fun hV hM => (h1.2.2.1.2.2.2.2 hV hM).trans
      (h2.2.2.1.2.2.2.2 (h1.2.2.1.1.symm.trans hV) (by rw [← h1.2.2.1.2.2.2.1]; exact hM))⟩,
   h1.2.2.2.trans h2.2.2.2⟩

private theorem stageRegsNext_exM0_indep
    (st : StageRegs.PipeStagesState.interp)
    (rst dV dM exS exR mS mM mR wS wR wE : BitVec 1)
    (decPc decInst : BitVec 32) (decIsRvc : BitVec 1) (decCtrl : StageRegs.ExCtrl.interp)
    (rs1 rs2 sh sd mRf ptwAddr : BitVec 32) (dcRef mmuClr : BitVec 1)
    (a1 a2 : BitVec 32) (b1 b2 : BitVec 1) (h1 h2 : BitVec 31) :
    let arb : StageRegs.StageArbCtrl.interp := (dV, dM, exS, 0#1, exR, mS, mM, mR, wS, wR, wE, ())
    let r1 := (StageRegs.qStageRegsStep.stepFn st
      (rst, arb, (decPc, decInst, decIsRvc, decCtrl, rs1, rs2, a1, b1, h1, sh, sd, mRf,
       0#1, ptwAddr, dcRef, mmuClr, ()), ())).1
    let r2 := (StageRegs.qStageRegsStep.stepFn st
      (rst, arb, (decPc, decInst, decIsRvc, decCtrl, rs1, rs2, a2, b2, h2, sh, sd, mRf,
       0#1, ptwAddr, dcRef, mmuClr, ()), ())).1
    StageRegsPubEq r1 r2 := by
  rcases st with ⟨⟨ev, ep, ei, er,
                    ⟨⟨⟨e1, e2, e3, e4, e5, e6, e7, ⟨⟩⟩, e8, e9, e10, e11, ⟨⟩⟩, erest⟩,
                    ers1, ers2, ⟨⟩⟩,
                  ⟨mv, mp, mi, mc, mrs1, mbd, mrf, msd, msh, mbh, ⟨⟩⟩,
                  ⟨wv, wp, wi, wc, wrf, wsd, ⟨⟩⟩, psh, ⟨⟩⟩
  change StageRegsPubEq _ _
  rw [stageRegsStep_tuple_eval rst dV dM exS 0#1 exR mS mM mR wS wR wE decPc decInst decIsRvc
        decCtrl ptwAddr dcRef mmuClr ev ep ei er e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 erest
        mv mp mi mc wv wp wi wc psh ers1 ers2 mrs1 mrf msd msh wrf wsd rs1 rs2 a1 sh sd mRf
        mbd b1 mbh h1,
      stageRegsStep_tuple_eval rst dV dM exS 0#1 exR mS mM mR wS wR wE decPc decInst decIsRvc
        decCtrl ptwAddr dcRef mmuClr ev ep ei er e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 erest
        mv mp mi mc wv wp wi wc psh ers1 ers2 mrs1 mrf msd msh wrf wsd rs1 rs2 a2 sh sd mRf
        mbd b2 mbh h2]
  dsimp only [StageRegsPubEq, StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.WbStageRec.ofQ, StageRegs.PtwDbusShareRec.ofQ]
  rcases bv1_cases mS with rfl | rfl
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl,
       fun hV => by rcases bv1_cases rst with rfl | rfl <;> simp at hV,
       fun hV _ => by rcases bv1_cases rst with rfl | rfl <;> simp at hV⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩

public section

/-- Non-speculative `StageRegs` lockstep: `hExBr` and `hExAlu` are ONLY required when
`arb.exMove = 1#1` (so a flushed speculative `ex` behind `mem.branchDo = 1#1` needs ZERO
data-independence hypothesis!). -/
theorem stageRegsNext_pubEq_ns
    {st₁ st₂ : StageRegs.PipeStagesState.interp}
    (hPub : StageRegsPubEq st₁ st₂)
    (rst : BitVec 1) (arb : StageRegs.StageArbCtrl.interp)
    (decPc decInst : BitVec 32) (decIsRvc : BitVec 1) (decCtrl : StageRegs.ExCtrl.interp)
    (rs1₁ rs1₂ rs2₁ rs2₂ alu₁ alu₂ sh₁ sh₂ sd₁ sd₂ mRf₁ mRf₂ : BitVec 32)
    (brDo₁ brDo₂ : BitVec 1) (brHi₁ brHi₂ : BitVec 31)
    (ptwAddr : BitVec 32) (dcRef mmuClr : BitVec 1)
    (hExBr : arb.2.2.2.1 = 1#1 → (StageRegs.PipeStagesStateRec.ofQ st₁).ex.valid = 1#1 →
      brDo₁ = brDo₂ ∧ (brDo₁ = 1#1 → brHi₁ = brHi₂))
    (hExAlu : arb.2.2.2.1 = 1#1 → (StageRegs.PipeStagesStateRec.ofQ st₁).ex.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ st₁).ex.ctrl.mem.wb.memEn = 1#1 → alu₁ = alu₂)
    (hMemRf : (StageRegs.PipeStagesStateRec.ofQ st₁).mem.valid = 1#1 →
      (StageRegs.PipeStagesStateRec.ofQ st₁).mem.ctrl.wb.memEn = 1#1 → mRf₁ = mRf₂) :
    let dp₁ : StageRegs.StageDatapathIn.interp :=
      (decPc, decInst, decIsRvc, decCtrl, rs1₁, rs2₁, alu₁, brDo₁, brHi₁, sh₁, sd₁, mRf₁,
       0#1, ptwAddr, dcRef, mmuClr, ())
    let dp₂ : StageRegs.StageDatapathIn.interp :=
      (decPc, decInst, decIsRvc, decCtrl, rs1₂, rs2₂, alu₂, brDo₂, brHi₂, sh₂, sd₂, mRf₂,
       0#1, ptwAddr, dcRef, mmuClr, ())
    StageRegsPubEq
      (StageRegs.qStageRegsStep.stepFn st₁ (rst, arb, dp₁, ())).1
      (StageRegs.qStageRegsStep.stepFn st₂ (rst, arb, dp₂, ())).1 := by
  rcases arb with ⟨dV, dM, exS, exM, exR, mS, mM, mR, wS, wR, wE, ⟨⟩⟩
  rcases bv1_cases exM with rfl | rfl
  · exact stageRegsPubEq_trans
      (stageRegsNext_pubEq hPub rst (dV, dM, exS, 0#1, exR, mS, mM, mR, wS, wR, wE, ())
        decPc decInst decIsRvc decCtrl rs1₁ rs1₂ rs2₁ rs2₂ alu₁ alu₁ sh₁ sh₂ sd₁ sd₂ mRf₁ mRf₂
        brDo₁ brDo₁ brHi₁ brHi₁ ptwAddr dcRef mmuClr
        (fun _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ => rfl) hMemRf)
      (stageRegsNext_exM0_indep st₂ rst dV dM exS exR mS mM mR wS wR wE
        decPc decInst decIsRvc decCtrl rs1₂ rs2₂ sh₂ sd₂ mRf₂ ptwAddr dcRef mmuClr
        alu₁ alu₂ brDo₁ brDo₂ brHi₁ brHi₂)
  · exact stageRegsNext_pubEq hPub rst (dV, dM, exS, 1#1, exR, mS, mM, mR, wS, wR, wE, ())
      decPc decInst decIsRvc decCtrl rs1₁ rs1₂ rs2₁ rs2₂ alu₁ alu₂ sh₁ sh₂ sd₁ sd₂ mRf₁ mRf₂
      brDo₁ brDo₂ brHi₁ brHi₂ ptwAddr dcRef mmuClr (hExBr rfl) (hExAlu rfl) hMemRf

/-- `CsrTrap.csrTrapEarlyMod` data-independence: when `wb.isValid && wb.memEnable = 0#1`,
`dcacheMmuException`, `dcacheAccessError`, and `dcacheUnaligned` are completely masked out. -/
theorem csrTrapEarly_pubEq
    (csr : CsrTrap.CsrTrapState.interp) (dbg : DebugCoreCtrl.interp)
    (exV : BitVec 1) (exEnv : BitVec 3)
    (wbV wbMen dcRedo : BitVec 1) (wbEnv : BitVec 3) (wbXret : BitVec 2)
    (mExc₁ mExc₂ aErr₁ aErr₂ una₁ una₂ : BitVec 1)
    (hFault : (wbV &&& wbMen) = 1#1 → mExc₁ = mExc₂ ∧ aErr₁ = aErr₂ ∧ una₁ = una₂) :
    CsrTrap.csrTrapEarlyMod.eval
      (csr, dbg, exV, exEnv, (wbV, wbMen, dcRedo, wbEnv, wbXret, mExc₁, aErr₁, una₁, ()), ()) =
    CsrTrap.csrTrapEarlyMod.eval
      (csr, dbg, exV, exEnv, (wbV, wbMen, dcRedo, wbEnv, wbXret, mExc₂, aErr₂, una₂, ()), ()) := by
  dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn, QFns.interp]
  generalize (fun rIn => (CsrTrap.csrReadWordBody (var := QType.interp) (fn := QType.interpFn)
    rIn).interp) = fRd
  generalize (fun tIn => (CsrTrap.trapDetectBody (var := QType.interp) (fn := QType.interpFn)
    tIn).interp) = fTd
  dsimp only [CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyIn, CsrTrap.CsrTrapEarlyInRec.qtype,
    CsrTrap.CsrWbEarlyIn, CsrTrap.CsrWbEarlyInRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse]
  rcases bv1_cases (wbV &&& wbMen) with h0 | h1
  · rcases bv1_cases wbV with rfl | rfl <;> rcases bv1_cases wbMen with rfl | rfl
    · simp only [bv1_zero_and, bv1_and_zero]; rfl
    · simp only [bv1_zero_and]; rfl
    · simp only [bv1_and_zero, bv1_zero_and]; rfl
    · exact absurd h0 (by decide)
  · obtain ⟨h1', h2', h3'⟩ := hFault h1
    subst h1'; subst h2'; subst h3'; rfl

/-- `CsrTrap.csrTrapNextMod` data-independence (bare M-mode, no CSR write in `ex`):
when `ex.isValid && ex.isCsr = 0#1`, `rmw.csrWdata` has ZERO effect on `CsrTrapState`, and when
`early.wbDcExc = 0#1`, `wb.badAddr` / `wb.dcacheMmuException` / `wb.dcacheUnaligned` have ZERO
effect on `CsrTrapState`! -/
theorem csrTrapNext_pubEq
    (rst : BitVec 1) (csr : CsrTrap.CsrTrapState.interp)
    (early : CsrTrap.CsrTrapEarlyOut.interp)
    (wdata₁ wdata₂ : BitVec 32)
    (ctrl : CsrTrap.CsrStageCtrlIn.interp) (extIrq : BitVec 32)
    (dec : CsrTrap.CsrDecodeNextIn.interp)
    (exV exIsCsr exRd exWr : BitVec 1) (exEnv : BitVec 3) (exInst : BitVec 32)
    (wbV wbWr : BitVec 1) (wbPc badAddr₁ badAddr₂ : BitVec 32)
    (dcMmu₁ dcMmu₂ dcUna₁ dcUna₂ : BitVec 1)
    (dbg : DebugCoreCtrl.interp)
    (hNoCsr : exV = 1#1 → exIsCsr = 0#1)
    (hWbExc : early.2.2.2.2.2.2.1 = 1#1 →
      badAddr₁ = badAddr₂ ∧ dcMmu₁ = dcMmu₂ ∧ dcUna₁ = dcUna₂) :
    CsrTrap.csrTrapNextMod.eval
      (rst, csr, early, (wdata₁, ()), ctrl, extIrq, dec,
       (exV, exIsCsr, exRd, exWr, exEnv, exInst, ()),
       (wbV, wbWr, wbPc, badAddr₁, dcMmu₁, dcUna₁, ()), dbg, ()) =
    CsrTrap.csrTrapNextMod.eval
      (rst, csr, early, (wdata₂, ()), ctrl, extIrq, dec,
       (exV, exIsCsr, exRd, exWr, exEnv, exInst, ()),
       (wbV, wbWr, wbPc, badAddr₂, dcMmu₂, dcUna₂, ()), dbg, ()) := by
  rcases early with ⟨eP, mV, inW, cRd, pRd, wbE, wbDcE, wt, wJ, ⟨⟩⟩
  dsimp only at hWbExc
  have hUnf : ∀ (ev ec : BitVec 1) (wbDc : BitVec 1) (wd1 wd2 ba1 ba2 : BitVec 32)
      (m1 m2 u1 u2 : BitVec 1),
      (ev = 0#1 ∨ ec = 0#1) →
      (wbDc = 0#1 ∨ (ba1 = ba2 ∧ m1 = m2 ∧ u1 = u2)) →
      CsrTrap.csrTrapNextMod.eval
        (rst, csr, (eP, mV, inW, cRd, pRd, wbE, wbDc, wt, wJ, ()), (wd1, ()), ctrl, extIrq, dec,
         (ev, ec, exRd, exWr, exEnv, exInst, ()),
         (wbV, wbWr, wbPc, ba1, m1, u1, ()), dbg, ()) =
      CsrTrap.csrTrapNextMod.eval
        (rst, csr, (eP, mV, inW, cRd, pRd, wbE, wbDc, wt, wJ, ()), (wd2, ()), ctrl, extIrq, dec,
         (ev, ec, exRd, exWr, exEnv, exInst, ()),
         (wbV, wbWr, wbPc, ba2, m2, u2, ()), dbg, ()) := by
    intro ev ec wbDc wd1 wd2 ba1 ba2 m1 m2 u1 u2 hC hW
    dsimp only [QCombModule.eval, CsrTrap.csrTrapNextMod, CsrTrap.csrTrapNextFn, QFns.interp]
    generalize (fun a => (CsrTrap.zicsrDecode37Body (var := QType.interp) (fn := QType.interpFn)
      a).interp) = fDec
    generalize (fun i => (CsrTrap.irqArbBody (var := QType.interp) (fn := QType.interpFn)
      i).interp) = fArb
    rcases hC with rfl | rfl <;> rcases hW with rfl | ⟨rfl, rfl, rfl⟩ <;>
    · dsimp only [CsrTrap.csrTrapNextBody, CsrTrap.updateTrapRegs, CsrTrap.updStatusIe,
        CsrTrap.updStatusPie, CsrTrap.updCounter64, CsrTrap.csrWr, CsrTrap.csrWr2,
        CsrTrap.CsrTrapNextIn, CsrTrap.CsrTrapNextInRec.qtype,
        CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype,
        CsrTrap.CsrRmwOut, CsrTrap.CsrRmwOutRec.qtype,
        CsrTrap.CsrExecuteNextIn, CsrTrap.CsrExecuteNextInRec.qtype,
        CsrTrap.CsrWbNextIn, CsrTrap.CsrWbNextInRec.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, QExpr.btrue, QExpr.bfalse]
      simp only [↓reduceIte, Bool.false_eq_true]
      dsimp only [QExpr.interp, QUnop.interp, QBinop.interp, QPath.get]
      simp only [↓reduceIte,
        bv1_zero_and, bv1_and_zero, bv1_zero_or, bv1_or_zero,
        show (0#1 != 0#1) = false by decide, Bool.false_eq_true]; rfl
  exact hUnf exV exIsCsr wbDcE wdata₁ wdata₂ badAddr₁ badAddr₂ dcMmu₁ dcMmu₂ dcUna₁ dcUna₂
    (by rcases bv1_cases exV with rfl | rfl; exact Or.inl rfl; exact Or.inr (hNoCsr rfl))
    (by rcases bv1_cases wbDcE with rfl | rfl; exact Or.inl rfl; exact Or.inr (hWbExc rfl))

/-- `Mmu.mmuLookup` data-independence in bare M-mode (`satpMode = 0#1`, `godmode = 0#1`,
`ptw.state = 0#3`): `itlbOut` and `ptwCmd*` are 100% independent of `ptw.rsp`, `dbusIsWrite`, and
`dbusVaHi`, and `dtlbOut` agrees whenever `dbusVaHi` agrees. -/
theorem mmuLookup_pubEq
    {m₁ m₂ : Mmu.MmuState.qtype.interp} (hPub : MmuPubEq m₁ m₂)
    (satpPpn20 : BitVec 20) (mxr sum mprv : BitVec 1) (priv mpp : PrivMode.qtype.interp)
    (ibusVaHi : BitVec 20) (dbusBypass : BitVec 1)
    (dbusIsWr₁ dbusIsWr₂ : BitVec 1) (dbusVaHi₁ dbusVaHi₂ : BitVec 20) :
    let o₁ := Mmu.mmuLookup.eval
      (m₁, (0#1, satpPpn20, mxr, sum, mprv, ()), priv, mpp, 0#1, ibusVaHi, dbusBypass,
       dbusIsWr₁, dbusVaHi₁, ())
    let o₂ := Mmu.mmuLookup.eval
      (m₂, (0#1, satpPpn20, mxr, sum, mprv, ()), priv, mpp, 0#1, ibusVaHi, dbusBypass,
       dbusIsWr₂, dbusVaHi₂, ())
    o₁.1 = o₂.1 ∧ o₁.2.2.1 = o₂.2.2.1 ∧ o₁.2.2.2.1 = o₂.2.2.2.1 ∧
    (dbusVaHi₁ = dbusVaHi₂ → o₁.2.1 = o₂.2.1) := by
  rcases m₁ with ⟨it1, dt1, ⟨ps1, po1, v1_1, v0_1, p1_1, p0_1, ⟨rv1, re1, rr1, rp1, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases m₂ with ⟨it2, dt2, ⟨ps2, po2, v1_2, v0_2, p1_2, p0_2, ⟨rv2, re2, rr2, rp2, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases hPub with ⟨hIt, hDt, hPs, hPo, hV1, hV0, hP1, hP0, hRv⟩
  dsimp only [QPath.get, QType.structGetAt] at *
  subst hIt; subst hDt; subst hPs; subst hPo; subst hV1; subst hV0; subst hP1; subst hP0; subst hRv
  have hHead : ∀ (isW : BitVec 1) (va : BitVec 20) (rsp : Mmu.PtwRsp.qtype.interp),
      let r := Mmu.mmuLookup.eval ((it1, dt1, (ps1, po1, v1_1, v0_1, p1_1, p0_1, rsp, ()), ()),
        (0#1, satpPpn20, mxr, sum, mprv, ()), priv, mpp, 0#1, ibusVaHi, dbusBypass, isW, va, ())
      let ps : BitVec 3 := ps1
      r.1 = (Mmu.itlbRsp (var := QType.interp) (fn := QType.interpFn) (.var it1.1) (.const 0#1)
        (.var sum) (.const 0#1) (.var priv) (.var ibusVaHi)).interp ∧
      r.2.2.1 = (Mmu.sv32PtwAddr (var := QType.interp) (fn := QType.interpFn)
        (.var (ps1, po1, v1_1, v0_1, p1_1, p0_1, rsp, ())) (.var satpPpn20)).interp ∧
      r.2.2.2.1 = (BitVec.ofBool (ps == 1#3) ||| BitVec.ofBool (ps == 3#3)) := by
    intro isW va rsp
    dsimp only [QCombModule.eval, Mmu.mmuLookup, mkCombE, Mmu.MmuLookupIn.qtype,
      Mmu.MmuLookupOut.qtype, Mmu.MmuState.qtype, Mmu.TlbBankState.qtype, Mmu.PtwStateRec.qtype,
      MmuSatpRec.qtype, PtwState.toQ, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QType.structGetAt]
    exact ⟨rfl, rfl, rfl⟩
  have h1 := hHead dbusIsWr₁ dbusVaHi₁ (rv1, re1, rr1, rp1, ())
  have h2 := hHead dbusIsWr₂ dbusVaHi₂ (rv1, re2, rr2, rp2, ())
  refine ⟨h1.1.trans h2.1.symm, h1.2.1.trans (by
    dsimp only [Mmu.sv32PtwAddr, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
      QType.structGetAt]; exact h2.2.1.symm), h1.2.2.trans h2.2.2.symm, fun hVa => ?_⟩
  subst hVa
  have hDtlb : ∀ (isW : BitVec 1) (rsp : Mmu.PtwRsp.qtype.interp),
      (Mmu.mmuLookup.eval ((it1, dt1, (ps1, po1, v1_1, v0_1, p1_1, p0_1, rsp, ()), ()),
        (0#1, satpPpn20, mxr, sum, mprv, ()), priv, mpp, 0#1, ibusVaHi, dbusBypass,
        isW, dbusVaHi₁, ())).2.1 =
      ((AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
          (.const (dbusVaHi₁.extractLsb' 17 3))).interp,
        0#1, 1#1, 1#1, 0#1, 0#1, dbusVaHi₁, ()) := by
    intro isW rsp
    dsimp only [QCombModule.eval, Mmu.mmuLookup, Mmu.mmuLookupBody, mkCombE,
      Mmu.MmuLookupIn.qtype, Mmu.MmuLookupOut.qtype, Mmu.MmuState.qtype, Mmu.PtwStateRec.qtype,
      Mmu.MmuCsrCtrl.qtype, Mmu.dtlbRsp, Mmu.DtlbOut.qtype, Mmu.sv32Translate,
      Mmu.Sv32TransRes.qtype, PrivMode.toQ, QFns.interp, QEExpr.interp, QExpr.interp,
      QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct]
    simp only [bv1_zero_and, bv1_and_zero, bv1_or_zero, bv1_one_or,
      show (0#1 != 0#1) = false by decide, show (0#1 == 0#1) = true by decide,
      bv1_ofBool_true, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (bv1_one_or _) rfl))
  rw [hDtlb dbusIsWr₁ (rv1, re1, rr1, rp1, ()), hDtlb dbusIsWr₂ (rv1, re2, rr2, rp2, ())]

end

private theorem qMapArrayGo_congr {t : QType} {len : Nat}
    {f₁ f₂ : Nat → QExpr QType.interp QType.interpFn t → QEExpr QType.interp QType.interpFn t}
    (hf : ∀ k (x : t.interp), (f₁ k (.var x)).interp = (f₂ k (.var x)).interp)
    (n : Nat) (arr : QExpr QType.interp QType.interpFn (.array t len)) :
    (qMapArrayGo f₁ n arr).interp = (qMapArrayGo f₂ n arr).interp := by
  induction n generalizing arr with
  | zero => rfl
  | succ k ih =>
    dsimp only [qMapArrayGo, QEExpr.interp, QExpr.interp]
    rw [hf k]
    exact ih _

public section

/-- `Mmu.mmuNext` preserves `MmuPubEq` in bare M-mode (`satpMode = 0#1`, `ptw.state = 0#3`,
`ptw.rsp.valid = 0#1`, `dBusRsp.valid = 0#1`) regardless of `dbusVaHi` and `dBusRsp.{error,redo,
pte}`! -/
theorem mmuNext_pubEq
    {m₁ m₂ : Mmu.MmuState.qtype.interp} (hPub : MmuPubEq m₁ m₂)
    (hPtw0 : qget(m₁.ptw.state) = 0#3) (hRsp0 : qget(m₁.ptw.rsp.valid) = 0#1)
    (rst : BitVec 1)
    (comb₁ comb₂ : Mmu.MmuLookupOut.qtype.interp)
    (hRef0 : comb₁.1.2.2.2.1 = 0#1 ∧ comb₁.2.1.2.2.2.2.2.1 = 0#1 ∧
             comb₂.1.2.2.2.1 = 0#1 ∧ comb₂.2.1.2.2.2.2.2.1 = 0#1)
    (flAll ctxSw noExc exNStk exV memV memEn wbV dcRef ibV : BitVec 1)
    (ibVa : BitVec 20) (dbVa₁ dbVa₂ : BitVec 20)
    (rspErr₁ rspErr₂ rspRed₁ rspRed₂ : BitVec 1)
    (pte₁ pte₂ : Mmu.Sv32PteLite.qtype.interp) :
    let l₁ : Mmu.MmuLateIn.qtype.interp :=
      (flAll, ctxSw, noExc, exNStk, exV, memV, memEn, wbV, dcRef, ibV, ibVa, dbVa₁,
       (0#1, rspErr₁, rspRed₁, pte₁, ()), ())
    let l₂ : Mmu.MmuLateIn.qtype.interp :=
      (flAll, ctxSw, noExc, exNStk, exV, memV, memEn, wbV, dcRef, ibV, ibVa, dbVa₂,
       (0#1, rspErr₂, rspRed₂, pte₂, ()), ())
    MmuPubEq (Mmu.mmuNext.eval (rst, (m₁, (comb₁, l₁))))
             (Mmu.mmuNext.eval (rst, (m₂, (comb₂, l₂)))) := by
  rcases m₁ with ⟨it1, dt1, ⟨ps1, po1, v1_1, v0_1, p1_1, p0_1, ⟨rv1, re1, rr1, rp1, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases m₂ with ⟨it2, dt2, ⟨ps2, po2, v1_2, v0_2, p1_2, p0_2, ⟨rv2, re2, rr2, rp2, ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases comb₁ with ⟨⟨ia1, ip1, ie1, ir1, ipa1, ⟨⟩⟩, ⟨dio1, dip1, daw1, dar1, de1, dr1, dpa1, ⟨⟩⟩,
    pa1, pv1, ⟨⟩⟩
  rcases comb₂ with ⟨⟨ia2, ip2, ie2, ir2, ipa2, ⟨⟩⟩, ⟨dio2, dip2, daw2, dar2, de2, dr2, dpa2, ⟨⟩⟩,
    pa2, pv2, ⟨⟩⟩
  rcases hPub with ⟨hIt, hDt, hPs, hPo, hV1, hV0, hP1, hP0, hRv⟩
  rcases hRef0 with ⟨hIr1, hDr1, hIr2, hDr2⟩
  dsimp only [QPath.get, QType.structGetAt] at *
  subst hIt; subst hDt; subst hPs; subst hPo; subst hV1; subst hV0; subst hP1; subst hP0; subst hRv
  subst hPtw0; subst hRsp0; subst hIr1; subst hDr1; subst hIr2; subst hDr2
  dsimp only [MmuPubEq, QCombModule.eval, Mmu.mmuNext, Mmu.mmuNextFns]
  repeat rw [qfns_interp_letFn]
  have hUpdB : ∀ (r c x : BitVec 1) (e1 e2 : Mmu.TlbWay.qtype.interp)
      (b : Mmu.TlbBankState.qtype.interp),
      let fW := fun a => (Mmu.updWayBody (var := QType.interp) (fn := QType.interpFn)
        (QExpr.var a)).interp
      (Mmu.updateBankBody (var := QType.interp) (fn := QType.interpFn) fW
        (QExpr.var (r, c, x, 0#1, e1, b, ()))).interp =
      (Mmu.updateBankBody (var := QType.interp) (fn := QType.interpFn) fW
        (QExpr.var (r, c, x, 0#1, e2, b, ()))).interp := by
    intro r c x e1 e2 b
    rcases b with ⟨ws, repl, ⟨⟩⟩
    have hW0 : ∀ (k : BitVec 3) (w : Mmu.TlbWay.qtype.interp),
        (Mmu.updWayBody (var := QType.interp) (fn := QType.interpFn)
          (QExpr.var (0#1 &&& BitVec.ofBool (repl == k), c, x, e1, w, ()))).interp =
        (Mmu.updWayBody (var := QType.interp) (fn := QType.interpFn)
          (QExpr.var (0#1 &&& BitVec.ofBool (repl == k), c, x, e2, w, ()))).interp := by
      intro k w
      dsimp only [Mmu.updWayBody, Mmu.UpdWayIn.qtype, Mmu.TlbWay.qtype, Mmu.Sv32Tag.qtype,
        QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
        QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
      simp only [bv1_zero_and, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rfl
    dsimp only [Mmu.updateBankBody, qMapArray, Mmu.UpdateBankIn.qtype, Mmu.TlbBankState.qtype,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt]
    refine Prod.ext (qMapArrayGo_congr (fun k x => ?_) 8 _) rfl
    dsimp only [QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
      QType.structGetAt, QType.structUpdAt, Mmu.UpdWayIn.qtype, QType.default, QType.defaultStruct]
    exact hW0 (BitVec.ofNat 3 k) x
  rcases bv1_cases rst with rfl | rfl <;>
  · dsimp only [Mmu.stepPtwBody, Mmu.sv32PtwArb, Mmu.MmuState.qtype, Mmu.PtwStateRec.qtype,
      Mmu.StepPtwIn.qtype, Mmu.StepPtwOut.qtype, Mmu.UpdateBankIn.qtype, Mmu.MmuLateIn.qtype,
      Mmu.PtwRsp.qtype, PtwState.toQ, Mmu.mkRefillEntBody, QFns.interp, QEExpr.interp,
      QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt,
      QType.structUpdAt, QExpr.btrue, QExpr.bfalse, QType.default, QType.defaultStruct]
    simp only [bv1_zero_and, bv1_and_zero, bv1_zero_or, bv1_or_zero,
      show (0#3 == 0#3) = true by decide, show (0#3 == 2#3) = false by decide,
      show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      show (0#1 == 0#1) = true by decide, show (1#1 == 0#1) = false by decide,
      bv1_ofBool_true, bv1_ofBool_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hUpdB _ _ _ _ _ it1, hUpdB _ _ _ _ _ dt1, rfl, trivial, trivial,
      trivial, trivial, trivial, trivial⟩

/-- `Bao1xBusEnvState.step` data-independence: `BusEnvPubEq` is preserved under any two
`Bao1xBusCmd` bundles agreeing on valid-gated control/address fields (explicitly excluding
`wData`, `extMem`, and `rData`!). -/
theorem busEnvStep_pubEq {env₁ env₂ : Bao1xBusEnvState} (hPub : BusEnvPubEq env₁ env₂)
    {cmd₁ cmd₂ : Bao1xBusCmd}
    (hIb : cmd₁.ibusCmdValid = cmd₂.ibusCmdValid ∧
           (cmd₁.ibusCmdValid = 1#1 → cmd₁.ibusCmdAddr = cmd₂.ibusCmdAddr))
    (hAw : cmd₁.awValid = cmd₂.awValid ∧
           (cmd₁.awValid = 1#1 → cmd₁.awAddr = cmd₂.awAddr ∧ cmd₁.awId = cmd₂.awId))
    (hW : cmd₁.wValid = cmd₂.wValid)
    (hB : cmd₁.bReady = cmd₂.bReady)
    (hAr : cmd₁.arValid = cmd₂.arValid ∧
           (cmd₁.arValid = 1#1 → cmd₁.arAddr = cmd₂.arAddr ∧
            cmd₁.arLen = cmd₂.arLen ∧ cmd₁.arId = cmd₂.arId))
    (hR : cmd₁.rReady = cmd₂.rReady) :
    BusEnvPubEq (env₁.step cmd₁) (env₂.step cmd₂) := by
  rcases hPub with ⟨hCode, hBa, hBaP, hAp, hApP, hRv, hRvP, hBv, hBvP⟩
  rcases hIb with ⟨hIbV, hIbA⟩; rcases hAw with ⟨hAwV, hAwP⟩; rcases hAr with ⟨hArV, hArP⟩
  dsimp only [BusEnvPubEq, Bao1xBusEnvState.step]
  have hWrFire : (cmd₁.wValid == 1#1 && (cmd₁.awValid == 1#1 || env₁.awPending)) =
                 (cmd₂.wValid == 1#1 && (cmd₂.awValid == 1#1 || env₂.awPending)) := by
    rw [hW, hAwV, hAp]
  refine ⟨hCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `burstActive'`
    rw [← hBa, ← hIbV]
    cases hB1 : env₁.burstActive
    · rcases bv1_cases cmd₁.ibusCmdValid with h0 | h1
      · simp [h0]
      · simp [h1]
    · obtain ⟨_, hIdx⟩ := hBaP hB1
      simp only [↓reduceIte, hIdx]
      split
      · rfl
      · rcases bv1_cases cmd₁.ibusCmdValid with h0 | h1
        · simp [h0]
        · simp [h1]
  · -- `burstActive' = true → burstAddr' ∧ beatIdx'`
    intro hAct'
    rw [← hBa, ← hIbV]
    cases hB1 : env₁.burstActive
    · simp only [hB1, Bool.false_eq_true, ↓reduceIte] at hAct' ⊢
      rcases bv1_cases cmd₁.ibusCmdValid with h0 | h1
      · simp [h0] at hAct'
      · simp [h1, hIbA h1]
    · obtain ⟨hAddr, hIdx⟩ := hBaP hB1
      simp only [hB1, ↓reduceIte, hAddr, hIdx] at hAct' ⊢
      by_cases hlt : env₂.beatIdx.val < 3
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte] at hAct' ⊢
        rcases bv1_cases cmd₁.ibusCmdValid with h0 | h1
        · simp [h0] at hAct'
        · simp [h1, hIbA h1]
  · -- `awPending'`
    rw [hWrFire, hAp, hAwV]
  · -- `awPending' = true → awAddr' ∧ awId'`
    intro hAp'
    rw [← hWrFire, ← hAp, ← hAwV]
    cases hW1 : (cmd₁.wValid == 1#1 && (cmd₁.awValid == 1#1 || env₁.awPending))
    · simp only [hW1, Bool.false_eq_true, ↓reduceIte] at hAp' ⊢
      rcases bv1_cases cmd₁.awValid with h0 | h1
      · simp only [h0, show (0#1 == 1#1) = false by decide, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte] at hAp' ⊢
        exact hApP hAp'
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        exact hAwP h1
    · simp only [hW1, ↓reduceIte] at hAp' ⊢
      have hBoth : env₁.awPending = true ∧ cmd₁.awValid = 1#1 := by
        cases hA : env₁.awPending
        · simp [hA] at hAp'
        · rcases bv1_cases cmd₁.awValid with h0 | h1
          · simp [hA, h0] at hAp'
          · exact ⟨rfl, h1⟩
      simp only [hBoth.1, hBoth.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact hAwP hBoth.2
  · -- `rValid'`
    rw [← hRv, ← hR, ← hArV]
    rcases bv1_cases env₁.rValid with h0 | h1
    · simp only [h0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rcases bv1_cases cmd₁.arValid with hA0 | hA1
      · simp [hA0]
      · simp [hA1]
    · obtain ⟨hRem, _, _⟩ := hRvP h1
      simp only [h1, beq_self_eq_true, ↓reduceIte, hRem]
      rcases bv1_cases cmd₁.rReady with hR0 | hR1
      · simp [hR0]
      · simp only [hR1, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        by_cases hNz : (env₂.rRem != 0#8) = true
        · simp [hNz]
        · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
          rcases bv1_cases cmd₁.arValid with hA0 | hA1
          · simp [hA0]
          · simp [hA1]
  · -- `rValid' = 1#1 → rRem' ∧ rAddr' ∧ rId'`
    intro hRv'
    rw [← hRv, ← hR, ← hArV]
    rcases bv1_cases env₁.rValid with h0 | h1
    · simp only [h0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hRv' ⊢
      rcases bv1_cases cmd₁.arValid with hA0 | hA1
      · simp [hA0] at hRv'
      · obtain ⟨hAa, hAl, hAi⟩ := hArP hA1
        simp [hA1, hAa, hAl, hAi]
    · obtain ⟨hRem, hRa, hRi⟩ := hRvP h1
      simp only [h1, beq_self_eq_true, ↓reduceIte, hRem, hRa, hRi] at hRv' ⊢
      rcases bv1_cases cmd₁.rReady with hR0 | hR1
      · simp [hR0]
      · simp only [hR1, show (1#1 == 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte] at hRv' ⊢
        by_cases hNz : (env₂.rRem != 0#8) = true
        · simp [hNz]
        · simp only [hNz, Bool.false_eq_true, ↓reduceIte] at hRv' ⊢
          rcases bv1_cases cmd₁.arValid with hA0 | hA1
          · simp [hA0] at hRv'
          · obtain ⟨hAa, hAl, hAi⟩ := hArP hA1
            simp [hA1, hAa, hAl, hAi]
  · -- `bValid'`
    rw [hWrFire, hBv, hB]
  · -- `bValid' = 1#1 → bId'`
    intro hBv'
    rw [← hWrFire, ← hAp]
    cases hW1 : (cmd₁.wValid == 1#1 && (cmd₁.awValid == 1#1 || env₁.awPending))
    · simp only [hW1, Bool.false_eq_true, ↓reduceIte] at hBv' ⊢
      have hB1 : env₁.bValid = 1#1 := by
        rcases bv1_cases env₁.bValid with h0 | h1
        · simp [h0] at hBv'
        · exact h1
      exact hBvP hB1
    · simp only [↓reduceIte]
      cases hA1 : env₁.awPending
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hAw1 : cmd₁.awValid = 1#1 := by
          rcases bv1_cases cmd₁.awValid with h0 | h1
          · simp [hA1, h0] at hW1
          · exact h1
        exact (hAwP hAw1).2
      · simp only [↓reduceIte]
        exact (hApP hA1).2

/-- `Bao1xBusEnvState.ibusRsp` is 100% identical whenever `BusEnvPubEq` holds. -/
theorem busEnv_ibusRsp_eq {env₁ env₂ : Bao1xBusEnvState} (hPub : BusEnvPubEq env₁ env₂) :
    env₁.ibusRsp = env₂.ibusRsp := by
  rcases hPub with ⟨hCode, hBa, hBaP, _⟩
  unfold Bao1xBusEnvState.ibusRsp Bao1xBusEnvState.ibusBeatAddr
  cases h1 : env₁.burstActive
  · rw [← hBa, h1]; simp
  · obtain ⟨hAd, hIdx⟩ := hBaP h1
    rw [← hBa, h1, hCode, hAd, hIdx]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines
