/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import Lean

/-!
# Closed-Loop 100%-V2 `5,803`-FF `cram_axi` SoC Composition
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc`)

Composes the 3 clean Stage-4 V2 SoC subsystems into the exact **`5,803`-FF** taped-out
`cram_axi` SoC (ex-`VexRiscvAxi4`) with zero legacy dependencies:

- **`AxiFabric` (`1,250` FF, `aclk↑`):**
    - `AxiFabric.qAxiCrossbar` (`754` FF = `713` async-clear + `3` async-set `wSelectNew` + `38`
    sync-only arbiter)
  - `2 × AxiFabric.qAxiAxilAdapter` (`2 × 248 = 496` FF, async-clear; M0 `p_axi`, M1 `CsrSubsys`)
- **`SocSramWrappers` (`129` FF = `128 aclk↓ + 1 aclk↑`):**
    - `2 × SramWrappers.qRam1024x32Unmasked` (`2 × 64 = 128` FF `aclk↓`, Mailbox TX/RX SRAM wrappers
    `rbif_rdram1kx32_{0..1}`)
  - `SramWrappers.qFdreCosim` (`1` FF `aclk↑`, async-clear sticky `coreuser_protect` lock)
- **`CsrSubsys` (`4,424` FF = `3,062 aclk↑ + 1,362 always_on↑`, sync-reset only):**
  - `21` CsrBridge + `2,600` IrqArray (`20×130`) + `250` Mailbox + `926` TicktimerSusres +
    `265` Timers + `219` CoreUser + `143` SysCtrl.

Clock-domain totals: **`4,313 aclk↑ + 1,362 always_on↑ + 128 aclk↓ = 5,803` FF**.
Async-reset totals (per `WholeChipWiringSpec`): **`1,210` async-clear** (`713 + 248 + 248 + 1`) +
**`3` async-set** (`wSelectNew` on M0/M1/M2) + **`38` sync-only arbiter** flops preserved.

Strictly RTL + `.Wf` + `stepFn_eq` + per-domain quiescence lemmas (`<= std3`, `0` warnings, `0`
`sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.FastWf
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys

public section

/-! ## 1. Hardware I/O & Clock-Tick Struct Schemas (`quartz_struct!`, `camelCase`) -/

-- 3-domain clock tick enables for `qCramAxiSoc`.
quartz_struct! SocClockTicks where
  tickAclkPos : BitVec 1
  tickAonPos  : BitVec 1
  tickAclkNeg : BitVec 1

-- External M0 `p_axi_*` AXI4-Lite slave response bundle.
quartz_struct! AxiLiteRsp where
  awready : BitVec 1
  wready  : BitVec 1
  b       : AxiLiteB
  arready : BitVec 1
  r       : AxiLiteR

-- External M0 `p_axi_*` AXI4-Lite master request bundle.
quartz_struct! AxiLiteReq where
  aw     : AxiLiteAddr
  w      : AxiLiteW
  bready : BitVec 1
  ar     : AxiLiteAddr
  rready : BitVec 1

-- Per-channel Mailbox `rbif_rdram1kx32_{0,1}` MBIST control pins.
quartz_struct! MboxRbifIn where
  ramaddr   : BitVec 10
  ramaddrb  : BitVec 10
  ramcen    : BitVec 1
  ramcenb   : BitVec 1
  ramtrm    : BitVec 16
  ramwdatab : BitVec 32
  ramwenb   : BitVec 32

-- External Mailbox handshake & write-data pins.
quartz_struct! SocExtMboxIn where
  wValid : BitVec 1
  wDone  : BitVec 1
  wAbort : BitVec 1
  rReady : BitVec 1
  wDat   : BitVec 32

-- External `CoreUser` sideband inputs (`protect` is closed internally from `st.fdreCosim.q`).
quartz_struct! SocCoreUserExtIn where
  satpAsid    : BitVec 9
  privilege   : BitVec 2
  defaultUser : BitVec 2
  defaultMm   : BitVec 1

-- Truly external `idleSleep` inputs (internal M2 `dbus*` & M0 `pbus*` taps wired closed-loop).
quartz_struct! SocIdleExtIn where
  wfiActive   : BitVec 1
  ibusArValid : BitVec 1
  ibusRValid  : BitVec 1
  ibusRReady  : BitVec 1
  ibusRLast   : BitVec 1

-- External Mailbox SRAM wrapper clock, trim, MBIST/ATPG, and blackbox macro pins.
quartz_struct! MboxSramExtIn where
  aclk        : BitVec 1
  sramTrm     : BitVec 3
  cmBist      : BitVec 1
  cmAtpg      : BitVec 1
  rbif0Ramclk  : BitVec 1
  rbif0Ramclkb : BitVec 1
  rbif0       : MboxRbifIn
  rbif1       : MboxRbifIn
  bbOutQa0    : BitVec 32
  bbOutQa1    : BitVec 32

end

@[expose] public section

/-! ## 2. Canonical `5,803`-FF `CramAxiSocState`, I/O Bundles & Exact Flop-Count Proof -/

/-- Canonical disjoint `5,803`-FF V2 `cram_axi` SoC state:
- `crossbar`  (`754` FF, `aclk↑`: `713` async-clear + `3` async-set + `38` sync-only)
- `adapter0`  (`248` FF, `aclk↑`, async-clear; M0 `p_axi`)
- `adapter1`  (`248` FF, `aclk↑`, async-clear; M1 `CsrSubsys`)
- `fdreCosim` (`1` FF, `aclk↑`, async-clear)
- `mboxSram0` (`64` FF, `aclk↓`, TX Mailbox SRAM wrapper)
- `mboxSram1` (`64` FF, `aclk↓`, RX Mailbox SRAM wrapper)
- `csrSubsys` (`4,424` FF = `3,062 aclk↑ + 1,362 always_on↑`, sync-reset only) -/
abbrev CramAxiSocState : QType := .struct "CramAxiSocState"
  [ ("crossbar",  CrossbarState.qtype)
  , ("adapter0",  AxiAxilAdapterState.qtype)
  , ("adapter1",  AxiAxilAdapterState.qtype)
  , ("fdreCosim", FdreState.qtype)
  , ("mboxSram0", RamObsState geom1024x32.dataW)
  , ("mboxSram1", RamObsState geom1024x32.dataW)
  , ("csrSubsys", CsrSubsysState) ]

/-- Closed-loop `qCramAxiSoc` top-level input bundle (all internal loops closed inside
  `qCramAxiSoc`).
-/
abbrev CramAxiSocIn : QType := .struct "CramAxiSocIn"
  [ ("ticks",         SocClockTicks.qtype)
  , ("rst",           .bool)
  , ("jtagTrstN",     .bool)
  , ("dbusAw",        AxiSlaveAddrChan.qtype)
  , ("dbusW",         AxiWChan.qtype)
  , ("dbusBready",    .bool)
  , ("dbusAr",        AxiSlaveAddrChan.qtype)
  , ("dbusRready",    .bool)
  , ("pAxiRsp",       AxiLiteRsp.qtype)
  , ("m2WrIn",        AxiMasterWrIn.qtype)
  , ("m2RdIn",        AxiMasterRdIn.qtype)
  , ("irqBanks",      .array (.bits 16) 20)
  , ("extMbox",       SocExtMboxIn.qtype)
  , ("coreUserExt",   SocCoreUserExtIn.qtype)
  , ("trimmingReset", .bits 8)
  , ("debugResetOut", .bool)
  , ("idleExt",       SocIdleExtIn.qtype)
  , ("mboxSram",      MboxSramExtIn.qtype) ]

/-- Closed-loop `qCramAxiSoc` top-level output bundle exposing all silicon POs (`663` connected
  bits).
-/
abbrev CramAxiSocOut : QType := .struct "CramAxiSocOut"
  [ ("dbusAwready",         .bool)
  , ("dbusWready",          .bool)
  , ("dbusB",               AxiBChan.qtype)
  , ("dbusArready",         .bool)
  , ("dbusR",               AxiRChan.qtype)
  , ("pAxiReq",             AxiLiteReq.qtype)
  , ("m2Aw",                AxiAddrChan.qtype)
  , ("m2W",                 AxiWChan.qtype)
  , ("m2Bready",            .bool)
  , ("m2Ar",                AxiAddrChan.qtype)
  , ("m2Rready",            .bool)
  , ("cpuIrq",              .bits 32)
  , ("vexReset",            .bool)
  , ("vexDebugReset",       .bool)
  , ("externalResetVector", .bits 32)
  , ("coreuserVex",         .bits 8)
  , ("vexMm",               .bool)
  , ("sleepReq",            .bool)
  , ("mboxWReady",          .bool)
  , ("mboxRValid",          .bool)
  , ("mboxRDone",           .bool)
  , ("mboxRAbort",          .bool)
  , ("mboxRDat",            .bits 32)
  , ("mboxRam0",            RamOut geom1024x32)
  , ("mboxRam1",            RamOut geom1024x32) ]

/-- Exact `5,803`-FF budget & padding-freedom certificate for `CramAxiSocState`:
- Subsystem sum: `1,250` AxiFabric + `129` SocSramWrappers + `4,424` CsrSubsys = `5,803` FF,
- Domain sum:    `4,313` `aclk↑` + `1,362` `always_on↑` + `128` `aclk↓` = `5,803` FF. -/
theorem cramAxiSoc_exact_5803 :
    CrossbarState.qtype.size = 754 ∧
    AxiAxilAdapterState.qtype.size = 248 ∧
    FdreState.qtype.size = 1 ∧
    (RamObsState geom1024x32.dataW).size = 64 ∧
    CsrSubsysState.size = 4424 ∧
    (CrossbarState.qtype.size + 2 * AxiAxilAdapterState.qtype.size) = 1250 ∧
    (2 * (RamObsState geom1024x32.dataW).size + FdreState.qtype.size) = 129 ∧
    (1250 + 129 + 4424 = 5803) ∧
    (4313 + 1362 + 128 = 5803) ∧
    CramAxiSocState.size = 5803 ∧
    CramAxiSocState.wf = true ∧
    CramAxiSocState.hasNoPadding = true := by
  decide

/-! ## 3. Standalone `WholeChipWiringSpec` Async-Reset Overlay & Channel Helpers -/

/-- Standalone combinational async-reset overlay for `CrossbarState` (`713` async-clear + `3`
async-set `wSelectNew := 1` + `38` sync-only arbiter flops preserved: `rArb` `10` + `bArb` `10` +
`6×3` master arbs). -/
def qCrossbarAsyncRst : QCombModule CrossbarState.qtype CrossbarState.qtype :=
  mkCombE "crossbar_async_rst" fun cb =>
    let rdMDef : CrossbarRdMasterState.qtype.interp := CrossbarRdMasterState.qtype.default
    let wrMDef : CrossbarWrMasterState.qtype.interp := CrossbarWrMasterState.qtype.default
    let wrOwnDef : CrossbarWrMasterOwnState.qtype.interp := CrossbarWrMasterOwnState.qtype.default
    let rdDef : CrossbarRdState.qtype.interp := CrossbarRdState.qtype.default
    let wrDef : CrossbarWrState.qtype.interp := CrossbarWrState.qtype.default
    (quartz|
      let rdMs := $(qMapArray 2
        (fun _ cur => (quartz| { const(rdMDef) with arb := ($cur).arb }))
        3 (quartz| cb.rd.masters))
      let wrMs := $(qMapArray 2
        (fun _ cur =>
          (quartz|
            let ownSet : CrossbarWrMasterOwnState.qtype := { const(wrOwnDef) with wSelectNew :=
              true }
            { const(wrMDef) with arb := ($cur).arb, own := ownSet }))
        3 (quartz| cb.wr.masters))
      let rd' : CrossbarRdState.qtype := { const(rdDef) with rArb := cb.rd.rArb, masters := rdMs }
      let wr' : CrossbarWrState.qtype := { const(wrDef) with bArb := cb.wr.bArb, masters := wrMs }
      { rd := rd', wr := wr' : CrossbarState.qtype })

theorem qCrossbarAsyncRst_wf : qCrossbarAsyncRst.Wf := by
  dsimp only [QCombModule.Wf, qCrossbarAsyncRst, mkCombE, qMapArray]
  fast_quartz_wf

/-- Convert a crossbar master `AxiAddrChan` to an adapter slave `AxiAdapterAddrChan`. -/
def addrToAdapter {var fn} (c : QExpr var fn AxiAddrChan.qtype) :
    QEExpr var fn AxiAdapterAddrChan.qtype :=
  (quartz|
    let c := $c
    { id := c.payload.id, addr := c.payload.addr, len := c.payload.len,
      size := c.payload.size, burst := c.payload.burst, lock := c.payload.lock,
      cache := c.payload.cache, prot := c.payload.prot, valid := c.valid
      : AxiAdapterAddrChan.qtype })

/-- Convert a crossbar master `AxiWChan` to an adapter slave `AxiAdapterWChan`. -/
def wToAdapter {var fn} (c : QExpr var fn AxiWChan.qtype) :
    QEExpr var fn AxiAdapterWChan.qtype :=
  (quartz|
    let c := $c
    { data := c.payload.data, strb := c.payload.strb,
      last := c.payload.last, valid := c.valid : AxiAdapterWChan.qtype })

/-- Build a `MboxRamCmd` (`1024×32` unmasked) from a `SyncFifoState` & write word. -/
def mkMboxRamCmd {var fn}
    (fifo : QExpr var fn SyncFifoState.qtype)
    (we re : QExpr var fn .bool) (wdata : QExpr var fn (.bits 32)) :
    QEExpr var fn MboxRamCmd :=
  (quartz|
    let f := $fifo
    { wr := { wr_en := $we, wr_mask := 0#0, wr_addr := f.produce, wr_data := $wdata },
      rd := { rd_en := $re, rd_addr := f.consume } : MboxRamCmd })

/-! ## 4. Closed-Loop `5,803`-FF `qCramAxiSoc` Composition (`FastWf.bindQFns`, Modular `.Wf`) -/

def cramAxiSocStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair CramAxiSocState CramAxiSocIn)
      (.pair CramAxiSocState CramAxiSocOut) :=
  let adZero : AxiAxilAdapterState.qtype.interp := AxiAxilAdapterState.qtype.default
  FastWf.bindQFns (qAxiCrossbar.step var fn) fun cbFn =>
  FastWf.bindQFns (qCrossbarAsyncRst.body var fn) fun cbAsyncFn =>
  FastWf.bindQFns (qAxiAxilAdapter.step var fn) fun adFn =>
  FastWf.bindQFns (qFdreCosim.step var fn) fun fdFn =>
  FastWf.bindQFns (qRam1024x32Unmasked.step var fn) fun ramFn =>
  FastWf.bindQFns (csrBridgeFn var fn) fun brFn =>
  FastWf.bindQFns (qCsrSubsys.step var fn) fun csrFn =>
  (quartz|
    fn step_cram_axi_soc
        (arg : .pair CramAxiSocState CramAxiSocIn) :
        .pair CramAxiSocState CramAxiSocOut :=
      let (st, inp) := arg
      let rst   := inp.rst
      let tkPos := inp.ticks.tickAclkPos
      let tkAon := inp.ticks.tickAonPos
      let tkNeg := inp.ticks.tickAclkNeg

      -- Phase 1: Pure Moore outputs (`adapter0`, `adapter1`, `fdreCosim`) breaking all bus cycles
      let ad0Out := $(adapterCombOut (quartz| st.adapter0))
      let ad1Out := $(adapterCombOut (quartz| st.adapter1))
      let fdreQ  := st.fdreCosim.q

      -- Phase 2: `1 → 3` AXI4 Crossbar (`M0 = adapter0`, `M1 = adapter1`, `M2 = external
      -- dbus_axi_*`)
      let m0Wr : AxiMasterWrIn.qtype := {
        awready := ad0Out.wrSlave.awready, wready := ad0Out.wrSlave.wready,
        bid := ad0Out.wrSlave.bid, bresp := ad0Out.wrSlave.bresp,
        buser := false, bvalid := ad0Out.wrSlave.bvalid
      }
      let m1Wr : AxiMasterWrIn.qtype := {
        awready := ad1Out.wrSlave.awready, wready := ad1Out.wrSlave.wready,
        bid := ad1Out.wrSlave.bid, bresp := ad1Out.wrSlave.bresp,
        buser := false, bvalid := ad1Out.wrSlave.bvalid
      }
      let m0Rd : AxiMasterRdIn.qtype := {
        arready := ad0Out.sArready, rid := ad0Out.rdSlave.rid,
        rdata := ad0Out.rdSlave.rdata, rresp := ad0Out.rdSlave.rresp,
        rlast := ad0Out.rdSlave.rlast, ruser := false, rvalid := ad0Out.rdSlave.rvalid
      }
      let m1Rd : AxiMasterRdIn.qtype := {
        arready := ad1Out.sArready, rid := ad1Out.rdSlave.rid,
        rdata := ad1Out.rdSlave.rdata, rresp := ad1Out.rdSlave.rresp,
        rlast := ad1Out.rdSlave.rlast, ruser := false, rvalid := ad1Out.rdSlave.rvalid
      }
      let mWrArr0 : AxiMasterWrInArray3.qtype := const(AxiMasterWrInArray3.qtype.default)
      let mWrArr1 := { mWrArr0 with ports := (mWrArr0.ports)[0#2 := m0Wr] }
      let mWrArr2 := { mWrArr1 with ports := (mWrArr1.ports)[1#2 := m1Wr] }
      let mWrArr  := { mWrArr2 with ports := (mWrArr2.ports)[2#2 := inp.m2WrIn] }
      let mRdArr0 : AxiMasterRdInArray3.qtype := const(AxiMasterRdInArray3.qtype.default)
      let mRdArr1 := { mRdArr0 with ports := (mRdArr0.ports)[0#2 := m0Rd] }
      let mRdArr2 := { mRdArr1 with ports := (mRdArr1.ports)[1#2 := m1Rd] }
      let mRdArr  := { mRdArr2 with ports := (mRdArr2.ports)[2#2 := inp.m2RdIn] }
      let cbIn : CrossbarIn.qtype := {
        rst := rst, sAw := inp.dbusAw, sW := inp.dbusW, sBready := inp.dbusBready,
        sAr := inp.dbusAr, sRready := inp.dbusRready, mWr := mWrArr, mRd := mRdArr
      }
      let (cbRun, cbOut) := cbFn((st.crossbar, cbIn))

      -- Phase 3A: Closed-loop `CsrBus` transaction decode + `2 ×` Mailbox SRAM wrappers (`aclk↓`)
      let csrBusIn : CsrBusCore.qtype := {
        awValid := ad1Out.mAw.valid, wValid := ad1Out.mW.valid, bReady := ad1Out.mBready,
        arValid := ad1Out.mAr.valid, rReady := ad1Out.mRready,
        awAddr := ad1Out.mAw.addr[31:2], arAddr := ad1Out.mAr.addr[31:2],
        wStrb := ad1Out.mW.strb, wData := ad1Out.mW.data
      }
      let brPre := brFn({ rst := rst, st := st.csrSubsys.bridge, bus := csrBusIn,
        datR := 0#32 : CsrBridgeStepIn.qtype })
      let csrTxn := brPre.txn

      let mbSt := st.csrSubsys.mailbox.mailbox
      let mcSt := st.csrSubsys.mailbox.mbClient
      let txFifo := mbSt.txFifo
      let rxFifo := mbSt.rxFifo
      let lb := mbSt.loopback
      let mAbInProg := mbSt.endpoint.fsm.abortInProgress
      let mWdataRe  := mbSt.endpoint.csr.wdata.re
      let mcWdataRe := mcSt.endpoint.csr.wdata.re
      let txWritable := txFifo.level != 1024#11
      let rxWritable := rxFifo.level != 1024#11
      let mbRValid := if lb then (mcWdataRe || mcSt.wPending) else inp.extMbox.wValid
      let mbRReady := rxWritable && mbRValid
      let mcRdataWe := $csrHitRe(csrTxn, bankMbClient,
        LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox.offRdata)
      let mRdataWe  := $csrHitRe(csrTxn, bankMailbox,
        LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox.offRdata)
      let mbWReady := if lb then mcRdataWe else inp.extMbox.rReady
      let txDoWr := mWdataRe && txWritable && !mAbInProg
      let txDoRd := (txFifo.level != 0#11) && (!txFifo.readable || mbWReady)
      let rxDoWr := mbRReady && !mAbInProg
      let rxDoRd := (rxFifo.level != 0#11) && (!rxFifo.readable || mRdataWe)
      let rxWData := if lb then mcSt.endpoint.csr.wdata.storage else inp.extMbox.wDat
      let txCmd :=
        $(mkMboxRamCmd (quartz| txFifo) (quartz| txDoWr) (quartz| txDoRd) (quartz|
          mbSt.endpoint.csr.wdata.storage))
      let rxCmd :=
        $(mkMboxRamCmd (quartz| rxFifo) (quartz| rxDoWr) (quartz| rxDoRd) (quartz| rxWData))
      let rb0 := inp.mboxSram.rbif0
      let rb1 := inp.mboxSram.rbif1
      let ram0In : RamIn geom1024x32 := {
        tickRdClkNeg := tkNeg, wrClk := false, rdClk := inp.mboxSram.aclk,
        cmd := txCmd, sramTrm := inp.mboxSram.sramTrm,
        rbsA := { clk := inp.mboxSram.rbif0Ramclk,  cen := rb0.ramcen,  addr := rb0.ramaddr,
          wen := 0#32,        gwen := false, wdata := 0#32 : RbsPort 10 32 },
        rbsB := { clk := inp.mboxSram.rbif0Ramclkb, cen := rb0.ramcenb, addr := rb0.ramaddrb,
          wen := rb0.ramwenb, gwen := false, wdata := rb0.ramwdatab : RbsPort 10 32 },
        rbsRamTrm := rb0.ramtrm, cmBist := inp.mboxSram.cmBist,
        cmAtpg := inp.mboxSram.cmAtpg, bbOutQa := inp.mboxSram.bbOutQa0
      }
      let ram1In : RamIn geom1024x32 := {
        tickRdClkNeg := tkNeg, wrClk := false, rdClk := inp.mboxSram.aclk,
        cmd := rxCmd, sramTrm := inp.mboxSram.sramTrm,
        rbsA := { clk := inp.mboxSram.rbif0Ramclk,  cen := rb1.ramcen,  addr := rb1.ramaddr,
          wen := 0#32,        gwen := false, wdata := 0#32 : RbsPort 10 32 },
        rbsB := { clk := inp.mboxSram.rbif0Ramclkb, cen := rb1.ramcenb, addr := rb1.ramaddrb,
          wen := rb1.ramwenb, gwen := false, wdata := rb1.ramwdatab : RbsPort 10 32 },
        rbsRamTrm := rb1.ramtrm, cmBist := inp.mboxSram.cmBist,
        cmAtpg := inp.mboxSram.cmAtpg, bbOutQa := inp.mboxSram.bbOutQa1
      }
      let (ram0Nxt, ram0Out) := ramFn((st.mboxSram0, ram0In))
      let (ram1Nxt, ram1Out) := ramFn((st.mboxSram1, ram1In))

      -- Phase 3B: `CsrSubsys` (`4,424` FF) with closed-loop `protect`, `mailboxRdata`, & internal
      -- `idleMon` taps
      let mboxSideIn : MailboxSideIn.qtype := {
        wValid := inp.extMbox.wValid, wDone := inp.extMbox.wDone,
        wAbort := inp.extMbox.wAbort, rReady := inp.extMbox.rReady,
        mailboxRdata := ram1Out.rdData, mbClientRdat := ram0Out.rdData
      }
      let cuSideIn : CoreUserSideIn.qtype := {
        protect := fdreQ,
        satpAsid := inp.coreUserExt.satpAsid, privilege := inp.coreUserExt.privilege,
        defaultUser := inp.coreUserExt.defaultUser, defaultMm := inp.coreUserExt.defaultMm
      }
      let idleMonIn : CsrIdleMonIn.qtype := {
        wfiActive := inp.idleExt.wfiActive,
        ibusR := { arValid := inp.idleExt.ibusArValid, rValid := inp.idleExt.ibusRValid,
                   rReady := inp.idleExt.ibusRReady,
                     rLast := inp.idleExt.ibusRLast : AxiBurstRdMon.qtype },
        dbusR := { arValid := (cbOut.mAr.ports)[2#2].valid, rValid := inp.m2RdIn.rvalid,
                   rReady := (cbOut.mRready)[2#2],
                     rLast := inp.m2RdIn.rlast : AxiBurstRdMon.qtype },
        dbusW := { awValid := (cbOut.mAw.ports)[2#2].valid, wValid := (cbOut.mWb.w)[2#2].valid,
                   bValid := inp.m2WrIn.bvalid,
                     bReady := (cbOut.mWb.bready)[2#2] : AxiWrMon.qtype },
        pbusR := { arValid := ad0Out.mAr.valid, rValid := inp.pAxiRsp.r.valid,
                   rReady := ad0Out.mRready : AxiLiteRdMon.qtype },
        pbusW := { awValid := ad0Out.mAw.valid, wValid := ad0Out.mW.valid,
                   bValid := inp.pAxiRsp.b.valid, bReady := ad0Out.mBready : AxiWrMon.qtype }
      }
      let csrIn : CsrSubsysIn.qtype := {
        ticks := { tickAclk := tkPos, tickAon := tkAon : CsrSubsysTicks.qtype },
        rst := rst, csrBus := csrBusIn, irqBanks := inp.irqBanks,
        mboxSide := mboxSideIn, coreUserSide := cuSideIn,
        trimmingReset := inp.trimmingReset, debugResetOut := inp.debugResetOut,
        idleMon := idleMonIn
      }
      let (csrNxt, csrOut) := csrFn((st.csrSubsys, csrIn))

      -- Phase 3C: Closed-loop `adapter0` (`M0` → `p_axi_*`) & `adapter1` (`M1` → `CsrSubsys`)
      let ad0SAw := $(addrToAdapter (quartz| (cbOut.mAw.ports)[0#2]))
      let ad0SW  := $(wToAdapter    (quartz| (cbOut.mWb.w)[0#2]))
      let ad0SAr := $(addrToAdapter (quartz| (cbOut.mAr.ports)[0#2]))
      let ad0In : AxiAxilAdapterIn.qtype := {
        rst := rst,
        sAw := ad0SAw, sW := ad0SW, sBready := (cbOut.mWb.bready)[0#2],
        sAr := ad0SAr, sRready := (cbOut.mRready)[0#2],
        mAwready := inp.pAxiRsp.awready, mWready := inp.pAxiRsp.wready, mB := inp.pAxiRsp.b,
        mArready := inp.pAxiRsp.arready, mR := inp.pAxiRsp.r
      }
      let ad1SAw := $(addrToAdapter (quartz| (cbOut.mAw.ports)[1#2]))
      let ad1SW  := $(wToAdapter    (quartz| (cbOut.mWb.w)[1#2]))
      let ad1SAr := $(addrToAdapter (quartz| (cbOut.mAr.ports)[1#2]))
      let csrRsp := csrOut.csrRsp
      let ad1In : AxiAxilAdapterIn.qtype := {
        rst := rst,
        sAw := ad1SAw, sW := ad1SW, sBready := (cbOut.mWb.bready)[1#2],
        sAr := ad1SAr, sRready := (cbOut.mRready)[1#2],
        mAwready := csrRsp.awReady, mWready := csrRsp.wReady,
        mB := { resp := csrRsp.bResp, valid := csrRsp.bValid : AxiLiteB.qtype },
        mArready := csrRsp.arReady,
        mR := { data := csrRsp.rData, resp := csrRsp.rResp,
          valid := csrRsp.rValid : AxiLiteR.qtype }
      }
      let (ad0Run, _ad0Out) := adFn((st.adapter0, ad0In))
      let (ad1Run, _ad1Out) := adFn((st.adapter1, ad1In))

      -- Phase 3D: Closed-loop `fdreCosim` (`1` FF, `aclk↑` with async clear, `CE :=
      -- coreUser.csr.protect`, `D := 1`)
      let fdIn : FdreIn.qtype := { rst := rst, ce := csrOut.coreuserProtectCe, d := true }
      let (fdRun, _fdQ) := fdFn((st.fdreCosim, fdIn))

      -- Phase 4: 3-domain clock gating + exact `WholeChipWiringSpec` async-reset overlay
      let cbNxt    := if tkPos then cbRun else if rst then cbAsyncFn(st.crossbar) else st.crossbar
      let ad0Nxt   := if rst then const(adZero) else if tkPos then ad0Run else st.adapter0
      let ad1Nxt   := if rst then const(adZero) else if tkPos then ad1Run else st.adapter1
      let fdNxt    := if rst then { q :=
        false : FdreState.qtype } else if tkPos then fdRun else st.fdreCosim
      let sram0Nxt := if tkNeg then ram0Nxt else st.mboxSram0
      let sram1Nxt := if tkNeg then ram1Nxt else st.mboxSram1

      let st' : CramAxiSocState := {
        crossbar := cbNxt, adapter0 := ad0Nxt, adapter1 := ad1Nxt,
        fdreCosim := fdNxt, mboxSram0 := sram0Nxt, mboxSram1 := sram1Nxt,
        csrSubsys := csrNxt
      }
      let pAxiReq : AxiLiteReq.qtype := {
        aw := ad0Out.mAw, w := ad0Out.mW, bready := ad0Out.mBready,
        ar := ad0Out.mAr, rready := ad0Out.mRready
      }
      let cpuIrq : .bits 32 := 0#1 ++ csrOut.extIrq30 ++ 0#6 ++ csrOut.extIrq23_0
      let out : CramAxiSocOut := {
        dbusAwready := cbOut.sAwready, dbusWready := cbOut.sWready, dbusB := cbOut.sB,
        dbusArready := cbOut.sArready, dbusR := cbOut.sR,
        pAxiReq := pAxiReq,
        m2Aw := (cbOut.mAw.ports)[2#2], m2W := (cbOut.mWb.w)[2#2],
          m2Bready := (cbOut.mWb.bready)[2#2],
        m2Ar := (cbOut.mAr.ports)[2#2], m2Rready := (cbOut.mRready)[2#2],
        cpuIrq := cpuIrq, vexReset := csrOut.vexReset,
        vexDebugReset := !inp.jtagTrstN,
        externalResetVector := 0x180#10 ++ inp.trimmingReset ++ 0#14,
        coreuserVex := csrOut.coreuserVex, vexMm := csrOut.vexMm,
        sleepReq := csrOut.sleepReq,
        mboxWReady := csrOut.mboxWReady, mboxRValid := csrOut.mboxRValid,
        mboxRDone := csrOut.mboxRDone, mboxRAbort := csrOut.mboxRAbort,
        mboxRDat := ram0Out.rdData,
        mboxRam0 := ram0Out, mboxRam1 := ram1Out
      }
      (st', out))

/-- Canonical `5,803`-FF 3-domain closed-loop V2 SoC module (`qCramAxiSoc`). -/
def qCramAxiSoc : QSeqModule CramAxiSocIn CramAxiSocState CramAxiSocOut :=
  mkSeq "cram_axi_soc" (fun {var fn} => cramAxiSocStepFn var fn)

/-! ## 5. Tick-Free Per-Domain Steppers (`aclk↑`, `always_on↑`, `aclk↓`) -/

/-- Tick-free `aclk↑` domain step (`4,313` FF active; `always_on` & `aclk↓` quiescent). -/
def stepCramAxiSocAclk (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) :
    CramAxiSocState.interp × CramAxiSocOut.interp :=
  qCramAxiSoc.stepFn st ((1#1, 0#1, 0#1, ()), inp.2)

/-- Tick-free `always_on↑` domain step (`1,362` FF active; `aclk↑` & `aclk↓` quiescent). -/
def stepCramAxiSocAon (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) :
    CramAxiSocState.interp × CramAxiSocOut.interp :=
  qCramAxiSoc.stepFn st ((0#1, 1#1, 0#1, ()), inp.2)

/-- Tick-free `aclk↓` domain step (`128` FF Mailbox SRAM wrappers active; `aclk↑` & `always_on`
  quiescent). -/
def stepCramAxiSocAclkNeg (st : CramAxiSocState.interp) (inp : CramAxiSocIn.interp) :
    CramAxiSocState.interp × CramAxiSocOut.interp :=
  qCramAxiSoc.stepFn st ((0#1, 0#1, 1#1, ()), inp.2)

/-! ## 6. Modular `.Wf` Certificate & Quiescence Lemmas (`<= std3`) -/

set_option maxHeartbeats 800000 in
/-- Modular `.Wf` proof composing all `7` pre-verified V2 child `*_wf` certificates
via `FastWf.QFnsRel.bindClosed` (`<= std3`). -/
theorem qCramAxiSoc_wf : qCramAxiSoc.Wf := by
  refine ⟨?_, QSeqModule.wf_bads_nil⟩
  intro var1 var2 fn1 fn2
  dsimp only [qCramAxiSoc, mkSeq, cramAxiSocStepFn,
    adapterCombOut, addrToAdapter, wToAdapter, mkMboxRamCmd]
  refine FastWf.QFnsRel.bindClosed qAxiCrossbar_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qCrossbarAsyncRst_wf fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qAxiAxilAdapter_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qFdreCosim_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qRam1024x32Unmasked_wf.1 fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed csrBridgeFn_wf fun _ _ => ?_
  refine FastWf.QFnsRel.bindClosed qCsrSubsys_wf.1 fun _ _ => ?_
  refine .retFn _ _ fun _ _ => ?_
  quartz_wf

/-- Direct denotational equation for `qCramAxiSoc.stepFn`. -/
theorem qCramAxiSoc_stepFn_eq (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp) :
    qCramAxiSoc.stepFn st inp =
      (cramAxiSocStepFn QType.interp QType.interpFn).interp (st, inp) :=
  rfl

/-- `aclk↓` quiescence: when `tickAclkNeg = 0#1`, both `64`-FF Mailbox SRAM wrappers hold state. -/
theorem qCramAxiSoc_mboxSram_quiescent (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp) (hNeg : inp.1.2.2.1 = 0#1) :
    let st' := (qCramAxiSoc.stepFn st inp).1
    st'.2.2.2.2.1 = st.2.2.2.2.1 ∧ st'.2.2.2.2.2.1 = st.2.2.2.2.2.1 := by
  rcases inp with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rest⟩
  dsimp only at hNeg
  subst hNeg
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]
  exact ⟨rfl, rfl⟩

/-- `aclk↑` quiescence (with `rst = 0#1`): when `tickAclkPos = 0#1 ∧ rst = 0#1`, all `1,251`
`AxiFabric` + `fdreCosim` flops hold state unchanged. -/
theorem qCramAxiSoc_fabric_quiescent (st : CramAxiSocState.interp)
    (inp : CramAxiSocIn.interp)
    (hPos : inp.1.1 = 0#1) (hRst : inp.2.1 = 0#1) :
    let st' := (qCramAxiSoc.stepFn st inp).1
    st'.1 = st.1 ∧ st'.2.1 = st.2.1 ∧ st'.2.2.1 = st.2.2.1 ∧ st'.2.2.2.1 = st.2.2.2.1 := by
  rcases inp with ⟨⟨tkPos, tkAon, tkNeg, ⟨⟩⟩, rst, rest⟩
  dsimp only at hPos hRst
  subst hPos; subst hRst
  dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
  rw [FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp, FastWf.bindQFns_interp, FastWf.bindQFns_interp,
      FastWf.bindQFns_interp]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
