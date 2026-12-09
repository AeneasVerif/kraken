/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x SoC Timer Peripherals (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers`)

Bridge-free Quartz V2 architectural modules for the two standalone SoC timers:
1. **`cramsoc_timer` (bank `28`):** `136` FF core (`70` FF CSR + `66` FF counter/event)
   + `32` FF co-owned `readBank` = **`168` FF** exact.
2. **`d11ctime` (bank `0`, dual-clock `aclk` / `always_on`):** `65` FF core (`32` FF `aclk`
   CSR + `33` FF `always_on` counter/heartbeat) + `32` FF co-owned `readBank` = **`97` FF** exact.

Strictly RTL + `.Wf` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`) -/

public section

-- `cramsoc_timer` CSR-side state (`70` FF).
quartz_struct! CramsocTimerCsrState where
  load               : BitVec 32
  reload             : BitVec 32
  en                 : BitVec 1
  updateValueStorage : BitVec 1
  updateValueRe      : BitVec 1
  pendingRe          : BitVec 1
  pendingR           : BitVec 1
  enable             : BitVec 1

-- `cramsoc_timer` counter & event state (`66` FF).
quartz_struct! CramsocTimerCoreState where
  valueStatus  : BitVec 32
  zeroPending  : BitVec 1
  zeroTriggerD : BitVec 1
  value        : BitVec 32

-- Complete `cramsoc_timer` state including co-owned `32`-FF `readBank` (`168` FF exact).
quartz_struct! CramsocTimerState where
  csr      : CramsocTimerCsrState
  core     : CramsocTimerCoreState
  readBank : BitVec 32

-- `cramsoc_timer` input bundle (explicit top-level `rst` + `CsrTxn`).
quartz_struct! CramsocTimerIn where
  rst : BitVec 1
  txn : CsrTxn

-- `cramsoc_timer` output bundle (`irq` + registered `datR`).
quartz_struct! CramsocTimerOut where
  irq  : BitVec 1
  datR : BitVec 32

-- `d11ctime` `aclk`-domain CSR state (`32` FF).
quartz_struct! D11cTimeCsrState where
  control : BitVec 32

-- `d11ctime` `always_on`-domain counter & heartbeat state (`33` FF).
quartz_struct! D11cTimeAonState where
  counter   : BitVec 32
  heartbeat : BitVec 1

-- Complete `d11ctime` state including co-owned `32`-FF `readBank` (`97` FF exact).
quartz_struct! D11cTimeState where
  csr      : D11cTimeCsrState
  aon      : D11cTimeAonState
  readBank : BitVec 32

-- `d11ctime` dual-clock input bundle (`rst`, `tickAclk`, `tickAon`, `txn`).
quartz_struct! D11cTimeIn where
  rst      : BitVec 1
  tickAclk : BitVec 1
  tickAon  : BitVec 1
  txn      : CsrTxn

-- `d11ctime` output bundle (`heartbeat` + registered `datR`).
quartz_struct! D11cTimeOut where
  heartbeat : BitVec 1
  datR      : BitVec 32

end

@[expose] public section

/-! ## 2. Named Register-Offset & Reset Constants -/

def offTimerLoad        : Nat := 0
def offTimerReload      : Nat := 1
def offTimerEn          : Nat := 2
def offTimerUpdateValue : Nat := 3
def offTimerValue       : Nat := 4
def offTimerEvStatus    : Nat := 5
def offTimerEvPending   : Nat := 6
def offTimerEvEnable    : Nat := 7

def offD11cControl      : Nat := 0
def offD11cHeartbeat    : Nat := 1
def d11cResetCount      : Nat := 400000

/-! ## 3. `cramsoc_timer` (`136` FF Core + `32` FF `readBank` = `168` FF, Bank `28`) -/

def stepCramsocTimer {var fn}
    (st : QExpr var fn CramsocTimerState.qtype) (inp : QExpr var fn CramsocTimerIn.qtype) :
    QEExpr var fn (.pair CramsocTimerState.qtype CramsocTimerOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let rst := inp.rst; let txn := inp.txn
    let csr := st.csr; let core := st.core
    let valC := core.value; let zTrig := valC == 0#32
    let updReg : CsrPulseReg 1 := { storage := csr.updateValueStorage, re := csr.updateValueRe }
    let upd' :=
      $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankCramsocTimer offTimerUpdateValue (quartz|
        updReg))
    let pendReg : CsrPulseReg 1 := { storage := csr.pendingR, re := csr.pendingRe }
    let pend' :=
      $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankCramsocTimer offTimerEvPending (quartz|
        pendReg))
    let valNext := if rst then 0#32
                   else if csr.en then (if zTrig then csr.reload else valC - 1#32)
                   else csr.load
    let clrMask := $csrPulseRegMask(pendReg)
    let evCur : EventFlexState 1 := { pending := core.zeroPending, triggerD := core.zeroTriggerD }
    let ev' := $(stepEventFlex (quartz| rst) (quartz| true) (quartz| true)
                  (quartz| false) (quartz| clrMask) (quartz| zTrig) (quartz| evCur))
    let csr' : CramsocTimerCsrState.qtype := {
      load               := $csrStorage(rst, txn, bankCramsocTimer, offTimerLoad, csr.load),
      reload             := $csrStorage(rst, txn, bankCramsocTimer, offTimerReload, csr.reload),
      en                 := $csrStorage(rst, txn, bankCramsocTimer, offTimerEn, csr.en),
      updateValueStorage := upd'.storage,
      updateValueRe      := upd'.re,
      pendingRe          := pend'.re,
      pendingR           := pend'.storage,
      enable             := $csrStorage(rst, txn, bankCramsocTimer, offTimerEvEnable, csr.enable)
    }
    let core' : CramsocTimerCoreState.qtype := {
      valueStatus  := if rst then 0#32 else if csr.updateValueRe then valC else core.valueStatus,
      zeroPending  := ev'.pending,
      zeroTriggerD := ev'.triggerD,
      value        := valNext
    }
    let rbCur : CsrReadBankState 32 := { datR := st.readBank }
    let (rb',
      datR) := $(stepReadBankTable (outW := 32) bankCramsocTimer (quartz| rbCur) (quartz| txn.adr)
      [ rbEntry offTimerLoad        (quartz| csr.load)
      , rbEntry offTimerReload      (quartz| csr.reload)
      , rbEntry offTimerEn          (quartz| csr.en)
      , rbEntry offTimerUpdateValue (quartz| csr.updateValueStorage)
      , rbEntry offTimerValue       (quartz| core.valueStatus)
      , rbEntry offTimerEvStatus    (quartz| zTrig)
      , rbEntry offTimerEvPending   (quartz| core.zeroPending)
      , rbEntry offTimerEvEnable    (quartz| csr.enable) ])
    let st' : CramsocTimerState.qtype := { csr := csr', core := core', readBank := rb'.datR }
    let out : CramsocTimerOut.qtype := { irq := $eventIrqOut(core.zeroPending, csr.enable),
      datR := datR }
    (st', out))

def qCramsocTimer : QSeqModule CramsocTimerIn.qtype CramsocTimerState.qtype CramsocTimerOut.qtype :=
  mkSeq "cramsoc_timer" (quartz|
    fn step_cramsoc_timer (arg : .pair CramsocTimerState.qtype CramsocTimerIn.qtype) :
        .pair CramsocTimerState.qtype CramsocTimerOut.qtype :=
      $(stepCramsocTimer (quartz| arg.1) (quartz| arg.2)))

/-! ## 4. `d11ctime` (`65` FF Core + `32` FF `readBank` = `97` FF, Bank `0`, Dual-Clock) -/

/-- `aclk`-domain CSR update for `d11ctime` (`32` FF, resets to `400,000`). -/
def stepD11cTimeCsr {var fn}
    (rst : QExpr var fn .bool) (csr : QExpr var fn D11cTimeCsrState.qtype)
    (txn : QExpr var fn CsrTxn.qtype) : QEExpr var fn D11cTimeCsrState.qtype :=
  (quartz|
    let rst := $rst; let csr := $csr; let txn := $txn
    { control := $csrStorageInit(d11cResetCount, rst, txn, bankD11cTime, offD11cControl,
      csr.control)
      : D11cTimeCsrState.qtype })

/-- `always_on`-domain down-counter and heartbeat toggle for `d11ctime` (`33` FF). -/
def stepD11cTimeAon {var fn}
    (rst : QExpr var fn .bool) (csr : QExpr var fn D11cTimeCsrState.qtype)
    (aon : QExpr var fn D11cTimeAonState.qtype) : QEExpr var fn D11cTimeAonState.qtype :=
  (quartz|
    let rst := $rst; let csr := $csr; let aon := $aon
    let cnt := aon.counter; let hb := aon.heartbeat; let isZ := cnt == 0#32
    { counter   := if rst then $(d11cResetCount)#32 else if isZ then csr.control else cnt - 1#32,
      heartbeat := if rst then false else if isZ then !hb else hb
      : D11cTimeAonState.qtype })

def stepD11cTime {var fn}
    (st : QExpr var fn D11cTimeState.qtype) (inp : QExpr var fn D11cTimeIn.qtype) :
    QEExpr var fn (.pair D11cTimeState.qtype D11cTimeOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let rst := inp.rst; let txn := inp.txn
    let csrRun := $(stepD11cTimeCsr (quartz| rst) (quartz| st.csr) (quartz| txn))
    let aonRun := $(stepD11cTimeAon (quartz| rst) (quartz| st.csr) (quartz| st.aon))
    let rbCur : CsrReadBankState 32 := { datR := st.readBank }
    let (rbRun,
      datR) := $(stepReadBankTable (outW := 32) bankD11cTime (quartz| rbCur) (quartz| txn.adr)
      [ rbEntry offD11cControl   (quartz| st.csr.control)
      , rbEntry offD11cHeartbeat (quartz| st.aon.heartbeat) ])
    let st' : D11cTimeState.qtype := {
      csr      := if inp.tickAclk then csrRun else st.csr,
      aon      := if inp.tickAon  then aonRun else st.aon,
      readBank := if inp.tickAclk then rbRun.datR else st.readBank
    }
    let out : D11cTimeOut.qtype := { heartbeat := st.aon.heartbeat, datR := datR }
    (st', out))

def qD11cTime : QSeqModule D11cTimeIn.qtype D11cTimeState.qtype D11cTimeOut.qtype :=
  mkSeq "d11ctime" (quartz|
    fn step_d11ctime (arg : .pair D11cTimeState.qtype D11cTimeIn.qtype) :
        .pair D11cTimeState.qtype D11cTimeOut.qtype :=
      $(stepD11cTime (quartz| arg.1) (quartz| arg.2)))

/-! ## 5. Exact Flop-Count, Zero-Padding, & `.Wf` Proofs (`<= std3`) -/

theorem timers_layout_checks :
    CramsocTimerCsrState.qtype.size = 70 ∧
    CramsocTimerCoreState.qtype.size = 66 ∧
    CramsocTimerState.qtype.size = 168 ∧
    CramsocTimerState.qtype.hasNoPadding = true ∧
    D11cTimeCsrState.qtype.size = 32 ∧
    D11cTimeAonState.qtype.size = 33 ∧
    D11cTimeState.qtype.size = 97 ∧
    D11cTimeState.qtype.hasNoPadding = true := by
  decide

theorem qCramsocTimer_wf : qCramsocTimer.Wf := by
  dsimp only [QSeqModule.Wf, qCramsocTimer, mkSeq, stepCramsocTimer,
    stepCsrPulseReg, stepEventFlex, stepReadBankTable, stepReadBankTableDyn,
    muxReadBankTable, rbEntry]
  quartz_wf

theorem qD11cTime_wf : qD11cTime.Wf := by
  dsimp only [QSeqModule.Wf, qD11cTime, mkSeq, stepD11cTime,
    stepD11cTimeCsr, stepD11cTimeAon, stepReadBankTable, stepReadBankTableDyn,
    muxReadBankTable, rbEntry]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
