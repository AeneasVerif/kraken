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
# Baochip-1x SoC System Control Peripherals (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl`)

Bridge-free Quartz V2 architectural modules for the four SoC system-control blocks:
1. **`idleSleep` (`13` FF):** `12`-FF `ActiveTimeoutState` (`aclk` domain) + `1`-FF
   `noIrqPending` (`always_on` domain, cleanly renaming netlist's inverted `cpu_int_active`).
2. **`resetStatus` (bank `26`):** `32`-FF boot-strap latch (`0x180#10 ++ trimmingReset ++ 0#14`)
   + `32`-FF co-owned `readBank` = **`64` FF** exact.
3. **`debugResetSync` (`2` FF):** 2-stage synchronous reset delay pipeline cleared on `rst`.
4. **`csr_wtest` (bank `3`):** `32`-FF RW test register + `32`-FF co-owned `readBank` =
   **`64` FF** exact (offset `0` reads `wtest`, offset `1` reads `wtest + 0x1000_0000`).

Strictly RTL + `.Wf` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`) -/

public section

-- AXI4 burst-read activity monitor pins.
quartz_struct! AxiBurstRdMon where
  arValid : BitVec 1
  rValid  : BitVec 1
  rReady  : BitVec 1
  rLast   : BitVec 1

-- AXI4-Lite read activity monitor pins.
quartz_struct! AxiLiteRdMon where
  arValid : BitVec 1
  rValid  : BitVec 1
  rReady  : BitVec 1

-- AXI4 / AXI4-Lite write activity monitor pins.
quartz_struct! AxiWrMon where
  awValid : BitVec 1
  wValid  : BitVec 1
  bValid  : BitVec 1
  bReady  : BitVec 1

-- `aclk`-domain bus-activity & 7-bit countdown state (`12` FF).
quartz_struct! ActiveTimeoutState where
  activeTimeout : BitVec 7
  ibusRActive   : BitVec 1
  dbusRActive   : BitVec 1
  dbusWActive   : BitVec 1
  pbusRActive   : BitVec 1
  pbusWActive   : BitVec 1

-- Complete `idleSleep` dual-clock state (`12` FF `aclk` + `1` FF `always_on` = `13` FF exact).
quartz_struct! IdleSleepState where
  timeout      : ActiveTimeoutState
  noIrqPending : BitVec 1

-- `idleSleep` dual-clock input bundle.
quartz_struct! IdleSleepIn where
  rst       : BitVec 1
  tickAclk  : BitVec 1
  tickAon   : BitVec 1
  wfiActive : BitVec 1
  irq30     : BitVec 1
  irq23_0   : BitVec 24
  ibusR     : AxiBurstRdMon
  dbusR     : AxiBurstRdMon
  dbusW     : AxiWrMon
  pbusR     : AxiLiteRdMon
  pbusW     : AxiWrMon

-- `resetStatus` state (`32` FF latch + `32` FF `readBank` = `64` FF exact).
quartz_struct! ResetStatusState where
  latchedValue : BitVec 32
  readBank     : BitVec 32

-- `resetStatus` input bundle.
quartz_struct! ResetStatusIn where
  rst           : BitVec 1
  txn           : CsrTxn
  trimmingReset : BitVec 8

-- `resetStatus` output bundle.
quartz_struct! ResetStatusOut where
  latchedValue : BitVec 32
  datR         : BitVec 32

-- `debugResetSync` 2-stage synchronous delay state (`2` FF exact).
quartz_struct! DebugResetSyncState where
  debugReset      : BitVec 1
  resetDebugLogic : BitVec 1

-- `debugResetSync` input bundle.
quartz_struct! DebugResetSyncIn where
  rst      : BitVec 1
  resetOut : BitVec 1

-- `csr_wtest` state (`32` FF storage + `32` FF `readBank` = `64` FF exact).
quartz_struct! CsrWtestState where
  wtest    : BitVec 32
  readBank : BitVec 32

-- `csr_wtest` input bundle.
quartz_struct! CsrWtestIn where
  rst : BitVec 1
  txn : CsrTxn

-- `csr_wtest` output bundle.
quartz_struct! CsrWtestOut where
  wtest : BitVec 32
  datR  : BitVec 32

end

@[expose] public section

/-! ## 2. Named Register-Offset Constants -/

def offResetStatus   : Nat := 0
def offWtest         : Nat := 0
def offWtestPlus     : Nat := 1
def wtestOffsetConst : Nat := 0x10000000

/-! ## 3. `idleSleep` (`13` FF, Dual-Clock `aclk` / `always_on`) -/

@[reducible] def nextNoIrqPending {var fn} (rst irq30 : QExpr var fn .bool)
    (irq23_0 : QExpr var fn (.bits 24)) : QExpr var fn .bool :=
  (quartz| if $rst then false else ($irq23_0 == 0#24) && !$irq30)

@[reducible] def stepBurstRdMon {var fn} (rst : QExpr var fn .bool)
    (m : QExpr var fn AxiBurstRdMon.qtype) (act : QExpr var fn .bool) :
    QExpr var fn (.pair .bool .bool) :=
  (quartz| ($qStepSrLatch($rst, ($m).arValid, ($m).rValid && ($m).rReady && ($m).rLast, $act),
            ($m).arValid || ($m).rValid || $act))

@[reducible] def stepLiteRdMon {var fn} (rst : QExpr var fn .bool)
    (m : QExpr var fn AxiLiteRdMon.qtype) (act : QExpr var fn .bool) :
    QExpr var fn (.pair .bool .bool) :=
  (quartz| ($qStepSrLatch($rst, ($m).arValid, ($m).rValid && ($m).rReady, $act),
            ($m).arValid || ($m).rValid || $act))

@[reducible] def stepWrMon {var fn} (rst : QExpr var fn .bool)
    (m : QExpr var fn AxiWrMon.qtype) (act : QExpr var fn .bool) :
    QExpr var fn (.pair .bool .bool) :=
  (quartz| ($qStepSrLatch($rst, ($m).awValid, ($m).bValid && ($m).bReady, $act),
            ($m).awValid || ($m).wValid || ($m).bValid || $act))

def stepIdleSleep {var fn}
    (st : QExpr var fn IdleSleepState.qtype) (inp : QExpr var fn IdleSleepIn.qtype) :
    QEExpr var fn (.pair IdleSleepState.qtype .bool) :=
  (quartz|
    let st := $st; let inp := $inp
    let rst := inp.rst; let toSt := st.timeout
    let (ib',  ibBusy)  := $stepBurstRdMon(rst, inp.ibusR, toSt.ibusRActive)
    let (dbR', dbRBusy) := $stepBurstRdMon(rst, inp.dbusR, toSt.dbusRActive)
    let (dbW', dbWBusy) := $stepWrMon(rst, inp.dbusW, toSt.dbusWActive)
    let (pbR', pbRBusy) := $stepLiteRdMon(rst, inp.pbusR, toSt.pbusRActive)
    let (pbW', pbWBusy) := $stepWrMon(rst, inp.pbusW, toSt.pbusWActive)
    let busBusy := (ibBusy || dbRBusy) || (dbWBusy || (pbRBusy || pbWBusy))
    let cnt := toSt.activeTimeout
    let cnt' := if rst then 0#7 else if busBusy then 64#7 else if cnt == 0#7 then 0#7 else cnt - 1#7
    let toRun : ActiveTimeoutState.qtype := {
      activeTimeout := cnt', ibusRActive := ib', dbusRActive := dbR',
      dbusWActive := dbW', pbusRActive := pbR', pbusWActive := pbW'
    }
    let noIrqRun := $nextNoIrqPending(rst, inp.irq30, inp.irq23_0)
    let st' : IdleSleepState.qtype := {
      timeout      := if inp.tickAclk then toRun    else toSt,
      noIrqPending := if inp.tickAon  then noIrqRun else st.noIrqPending
    }
    let sleepReady := inp.wfiActive && st.noIrqPending && !busBusy && (cnt == 0#7)
    (st', sleepReady))

def qIdleSleep : QSeqModule IdleSleepIn.qtype IdleSleepState.qtype .bool :=
  mkSeq "idle_sleep" (quartz|
    fn step_idle_sleep (arg : .pair IdleSleepState.qtype IdleSleepIn.qtype) :
        .pair IdleSleepState.qtype .bool :=
      $(stepIdleSleep (quartz| arg.1) (quartz| arg.2)))

/-! ## 4. `resetStatus` (`32` FF Latch + `32` FF `readBank` = `64` FF, Bank `26`) -/

def stepResetStatus {var fn}
    (st : QExpr var fn ResetStatusState.qtype) (inp : QExpr var fn ResetStatusIn.qtype) :
    QEExpr var fn (.pair ResetStatusState.qtype ResetStatusOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let cur := st.latchedValue
    let rstVal := 0x180#10 ++ inp.trimmingReset ++ 0#14
    let rbCur : CsrReadBankState 32 := { datR := st.readBank }
    let (rb',
      datR) := $(stepReadBankTable (outW :=
        32) bankResetStatus (quartz| rbCur) (quartz| inp.txn.adr)
      [ rbEntry offResetStatus (quartz| cur) ])
    let st' : ResetStatusState.qtype := {
      latchedValue := if inp.rst then rstVal else cur,
      readBank     := rb'.datR
    }
    let out : ResetStatusOut.qtype := { latchedValue := cur, datR := datR }
    (st', out))

def qResetStatus : QSeqModule ResetStatusIn.qtype ResetStatusState.qtype ResetStatusOut.qtype :=
  mkSeq "reset_status" (quartz|
    fn step_reset_status (arg : .pair ResetStatusState.qtype ResetStatusIn.qtype) :
        .pair ResetStatusState.qtype ResetStatusOut.qtype :=
      $(stepResetStatus (quartz| arg.1) (quartz| arg.2)))

/-! ## 5. `debugResetSync` (`2` FF) -/

def stepDebugResetSync {var fn}
    (st : QExpr var fn DebugResetSyncState.qtype) (inp : QExpr var fn DebugResetSyncIn.qtype) :
    QEExpr var fn (.pair DebugResetSyncState.qtype (.bits 2)) :=
  (quartz|
    let st := $st; let inp := $inp
    let st' : DebugResetSyncState.qtype := {
      debugReset      := if inp.rst then false else st.resetDebugLogic,
      resetDebugLogic := if inp.rst then false else inp.resetOut
    }
    (st', st.debugReset ++ st.resetDebugLogic))

def qDebugResetSync : QSeqModule DebugResetSyncIn.qtype DebugResetSyncState.qtype (.bits 2) :=
  mkSeq "debug_reset_sync" (quartz|
    fn step_debug_reset_sync (arg : .pair DebugResetSyncState.qtype DebugResetSyncIn.qtype) :
        .pair DebugResetSyncState.qtype (.bits 2) :=
      $(stepDebugResetSync (quartz| arg.1) (quartz| arg.2)))

/-! ## 6. `csr_wtest` (`32` FF Storage + `32` FF `readBank` = `64` FF, Bank `3`) -/

def stepCsrWtest {var fn}
    (st : QExpr var fn CsrWtestState.qtype) (inp : QExpr var fn CsrWtestIn.qtype) :
    QEExpr var fn (.pair CsrWtestState.qtype CsrWtestOut.qtype) :=
  (quartz|
    let st := $st; let inp := $inp
    let wtest := st.wtest
    let wtestPlus := wtest + $(wtestOffsetConst)#32
    let rbCur : CsrReadBankState 32 := { datR := st.readBank }
    let (rb',
      datR) := $(stepReadBankTable (outW := 32) bankCsrWtest (quartz| rbCur) (quartz| inp.txn.adr)
      [ rbEntry offWtest     (quartz| wtest)
      , rbEntry offWtestPlus (quartz| wtestPlus) ])
    let st' : CsrWtestState.qtype := {
      wtest    := $csrStorage(inp.rst, inp.txn, bankCsrWtest, offWtest, wtest),
      readBank := rb'.datR
    }
    let out : CsrWtestOut.qtype := { wtest := wtest, datR := datR }
    (st', out))

def qCsrWtest : QSeqModule CsrWtestIn.qtype CsrWtestState.qtype CsrWtestOut.qtype :=
  mkSeq "csr_wtest" (quartz|
    fn step_csr_wtest (arg : .pair CsrWtestState.qtype CsrWtestIn.qtype) :
        .pair CsrWtestState.qtype CsrWtestOut.qtype :=
      $(stepCsrWtest (quartz| arg.1) (quartz| arg.2)))

/-! ## 7. Exact Flop-Count, Zero-Padding, & `.Wf` Proofs (`<= std3`) -/

theorem sysCtrl_layout_checks :
    ActiveTimeoutState.qtype.size = 12 ∧
    IdleSleepState.qtype.size = 13 ∧ IdleSleepState.qtype.hasNoPadding = true ∧
    ResetStatusState.qtype.size = 64 ∧ ResetStatusState.qtype.hasNoPadding = true ∧
    DebugResetSyncState.qtype.size = 2 ∧ DebugResetSyncState.qtype.hasNoPadding = true ∧
    CsrWtestState.qtype.size = 64 ∧ CsrWtestState.qtype.hasNoPadding = true := by
  decide

theorem qIdleSleep_wf : qIdleSleep.Wf := by
  dsimp only [QSeqModule.Wf, qIdleSleep, mkSeq, stepIdleSleep,
    nextNoIrqPending, stepBurstRdMon, stepLiteRdMon, stepWrMon, qStepSrLatch]
  quartz_wf

theorem qResetStatus_wf : qResetStatus.Wf := by
  dsimp only [QSeqModule.Wf, qResetStatus, mkSeq, stepResetStatus,
    stepReadBankTable, stepReadBankTableDyn, muxReadBankTable, rbEntry]
  quartz_wf

theorem qDebugResetSync_wf : qDebugResetSync.Wf := by
  dsimp only [QSeqModule.Wf, qDebugResetSync, mkSeq, stepDebugResetSync]
  quartz_wf

theorem qCsrWtest_wf : qCsrWtest.Wf := by
  dsimp only [QSeqModule.Wf, qCsrWtest, mkSeq, stepCsrWtest,
    stepReadBankTable, stepReadBankTableDyn, muxReadBankTable, rbEntry]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
