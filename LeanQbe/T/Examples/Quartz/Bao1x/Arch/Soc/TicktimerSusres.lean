/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x SoC Always-On Ticktimer & Suspend/Resume Subsystem
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres`)

Clean Quartz architectural specification for coupled `ticktimer` (bank `27`, `interface27`) +
`susres` (bank `1`, `interface26`) owning all `16` internal CDC `MultiReg`s via
`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc`:
- `aclk↑` domain (`TicktimerSusresAclkState`, **`238` FF**):
    - `SusresCsrState` (`74` FF) + `TicktimerCsrState` (`100` FF) + `readBank26` (`32` FF) +
    `readBank27` (`32` FF).
- `always_on↑` domain (`TicktimerSusresAonState`, **`688` FF**):
  - `susresEv: EventFlexState 1` (`2` FF) + `TicktimerCoreAonState` (`98` FF) +
    `TicktimerCdcState` (`2 × MultiReg1` `4` + `4 × BlindXfer` `36` + `2 × BusSync64` `548` = `588`
    FF).
- Total `TicktimerSusresState`: **`238 + 688 = 926` FF** exact
  (`susres 76 + ticktimer 502 + multiregimpl0..15 284 + interface26 32 + interface27 32 = 926` FF).
- Explicit `rst:.bool`, bridge-free core, paired `(offset, expr)` readback
  tables via `CsrBus.stepReadBankTable`, named register-offset constants, `hasNoPadding = true`.

Strictly RTL + `.Wf` / `*_rel` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc

/-! ## 1. Named Register Offsets & Architectural State / I/O Types -/

public section

quartz_struct! TicktimerCoreAonState where
  prescaler    : BitVec 32
  timer0       : BitVec 64
  paused1      : BitVec 1
  lockoutAlarm : BitVec 1

quartz_struct! TicktimerCdcState where
  pauseSync  : MultiReg1
  pausedSync : MultiReg1
  loadXfer   : BlindXferState
  resetXfer  : BlindXferState
  ping       : BlindXferState
  pong       : BlindXferState
  timerSync  : BusSync64State
  resumeSync : BusSync64State

quartz_struct! TicktimerSusresStepIn where
  rst : BitVec 1
  txn : CsrTxn

quartz_struct! TicktimerSusresOut where
  susresIrq    : BitVec 1
  ticktimerIrq : BitVec 1
  datR26       : BitVec 32
  datR27       : BitVec 32

-- `susres` `aclk↑` CSR storage (`3 + 64 + 2 + 2 + 2 + 1 = 74` FF).
quartz_struct! SusresCsrStateRec where
  control    : CsrPulseReg 2
  resumeTime : BitVec 64
  state      : BitVec 2
  interrupt  : CsrPulseReg 1
  pendingWr  : CsrPulseReg 1
  enable     : BitVec 1

-- `ticktimer` `aclk↑` CSR storage (`2 + 64 + 1 + 1 + 32 = 100` FF).
quartz_struct! TicktimerCsrStateRec where
  control        : CsrPulseReg 1
  msleepTarget   : BitVec 64
  msleepTargetRe : BitVec 1
  enable         : BitVec 1
  clocksPerTick  : BitVec 32

-- Complete `aclk↑` domain state (`74 + 100 + 32 + 32 = 238` FF).
quartz_struct! TicktimerSusresAclkStateRec where
  susres     : SusresCsrStateRec
  ticktimer  : TicktimerCsrStateRec
  readBank26 : CsrReadBankState 32
  readBank27 : CsrReadBankState 32

-- Complete `always_on↑` domain state (`2 + 98 + 588 = 688` FF).
quartz_struct! TicktimerSusresAonStateRec where
  susresEv  : EventFlexState 1
  ticktimer : TicktimerCoreAonState
  cdc       : TicktimerCdcState

-- Complete closed `susres` + `ticktimer` + `multiregimpl0..15` + `interface26..27` (`926` FF).
quartz_struct! TicktimerSusresStateRec where
  aclk : TicktimerSusresAclkStateRec
  aon  : TicktimerSusresAonStateRec

end

@[expose] public section

-- Named register offsets for `susres` (bank 1, `interface26`).
def offSrControl      : Nat := 0
def offSrResumeTimeHi : Nat := 1
def offSrResumeTimeLo : Nat := 2
def offSrTimeHi       : Nat := 3
def offSrTimeLo       : Nat := 4
def offSrStatus       : Nat := 5
def offSrState        : Nat := 6
def offSrInterrupt    : Nat := 7
def offSrEvStatus     : Nat := 8
def offSrEvPending    : Nat := 9
def offSrEvEnable     : Nat := 10

-- Named register offsets for `ticktimer` (bank 27, `interface27`).
def offTtControl       : Nat := 0
def offTtTimeHi        : Nat := 1
def offTtTimeLo        : Nat := 2
def offTtMsleepHi      : Nat := 3
def offTtMsleepLo      : Nat := 4
def offTtEvStatus      : Nat := 5
def offTtEvPending     : Nat := 6
def offTtEvEnable      : Nat := 7
def offTtClocksPerTick : Nat := 8

/-- Reset value for `ticktimer.clocksPerTick` and `ticktimer.prescaler` (`800,000`). -/
def defaultClocksPerTick : Nat := 800000

/-- `susres` `aclk↑` CSR storage (`3 + 64 + 2 + 2 + 2 + 1 = 74` FF). -/
abbrev SusresCsrState : QType := SusresCsrStateRec.qtype

/-- `ticktimer` `aclk↑` CSR storage (`2 + 64 + 1 + 1 + 32 = 100` FF). -/
abbrev TicktimerCsrState : QType := TicktimerCsrStateRec.qtype

/-- Complete `aclk↑` domain state (`74 + 100 + 32 + 32 = 238` FF). -/
abbrev TicktimerSusresAclkState : QType := TicktimerSusresAclkStateRec.qtype

/-- Complete `always_on↑` domain state (`2 + 98 + 588 = 688` FF). -/
abbrev TicktimerSusresAonState : QType := TicktimerSusresAonStateRec.qtype

/-- Complete closed `susres` + `ticktimer` + `multiregimpl0..15` + `interface26..27` (`926` FF). -/
abbrev TicktimerSusresState : QType := TicktimerSusresStateRec.qtype

/-- Exact flop accounting & zero-padding checks matching `CsrPeriphs.lean` 1:1 (`926` FF). -/
theorem ticktimerSusres_layout_checks :
    SusresCsrState.size = 74 ∧ SusresCsrState.hasNoPadding = true ∧
    TicktimerCsrState.size = 100 ∧ TicktimerCsrState.hasNoPadding = true ∧
    TicktimerSusresAclkState.size = 238 ∧ TicktimerSusresAclkState.hasNoPadding = true ∧
    TicktimerCoreAonState.qtype.size = 98 ∧ TicktimerCoreAonState.qtype.hasNoPadding = true ∧
    TicktimerCdcState.qtype.size = 588 ∧ TicktimerCdcState.qtype.hasNoPadding = true ∧
    TicktimerSusresAonState.size = 688 ∧ TicktimerSusresAonState.hasNoPadding = true ∧
    TicktimerSusresState.size = 926 ∧ TicktimerSusresState.hasNoPadding = true := by
  decide

/-! ## 2. Combinational Alarm & Paired `(offset, expr)` Readback Tables (`bank 1` & `bank 27`) -/

/-- Ticktimer msleep alarm (`!lockout && (target <= timeStatus)`). -/
abbrev ticktimerAlarm {var fn} (tgt tmStat : QExpr var fn (.bits 64))
    (lockout : QExpr var fn .bool) : QExpr var fn .bool :=
  (quartz| !$lockout && ($tgt <= $tmStat))

/-- Paired `(offset, expr)` readback entries for `susres` (`interface26`, bank `1`). -/
def susresReadEntries {var fn}
    (csr : QExpr var fn SusresCsrState) (ev : QExpr var fn (EventFlexState 1))
    (tmStat : QExpr var fn (.bits 64)) (paused : QExpr var fn .bool) :
    List (ReadBankEntry var fn) :=
  [ rbEntry offSrControl      (quartz| ($csr).control.storage)
  , rbEntry offSrResumeTimeHi (quartz| ($csr).resumeTime[63:32])
  , rbEntry offSrResumeTimeLo (quartz| ($csr).resumeTime[31:0])
  , rbEntry offSrTimeHi       (quartz| ($tmStat)[63:32])
  , rbEntry offSrTimeLo       (quartz| ($tmStat)[31:0])
  , rbEntry offSrStatus       paused
  , rbEntry offSrState        (quartz| ($csr).state)
  , rbEntry offSrInterrupt    (quartz| ($csr).interrupt.storage)
  , rbEntry offSrEvStatus     (csrPulseRegFire (quartz| ($csr).interrupt))
  , rbEntry offSrEvPending    (quartz| ($ev).pending)
  , rbEntry offSrEvEnable     (quartz| ($csr).enable) ]

/-- Paired `(offset, expr)` readback entries for `ticktimer` (`interface27`, bank `27`). -/
def ticktimerReadEntries {var fn}
    (csr : QExpr var fn TicktimerCsrState)
    (tmStat : QExpr var fn (.bits 64)) (lockout : QExpr var fn .bool) :
    List (ReadBankEntry var fn) :=
  let alarm := ticktimerAlarm (quartz| ($csr).msleepTarget) tmStat lockout
  [ rbEntry offTtControl       (quartz| ($csr).control.storage)
  , rbEntry offTtTimeHi        (quartz| ($tmStat)[63:32])
  , rbEntry offTtTimeLo        (quartz| ($tmStat)[31:0])
  , rbEntry offTtMsleepHi      (quartz| ($csr).msleepTarget[63:32])
  , rbEntry offTtMsleepLo      (quartz| ($csr).msleepTarget[31:0])
  , rbEntry offTtEvStatus      alarm
  , rbEntry offTtEvPending     alarm
  , rbEntry offTtEvEnable      (quartz| ($csr).enable)
  , rbEntry offTtClocksPerTick (quartz| ($csr).clocksPerTick) ]

/-! ## 3. Separate `aclk↑` and `always_on↑` Domain Steppers -/

/-- Pure `aclk↑` CSR step for `susres` (`74` FF, bank `1`, explicit `rst`). -/
def stepSusresCsr {var fn} (rst : QExpr var fn .bool)
    (csr : QExpr var fn SusresCsrState) (txn : QExpr var fn CsrTxn.qtype) :
    QEExpr var fn SusresCsrState :=
  (quartz|
    let rst := $rst; let csr := $csr; let txn := $txn
    let ctrl' :=
      $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankSusres offSrControl (quartz| csr.control))
    let intr' :=
      $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankSusres offSrInterrupt (quartz|
        csr.interrupt))
    let pend' :=
      $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankSusres offSrEvPending (quartz|
        csr.pendingWr))
    let resTm' := $csrStorage(rst, txn, bankSusres, offSrResumeTimeHi, csr.resumeTime[63:32]) ++
                  $csrStorage(rst, txn, bankSusres, offSrResumeTimeLo, csr.resumeTime[31:0])
    { control    := ctrl',
      resumeTime := resTm',
      state      := $csrStorage(rst, txn, bankSusres, offSrState, csr.state),
      interrupt  := intr',
      pendingWr  := pend',
      enable     := $csrStorage(rst, txn, bankSusres, offSrEvEnable, csr.enable) : SusresCsrState })

/-- Pure `aclk↑` CSR step for `ticktimer` (`100` FF, bank `27`, explicit `rst`). -/
def stepTicktimerCsr {var fn} (rst : QExpr var fn .bool)
    (csr : QExpr var fn TicktimerCsrState) (txn : QExpr var fn CsrTxn.qtype) :
    QEExpr var fn TicktimerCsrState :=
  (quartz|
    let rst := $rst; let csr := $csr; let txn := $txn
    let ctrl' :=
      $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankTicktimer offTtControl (quartz|
        csr.control))
    let tgtLoHit := $csrHit(txn, bankTicktimer, offTtMsleepLo)
    let tgtLo' := if rst then 0#32 else if tgtLoHit then txn.wdata else csr.msleepTarget[31:0]
    let tgtHi' := $csrStorage(rst, txn, bankTicktimer, offTtMsleepHi, csr.msleepTarget[63:32])
    { control        := ctrl',
      msleepTarget   := tgtHi' ++ tgtLo',
      msleepTargetRe := if rst then false else tgtLoHit,
      enable         := $csrStorage(rst, txn, bankTicktimer, offTtEvEnable, csr.enable),
      clocksPerTick  := $csrStorageInit(defaultClocksPerTick, rst, txn, bankTicktimer,
        offTtClocksPerTick, csr.clocksPerTick)
      : TicktimerCsrState })

/-- Pure `aclk↑` step for `TicktimerSusresAclkState` (`238` FF: both CSR banks + both readback
  banks).
-/
def stepTicktimerSusresAclk {var fn}
    (rst : QExpr var fn .bool)
    (aclk : QExpr var fn TicktimerSusresAclkState)
    (aon : QExpr var fn TicktimerSusresAonState)
    (txn : QExpr var fn CsrTxn.qtype) :
    QEExpr var fn (.pair TicktimerSusresAclkState (.pair (.bits 32) (.bits 32))) :=
  (quartz|
    let rst := $rst; let aclk := $aclk; let aon := $aon; let txn := $txn
    let srCsr' := $(stepSusresCsr (quartz| rst) (quartz| aclk.susres) (quartz| txn))
    let ttCsr' := $(stepTicktimerCsr (quartz| rst) (quartz| aclk.ticktimer) (quartz| txn))
    let tmStat := aon.cdc.timerSync.o
    let paused := aon.cdc.pausedSync.stage1
    let lockout := aon.ticktimer.lockoutAlarm
    let r26 := $(stepReadBankTable bankSusres (quartz| aclk.readBank26) (quartz| txn.adr)
      (susresReadEntries (quartz| aclk.susres) (quartz| aon.susresEv) (quartz| tmStat) (quartz|
        paused)))
    let r27 := $(stepReadBankTable bankTicktimer (quartz| aclk.readBank27) (quartz| txn.adr)
      (ticktimerReadEntries (quartz| aclk.ticktimer) (quartz| tmStat) (quartz| lockout)))
    let aclk' : TicktimerSusresAclkState := {
      susres := srCsr', ticktimer := ttCsr', readBank26 := r26.1, readBank27 := r27.1
    }
    (aclk', (r26.2, r27.2)))

/-- Pure `always_on↑` step for `TicktimerSusresAonState` (`688` FF) using shared `BlindXfer` &
  `BusSync64` fns. -/
def stepTicktimerSusresAon {var fn}
    (blindFn : fn BlindXferStepIn.qtype BlindXferStepOut.qtype)
    (busFn   : fn BusSync64StepIn.qtype BusSync64StepOut.qtype)
    (rst : QExpr var fn .bool)
    (aclk : QExpr var fn TicktimerSusresAclkState)
    (aon : QExpr var fn TicktimerSusresAonState) :
    QEExpr var fn TicktimerSusresAonState :=
  (quartz|
    let rst := $rst; let aclk := $aclk; let aon := $aon
    let srCsr := aclk.susres; let ttCsr := aclk.ticktimer
    let core := aon.ticktimer; let cdc := aon.cdc
    -- 1. susres soft-interrupt EventSourceFlex (falling-edge, 2 FF)
    let srClr := $csrPulseRegFire(srCsr.pendingWr)
    let srSig := $csrPulseRegFire(srCsr.interrupt)
    let srEv' := $(stepEventFlex (quartz| rst) (quartz| true) (quartz| false) (quartz| false)
      (quartz| srClr) (quartz| srSig) (quartz| aon.susresEv))
    -- 2. Direct 2-stage MultiReg1 synchronizers (pauseSync & pausedSync)
    let pauseIn := cdc.pauseSync.stage1
    let pauseSync'  := $(stepMultiReg1 (quartz| cdc.pauseSync)  (quartz| srCsr.control.storage[0]))
    let pausedSync' := $(stepMultiReg1 (quartz| cdc.pausedSync) (quartz| core.paused1))
    -- 3. 4× self-contained BlindXfer pulse synchronizers
    let srLoadPulse := if srCsr.control.re then srCsr.control.storage[1] else false
    let lArg : BlindXferStepIn := { rst := rst, st := cdc.loadXfer,  inp := srLoadPulse }
    let rArg : BlindXferStepIn := { rst := rst, st := cdc.resetXfer,
      inp := $csrPulseRegFire(ttCsr.control) }
    let lRes := blindFn(lArg); let rRes := blindFn(rArg)
    let pArg : BlindXferStepIn := { rst := rst, st := cdc.ping, inp := ttCsr.msleepTargetRe }
    let pRes := blindFn(pArg)
    let qArg : BlindXferStepIn := { rst := rst, st := cdc.pong, inp := pRes.pulseOut }
    let qRes := blindFn(qArg)
    -- 4. 2× self-contained 64-bit BusSync64 synchronizers
    let tArg : BusSync64StepIn := { rst := rst, st := cdc.timerSync,  inp64 := core.timer0 }
    let uArg : BusSync64StepIn := { rst := rst, st := cdc.resumeSync,
      inp64 := srCsr.resumeTime }
    let tRes := busFn(tArg); let uRes := busFn(uArg)
    -- 5. Ticktimer prescaler, 64-bit timer0, paused1, lockoutAlarm (98 FF)
    let rstO := rRes.pulseOut; let loadO := lRes.pulseOut
    let resO := uRes.o; let pongO := qRes.pulseOut
    let presc := core.prescaler; let presZ := presc == 0#32
    let presc' := if rst then $defaultClocksPerTick#32
                  else if rstO || loadO || presZ then ttCsr.clocksPerTick else presc - 1#32
    let tmr0'  := if rst || rstO then 0#64
                  else if loadO then resO
                  else if presZ && !pauseIn then core.timer0 + 1#64 else core.timer0
    let p1'    := if rst then false
                  else if rstO || loadO then core.paused1
                  else if presZ then pauseIn else core.paused1
    let lockout' := $qStepSrLatch(rst, ttCsr.msleepTargetRe, pongO, core.lockoutAlarm)
    let core' : TicktimerCoreAonState := {
      prescaler := presc', timer0 := tmr0', paused1 := p1', lockoutAlarm := lockout'
    }
    let cdc' : TicktimerCdcState := {
      pauseSync := pauseSync', pausedSync := pausedSync',
      loadXfer := lRes.next, resetXfer := rRes.next, ping := pRes.next, pong := qRes.next,
      timerSync := tRes.next, resumeSync := uRes.next
    }
    { susresEv := srEv', ticktimer := core', cdc := cdc' : TicktimerSusresAonState })

/-! ## 4. Shared Clockless Tier-3 `QFns` Kernel (`926` FF) & `.Wf` Proof (`<= std3`) -/

/-- Bind shared `BlindXfer` and `BusSync64` sub-circuits via `let fn`. -/
def withTicktimerCdcFns {In Out : QType} (var : QType → Type) (fn : QType → QType → Type)
    (k : fn BlindXferStepIn.qtype BlindXferStepOut.qtype →
         fn BusSync64StepIn.qtype BusSync64StepOut.qtype → QFns var fn In Out) :
    QFns var fn In Out :=
  (quartz|
    let fn stepBlindXfer (arg : BlindXferStepIn.qtype) : BlindXferStepOut.qtype :=
      $(stepBlindXferCore (quartz| arg.rst) (quartz| arg.st) (quartz| arg.inp))
    let fn stepBusSync64 (arg : BusSync64StepIn.qtype) : BusSync64StepOut.qtype :=
      $(stepBusSync64Core (quartz| arg.rst) (quartz| arg.st) (quartz| arg.inp64))
    $(k stepBlindXfer stepBusSync64))

/-- Shared clockless Tier-3 `QFns` kernel for the closed `926`-FF `ticktimer` + `susres` subsystem.
Emits un-gated `(aclk', aon')` and `TicktimerSusresOut` so `CramAxiSoc` gates each clock domain
cleanly. -/
def ticktimerSusresStepFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair TicktimerSusresState TicktimerSusresStepIn.qtype)
                (.pair TicktimerSusresState TicktimerSusresOut.qtype) :=
  withTicktimerCdcFns var fn fun blindFn busFn =>
    (quartz|
      fn stepTicktimerSusres (arg : .pair TicktimerSusresState TicktimerSusresStepIn.qtype) :
          .pair TicktimerSusresState TicktimerSusresOut.qtype :=
        let (st, inp) := arg
        let aclkRes :=
          $(stepTicktimerSusresAclk (quartz| inp.rst) (quartz| st.aclk) (quartz| st.aon) (quartz|
            inp.txn))
        let aon'    :=
          $(stepTicktimerSusresAon blindFn busFn (quartz| inp.rst) (quartz| st.aclk) (quartz|
            st.aon))
        let st' : TicktimerSusresState := { aclk := aclkRes.1, aon := aon' }
        let srIrq := $eventIrqOut(st.aon.susresEv.pending, st.aclk.susres.enable)
        let ttIrq := $ticktimerAlarm(st.aclk.ticktimer.msleepTarget, st.aon.cdc.timerSync.o,
          st.aon.ticktimer.lockoutAlarm)
                     && st.aclk.ticktimer.enable
        let out : TicktimerSusresOut := {
          susresIrq := srIrq, ticktimerIrq := ttIrq,
          datR26 := aclkRes.2.1, datR27 := aclkRes.2.2
        }
        (st', out))

theorem ticktimerSusresStepFn_wf : QFns.Wf ticktimerSusresStepFn :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
