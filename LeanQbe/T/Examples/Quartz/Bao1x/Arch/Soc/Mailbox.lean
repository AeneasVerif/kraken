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
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x SoC Dual-FIFO Mailbox Subsystem (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox`)

Clean Quartz V2 architectural specification for `mailbox` (bank `24`, `interface23`) +
`mb_client` (bank `25`, `interface24`) + dual `SyncFifo`s + dual `AbortFsm`s:
- `AbortFsmState` (`5` FF × 2 = `10` FF), `SyncFifoState` (`32` FF × 2 = `64` FF).
- `MboxEndpointState` (`46` CSR + `9` Event + `5` AbortFsm = `60` FF × 2 = `120` FF).
- `MailboxState` (`60 + 1 + 32 + 32 = 125` core + `32` `readBank` = `157` FF).
- `MbClientState` (`60 + 1 = 61` core + `32` `readBank` = `93` FF).
- Total `MailboxSubsysState`: **`157 + 93 = 250` FF** exact (`186` core + `64` readback banks).
- Explicit `rst : .bool` (Decision 13), bridge-free core, paired `(offset, expr)` readback
  tables via `CsrBus.stepReadBankTable`, named register-offset constants, `hasNoPadding = true`.

Strictly RTL + `.Wf` / `*_rel` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus

/-! ## 1. Architectural Enumerations & State / I/O Types (`quartz_enum!` / `quartz_struct!`) -/

public section

quartz_enum! (width := 2) AbortFsmPhase where
  | idle     := 0
  | reqSent  := 1
  | peerReq  := 2
  | ackPulse := 3

quartz_struct! AbortFsmState where
  phase           : AbortFsmPhase
  abortAck        : BitVec 1
  abortInProgress : BitVec 1
  wAbort          : BitVec 1

quartz_struct! AbortFsmStepIn where
  rst    : BitVec 1
  abort  : BitVec 1
  rAbort : BitVec 1
  fsm    : AbortFsmState

quartz_struct! AbortFsmStepOut where
  next      : AbortFsmState
  abortInit : BitVec 1
  abortDone : BitVec 1

quartz_struct! SyncFifoState where
  readable : BitVec 1
  level    : BitVec 11
  produce  : BitVec 10
  consume  : BitVec 10

quartz_struct! SyncFifoStepIn where
  fifoRst  : BitVec 1
  fifoWe   : BitVec 1
  stagedRe : BitVec 1
  st       : SyncFifoState

quartz_struct! SyncFifoStepOut where
  next : SyncFifoState
  doRd : BitVec 1
  doWr : BitVec 1

quartz_struct! MailboxSideIn where
  wValid       : BitVec 1
  wDone        : BitVec 1
  wAbort       : BitVec 1
  rReady       : BitVec 1
  mailboxRdata : BitVec 32
  mbClientRdat : BitVec 32

quartz_struct! MailboxStepIn where
  rst  : BitVec 1
  txn  : CsrTxn
  side : MailboxSideIn

quartz_struct! MailboxOut where
  wReady      : BitVec 1
  rValid      : BitVec 1
  rDone       : BitVec 1
  rAbort      : BitVec 1
  mailboxIrq  : BitVec 1
  mbClientIrq : BitVec 1
  datR23      : BitVec 32
  datR24      : BitVec 32

end

@[expose] public section

-- Named register offsets for `mailbox` (bank 24) and `mb_client` (bank 25).
def offWdata       : Nat := 0
def offRdata       : Nat := 1
def offMbEvStatus  : Nat := 2
def offMbEvPending : Nat := 3
def offMbEvEnable  : Nat := 4
def offMbStatus    : Nat := 5
def offMcStatus    : Nat := 2
def offMcEvStatus  : Nat := 3
def offMcEvPending : Nat := 4
def offMcEvEnable  : Nat := 5
def offControl     : Nat := 6
def offDone        : Nat := 7
def offMbLoopback  : Nat := 8

/-- Per-endpoint CSR storage registers (`33 + 5 + 4 + 2 + 2 = 46` FF). -/
abbrev MboxEndCsrState : QType := .struct "MboxEndCsrState"
  [ ("wdata", CsrPulseReg 32), ("pendingWr", CsrPulseReg 4), ("enable", .bits 4)
  , ("control", CsrPulseReg 1), ("done", CsrPulseReg 1) ]

/-- Per-endpoint EventManager + sticky error flags (`1 + 2 + 2 + 2 + 1 + 1 = 9` FF). -/
abbrev MboxEndEvState : QType := .struct "MboxEndEvState"
  [ ("availablePending", .bool), ("abortInit", EventFlexState 1)
  , ("abortDone", EventFlexState 1), ("error", EventFlexState 1)
  , ("txErr", .bool), ("rxErr", .bool) ]

/-- Single mailbox endpoint state (`46 + 9 + 5 = 60` FF). -/
abbrev MboxEndpointState : QType := .struct "MboxEndpointState"
  [ ("csr", MboxEndCsrState), ("ev", MboxEndEvState), ("fsm", AbortFsmState.qtype) ]

/-- CPU-side `mailbox` state (`60 + 1 + 32 + 32 = 125` core + `32` readBank = `157` FF). -/
abbrev MailboxState : QType := .struct "MailboxState"
  [ ("endpoint", MboxEndpointState), ("loopback", .bool)
  , ("txFifo", SyncFifoState.qtype), ("rxFifo", SyncFifoState.qtype)
  , ("readBank", CsrReadBankState 32) ]

/-- Peer-side `mb_client` state (`60 + 1 = 61` core + `32` readBank = `93` FF). -/
abbrev MbClientState : QType := .struct "MbClientState"
  [ ("endpoint", MboxEndpointState), ("wPending", .bool), ("readBank", CsrReadBankState 32) ]

/-- Unified `mailbox` + `mb_client` + dual readback banks (`157 + 93 = 250` FF exact). -/
abbrev MailboxSubsysState : QType := .struct "MailboxSubsysState"
  [ ("mailbox", MailboxState), ("mbClient", MbClientState) ]

/-- Exact flop accounting & zero-padding checks (`250` FF = `186` core + `64` readBanks). -/
theorem mailbox_layout_checks :
    AbortFsmState.qtype.size = 5 ∧ AbortFsmState.qtype.hasNoPadding = true ∧
    SyncFifoState.qtype.size = 32 ∧ SyncFifoState.qtype.hasNoPadding = true ∧
    MboxEndCsrState.size = 46 ∧ MboxEndCsrState.hasNoPadding = true ∧
    MboxEndEvState.size = 9 ∧ MboxEndEvState.hasNoPadding = true ∧
    MboxEndpointState.size = 60 ∧ MboxEndpointState.hasNoPadding = true ∧
    MailboxState.size = 157 ∧ MailboxState.hasNoPadding = true ∧
    MbClientState.size = 93 ∧ MbClientState.hasNoPadding = true ∧
    MailboxSubsysState.size = 250 ∧ MailboxSubsysState.hasNoPadding = true := by
  decide

/-! ## 2. Reusable `AbortFsm` (`5` FF) & `SyncFifo` (`32` FF) Building Blocks -/

/-- Event status 4-bit vector for a mailbox endpoint (`{err, abortDone, abortInit, 0}`). -/
abbrev mboxEvStatus {var fn}
    (phase : QExpr var fn AbortFsmPhase.qtype)
    (ctrl : QExpr var fn (CsrPulseReg 1))
    (rAbort txErr rxErr : QExpr var fn .bool) : QExpr var fn (.bits 4) :=
  let abort := csrPulseRegFire ctrl
  (quartz| ($txErr || $rxErr) ++
           (($phase == AbortFsmPhase.reqSent) && $rAbort) ++
           (($phase == AbortFsmPhase.idle) && !$abort && $rAbort) ++ false)

/-- Pure Quartz V2 `AbortFsm` step (`5` FF, explicit `rst : .bool`). -/
def stepAbortFsmCore {var fn}
    (rst abort rAbort : QExpr var fn .bool) (fsm : QExpr var fn AbortFsmState.qtype) :
    QEExpr var fn AbortFsmStepOut.qtype :=
  (quartz|
    let rst := $rst; let abort := $abort; let rAbort := $rAbort; let fsm := $fsm
    let ph := fsm.phase; let ack := fsm.abortAck; let inProg := fsm.abortInProgress
    let ph' := if rst then AbortFsmPhase.idle else match ph with
      | AbortFsmPhase.reqSent  => if rAbort then AbortFsmPhase.idle else ph
      | AbortFsmPhase.peerReq  => if abort then AbortFsmPhase.ackPulse else ph
      | AbortFsmPhase.ackPulse => AbortFsmPhase.idle
      | _ => if abort && !rAbort then AbortFsmPhase.reqSent
             else if !abort && rAbort then AbortFsmPhase.peerReq else AbortFsmPhase.idle
    let ack' := if rst then false else match ph with
      | AbortFsmPhase.reqSent  => ack
      | AbortFsmPhase.peerReq  => if abort then true else ack
      | AbortFsmPhase.ackPulse => ack
      | _ => if abort && !rAbort then false else if abort && rAbort then true else ack
    let inProg' := if rst then false else match ph with
      | AbortFsmPhase.reqSent  => if rAbort then false else inProg
      | AbortFsmPhase.peerReq  => if abort then false else inProg
      | AbortFsmPhase.ackPulse => inProg
      | _ => if (abort && !rAbort) || (!abort && rAbort) then true else inProg
    let wAbort' := if rst then false else match ph with
      | AbortFsmPhase.reqSent  => !rAbort
      | AbortFsmPhase.peerReq  => if abort then true else fsm.wAbort
      | AbortFsmPhase.ackPulse => false
      | _ => abort
    let next : AbortFsmState.qtype := {
      phase := ph', abortAck := ack', abortInProgress := inProg', wAbort := wAbort'
    }
    { next := next,
      abortInit := (ph == AbortFsmPhase.idle) && !abort && rAbort,
      abortDone := (ph == AbortFsmPhase.reqSent) && rAbort : AbortFsmStepOut.qtype })

/-- Pure Quartz V2 `SyncFifo` controller step (`32` FF, 1024-entry SRAM + 1 staged output). -/
def stepSyncFifoCore {var fn}
    (fifoRst fifoWe stagedRe : QExpr var fn .bool) (st : QExpr var fn SyncFifoState.qtype) :
    QEExpr var fn SyncFifoStepOut.qtype :=
  (quartz|
    let fifoRst := $fifoRst; let fifoWe := $fifoWe; let stagedRe := $stagedRe; let st := $st
    let rdbl := st.readable; let lvl := st.level
    let doRd := (lvl != 0#11) && (!rdbl || stagedRe)
    let doWr := fifoWe && (lvl != 1024#11)
    let rdbl' := if fifoRst then false else if doRd then true else if stagedRe then false else rdbl
    let prod' := if fifoRst then 0#10 else if doWr then st.produce + 1#10 else st.produce
    let cons' := if fifoRst then 0#10 else if doRd then st.consume + 1#10 else st.consume
    let lvl'  :=
      if fifoRst then 0#11 else if doWr ==
        doRd then lvl else if doWr then lvl + 1#11 else lvl - 1#11
    let next : SyncFifoState.qtype := { readable := rdbl', level := lvl', produce := prod',
      consume := cons' }
    { next := next, doRd := doRd, doWr := doWr : SyncFifoStepOut.qtype })

/-- Bind shared `stepAbortFsm` via V2 `let fn`. -/
def withAbortFsm {In Out : QType} (var : QType → Type) (fn : QType → QType → Type)
    (k : fn AbortFsmStepIn.qtype AbortFsmStepOut.qtype → QFns var fn In Out) : QFns var fn In Out :=
  (quartz|
    let fn stepAbortFsm (arg : AbortFsmStepIn.qtype) : AbortFsmStepOut.qtype :=
      $(stepAbortFsmCore (quartz| arg.rst) (quartz| arg.abort) (quartz| arg.rAbort) (quartz|
        arg.fsm))
    $(k stepAbortFsm))

/-- Bind shared `stepSyncFifo` via V2 `let fn`. -/
def withSyncFifo {In Out : QType} (var : QType → Type) (fn : QType → QType → Type)
    (k : fn SyncFifoStepIn.qtype SyncFifoStepOut.qtype → QFns var fn In Out) : QFns var fn In Out :=
  (quartz|
    let fn stepSyncFifo (arg : SyncFifoStepIn.qtype) : SyncFifoStepOut.qtype :=
      $(stepSyncFifoCore (quartz| arg.fifoRst) (quartz| arg.fifoWe) (quartz| arg.stagedRe) (quartz|
        arg.st))
    $(k stepSyncFifo))

/-! ## 3. Endpoint Step & Paired `(offset, expr)` Readback Tables (`bank 24` & `bank 25`) -/

/-- Step one `MboxEndpointState` (`60` FF) using a shared `abortFn`. -/
def stepMboxEndpoint (bankId pendOff enOff : Nat) {var fn}
    (abortFn : fn AbortFsmStepIn.qtype AbortFsmStepOut.qtype)
    (rst : QExpr var fn .bool)
    (endSt : QExpr var fn MboxEndpointState)
    (txn : QExpr var fn CsrTxn.qtype)
    (rAbort rDone txErrSet txErrClr rxErrSet rxErrClr : QExpr var fn .bool) :
    QEExpr var fn (.pair MboxEndpointState (.pair .bool .bool)) :=
  (quartz|
    let rst := $rst; let endSt := $endSt; let txn := $txn
    let rAbort := $rAbort; let rDone := $rDone
    let txErrSet := $txErrSet; let txErrClr := $txErrClr
    let rxErrSet := $rxErrSet; let rxErrClr := $rxErrClr
    let csr := endSt.csr; let ev := endSt.ev; let fsm := endSt.fsm
    let afArg : AbortFsmStepIn.qtype := {
      rst := rst, abort := $csrPulseRegFire(csr.control), rAbort := rAbort, fsm := fsm
    }
    let fRes := abortFn(afArg)
    let clrMask := $csrPulseRegMask(csr.pendingWr)
    let availP' := $qStepSrLatch(rst, rDone, clrMask[0], ev.availablePending)
    let init' := $(stepEventFlex (quartz| rst) (quartz| true) (quartz| true) (quartz| false)
      (quartz| clrMask[1]) (quartz| fRes.abortInit) (quartz| ev.abortInit))
    let done' := $(stepEventFlex (quartz| rst) (quartz| true) (quartz| true) (quartz| false)
      (quartz| clrMask[2]) (quartz| fRes.abortDone) (quartz| ev.abortDone))
    let err' := $(stepEventFlex (quartz| rst) (quartz| true) (quartz| true) (quartz| false)
      (quartz| clrMask[3]) (quartz| ev.txErr || ev.rxErr) (quartz| ev.error))
    let wdata' := $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankId offWdata (quartz| csr.wdata))
    let pend'  :=
      $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankId pendOff (quartz| csr.pendingWr))
    let ctrl'  :=
      $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankId offControl (quartz| csr.control))
    let doneR' := $(stepCsrPulseReg (quartz| rst) (quartz| txn) bankId offDone (quartz| csr.done))
    let csr' : MboxEndCsrState := {
      wdata := wdata', pendingWr := pend',
      enable := $csrStorage(rst, txn, bankId, enOff, csr.enable),
      control := ctrl', done := doneR'
    }
    let ev' : MboxEndEvState := {
      availablePending := availP', abortInit := init', abortDone := done', error := err',
      txErr :=
        if rst then false else if txErrClr then false else if txErrSet then true else ev.txErr,
      rxErr :=
        if rst then false else if rxErrClr then false else if rxErrSet then true else ev.rxErr
    }
    let e' : MboxEndpointState := { csr := csr', ev := ev', fsm := fRes.next }
    let pendVec :=
      ev.error.pending ++ ev.abortDone.pending ++ ev.abortInit.pending ++ ev.availablePending
    (e', (fsm.wAbort, $eventIrqOut(pendVec, csr.enable))))

/-- Paired `(offset, expr)` readback entries for `mailbox` (`interface23`, bank `24`). -/
def mailboxReadEntries {var fn}
    (st : QExpr var fn MailboxSubsysState)
    (extWAbort : QExpr var fn .bool) (mbRdata : QExpr var fn (.bits 32)) :
    List (ReadBankEntry var fn) :=
  let rAb :=
    (quartz| if ($st).mailbox.loopback then ($st).mbClient.endpoint.fsm.wAbort else $extWAbort)
  let evStat := mboxEvStatus (quartz| ($st).mailbox.endpoint.fsm.phase)
                  (quartz| ($st).mailbox.endpoint.csr.control) rAb
                  (quartz| ($st).mailbox.endpoint.ev.txErr) (quartz|
                    ($st).mailbox.endpoint.ev.rxErr)
  let pend4 := (quartz| ($st).mailbox.endpoint.ev.error.pending ++
                        ($st).mailbox.endpoint.ev.abortDone.pending ++
                        ($st).mailbox.endpoint.ev.abortInit.pending ++
                        ($st).mailbox.endpoint.ev.availablePending)
  let stat26 := (quartz| ($st).mailbox.endpoint.ev.rxErr ++ ($st).mailbox.endpoint.ev.txErr ++
                         ($st).mailbox.endpoint.fsm.abortAck ++
                           ($st).mailbox.endpoint.fsm.abortInProgress ++
                         (($st).mailbox.txFifo.level + zext(11, ($st).mailbox.txFifo.readable)) ++
                         (($st).mailbox.rxFifo.level + zext(11, ($st).mailbox.rxFifo.readable)))
  [ rbEntry offWdata       (quartz| ($st).mailbox.endpoint.csr.wdata.storage)
  , rbEntry offRdata       mbRdata
  , rbEntry offMbEvStatus  evStat
  , rbEntry offMbEvPending pend4
  , rbEntry offMbEvEnable  (quartz| ($st).mailbox.endpoint.csr.enable)
  , rbEntry offMbStatus    stat26
  , rbEntry offControl     (quartz| ($st).mailbox.endpoint.csr.control.storage)
  , rbEntry offDone        (quartz| ($st).mailbox.endpoint.csr.done.storage)
  , rbEntry offMbLoopback  (quartz| ($st).mailbox.loopback) ]

/-- Paired `(offset, expr)` readback entries for `mb_client` (`interface24`, bank `25`). -/
def mbClientReadEntries {var fn}
    (st : QExpr var fn MailboxSubsysState) (mcRdata : QExpr var fn (.bits 32)) :
    List (ReadBankEntry var fn) :=
  let evStat := mboxEvStatus (quartz| ($st).mbClient.endpoint.fsm.phase)
                  (quartz| ($st).mbClient.endpoint.csr.control)
                  (quartz| ($st).mailbox.endpoint.fsm.wAbort)
                  (quartz| ($st).mbClient.endpoint.ev.txErr) (quartz|
                    ($st).mbClient.endpoint.ev.rxErr)
  let pend4 := (quartz| ($st).mbClient.endpoint.ev.error.pending ++
                        ($st).mbClient.endpoint.ev.abortDone.pending ++
                        ($st).mbClient.endpoint.ev.abortInit.pending ++
                        ($st).mbClient.endpoint.ev.availablePending)
  let stat6 := (quartz| ($st).mbClient.endpoint.ev.rxErr ++ ($st).mbClient.endpoint.ev.txErr ++
                        ($st).mbClient.endpoint.fsm.abortAck ++
                          ($st).mbClient.endpoint.fsm.abortInProgress ++
                        !(($st).mbClient.endpoint.csr.wdata.re || ($st).mbClient.wPending) ++
                        ($st).mailbox.txFifo.readable)
  [ rbEntry offWdata       (quartz| ($st).mbClient.endpoint.csr.wdata.storage)
  , rbEntry offRdata       mcRdata
  , rbEntry offMcStatus    stat6
  , rbEntry offMcEvStatus  evStat
  , rbEntry offMcEvPending pend4
  , rbEntry offMcEvEnable  (quartz| ($st).mbClient.endpoint.csr.enable)
  , rbEntry offControl     (quartz| ($st).mbClient.endpoint.csr.control.storage)
  , rbEntry offDone        (quartz| ($st).mbClient.endpoint.csr.done.storage) ]

/-! ## 4. Unified Bridge-Free `MailboxSubsys` Stepper & Tier-3 `QFns` Kernel (`250` FF) -/

/-- Pure `aclk↑` step for `mailbox` + `mb_client` + both `32`-FF readback banks (`250` FF). -/
def stepMailboxSubsysBody {var fn}
    (abortFn : fn AbortFsmStepIn.qtype AbortFsmStepOut.qtype)
    (fifoFn  : fn SyncFifoStepIn.qtype SyncFifoStepOut.qtype)
    (rst : QExpr var fn .bool)
    (st : QExpr var fn MailboxSubsysState)
    (txn : QExpr var fn CsrTxn.qtype)
    (side : QExpr var fn MailboxSideIn.qtype) :
    QEExpr var fn (.pair MailboxSubsysState MailboxOut.qtype) :=
  (quartz|
    let rst := $rst; let st := $st; let txn := $txn; let side := $side
    let mSt := st.mailbox; let cSt := st.mbClient
    let mEnd := mSt.endpoint; let cEnd := cSt.endpoint
    let mCsr := mEnd.csr; let mFsm := mEnd.fsm
    let cCsr := cEnd.csr; let cEv := cEnd.ev
    let txFifo := mSt.txFifo; let rxFifo := mSt.rxFifo
    let lb := mSt.loopback
    let txRdbl := txFifo.readable; let rxRdbl := rxFifo.readable
    let txWritable := txFifo.level != 1024#11; let rxWritable := rxFifo.level != 1024#11
    let mWdataRe := mCsr.wdata.re; let mcWdataRe := cCsr.wdata.re
    let mAbort := $csrPulseRegFire(mCsr.control)
    let mDone  := $csrPulseRegFire(mCsr.done)
    let mcDone := $csrPulseRegFire(cCsr.done)
    let mRdataWe  := $csrHitRe(txn, bankMailbox, offRdata)
    let mStatusWe := $csrHitRe(txn, bankMailbox, offMbStatus)
    let mcRdataWe := $csrHitRe(txn, bankMbClient, offRdata)
    let mcStatusWe := $csrHitRe(txn, bankMbClient, offMcStatus)
    let rValid := if lb then (mcWdataRe || cSt.wPending) else side.wValid
    let rDone  := if lb then mcDone else side.wDone
    let rAbort := if lb then cEnd.fsm.wAbort else side.wAbort
    let wReady := if lb then mcRdataWe else side.rReady
    let rReady := rxWritable && rValid
    let fifoRst := rst || mAbort; let mAbInProg := mFsm.abortInProgress
    let mcWPend' := if rst then false
                    else if mcWdataRe && !rReady then true
                    else if rReady || (cEv.txErr && mcStatusWe) then false
                    else cSt.wPending
    let mEndRes := $(stepMboxEndpoint bankMailbox offMbEvPending offMbEvEnable abortFn
      (quartz| rst) (quartz| mEnd) (quartz| txn) (quartz| rAbort) (quartz| rDone)
      (quartz| mWdataRe && !txWritable) (quartz| mStatusWe) (quartz| mRdataWe &&
        !rxRdbl) (quartz| mStatusWe))
    let cEndRes := $(stepMboxEndpoint bankMbClient offMcEvPending offMcEvEnable abortFn
      (quartz| rst) (quartz| cEnd) (quartz| txn) (quartz| mFsm.wAbort) (quartz| mDone)
      (quartz| mcWdataRe && !rReady && cSt.wPending) (quartz| mcStatusWe) (quartz| mcRdataWe &&
        !txRdbl) (quartz| mcStatusWe))
    let txArg : SyncFifoStepIn.qtype := { fifoRst := fifoRst,
      fifoWe := mWdataRe && txWritable && !mAbInProg, stagedRe := wReady, st := txFifo }
    let rxArg : SyncFifoStepIn.qtype := { fifoRst := fifoRst, fifoWe := rReady && !mAbInProg,
      stagedRe := mRdataWe, st := rxFifo }
    let txRes := fifoFn(txArg); let rxRes := fifoFn(rxArg)
    let rb23Res := $(stepReadBankTable bankMailbox (quartz| mSt.readBank) (quartz| txn.adr)
      (mailboxReadEntries (quartz| st) (quartz| side.wAbort) (quartz| side.mailboxRdata)))
    let rb24Res := $(stepReadBankTable bankMbClient (quartz| cSt.readBank) (quartz| txn.adr)
      (mbClientReadEntries (quartz| st) (quartz| side.mbClientRdat)))
    let m' : MailboxState := {
      endpoint := mEndRes.1,
      loopback := $csrStorage(rst, txn, bankMailbox, offMbLoopback, mSt.loopback),
      txFifo := txRes.next, rxFifo := rxRes.next, readBank := rb23Res.1
    }
    let c' : MbClientState := { endpoint := cEndRes.1, wPending := mcWPend', readBank := rb24Res.1 }
    let st' : MailboxSubsysState := { mailbox := m', mbClient := c' }
    let out : MailboxOut.qtype := {
      wReady := rReady, rValid := txRdbl, rDone := mDone,
      rAbort := mEndRes.2.1, mailboxIrq := mEndRes.2.2, mbClientIrq := cEndRes.2.2,
      datR23 := rb23Res.2, datR24 := rb24Res.2
    }
    (st', out))

/-- Tier-3 `QFns` kernel for the unified `250`-FF `mailbox` + `mb_client` subsystem. -/
def mailboxSubsysFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair MailboxSubsysState MailboxStepIn.qtype) (.pair MailboxSubsysState
      MailboxOut.qtype) :=
  withAbortFsm var fn fun abortFn =>
  withSyncFifo var fn fun fifoFn =>
    (quartz|
      fn stepMailboxSubsys (arg : .pair MailboxSubsysState MailboxStepIn.qtype) :
          .pair MailboxSubsysState MailboxOut.qtype :=
        let (st, inp) := arg
        $(stepMailboxSubsysBody abortFn fifoFn (quartz| inp.rst) (quartz| st) (quartz| inp.txn)
          (quartz| inp.side)))

/-! ## 5. Parametricity (`*_rel`) & `.Wf` Theorems (`<= std3`) -/

private theorem stepMboxEndpoint_rel (bankId pendOff enOff : Nat)
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {af1 : fn1 AbortFsmStepIn.qtype AbortFsmStepOut.qtype}
    {af2 : fn2 AbortFsmStepIn.qtype AbortFsmStepOut.qtype}
    (haf : ⟨(AbortFsmStepIn.qtype, AbortFsmStepOut.qtype), (af1, af2)⟩ ∈ Γf)
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {e1 : QExpr var1 fn1 MboxEndpointState} {e2 : QExpr var2 fn2 MboxEndpointState}
    {t1 : QExpr var1 fn1 CsrTxn.qtype} {t2 : QExpr var2 fn2 CsrTxn.qtype}
    {ra1 rd1 ts1 tc1 rs1 rc1 : QExpr var1 fn1 .bool}
    {ra2 rd2 ts2 tc2 rs2 rc2 : QExpr var2 fn2 .bool}
    (hr : QExprRel Γv Γf r1 r2) (he : QExprRel Γv Γf e1 e2) (ht : QExprRel Γv Γf t1 t2)
    (hra : QExprRel Γv Γf ra1 ra2) (hrd : QExprRel Γv Γf rd1 rd2)
    (hts : QExprRel Γv Γf ts1 ts2) (htc : QExprRel Γv Γf tc1 tc2)
    (hrs : QExprRel Γv Γf rs1 rs2) (hrc : QExprRel Γv Γf rc1 rc2) :
    QEExprRel Γv Γf (stepMboxEndpoint bankId pendOff enOff af1 r1 e1 t1 ra1 rd1 ts1 tc1 rs1 rc1)
                    (stepMboxEndpoint bankId pendOff enOff af2 r2 e2 t2 ra2 rd2 ts2 tc2 rs2 rc2) :=
                      by
  unfold stepMboxEndpoint
  refine .letE _ hr fun _ _ =>
    .letE _ (he.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (ht.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hra.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hrd.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (hts.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (htc.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))) (fun _ h => h)) fun _ _ =>
    .letE _ (hrs.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))) (fun _ h =>
        h)) fun _ _ =>
    .letE _ (hrc.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))) (fun _ h =>
        h)) fun _ _ => ?_
  refine .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ =>
    .bind _ (by quartz_wf) fun _ _ =>
    .letE _ (.call haf (by quartz_wf)) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .bind _ (stepEventFlex_rel (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf) (by
      quartz_wf) (by quartz_wf) (by quartz_wf)) fun _ _ =>
    .bind _ (stepEventFlex_rel (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf) (by
      quartz_wf) (by quartz_wf) (by quartz_wf)) fun _ _ =>
    .bind _ (stepEventFlex_rel (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf) (by
      quartz_wf) (by quartz_wf) (by quartz_wf)) fun _ _ =>
    .bind _ (stepCsrPulseReg_rel _ _ (by quartz_wf) (by quartz_wf) (by quartz_wf)) fun _ _ =>
    .bind _ (stepCsrPulseReg_rel _ _ (by quartz_wf) (by quartz_wf) (by quartz_wf)) fun _ _ =>
    .bind _ (stepCsrPulseReg_rel _ _ (by quartz_wf) (by quartz_wf) (by quartz_wf)) fun _ _ =>
    .bind _ (stepCsrPulseReg_rel _ _ (by quartz_wf) (by quartz_wf) (by quartz_wf)) fun _ _ => ?_
  quartz_wf

theorem mailboxSubsysFn_wf : QFns.Wf mailboxSubsysFn := by
  intro _ _ _ _
  unfold mailboxSubsysFn withAbortFsm withSyncFifo
  refine .letFn _ _ (fun _ _ => by unfold stepAbortFsmCore; quartz_wf) fun _ _ =>
    .letFn _ _ (fun _ _ => by unfold stepSyncFifoCore; quartz_wf) fun _ _ =>
    .retFn _ _ fun _ _ => ?_
  unfold stepMailboxSubsysBody
  refine .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .letE _ (by quartz_wf) fun _ _ => .letE _ (by quartz_wf) fun _ _ =>
    .bind _ (stepMboxEndpoint_rel _ _ _ (.tail _ (.head _)) (by quartz_wf) (by quartz_wf) (by
      quartz_wf)
      (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf))
        fun _ _ =>
    .bind _ (stepMboxEndpoint_rel _ _ _ (.tail _ (.head _)) (by quartz_wf) (by quartz_wf) (by
      quartz_wf)
      (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf) (by quartz_wf))
        fun _ _ =>
    .bind _ (by quartz_wf) fun _ _ => .bind _ (by quartz_wf) fun _ _ =>
    .letE _ (.call (.head _) (by quartz_wf)) fun _ _ =>
    .letE _ (.call (.head _) (by quartz_wf)) fun _ _ =>
    .bind _ (stepReadBankTable_rel _ (by quartz_wf) (by quartz_wf)
      (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf))
      (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf))
      (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf))
        .nil)))))))))) fun _ _ =>
    .bind _ (stepReadBankTable_rel _ (by quartz_wf) (by quartz_wf)
      (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf))
      (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf))
      (.cons (.mk (by quartz_wf)) (.cons (.mk (by quartz_wf)) .nil))))))))) fun _ _ => ?_
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
