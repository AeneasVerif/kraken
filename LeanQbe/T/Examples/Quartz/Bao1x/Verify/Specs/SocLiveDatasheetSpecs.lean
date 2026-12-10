/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

@[expose] public section

/-!
# Live SoC Functional Datasheet & Hardware-Invariant Specifications
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs`)

Zero-custom-axiom (`<= std3`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings)
functional datasheet specifications and inductive `HwInv` preservation proofs proved directly
against the live silicon-CEC-verified Quartz SoC RTL modules (`Arch/Soc/*`):

1. **`Timers`:**
   - `cramsocTimer_countdown_reload_spec` (countdown, reload on 0, load-hold when disabled)
   - `cramsocTimer_update_snapshot_spec` (1-cycle `updateValueRe` snapshot into `valueStatus`)
   - `cramsocTimer_irq_spec` (`irq = (zeroPending && enable)`)
   - `d11ctime_countdown_reload_heartbeat_spec` (countdown, reload `control`, toggle `heartbeat`)
   - `d11ctime_csr_write_spec` (CSR write to `control`)
2. **`SysCtrl`:**
   - `idleSleep_sleepReady_iff` (`sleepReady ↔ wfiActive ∧ noIrqPending ∧ ¬busActive ∧ timeout = 0`)
   - `idleSleep_timeout_spec` (reload `64` on bus activity, countdown when idle, `≤ 64` invariant)
   - `debugResetSync_1cycle_shift_spec` & `debugResetSync_2cycle_delay_spec` (exact 2-cycle delay)
3. **`Mailbox`:**
   - `AbortFsmHwInv` + `abortFsm_reset_establishes_hwInv` + `abortFsm_hwInv_preserved` +
     `abortFsm_outputs_spec`
   - `SyncFifoHwInv` + `syncFifo_reset_establishes_hwInv` + `syncFifo_hwInv_preserved` +
     `syncFifo_hwInv_no_rdw` (unconditional RDW freedom on simultaneous `doRd ∧ doWr`)
4. **`TicktimerSusres`:**
   - `ticktimer_lockout_suppresses_alarm` (lockout masks alarm & IRQ unconditionally)
   - `ticktimer_msleepLo_write_sets_lockout` (2-cycle write→latch lockout during 64-bit update)
   - `ticktimer_alarm_iff` (exact `target ≤ timeStatus ∧ enable` when unlocked)
5. **`CsrBus`:**
   - `CsrBridgeHwInv` + `csrBridge_reset_establishes_hwInv` + `csrBridge_hwInv_preserved`
     (`state ≠ reserved3`, `awReqCnt`/`arReqCnt` exact tracking, `awSel`/`arSel` tracking)
   - `csrBridge_aw_ar_mutex` (`¬(awReady ∧ arReady)`, `bResp = OKAY`, `rResp = OKAY`)
   - `eventMgr_irqOut_iff` & `eventMgr_w1c_clear_spec` (`irqOut = ((pending &&& enable) ≠ 0)` and
     bitwise W1C pending clear + `triggerD` sampling)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

/-! ## 0. Local 1-Bit / BitVec Helpers -/

private theorem bv1_and_eq_one_iff (a b : BitVec 1) :
    (a &&& b) = 1#1 ↔ a = 1#1 ∧ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_or_eq_zero_iff (a b : BitVec 1) :
    (a ||| b) = 0#1 ↔ a = 0#1 ∧ b = 0#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

private theorem bv1_not_eq_one_iff (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = 1#1 ↔ a = 0#1 := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem bv1_ofBool_eq_one_iff (p : Bool) :
    BitVec.ofBool p = 1#1 ↔ p = true := by
  cases p <;> decide

private theorem bv1_not_self (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = ~~~a := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem bv1_eq_zero_iff_ne_one (a : BitVec 1) : a = 0#1 ↔ a ≠ 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> decide

private theorem qne_eq_one_iff {w : Nat} (a b : BitVec w) :
    BitVec.ofBool (BitVec.ofBool (a == b) == 0#1) = 1#1 ↔ a ≠ b := by
  by_cases h : a = b
  · subst h; simp
  · simp [beq_false_of_ne h, h]

/-! ## 1. `Timers`: Live `cramsoc_timer` & `d11ctime` Datasheet Specs -/

/-- **`cramsoc_timer` Countdown, Reload & Disable-Hold Spec:**
Directly on live `qCramsocTimer.stepFn` with `rst = 0#1`:
1. When `en = 1#1` and `value ≠ 0#32`, `value' = value - 1#32` and `zeroTriggerD' = 0#1`.
2. When `en = 1#1` and `value = 0#32`, `value' = reload`, `zeroTriggerD' = 1#1`, and if
   `zeroTriggerD = 0#1` (rising edge) then `zeroPending' = 1#1`.
3. When `en = 0#1`, `value' = load`. -/
theorem cramsocTimer_countdown_reload_spec (st : CramsocTimerState) (txn : CsrTxn) :
    let inp := CramsocTimerIn.toQ { rst := 0#1, txn := txn }
    let st' := CramsocTimerState.ofQ (qCramsocTimer.stepFn (CramsocTimerState.toQ st) inp).1
    (st.csr.en = 1#1 → st.core.value ≠ 0#32 →
      st'.core.value = st.core.value - 1#32 ∧ st'.core.zeroTriggerD = 0#1) ∧
    (st.csr.en = 1#1 → st.core.value = 0#32 →
      st'.core.value = st.csr.reload ∧ st'.core.zeroTriggerD = 1#1 ∧
      (st.core.zeroTriggerD = 0#1 → st'.core.zeroPending = 1#1)) ∧
    (st.csr.en = 0#1 → st'.core.value = st.csr.load) := by
  rcases st with ⟨csr, core, rb⟩
  rcases csr with ⟨load, reload, en, updS, updRe, pendRe, pendR, enable⟩
  rcases core with ⟨valStat, zPend, zTrigD, val⟩
  dsimp only [QSeqModule.stepFn, qCramsocTimer, mkSeq, stepCramsocTimer,
    stepCsrPulseReg, stepCsrPulseRegDyn, stepEventFlex,
    CramsocTimerIn.toQ, CramsocTimerState.toQ, CramsocTimerState.ofQ,
    CramsocTimerCsrState.toQ, CramsocTimerCsrState.ofQ,
    CramsocTimerCoreState.toQ, CramsocTimerCoreState.ofQ,
    CramsocTimerIn.qtype, CramsocTimerState.qtype, CramsocTimerCsrState.qtype,
    CramsocTimerCoreState.qtype, CramsocTimerOut.qtype, CsrTxn.qtype,
    CsrPulseReg, EventFlexState, CsrReadBankState, QExpr.bfalse, QExpr.btrue,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, ?_, ?_⟩
  · intro hEn hNe
    have hBeq : (val == 0#32) = false := beq_false_of_ne hNe
    simp only [hEn, hBeq, show (0#1 != 0#1) = false by decide,
      show (1#1 != 0#1) = true by decide, bv1_ofBool_false, Bool.false_eq_true, ↓reduceIte,
      and_self]
  · intro hEn hEq
    subst hEq
    simp only [hEn, show (0#1 != 0#1) = false by decide,
      show (1#1 != 0#1) = true by decide, show (0#32 == 0#32) = true by decide,
      bv1_ofBool_true, Bool.false_eq_true, ↓reduceIte, true_and]
    intro hTd
    subst hTd
    rcases bv1_cases zPend with rfl | rfl <;>
    rcases bv1_cases pendRe with rfl | rfl <;>
    rcases bv1_cases pendR with rfl | rfl <;>
    decide
  · intro hEn
    simp only [hEn, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]

/-- **`cramsoc_timer` Update-Value Snapshot Spec:**
Directly on live `qCramsocTimer.stepFn` with `rst = 0#1`:
1. Writing to `(bankCramsocTimer, offTimerUpdateValue)` sets `csr'.updateValueRe = 1#1`.
2. Whenever `st.csr.updateValueRe = 1#1`, `st'.core.valueStatus = st.core.value` (exact snapshot).
3. Whenever `st.csr.updateValueRe = 0#1`, `st'.core.valueStatus = st.core.valueStatus` (hold). -/
theorem cramsocTimer_update_snapshot_spec (st : CramsocTimerState) (txn : CsrTxn) :
    let inp := CramsocTimerIn.toQ { rst := 0#1, txn := txn }
    let st' := CramsocTimerState.ofQ (qCramsocTimer.stepFn (CramsocTimerState.toQ st) inp).1
    (txn.we = 1#1 → txn.adr = BitVec.ofNat 16 (csrAddrVal bankCramsocTimer offTimerUpdateValue) →
      st'.csr.updateValueRe = 1#1) ∧
    (st.csr.updateValueRe = 1#1 → st'.core.valueStatus = st.core.value) ∧
    (st.csr.updateValueRe = 0#1 → st'.core.valueStatus = st.core.valueStatus) := by
  rcases st with ⟨csr, core, rb⟩
  rcases csr with ⟨load, reload, en, updS, updRe, pendRe, pendR, enable⟩
  rcases core with ⟨valStat, zPend, zTrigD, val⟩
  rcases txn with ⟨we, re, adr, wdata⟩
  dsimp only [QSeqModule.stepFn, qCramsocTimer, mkSeq, stepCramsocTimer,
    stepCsrPulseReg, stepCsrPulseRegDyn, stepEventFlex,
    CramsocTimerIn.toQ, CramsocTimerState.toQ, CramsocTimerState.ofQ,
    CramsocTimerCsrState.toQ, CramsocTimerCsrState.ofQ,
    CramsocTimerCoreState.toQ, CramsocTimerCoreState.ofQ, CsrTxn.toQ,
    CramsocTimerIn.qtype, CramsocTimerState.qtype, CramsocTimerCsrState.qtype,
    CramsocTimerCoreState.qtype, CramsocTimerOut.qtype, CsrTxn.qtype,
    CsrPulseReg, EventFlexState, CsrReadBankState, QExpr.bfalse, QExpr.btrue,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, ?_, ?_⟩
  · intro hWe hAdr
    subst hWe; subst hAdr
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    rfl
  · intro hRe
    simp only [hRe, show (0#1 != 0#1) = false by decide,
      show (1#1 != 0#1) = true by decide, Bool.false_eq_true, ↓reduceIte]
  · intro hRe
    simp only [hRe, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]

/-- **`cramsoc_timer` IRQ Output Spec:** `out.irq = 1#1 ↔ zeroPending = 1#1 ∧ enable = 1#1`. -/
theorem cramsocTimer_irq_spec (st : CramsocTimerState) (rst : BitVec 1) (txn : CsrTxn) :
    let inp := CramsocTimerIn.toQ { rst := rst, txn := txn }
    let out := CramsocTimerOut.ofQ (qCramsocTimer.stepFn (CramsocTimerState.toQ st) inp).2
    out.irq = 1#1 ↔ st.core.zeroPending = 1#1 ∧ st.csr.enable = 1#1 := by
  rcases st with ⟨csr, core, rb⟩
  rcases csr with ⟨load, reload, en, updS, updRe, pendRe, pendR, enable⟩
  rcases core with ⟨valStat, zPend, zTrigD, val⟩
  dsimp only [QSeqModule.stepFn, qCramsocTimer, mkSeq, stepCramsocTimer,
    CramsocTimerIn.toQ, CramsocTimerState.toQ, CramsocTimerOut.ofQ,
    CramsocTimerCsrState.toQ, CramsocTimerCoreState.toQ,
    CramsocTimerIn.qtype, CramsocTimerState.qtype, CramsocTimerCsrState.qtype,
    CramsocTimerCoreState.qtype, CramsocTimerOut.qtype, CsrTxn.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  rcases bv1_cases zPend with rfl | rfl <;> rcases bv1_cases enable with rfl | rfl <;> decide

/-- **`d11ctime` Always-On Countdown, Reload & Heartbeat Toggle Spec:**
Directly on live `qD11cTime.stepFn` with `rst = 0#1` and `tickAon = 1#1`:
1. When `counter ≠ 0#32`, `counter' = counter - 1#32` and `heartbeat' = heartbeat`.
2. When `counter = 0#32`, `counter' = st.csr.control` and `heartbeat' = ~~~st.aon.heartbeat`.
3. Output `out.heartbeat` equals registered `st.aon.heartbeat`. -/
theorem d11ctime_countdown_reload_heartbeat_spec
    (st : D11cTimeState) (tickAclk : BitVec 1) (txn : CsrTxn) :
    let inp := D11cTimeIn.toQ { rst := 0#1, tickAclk := tickAclk, tickAon := 1#1, txn := txn }
    let res := qD11cTime.stepFn (D11cTimeState.toQ st) inp
    let st' := D11cTimeState.ofQ res.1
    let out := D11cTimeOut.ofQ res.2
    (st.aon.counter ≠ 0#32 →
      st'.aon.counter = st.aon.counter - 1#32 ∧ st'.aon.heartbeat = st.aon.heartbeat) ∧
    (st.aon.counter = 0#32 →
      st'.aon.counter = st.csr.control ∧ st'.aon.heartbeat = ~~~st.aon.heartbeat) ∧
    out.heartbeat = st.aon.heartbeat := by
  rcases st with ⟨⟨ctrl⟩, ⟨cnt, hb⟩, rb⟩
  dsimp only [QSeqModule.stepFn, qD11cTime, mkSeq, stepD11cTime, stepD11cTimeCsr, stepD11cTimeAon,
    D11cTimeIn.toQ, D11cTimeState.toQ, D11cTimeState.ofQ, D11cTimeOut.ofQ,
    D11cTimeCsrState.toQ, D11cTimeAonState.toQ, D11cTimeAonState.ofQ,
    D11cTimeIn.qtype, D11cTimeState.qtype, D11cTimeCsrState.qtype, D11cTimeAonState.qtype,
    D11cTimeOut.qtype, CsrTxn.qtype, QExpr.bfalse, QExpr.btrue,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, ?_, rfl⟩
  · intro hNe
    have hBeq : (cnt == 0#32) = false := beq_false_of_ne hNe
    simp only [hBeq, show (0#1 != 0#1) = false by decide,
      show (1#1 != 0#1) = true by decide, bv1_ofBool_false, Bool.false_eq_true, ↓reduceIte,
      and_self]
  · intro hEq
    subst hEq
    simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      show (0#32 == 0#32) = true by decide, bv1_ofBool_true, Bool.false_eq_true, ↓reduceIte,
      true_and]
    exact bv1_not_self hb

/-- **`d11ctime` CSR Control Write Spec:**
Writing `(bankD11cTime, offD11cControl)` with `rst = 0#1` and `tickAclk = 1#1` updates
`st'.csr.control = txn.wdata`; non-matching transactions hold `st.csr.control`. -/
theorem d11ctime_csr_write_spec (st : D11cTimeState) (tickAon : BitVec 1) (txn : CsrTxn) :
    let inp := D11cTimeIn.toQ { rst := 0#1, tickAclk := 1#1, tickAon := tickAon, txn := txn }
    let st' := D11cTimeState.ofQ (qD11cTime.stepFn (D11cTimeState.toQ st) inp).1
    (txn.we = 1#1 → txn.adr = BitVec.ofNat 16 (csrAddrVal bankD11cTime offD11cControl) →
      st'.csr.control = txn.wdata) ∧
    ((txn.we = 0#1 ∨ txn.adr ≠ BitVec.ofNat 16 (csrAddrVal bankD11cTime offD11cControl)) →
      st'.csr.control = st.csr.control) := by
  rcases st with ⟨⟨ctrl⟩, ⟨cnt, hb⟩, rb⟩
  rcases txn with ⟨we, re, adr, wdata⟩
  dsimp only [QSeqModule.stepFn, qD11cTime, mkSeq, stepD11cTime, stepD11cTimeCsr, stepD11cTimeAon,
    D11cTimeIn.toQ, D11cTimeState.toQ, D11cTimeState.ofQ,
    D11cTimeCsrState.toQ, D11cTimeCsrState.ofQ, CsrTxn.toQ,
    D11cTimeIn.qtype, D11cTimeState.qtype, D11cTimeCsrState.qtype, D11cTimeAonState.qtype,
    D11cTimeOut.qtype, CsrTxn.qtype, QExpr.bfalse, QExpr.btrue,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  constructor
  · intro hWe hAdr
    subst hWe; subst hAdr
    simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
      show (1#1 &&& BitVec.ofBool (BitVec.ofNat 16 (csrAddrVal bankD11cTime offD11cControl) ==
        BitVec.ofNat 16 (csrAddrVal bankD11cTime offD11cControl)) != 0#1) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp
  · intro hNo
    rcases hNo with hWe | hAdr
    · subst hWe
      simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        bv1_zero_and, Bool.false_eq_true, ↓reduceIte]
    · have hBeq : (adr == BitVec.ofNat 16 (csrAddrVal bankD11cTime offD11cControl)) = false :=
        beq_false_of_ne hAdr
      simp only [hBeq, show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        bv1_ofBool_false, bv1_and_zero, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. `SysCtrl`: Live `idleSleep` & `debugResetSync` Datasheet Specs -/

/-- Live combinational bus-active predicate matching `SysCtrl.stepIdleSleep`. -/
def idleSleepBusActive (st : IdleSleepState) (inp : IdleSleepIn) : Prop :=
  let to := st.timeout
  (inp.ibusR.arValid = 1#1 ∨ inp.ibusR.rValid = 1#1 ∨ to.ibusRActive = 1#1) ∨
  (inp.dbusR.arValid = 1#1 ∨ inp.dbusR.rValid = 1#1 ∨ to.dbusRActive = 1#1) ∨
  (inp.dbusW.awValid = 1#1 ∨ inp.dbusW.wValid = 1#1 ∨ inp.dbusW.bValid = 1#1 ∨
    to.dbusWActive = 1#1) ∨
  (inp.pbusR.arValid = 1#1 ∨ inp.pbusR.rValid = 1#1 ∨ to.pbusRActive = 1#1) ∨
  (inp.pbusW.awValid = 1#1 ∨ inp.pbusW.wValid = 1#1 ∨ inp.pbusW.bValid = 1#1 ∨
    to.pbusWActive = 1#1)

/-- **`idleSleep` Sleep-Ready Datasheet Spec:**
Directly on live `qIdleSleep.stepFn`, `sleepReady = 1#1` if and only if
`wfiActive = 1#1 ∧ st.noIrqPending = 1#1 ∧ ¬idleSleepBusActive st inp ∧ activeTimeout = 0#7`. -/
theorem idleSleep_sleepReady_iff (st : IdleSleepState) (inp : IdleSleepIn) :
    (qIdleSleep.stepFn (IdleSleepState.toQ st) (IdleSleepIn.toQ inp)).2 = 1#1 ↔
      inp.wfiActive = 1#1 ∧
      st.noIrqPending = 1#1 ∧
      ¬idleSleepBusActive st inp ∧
      st.timeout.activeTimeout = 0#7 := by
  rcases st with ⟨⟨cnt, ibA, dbRA, dbWA, pbRA, pbWA⟩, noIrq⟩
  rcases inp with ⟨rst, tkAclk, tkAon, wfi, irq30, irq23,
    ⟨ibAr, ibR, ibRR, ibRL⟩, ⟨dbAr, dbR, dbRR, dbRL⟩,
    ⟨dbAw, dbW, dbB, dbBR⟩, ⟨pbAr, pbR, pbRR⟩, ⟨pbAw, pbW, pbB, pbBR⟩⟩
  dsimp only [QSeqModule.stepFn, qIdleSleep, mkSeq, stepIdleSleep,
    stepBurstRdMon, stepLiteRdMon, stepWrMon, qStepSrLatch, nextNoIrqPending,
    idleSleepBusActive, IdleSleepIn.toQ, IdleSleepState.toQ, ActiveTimeoutState.toQ,
    AxiBurstRdMon.toQ, AxiLiteRdMon.toQ, AxiWrMon.toQ,
    IdleSleepIn.qtype, IdleSleepState.qtype, ActiveTimeoutState.qtype,
    AxiBurstRdMon.qtype, AxiLiteRdMon.qtype, AxiWrMon.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [bv1_and_eq_one_iff, bv1_ofBool_eq_one_iff, beq_iff_eq, bv1_or_eq_zero_iff]
  simp only [bv1_eq_zero_iff_ne_one, not_or, and_assoc]

/-- **`idleSleep` Active-Timeout Reload, Countdown & `≤ 64` Invariant:**
Directly on live `qIdleSleep.stepFn` with `rst = 0#1` and `tickAclk = 1#1`:
1. If `idleSleepBusActive st inp`, `activeTimeout' = 64#7`.
2. If `¬idleSleepBusActive st inp` and `activeTimeout ≠ 0#7`,
   `activeTimeout' = activeTimeout - 1#7`.
3. If `¬idleSleepBusActive st inp` and `activeTimeout = 0#7`, `activeTimeout' = 0#7`.
4. `activeTimeout.toNat ≤ 64` is inductively preserved. -/
theorem idleSleep_timeout_spec (st : IdleSleepState) (inp : IdleSleepIn)
    (hRst : inp.rst = 0#1) (hTick : inp.tickAclk = 1#1) :
    let st' := IdleSleepState.ofQ
      (qIdleSleep.stepFn (IdleSleepState.toQ st) (IdleSleepIn.toQ inp)).1
    (idleSleepBusActive st inp → st'.timeout.activeTimeout = 64#7) ∧
    (¬idleSleepBusActive st inp → st.timeout.activeTimeout ≠ 0#7 →
      st'.timeout.activeTimeout = st.timeout.activeTimeout - 1#7) ∧
    (¬idleSleepBusActive st inp → st.timeout.activeTimeout = 0#7 →
      st'.timeout.activeTimeout = 0#7) ∧
    (st.timeout.activeTimeout.toNat ≤ 64 → st'.timeout.activeTimeout.toNat ≤ 64) := by
  rcases st with ⟨⟨cnt, ibA, dbRA, dbWA, pbRA, pbWA⟩, noIrq⟩
  rcases inp with ⟨rst, tkAclk, tkAon, wfi, irq30, irq23,
    ⟨ibAr, ibR, ibRR, ibRL⟩, ⟨dbAr, dbR, dbRR, dbRL⟩,
    ⟨dbAw, dbW, dbB, dbBR⟩, ⟨pbAr, pbR, pbRR⟩, ⟨pbAw, pbW, pbB, pbBR⟩⟩
  dsimp only at hRst hTick
  subst hRst; subst hTick
  dsimp only [QSeqModule.stepFn, qIdleSleep, mkSeq, stepIdleSleep,
    stepBurstRdMon, stepLiteRdMon, stepWrMon, qStepSrLatch, nextNoIrqPending,
    idleSleepBusActive, IdleSleepIn.toQ, IdleSleepState.toQ, IdleSleepState.ofQ,
    ActiveTimeoutState.toQ, ActiveTimeoutState.ofQ,
    AxiBurstRdMon.toQ, AxiLiteRdMon.toQ, AxiWrMon.toQ,
    IdleSleepIn.qtype, IdleSleepState.qtype, ActiveTimeoutState.qtype,
    AxiBurstRdMon.qtype, AxiLiteRdMon.qtype, AxiWrMon.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
    Bool.false_eq_true, ↓reduceIte]
  generalize hBusyDef :
    ((ibAr ||| (ibR ||| ibA)) ||| (dbAr ||| (dbR ||| dbRA))) |||
    ((dbAw ||| (dbW ||| (dbB ||| dbWA))) |||
      ((pbAr ||| (pbR ||| pbRA)) ||| (pbAw ||| (pbW ||| (pbB ||| pbWA))))) = busBusy
  have hBusyIff : busBusy = 0#1 ↔
      ¬((ibAr = 1#1 ∨ ibR = 1#1 ∨ ibA = 1#1) ∨
        (dbAr = 1#1 ∨ dbR = 1#1 ∨ dbRA = 1#1) ∨
        (dbAw = 1#1 ∨ dbW = 1#1 ∨ dbB = 1#1 ∨ dbWA = 1#1) ∨
        (pbAr = 1#1 ∨ pbR = 1#1 ∨ pbRA = 1#1) ∨
        (pbAw = 1#1 ∨ pbW = 1#1 ∨ pbB = 1#1 ∨ pbWA = 1#1)) := by
    rw [← hBusyDef]
    simp only [bv1_or_eq_zero_iff]
    simp only [bv1_eq_zero_iff_ne_one, not_or, and_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hAct
    have h1 : busBusy = 1#1 := by
      rcases bv1_cases busBusy with h0 | h1
      · exact absurd hAct (hBusyIff.mp h0)
      · exact h1
    simp [h1]
  · intro hIdle hNe
    have h0 : busBusy = 0#1 := hBusyIff.mpr hIdle
    have hBeq : (cnt == 0#7) = false := beq_false_of_ne hNe
    simp [h0, hBeq]
  · intro hIdle hEq
    have h0 : busBusy = 0#1 := hBusyIff.mpr hIdle
    subst hEq
    simp [h0]
  · intro hLe
    rcases bv1_cases busBusy with h0 | h1
    · simp only [h0, show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : cnt = 0#7
      · subst hc; decide
      · have hBeq : (cnt == 0#7) = false := beq_false_of_ne hc
        simp only [hBeq, bv1_ofBool_false, show (0#1 != 0#1) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        have hPos : 0 < cnt.toNat :=
          Nat.pos_of_ne_zero fun hz => hc (BitVec.eq_of_toNat_eq hz)
        have hCntLt : cnt.toNat < 128 := cnt.isLt
        have hSub : (cnt - 1#7).toNat = cnt.toNat - 1 := by
          rw [BitVec.toNat_sub]; simp; omega
        omega
    · simp only [h1, show (1#1 != 0#1) = true by decide, ↓reduceIte]; decide

/-- **`debugResetSync` 1-Cycle Shift Spec:**
With `rst = 0#1`, `resetDebugLogic' = resetOut` and `debugReset' = st.resetDebugLogic`. -/
theorem debugResetSync_1cycle_shift_spec (st : DebugResetSyncState) (resetOut : BitVec 1) :
    let inp := DebugResetSyncIn.toQ { rst := 0#1, resetOut := resetOut }
    let st' := DebugResetSyncState.ofQ (qDebugResetSync.stepFn (DebugResetSyncState.toQ st) inp).1
    st'.resetDebugLogic = resetOut ∧ st'.debugReset = st.resetDebugLogic := by
  rcases st with ⟨dbgR, rstDbg⟩
  dsimp only [QSeqModule.stepFn, qDebugResetSync, mkSeq, stepDebugResetSync,
    DebugResetSyncIn.toQ, DebugResetSyncState.toQ, DebugResetSyncState.ofQ,
    DebugResetSyncIn.qtype, DebugResetSyncState.qtype, QExpr.bfalse,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  exact ⟨rfl, rfl⟩

/-- **`debugResetSync` Exact 2-Cycle Synchronous Delay Spec:**
Stepping `qDebugResetSync` for two consecutive cycles with `rst = 0#1` on inputs `r0`, `r1`
delivers `st₂.debugReset = r0` and `st₂.resetDebugLogic = r1`. -/
theorem debugResetSync_2cycle_delay_spec (st : DebugResetSyncState) (r0 r1 : BitVec 1) :
    let st1 := DebugResetSyncState.ofQ
      (qDebugResetSync.stepFn (DebugResetSyncState.toQ st)
        (DebugResetSyncIn.toQ { rst := 0#1, resetOut := r0 })).1
    let st2 := DebugResetSyncState.ofQ
      (qDebugResetSync.stepFn (DebugResetSyncState.toQ st1)
        (DebugResetSyncIn.toQ { rst := 0#1, resetOut := r1 })).1
    st2.debugReset = r0 ∧ st2.resetDebugLogic = r1 := by
  have h1 := debugResetSync_1cycle_shift_spec st r0
  let st1 := DebugResetSyncState.ofQ
    (qDebugResetSync.stepFn (DebugResetSyncState.toQ st)
      (DebugResetSyncIn.toQ { rst := 0#1, resetOut := r0 })).1
  have h2 := debugResetSync_1cycle_shift_spec st1 r1
  exact ⟨h2.2.trans h1.1, h2.1⟩

/-! ## 3. `Mailbox`: Live `AbortFsm` & `SyncFifo` `HwInv` Preservation -/

/-- Hardware inductive invariant for live `Mailbox.AbortFsmState` (`5` FF):
1. `abortInProgress = 1#1 ↔ phase ∈ {reqSent, peerReq}`,
2. `phase ∈ {reqSent, ackPulse} → wAbort = 1#1`,
3. `phase = peerReq → wAbort = 0#1`. -/
def AbortFsmHwInv (fsm : AbortFsmState) : Prop :=
  (fsm.abortInProgress = 1#1 ↔ fsm.phase = .reqSent ∨ fsm.phase = .peerReq) ∧
  ((fsm.phase = .reqSent ∨ fsm.phase = .ackPulse) → fsm.wAbort = 1#1) ∧
  (fsm.phase = .peerReq → fsm.wAbort = 0#1)

/-- `rst = 1#1` establishes `AbortFsmHwInv` on live `stepAbortFsmCore`. -/
theorem abortFsm_reset_establishes_hwInv (abort rAbort : BitVec 1) (fsm : AbortFsmState) :
    let out := AbortFsmStepOut.ofQ
      (stepAbortFsmCore (.const 1#1) (.const abort) (.const rAbort)
        (.const (AbortFsmState.toQ fsm))).interp
    AbortFsmHwInv out.next := by
  dsimp only [stepAbortFsmCore, AbortFsmStepOut.ofQ, AbortFsmState.ofQ, AbortFsmPhase.ofQ,
    AbortFsmStepOut.qtype, AbortFsmState.qtype, AbortFsmPhase.qtype,
    AbortFsmHwInv, QExpr.bfalse, QExpr.btrue,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
  decide

/-- **`AbortFsm` Inductive `HwInv` Preservation:**
Directly on live `Mailbox.stepAbortFsmCore`, `AbortFsmHwInv` is preserved for ALL
`(rst, abort, rAbort)`. -/
theorem abortFsm_hwInv_preserved (rst abort rAbort : BitVec 1) (fsm : AbortFsmState)
    (hInv : AbortFsmHwInv fsm) :
    let out := AbortFsmStepOut.ofQ
      (stepAbortFsmCore (.const rst) (.const abort) (.const rAbort)
        (.const (AbortFsmState.toQ fsm))).interp
    AbortFsmHwInv out.next := by
  rcases fsm with ⟨ph, ack, inProg, wAb⟩
  rcases bv1_cases rst with rfl | rfl
  · rcases hInv with ⟨hIp, hWa1, hWa0⟩
    cases ph <;>
    rcases bv1_cases abort with rfl | rfl <;>
    rcases bv1_cases rAbort with rfl | rfl <;>
    rcases bv1_cases inProg with rfl | rfl <;>
    rcases bv1_cases wAb with rfl | rfl <;>
    dsimp only [stepAbortFsmCore, AbortFsmStepOut.ofQ, AbortFsmState.toQ, AbortFsmState.ofQ,
      AbortFsmPhase.toQ, AbortFsmPhase.ofQ, AbortFsmStepOut.qtype, AbortFsmState.qtype,
      AbortFsmPhase.qtype, AbortFsmHwInv, QExpr.bfalse, QExpr.btrue,
      QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp] at hIp hWa1 hWa0 ⊢ <;>
    first | decide | (exfalso; revert hIp hWa1 hWa0; decide)
  · exact abortFsm_reset_establishes_hwInv abort rAbort ⟨ph, ack, inProg, wAb⟩

/-- **`AbortFsm` Event-Pulse Outputs Spec:**
Directly on live `stepAbortFsmCore`:
1. `abortInit = 1#1 ↔ phase = idle ∧ abort = 0#1 ∧ rAbort = 1#1`,
2. `abortDone = 1#1 ↔ phase = reqSent ∧ rAbort = 1#1`,
3. `abortInit` and `abortDone` are mutually exclusive. -/
theorem abortFsm_outputs_spec (rst abort rAbort : BitVec 1) (fsm : AbortFsmState) :
    let out := AbortFsmStepOut.ofQ
      (stepAbortFsmCore (.const rst) (.const abort) (.const rAbort)
        (.const (AbortFsmState.toQ fsm))).interp
    (out.abortInit = 1#1 ↔ fsm.phase = .idle ∧ abort = 0#1 ∧ rAbort = 1#1) ∧
    (out.abortDone = 1#1 ↔ fsm.phase = .reqSent ∧ rAbort = 1#1) ∧
    ¬(out.abortInit = 1#1 ∧ out.abortDone = 1#1) := by
  rcases fsm with ⟨ph, ack, inProg, wAb⟩
  cases ph <;>
  rcases bv1_cases abort with rfl | rfl <;>
  rcases bv1_cases rAbort with rfl | rfl <;>
  dsimp only [stepAbortFsmCore, AbortFsmStepOut.ofQ, AbortFsmState.toQ, AbortFsmPhase.toQ,
    AbortFsmStepOut.qtype, AbortFsmState.qtype, AbortFsmPhase.qtype,
    QExpr.bfalse, QExpr.btrue,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp] <;>
  decide

/-- Hardware inductive invariant for live `Mailbox.SyncFifoState` (`32` FF):
`level ≤ 1024` and `produce ≡ consume + level (mod 1024)`. -/
def SyncFifoHwInv (st : SyncFifoState) : Prop :=
  st.level.toNat ≤ 1024 ∧
  st.produce.toNat = (st.consume.toNat + st.level.toNat) % 1024

/-- Total FIFO occupancy (SRAM entries `level` + 1-entry staging register `readable`). -/
def syncFifoOccupancy (st : SyncFifoState) : Nat :=
  st.level.toNat + st.readable.toNat

/-- `fifoRst = 1#1` establishes `SyncFifoHwInv` and `occupancy = 0`. -/
theorem syncFifo_reset_establishes_hwInv (fifoWe stagedRe : BitVec 1) (st : SyncFifoState) :
    let out := SyncFifoStepOut.ofQ
      (stepSyncFifoCore (.const 1#1) (.const fifoWe) (.const stagedRe)
        (.const (SyncFifoState.toQ st))).interp
    SyncFifoHwInv out.next ∧ syncFifoOccupancy out.next = 0 := by
  dsimp only [stepSyncFifoCore, SyncFifoStepOut.ofQ, SyncFifoState.ofQ,
    SyncFifoStepOut.qtype, SyncFifoState.qtype, QExpr.bfalse, QExpr.btrue,
    SyncFifoHwInv, syncFifoOccupancy, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
  decide

/-- **`SyncFifo` Inductive `HwInv` & Occupancy Preservation:**
Directly on live `Mailbox.stepSyncFifoCore`:
1. `SyncFifoHwInv` (`level ≤ 1024 ∧ produce ≡ consume + level (mod 1024)`) is preserved for ALL
   `(fifoRst, fifoWe, stagedRe)`.
2. Total occupancy `level + readable ≤ 1025` is preserved, and when `fifoRst = 0#1` obeys exact
   conservation `occ' + (if stagedRe = 1 ∧ readable = 1 then 1 else 0) = occ + doWr`. -/
theorem syncFifo_hwInv_preserved (fifoRst fifoWe stagedRe : BitVec 1) (st : SyncFifoState)
    (hInv : SyncFifoHwInv st) :
    let out := SyncFifoStepOut.ofQ
      (stepSyncFifoCore (.const fifoRst) (.const fifoWe) (.const stagedRe)
        (.const (SyncFifoState.toQ st))).interp
    SyncFifoHwInv out.next ∧
    syncFifoOccupancy out.next ≤ 1025 ∧
    (fifoRst = 0#1 →
      syncFifoOccupancy out.next + (if stagedRe = 1#1 ∧ st.readable = 1#1 then 1 else 0) =
        syncFifoOccupancy st + out.doWr.toNat) := by
  rcases st with ⟨rdbl, lvl, prod, cons⟩
  rcases hInv with ⟨hLe, hMod⟩
  dsimp only at hLe hMod
  have hPLt : prod.toNat < 1024 := prod.isLt
  have hCLt : cons.toNat < 1024 := cons.isLt
  rcases bv1_cases fifoRst with rfl | rfl
  · dsimp only [stepSyncFifoCore, SyncFifoStepOut.ofQ, SyncFifoState.toQ, SyncFifoState.ofQ,
      SyncFifoStepOut.qtype, SyncFifoState.qtype, QExpr.bfalse, QExpr.btrue,
      SyncFifoHwInv, syncFifoOccupancy, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp]
    simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    by_cases hLvl0 : lvl = 0#11
    · subst hLvl0
      rcases bv1_cases fifoWe with rfl | rfl <;>
      rcases bv1_cases stagedRe with rfl | rfl <;>
      rcases bv1_cases rdbl with rfl | rfl <;>
      simp only [show (0#11 == 0#11) = true by decide,
        show (0#11 == 1024#11) = false by decide,
        show (0#1 == 0#1) = true by decide, show (1#1 == 0#1) = false by decide,
        show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
        show (0#1 = 1#1) ↔ False by decide,
        show (0#11).toNat = 0 by decide, show (1#11).toNat = 1 by decide,
        show (0#1).toNat = 0 by decide, show (1#1).toNat = 1 by decide,
        true_and, false_and, and_false,
        bv1_ofBool_true, bv1_ofBool_false, bv1_and_zero, bv1_and_one,
        bv1_or_one, bv1_or_zero,
        Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add] at hMod ⊢ <;>
      exact ⟨⟨by omega, by omega⟩, by omega, fun _ => by omega⟩
    · by_cases hLvlF : lvl = 1024#11
      · subst hLvlF
        rcases bv1_cases fifoWe with rfl | rfl <;>
        rcases bv1_cases stagedRe with rfl | rfl <;>
        rcases bv1_cases rdbl with rfl | rfl <;>
        simp only [show (1024#11 == 0#11) = false by decide,
          show (1024#11 == 1024#11) = true by decide,
          show (0#1 == 0#1) = true by decide, show (1#1 == 0#1) = false by decide,
          show (0#1 == 1#1) = false by decide,
          show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
          show (0#1 = 1#1) ↔ False by decide,
          show (1024#11).toNat = 1024 by decide,
          show (0#1).toNat = 0 by decide, show (1#1).toNat = 1 by decide,
          true_and, false_and, and_false,
          bv1_ofBool_true, bv1_ofBool_false, bv1_and_zero, bv1_and_one,
          bv1_or_one, bv1_or_zero,
          Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add,
          BitVec.toNat_sub] at hMod ⊢ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, fun _ => by omega⟩
      · have hPos : 0 < lvl.toNat :=
          Nat.pos_of_ne_zero fun h => hLvl0 (BitVec.eq_of_toNat_eq h)
        have hLt : lvl.toNat < 1024 :=
          Nat.lt_of_le_of_ne hLe fun h => hLvlF (BitVec.eq_of_toNat_eq h)
        have hEq0F : (lvl == 0#11) = false := beq_false_of_ne hLvl0
        have hEqFF : (lvl == 1024#11) = false := beq_false_of_ne hLvlF
        rcases bv1_cases fifoWe with rfl | rfl <;>
        rcases bv1_cases stagedRe with rfl | rfl <;>
        rcases bv1_cases rdbl with rfl | rfl <;>
        simp only [hEq0F, hEqFF,
          show (0#1 == 0#1) = true by decide, show (1#1 == 0#1) = false by decide,
          show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
          show (1#1 == 1#1) = true by decide, show (0#1 == 1#1) = false by decide,
          show (0#1 = 1#1) ↔ False by decide,
          show (0#1).toNat = 0 by decide, show (1#1).toNat = 1 by decide,
          true_and, false_and, and_false,
          bv1_ofBool_true, bv1_ofBool_false, bv1_and_zero, bv1_and_one,
          bv1_or_one, bv1_or_zero,
          Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_add,
          BitVec.toNat_sub] at hMod ⊢ <;>
        exact ⟨⟨by omega, by omega⟩, by omega, fun _ => by omega⟩
  · have hR := syncFifo_reset_establishes_hwInv fifoWe stagedRe ⟨rdbl, lvl, prod, cons⟩
    refine ⟨hR.1, ?_, fun h => absurd h (by decide)⟩
    omega

/-- **Unconditional `SyncFifo` Zero-RDW Theorem from `SyncFifoHwInv`:**
Directly on live `stepSyncFifoCore`, `SyncFifoHwInv st` alone guarantees that whenever
`out.doRd = 1#1 ∧ out.doWr = 1#1`, `st.produce ≠ st.consume` (no simultaneous read/write to the
same SRAM address). -/
theorem syncFifo_hwInv_no_rdw (fifoRst fifoWe stagedRe : BitVec 1) (st : SyncFifoState)
    (hInv : SyncFifoHwInv st) :
    let out := SyncFifoStepOut.ofQ
      (stepSyncFifoCore (.const fifoRst) (.const fifoWe) (.const stagedRe)
        (.const (SyncFifoState.toQ st))).interp
    out.doRd = 1#1 → out.doWr = 1#1 → st.produce ≠ st.consume := by
  rcases st with ⟨rdbl, lvl, prod, cons⟩
  rcases hInv with ⟨hLe, hMod⟩
  dsimp only at hLe hMod
  dsimp only [stepSyncFifoCore, SyncFifoStepOut.ofQ, SyncFifoState.toQ,
    SyncFifoStepOut.qtype, SyncFifoState.qtype,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  intro hRd hWr
  have hNe0 : lvl ≠ 0#11 :=
    (qne_eq_one_iff lvl 0#11).mp ((bv1_and_eq_one_iff _ _).mp hRd).1
  have hNeF : lvl ≠ 1024#11 :=
    (qne_eq_one_iff lvl 1024#11).mp ((bv1_and_eq_one_iff _ _).mp hWr).2
  have hPos : 0 < lvl.toNat := Nat.pos_of_ne_zero fun h => hNe0 (BitVec.eq_of_toNat_eq h)
  have hLt : lvl.toNat < 1024 := Nat.lt_of_le_of_ne hLe fun h => hNeF (BitVec.eq_of_toNat_eq h)
  intro heq
  have hEqNat : prod.toNat = cons.toNat := congrArg BitVec.toNat heq
  have hCLt : cons.toNat < 1024 := cons.isLt
  omega

/-! ## 4. `TicktimerSusres`: Live Lockout Alarm Suppression Spec -/

/-- **Ticktimer Lockout Suppresses Alarm & IRQ:**
Directly on live `ticktimerAlarm` and `ticktimerSusresStepFn`, whenever `lockoutAlarm = 1#1`,
both `ticktimerAlarm` and `out.ticktimerIrq` are `0#1` regardless of `msleepTarget`,
`timerSync.o`, or `enable`. -/
theorem ticktimer_lockout_suppresses_alarm
    (st : TicktimerSusresState.interp) (inp : TicktimerSusresStepIn)
    (hLock : st.2.1.2.1.2.2.2.1 = 1#1) :
    let out := TicktimerSusresOut.ofQ
      ((ticktimerSusresStepFn QType.interp QType.interpFn).interp
        (st, TicktimerSusresStepIn.toQ inp)).2
    (ticktimerAlarm (var := QType.interp) (fn := QType.interpFn)
      (.const st.1.2.1.2.1) (.const st.2.1.2.2.1.2.2.2.2.2.2.1.1) (.const 1#1)).interp = 0#1 ∧
    out.ticktimerIrq = 0#1 := by
  dsimp only [ticktimerSusresStepFn, withTicktimerCdcFns, ticktimerAlarm,
    TicktimerSusresOut.ofQ, TicktimerSusresOut.qtype,
    TicktimerSusresState, TicktimerSusresStateRec.qtype,
    TicktimerSusresAclkState, TicktimerSusresAclkStateRec.qtype,
    TicktimerSusresAonState, TicktimerSusresAonStateRec.qtype,
    TicktimerCsrState, TicktimerCsrStateRec.qtype,
    TicktimerCoreAonState.qtype, TicktimerCdcState.qtype,
    BusSync64State.qtype, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [hLock, show (1#1 == 0#1) = false by decide, bv1_ofBool_false, bv1_zero_and, and_self]

/-- **Ticktimer 64-Bit Target-Update Lockout Activation Spec:**
Directly on live `stepTicktimerCsr` and `stepTicktimerSusresAon` with `rst = 0#1`:
1. Writing `(bankTicktimer, offTtMsleepLo)` sets `msleepTargetRe' = 1#1` and updates the low 32 bits
   of `msleepTarget` to `txn.wdata`.
2. On the next AON step with `msleepTargetRe = 1#1`, `lockoutAlarm'` is set to `1#1` (set-dominant
   over `pong`), suppressing false alarms until the ping→pong handshake completes. -/
theorem ticktimer_msleepLo_write_sets_lockout
    (aclk : TicktimerSusresAclkState.interp) (aon : TicktimerSusresAonState.interp)
    (txn : CsrTxn)
    (hWe : txn.we = 1#1)
    (hAdr : txn.adr = BitVec.ofNat 16 (csrAddrVal bankTicktimer offTtMsleepLo)) :
    let ttCsr' := (stepTicktimerCsr (.const 0#1) (.const aclk.2.1) (.const (CsrTxn.toQ txn))).interp
    let aclk1 : TicktimerSusresAclkState.interp := (aclk.1, ttCsr', aclk.2.2)
    let blindFn := fun (arg : BlindXferStepIn.qtype.interp) =>
      (stepBlindXferCore (.var arg.1) (.var arg.2.1) (.var arg.2.2.1)).interp
    let busFn := fun (arg : BusSync64StepIn.qtype.interp) =>
      (stepBusSync64Core (.var arg.1) (.var arg.2.1) (.var arg.2.2.1)).interp
    let aon' := (stepTicktimerSusresAon blindFn busFn (.const 0#1)
      (.const aclk1) (.const aon)).interp
    ttCsr'.2.2.1 = 1#1 ∧
    ttCsr'.2.1.extractLsb' 0 32 = txn.wdata ∧
    aon'.2.1.2.2.2.1 = 1#1 := by
  rcases txn with ⟨we, re, adr, wdata⟩
  dsimp only at hWe hAdr
  subst hWe; subst hAdr
  dsimp only [stepTicktimerCsr, stepTicktimerSusresAon, qStepSrLatch, CsrTxn.toQ,
    TicktimerSusresAclkState, TicktimerSusresAclkStateRec.qtype,
    TicktimerSusresAonState, TicktimerSusresAonStateRec.qtype,
    TicktimerCsrState, TicktimerCsrStateRec.qtype,
    TicktimerCoreAonState.qtype, TicktimerCdcState.qtype, CsrTxn.qtype,
    QExpr.bfalse, QExpr.btrue,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
    show (BitVec.ofNat 16 (csrAddrVal bankTicktimer offTtMsleepLo) ==
      BitVec.ofNat 16 (csrAddrVal bankTicktimer offTtMsleepLo)) = true by decide,
    bv1_ofBool_true, bv1_one_and, Bool.false_eq_true, ↓reduceIte, true_and]
  refine ⟨?_, trivial⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

/-- **Ticktimer Alarm Exact Condition When Unlocked:**
When `lockoutAlarm = 0#1`, `out.ticktimerIrq = 1#1 ↔ enable = 1#1 ∧ msleepTarget ≤ timerSync.o`. -/
theorem ticktimer_alarm_iff
    (st : TicktimerSusresState.interp) (inp : TicktimerSusresStepIn)
    (hUnlock : st.2.1.2.1.2.2.2.1 = 0#1) :
    let out := TicktimerSusresOut.ofQ
      ((ticktimerSusresStepFn QType.interp QType.interpFn).interp
        (st, TicktimerSusresStepIn.toQ inp)).2
    out.ticktimerIrq = 1#1 ↔
      st.1.2.1.2.2.2.1 = 1#1 ∧
      st.1.2.1.2.1 ≤ st.2.1.2.2.1.2.2.2.2.2.2.1.1 := by
  dsimp only [ticktimerSusresStepFn, withTicktimerCdcFns, ticktimerAlarm,
    TicktimerSusresOut.ofQ, TicktimerSusresOut.qtype,
    TicktimerSusresState, TicktimerSusresStateRec.qtype,
    TicktimerSusresAclkState, TicktimerSusresAclkStateRec.qtype,
    TicktimerSusresAonState, TicktimerSusresAonStateRec.qtype,
    TicktimerCsrState, TicktimerCsrStateRec.qtype,
    TicktimerCoreAonState.qtype, TicktimerCdcState.qtype,
    BusSync64State.qtype, QFns.interp, QEExpr.interp, QExpr.interp,
    QUnop.interp, QBinop.interp, QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [hUnlock, show (0#1 == 0#1) = true by decide, bv1_ofBool_true, bv1_one_and]
  rw [bv1_and_eq_one_iff, bv1_ofBool_eq_one_iff, BitVec.ule_iff_le]
  exact and_comm

/-! ## 5. `CsrBus`: Live `CsrBridge` `HwInv` & `EventMgr` W1C/IRQ Specs -/

/-- Hardware inductive invariant for live `CsrBus.CsrBridgeState` (`21` FF):
1. `axiliteState.isArch` (`≠ .reserved3`),
2. `awReqCnt = (if axiliteState = .writeRsp then 1#8 else 0#8)`,
3. `arReqCnt = (if axiliteState = .readRsp then 1#8 else 0#8)`,
4. `axiliteState = .writeRsp → awSel = 1#1`,
5. `axiliteState = .readRsp → arSel = 1#1`. -/
def CsrBridgeHwInv (st : CsrBridgeState) : Prop :=
  st.axiliteState.isArch ∧
  st.awReqCnt = (if st.axiliteState = .writeRsp then 1#8 else 0#8) ∧
  st.arReqCnt = (if st.axiliteState = .readRsp  then 1#8 else 0#8) ∧
  (st.axiliteState = .writeRsp → st.awSel = 1#1) ∧
  (st.axiliteState = .readRsp  → st.arSel = 1#1)

/-- `rst = 1#1` establishes `CsrBridgeHwInv` on live `csrBridgeFn`. -/
theorem csrBridge_reset_establishes_hwInv
    (st : CsrBridgeState) (bus : CsrBusCore) (datR : BitVec 32) :
    let out := CsrBridgeStepOut.ofQ
      ((csrBridgeFn QType.interp QType.interpFn).interp
        (CsrBridgeStepIn.toQ { rst := 1#1, st := st, bus := bus, datR := datR }))
    CsrBridgeHwInv out.next := by
  dsimp only [csrBridgeFn, stepCsrBridgeCore, CsrBridgeStepIn.toQ, CsrBridgeStepOut.ofQ,
    CsrBridgeState.ofQ, CsrBridgeFsm.toQ, CsrBridgeFsm.ofQ, CsrBridgeHwInv, CsrBridgeFsm.isArch,
    CsrBridgeStepIn.qtype, CsrBridgeStepOut.qtype, CsrBridgeState.qtype, CsrBridgeFsm.qtype,
    CsrBusCore.qtype, CsrTxn.qtype, CsrAxilRsp.qtype, QExpr.bfalse, QExpr.btrue,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
  simp

/-- **`CsrBridge` Inductive `HwInv` Preservation:**
Directly on live `CsrBus.csrBridgeFn`, `CsrBridgeHwInv` is unconditionally preserved for ALL
`(rst, bus, datR)`! -/
theorem csrBridge_hwInv_preserved
    (rst : BitVec 1) (st : CsrBridgeState) (bus : CsrBusCore) (datR : BitVec 32)
    (hInv : CsrBridgeHwInv st) :
    let out := CsrBridgeStepOut.ofQ
      ((csrBridgeFn QType.interp QType.interpFn).interp
        (CsrBridgeStepIn.toQ { rst := rst, st := st, bus := bus, datR := datR }))
    CsrBridgeHwInv out.next := by
  rcases bv1_cases rst with rfl | rfl
  · rcases st with ⟨axSt, lastRd, awSel, arSel, awCnt, arCnt⟩
    rcases bus with ⟨awV, wV, bR, arV, rR, awA, arA, wStrb, wData⟩
    rcases hInv with ⟨hArch, hAwC, hArC, hAwS, hArS⟩
    dsimp only [CsrBridgeFsm.isArch] at hArch
    cases axSt with
    | reserved3 => exact False.elim hArch
    | idle =>
      simp only [reduceCtorEq, ↓reduceIte] at hAwC hArC
      subst hAwC; subst hArC
      dsimp only [csrBridgeFn, stepCsrBridgeCore, CsrBridgeStepIn.toQ, CsrBridgeStepOut.ofQ,
        CsrBridgeState.toQ, CsrBridgeState.ofQ, CsrBridgeFsm.toQ, CsrBridgeFsm.ofQ,
        CsrBusCore.toQ, CsrBridgeHwInv, CsrBridgeFsm.isArch,
        CsrBridgeStepIn.qtype, CsrBridgeStepOut.qtype, CsrBridgeState.qtype, CsrBridgeFsm.qtype,
        CsrBusCore.qtype, CsrTxn.qtype, CsrAxilRsp.qtype, QExpr.bfalse, QExpr.btrue,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      generalize BitVec.ofBool (BitVec.extractLsb' 16 14 awA == csrBaseTag) = awHit
      generalize BitVec.ofBool (BitVec.extractLsb' 16 14 arA == csrBaseTag) = arHit
      simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
        show (0#8 == 0#8) = true by decide, show (0#8 == 255#8) = false by decide,
        show (0#2 == 1#2) = false by decide, show (0#2 == 2#2) = false by decide,
        bv1_ofBool_true, bv1_ofBool_false, bv1_zero_and, bv1_and_zero,
        bv1_zero_or, Bool.false_eq_true, ↓reduceIte]
      rcases bv1_cases awHit with rfl | rfl <;>
      rcases bv1_cases arHit with rfl | rfl <;>
      rcases bv1_cases lastRd with rfl | rfl <;>
      rcases bv1_cases awV with rfl | rfl <;>
      rcases bv1_cases wV with rfl | rfl <;>
      rcases bv1_cases arV with rfl | rfl <;>
      simp
    | readRsp =>
      simp only [reduceCtorEq, ↓reduceIte] at hAwC hArC
      have hArS1 : arSel = 1#1 := hArS rfl
      subst hAwC; subst hArC; subst hArS1
      dsimp only [csrBridgeFn, stepCsrBridgeCore, CsrBridgeStepIn.toQ, CsrBridgeStepOut.ofQ,
        CsrBridgeState.toQ, CsrBridgeState.ofQ, CsrBridgeFsm.toQ, CsrBridgeFsm.ofQ,
        CsrBusCore.toQ, CsrBridgeHwInv, CsrBridgeFsm.isArch,
        CsrBridgeStepIn.qtype, CsrBridgeStepOut.qtype, CsrBridgeState.qtype, CsrBridgeFsm.qtype,
        CsrBusCore.qtype, CsrTxn.qtype, CsrAxilRsp.qtype, QExpr.bfalse, QExpr.btrue,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      rcases bv1_cases rR with rfl | rfl <;> simp [bv1_and_one]
    | writeRsp =>
      simp only [reduceCtorEq, ↓reduceIte] at hAwC hArC
      have hAwS1 : awSel = 1#1 := hAwS rfl
      subst hAwC; subst hArC; subst hAwS1
      dsimp only [csrBridgeFn, stepCsrBridgeCore, CsrBridgeStepIn.toQ, CsrBridgeStepOut.ofQ,
        CsrBridgeState.toQ, CsrBridgeState.ofQ, CsrBridgeFsm.toQ, CsrBridgeFsm.ofQ,
        CsrBusCore.toQ, CsrBridgeHwInv, CsrBridgeFsm.isArch,
        CsrBridgeStepIn.qtype, CsrBridgeStepOut.qtype, CsrBridgeState.qtype, CsrBridgeFsm.qtype,
        CsrBusCore.qtype, CsrTxn.qtype, CsrAxilRsp.qtype, QExpr.bfalse, QExpr.btrue,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
        QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
        QType.default, QType.defaultStruct, QType.interp]
      rcases bv1_cases bR with rfl | rfl <;> simp [bv1_and_one]
  · exact csrBridge_reset_establishes_hwInv st bus datR

/-- **`CsrBridge` AW/AR Mutual Exclusion & `OKAY` Response Spec:**
Directly on live `CsrBus.csrBridgeFn`, `awReady` and `arReady` are never asserted simultaneously,
and both `bResp` and `rResp` are always `0#2` (`OKAY`). -/
theorem csrBridge_aw_ar_mutex
    (rst : BitVec 1) (st : CsrBridgeState) (bus : CsrBusCore) (datR : BitVec 32) :
    let out := CsrBridgeStepOut.ofQ
      ((csrBridgeFn QType.interp QType.interpFn).interp
        (CsrBridgeStepIn.toQ { rst := rst, st := st, bus := bus, datR := datR }))
    ¬(out.rsp.awReady = 1#1 ∧ out.rsp.arReady = 1#1) ∧
    out.rsp.bResp = 0#2 ∧
    out.rsp.rResp = 0#2 := by
  rcases st with ⟨axSt, lastRd, awSel, arSel, awCnt, arCnt⟩
  rcases bus with ⟨awV, wV, bR, arV, rR, awA, arA, wStrb, wData⟩
  dsimp only [csrBridgeFn, stepCsrBridgeCore, CsrBridgeStepIn.toQ, CsrBridgeStepOut.ofQ,
    CsrBridgeState.toQ, CsrBridgeFsm.toQ, CsrBusCore.toQ, CsrAxilRsp.ofQ,
    CsrBridgeStepIn.qtype, CsrBridgeStepOut.qtype, CsrBridgeState.qtype, CsrBridgeFsm.qtype,
    CsrBusCore.qtype, CsrTxn.qtype, CsrAxilRsp.qtype, QExpr.bfalse, QExpr.btrue,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  refine ⟨?_, rfl, rfl⟩
  intro ⟨hAw, hAr⟩
  have hDw := ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hAw).2).1
  have hNotDw := ((bv1_and_eq_one_iff _ _).mp ((bv1_and_eq_one_iff _ _).mp hAr).2).1
  have hDw0 := (bv1_not_eq_one_iff _).mp hNotDw
  exact absurd (hDw0.symm.trans hDw) (by decide)

/-- **`EventMgr` Interrupt Output Spec:**
Directly on live `CsrBus.eventMgrIrqOut`, `irqOut = 1#1 ↔ (aon.pending &&& csr.enable) ≠ 0#w`. -/
theorem eventMgr_irqOut_iff (w : Nat)
    (csr : (EventMgrCsrState w).interp) (aon : (EventFlexState w).interp) :
    (eventMgrIrqOut (var := QType.interp) (fn := QType.interpFn)
      (.const csr) (.const aon)).interp = 1#1 ↔
      (aon.1 &&& csr.2.2.2.2.1) ≠ 0#w := by
  dsimp only [eventMgrIrqOut, eventIrqOut, EventMgrCsrState, EventFlexState,
    QExpr.interp, QBinop.interp, QUnop.interp, QPath.get,
    QType.structGetAt, QType.interp]
  exact qne_eq_one_iff (aon.1 &&& csr.2.2.2.2.1) 0#w

/-- **`EventMgr` W1C Pending-Clear & Trigger-Sample Spec:**
Directly on live `CsrBus.stepEventMgrAon` with `rst = 0#1`:
1. `triggerD' = rawIrqs &&& ~~~zeroMask`.
2. Let `clrMask = if csr.pendingWr.re = 1 then csr.pendingWr.storage else 0#w`,
   `softSet = if csr.soft.re = 1 then csr.soft.storage else 0#w`, and `hwSet` be the edge/level
   trigger vector. Then `pending' = (hwSet ||| softSet) ||| (aon.pending &&& ~~~clrMask)`.
3. In particular, when `hwSet = 0#w ∧ softSet = 0#w` (no new HW/SW trigger), writing `clrMask`
   clears exactly those pending bits (`pending' = aon.pending &&& ~~~clrMask`). -/
theorem eventMgr_w1c_clear_spec (w : Nat)
    (zeroMask : BitVec w) (csr : (EventMgrCsrState w).interp)
    (aon : (EventFlexState w).interp) (rawIrqs : BitVec w) :
    let aon' := (stepEventMgrAon (w := w) (.const 0#1) (.const zeroMask)
      (.const csr) (.const aon) (.const rawIrqs)).interp
    let effIrqs := rawIrqs &&& ~~~zeroMask
    let softSet := if csr.1.2.1 != 0#1 then csr.1.1 else 0#w
    let clrMask := if csr.2.2.2.1.2.1 != 0#1 then csr.2.2.2.1.1 else 0#w
    let rise := (csr.2.2.1 &&& effIrqs) &&& ~~~aon.2.1
    let fall := (~~~csr.2.2.1 &&& ~~~effIrqs) &&& aon.2.1
    let hwSet := (csr.2.1 &&& (rise ||| fall)) ||| (~~~csr.2.1 &&& effIrqs)
    aon'.2.1 = effIrqs ∧
    aon'.1 = (hwSet ||| softSet) ||| (aon.1 &&& ~~~clrMask) ∧
    (hwSet = 0#w → softSet = 0#w → aon'.1 = aon.1 &&& ~~~clrMask) := by
  dsimp only [EventMgrCsrState, EventFlexState, CsrPulseReg, QType.interp] at csr aon
  rcases csr with ⟨⟨sS, sR, ⟨⟩⟩, eT, pol, ⟨pS, pR, ⟨⟩⟩, en, ⟨⟩⟩
  rcases aon with ⟨pend, trigD, ⟨⟩⟩
  dsimp only [stepEventMgrAon, stepEventFlex, EventMgrCsrState, EventFlexState, CsrPulseReg,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QType.interp]
  simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, rfl, fun hHw hSoft => ?_⟩
  rcases bv1_cases sR with rfl | rfl
  · simp [hHw]
  · simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte] at hSoft ⊢
    simp [hHw, hSoft]

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs

end
