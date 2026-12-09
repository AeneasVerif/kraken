/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x Clean V2 Closed-Loop CSR Subsystem
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys`, `4,424` FF)

Closed-loop composition of all `4,424` FFs (`3,062 aclk↑` + `1,362 always_on↑`, `0` padding bits)
across the refactored 1:1 V2 `Soc/*` peripheral modules:

| Subsystem | Module | `aclk↑` | `always_on↑` | Total FF |
| --- | --- | ---: | ---: | ---: |
| Shared AXI4-Lite → CSR Bridge | `CsrBus` | 21 | 0 | 21 |
| `irqarray0..19` + `interface3..22` | `IrqArray` | 1,960 | 640 | 2,600 |
| `mailbox` + `mb_client` + `interface23..24` | `Mailbox` | 250 | 0 | 250 |
| `ticktimer` + `susres` + `multiregimpl0..15` + `interface26..27` | `TicktimerSusres` | 238 | 688 |
926 |
| `cramsoc_timer` + `interface28` | `Timers` | 168 | 0 | 168 |
| `d11ctime` + `interface2` | `Timers` | 64 | 33 | 97 |
| `coreuser` + `interface0` | `CoreUser` | 219 | 0 | 219 |
| `idleSleep` (`active_timeout` + `noIrqPending`) | `SysCtrl` | 12 | 1 | 13 |
| `resetStatus` + `interface25` | `SysCtrl` | 64 | 0 | 64 |
| `debugResetSync` | `SysCtrl` | 2 | 0 | 2 |
| `csr_wtest` + `interface1` | `SysCtrl` | 64 | 0 | 64 |
| **Total** | | **3,062** | **1,362** | **4,424** |

- Single `CsrBridge` generates `CsrTxn`, distributed to all peripherals;
- All `29` co-owned `readBank` registers (`20 × 16b` + `9 × 32b`) are OR-reduced back into
  `CsrBridge.datR`;
- Clean dual-clock domain gating (`tickAclk`, `tickAon`) + explicit top-level `rst : .bool`;
- Strictly RTL + `.Wf` (`<= std3`, O(1) via `QFnsRel.bindClosed`, `0` warnings, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`) -/

public section

-- Dual-clock tick enables for the CSR subsystem (`aclk↑` & `always_on↑`).
quartz_struct! CsrSubsysTicks where
  tickAclk : BitVec 1
  tickAon  : BitVec 1

-- Bus-activity monitors entering `idleSleep`.
quartz_struct! CsrIdleMonIn where
  wfiActive : BitVec 1
  ibusR     : AxiBurstRdMon
  dbusR     : AxiBurstRdMon
  dbusW     : AxiWrMon
  pbusR     : AxiLiteRdMon
  pbusW     : AxiWrMon

-- Complete input bundle for the closed-loop `4,424`-FF CSR subsystem.
quartz_struct! CsrSubsysIn where
  ticks         : CsrSubsysTicks
  rst           : BitVec 1
  csrBus        : CsrBusCore
  irqBanks      : QVec (BitVec 16) 20
  mboxSide      : MailboxSideIn
  coreUserSide  : CoreUserSideIn
  trimmingReset : BitVec 8
  debugResetOut : BitVec 1
  idleMon       : CsrIdleMonIn

-- Complete output bundle for the closed-loop `4,424`-FF CSR subsystem (`81` connected boundary
-- bits).
quartz_struct! CsrSubsysOut where
  csrRsp            : CsrAxilRsp
  extIrq23_0        : BitVec 24
  extIrq30          : BitVec 1
  vexReset          : BitVec 1
  coreuserVex       : BitVec 8
  vexMm             : BitVec 1
  sleepReq          : BitVec 1
  mboxWReady        : BitVec 1
  mboxRValid        : BitVec 1
  mboxRDone         : BitVec 1
  mboxRAbort        : BitVec 1
  coreuserProtectCe : BitVec 1

end

@[expose] public section

/-! ## 2. Self-Contained Modular `QFns` Composition (`bindQFns`, `QFnsRel.bindClosed`) -/

/-- Splice a child `QFns` telescope as a local `letFn` without unfolding its body. -/
def bindQFns {var : QType → Type} {fn : QType → QType → Type} {fa fb a b : QType}
    (sub : QFns var fn fa fb) (cont : fn fa fb → QFns var fn a b) : QFns var fn a b :=
  match sub with
  | .letFn fnH argH body rest => .letFn fnH argH body (fun f => bindQFns (rest f) cont)
  | .retFn fnH argH body      => .letFn fnH argH body cont

theorem QFnsRel.bindWeak {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γs Γf : QFnCtx fn1 fn2} {fa fb a b : QType}
    {s1 : QFns var1 fn1 fa fb} {s2 : QFns var2 fn2 fa fb}
    (hs : QFnsRel Γs s1 s2)
    (hsub : ∀ p, p ∈ Γs → p ∈ Γf)
    {c1 : fn1 fa fb → QFns var1 fn1 a b} {c2 : fn2 fa fb → QFns var2 fn2 a b}
    (hc : ∀ f1 f2, QFnsRel (⟨(fa, fb), (f1, f2)⟩ :: Γf) (c1 f1) (c2 f2)) :
    QFnsRel Γf (bindQFns s1 c1) (bindQFns s2 c2) := by
  induction hs generalizing Γf with
  | letFn fnH argH hbody _ ih =>
    refine .letFn fnH argH (fun x1 x2 => (hbody x1 x2).mono (fun _ h => h) hsub) ?_
    intro f1 f2
    refine ih f1 f2 (fun p hp => ?_) (fun g1 g2 => ?_)
    · cases hp with
      | head => exact .head _
      | tail _ hp' => exact .tail _ (hsub _ hp')
    · exact (hc g1 g2).mono (fun q hq => by
        cases hq with
        | head => exact .head _
        | tail _ hq' => exact .tail _ (.tail _ hq'))
  | retFn fnH argH hbody =>
    exact .letFn fnH argH (fun x1 x2 => (hbody x1 x2).mono (fun _ h => h) hsub) hc

theorem QFnsRel.bindClosed {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2} {fa fb a b : QType}
    {sub : ∀ var fn, QFns var fn fa fb} (hsub : QFns.Wf sub)
    {c1 : fn1 fa fb → QFns var1 fn1 a b} {c2 : fn2 fa fb → QFns var2 fn2 a b}
    (hc : ∀ f1 f2, QFnsRel (⟨(fa, fb), (f1, f2)⟩ :: Γf) (c1 f1) (c2 f2)) :
    QFnsRel Γf (bindQFns (sub var1 fn1) c1) (bindQFns (sub var2 fn2) c2) :=
  QFnsRel.bindWeak (hsub var1 var2 fn1 fn2) (fun _ h => nomatch h) hc

/-! ## 3. Canonical `4,424`-FF State Type & Exact Flop Accounting -/

/-- Complete closed-loop `4,424`-FF CSR subsystem state (`3,062 aclk↑` + `1,362 always_on↑`). -/
abbrev CsrSubsysState : QType := .struct "CsrSubsysState"
  [ ("bridge",          CsrBridgeState.qtype)
  , ("irqBanks",        .array IrqBankState 20)
  , ("mailbox",         MailboxSubsysState)
  , ("ticktimerSusres", TicktimerSusresState)
  , ("cramsocTimer",    CramsocTimerState.qtype)
  , ("d11cTime",        D11cTimeState.qtype)
  , ("coreUser",        CoreUserState.qtype)
  , ("idleSleep",       IdleSleepState.qtype)
  , ("resetStatus",     ResetStatusState.qtype)
  , ("debugResetSync",  DebugResetSyncState.qtype)
  , ("csrWtest",        CsrWtestState.qtype) ]

/-- Exact `4,424`-FF accounting (`3,062 aclk↑` + `1,362 always_on↑`) and zero padding. -/
theorem csrSubsys_exact_4424 :
    CsrBridgeState.qtype.size = 21 ∧
    (QType.array IrqBankState 20).size = 2600 ∧
    MailboxSubsysState.size = 250 ∧
    TicktimerSusresState.size = 926 ∧
    CramsocTimerState.qtype.size = 168 ∧
    D11cTimeState.qtype.size = 97 ∧
    CoreUserState.qtype.size = 219 ∧
    IdleSleepState.qtype.size = 13 ∧
    ResetStatusState.qtype.size = 64 ∧
    DebugResetSyncState.qtype.size = 2 ∧
    CsrWtestState.qtype.size = 64 ∧
    -- Dual-clock domain totals
    (CsrBridgeState.qtype.size + 20 * IrqBankAclkState.size + MailboxSubsysState.size +
     TicktimerSusresAclkState.size + CramsocTimerState.qtype.size +
     (D11cTimeCsrState.qtype.size + 32) + CoreUserState.qtype.size +
     ActiveTimeoutState.qtype.size + ResetStatusState.qtype.size +
     DebugResetSyncState.qtype.size + CsrWtestState.qtype.size) = 3062 ∧
    (20 * (EventFlexState 16).size + TicktimerSusresAonState.size +
     D11cTimeAonState.qtype.size + 1) = 1362 ∧
    CsrSubsysState.size = 4424 ∧
    CsrSubsysState.wf = true ∧
    CsrSubsysState.hasNoPadding = true := by
  decide

/-! ## 4. Table-Driven 20-Bank IRQ Cluster (`irqClusterFn`, `2,600` FF) -/

/-- Input bundle for `irqClusterFn`. -/
abbrev IrqClusterIn : QType := .struct "IrqClusterIn"
  [ ("ticks",    CsrSubsysTicks.qtype)
  , ("rst",      .bool)
  , ("txn",      CsrTxn.qtype)
  , ("irqBanks", .array (.bits 16) 20)
  , ("state",    .array IrqBankState 20) ]

/-- Output bundle for `irqClusterFn` (`next` gated banks + `irq20` bitmask + `datR16` OR-reduction).
-/
abbrev IrqClusterOut : QType := .struct "IrqClusterOut"
  [ ("state",  .array IrqBankState 20)
  , ("irq20",  .bits 20)
  , ("datR16", .bits 16) ]

/-- Combinational OR-reduction of all `20` registered `16`-bit `irqarray` readback banks. -/
def orIrqReadBanks {var fn} (banks : QExpr var fn (.array IrqBankState 20)) :
    Nat → QExpr var fn (.bits 16)
  | 0 => (quartz| 0#16)
  | k + 1 =>
    let idx : QExpr var fn (.bits 5) := .const (BitVec.ofNat 5 k)
    (quartz| (($banks)[$idx]).aclk.readBank.datR ||| $(orIrqReadBanks banks k))

private theorem orIrqReadBanks_rel
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {b1 : QExpr var1 fn1 (.array IrqBankState 20)}
    {b2 : QExpr var2 fn2 (.array IrqBankState 20)}
    (hb : QExprRel Γv Γf b1 b2) :
    ∀ n, QExprRel Γv Γf (orIrqReadBanks b1 n) (orIrqReadBanks b2 n)
  | 0 => .const _
  | k + 1 => by
    dsimp only [orIrqReadBanks]
    exact .binop _
      (by repeat' first | exact hb | apply QExprRel.unop | apply QExprRel.binop
                        | apply QExprRel.get | apply QExprRel.const)
      (orIrqReadBanks_rel hb k)

/-- Step and dual-clock-gate one `irqarray` bank `entry` via the shared `irqBankFn` kernel,
returning the updated `20`-bank array and this bank's `irqOut` bit. -/
def stepOneIrqBankInArr {var fn}
    (irqBankFn : fn (.pair IrqBankState IrqBankStepIn.qtype) (.pair IrqBankState IrqBankOut.qtype))
    (entry : IrqArrayEntry)
    (tkAclk tkAon rst : QExpr var fn .bool)
    (txn : QExpr var fn CsrTxn.qtype)
    (rawIrqs : QExpr var fn (.bits 16))
    (arr : QExpr var fn (.array IrqBankState 20)) :
    QEExpr var fn (.pair (.array IrqBankState 20) .bool) :=
  (quartz|
    let tkAclk := $tkAclk; let tkAon := $tkAon; let rst := $rst
    let txn := $txn; let rawIrqs := $rawIrqs; let arr := $arr
    let cur := arr[$(entry.idx)#5]
    let stepIn : IrqBankStepIn.qtype := {
      rst := rst, bankId := $(entry.bankId)#6, zeroMask := $(entry.zeroMask.toNat)#16,
      txn := txn, rawIrqs := rawIrqs
    }
    let argPair := (cur, stepIn)
    let res := irqBankFn(argPair)
    let nxt : IrqBankState := {
      aclk := $qClockGate(tkAclk, cur.aclk, (res.1).aclk),
      aon  := $qClockGate(tkAon,  cur.aon,  (res.1).aon)
    }
    let arr' := arr[$(entry.idx)#5 := nxt]
    (arr', (res.2).irqOut))

/-- Step 4 consecutive `irqarray` banks via `stepOneIrqBankInArr`, returning `(arr', irq4)`. -/
def stepIrqBankGroup4 {var fn}
    (irqBankFn : fn (.pair IrqBankState IrqBankStepIn.qtype) (.pair IrqBankState IrqBankOut.qtype))
    (e0 e1 e2 e3 : IrqArrayEntry)
    (tkAclk tkAon rst : QExpr var fn .bool)
    (txn : QExpr var fn CsrTxn.qtype)
    (q0 q1 q2 q3 : QExpr var fn (.bits 16))
    (arr : QExpr var fn (.array IrqBankState 20)) :
    QEExpr var fn (.pair (.array IrqBankState 20) (.bits 4)) :=
  (quartz|
    let tkAclk := $tkAclk; let tkAon := $tkAon; let rst := $rst; let txn := $txn
    let q0 := $q0; let q1 := $q1; let q2 := $q2; let q3 := $q3; let arr := $arr
    let (a0,
      i0) :=
        $(stepOneIrqBankInArr irqBankFn e0 (quartz| tkAclk) (quartz| tkAon) (quartz| rst) (quartz|
          txn) (quartz| q0) (quartz| arr))
    let (a1,
      i1) :=
        $(stepOneIrqBankInArr irqBankFn e1 (quartz| tkAclk) (quartz| tkAon) (quartz| rst) (quartz|
          txn) (quartz| q1) (quartz| a0))
    let (a2,
      i2) :=
        $(stepOneIrqBankInArr irqBankFn e2 (quartz| tkAclk) (quartz| tkAon) (quartz| rst) (quartz|
          txn) (quartz| q2) (quartz| a1))
    let (a3,
      i3) :=
        $(stepOneIrqBankInArr irqBankFn e3 (quartz| tkAclk) (quartz| tkAon) (quartz| rst) (quartz|
          txn) (quartz| q3) (quartz| a2))
    (a3, i3 ++ i2 ++ i1 ++ i0))

/-- Clock-gated `irqarray0..19` + `interface3..22` cluster (`2,600` FF) implementing the exact
`cram_axi` `irq_remap0..19` bit crossbar, driven by `IrqMap.irqArrayTable` and sharing a single
bound `IrqArray.irqBankStepFn` kernel. -/
def irqClusterFn (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn IrqClusterIn IrqClusterOut :=
  bindQFns (irqBankStepFn var fn) fun irqBankFn =>
    (quartz|
      fn step_irq_cluster (inp : IrqClusterIn) : IrqClusterOut :=
        let tkAclk := inp.ticks.tickAclk
        let tkAon  := inp.ticks.tickAon
        let rst    := inp.rst
        let txn    := inp.txn
        let bs     := inp.irqBanks
        let b0  := bs[0#5];  let b1  := bs[1#5];  let b2  := bs[2#5];  let b3  := bs[3#5]
        let b4  := bs[4#5];  let b5  := bs[5#5];  let b6  := bs[6#5];  let b7  := bs[7#5]
        let b8  := bs[8#5];  let b9  := bs[9#5];  let b10 := bs[10#5]; let b11 := bs[11#5]
        let b12 := bs[12#5]; let b13 := bs[13#5]; let b14 := bs[14#5]; let b15 := bs[15#5]
        let b16 := bs[16#5]; let b17 := bs[17#5]; let b18 := bs[18#5]; let b19 := bs[19#5]
        -- Exact `cram_axi` `irq_remap0..19` bit crossbar
        let raw0  := b0[15:8] ++ b10[6:3] ++ b0[3:1] ++ b2[1]
        let raw1  := b1[15:1] ++ b10[1]
        let raw4  := b4[15:8] ++ b3[7:0]
        let raw11 := b11[15:2] ++ b8[5:4]
        let raw14 := b14[15:9] ++ b3[0] ++ b5[15:8]
        let raw16 := b7[3:0] ++ b6[11:4] ++ b16[3] ++ b8[5:4] ++ b8[8]
        let raw17 := b17[15:12] ++ b10[2] ++ b10[0] ++ b8[9] ++ b2[0] ++ b10[6:3] ++ b7[7:4]
        let raw18 := b8[8] ++ b10[0] ++ b12[14:12] ++ b12[10:8] ++ b7[11:8] ++ b10[6:3]
        let raw19 := b19[15:12] ++ b8[3:0] ++ b10[6:3] ++ b2[5:2]
        let st := inp.state
        let datR16 := $(orIrqReadBanks (quartz| st) 20)
        let (st1,
          g0) :=
            $(stepIrqBankGroup4 irqBankFn (irqArrayTable[0])  (irqArrayTable[1])  (irqArrayTable[2])
              (irqArrayTable[3])  (quartz| tkAclk) (quartz| tkAon) (quartz| rst) (quartz| txn)
                (quartz| raw0)  (quartz| raw1)  (quartz| b2)    (quartz| b3)    (quartz| st))
        let (st2,
          g1) :=
            $(stepIrqBankGroup4 irqBankFn (irqArrayTable[4])  (irqArrayTable[5])  (irqArrayTable[6])
              (irqArrayTable[7])  (quartz| tkAclk) (quartz| tkAon) (quartz| rst) (quartz| txn)
                (quartz| raw4)  (quartz| b5)    (quartz| b6)    (quartz| b7)    (quartz| st1))
        let (st3,
          g2) :=
            $(stepIrqBankGroup4 irqBankFn (irqArrayTable[8])  (irqArrayTable[9])
              (irqArrayTable[10]) (irqArrayTable[11]) (quartz| tkAclk) (quartz| tkAon) (quartz| rst)
                (quartz| txn) (quartz| b8)    (quartz| b9)    (quartz| b10)   (quartz| raw11)
                  (quartz| st2))
        let (st4,
          g3) :=
            $(stepIrqBankGroup4 irqBankFn (irqArrayTable[12]) (irqArrayTable[13])
              (irqArrayTable[14]) (irqArrayTable[15]) (quartz| tkAclk) (quartz| tkAon) (quartz| rst)
                (quartz| txn) (quartz| b12)   (quartz| b13)   (quartz| raw14) (quartz| b15)
                  (quartz| st3))
        let (st5,
          g4) :=
            $(stepIrqBankGroup4 irqBankFn (irqArrayTable[16]) (irqArrayTable[17])
              (irqArrayTable[18]) (irqArrayTable[19]) (quartz| tkAclk) (quartz| tkAon) (quartz| rst)
                (quartz| txn) (quartz| raw16) (quartz| raw17) (quartz| raw18) (quartz| raw19)
                  (quartz| st4))
        let irq20 := g4 ++ g3 ++ g2 ++ g1 ++ g0
        { state := st5, irq20 := irq20, datR16 := datR16 : IrqClusterOut })

/-! ## 5. Closed-Loop `4,424`-FF Dual-Clock CSR Subsystem (`qCsrSubsys`) -/

/-- Closed-loop `4,424`-FF dual-clock (`aclk↑` `3,062` FF + `always_on↑` `1,362` FF) CSR
subsystem composing all clean V2 `Soc/*` peripherals with O(1) modular `QFns` binding. -/
def qCsrSubsys : QSeqModule CsrSubsysIn.qtype CsrSubsysState CsrSubsysOut.qtype :=
  mkSeq "csr_subsys" fun {var fn} =>
    bindQFns (csrBridgeFn var fn) fun bridgeFn =>
    bindQFns (irqClusterFn var fn) fun irqClustFn =>
    bindQFns (mailboxSubsysFn var fn) fun mboxFn =>
    bindQFns (ticktimerSusresStepFn var fn) fun ttSrFn =>
    bindQFns (qCramsocTimer.step var fn) fun timerFn =>
    bindQFns (qD11cTime.step var fn) fun d11Fn =>
    bindQFns (qCoreUser.step var fn) fun coreUserFn =>
    bindQFns (qIdleSleep.step var fn) fun idleSleepFn =>
    bindQFns (qResetStatus.step var fn) fun rstStatFn =>
    bindQFns (qDebugResetSync.step var fn) fun dbgRstFn =>
    bindQFns (qCsrWtest.step var fn) fun wtestFn =>
    (quartz|
      fn step_csr_subsys (arg : .pair CsrSubsysState CsrSubsysIn.qtype) :
          .pair CsrSubsysState CsrSubsysOut.qtype :=
        let (st, inp) := arg
        let tkAclk := inp.ticks.tickAclk
        let tkAon  := inp.ticks.tickAon
        let rst    := inp.rst

        -- Phase 1: OR-reduce all 29 registered readback banks (Moore outputs of current state)
        let irqOr16 := $(orIrqReadBanks (quartz| st.irqBanks) 20)
        let csrDatR := (0#16 ++ irqOr16) |||
                       st.coreUser.readBank |||
                       st.csrWtest.readBank |||
                       st.d11cTime.readBank |||
                       st.mailbox.mailbox.readBank.datR |||
                       st.mailbox.mbClient.readBank.datR |||
                       st.resetStatus.readBank |||
                       st.ticktimerSusres.aclk.readBank26.datR |||
                       st.ticktimerSusres.aclk.readBank27.datR |||
                       st.cramsocTimer.readBank

        -- Phase 2: Shared AXI4-Lite → CSR Bridge (`21` FF, `aclk↑`)
        let brOut := bridgeFn({ rst := rst, st := st.bridge, bus := inp.csrBus,
          datR := csrDatR : CsrBridgeStepIn.qtype })
        let txn := brOut.txn

        -- Phase 3: Distribute `CsrTxn` to all peripherals & gate each clock domain cleanly
        let irqOut := irqClustFn({
          ticks := inp.ticks, rst := rst, txn := txn, irqBanks := inp.irqBanks,
            state := st.irqBanks : IrqClusterIn
        })
        let (mboxNext, mboxOut) := mboxFn((st.mailbox, { rst := rst, txn := txn,
          side := inp.mboxSide : MailboxStepIn.qtype }))
        let (ttSrNext, ttSrOut) := ttSrFn((st.ticktimerSusres, { rst := rst,
          txn := txn : TicktimerSusresStepIn.qtype }))
        let (timerNext, timerOut) := timerFn((st.cramsocTimer, { rst := rst,
          txn := txn : CramsocTimerIn.qtype }))
        let (d11Next, _d11Out) := d11Fn((st.d11cTime, { rst := rst, tickAclk := tkAclk,
          tickAon := tkAon, txn := txn : D11cTimeIn.qtype }))
        let (cuNext, cuOut) := coreUserFn((st.coreUser, { rst := rst, txn := txn,
          side := inp.coreUserSide : CoreUserIn.qtype }))
        let (rstStatNext, _rstStatOut) := rstStatFn((st.resetStatus, { rst := rst, txn := txn,
          trimmingReset := inp.trimmingReset : ResetStatusIn.qtype }))
        let (dbgRstNext, _dbgRstOut) := dbgRstFn((st.debugResetSync, { rst := rst,
          resetOut := inp.debugResetOut : DebugResetSyncIn.qtype }))
        let (wtestNext, _wtestOut) := wtestFn((st.csrWtest, { rst := rst,
          txn := txn : CsrWtestIn.qtype }))

        -- Phase 4: Interrupt aggregation & dual-clock `idleSleep` (`12` `aclk↑` + `1` `always_on↑`)
        let extIrq23_0 := mboxOut.mbClientIrq ++ mboxOut.mailboxIrq ++
                          ttSrOut.susresIrq ++ ttSrOut.ticktimerIrq ++ irqOut.irq20
        let im := inp.idleMon
        let (idleNext, sleepReq) := idleSleepFn((st.idleSleep, {
          rst := rst, tickAclk := tkAclk, tickAon := tkAon,
          wfiActive := im.wfiActive, irq30 := timerOut.irq, irq23_0 := extIrq23_0,
          ibusR := im.ibusR, dbusR := im.dbusR, dbusW := im.dbusW, pbusR := im.pbusR,
            pbusW := im.pbusW
          : IdleSleepIn.qtype
        }))

        -- Phase 5: Clock-gated next state (`3,062 aclk↑` + `1,362 always_on↑` = `4,424` FF)
        let ttSrCur := st.ticktimerSusres
        let ttSrGated : TicktimerSusresState := {
          aclk := $qClockGate(tkAclk, ttSrCur.aclk, ttSrNext.aclk),
          aon  := $qClockGate(tkAon,  ttSrCur.aon,  ttSrNext.aon)
        }
        let stNext : CsrSubsysState := {
          bridge          := $qClockGate(tkAclk, st.bridge,         brOut.next),
          irqBanks        := irqOut.state,
          mailbox         := $qClockGate(tkAclk, st.mailbox,        mboxNext),
          ticktimerSusres := ttSrGated,
          cramsocTimer    := $qClockGate(tkAclk, st.cramsocTimer,   timerNext),
          d11cTime        := d11Next,
          coreUser        := $qClockGate(tkAclk, st.coreUser,       cuNext),
          idleSleep       := idleNext,
          resetStatus     := $qClockGate(tkAclk, st.resetStatus,    rstStatNext),
          debugResetSync  := $qClockGate(tkAclk, st.debugResetSync, dbgRstNext),
          csrWtest        := $qClockGate(tkAclk, st.csrWtest,       wtestNext)
        }
        let out : CsrSubsysOut.qtype := {
          csrRsp            := brOut.rsp,
          extIrq23_0        := extIrq23_0,
          extIrq30          := timerOut.irq,
          vexReset          := rst || st.debugResetSync.debugReset,
          coreuserVex       := cuOut.coreuserVex,
          vexMm             := cuOut.vexMm,
          sleepReq          := sleepReq,
          mboxWReady        := mboxOut.wReady,
          mboxRValid        := mboxOut.rValid,
          mboxRDone         := mboxOut.rDone,
          mboxRAbort        := mboxOut.rAbort,
          coreuserProtectCe := st.coreUser.csr.protect
        }
        (stNext, out))

/-! ## 6. O(1) Compositional `.Wf` Proofs (`<= std3`, `0` Axioms) -/

private theorem stepOneIrqBankInArr_rel (entry : IrqArrayEntry)
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {f1 : fn1 (.pair IrqBankState IrqBankStepIn.qtype) (.pair IrqBankState IrqBankOut.qtype)}
    {f2 : fn2 (.pair IrqBankState IrqBankStepIn.qtype) (.pair IrqBankState IrqBankOut.qtype)}
    (hf : ⟨(.pair IrqBankState IrqBankStepIn.qtype, .pair IrqBankState IrqBankOut.qtype), (f1,
      f2)⟩ ∈ Γf)
    {a1 b1 r1 : QExpr var1 fn1 .bool} {a2 b2 r2 : QExpr var2 fn2 .bool}
    {t1 : QExpr var1 fn1 CsrTxn.qtype} {t2 : QExpr var2 fn2 CsrTxn.qtype}
    {q1 : QExpr var1 fn1 (.bits 16)} {q2 : QExpr var2 fn2 (.bits 16)}
    {c1 : QExpr var1 fn1 (.array IrqBankState 20)} {c2 : QExpr var2 fn2 (.array IrqBankState 20)}
    (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) (hr : QExprRel Γv Γf r1 r2)
    (ht : QExprRel Γv Γf t1 t2) (hq : QExprRel Γv Γf q1 q2) (hc : QExprRel Γv Γf c1 c2) :
    QEExprRel Γv Γf (stepOneIrqBankInArr f1 entry a1 b1 r1 t1 q1 c1)
                    (stepOneIrqBankInArr f2 entry a2 b2 r2 t2 q2 c2) := by
  unfold stepOneIrqBankInArr
  refine .letE _ ha fun _ _ =>
    .letE _ (hb.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hr.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (ht.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hq.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h => h)) fun _ _ =>
    .letE _ (hc.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))) (fun _ h =>
      h)) fun _ _ => ?_
  refine .letE _ ?_ fun _ _ => ?_; · quartz_wf
  refine .bind _ ?_ fun _ _ => ?_; · quartz_wf
  refine .letE _ ?_ fun _ _ => ?_; · quartz_wf
  refine .letE _ (.call hf ?_) fun _ _ => ?_; · quartz_wf
  quartz_wf

private theorem stepIrqBankGroup4_rel (e0 e1 e2 e3 : IrqArrayEntry)
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {f1 : fn1 (.pair IrqBankState IrqBankStepIn.qtype) (.pair IrqBankState IrqBankOut.qtype)}
    {f2 : fn2 (.pair IrqBankState IrqBankStepIn.qtype) (.pair IrqBankState IrqBankOut.qtype)}
    (hf : ⟨(.pair IrqBankState IrqBankStepIn.qtype, .pair IrqBankState IrqBankOut.qtype), (f1,
      f2)⟩ ∈ Γf)
    {a1 b1 r1 : QExpr var1 fn1 .bool} {a2 b2 r2 : QExpr var2 fn2 .bool}
    {t1 : QExpr var1 fn1 CsrTxn.qtype} {t2 : QExpr var2 fn2 CsrTxn.qtype}
    {q01 q11 q21 q31 : QExpr var1 fn1 (.bits 16)} {q02 q12 q22 q32 : QExpr var2 fn2 (.bits 16)}
    {c1 : QExpr var1 fn1 (.array IrqBankState 20)} {c2 : QExpr var2 fn2 (.array IrqBankState 20)}
    (ha : QExprRel Γv Γf a1 a2) (hb : QExprRel Γv Γf b1 b2) (hr : QExprRel Γv Γf r1 r2)
    (ht : QExprRel Γv Γf t1 t2)
    (hq0 : QExprRel Γv Γf q01 q02) (hq1 : QExprRel Γv Γf q11 q12)
    (hq2 : QExprRel Γv Γf q21 q22) (hq3 : QExprRel Γv Γf q31 q32)
    (hc : QExprRel Γv Γf c1 c2) :
    QEExprRel Γv Γf (stepIrqBankGroup4 f1 e0 e1 e2 e3 a1 b1 r1 t1 q01 q11 q21 q31 c1)
                    (stepIrqBankGroup4 f2 e0 e1 e2 e3 a2 b2 r2 t2 q02 q12 q22 q32 c2) := by
  unfold stepIrqBankGroup4
  refine .letE _ ha fun _ _ =>
    .letE _ (hb.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hr.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (ht.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hq0.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (hq1.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))) (fun _ h =>
      h)) fun _ _ =>
    .letE _ (hq2.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))) (fun _ h => h)) fun _ _ =>
    .letE _ (hq3.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))) (fun _ h =>
        h)) fun _ _ =>
    .letE _ (hc.mono (fun _ h =>
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))) (fun _ h =>
        h)) fun _ _ =>
    .bind _ (stepOneIrqBankInArr_rel e0 hf ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ =>
    .letE _ ?_ fun _ _ => .letE _ ?_ fun _ _ =>
    .bind _ (stepOneIrqBankInArr_rel e1 hf ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ =>
    .letE _ ?_ fun _ _ => .letE _ ?_ fun _ _ =>
    .bind _ (stepOneIrqBankInArr_rel e2 hf ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ =>
    .letE _ ?_ fun _ _ => .letE _ ?_ fun _ _ =>
    .bind _ (stepOneIrqBankInArr_rel e3 hf ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ => ?_
  all_goals quartz_wf

theorem irqClusterFn_wf : QFns.Wf irqClusterFn := by
  intro _ _ _ _
  dsimp only [irqClusterFn]
  refine QFnsRel.bindClosed irqBankStepFn_wf fun _ _ =>
    .retFn _ _ fun _ _ => ?_
  repeat' first
    | refine .letE _ (by quartz_wf) fun _ _ => ?_
    | refine .letE _ (orIrqReadBanks_rel (by quartz_wf) 20) fun _ _ => ?_
  refine .bind _ (stepIrqBankGroup4_rel _ _ _ _ (.head _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ =>
    .letE _ ?_ fun _ _ => .letE _ ?_ fun _ _ =>
    .bind _ (stepIrqBankGroup4_rel _ _ _ _ (.head _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ =>
    .letE _ ?_ fun _ _ => .letE _ ?_ fun _ _ =>
    .bind _ (stepIrqBankGroup4_rel _ _ _ _ (.head _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ =>
    .letE _ ?_ fun _ _ => .letE _ ?_ fun _ _ =>
    .bind _ (stepIrqBankGroup4_rel _ _ _ _ (.head _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ =>
    .letE _ ?_ fun _ _ => .letE _ ?_ fun _ _ =>
    .bind _ (stepIrqBankGroup4_rel _ _ _ _ (.head _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun _ _ => ?_
  all_goals quartz_wf

theorem qCsrSubsys_wf : qCsrSubsys.Wf := by
  refine ⟨?_, fun _ h => by dsimp only [qCsrSubsys, mkSeq] at h; cases h⟩
  dsimp only [qCsrSubsys, mkSeq]
  intro _ _ _ _
  refine QFnsRel.bindClosed csrBridgeFn_wf fun _ _ =>
    QFnsRel.bindClosed irqClusterFn_wf fun _ _ =>
    QFnsRel.bindClosed mailboxSubsysFn_wf fun _ _ =>
    QFnsRel.bindClosed ticktimerSusresStepFn_wf fun _ _ =>
    QFnsRel.bindClosed qCramsocTimer_wf.1 fun _ _ =>
    QFnsRel.bindClosed qD11cTime_wf.1 fun _ _ =>
    QFnsRel.bindClosed qCoreUser_wf.1 fun _ _ =>
    QFnsRel.bindClosed qIdleSleep_wf.1 fun _ _ =>
    QFnsRel.bindClosed qResetStatus_wf.1 fun _ _ =>
    QFnsRel.bindClosed qDebugResetSync_wf.1 fun _ _ =>
    QFnsRel.bindClosed qCsrWtest_wf.1 fun _ _ =>
    .retFn _ _ fun _ _ => ?_
  refine .letE _ ?_ fun _ _ =>
    .letE _ ?_ fun _ _ =>
    .letE _ ?_ fun _ _ =>
    .letE _ ?_ fun _ _ =>
    .letE _ ?_ fun _ _ =>
    .letE _ (orIrqReadBanks_rel ?_ 20) fun _ _ => ?_
  all_goals quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
