/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.WbToKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.CoreCsrBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.SocStepView
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.CoreMModeRefines
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Bao1xBoot0EndToEnd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreCpuStepView
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x `11,548`-FF Silicon Composition Base (`Bao1xBoot0SiliconRefinesBase`)

Whole-chip `Boot0ChipKrakenRel` / `Boot0QuartzTraceCoupled` coupling, core bridge lemmas,
top-level silicon headlines, and concrete init-state witnesses (`<= std3`), re-exported by
`Bao1xBoot0SiliconRefines`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Mailbox
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.TicktimerSusres
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.AxiFabricSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.CacheSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.PipeArbFetchRegSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

public section

/-! ## 1. Whole-Chip ↔ Kraken Coupling, M1 Init & Drained M0 Pin Witness -/

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- **Whole-Chip `11,548`-FF `Baochip1xState` ↔ `Kraken.RISCV.MmioState 32` Coupling Relation
(`Boot0ChipKrakenRel`):** couples GPRs, partial M2 memory + `Bao1xMmioMemLayout`, architectural PC,
WARL-masked M-mode CSRs (`csrsAgree32`), interrupt quiescence (`NoActiveIrq`), external M0
`p_axi_*` event log (`SocStepView.m0EventsOf`), and whole-chip hardware hygiene invariants. -/
structure Boot0ChipKrakenRel
    (q : Baochip1xState.interp) (busEnv : Bao1xBusEnvState)
    (ext : ExtSocPeriphsState) (st : MmioState 32) : Prop where
  regsEq       : regsAgree32 (qvecGet (cpuRegFile qget(q.vexCore.cpuAclk)).2.2.1) st.mach.data.regs
  memEq        : memAgrees32
                   (applyPendingDbusWrites (cpuDbusAxi qget(q.vexCore.cpuAclk)) busEnv.extMem)
                   st.mach.data.dmem
  memLayout    : Boot0.Bao1xMmioMemLayout st.mach.data.dmem
  pcEq         : st.mach.pc = Boot0.pc64 (CoreBridge.absPc qget(q.vexCore.cpuAclk))
  csrsEq       : csrsAgree32 qget(q.vexCore.cpuAclk.csrTrap.file) st.mach.data.csrs
  noActiveIrq  : NoActiveIrq qget(q.vexCore.cpuAclk.csrTrap)
  m0LogRefines : M0LogRefines (m0EventsOf st.mmioLog) ext.m0Log
  debugIdle    : DebugAclkIdle qget(q.vexCore.debugAclk)
  dbgRstZero   : debugResetSyncOf q = { debugReset := 0#1, resetDebugLogic := 0#1 }
  adaptersInv  : BothAdaptersHwInv q
  csrBridgeInv : CsrBridgeHwInv (csrBridgeOf q)
  rstVecBoot0  : (resetStatusOf q).latchedValue = BOOT0_RESET_PC

/-- On-chip M1 peripheral register state (`CoreUser`, `IrqArray13` including post-`tickAon`
`aon.pending = 0#16`, `CramsocTimer`) configured by `boot0` early init. -/
@[expose] def Boot0M1InitRegisters (q : Baochip1xState.interp) : Prop :=
  let cu := coreUserOf q
  cu.csr.control = 1#2 ∧
  cu.csr.mapLo = boot0CoreUserMapLo ∧
  cu.csr.mapHi = boot0CoreUserMapHi ∧
  cu.csr.userValue = boot0CoreUserUserVal ∧
  cu.cam.lut = boot0CoreUserLut ∧
  cu.cam.users = boot0CoreUserUsers ∧
  cu.cam.fallbackUser = boot0CoreUserFallback ∧
  cu.pipe.enable1 = 1#1 ∧
  cu.pipe.invertPriv1 = 0#1 ∧
  cu.pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0 ∧
  (fdreOf q).1 = 0#1 ∧
  (let b13 := QVec.getD IrqBankState.default (irqBanksOf q) 13
   b13.1.1.2.1 = 0xFFFF#16 ∧ b13.1.1.2.2.1 = 0xFFFF#16 ∧
   b13.1.1.2.2.2.2.1 = 0xFFFF#16 ∧ b13.2.1.1 = 0#16) ∧
  (let tm := cramsocTimerOf q
   tm.csr.load = 0#32 ∧ tm.csr.reload = BOOT0_TIMER0_RELOAD ∧
   tm.csr.en = 1#1 ∧ tm.csr.enable = 0#1)

/-- Pure 32-bit on-chip M1 `qCsrSubsys` readback word (`CsrSubsys.lean:315-325`): OR-reduction
of all 29 on-chip peripheral `readBank` registers (20 `irqBanks` + 9 peripherals). -/
@[expose] def csrSubsysDatR (q : Baochip1xState.interp) : BitVec 32 :=
  let irqOr16 : BitVec 16 := (List.finRange 20).foldl (fun acc (i : Fin 20) =>
    acc ||| qget((qget(q.soc.csrSubsys.irqBanks).getD IrqBankState.default i.val)
      .aclk.readBank.datR)) 0#16
  irqOr16.zeroExtend 32 |||
  qget(q.soc.csrSubsys.coreUser.readBank) ||| qget(q.soc.csrSubsys.csrWtest.readBank) |||
  qget(q.soc.csrSubsys.d11cTime.readBank) |||
  qget(q.soc.csrSubsys.mailbox.mailbox.readBank.datR) |||
  qget(q.soc.csrSubsys.mailbox.mbClient.readBank.datR) |||
  qget(q.soc.csrSubsys.resetStatus.readBank) |||
  qget(q.soc.csrSubsys.ticktimerSusres.aclk.readBank26.datR) |||
  qget(q.soc.csrSubsys.ticktimerSusres.aclk.readBank27.datR) |||
  qget(q.soc.csrSubsys.cramsocTimer.readBank)

/-- Single-cycle lane-aligned RISC-V M0 write predicate: whenever `ExtSocPeriphsState.step e cmd`
commits a write (`wrCommit = true`), its effective `(effAwAddr, effWStrb)` pair satisfies
`ValidRiscvWriteLane` (ruling out mismatched address/strobe lanes across simultaneous and
decoupled `AW`/`W` commits). -/
@[expose] def ValidRiscvM0WriteCmd (e : ExtSocPeriphsState) (cmd : ExtSocPeriphsCmd) : Prop :=
  let awFire := (!e.awPending && e.bValid == 0#1) && (cmd.awValid == 1#1)
  let wFire := (!e.wPending && e.bValid == 0#1) && (cmd.wValid == 1#1)
  ((e.awPending || awFire) && (e.wPending || wFire) && (e.bValid == 0#1)) = true →
    ValidRiscvWriteLane (if e.awPending then e.awAddr else cmd.awAddr)
      (if e.wPending then e.wStrb else cmd.wStrb)

/-- Every committed M0 write during cycles `[0, k)` of a closed Quartz run satisfies
`ValidRiscvWriteLane` (`ValidRiscvM0WriteCmd`), matching VexRiscv's `lsuByteMask` across all
32-bit `SW`, 16-bit `SH`, and 8-bit `SB` MMIO writes in `bao1x-boot0.img`. -/
@[expose] def ValidRiscvM0Writes
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat) : Prop :=
  let effIn := boot0EffIn inputs ramTrace envTrace extTrace
  ∀ t < k, ValidRiscvM0WriteCmd (extTrace t)
    (pAxiCmdOfSiliconOut (projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)))

/-- Every committed M0 write during cycles `[0, k)` of a closed silicon netlist run satisfies
`ValidRiscvWriteLane` (`ValidRiscvM0WriteCmd`). -/
@[expose] def ValidRiscvM0WritesSilicon
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat) : Prop :=
  let effIn := boot0EffIn inputs ramTrace envTrace extTrace
  ∀ t < k, ValidRiscvM0WriteCmd (extTrace t)
    (pAxiCmdOfSiliconOut (siliconOutAt siliconStep a0 effIn t))

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Trace-specific early-init witness coupling an end-state `(qK, busEnd, extEnd)` and drained M0
pin trace `(inps, outs, k)` to an ISA `Boot0.EarlyInitComplete` state `stEnd` (ZERO universal
quantifiers; `regsMatch` is NOT assumed here — Headlines 1–3 derive it directly from
`QuartzBoot0ClosedRun` + `ValidRiscvM0Writes` via `quartzBoot0ClosedRun_regsMatchLatestM0`). -/
structure Boot0EarlyInitPinWitness
    (qK : Baochip1xState.interp) (busEnd : Bao1xBusEnvState)
    (extEnd : ExtSocPeriphsState)
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (k : Nat) (stEnd : MmioState 32) : Prop where
  relEnd       : Boot0ChipKrakenRel qK busEnd extEnd stEnd
  mtvecStartTr : stEnd.mach.data.csrs.mtvec = BOOT0_MTVEC_ADDR
  m1Init       : Boot0M1InitRegisters qK
  earlyInit    : Boot0.EarlyInitComplete stEnd.mach.data.csrs stEnd.mmioLog
  extLog       : EarlyInitM0LogExt stEnd.mmioLog
  pinsBacked   : M0LogBackedByPins inps outs 0 k extEnd.m0Log
  extDrained   : ExtPeriphsDrained extEnd
  noClobber    : M0NoClobberAfterInit extEnd.m0Log

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Trace-specific stutter-and-commit coupling between a live `k`-cycle `QuartzBoot0ClosedRun`
(with `SiliconFunctionalPins`) and a concrete `n`-step `Boot0Steps` ISA execution on the
hardware-backed `extSocPeriphsMmioEnv`. Requires monotone `stepOfCycle`, full `Boot0ChipKrakenRel`
at EVERY cycle `t ≤ k`, and on every committing cycle `t < k` binds `tickToCycle` to `t`,
`extMipFn` to live `extIrqPending`, and every M1 read to an active non-reset (`aclkPos = 1`,
`rst = 0`) in-window (`stepOfCycle c = i`, `c ≤ t`), address-matched `qCsrSubsys` `readRsp`! -/
structure Boot0QuartzTraceCoupled
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (tickToCycle : Nat → Nat) (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (n : Nat) (stTrace : Nat → MmioState 32) : Prop where
  pinsOk           : ∀ t < k, SiliconFunctionalPins (inputs t)
  run              : QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k
  perCycleCoupling : ∃ stepOfCycle : Nat → Nat,
                       let qAt := qBaochip1xSiliconWrap.stateAt q0
                         (boot0EffIn inputs ramTrace envTrace extTrace)
                       stepOfCycle 0 = 0 ∧ stepOfCycle k = n ∧
                       (∀ t < k, stepOfCycle (t + 1) = stepOfCycle t ∨
                         stepOfCycle (t + 1) = stepOfCycle t + 1) ∧
                       (∀ t ≤ k, Boot0ChipKrakenRel (qAt t) (envTrace t) (extTrace t)
                         (stTrace (stepOfCycle t))) ∧
                       (∀ t < k, stepOfCycle (t + 1) = stepOfCycle t + 1 →
                         let i := stepOfCycle t
                         tickToCycle (stTrace i).tick = t ∧
                         extMipFn (stTrace i).tick =
                           qget((qAt t) .vexCore.cpuAclk.csrTrap.file.irqCsrs.extIrqPending) ∧
                         (∀ a v bits, isM1CsrAddr a = true →
                           (stTrace (i + 1)).mmioLog = .read a v bits :: (stTrace i).mmioLog →
                           ∃ c ≤ t, stepOfCycle c = i ∧
                             qget((inputs c) .ticks.aclkPos) = 1#1 ∧
                             qget((inputs c) .func.rst) = 0#1 ∧
                             qget((qAt c) .soc.csrSubsys.bridge.axiliteState) =
                               CsrBridgeFsm.readRsp.toQ ∧
                             qget((qAt c) .soc.csrSubsys.bridge.arSel) = 1#1 ∧
                             qget((qAt c) .soc.adapter1.rd.mRready) = 1#1 ∧
                             wordAlign32 qget((qAt c) .soc.adapter1.rd.mAr.addr) = wordAlign32 a ∧
                             m1Read (stTrace i).tick a bits =
                               extractLaneBits (csrSubsysDatR (qAt c)) a bits))
  pcEntry0         : (stTrace 0).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP0
  mtvecInRom       : Boot0.inBoot0EntryPc (stTrace 0).mach.data.csrs.mtvec = true
  isaSteps         : ∀ i < n,
                       Boot0.Boot0Step (extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read)
                         (stTrace i) (stTrace (i + 1))

section CoupledAccessors
variable {q0 : Baochip1xState.interp} {inputs : Nat → Baochip1xSiliconWrapIn.interp}
  {ramTrace : Nat → ChipRams18} {envTrace : Nat → Bao1xBusEnvState}
  {extTrace : Nat → ExtSocPeriphsState} {k : Nat}
  {tickToCycle : Nat → Nat} {extMipFn : Nat → BitVec 32}
  {m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits}
  {n : Nat} {stTrace : Nat → MmioState 32}

theorem Boot0QuartzTraceCoupled.rel0
    (hC : Boot0QuartzTraceCoupled q0 inputs ramTrace envTrace extTrace k
      tickToCycle extMipFn m1Read n stTrace) :
    Boot0ChipKrakenRel q0 (envTrace 0) (extTrace 0) (stTrace 0) := by
  obtain ⟨f, h0, _, _, hRel, _⟩ := hC.perCycleCoupling
  have h := hRel 0 (Nat.zero_le k); rwa [h0] at h

theorem Boot0QuartzTraceCoupled.relEnd
    (hC : Boot0QuartzTraceCoupled q0 inputs ramTrace envTrace extTrace k
      tickToCycle extMipFn m1Read n stTrace) :
    Boot0ChipKrakenRel
      (qBaochip1xSiliconWrap.stateAt q0 (boot0EffIn inputs ramTrace envTrace extTrace) k)
      (envTrace k) (extTrace k) (stTrace n) := by
  obtain ⟨f, _, hk, _, hRel, _⟩ := hC.perCycleCoupling
  have h := hRel k (Nat.le_refl k); rwa [hk] at h

private theorem Boot0QuartzTraceCoupled.to_boot0Steps
    (hC : Boot0QuartzTraceCoupled q0 inputs ramTrace envTrace extTrace k
      tickToCycle extMipFn m1Read n stTrace) :
    Boot0.Boot0Steps (extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read) n
      (stTrace 0) (stTrace n) := by
  let env := extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read
  have hGo : ∀ m ≤ n, Boot0.Boot0Steps env m (stTrace 0) (stTrace m) := by
    intro m hm
    induction m with
    | zero => exact .refl (cfg := Boot0.bao1xCfg) (stTrace 0)
    | succ j ih =>
      exact MmioByteSteps.trans (ih (by omega))
        (.step (hC.isaSteps j (by omega)) (.refl (cfg := Boot0.bao1xCfg) (stTrace (j + 1))))
  exact hGo n (Nat.le_refl n)

end CoupledAccessors

/-! ## 2. Core Bridge Lemmas (`EarlyInitComplete` → `Boot0QuartzInitState`, Pins, `ExtSoc`) -/

/-- **Bridge Lemma 1 (`earlyInit_to_boot0QuartzInitState`, `<= std3`):**
Combines `Boot0ChipKrakenRel`, `Boot0.EarlyInitComplete`, `mtvec = BOOT0_MTVEC_ADDR`, and
`Boot0M1InitRegisters` via `CoreCsrBridge.csrsAgree32_boot0_irq_enabled_startTrap` to establish
all 5 blocks of `Boot0QuartzInitState qK` (including `IrqArray13` `aon.pending = 0#16`)! -/
private theorem earlyInit_to_boot0QuartzInitState
    {qK : Baochip1xState.interp} {busEnv : Bao1xBusEnvState} {ext : ExtSocPeriphsState}
    {stEnd : MmioState 32}
    (hRel : Boot0ChipKrakenRel qK busEnv ext stEnd)
    (hEarly : Boot0.EarlyInitComplete stEnd.mach.data.csrs stEnd.mmioLog)
    (hMtvec : stEnd.mach.data.csrs.mtvec = BOOT0_MTVEC_ADDR)
    (hM1 : Boot0M1InitRegisters qK) :
    Boot0QuartzInitState qK := by
  have hCsr := csrsAgree32_boot0_irq_enabled_startTrap hRel.csrsEq hMtvec
    hEarly.irqAndSensor.1 hEarly.irqAndSensor.2.1 hEarly.irqAndSensor.2.2.1
  have hPriv : qget(qK.vexCore.cpuAclk.csrTrap.file.privilege) = PrivMode.machine.toQ := by
    have hP := hRel.csrsEq.privM
    have hToQ := congrArg PrivMode.toQ hP
    have hRt : (PrivMode.ofQ qget(qK.vexCore.cpuAclk.csrTrap.file.privilege)).toQ =
        qget(qK.vexCore.cpuAclk.csrTrap.file.privilege) := by
      have : ∀ x : BitVec 2, (PrivMode.ofQ x).toQ = x := fun x => by
        rcases bv2_cases x with rfl | rfl | rfl | rfl <;> rfl
      exact this _
    exact hRt.symm.trans hToQ
  have hSatpMode : qget(qK.vexCore.cpuAclk.csrTrap.file.satp.mode) = 0#1 :=
    congrArg SatpStateRec.mode hRel.csrsEq.satpZero
  have hSatpAsid : qget(qK.vexCore.cpuAclk.csrTrap.file.satp.asid) = 0#9 :=
    congrArg SatpStateRec.asid hRel.csrsEq.satpZero
  rcases hM1 with ⟨hCuCtrl, hCuML, hCuMH, hCuUV, hCuLut, hCuUs, hCuFb,
    hCuEn, hCuInv, hCuVex, hFdre, ⟨hIrq1, hIrq2, hIrq3, hIrqPend⟩, ⟨hTmLd, hTmRl, hTmEn, hTmEv⟩⟩
  exact ⟨hPriv, hSatpMode, hSatpAsid, hCsr.1, hCsr.2.1, hCsr.2.2.1, hCsr.2.2.2.1, hCsr.2.2.2.2,
    hCuCtrl, hCuML, hCuMH, hCuUV, hCuLut, hCuUs, hCuFb, hCuEn, hCuInv, hCuVex, hFdre,
    hIrq1, hIrq2, hIrq3, hIrqPend, hTmLd, hTmRl, hTmEn, hTmEv,
    hRel.debugIdle, hRel.dbgRstZero, hRel.adaptersInv, hRel.csrBridgeInv, hRel.rstVecBoot0⟩

private theorem inM0Addr_of_wordAlign32_eq {a b : BitVec 32}
    (hM0 : InM0Addr a) (hWa : wordAlign32 b = wordAlign32 a) : InM0Addr b := by
  have hTo := congrArg BitVec.toNat hWa
  rw [wordAlign32_toNat, wordAlign32_toNat] at hTo
  rcases hM0 with ⟨hLo, hHi⟩
  exact ⟨by omega, by omega⟩

private theorem latestM0Write_of_cons_read {evAddr evVal : BitVec 32} {evW : Nat}
    {log : List (MmioEvent 32)} {a v : BitVec 32}
    (h : LatestM0Write (MmioEvent.read evAddr evVal evW :: log) a v) :
    LatestM0Write log a v := by
  rcases h with ⟨pfx, sfx, hEq, hNoClob⟩
  cases pfx with
  | nil => cases hEq
  | cons hd tl =>
    injection hEq with _ hTl
    exact ⟨tl, sfx, hTl, fun x y w hm => hNoClob x y w (List.mem_cons_of_mem hd hm)⟩

private theorem extSocStep_regsMatchLatestM0 (e : ExtSocPeriphsState) (cmd : ExtSocPeriphsCmd)
    (hRegs : ∀ a v, InM0Addr a → LatestM0Write e.m0Log a v → e.regs (wordAlign32 a) = v)
    (hValid : ValidRiscvM0WriteCmd e cmd) :
    ∀ a v, InM0Addr a → LatestM0Write (e.step cmd).m0Log a v →
      (e.step cmd).regs (wordAlign32 a) = v := by
  rcases e with ⟨regs, rr, awP, awA, wP, wD, wS, bV, rV, rD, m0L⟩
  dsimp only [ValidRiscvM0WriteCmd] at hRegs hValid
  unfold ExtSocPeriphsState.step; dsimp only
  let awFire : Bool := (!awP && bV == 0#1) && (cmd.awValid == 1#1)
  let wFire : Bool := (!wP && bV == 0#1) && (cmd.wValid == 1#1)
  let effAwA : BitVec 32 := if awP = true then awA else cmd.awAddr
  let effWD : BitVec 32 := if wP = true then wD else cmd.wData
  let effWS : BitVec 4 := if wP = true then wS else cmd.wStrb
  let wrCommit : Bool := (awP || awFire) && (wP || wFire) && (bV == 0#1)
  let arFire : Bool := (rV == 0#1) && (cmd.arValid == 1#1)
  have hStepWr : wrCommit = true →
      ∀ a v, InM0Addr a → LatestM0Write (m0WriteEvent effAwA effWD effWS :: m0L) a v →
        (if wordAlign32 a == wordAlign32 effAwA then
          applyStrb32 (regs (wordAlign32 a)) effWD effWS
         else regs (wordAlign32 a)) = v := by
    intro hWr a v hM0 hLat
    have hVS : ValidRiscvStrb effWS := (hValid hWr).validStrb
    rcases hLat with ⟨pfx, sfx, hEq, hNoClob⟩
    cases pfx with
    | nil =>
      injection hEq with hHd _
      have hFull : effWS = 0xF#4 := (m0WriteEvent_bits32_iff hVS).mp ⟨a, v, hHd⟩
      rw [hFull, m0WriteEvent_full] at hHd
      injection hHd with hA hD _
      subst hA; subst hD; rw [hFull]
      simp only [beq_self_eq_true, ↓reduceIte, applyStrb32_full]
    | cons hd tl =>
      injection hEq with hHd hTl
      have hOld : regs (wordAlign32 a) = v :=
        hRegs a v hM0 ⟨tl, sfx, hTl, fun x y w hm => hNoClob x y w (List.mem_cons_of_mem hd hm)⟩
      by_cases hWa : wordAlign32 a = wordAlign32 effAwA
      · have hM0E : InM0Addr effAwA := inM0Addr_of_wordAlign32_eq hM0 hWa.symm
        obtain ⟨v', w', hEv⟩ := m0WriteEvent_is_write effAwA effWD effWS
        have hMem : MmioEvent.write effAwA v' w' ∈ hd :: tl := by
          rw [← hHd, hEv]; exact List.mem_cons_self ..
        have ⟨hW32, hVeq⟩ := hNoClob effAwA v' w' hMem hM0E hWa.symm
        subst hW32; rw [hVeq] at hEv
        have hFull : effWS = 0xF#4 := (m0WriteEvent_bits32_iff hVS).mp ⟨effAwA, v, hEv⟩
        rw [hFull, m0WriteEvent_full] at hEv
        injection hEv with _ hD _
        subst hD; rw [hFull, beq_iff_eq.mpr hWa]
        simp only [↓reduceIte, applyStrb32_full]
      · simp only [beq_eq_false_iff_ne.mpr hWa, Bool.false_eq_true, ↓reduceIte, hOld]
  change
    ∀ a v, InM0Addr a →
      LatestM0Write
        (if arFire = true then
          MmioEvent.read cmd.arAddr _ 32 ::
            (if wrCommit = true then m0WriteEvent effAwA effWD effWS :: m0L else m0L)
         else
          if wrCommit = true then m0WriteEvent effAwA effWD effWS :: m0L else m0L) a v →
      (if wrCommit = true then
        fun x => if x == wordAlign32 effAwA then applyStrb32 (regs x) effWD effWS else regs x
       else regs) (wordAlign32 a) = v
  cases hWr : wrCommit <;> cases hAr : arFire
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hRegs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun a v hM0 hL => hRegs a v hM0 (latestM0Write_of_cons_read hL)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun a v hM0 hL => hStepWr hWr a v hM0 hL
  · simp only [↓reduceIte]
    exact fun a v hM0 hL => hStepWr hWr a v hM0 (latestM0Write_of_cons_read hL)

/-- **Bridge Lemma 2 (`quartzBoot0ClosedRun_regsMatchLatestM0`, `<= std3`):**
Proves that at cycle `k` of ANY `QuartzBoot0ClosedRun` starting from empty `m0Log` with
lane-aligned RISC-V `SB`/`SH`/`SW` writes (`ValidRiscvM0Writes`), every M0 register whose latest
write in `(extTrace k).m0Log` is a 32-bit write (`LatestM0Write`) holds that exact value in
`(extTrace k).regs` — cleanly supporting all `SB`/`SH`/`SW` writes in `bao1x-boot0.img`! -/
theorem quartzBoot0ClosedRun_regsMatchLatestM0
    {q0 : Baochip1xState.interp}
    {inputs : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace : Nat → ChipRams18} {envTrace : Nat → Bao1xBusEnvState}
    {extTrace : Nat → ExtSocPeriphsState} {k : Nat}
    (hRun : QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k)
    (hEmpty0 : (extTrace 0).m0Log = [])
    (hValid : ValidRiscvM0Writes q0 inputs ramTrace envTrace extTrace k) :
    ∀ a v, InM0Addr a → LatestM0Write (extTrace k).m0Log a v →
      (extTrace k).regs (wordAlign32 a) = v := by
  have hGo : ∀ m ≤ k, ∀ a v, InM0Addr a → LatestM0Write (extTrace m).m0Log a v →
      (extTrace m).regs (wordAlign32 a) = v := by
    intro m hm
    induction m with
    | zero =>
      intro a v _ hL; rcases hL with ⟨pfx, _, hEq, _⟩; rw [hEmpty0] at hEq; cases pfx <;> cases hEq
    | succ t ih =>
      have hStep := (hRun t (by omega)).2.2
      dsimp only [ExtSocPeriphsStep] at hStep; rw [hStep]
      exact extSocStep_regsMatchLatestM0 (extTrace t) _ (ih (by omega)) (hValid t (by omega))
  exact hGo k (Nat.le_refl k)

/-- **Bridge Lemma 3 (`earlyInitPinWitness_to_init`, `<= std3`):**
Lifts `Boot0EarlyInitPinWitness` plus a derived `hRegsMatch` via
`SocStepView.extHwInit_and_periphs_of_earlyInit` and `earlyInit_to_boot0QuartzInitState` into all
4 hardware-init guarantees: `Boot0QuartzInitState`, `ExtHwInitOnPins`, `ExtSocPeriphsInitialized`,
and `ExtPeriphsDrained`! -/
private theorem earlyInitPinWitness_to_init
    {qK : Baochip1xState.interp} {busEnd : Bao1xBusEnvState} {extEnd : ExtSocPeriphsState}
    {inps : Nat → Baochip1xSiliconWrapIn.interp} {outs : Nat → BitVec 2319}
    {k : Nat} {stEnd : MmioState 32}
    (hW : Boot0EarlyInitPinWitness qK busEnd extEnd inps outs k stEnd)
    (hRegsMatch : ∀ a v, InM0Addr a → LatestM0Write extEnd.m0Log a v →
      extEnd.regs (wordAlign32 a) = v) :
    Boot0QuartzInitState qK ∧
    ExtHwInitOnPins boot0SceramWord inps outs k ∧
    ExtSocPeriphsInitialized boot0SceramWord extEnd ∧
    ExtPeriphsDrained extEnd := by
  have hQInit := earlyInit_to_boot0QuartzInitState hW.relEnd hW.earlyInit hW.mtvecStartTr hW.m1Init
  have hBackAll : M0LogBackedByPins inps outs 0 k stEnd.mmioLog :=
    m0LogBackedByPins_m0EventsOf.mp
      (m0LogBackedByPins_of_refines hW.relEnd.m0LogRefines hW.pinsBacked)
  have hRegAt : ∀ a v, InM0Addr a → LatestM0Write stEnd.mmioLog a v →
      extEnd.regs (wordAlign32 a) = v := fun a v hM0 hLat =>
    hRegsMatch a v hM0
      ((latestM0Write_iff_of_refines hW.relEnd.m0LogRefines a v).mp
        (latestM0Write_m0EventsOf hM0 hLat))
  have hLogMem : ∀ a v, InM0Addr a → MmioEvent.write a v 32 ∈ stEnd.mmioLog →
      MmioEvent.write a v 32 ∈ extEnd.m0Log := fun a v hM0 hMem =>
    (m0Writes_preserved_of_refines hW.relEnd.m0LogRefines a v 32).mp
      (mem_m0EventsOf_of_inM0 hM0 hMem)
  have hNoClobM0Kr : M0NoClobberAfterInit (m0EventsOf stEnd.mmioLog) :=
    (m0NoClobberAfterInit_iff_of_refines hW.relEnd.m0LogRefines).mpr hW.noClobber
  have hNoClobAll : M0NoClobberAfterInit stEnd.mmioLog := by
    have hLift : ∀ a v, InM0Addr a → LatestM0Write (m0EventsOf stEnd.mmioLog) a v →
        LatestM0Write stEnd.mmioLog a v := by
      intro a v _ hLat
      rcases hLat with ⟨pfx, sfx, hEq, hNc⟩
      have hSplit : ∀ l : List (MmioEvent 32), ∀ p s,
          m0EventsOf l = p ++ .write a v 32 :: s →
          ∃ p' s', l = p' ++ .write a v 32 :: s' ∧ m0EventsOf p' = p := by
        intro l; induction l with
        | nil => intro p s h; cases p <;> cases h
        | cons hd tl ih =>
          intro p s h
          unfold m0EventsOf at h
          rw [List.filter_cons] at h
          cases hF : isM0Event hd
          · simp only [hF, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨p', s', hEq', hPfx'⟩ := ih p s h
            refine ⟨hd :: p', s', by rw [hEq']; rfl, ?_⟩
            unfold m0EventsOf; rw [List.filter_cons, hF]; exact hPfx'
          · simp only [hF, ↓reduceIte] at h
            cases p with
            | nil =>
              injection h with hHd _
              exact ⟨[], tl, by rw [hHd]; rfl, rfl⟩
            | cons ph pt =>
              injection h with hHd hTl
              obtain ⟨p', s', hEq', hPfx'⟩ := ih pt s hTl
              refine ⟨hd :: p', s', by rw [hEq']; rfl, ?_⟩
              unfold m0EventsOf; rw [List.filter_cons, hF, hHd]
              exact congrArg (List.cons ph) hPfx'
      obtain ⟨p', s', hEq', hPfx'⟩ := hSplit stEnd.mmioLog pfx sfx hEq
      exact ⟨p', s', hEq', fun x y w hm hM0x hWa =>
        hNc x y w (hPfx' ▸ mem_m0EventsOf_of_inM0 hM0x hm) hM0x hWa⟩
    have f {a v} (hm : inM0AddrBool a = true)
        (hl : LatestM0Write (m0EventsOf stEnd.mmioLog) a v) :=
      hLift a v ((inM0AddrBool_eq_true_iff a).mp hm) hl
    exact ⟨f (by decide) hNoClobM0Kr.rrcSecMode, f (by decide) hNoClobM0Kr.sysctrlCguSel0,
      f (by decide) hNoClobM0Kr.sysctrlPllMn, f (by decide) hNoClobM0Kr.sysctrlPllF,
      f (by decide) hNoClobM0Kr.sysctrlPllQ, f (by decide) hNoClobM0Kr.sysctrlPllCtl,
      f (by decide) hNoClobM0Kr.aoSysctrlPmu0, f (by decide) hNoClobM0Kr.aoSysctrlPmu1,
      f (by decide) hNoClobM0Kr.duartDiv, f (by decide) hNoClobM0Kr.duartCtrl,
      f (by decide) hNoClobM0Kr.sram0Wait, f (by decide) hNoClobM0Kr.ramSecParity,
      f (by decide) hNoClobM0Kr.sensorcCtrl, f (by decide) hNoClobM0Kr.sensorcMask,
      f (by decide) hNoClobM0Kr.meshKey0, f (by decide) hNoClobM0Kr.meshKey1,
      f (by decide) hNoClobM0Kr.combohashAr⟩
  obtain ⟨hPins, hExtInit⟩ :=
    extHwInit_and_periphs_of_earlyInit hW.earlyInit hW.extLog hBackAll hRegAt hLogMem hNoClobAll
  exact ⟨hQInit, hPins, hExtInit, hW.extDrained⟩

/-! ## 3. Four Top-Level Closed `11,548`-FF Silicon Headlines (`<= std3`) -/

private theorem pc32_pc64_eq (x : BitVec 32) :
    (Boot0.pc64 x).toBitVec.setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  unfold Boot0.pc64
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]

/-- **HEADLINE 1 — Whole-Chip Quartz Early-Init & Boot Security Theorem
(`baochip1xQuartz_boot0_earlyInit_and_security`, `<= std3`):**
Given a coupled closed-loop `11,548`-FF Quartz trace (`Boot0QuartzTraceCoupled`, which includes
`QuartzBoot0ClosedRun`, `SiliconFunctionalPins`, and per-cycle `Boot0ChipKrakenRel` from `rel0`
to `relEnd`) starting from an empty/idle `ExtSocPeriphsState` with valid RISC-V byte strobes
(`ValidRiscvM0Writes`) and trace-specific early-init/pin-backing witnesses:
1. Derives **`regsMatch`** directly from `hCoupled.run` via `quartzBoot0ClosedRun_regsMatchLatestM0`
   (NOT assumed!), proving `CoreBridge.absPc q0 = 0x6000_0000`, **`Boot0QuartzInitState qK`**,
   and live physical output pin `siliconOutCoreuserVex (qOuts k) = 0x18#8`,
2. **`ExtHwInitOnPins boot0SceramWord effIn qOuts k`** (all 5 physical `p_axi_*` channels),
3. **`ExtSocPeriphsInitialized boot0SceramWord (extTrace k)`** AND **`ExtPeriphsDrained
   (extTrace k)`** (admitting 8-bit `LBU` M0 reads via `M0LogRefines`),
4. **Whole-Binary Non-Escape on Live Chip PC:** `Boot0.InBoot0Rom (CoreBridge.absPc qK)` OR the
   coupled ISA trace exited exclusively through `Boot0.PC_JUMP_TO_JR = 0x6000_6a68`,
5. **Policy Dichotomy & `rust_entry` Handoff / Rejection** lifted from
   `Boot0.bao1xBoot0_noncrypto_boot_security_endToEnd` over the hardware-backed
   `env := extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read`, transferring `absPc`,
   `a0`/`a1`, and 1:1 M0 write preservation (`m0Writes_preserved_of_refines`) onto any coupled
   Quartz chip end-state! -/
theorem baochip1xQuartz_boot0_earlyInit_and_security
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (tickToCycle : Nat → Nat) (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (n : Nat) (stTrace : Nat → MmioState 32)
    (oracle : Boot0.SigCheckOracle)
    (hCoupled : Boot0QuartzTraceCoupled q0 inputs ramTrace envTrace extTrace k
      tickToCycle extMipFn m1Read n stTrace)
    (hEmpty0 : (extTrace 0).m0Log = [])
    (hValidStrb : ValidRiscvM0Writes q0 inputs ramTrace envTrace extTrace k)
    (hMtvec : (stTrace n).mach.data.csrs.mtvec = BOOT0_MTVEC_ADDR)
    (hM1 : Boot0M1InitRegisters
      (qBaochip1xSiliconWrap.stateAt q0 (boot0EffIn inputs ramTrace envTrace extTrace) k))
    (hEarly : Boot0.EarlyInitComplete (stTrace n).mach.data.csrs (stTrace n).mmioLog)
    (hExtLog : EarlyInitM0LogExt (stTrace n).mmioLog)
    (hPinsBacked :
      let effIn := boot0EffIn inputs ramTrace envTrace extTrace
      M0LogBackedByPins effIn
        (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t))
        0 k (extTrace k).m0Log)
    (hExtDrained : ExtPeriphsDrained (extTrace k))
    (hNoClob : M0NoClobberAfterInit (extTrace k).m0Log) :
    let effIn := boot0EffIn inputs ramTrace envTrace extTrace
    let qK := qBaochip1xSiliconWrap.stateAt q0 effIn k
    let qOuts := fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)
    let env := extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read
    CoreBridge.absPc qget(q0.vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP0 ∧
    Boot0QuartzInitState qK ∧
    (SiliconFunctionalPins (effIn k) → qget((effIn k) .func.rst) = 0#1 →
      qget((effIn k) .ticks.aclkPos) = 1#1 →
      siliconOutCoreuserVex (qOuts k) = BOOT0_COREUSER_VEX_BOOT0) ∧
    ExtHwInitOnPins boot0SceramWord effIn qOuts k ∧
    ExtSocPeriphsInitialized boot0SceramWord (extTrace k) ∧
    ExtPeriphsDrained (extTrace k) ∧
    ((∀ m s, Boot0.Boot0Steps env m (stTrace 0) s → Boot0.Boot0IndirectDiscipline s) →
      Boot0.InBoot0Rom (CoreBridge.absPc qget(qK.vexCore.cpuAclk)) ∨
      (∃ j stExit stAfter, j < n ∧ Boot0.Boot0Steps env j (stTrace 0) stExit ∧
        Boot0.pc32 stExit = Boot0.PC_JUMP_TO_JR ∧ Boot0.Boot0Step env stExit stAfter ∧
        Boot0.Boot0Steps env (n - (j + 1)) stAfter (stTrace n))) ∧
    (∀ (dmemImg : Mem 32) (devMode : BitVec 32) (stEnd : MmioState 32),
      Boot0.Boot0PolicyExecution env oracle dmemImg devMode stEnd →
      Boot0.TrappedInBoot0 env stEnd ∨
      (∃ target hdr slot, Boot0.JumpedToBoot1 stEnd target ∧
        Boot0.ImageAcceptedUnderKey oracle dmemImg target hdr slot ∧
        ((slot = Boot0.DEVELOPER_KEY_SLOT ∨ devMode ≠ 0#32) →
          Boot0.SecretsWipedSpec stEnd.mmioLog))) ∧
    (∀ (cfg : Boot0.Boot0SecConfig) (hdr : Boot0.SigBlockHeader) (spMain spVal : BitVec 32)
       (dmem0 : Mem 32) (st0 stEnd : MmioState 32)
       (hBoot : Boot0.RustEntryBootRun env cfg hdr spMain spVal dmem0 st0 stEnd),
       Boot0.SigCheckRunContract env oracle hBoot.valRun →
       (∃ N, Boot0.Boot0Steps env N st0 stEnd) ∧ Boot0.JumpedToBoot1 stEnd cfg.imgBase ∧
       (∀ qEnd busEnd extEnd, Boot0ChipKrakenRel qEnd busEnd extEnd stEnd →
         CoreBridge.absPc qget(qEnd.vexCore.cpuAclk) = cfg.imgBase ∧
         qvecGet (cpuRegFile qget(qEnd.vexCore.cpuAclk)).2.2.1 Reg.a0.toFin = Boot0.KERNEL_START ∧
         qvecGet (cpuRegFile qget(qEnd.vexCore.cpuAclk)).2.2.1 Reg.a1.toFin = 0#32 ∧
         (∀ a d w, InM0Addr a →
           (MmioEvent.write a d w ∈ stEnd.mmioLog ↔ MmioEvent.write a d w ∈ extEnd.m0Log))) ∧
       ∃ slot : Fin 4, Boot0.ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr slot ∧
         (slot.val = Boot0.DEVELOPER_KEY_SLOT →
           Boot0.SecretsWipedStrongSpec stEnd.mmioLog ∧ Boot0.SecretsWipedSpec stEnd.mmioLog)) ∧
    (∀ (spMain : BitVec 32) (st0 stTrap : MmioState 32),
      Boot0.RustEntryRejectRun env spMain st0 stTrap →
      (∃ N, Boot0.Boot0Steps env N st0 stTrap) ∧ Boot0.TrappedInBoot0 env stTrap) := by
  extract_lets effIn qK qOuts env
  have hRegsMatch :=
    quartzBoot0ClosedRun_regsMatchLatestM0 hCoupled.run hEmpty0 hValidStrb
  have hInitW : Boot0EarlyInitPinWitness qK (envTrace k) (extTrace k) effIn qOuts k (stTrace n) :=
    ⟨hCoupled.relEnd, hMtvec, hM1, hEarly, hExtLog, hPinsBacked, hExtDrained, hNoClob⟩
  obtain ⟨hQInit, hPinsInit, hExtInit, hDrained⟩ := earlyInitPinWitness_to_init hInitW hRegsMatch
  have hPc0 : CoreBridge.absPc qget(q0.vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP0 := by
    have hEq := congrArg (fun x : Int64 => x.toBitVec.setWidth 32)
      (hCoupled.rel0.pcEq.symm.trans hCoupled.pcEntry0)
    rwa [pc32_pc64_eq, pc32_pc64_eq] at hEq
  have hSec := Boot0.bao1xBoot0_noncrypto_boot_security_endToEnd env oracle
  refine ⟨hPc0, hQInit, ?_, hPinsInit, hExtInit, hDrained, ?_, hSec.2.1, ?_, hSec.2.2.2.2.2⟩
  · intro hPinK hRstK hAclkK
    exact (qBaochip1x_boot0Init_coreuserVex_0x18 qK (effIn k) hQInit hPinK hRstK hAclkK).1
  · intro hDisc
    have hNE := hSec.1 hCoupled.pcEntry0 hCoupled.mtvecInRom hDisc hCoupled.to_boot0Steps
    have hPcEq : Boot0.pc32 (stTrace n) = CoreBridge.absPc qget(qK.vexCore.cpuAclk) := by
      unfold Boot0.pc32
      rw [hCoupled.relEnd.pcEq, pc32_pc64_eq]
    rwa [hPcEq] at hNE
  · intro cfg hdr spMain spVal dmem0 st0 stEnd hBoot hSigC
    obtain ⟨hStp, hJmp, hSlot⟩ := hSec.2.2.2.2.1 cfg hdr spMain spVal dmem0 st0 stEnd hBoot hSigC
    refine ⟨hStp, hJmp, fun qEnd busEnd extEnd hRelEnd => ?_, hSlot⟩
    have hPcEnd : Boot0.pc32 stEnd = CoreBridge.absPc qget(qEnd.vexCore.cpuAclk) := by
      unfold Boot0.pc32; rw [hRelEnd.pcEq, pc32_pc64_eq]
    refine ⟨hPcEnd.symm.trans hJmp.2.1,
      (hRelEnd.regsEq .a0).symm.trans hJmp.2.2.1,
      (hRelEnd.regsEq .a1).symm.trans hJmp.2.2.2, fun a d w hM0 => ?_⟩
    have hF : MmioEvent.write a d w ∈ stEnd.mmioLog ↔
        MmioEvent.write a d w ∈ m0EventsOf stEnd.mmioLog :=
      ⟨mem_m0EventsOf_of_inM0 hM0, fun hm => (List.mem_filter.mp hm).1⟩
    exact hF.trans (m0Writes_preserved_of_refines hRelEnd.m0LogRefines a d w)

/-- **HEADLINE 2 — Automatic `11,548`-FF Silicon Early-Init & Physical Pin Lift
(`baochip1xSilicon_boot0_earlyInit_of_cert`, `<= std3`):**
Transfers `Boot0QuartzInitState`, `ExtHwInitOnPins`, `ExtSocPeriphsInitialized`,
`ExtPeriphsDrained`, physical output pin **`coreuserVex = 0x18#8`**, and all 5 physical `2,319`-bit
`p_axi_*` channels to **ANY CEC-certified `11,548`-FF silicon netlist** `(siliconStep, rmap,
invBit)` given `Baochip1xSiliconCorrectness`! -/
theorem baochip1xSilicon_boot0_earlyInit_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (stEnd : MmioState 32)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hSiRun : SiliconBoot0ClosedRun siliconStep a0 inputs ramTrace envTrace extTrace k)
    (hEmpty0 : (extTrace 0).m0Log = [])
    (hValidWr : ValidRiscvM0WritesSilicon siliconStep a0 inputs ramTrace envTrace extTrace k)
    (hInitW :
      let bij := Classical.choice hCert.bijection.2.2
      let q0 := unpackSiliconState bij invBit a0
      let effIn := boot0EffIn inputs ramTrace envTrace extTrace
      QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k →
      Boot0EarlyInitPinWitness
        (qBaochip1xSiliconWrap.stateAt q0 effIn k) (envTrace k) (extTrace k)
        effIn (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)) k stEnd) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := boot0EffIn inputs ramTrace envTrace extTrace
    Boot0SiliconInitState bij invBit (siliconStateAt siliconStep a0 effIn k) ∧
    ExtHwInitOnPins boot0SceramWord effIn (fun t => siliconOutAt siliconStep a0 effIn t) k ∧
    ExtSocPeriphsInitialized boot0SceramWord (extTrace k) ∧
    ExtPeriphsDrained (extTrace k) ∧
    (SiliconFunctionalPins (inputs k) → qget((inputs k) .func.rst) = 0#1 →
      qget((inputs k) .ticks.aclkPos) = 1#1 →
      siliconOutCoreuserVex (siliconOutAt siliconStep a0 effIn k) = BOOT0_COREUSER_VEX_BOOT0) := by
  classical
  let bij := Classical.choice hCert.bijection.2.2
  let effIn := boot0EffIn inputs ramTrace envTrace extTrace
  let baseIn := fun j => feedChipBusEnv (envTrace j) (feedChipExtPeriphs (extTrace j) (inputs j))
  have hBasePins : ∀ t < k, SiliconFunctionalPins (baseIn t) := fun t ht =>
    siliconFunctionalPins_feedChipBusEnv (envTrace t) _
      ((siliconFunctionalPins_feedChipExtPeriphs (extTrace t) (inputs t)).mpr (hPins t ht))
  obtain ⟨q0, hRel0, hEq⟩ := hCert.multiClockChip18Equiv a0 (ramTrace 0)
  have hQ0Eq : q0 = unpackSiliconState bij invBit a0 :=
    (unpack_unapplyRMap_of_statesRelated bij invBit hRel0).symm
  subst hQ0Eq
  obtain ⟨_, _, hOutEqK⟩ := hEq baseIn ramTrace k rfl hBasePins
  have hEffEq : effIn = fun j => feedChipRams18 (ramTrace j) (baseIn j) := rfl
  have hQRun : QuartzBoot0ClosedRun (unpackSiliconState bij invBit a0)
      inputs ramTrace envTrace extTrace k := by
    intro t ht
    have hs := hSiRun t ht
    dsimp only at hs ⊢
    have hOt := hOutEqK t ht
    rw [← hEffEq] at hOt
    rwa [← hOt] at hs
  have hValidQ : ValidRiscvM0Writes (unpackSiliconState bij invBit a0)
      inputs ramTrace envTrace extTrace k := fun t ht => by
    have hOt := hOutEqK t ht
    rw [← hEffEq] at hOt
    rw [hOt]; exact hValidWr t ht
  have hDrained : ExtPeriphsDrained (extTrace k) := (hInitW hQRun).extDrained
  have hBase : Boot0SiliconInitState bij invBit (siliconStateAt siliconStep a0 effIn k) ∧
      ExtHwInitOnPins boot0SceramWord effIn (fun t => siliconOutAt siliconStep a0 effIn t) k ∧
      ExtSocPeriphsInitialized boot0SceramWord (extTrace k) :=
    siliconBoot0ClosedRun_transfers_init_of_cert hCert boot0SceramWord a0 inputs
      ramTrace envTrace extTrace k hPins hSiRun fun hQR =>
        let hRegsM := quartzBoot0ClosedRun_regsMatchLatestM0 hQR hEmpty0 hValidQ
        let ⟨hQI, hPI, hEI, _⟩ := earlyInitPinWitness_to_init (hInitW hQR) hRegsM
        ⟨hQI, hPI, hEI⟩
  refine ⟨hBase.1, hBase.2.1, hBase.2.2, hDrained, fun hPinK hRstK hAclkK => ?_⟩
  have hBasePinsSucc : ∀ t < k + 1, SiliconFunctionalPins (baseIn t) := by
    intro t ht
    have hP : SiliconFunctionalPins (inputs t) := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact hPins t hlt
      · exact hPinK
    exact siliconFunctionalPins_feedChipBusEnv (envTrace t) _
      ((siliconFunctionalPins_feedChipExtPeriphs (extTrace t) (inputs t)).mpr hP)
  obtain ⟨_, hStRel, hOutEq⟩ := hEq baseIn ramTrace (k + 1) rfl hBasePinsSucc
  have hOutK : projSiliconOut (qBaochip1xSiliconWrap.outAt (unpackSiliconState bij invBit a0)
      effIn k) = siliconOutAt siliconStep a0 effIn k := by
    rw [hEffEq]; exact hOutEq k (Nat.lt_succ_self k)
  have hUnpK : unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn k) =
      qBaochip1xSiliconWrap.stateAt (unpackSiliconState bij invBit a0) effIn k := by
    rw [hEffEq]
    exact unpack_unapplyRMap_of_statesRelated bij invBit (hStRel k (Nat.le_succ k))
  have hQInitK : Boot0QuartzInitState
      (qBaochip1xSiliconWrap.stateAt (unpackSiliconState bij invBit a0) effIn k) := by
    rw [← hUnpK]; exact hBase.1
  have hEffPinK : SiliconFunctionalPins (effIn k) :=
    (siliconFunctionalPins_feedChipRams18 (ramTrace k) (baseIn k)).mpr
      (hBasePinsSucc k (Nat.lt_succ_self k))
  rw [← hOutK]
  exact (qBaochip1x_boot0Init_coreuserVex_0x18 _ (effIn k) hQInitK hEffPinK hRstK hAclkK).1

/-- **HEADLINE 3 — Master Closed `11,548`-FF Silicon Boot0 Security & Crypto Theorem
(`baochip1xSilicon_boot0_security_and_crypto_of_cert`, `<= std3`):**
Binds `env := extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read` directly to the silicon
run's external peripheral trace `extTrace` across all conjuncts:
- **CEC-transferred onto `siliconStep` via `hCert` (1 & 2):**
  1. **Silicon POR Reset → `0x6000_0000`** (`pc = mtvec = BOOT0_START`, M-mode, `satp = 0`,
     `CoreResetState`, `BothAdaptersHwInv`, `CsrBridgeHwInv`),
  2. **Silicon Early-Init, Physical Pin `coreuserVex = 0x18#8`, & Silicon-PC Non-Escape** on any
     coupled `SiliconBoot0ClosedRun` over `extTrace` / `env` (`Boot0SiliconInitState`,
     `ExtHwInitOnPins`, `ExtSocPeriphsInitialized`, `ExtPeriphsDrained`, `siliconOutCoreuserVex =
     0x18#8`, and live silicon-PC `InBoot0Rom` / `PC_JUMP_TO_JR`-only exit);
- **Lifted from `Boot0.bao1xBoot0_v0100_verified_endToEnd` over the same hardware-backed `env`
  (3–6):**
  3. **Aperture Routing, `Kraken ↔ VexRiscv` Decoder Agreement, & `AuditCaveats` Discharge**,
  4. **Full Non-Cryptographic Boot Security** (`Boot0PolicyExecution`, `RustEntryBootRun` under
     `SigCheckRunContract`, `RustEntryRejectRun`, and whole-binary non-escape on `env`),
  5. **Cryptographic KAT, 13 `COMBOHASH` Tables (`428` words), `bao1x-boot1.img` ABI, Burned-In
     Root Keys, & Zero-Oracle RFC 8032 Finale (`Phase2BEd25519FinaleVerified` incl.
     `bao1xBoot0_rustEntry_rfc8032_endToEnd` directly on hardware-backed `env`)**, and
  6. **Official `v0.10.0` (`5397e1b48`) `baobit` Kernel-Proved SHA-512 Identity** (128 KiB
     partition digest `a0680a73...` and `92,528`-byte code-only digest `563802e7...`). -/
theorem baochip1xSilicon_boot0_security_and_crypto_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (extTrace : Nat → ExtSocPeriphsState) (tickToCycle : Nat → Nat)
    (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (oracle : Boot0.SigCheckOracle) :
    let env := extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read
    -- 1. CEC-transferred Silicon POR reset → `0x6000_0000`
    (∀ (a0 : BitVec Baochip1xState.size)
       (inputs : Nat → Baochip1xSiliconWrapIn.interp) (ramTrace : Nat → ChipRams18),
       SiliconFunctionalPins (inputs 0) → qget((inputs 0) .ticks.aclkPos) = 1#1 →
       qget((inputs 0) .func.rst) = 1#1 → qget((inputs 0) .func.trimmingReset) = 0#8 →
       let bij := Classical.choice hCert.bijection.2.2
       let st1 := unpackSiliconState bij invBit
         (siliconStateAt siliconStep a0 (fun j => feedChipRams18 (ramTrace j) (inputs j)) 1)
       let cpu1 := qget(st1.vexCore.cpuAclk)
       CoreBridge.absPc cpu1 = Boot0.BOOT0_START ∧
       (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).privilege = .M ∧
       (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).satp = 0#32 ∧
       (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).mtvec = Boot0.BOOT0_START ∧
       CoreResetState cpu1 ∧ BothAdaptersHwInv st1 ∧ CsrBridgeHwInv (csrBridgeOf st1)) ∧
    -- 2. CEC-transferred Silicon early-init, physical pin `coreuserVex = 0x18#8`, & silicon-PC
    --    non-escape bound directly to `extTrace` and `env := extSocPeriphsMmioEnv ...`
    (∀ (a0 : BitVec Baochip1xState.size)
       (inputs : Nat → Baochip1xSiliconWrapIn.interp)
       (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
       (k n : Nat) (stTrace : Nat → MmioState 32),
       (∀ t < k, SiliconFunctionalPins (inputs t)) →
       SiliconBoot0ClosedRun siliconStep a0 inputs ramTrace envTrace extTrace k →
       (extTrace 0).m0Log = [] →
       ValidRiscvM0WritesSilicon siliconStep a0 inputs ramTrace envTrace extTrace k →
       (let bij := Classical.choice hCert.bijection.2.2
        let q0 := unpackSiliconState bij invBit a0
        let effIn := boot0EffIn inputs ramTrace envTrace extTrace
        QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k →
        Boot0QuartzTraceCoupled q0 inputs ramTrace envTrace extTrace k
          tickToCycle extMipFn m1Read n stTrace ∧
        Boot0EarlyInitPinWitness
          (qBaochip1xSiliconWrap.stateAt q0 effIn k) (envTrace k) (extTrace k)
          effIn (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t))
          k (stTrace n)) →
       let bij := Classical.choice hCert.bijection.2.2
       let effIn := boot0EffIn inputs ramTrace envTrace extTrace
       let siK := siliconStateAt siliconStep a0 effIn k
       Boot0SiliconInitState bij invBit siK ∧
       ExtHwInitOnPins boot0SceramWord effIn (fun t => siliconOutAt siliconStep a0 effIn t) k ∧
       ExtSocPeriphsInitialized boot0SceramWord (extTrace k) ∧
       ExtPeriphsDrained (extTrace k) ∧
       (SiliconFunctionalPins (inputs k) → qget((inputs k) .func.rst) = 0#1 →
         qget((inputs k) .ticks.aclkPos) = 1#1 →
         siliconOutCoreuserVex (siliconOutAt siliconStep a0 effIn k) =
           BOOT0_COREUSER_VEX_BOOT0) ∧
       ((∀ m s, Boot0.Boot0Steps env m (stTrace 0) s → Boot0.Boot0IndirectDiscipline s) →
         Boot0.InBoot0Rom
           (CoreBridge.absPc qget((unpackSiliconState bij invBit siK) .vexCore.cpuAclk)) ∨
         (∃ j stExit stAfter, j < n ∧ Boot0.Boot0Steps env j (stTrace 0) stExit ∧
           Boot0.pc32 stExit = Boot0.PC_JUMP_TO_JR ∧ Boot0.Boot0Step env stExit stAfter ∧
           Boot0.Boot0Steps env (n - (j + 1)) stAfter (stTrace n)))) ∧
    -- 3. Aperture routing, `Kraken ↔ VexRiscv` decoder agreement, & `AuditCaveats` discharge
    ((∀ pa : BitVec 32,
        ((Boot0.boot0Aperture pa = .m0 ∨ Boot0.boot0Aperture pa = .m1) →
          Boot0.hwIsIoRange pa = 1#1) ∧
        (Boot0.boot0Aperture pa = .m2 → Boot0.hwIsIoRange pa = 0#1)) ∧
     Boot0.boot0AuditCaveats.holds) ∧
    -- 4. Full non-cryptographic boot security end-to-end on `env := extSocPeriphsMmioEnv ...`
    ((∀ {n : Nat} {st0 stEnd : MmioState 32},
        st0.mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP0 →
        Boot0.inBoot0EntryPc st0.mach.data.csrs.mtvec = true →
        (∀ m s, Boot0.Boot0Steps env m st0 s → Boot0.Boot0IndirectDiscipline s) →
        Boot0.Boot0Steps env n st0 stEnd →
        Boot0.InBoot0Rom (Boot0.pc32 stEnd) ∨
        (∃ k stExit stAfter, k < n ∧ Boot0.Boot0Steps env k st0 stExit ∧
          Boot0.pc32 stExit = Boot0.PC_JUMP_TO_JR ∧ Boot0.Boot0Step env stExit stAfter ∧
          Boot0.Boot0Steps env (n - (k + 1)) stAfter stEnd)) ∧
     (∀ (dmemImg : Mem 32) (devMode : BitVec 32) (stEnd : MmioState 32),
        Boot0.Boot0PolicyExecution env oracle dmemImg devMode stEnd →
        Boot0.TrappedInBoot0 env stEnd ∨
        (∃ target hdr k, Boot0.JumpedToBoot1 stEnd target ∧
          Boot0.ImageAcceptedUnderKey oracle dmemImg target hdr k ∧
          ((k = Boot0.DEVELOPER_KEY_SLOT ∨ devMode ≠ 0#32) →
            Boot0.SecretsWipedSpec stEnd.mmioLog))) ∧
     (∀ (cfg : Boot0.Boot0SecConfig) (hdr : Boot0.SigBlockHeader) (spMain spVal : BitVec 32)
        (dmem0 : Mem 32) (st0 stEnd : MmioState 32)
        (hRun : Boot0.RustEntryBootRun env cfg hdr spMain spVal dmem0 st0 stEnd),
        Boot0.SigCheckRunContract env oracle hRun.valRun →
        (∃ N, Boot0.Boot0Steps env N st0 stEnd) ∧ Boot0.JumpedToBoot1 stEnd cfg.imgBase ∧
        ∃ k : Fin 4, Boot0.ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr k ∧
          (k.val = Boot0.DEVELOPER_KEY_SLOT →
            Boot0.SecretsWipedStrongSpec stEnd.mmioLog ∧ Boot0.SecretsWipedSpec stEnd.mmioLog)) ∧
     (∀ (spMain : BitVec 32) (st0 stTrap : MmioState 32),
        Boot0.RustEntryRejectRun env spMain st0 stTrap →
        (∃ N, Boot0.Boot0Steps env N st0 stTrap) ∧ Boot0.TrappedInBoot0 env stTrap)) ∧
    -- 5. Crypto KAT, 13 `COMBOHASH` tables, `bao1x-boot1.img` ABI, root keys, & RFC 8032 Finale
    ((Boot0.boot0ReadU32s 0x145c4 8 = LeanQbe.T.Examples.Crypto.HmacHkdf.H0.toWords ∧
      LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512 Boot0.boot0Sha512KatInput =
        Boot0.boot0Sha512KatExpected ∧
      Boot0.combohashConstTables.length = 13 ∧
      Boot0.combohashConstTables.foldl (fun acc t => acc + t.wordCount) 0 = 428) ∧
     (Boot0.ValidTargetFunctionCode Boot0.BOOT1_START Boot0.bao1xBoot1Header.functionCode ∧
      Boot0.bao1xBoot1Header.aadLen.toNat ≤ Boot0.SIG_AAD_MAX_LEN ∧
      Boot0.UNSIGNED_LEN + Boot0.bao1xBoot1Header.signedLen.toNat = Boot0.bao1xBoot1Size) ∧
     (∀ k : Fin 4,
       Boot0.rfc8032Ed25519phStrictOracle.validPubkey (Boot0.bao1xBoot0Pubkeys k).pk ∧
       Boot0.rfc8032Ed25519phOracle.validPubkey (Boot0.bao1xBoot0Pubkeys k).pk) ∧
     Boot0.Phase2BEd25519FinaleVerified env) ∧
    -- 6. Official `v0.10.0` (`5397e1b48`) `baobit` kernel-proved SHA-512 digests
    (Boot0.bao1xBoot0Bytes.size = 93296 ∧
     LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512 Boot0.bao1xBoot0PartitionBytes =
       Boot0.hexToBytes64 Boot0.boot0V0100PartitionSha512Hex ∧
     LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512 Boot0.bao1xBoot0CodeOnlyBytes =
       Boot0.hexToBytes64 Boot0.boot0V0100CodeOnlySha512Hex ∧
     Boot0.boot0V0100BaobitCommit = "441559d7e1984623ec0a52f60f90240c740b6c41") := by
  extract_lets env
  have hSil := Boot0.bao1xBoot0_silicon_reset_caveats_and_earlyInit env
  have hSec := Boot0.bao1xBoot0_noncrypto_boot_security_endToEnd env oracle
  have hCry := Boot0.bao1xBoot0_crypto_kat_ed25519_and_boot1_abi env
  have hV01 := (Boot0.bao1xBoot0_v0100_verified_endToEnd env oracle).1
  refine ⟨fun a0 inputs ramTrace hP hA hR hT => hSil.1 hCert a0 inputs ramTrace hP hA hR hT,
    ?_, ⟨hSil.2.2.1, hSil.2.2.2.2.2.1⟩,
    ⟨hSec.1, hSec.2.1, hSec.2.2.2.2.1, hSec.2.2.2.2.2⟩,
    ⟨⟨hCry.1.sha256Consts.1, hCry.1.sha512Kat.2.2.1,
      hCry.1.combohashTables.1, hCry.1.combohashTables.2.2.2.1⟩,
     ⟨hCry.2.1.handoffAbi.1.2.2.2.1, hCry.2.1.handoffAbi.1.2.2.2.2.1,
      hCry.2.1.handoffAbi.1.2.2.2.2.2.1⟩,
     hCry.2.2.1, hCry.2.2.2.2.2.finale⟩, hV01⟩
  intro a0 inputs ramTrace envTrace k n stTrace hPins hSiRun hEmpty0 hValidWr hCW
  have hInit := baochip1xSilicon_boot0_earlyInit_of_cert hCert a0 inputs ramTrace envTrace extTrace
    k (stTrace n) hPins hSiRun hEmpty0 hValidWr (fun hQ => (hCW hQ).2)
  refine ⟨hInit.1, hInit.2.1, hInit.2.2.1, hInit.2.2.2.1, hInit.2.2.2.2, fun hDisc => ?_⟩
  let bij := Classical.choice hCert.bijection.2.2
  let effIn := boot0EffIn inputs ramTrace envTrace extTrace
  let baseIn := fun j => feedChipBusEnv (envTrace j) (feedChipExtPeriphs (extTrace j) (inputs j))
  have hBasePins : ∀ t < k, SiliconFunctionalPins (baseIn t) := fun t ht =>
    siliconFunctionalPins_feedChipBusEnv (envTrace t) _
      ((siliconFunctionalPins_feedChipExtPeriphs (extTrace t) (inputs t)).mpr (hPins t ht))
  obtain ⟨q0, hRel0, hEq⟩ := hCert.multiClockChip18Equiv a0 (ramTrace 0)
  have hQ0Eq : q0 = unpackSiliconState bij invBit a0 :=
    (unpack_unapplyRMap_of_statesRelated bij invBit hRel0).symm
  subst hQ0Eq
  obtain ⟨_, hStRel, hOutEqK⟩ := hEq baseIn ramTrace k rfl hBasePins
  have hEffEq : effIn = fun j => feedChipRams18 (ramTrace j) (baseIn j) := rfl
  have hQRun : QuartzBoot0ClosedRun (unpackSiliconState bij invBit a0)
      inputs ramTrace envTrace extTrace k := fun t ht => by
    have hs := hSiRun t ht; dsimp only at hs ⊢
    have hOt := hOutEqK t ht; rw [← hEffEq] at hOt; rwa [← hOt] at hs
  have hC := (hCW hQRun).1
  have hUnpK : unpackSiliconState bij invBit (siliconStateAt siliconStep a0 effIn k) =
      qBaochip1xSiliconWrap.stateAt (unpackSiliconState bij invBit a0) effIn k := by
    rw [hEffEq]
    exact unpack_unapplyRMap_of_statesRelated bij invBit (hStRel k (Nat.le_refl k))
  have hNE := hSec.1 hC.pcEntry0 hC.mtvecInRom hDisc hC.to_boot0Steps
  have hPcEq : Boot0.pc32 (stTrace n) =
      CoreBridge.absPc qget((unpackSiliconState bij invBit
        (siliconStateAt siliconStep a0 effIn k)) .vexCore.cpuAclk) := by
    rw [hUnpK]; unfold Boot0.pc32; rw [hC.relEnd.pcEq, pc32_pc64_eq]
  rwa [hPcEq] at hNE

/-! ## 4. Zero-Hypothesis Concrete Non-Vacuity (`k = 2, n = 2` + `Boot0EarlyInitPinWitness`) -/

@[expose] def boot0ConcreteCsrFile : CsrFileRec :=
  { (CsrFileRec.ofQ CsrFile.default) with
      privilege := Arch.VexRiscv.PrivMode.machine
      mstatus   := { (CsrFileRec.ofQ CsrFile.default).mstatus with mie := 1#1 }
      satp      := { mode := 0#1, asid := 0#9, ppn := 0#22 }
      mTrap     := { (CsrFileRec.ofQ CsrFile.default).mTrap with
                       tvecBase := BOOT0_MTVEC_ADDR.extractLsb' 2 30
                       tvecMode := BOOT0_MTVEC_ADDR.extractLsb' 0 2 }
      irqCsrs   := { (CsrFileRec.ofQ CsrFile.default).irqCsrs with
                       mie := 4#3
                       mExtIrqMask := BOOT0_IRQARRAY13_BIT } }

@[expose] def boot0ConcreteCoreUser : CoreUserState :=
  { (CoreUserState.ofQ CoreUserState.qtype.default) with
      csr  := { (CoreUserState.ofQ CoreUserState.qtype.default).csr with
                  control   := 1#2
                  mapLo     := boot0CoreUserMapLo
                  mapHi     := boot0CoreUserMapHi
                  userValue := boot0CoreUserUserVal }
      cam  := { lut          := boot0CoreUserLut
                users        := boot0CoreUserUsers
                fallbackUser := boot0CoreUserFallback }
      pipe := { (CoreUserState.ofQ CoreUserState.qtype.default).pipe with
                  enable1     := 1#1
                  invertPriv1 := 0#1
                  coreuserVex := BOOT0_COREUSER_VEX_BOOT0 } }

@[expose] def boot0ConcreteIrqBank13 : IrqBankState.interp :=
  qupd(IrqBankState.default with
    aclk.csr.edgeTriggered := 0xFFFF#16,
    aclk.csr.polarity := 0xFFFF#16,
    aclk.csr.enable := 0xFFFF#16)

@[expose] def boot0ConcreteTimer0 : CramsocTimerState :=
  { (CramsocTimerState.ofQ CramsocTimerState.qtype.default) with
      csr := { (CramsocTimerState.ofQ CramsocTimerState.qtype.default).csr with
                 load   := 0#32
                 reload := BOOT0_TIMER0_RELOAD
                 en     := 1#1
                 enable := 0#1 } }

@[expose] def boot0ConcreteResetStatus : ResetStatusState :=
  { (ResetStatusState.ofQ ResetStatusState.qtype.default) with
      latchedValue := BOOT0_RESET_PC }

@[expose] def mkConcreteQuartzAtPc (pc : BitVec 32) : Baochip1xState.interp :=
  let q0 := Baochip1xState.default
  let banks' := QVec.modify (irqBanksOf q0) 13 (fun _ => boot0ConcreteIrqBank13)
  qupd(q0 with
    vexCore.cpuAclk.decomp.decodePc := pc,
    vexCore.cpuAclk.csrTrap.file := boot0ConcreteCsrFile.toQ,
    soc.csrSubsys.coreUser := boot0ConcreteCoreUser.toQ,
    soc.csrSubsys.irqBanks := banks',
    soc.csrSubsys.cramsocTimer := boot0ConcreteTimer0.toQ,
    soc.csrSubsys.resetStatus := boot0ConcreteResetStatus.toQ)

/-- Concrete `11,548`-FF `Baochip1xState` at `0x6000_0000` satisfying `Boot0QuartzInitState`,
`Boot0M1InitRegisters`, `NoActiveIrq`, and `Boot0ChipKrakenRel`. -/
@[expose] def boot0ConcreteInitQuartz : Baochip1xState.interp :=
  mkConcreteQuartzAtPc Boot0.PC_ENTRY_TRAMP0

/-- Concrete functional-pin `Baochip1xSiliconWrapIn` with `rst = 0#1`, `aclkPos = 1#1`. -/
@[expose] def boot0ConcreteActiveWrapIn : Baochip1xSiliconWrapIn.interp :=
  qupd(Baochip1xSiliconWrapIn.default with ticks.aclkPos := 1#1)

/-- Concrete `PhysMem` backing `Boot0.boot0ConcreteDmem`. -/
@[expose] def boot0ConcretePhysMem : PhysMem := fun a =>
  match Boot0.boot0ConcreteDmem.get? a with
  | some b => b.toBitVec
  | none   => 0#8

/-- Concrete quiescent `Bao1xBusEnvState` backed by `boot0ConcretePhysMem`. -/
@[expose] def boot0ConcreteBusEnv : Bao1xBusEnvState :=
  Bao1xBusEnvState.init boot0ConcretePhysMem boot0ConcretePhysMem

/-- Concrete `MmioState 32` at `0x6000_0000` with given `mmioLog`, `pc`, and `tick`. -/
@[expose] def mkConcreteMmioState
    (pc : BitVec 32) (log : List (MmioEvent 32)) (tk : Nat) : MmioState 32 where
  mach :=
    { data :=
        { regs := ({} : RegFile 32)
        , dmem := Boot0.boot0ConcreteDmem
        , csrs :=
            { mstatus  := 0x8#32
            , mie      := 0x800#32
            , mtvec    := BOOT0_MTVEC_ADDR
            , mscratch := 0#32
            , mepc     := 0#32
            , mcause   := 0#32
            , mtval    := 0#32
            , mim      := BOOT0_IRQARRAY13_BIT
            , mip      := 0#32 } }
    , pc := Boot0.pc64 pc }
  mmioLog := log
  tick := tk

/-- Concrete initial `MmioState 32` coupled to `boot0ConcreteInitQuartz` (`Boot0ChipKrakenRel`). -/
private def boot0ConcreteInitMmioState : MmioState 32 :=
  mkConcreteMmioState Boot0.PC_ENTRY_TRAMP0 [] 0

theorem mkConcreteQuartzAtPc_m1 (pc : BitVec 32) :
    Boot0M1InitRegisters (mkConcreteQuartzAtPc pc) := by
  have hB13 : QVec.getD IrqBankState.default (irqBanksOf (mkConcreteQuartzAtPc pc)) 13 =
      boot0ConcreteIrqBank13 := rfl
  have hCu : coreUserOf (mkConcreteQuartzAtPc pc) = boot0ConcreteCoreUser :=
    CoreUserState.ofQ_toQ _
  have hTm : cramsocTimerOf (mkConcreteQuartzAtPc pc) = boot0ConcreteTimer0 :=
    CramsocTimerState.ofQ_toQ _
  exact ⟨by rw [hCu]; rfl, by rw [hCu]; rfl, by rw [hCu]; rfl, by rw [hCu]; rfl,
    by rw [hCu]; rfl, by rw [hCu]; rfl, by rw [hCu]; rfl, by rw [hCu]; rfl,
    by rw [hCu]; rfl, by rw [hCu]; rfl, rfl,
    ⟨by rw [hB13]; rfl, by rw [hB13]; rfl, by rw [hB13]; rfl, by rw [hB13]; rfl⟩,
    ⟨by rw [hTm]; rfl, by rw [hTm]; rfl, by rw [hTm]; rfl, by rw [hTm]; rfl⟩⟩

theorem mkConcreteQuartzAtPc_init (pc : BitVec 32) :
    Boot0QuartzInitState (mkConcreteQuartzAtPc pc) := by
  have hRst : resetStatusOf (mkConcreteQuartzAtPc pc) = boot0ConcreteResetStatus :=
    ResetStatusState.ofQ_toQ _
  have hCsrF : qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk.csrTrap.file) =
      boot0ConcreteCsrFile.toQ := rfl
  have hBrEq : csrBridgeOf (mkConcreteQuartzAtPc pc) = csrBridgeOf Baochip1xState.default := rfl
  have hAd0Eq : adapter0Of (mkConcreteQuartzAtPc pc) = adapter0Of Baochip1xState.default := rfl
  have hAd1Eq : adapter1Of (mkConcreteQuartzAtPc pc) = adapter1Of Baochip1xState.default := rfl
  have hBrInv : CsrBridgeHwInv (csrBridgeOf (mkConcreteQuartzAtPc pc)) := by
    rw [hBrEq]
    exact ⟨trivial, rfl, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hAdInv : BothAdaptersHwInv (mkConcreteQuartzAtPc pc) := by
    unfold BothAdaptersHwInv; rw [hAd0Eq, hAd1Eq]
    exact ⟨fun h => absurd h (by decide), trivial, fun h => absurd h (by decide), trivial⟩
  have hMeie : qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk.csrTrap.file.irqCsrs.mie).extractLsb'
      2 1 = 1#1 := by
    change qget((boot0ConcreteCsrFile.toQ) .irqCsrs.mie).extractLsb' 2 1 = 1#1; decide
  have hMim :
      qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk.csrTrap.file.irqCsrs.mExtIrqMask) &&&
        BOOT0_IRQARRAY13_BIT = BOOT0_IRQARRAY13_BIT := by
    change qget((boot0ConcreteCsrFile.toQ) .irqCsrs.mExtIrqMask) &&& BOOT0_IRQARRAY13_BIT =
      BOOT0_IRQARRAY13_BIT; decide
  rcases mkConcreteQuartzAtPc_m1 pc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨hI1, hI2, hI3, hI4⟩, ⟨hT1, hT2, hT3, hT4⟩⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hMeie, hMim,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hI1, hI2, hI3, hI4, hT1, hT2, hT3, hT4,
    ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    rfl, hAdInv, hBrInv, by rw [hRst]; rfl⟩

theorem mkConcreteQuartzAtPc_rel (pc : BitVec 32) (log : List (MmioEvent 32)) (tk : Nat)
    (ext : ExtSocPeriphsState) (hLogRef : M0LogRefines (m0EventsOf log) ext.m0Log) :
    Boot0ChipKrakenRel (mkConcreteQuartzAtPc pc) boot0ConcreteBusEnv ext
      (mkConcreteMmioState pc log tk) := by
  have hCsr : CsrFileRec.ofQ qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk.csrTrap.file) =
      boot0ConcreteCsrFile := CsrFileRec.ofQ_toQ _
  have hRegs : regsAgree32
      (qvecGet (cpuRegFile qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk)).2.2.1)
      (mkConcreteMmioState pc log tk).mach.data.regs := by
    intro r
    have h0 : (mkConcreteMmioState pc log tk).mach.data.regs.get r = 0#32 := by cases r <;> rfl
    have hRf : cpuRegFile qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk) =
        cpuRegFile qget(Baochip1xState.default .vexCore.cpuAclk) := rfl
    have hHw : ∀ i : Fin 32,
        qvecGet (cpuRegFile qget(Baochip1xState.default .vexCore.cpuAclk)).2.2.1 i = 0#32 := by
      decide
    rw [hRf, h0, hHw]
  have hMem : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk))
        boot0ConcreteBusEnv.extMem)
      (mkConcreteMmioState pc log tk).mach.data.dmem := by
    have hDbus : cpuDbusAxi qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk) =
        cpuDbusAxi qget(Baochip1xState.default .vexCore.cpuAclk) := rfl
    rw [hDbus, applyPendingDbusWrites_idle _ _ rfl rfl]
    intro a b hg
    change Boot0.boot0ConcreteDmem.get? a = some b at hg
    change (match Boot0.boot0ConcreteDmem.get? a with | some b => b.toBitVec | none => 0#8) =
      b.toBitVec
    rw [hg]
  have hCsrsEq0 : (mkConcreteMmioState pc log tk).mach.data.csrs =
      boot0ConcreteInitMmioState.mach.data.csrs := rfl
  have hCsrsAgree : csrsAgree32 qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk.csrTrap.file)
      (mkConcreteMmioState pc log tk).mach.data.csrs := by
    rw [hCsrsEq0]
    refine ⟨by rw [hCsr]; rfl, by rw [hCsr]; rfl, by rw [hCsr]; decide, by rw [hCsr]; decide,
      by rw [hCsr]; decide, by rw [hCsr]; decide, by rw [hCsr]; rfl, by rw [hCsr]; rfl,
      by rw [hCsr]; decide, by rw [hCsr]; rfl, by rw [hCsr]; rfl, by rw [hCsr]; decide,
      by decide, by decide, by decide⟩
  have hNoIrq : NoActiveIrq qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk.csrTrap) := by
    have hC1 : CsrFileRec.ofQ qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk.csrTrap).1 =
        boot0ConcreteCsrFile := hCsr
    exact ⟨by rw [hC1]; rfl, rfl, Or.inl (by rw [hC1]; decide), Or.inr (by rw [hC1]; decide),
      by rw [hC1]; rfl, by rw [hC1]; rfl, by rw [hC1]; rfl⟩
  have hInit := mkConcreteQuartzAtPc_init pc
  have hAbsPc : CoreBridge.absPc qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk) = pc := by
    have hSnap : CoreBridge.pipePcSnapshotOf qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk) =
        { wbValid := false, hadException := false, excValids := 0#4, memValid := false,
          exValid := false, libPcValids := 0#3, wbPc := 0#32, memPc := 0#32, exPc := 0#32,
          decodePc := pc } := rfl
    rw [CoreBridge.absPc, hSnap]
    simp [absPcFromPipe]
  exact ⟨hRegs, hMem, Boot0.bao1xBoot0_endToEnd_nonvacuity_witness.1, by rw [hAbsPc]; rfl,
    hCsrsAgree, hNoIrq, hLogRef,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩


end -- public section

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
