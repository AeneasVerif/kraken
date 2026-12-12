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
# Baochip-1x `11,548`-FF Silicon End-to-End Composition for Official `v0.10.0` `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Bao1xBoot0SiliconRefines`)

Top-level Milestone 2B composition uniting:
- `CoreCsrBridge` & `CoreMModeRefines` (`csrsAgree32`, `NoActiveIrq`, Zicsr/trap/`MRET` unit
  bridges, live `CoreBusStep` M-mode refinement),
- `SocStepView` (single-peel `qCramAxiSoc_step_view`, `boot0SceramWord`, `m0EventsOf`,
  `M0EventRefines`/`M0LogRefines` supporting 8-bit `LBU` / 16-bit `LHU` / 32-bit `LW` M0 reads,
  `M0LogBackedByPins`, `ExtPeriphsDrained`, `M0NoClobberAfterInit`,
  `extHwInit_and_periphs_of_earlyInit`, and re-exported `Boot0QuartzInit` + `MmioFabricBridge`),
- `Verify.Boot0.Bao1xBoot0EndToEnd` (official `93,296`-byte `v0.10.0` `bao1x-boot0.img`
  `EarlyInitComplete`, whole-binary CFG non-escape, `validate_image` under trace-specific
  `SigCheckRunContract`, `erase_secrets`, `rust_entry`, SHA-512 KAT, 13 `COMBOHASH` tables,
  RFC 8032 Ed25519ph + burned-in root keys, and kernel-proved `v0.10.0` SHA-512 digests).

Audit R86 & R92 hardened:
- `Boot0ChipKrakenRel.m0LogRefines : M0LogRefines (m0EventsOf st.mmioLog) ext.m0Log` admits real
  `v0.10.0` `bao1x-boot0.img` 8-bit `LBU` / 16-bit aligned `LHU` M0 reads over 32-bit AXI4-Lite M0
  reads while preserving all `.write` events 1:1; `SocStepView.M0LogBackedByPins` requires pin
  backing for ALL M0 read/write widths (8/16/32-bit) with lane-aligned `ValidRiscvWriteLane`;
- `Boot0QuartzTraceCoupled` requires `SiliconFunctionalPins`, `QuartzBoot0ClosedRun`, monotone
  per-cycle `Boot0ChipKrakenRel` (`relAt t` for all `t ≤ k`), and commits bound to `tickToCycle`,
  `extMipFn` (`extIrqPending`), and in-window (`stepOfCycle c = i`, `c ≤ t`) address-matched M1
  `qCsrSubsys` / `adapter1` readback (`readRsp`, `arSel`, `mRready`, `mAr.addr`, `csrSubsysDatR`);
- Headlines 1, 2, AND 3 ALL derive **`regsMatch`** from `QuartzBoot0ClosedRun` + empty initial
  `m0Log` + lane-aligned `ValidRiscvM0Writes` / `ValidRiscvM0WritesSilicon` (NEVER assumed in
  `Boot0EarlyInitPinWitness`!);
- Headline 3 binds `env := extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read` across all
  silicon and Boot0 conjuncts (clearly distinguishing CEC-transferred silicon properties vs
  `Bao1xBoot0EndToEnd` properties on that hardware-backed `env`);
- `boot0_trampoline_k2_n2_coupled` starts from `boot0ConcreteTramp0Quartz` satisfying
  `CoreBareMModeInv` (incl. `coreInvConcrete.holds`), POR CSRs (`mstatus = 0x1900`), and exact
  `bao1x-boot0.img` `jal x0` slices in WB/MEM, draining those two pre-loaded stages across 2 live
  `aclkPos = 1#1` cycles (`0x6000_0000 → 0x6000_0300 → 0x6000_0400`) in lockstep with `Boot0Step`
  (honestly scoped: does NOT claim an unproved POR-to-trampoline ICache fetch/decode prefix); and
- `baochip1xSilicon_boot0_closedRun_nonvacuity` explicitly labels `boot0EarlyInit_witness_bundle`
  as a standalone synthetic bus-model pin-replay witness while surfacing real active-clock
  `qBaochip1xSiliconWrap` POR reset, active-clock `k = 2, n = 2` trampoline drain,
  `m0EventRefines_lbu_nonvacuous`, `coreMModeRefines_nonvacuous`, and `Bao1xBoot0EndToEnd`. -/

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

private def boot0ConcreteCsrFile : CsrFileRec :=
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

private def boot0ConcreteCoreUser : CoreUserState :=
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

private def boot0ConcreteIrqBank13 : IrqBankState.interp :=
  qupd(IrqBankState.default with
    aclk.csr.edgeTriggered := 0xFFFF#16,
    aclk.csr.polarity := 0xFFFF#16,
    aclk.csr.enable := 0xFFFF#16)

private def boot0ConcreteTimer0 : CramsocTimerState :=
  { (CramsocTimerState.ofQ CramsocTimerState.qtype.default) with
      csr := { (CramsocTimerState.ofQ CramsocTimerState.qtype.default).csr with
                 load   := 0#32
                 reload := BOOT0_TIMER0_RELOAD
                 en     := 1#1
                 enable := 0#1 } }

private def boot0ConcreteResetStatus : ResetStatusState :=
  { (ResetStatusState.ofQ ResetStatusState.qtype.default) with
      latchedValue := BOOT0_RESET_PC }

private def mkConcreteQuartzAtPc (pc : BitVec 32) : Baochip1xState.interp :=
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
def boot0ConcreteInitQuartz : Baochip1xState.interp :=
  mkConcreteQuartzAtPc Boot0.PC_ENTRY_TRAMP0

/-- Concrete functional-pin `Baochip1xSiliconWrapIn` with `rst = 0#1`, `aclkPos = 1#1`. -/
def boot0ConcreteActiveWrapIn : Baochip1xSiliconWrapIn.interp :=
  qupd(Baochip1xSiliconWrapIn.default with ticks.aclkPos := 1#1)

/-- Concrete `PhysMem` backing `Boot0.boot0ConcreteDmem`. -/
def boot0ConcretePhysMem : PhysMem := fun a =>
  match Boot0.boot0ConcreteDmem.get? a with
  | some b => b.toBitVec
  | none   => 0#8

/-- Concrete quiescent `Bao1xBusEnvState` backed by `boot0ConcretePhysMem`. -/
def boot0ConcreteBusEnv : Bao1xBusEnvState :=
  Bao1xBusEnvState.init boot0ConcretePhysMem boot0ConcretePhysMem

/-- Concrete `MmioState 32` at `0x6000_0000` with given `mmioLog`, `pc`, and `tick`. -/
private def mkConcreteMmioState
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

private def boot0ConcreteIdleCrossbar : CrossbarState.qtype.interp :=
  let mR : CrossbarWrMasterState.qtype.interp :=
    qupd(CrossbarWrMasterState.qtype.default with own.wSelectNew := 1#1)
  qupd(CrossbarState.qtype.default with wr.masters := qv3 mR mR mR)

private def boot0TrampCsrFile : CsrFileRec :=
  { (CsrFileRec.ofQ CsrFile.default) with
      privilege := Arch.VexRiscv.PrivMode.machine
      mstatus   := { (CsrFileRec.ofQ CsrFile.default).mstatus with
                       mpp := Arch.VexRiscv.PrivMode.machine
                       spp := 1#1 }
      satp      := { mode := 0#1, asid := 0#9, ppn := 0#22 }
      mTrap     := { (CsrFileRec.ofQ CsrFile.default).mTrap with
                       tvecBase := BOOT0_RESET_PC.extractLsb' 2 30
                       tvecMode := 0#2 } }

private def boot0TrampKrakenCsrs : Kraken.RISCV.CsrFile 32 :=
  { mstatus := 0x0000_1900#32, mtvec := BOOT0_RESET_PC }

private def mkTrampMmioState (pc : BitVec 32) (tk : Nat) : MmioState 32 where
  mach := { data := { regs := ({} : RegFile 32), dmem := Boot0.boot0ConcreteDmem,
                      csrs := boot0TrampKrakenCsrs }
          , pc := Boot0.pc64 pc }
  mmioLog := []
  tick := tk

/-- Concrete `11,548`-FF `Baochip1xState` at Boot0 entry `absPc = 0x6000_0000` satisfying
`CoreBareMModeInv` (incl. `coreInvConcrete.holds`: post-flush ICache/DCache with `loaderWays = 1#4`
and `flushCounter = 0x80#8`, `dbusAxi.forkAddrEn = forkDataEn = 1#1`), POR-reset CSRs
(`mtvec = 0x6000_0000`, `mstatus = 0x1900` with `mpp = 3, spp = 1`, M-mode, `satp = 0`), idle SoC
crossbar/adapters, and the exact `sliceWbInst`/`sliceMemInst` slices of `bao1x-boot0.img`'s two
entry `jal x0` instructions (`0x3000_006f` in WB at `0x6000_0000`, `0x1000_006f` in MEM at
`0x6000_0300`, `PC_START` in decode). Scope: `boot0_trampoline_k2_n2_coupled` drains these two
pre-loaded WB/MEM stages across 2 live `aclkPos = 1#1` cycles of `qBaochip1xSiliconWrap` (does NOT
prove a POR-to-trampoline ICache fetch/decode prefix from `bao1x-boot0.img`). -/
def boot0ConcreteTramp0Quartz : Baochip1xState.interp :=
  let wbCtrl : StageRegs.WbCtrlRec := ⟨EnvCtrl.none.toQ, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1⟩
  let ft : Fetch.FetchStateRec :=
    { pcReg := Boot0.PC_START, inc := 0#1, booted := 1#1, s1InValid := 0#1, s2Valid := 0#1,
      s2Pc := Boot0.PC_START }
  let dec : Fetch.DecompStateRec :=
    { decodePc := Boot0.PC_START, bufData := 0#16, bufValid := 0#1, bufValidLatch := 0#1,
      throw2Latch := 0#1, throw2Reg := 0#1 }
  let mem : StageRegs.MemStageRec :=
    { valid := 1#1, pc := Boot0.PC_ENTRY_TRAMP1, inst := ⟨0#2, 1#2, 0#2, 0#3, 0#5⟩,
      ctrl := ⟨wbCtrl, 0#1, 0#1, 0#1, ShiftCtrl.disable.toQ⟩, rs1 := 0#32, branchDo := 0#1,
      rfData := 0#32, storeData := 0#32, shiftRight := 0#32, branchCalcHi31 := 0#31 }
  let wb : StageRegs.WbStageRec :=
    { valid := 1#1, pc := Boot0.PC_ENTRY_TRAMP0, inst := ⟨3#2, 0#3, 0#5⟩, ctrl := wbCtrl,
      rfData := 0#32, storeData := 0#32 }
  let stgs : StageRegs.PipeStagesStateRec :=
    ⟨StageRegs.ExStageRec.ofQ (QType.default _), mem, wb, ⟨0#1, 0#1⟩⟩
  let rf : RegFile.RegFileStateRec := ⟨0#1, ⟨0#1, 0#5, 0#32⟩, QVec.replicate 32 0#32⟩
  let ic : ICache.ICacheStateRec :=
    ⟨ICache.ICacheDecodeStateRec.ofQ (QType.default _),
      ⟨0#1, 0#27, 0#1, 0#1, 0x80#8, 1#1, 0#1, 0#2, 0#2⟩⟩
  let dc : DataCache.DataCacheStateRec :=
    ⟨DataCache.DCacheStageARec.ofQ (QType.default _),
      DataCache.DCacheMmuRspRec.ofQ (QType.default _),
      DataCache.DCacheStageBRec.ofQ (QType.default _),
      ⟨0#32, 0#1, 0#1, 0x80#8, 0#1, 0#1, 0#1, 0#1, 0#3, 1#4, 0#1, 0#1⟩⟩
  let axi : DbusAxi.DbusAxiStateRec :=
    ⟨DbusAxi.DbusCmdStageRec.ofQ (QType.default _), DbusAxi.DbusCmdStageRec.ofQ (QType.default _),
      0#3, 0#1, 1#1, 1#1, DbusAxi.DbusRspRec.ofQ (QType.default _)⟩
  let cpu0 : CpuAclkState.interp :=
    (ft.toQ, dec.toQ, stgs.toQ, rf.toQ, QType.default _, QType.default _,
     (boot0TrampCsrFile.toQ, (CsrTrap.CsrMicroRec.ofQ (QType.default _)).toQ, ()),
     QType.default _, ic.toQ, dc.toQ, axi.toQ, ())
  qupd(Baochip1xState.default with
    vexCore.cpuAclk := cpu0,
    soc.crossbar := boot0ConcreteIdleCrossbar,
    soc.csrSubsys.resetStatus := boot0ConcreteResetStatus.toQ)

private theorem mkConcreteQuartzAtPc_m1 (pc : BitVec 32) :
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

private theorem mkConcreteQuartzAtPc_init (pc : BitVec 32) :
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

private theorem mkConcreteQuartzAtPc_rel (pc : BitVec 32) (log : List (MmioEvent 32)) (tk : Nat)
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

/-! ### 4a. Active-Clock (`aclkPos = 1#1`) Full-Chip `11,548`-FF Trampoline Helpers (`<= std3`) -/

private theorem bindQFns_elim_tramp {A B C D : QType}
    (f : QFns QType.interp QType.interpFn A B)
    (body : (A.interp → B.interp) → QFns QType.interp QType.interpFn C D)
    {x : C.interp} {P : D.interp → Prop}
    (h : ∀ g : A.interp → B.interp, P ((body g).interp x)) :
    P ((bindQFns f body).interp x) := by
  rw [FastWf.bindQFns_interp]; exact h f.interp

private theorem stepCpuAclk_dbgTap_execEbreak_eq (cpu : Core.CpuAclkState.interp)
    (inp : Core.CpuAclkIn.interp) :
    qget((Core.combEval Core.stepCpuAclk (cpu, inp)) .dbgTap.pipe.execEbreak) =
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.ctrl.doEbreak := by
  change (Core.combEval Core.stepCpuAclk (cpu, inp)).2.2.1.2.1.1 = _
  dsimp only [Core.combEval, Core.stepCpuAclk]
  let P : CpuAclkStepOut.interp → Prop := fun o =>
    o.2.2.1.2.1.1 = (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.ctrl.doEbreak
  change P _
  repeat (apply bindQFns_elim_tramp; intro _)
  rfl

private theorem stepDebugAclk_buf0_eq (st : Debug.DebugAclkState.interp)
    (inp : Debug.DebugAclkIn.interp) :
    qget((Core.combEval Debug.stepDebugAclk (st, inp)).1 .jtagAclk.flowCcDst.buf0) =
      qget(inp.flowCcSrc.target) := by
  rcases st with ⟨plug, sysDbg, ⟨⟨b0, b1, hit, mV, mP, ⟨⟩⟩, rsp, ⟨⟩⟩, inj, ⟨⟩⟩
  rcases inp with ⟨rst, dbgRst, ⟨srcTgt, srcDat, ⟨⟩⟩, core, decStuck, decFiring, ⟨⟩⟩
  rfl

private theorem vexCore_buf0_split (v : VexCoreState.interp) :
    qget(v.debugAclk.jtagAclk.flowCcDst.buf0) =
      qget((qget(v.debugAclk)) .jtagAclk.flowCcDst.buf0) := rfl

private theorem qVexRiscvCore_aclk1_buf0_eq (st : VexCoreState.interp) (inp : VexCoreIn.interp)
    (hTick : qget(inp.ticks.tickAclkPos) = 1#1) :
    qget((qVexRiscvCore.stepFn st inp).1 .debugAclk.jtagAclk.flowCcDst.buf0) =
      qget(st.jtagTckPos.flowCcSrc.target) := by
  rcases st with ⟨cpuSt, dbgSt, ⟨tapS, fccSrc, jtRest⟩, ⟨tdoReg, ⟨⟩⟩, ⟨⟩⟩
  rcases inp with ⟨⟨tP, tN, aP, ⟨⟩⟩, rst, dRst, rv, irq, jt, ib, db, sr, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hTick; subst hTick
  have hStep := CoreBridge.qVexRiscvCore_stepFn_eq
    (cpuSt, dbgSt, (tapS, fccSrc, jtRest), (tdoReg, ()), ())
    ((tP, tN, 1#1, ()), rst, dRst, rv, irq, jt, ib, db, sr, ())
  dsimp only [QPath.get, QType.structGetAt] at hStep
  have hAux : ∀ (cpuOut : Core.CpuAclkStepOut.interp),
      let (_, _, dbgTap, decStuck, decFiring, ()) := cpuOut
      qget((Core.combEval Debug.stepDebugAclk
        (dbgSt, (rst, dRst, fccSrc, dbgTap, decStuck, decFiring, ()))).1
        .jtagAclk.flowCcDst.buf0) = qget(fccSrc.target) :=
    fun ⟨_, _, dbgTap, decStuck, decFiring, ⟨⟩⟩ =>
      stepDebugAclk_buf0_eq dbgSt (rst, dRst, fccSrc, dbgTap, decStuck, decFiring, ())
  have hRes := hAux (Core.combEval Core.stepCpuAclk
    (cpuSt, (rst, rv, irq, ib, db, sr, Core.combEval Debug.debugAclkMooreOut dbgSt, tdoReg, ())))
  rw [vexCore_buf0_split, hStep]
  simp only [show ((1#1 : BitVec 1) != 0#1) = true by rfl, ↓reduceIte]
  exact hRes

private theorem dbusAxiFullOut_idle_valids0 (st : DbusAxi.DbusAxiState.interp)
    (hS2m : qget(st.s2m.valid) = 0#1) :
    let _o := Core.combEval DbusAxi.dbusAxiFullOut st
    qget(_o.axiAw.valid) = 0#1 ∧ qget(_o.axiW.valid) = 0#1 ∧ qget(_o.axiAr.valid) = 0#1 := by
  rcases st with ⟨m2s, ⟨sV, sP, ⟨⟩⟩, pw, ib, fa, fd, rsp, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hS2m; subst hS2m
  exact ⟨by change (((0#1 &&& _) &&& _) &&& _) = 0#1; simp,
    by change ((0#1 &&& _) &&& _) = 0#1; simp,
    by change (((0#1 &&& _) &&& _) &&& _) = 0#1; simp⟩

private structure TrampCpuInv (cpu : Core.CpuAclkState.interp)
    (wbV memV : BitVec 1) (wbPc memPc : BitVec 32) : Prop where
  s2V0      : (Fetch.FetchStateRec.ofQ (cpuFetch cpu)).s2Valid = 0#1
  decPcEq   : (Fetch.DecompStateRec.ofQ (cpuDecomp cpu)).decodePc = Boot0.PC_START
  exV0      : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.valid = 0#1
  exEb0     : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).ex.ctrl.doEbreak = 0#1
  memV_eq   : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).mem.valid = memV
  memInfo   : memV = 1#1 →
                let m := (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).mem
                m.pc = memPc ∧ m.branchDo = 0#1 ∧ m.ctrl.isDiv = 0#1 ∧ m.ctrl.isCsr = 0#1 ∧
                m.ctrl.shiftCtrl = ShiftCtrl.disable.toQ ∧ m.ctrl.wb.rfWe = 0#1 ∧
                m.ctrl.wb.memEn = 0#1 ∧ m.ctrl.wb.envCtrl = EnvCtrl.none.toQ
  wbV_eq    : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.valid = wbV
  wbInfo    : wbV = 1#1 →
                let w := (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb
                w.pc = wbPc ∧ w.ctrl.rfWe = 0#1 ∧ w.ctrl.memEn = 0#1 ∧
                w.ctrl.envCtrl = EnvCtrl.none.toQ
  ptwSh0    : qget((cpuStages cpu) .ptwShare.mem) = 0#1 ∧ qget((cpuStages cpu) .ptwShare.wb) = 0#1
  bootClr0  : (RegFile.RegFileStateRec.ofQ (cpuRegFile cpu)).bootX0Clr = 0#1
  regsZero  : qvecGet (cpuRegFile cpu).2.2.1 = fun _ => 0#32
  csrsEq    : csrsAgree32 (cpuCsrTrap cpu).1 boot0TrampKrakenCsrs
  noIrq     : NoActiveIrq (cpuCsrTrap cpu)
  extPrev0  : (CsrFileRec.ofQ (cpuCsrTrap cpu).1).irqCsrs.extIrqPending = 0#32
  mie0      : (CsrFileRec.ofQ (cpuCsrTrap cpu).1).mstatus.mie = 0#1
  sie0      : (CsrFileRec.ofQ (cpuCsrTrap cpu).1).mstatus.sie = 0#1
  hadExc0   : qget((cpuCsrTrap cpu) .micro.excPipe.hadException) = 0#1
  excV0     : qget((cpuCsrTrap cpu) .micro.excPipe.excValids) = 0#4
  pend0     : qget((cpuCsrTrap cpu) .micro.pendingIrq.valid) = 0#1
  ptwIdle   : qget((cpuMmu cpu) .ptw.state) = 0#3
  m2sV0     : qget((cpuDbusAxi cpu) .m2s.valid) = 0#1
  s2mV0     : qget((cpuDbusAxi cpu) .s2m.valid) = 0#1

private theorem tramp_stageRegsNext_step (st : StageRegs.PipeStagesState.interp)
    (arb : StageRegs.StageArbCtrlRec.qtype.interp) (dp : StageRegs.StageDatapathIn.interp)
    (hEx0 : st.1.1 = 0#1) (hExEb0 : (StageRegs.ExStageRec.ofQ st.1).ctrl.doEbreak = 0#1)
    (hPtwM0 : st.2.2.2.1.1 = 0#1) (hDecV0 : arb.1 = 0#1)
    (hMemSt0 : arb.2.2.2.2.2.1 = 0#1)
    (hWbSt0 : arb.2.2.2.2.2.2.2.2.1 = 0#1) (hMemMv1 : arb.2.2.2.2.2.2.1 = 1#1)
    (hWbExc0 : arb.2.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hDecEb0 : (StageRegs.ExCtrlRec.ofQ dp.2.2.2.1).doEbreak = 0#1)
    (hPtw0 : dp.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    let r := (StageRegs.qStageRegsStep.stepFn st (0#1, arb, dp, ())).1
    let p' := StageRegs.PipeStagesStateRec.ofQ r
    let m0 := (StageRegs.PipeStagesStateRec.ofQ st).mem
    p'.ex.valid = 0#1 ∧ p'.ex.ctrl.doEbreak = 0#1 ∧ p'.mem.valid = 0#1 ∧
    p'.wb.valid = m0.valid ∧ p'.wb.pc = m0.pc ∧ p'.wb.ctrl = m0.ctrl.wb ∧
    qget(r.ptwShare.mem) = 0#1 ∧ qget(r.ptwShare.wb) = 0#1 := by
  rcases st with ⟨⟨eV, ePc, eInst, eRvc, eCtrl, eR1, eR2, ⟨⟩⟩,
    ⟨mV, mPc, mInst, mCtrl, mR1, mBr, mRf, mSd, mSh, mBc, ⟨⟩⟩, wb, ⟨pM, pW, ⟨⟩⟩, ⟨⟩⟩
  rcases arb with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, ⟨⟩⟩
  rcases dp with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, ⟨⟩⟩
  dsimp only at hEx0 hPtwM0 hDecV0 hMemSt0 hWbSt0 hMemMv1 hWbExc0 hPtw0
  subst hEx0; subst hPtwM0; subst hDecV0; subst hMemSt0; subst hWbSt0
  subst hMemMv1; subst hWbExc0; subst hPtw0
  dsimp only [StageRegs.PipeStagesStateRec.ofQ, StageRegs.ExStageRec.ofQ, StageRegs.ExCtrlRec.ofQ,
    StageRegs.MemStageRec.ofQ, StageRegs.MemCtrlRec.ofQ, StageRegs.WbStageRec.ofQ,
    StageRegs.WbCtrlRec.ofQ, StageRegs.qStageRegsStep, QSeqModule.stepFn, mkSeq,
    StageRegs.stageRegsNext, StageRegs.sliceWbInst, StageRegs.PipeStagesState,
    StageRegs.PipeStagesStateRec.qtype, StageRegs.ExStage, StageRegs.ExStageRec.qtype,
    StageRegs.ExCtrl, StageRegs.ExCtrlRec.qtype, StageRegs.MemStage, StageRegs.MemStageRec.qtype,
    StageRegs.WbStage, StageRegs.WbStageRec.qtype, StageRegs.WbCtrl, StageRegs.WbCtrlRec.qtype,
    StageRegs.PtwDbusShare, StageRegs.PtwDbusShareRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse]
  rcases bv1_cases a3 with rfl | rfl
  · simp only [show (0#1 != 0#1) = false by decide,
      show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide,
      show (BitVec.ofBool (0#1 == 0#1) &&& BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide,
      bv1_zero_and, bv1_and_zero, bv1_and_one, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hDecEb0, trivial, trivial, trivial, rfl, trivial, trivial⟩
  · simp only [show (0#1 != 0#1) = false by decide,
      show (BitVec.ofBool (1#1 == 0#1) != 0#1) = false by decide,
      show (BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide,
      show (BitVec.ofBool (0#1 == 0#1) &&& BitVec.ofBool (0#1 == 0#1) != 0#1) = true by decide,
      bv1_zero_and, bv1_and_zero, bv1_and_one, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hExEb0, trivial, trivial, trivial, rfl, trivial, trivial⟩

private theorem fourStageArb_tramp_spec
    (decHi decHo decFi decFn decSr exHi exFi exFn exSr memV wbV : BitVec 1) :
    let o := PipeArb.fourStageArb.eval
      (0#1, (0#1, decHi, decHo, decFi, decFn, decSr, ()),
       (0#1, exHi, 0#1, exFi, exFn, exSr, ()),
       (memV, 0#1, 0#1, 0#1, 0#1, 0#1, ()),
       (wbV, 0#1, 0#1, 0#1, 0#1, 0#1, ()), ())
    o.1.2.2.2.2.2.1 = 0#1 ∧ o.2.2.2.1.2.2.2.1 = 0#1 ∧
    o.2.2.1.2.2.2.1 = 0#1 ∧ o.2.2.1.2.2.2.2.1 = 1#1 := by
  dsimp only [QCombModule.eval, PipeArb.fourStageArb, mkCombE, PipeArb.fourStageArbBody,
    PipeArb.FourStageArbOut, PipeArb.FourStageArbOutRec.qtype,
    PipeArb.StageControl, PipeArb.StageControlRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
  simp

private theorem dbusAxiNext_idle_preserved (axi : DbusAxi.DbusAxiState.interp)
    (aIn : DbusAxi.DbusAxiIn.interp) (hM0 : qget(axi.m2s.valid) = 0#1)
    (hS0 : qget(axi.s2m.valid) = 0#1) (hC0 : aIn.1 = 0#1) :
    qget((DbusAxi.dbusAxiNext.eval (0#1, axi, aIn)) .m2s.valid) = 0#1 ∧
    qget((DbusAxi.dbusAxiNext.eval (0#1, axi, aIn)) .s2m.valid) = 0#1 := by
  rcases axi with ⟨⟨mV, mP, ⟨⟩⟩, ⟨sV, sP, ⟨⟩⟩, pw, ib, fa, fd, rsp, ⟨⟩⟩
  rcases aIn with ⟨cV, cP, awR, wR, bV, arR, rV, rRp, rD, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hM0 hS0 hC0
  subst hM0; subst hS0; subst hC0
  dsimp only [QCombModule.eval, mkCombE, DbusAxi.dbusAxiNext, DbusAxi.dbusAxiNextBody,
    DbusAxi.haltWhen, DbusAxi.stepFork2, DbusAxi.stepM2sPipe, DbusAxi.stepS2mPipe,
    DbusAxi.DbusAxiState, DbusAxi.DbusAxiStateRec.qtype,
    DbusAxi.DbusCmdStage, DbusAxi.DbusCmdStageRec.qtype,
    DbusAxi.DbusRsp, DbusAxi.DbusRspRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
  simp

private theorem tramp_decompNext_pc_hold (dc : Fetch.DecompState.interp) (rvc : BitVec 32)
    (dIn : Fetch.DecompStepIn.interp) (hJmp0 : qget(dIn.jumpValid) = 0#1)
    (hFire0 : qget(dIn.decIsFiring) = 0#1) :
    (Fetch.DecompStateRec.ofQ (Fetch.qDecompStep.stepFn dc (0#1, rvc, dIn, ())).1).decodePc =
      (Fetch.DecompStateRec.ofQ dc).decodePc := by
  rcases dc with ⟨dPc, bD, bV, bVL, t2L, t2R, ⟨⟩⟩
  rcases dIn with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hJmp0 hFire0
  subst hJmp0; subst hFire0
  dsimp only [Fetch.DecompStateRec.ofQ, Fetch.qDecompStep, QSeqModule.stepFn, mkSeq,
    Fetch.decompNext, Fetch.DecompState, Fetch.DecompStateRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
  simp only [show (0#1 != 0#1) = false by decide, bv1_zero_and, Bool.false_eq_true, ↓reduceIte]

private def ramsOfCpuIn (inp : Core.CpuAclkIn.interp) : CacheRams16 :=
  { icacheBanks := fun w => { mem := fun _ => 0#64, rdReg := qvec4Get inp.2.2.2.2.2.1.1 w }
  , icacheTags  := fun w => { mem := fun _ => 0#22, rdReg := qvec4Get inp.2.2.2.2.2.1.2.1 w }
  , dcacheTags  := fun w =>
      { mem := fun _ => 0#22, rdReg := qvec4Get inp.2.2.2.2.2.1.2.2.1.2.1 w }
  , dcacheData  := fun w =>
      { mem := fun _ => 0#32, rdReg := qvec4Get inp.2.2.2.2.2.1.2.2.1.1 w } }

private theorem feedRamsToCpuAclk_ramsOf (inp : Core.CpuAclkIn.interp) :
    feedRamsToCpuAclk (ramsOfCpuIn inp) inp = inp := by
  rcases inp with ⟨r, rv, ei, ib, db, ⟨icB, icT, ⟨dcD, dcT, ⟨⟩⟩, ⟨⟩⟩, dm, jt, ⟨⟩⟩
  rcases icB with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
  rcases icT with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩⟩
  rcases dcD with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩
  rcases dcT with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩
  rfl

private theorem tramp_fetchNext_s2V0 (ft : Fetch.FetchState.interp) (rvc : BitVec 32)
    (fIn : Fetch.FetchStepIn.interp) (hS1V0 : ft.2.2.2.1 = 0#1)
    (hS2V0 : ft.2.2.2.2.1 = 0#1) (hRedo0 : fIn.2.2.2.2.2.2.2.2.2.1 = 0#1)
    (hJmp0 : fIn.2.2.2.2.2.2.2.2.2.2.1 = 0#1) :
    (Fetch.FetchStateRec.ofQ (Fetch.qFetchStep.stepFn ft (0#1, rvc, fIn, ())).1).s2Valid = 0#1 := by
  rcases ft with ⟨_, inc, pr, s1, s2, s2p, ⟨⟩⟩
  rcases fIn with ⟨_, _, _, _, _, _, _, _, _, i10, i11, _, ⟨⟩⟩
  dsimp only at hS1V0 hS2V0 hRedo0 hJmp0; subst hS1V0; subst hS2V0; subst hRedo0; subst hJmp0
  dsimp only [Fetch.FetchStateRec.ofQ, Fetch.qFetchStep, QSeqModule.stepFn, mkSeq,
    Fetch.fetchNext, Fetch.nextPc, Fetch.FetchState, Fetch.FetchStateRec.qtype,
    QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, QPath.upd,
    QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct,
    QExpr.btrue, QExpr.bfalse]
  simp only [show (0#1 != 0#1) = false by decide, bv1_zero_and, bv1_and_zero,
    Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private theorem tramp_cpu_step (cpu : Core.CpuAclkState.interp) (inp : Core.CpuAclkIn.interp)
    (wbV memV : BitVec 1) (wbPc memPc : BitVec 32)
    (hInv : TrampCpuInv cpu wbV memV wbPc memPc)
    (hS1 : (Fetch.FetchStateRec.ofQ (cpuFetch cpu)).s1InValid = 0#1 ∨ memV = 0#1)
    (hRst : qget(inp.rst) = 0#1) (hExt0 : qget(inp.extIrq) = 0#32)
    (hDbg : DebugMooreQuiescent qget(inp.dbgMoore)) :
    let cpuN := (Core.combEval Core.stepCpuAclk (cpu, inp)).1
    (memV = 1#1 → TrampCpuInv cpuN memV 0#1 memPc 0#32) ∧
    (memV = 0#1 →
      (Fetch.DecompStateRec.ofQ (cpuDecomp cpuN)).decodePc = Boot0.PC_START ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).ex.valid = 0#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).mem.valid = 0#1 ∧
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).wb.valid = 0#1 ∧
      qvecGet (cpuRegFile cpuN).2.2.1 = (fun _ => 0#32) ∧
      csrsAgree32 (cpuCsrTrap cpuN).1 boot0TrampKrakenCsrs ∧
      NoActiveIrq (cpuCsrTrap cpuN) ∧
      qget((cpuCsrTrap cpuN) .micro.excPipe.hadException) = 0#1 ∧
      qget((cpuCsrTrap cpuN) .micro.excPipe.excValids) = 0#4 ∧
      qget((cpuDbusAxi cpuN) .m2s.valid) = 0#1 ∧
      qget((cpuDbusAxi cpuN) .s2m.valid) = 0#1) := by
  intro cpuN
  have hCpuN : cpuN = (cpuAclkStepFn cpu inp).1 := rfl
  obtain ⟨v⟩ := CoreCpuStepView.stepCpuAclk_canonView cpu inp
  rcases v.hW1 with ⟨hAxiOut, hDcWbV, hDcComb, hCsrE, hCsrEIn, hMmuComb, hMmuLIn⟩
  rcases v.hW2 with ⟨_, _, hIbusCls, hStitch, _, _, hWbOut⟩
  rcases v.hW3 with ⟨hWbCom, _, _, _, hArbOut, hJumpOut, _, _, _, _, hForceDp, _, _⟩
  rcases v.hJmpDet with ⟨hJ1, hJ21, _, hJ221, hJ2221, hJ2222⟩
  rcases v.hW4Front with ⟨hFtN, hDecN, _, hFIn, hDIn, _⟩
  rcases v.hW4Pipe with ⟨hStgN, hStgArb, hStgDp, hRfN, _, _⟩
  rcases v.hW4PrivMem with ⟨hCsrN, hCsrNIn, hMmuN, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hAxiN, hAxiNextIn⟩
  have hRstEff : inp.1 = 0#1 := hRst
  have hS2V0 : qget(cpu.fetch).2.2.2.2.1 = 0#1 := hInv.s2V0
  have hEx0 : qget(cpu.stages).1.1 = 0#1 := hInv.exV0
  have hWbMem0 : (qget(cpu.stages).2.2.1.1 &&& qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1) = 0#1 := by
    rcases bv1_cases wbV with rfl | rfl
    · rw [show qget(cpu.stages).2.2.1.1 = 0#1 from hInv.wbV_eq]; simp
    · rw [show qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1 = 0#1 from (hInv.wbInfo rfl).2.2.1]; simp
  have hMemBr0 : (qget(cpu.stages).2.1.1 &&& qget(cpu.stages).2.1.2.2.2.2.2.1) = 0#1 := by
    rcases bv1_cases memV with rfl | rfl
    · rw [show qget(cpu.stages).2.1.1 = 0#1 from hInv.memV_eq]; simp
    · rw [show qget(cpu.stages).2.1.2.2.2.2.2.1 = 0#1 from (hInv.memInfo rfl).2.1]; simp
  have hMemDiv0 : (qget(cpu.stages).2.1.1 &&& qget(cpu.stages).2.1.2.2.2.1.2.2.2.1) = 0#1 := by
    rcases bv1_cases memV with rfl | rfl
    · rw [show qget(cpu.stages).2.1.1 = 0#1 from hInv.memV_eq]; simp
    · rw [show qget(cpu.stages).2.1.2.2.2.1.2.2.2.1 = 0#1 from (hInv.memInfo rfl).2.2.1]; simp
  have hIbusCls0 : v.ibusCls.2.2.2.1 = 0#1 ∧ v.ibusCls.2.1 = 0#1 := by
    rw [hIbusCls, hS2V0]
    exact ⟨by change (0#1 &&& _) = 0#1; simp, by change (0#1 &&& _) = 0#1; simp⟩
  have hStV0 : v.stitch.2.2.2.2.2.1 = 0#1 := by
    rw [hStitch]
    have hD : inp.2.2.2.2.2.2.1.2.2.1.1 = Debug.InjectFsm.idle.toQ := hDbg.2.1
    rw [hIbusCls0.1, hD]
    dsimp only [Fetch.rvcStitcher, Fetch.RvcStitchOut, Fetch.RvcStitchOutRec.qtype,
      Debug.InjectFsm.toQ, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QExpr.btrue, QExpr.bfalse]
    simp
  have hDcWbV0 : v.dcWbValid = 0#1 := by
    rw [hDcWbV, hWbMem0, show qget(cpu.stages).2.2.2.1.2.1 = 0#1 from hInv.ptwSh0.2]; rfl
  have hDcInv := dcacheWbComb_invalid_spec (cpuDCache cpu, 0#1, (cpuStages cpu).2.2.1.2.2.2.2.2.1,
    v.axiOut.1, v.axiOut.2.1.1, v.axiOut.2.1.2.2.1, v.axiOut.2.1.2.1, ()) rfl
  have hDcCmd0 : v.dcComb.2.1.1 = 0#1 := by rw [hDcComb, hDcWbV0]; exact hDcInv.1
  have hWbCom0 : v.wbCommit.2.1 = 0#1 ∧ v.wbCommit.2.2.1 = 0#1 ∧ v.wbCommit.2.2.2.1 = 0#1 := by
    rw [hWbCom]
    exact ⟨by change ((qget(cpu.stages).2.2.1.1 &&& qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1) &&& _)
        = 0#1; rw [hWbMem0]; simp,
      by change ((qget(cpu.stages).2.2.1.1 &&& qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1) &&& _)
        = 0#1; rw [hWbMem0]; simp,
      by change (_ &&& ((qget(cpu.stages).2.2.1.1 &&& qget(cpu.stages).2.2.1.2.2.2.1.2.2.2.1) |||
        qget(cpu.stages).2.2.2.1.2.1)) = 0#1
         rw [hWbMem0, show qget(cpu.stages).2.2.2.1.2.1 = 0#1 from hInv.ptwSh0.2]; simp⟩
  have hNoXretWb : v.csrEIn.2.2.2.2.1.1 = 0#1 ∨
      v.csrEIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ := by
    rw [hCsrEIn]
    rcases bv1_cases wbV with rfl | rfl
    · exact Or.inl hInv.wbV_eq
    · exact Or.inr (hInv.wbInfo rfl).2.2.2
  have hTrap0 : v.csrEarly.2.2.2.2.2.2.2.1.2.2.1 = 0#1 ∧
      v.csrEarly.2.2.2.2.2.2.2.1.2.2.2.2.2.1 = 0#1 ∧ v.csrEarly.2.2.2.2.2.2.1 = 0#1 := by
    rw [hCsrE]; refine ⟨?_, ?_, ?_⟩
    · change (v.csrEIn.1.2.1.2.2.1.2.2.2.1 ||| ((v.csrEIn.1.2.1.1.1 &&& _) &&& _)) = 0#1
      rw [hCsrEIn, show qget(cpu.csrTrap).2.1.2.2.1.2.2.2.1 = 0#1 from hInv.hadExc0,
        show qget(cpu.csrTrap).2.1.1.1 = 0#1 from hInv.pend0]; simp
    · let asBv3 : EnvCtrl.qtype.interp → BitVec 3 := id
      change (v.csrEIn.2.2.2.2.1.1 &&&
        BitVec.ofBool (asBv3 v.csrEIn.2.2.2.2.1.2.2.2.1 == EnvCtrl.xret.toQ)) = 0#1
      rcases hNoXretWb with h0 | hN
      · rw [h0]; simp
      · rw [show asBv3 v.csrEIn.2.2.2.2.1.2.2.2.1 = EnvCtrl.none.toQ from hN]
        simp [EnvCtrl.toQ]
    · have hWbMem0' := hWbMem0
      dsimp only [QPath.get] at hWbMem0'
      dsimp only [QCombModule.eval, CsrTrap.csrTrapEarlyMod, CsrTrap.csrTrapEarlyFn,
        CsrTrap.csrTrapEarlyBody, CsrTrap.CsrTrapEarlyOut, CsrTrap.CsrTrapEarlyOutRec.qtype,
        QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
        QPath.upd, QType.structGetAt, QType.structUpdAt, QType.default, QType.defaultStruct]
      rw [hCsrEIn]; dsimp only [QPath.get, QType.structGetAt]
      rw [← BitVec.and_assoc, hWbMem0']; simp
  have hJmp0 : v.jumpOut.1 = 0#1 := by
    rw [hJumpOut]
    have h1 : v.jumpIn.1.1 = 0#1 := by rw [hJ1, hWbCom0.1]
    have h2 : v.jumpIn.2.1.1 = 0#1 := by rw [hJ21, hTrap0.1, hTrap0.2.1]; rfl
    have h3 : v.jumpIn.2.2.1.1 = 0#1 := by rw [hJ221, hMemBr0]
    have h4 : v.jumpIn.2.2.2.1.1 = 0#1 := by
      rw [hJ2221]; unfold CoreCpuStepView.canonReschedNxt CoreCpuStepView.canonCsrWriteSatp
      rw [hEx0]; simp
    have h5 : v.jumpIn.2.2.2.2.1.1 = 0#1 := by rw [hJ2222, hStV0]; simp
    rcases hJ : v.jumpIn with ⟨⟨j1, p1, ⟨⟩⟩, ⟨j2, p2, ⟨⟩⟩, ⟨j3, p3, ⟨⟩⟩, ⟨j4, p4, ⟨⟩⟩,
      ⟨j5, p5, ⟨⟩⟩, ⟨⟩⟩
    rw [hJ] at h1 h2 h3 h4 h5; dsimp only at h1 h2 h3 h4 h5; subst h1 h2 h3 h4 h5
    exact (jumpArb_priority_spec
      ⟨⟨0#1, p1⟩, ⟨0#1, p2⟩, ⟨0#1, p3⟩, ⟨0#1, p4⟩, ⟨0#1, p5⟩⟩).1.trans (by simp)
  have hArb : v.arbOut.1.2.2.2.2.2.1 = 0#1 ∧ v.arbOut.2.2.2.1.2.2.2.1 = 0#1 ∧
      v.arbOut.2.2.1.2.2.2.1 = 0#1 ∧ v.arbOut.2.2.1.2.2.2.2.1 = 1#1 := by
    rw [hArbOut, v.hArbDet, hRstEff, hStV0, hEx0]
    have hMSt0 : (qget(cpu.stages).2.1.1 &&& (qget(cpu.stages).2.1.2.2.2.1.2.2.2.1 &&&
        BitVec.ofBool (qget(cpu.mulDiv).1.2.2.2.2.1 == 0#1))) = 0#1 := by
      rw [← BitVec.and_assoc, hMemDiv0]; simp
    rw [hMSt0, hMemBr0, hWbCom0.2.2, hWbCom0.1, hWbCom0.2.1, hTrap0.1, hTrap0.2.1]
    simp only [bv1_zero_or]
    exact fourStageArb_tramp_spec _ _ _ _ _ _ _ _ _ _ _
  have hWbExc0 : (BitVec.ofBool (v.wbCommit.2.1 == 0#1) &&&
      (qget(cpu.csrTrap).2.1.2.2.1.1.extractLsb' 3 1 ||| v.wbCommit.2.2.1)) = 0#1 := by
    rw [hWbCom0.1, hWbCom0.2.1, show qget(cpu.csrTrap).2.1.2.2.1.1 = 0#4 from hInv.excV0]; rfl
  have hSatp0 : qget(cpu.csrTrap).1.2.2.1.1 = 0#1 := congrArg SatpStateRec.mode hInv.csrsEq.satpZero
  have hMmu := mmu_bareMMode_bypass_and_ptwIdle inp.1 qget(cpu.mmu) v.mmuLIn v.mmuLateIn
    (by rw [hMmuLIn]) (by rw [hMmuLIn, hCsrE, hCsrEIn]; exact hSatp0) hInv.ptwIdle
  have hForceDp0 : v.forceDp = 0#1 := by
    rw [hForceDp, hMmuComb, hMmu.2.2.2.2.2.2.2.1]; simp
  have hDecEb0 : (StageRegs.ExCtrlRec.ofQ v.stgDp.2.2.2.1).doEbreak = 0#1 := by
    rw [hStgDp]
    have hDU0 : inp.2.2.2.2.2.2.1.1.1 = 0#1 := congrArg Prod.fst hDbg.1
    change (_ &&& (_ &&& (inp.2.2.2.2.2.2.1.1.1 &&& _))) = 0#1
    rw [hDU0]; simp
  have hStg := tramp_stageRegsNext_step qget(cpu.stages) v.stgArb v.stgDp hEx0 hInv.exEb0
    hInv.ptwSh0.1 (by rw [hStgArb]; exact hStV0) (by rw [hStgArb]; exact hArb.2.2.1)
    (by rw [hStgArb]; exact hArb.2.1) (by rw [hStgArb]; exact hArb.2.2.2)
    (by rw [hStgArb]; exact hWbExc0) hDecEb0 (by rw [hStgDp]; exact hForceDp0)
  have hPriv3 : qget(cpu.csrTrap).1.1 = Arch.VexRiscv.PrivMode.machine.toQ := by
    have hP := hInv.csrsEq.privM
    change Arch.VexRiscv.PrivMode.ofQ qget(cpu.csrTrap).1.1 = _ at hP
    rcases bv2_cases qget(cpu.csrTrap).1.1 with h | h | h | h
    · rw [h] at hP; cases hP
    · rw [h] at hP; cases hP
    · rw [h] at hP; cases hP
    · exact h
  have hNoCsrWr : Specs.CsrMmuSpecs.csrWrFireOf v.csrNextIn = 0#1 := by
    unfold Specs.CsrMmuSpecs.csrWrFireOf; rw [hCsrNIn, hEx0]; simp
  have hCsrBare := csrTrapNext_bareMMode_preserve v.csrNextIn v.csrEIn
    (by rw [hCsrNIn]; exact hRstEff) (by rw [hCsrNIn]; exact hCsrE)
    (by rw [hCsrNIn, hCsrEIn]) (by rw [hCsrNIn]; exact hPriv3)
    (by rw [hCsrNIn]; exact hSatp0) (by rw [hCsrNIn]; exact hInv.mie0)
    (by rw [hCsrNIn]; exact hInv.sie0) (by rw [hCsrNIn]; exact hInv.hadExc0)
    (by rw [hCsrNIn]; exact hInv.excV0) (by rw [hCsrNIn]; exact hInv.pend0)
    hNoXretWb (by rw [← hCsrE]; exact hTrap0.2.2) hNoCsrWr
    (fun _ => by
      rw [hCsrNIn, hS2V0, hStV0]
      exact ⟨by simp, by rcases bv1_cases v.dec.1 with h | h <;> simp [h]⟩)
    (fun _ => Or.inl (by rw [hCsrNIn]; exact hEx0))
  -- Reuse `CoreMModeRefines.coreWithRamsStep_{quietCsr,noRfWrite}_preserves` via `ramsOfCpuIn`
  let ramsOf : CacheRams16 := ramsOfCpuIn inp
  have hFeedId : feedRamsToCpuAclk ramsOf inp = inp := feedRamsToCpuAclk_ramsOf inp
  obtain ⟨sNext, hWStep⟩ := CoreBridge.coreWithRamsStep_exists_next (cpu, ramsOf) inp
  have hSNextCpu : sNext.1 = cpuN := by rw [hWStep.1, hFeedId]; rfl
  have hNoXret : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.valid = 0#1 ∨
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.ctrl.envCtrl ≠ EnvCtrl.xret.toQ := by
    rcases bv1_cases wbV with rfl | rfl
    · exact Or.inl hInv.wbV_eq
    · exact Or.inr (by rw [(hInv.wbInfo rfl).2.2.2]; simp [EnvCtrl.toQ])
  have hQCsr : CoreQuietCsrStep (cpu, ramsOf) inp sNext :=
    ⟨hRst, by rw [show inp.2.2.1 = 0#32 from hExt0]; decide, hInv.extPrev0, Or.inl hInv.exV0,
     hInv.hadExc0, hInv.pend0, hNoXret,
     (by rw [hSNextCpu, hCpuN]; change qget((cpuAclkStepFn cpu inp).1 .csrTrap).2.1.1.1 = 0#1
         rw [hCsrN]; exact hCsrBare.2.2.2.2.2.2)⟩
  have hCsrAgr' := coreWithRamsStep_quietCsr_preserves hWStep hQCsr hInv.csrsEq hInv.noIrq
  rw [hSNextCpu] at hCsrAgr'
  have hNoRfWr : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.valid = 0#1 ∨
      (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).wb.ctrl.rfWe = 0#1 := by
    rcases bv1_cases wbV with rfl | rfl
    · exact Or.inl hInv.wbV_eq
    · exact Or.inr (hInv.wbInfo rfl).2.1
  have hRegs' : qvecGet (cpuRegFile cpuN).2.2.1 = fun _ => 0#32 := by
    have hR := coreWithRamsStep_noRfWrite_preserves_regs hWStep hInv.bootClr0 hNoRfWr
    rw [hSNextCpu] at hR; exact hR.trans hInv.regsZero
  have hBootClr' : (RegFile.RegFileStateRec.ofQ (cpuRegFile cpuN)).bootX0Clr = 0#1 := by
    rw [hCpuN]; dsimp only [cpuRegFile]; rw [hRfN, hRstEff]; rfl
  have hAxi' : qget((cpuDbusAxi cpuN) .m2s.valid) = 0#1 ∧
      qget((cpuDbusAxi cpuN) .s2m.valid) = 0#1 := by
    rw [hCpuN]; dsimp only [cpuDbusAxi]; rw [hAxiN, hRstEff]
    exact dbusAxiNext_idle_preserved qget(cpu.dbusAxi) v.axiNextIn hInv.m2sV0 hInv.s2mV0
      (by rw [hAxiNextIn, hDcCmd0])
  have hDecPc' : (Fetch.DecompStateRec.ofQ (cpuDecomp cpuN)).decodePc = Boot0.PC_START := by
    rw [hCpuN]; dsimp only [cpuDecomp]; rw [hDecN, hRstEff]
    exact (tramp_decompNext_pc_hold qget(cpu.decomp) inp.2.1 v.dIn
      (by rw [hDIn]; exact hJmp0) (by rw [hDIn]; exact hArb.1)).trans hInv.decPcEq
  have hExV' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).ex.valid = 0#1 := by
    rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]; exact hStg.1
  have hMemV' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).mem.valid = 0#1 := by
    rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]; exact hStg.2.2.1
  have hWbV' : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).wb.valid = memV := by
    rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff, hStg.2.2.2.1]; exact hInv.memV_eq
  have hHad' : qget((cpuCsrTrap cpuN) .micro.excPipe.hadException) = 0#1 := by
    rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.2.2.1
  have hExc' : qget((cpuCsrTrap cpuN) .micro.excPipe.excValids) = 0#4 := by
    rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.2.2.2.1
  refine ⟨fun hM1 => ?_, fun hM0 => ?_⟩
  · have hS10 : (Fetch.FetchStateRec.ofQ (cpuFetch cpu)).s1InValid = 0#1 := by
      rcases hS1 with h | h; exact h; rw [hM1] at h; cases h
    have hS2' : (Fetch.FetchStateRec.ofQ (cpuFetch cpuN)).s2Valid = 0#1 := by
      rw [hCpuN]; dsimp only [cpuFetch]; rw [hFtN, hRstEff]
      exact tramp_fetchNext_s2V0 qget(cpu.fetch) inp.2.1 v.fIn hS10 hInv.s2V0
        (by rw [hFIn]; exact hIbusCls0.2) (by rw [hFIn]; exact hJmp0)
    exact
      { s2V0     := hS2'
      , decPcEq  := hDecPc'
      , exV0     := hExV'
      , exEb0    := by
          rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]; exact hStg.2.1
      , memV_eq  := hMemV'
      , memInfo  := (fun h => by cases h)
      , wbV_eq   := hWbV'
      , wbInfo   := fun h1 => by
          have hm := hInv.memInfo h1
          have hWbPc : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).wb.pc = memPc := by
            rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff, hStg.2.2.2.2.1]; exact hm.1
          have hWbCtrl : (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpuN)).wb.ctrl =
              (StageRegs.PipeStagesStateRec.ofQ (cpuStages cpu)).mem.ctrl.wb := by
            rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]; exact hStg.2.2.2.2.2.1
          exact ⟨hWbPc, by rw [hWbCtrl]; exact hm.2.2.2.2.2.1,
            by rw [hWbCtrl]; exact hm.2.2.2.2.2.2.1, by rw [hWbCtrl]; exact hm.2.2.2.2.2.2.2⟩
      , ptwSh0   := by
          rw [hCpuN]; dsimp only [cpuStages]; rw [hStgN, hRstEff]
          exact ⟨hStg.2.2.2.2.2.2.1, hStg.2.2.2.2.2.2.2⟩
      , bootClr0 := hBootClr'
      , regsZero := hRegs'
      , csrsEq   := hCsrAgr'.1
      , noIrq    := hCsrAgr'.2.1
      , extPrev0 := hCsrAgr'.2.2
      , mie0     := by
          rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.1
      , sie0     := by
          rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.2.1
      , hadExc0  := hHad'
      , excV0    := hExc'
      , pend0    := by
          rw [hCpuN]; dsimp only [cpuCsrTrap]; rw [hCsrN]; exact hCsrBare.2.2.2.2.2.2
      , ptwIdle  := by
          rw [hCpuN]; dsimp only [cpuMmu]; rw [hMmuN, hMmuComb]; exact hMmu.2.2.2.2.2.2.2.2
      , m2sV0    := hAxi'.1
      , s2mV0    := hAxi'.2 }
  · exact ⟨hDecPc', hExV', hMemV', hWbV'.trans hM0, hRegs', hCsrAgr'.1, hCsrAgr'.2.1,
      hHad', hExc', hAxi'.1, hAxi'.2⟩

private structure ActiveTrampChipInv (q : Baochip1xState.interp) (env : Bao1xBusEnvState)
    (ext : ExtSocPeriphsState) (wbV memV : BitVec 1) (wbPc memPc : BitVec 32) : Prop where
  cpu       : TrampCpuInv qget(q.vexCore.cpuAclk) wbV memV wbPc memPc
  dbgIdle   : DebugAclkIdle qget(q.vexCore.debugAclk)
  fccEq     : qget(q.vexCore.jtagTckPos.flowCcSrc.target) =
                qget(q.vexCore.debugAclk.jtagAclk.flowCcDst.buf0)
  cbIdle    : CrossbarM2IdleInv qget(q.soc.crossbar)
  ad0Idle   : AdapterIdleInv qget(q.soc.adapter0)
  ad1Idle   : AdapterIdleInv qget(q.soc.adapter1)
  adHwInv   : BothAdaptersHwInv q
  csrInv    : CsrSubsysActiveIdleInv qget(q.soc.csrSubsys)
  extMemEq  : env.extMem = boot0ConcretePhysMem
  envR0     : env.rValid = 0#1
  envB0     : env.bValid = 0#1
  extEq     : ext = { regs := fun _ => 0#32, m0Log := [] }

private theorem ActiveTrampChipInv.toRel {q : Baochip1xState.interp} {env : Bao1xBusEnvState}
    {ext : ExtSocPeriphsState} {wbV memV : BitVec 1} {wbPc memPc pc : BitVec 32} {tk : Nat}
    (h : ActiveTrampChipInv q env ext wbV memV wbPc memPc)
    (hPc : CoreBridge.absPc qget(q.vexCore.cpuAclk) = pc) :
    Boot0ChipKrakenRel q env ext (mkTrampMmioState pc tk) := by
  have hRegs : regsAgree32 (qvecGet (cpuRegFile qget(q.vexCore.cpuAclk)).2.2.1)
      (mkTrampMmioState pc tk).mach.data.regs := by
    intro r; rw [h.cpu.regsZero]; cases r <;> rfl
  have hMem : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q.vexCore.cpuAclk)) env.extMem)
      (mkTrampMmioState pc tk).mach.data.dmem := by
    rw [applyPendingDbusWrites_idle _ _ h.cpu.s2mV0 h.cpu.m2sV0, h.extMemEq]
    intro a b hg
    change Boot0.boot0ConcreteDmem.get? a = some b at hg
    change (match Boot0.boot0ConcreteDmem.get? a with | some b => b.toBitVec | none => 0#8) =
      b.toBitVec
    rw [hg]
  exact ⟨hRegs, hMem, Boot0.bao1xBoot0_endToEnd_nonvacuity_witness.1, by rw [hPc]; rfl,
    h.cpu.csrsEq, h.cpu.noIrq, by rw [h.extEq]; exact .nil, h.dbgIdle, h.csrInv.dbgZero,
    h.adHwInv, h.csrInv.bridgeHwInv, h.csrInv.rstVec⟩

private theorem ActiveTrampChipInv.absPc_eq_wb {q : Baochip1xState.interp} {env : Bao1xBusEnvState}
    {ext : ExtSocPeriphsState} {memV : BitVec 1} {wbPc memPc : BitVec 32}
    (h : ActiveTrampChipInv q env ext 1#1 memV wbPc memPc) :
    CoreBridge.absPc qget(q.vexCore.cpuAclk) = wbPc := by
  have hZ := absPc_of_zeroExc qget(q.vexCore.cpuAclk) h.cpu.hadExc0 h.cpu.excV0
  rw [hZ, h.cpu.wbV_eq]; simp [(h.cpu.wbInfo rfl).1]

private theorem baochip1xOutOfParts_m2_valid_eq (v : VexCoreOut.interp)
    (s : CramAxiSocOut.interp) (c : VexCacheSramsOut.interp) :
    qget((baochip1xOutOfParts v s c) .m2Aw.valid) = qget((qget(s.m2Aw)) .valid) ∧
    qget((baochip1xOutOfParts v s c) .m2W.valid) = qget((qget(s.m2W)) .valid) ∧
    qget((baochip1xOutOfParts v s c) .m2Ar.valid) = qget((qget(s.m2Ar)) .valid) :=
  ⟨rfl, rfl, rfl⟩

private theorem csrSubsysActiveIdleInv_chipFields {q : Baochip1xState.interp}
    (h : CsrSubsysActiveIdleInv qget(q.soc.csrSubsys)) :
    debugResetSyncOf q = { debugReset := 0#1, resetDebugLogic := 0#1 } ∧
    CsrBridgeHwInv (csrBridgeOf q) ∧
    (resetStatusOf q).latchedValue = BOOT0_RESET_PC :=
  ⟨h.dbgZero, h.bridgeHwInv, h.rstVec⟩

private theorem bothAdaptersHwInv_of_soc {q : Baochip1xState.interp}
    {s : CramAxiSocState.interp} (hS : qget(q.soc) = s)
    (h0r : AdapterRdMRreadyInv qget(s.adapter0).1)
    (h0w : AdapterWrStateIsArch qget(s.adapter0).2.1)
    (h1r : AdapterRdMRreadyInv qget(s.adapter1).1)
    (h1w : AdapterWrStateIsArch qget(s.adapter1).2.1) : BothAdaptersHwInv q := by
  rcases q with ⟨v, c, soc, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hS; subst hS
  exact ⟨h0r, h0w, h1r, h1w⟩

private theorem chip_csrs_noIrq_of_cpu {q : Baochip1xState.interp}
    {c : Core.CpuAclkState.interp} (hC : qget(q.vexCore.cpuAclk) = c)
    (hCsr : csrsAgree32 (cpuCsrTrap c).1 boot0TrampKrakenCsrs)
    (hNo : NoActiveIrq (cpuCsrTrap c)) :
    csrsAgree32 qget(q.vexCore.cpuAclk.csrTrap.file) boot0TrampKrakenCsrs ∧
    NoActiveIrq qget(q.vexCore.cpuAclk.csrTrap) := by
  rcases q with ⟨⟨cpu, dbg, tp, tn, ⟨⟩⟩, cs, soc, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hC; subst hC
  exact ⟨hCsr, hNo⟩

/-- **Active-Clock (`aclkPos = 1#1`) Single-Cycle `11,548`-FF `qBaochip1xSiliconWrap` Step
(`quartz_activeTramp_step`):** genuinely clocks the full `11,548`-FF chip (CPU + Debug + Crossbar
+ M0/M1 Adapters + CSR Subsystem) on `boot0ConcreteActiveWrapIn` (`aclkPos = 1#1, rst = 0#1`). -/
private theorem quartz_activeTramp_step
    (q : Baochip1xState.interp) (rams : ChipRams18) (env : Bao1xBusEnvState)
    (ext : ExtSocPeriphsState) (wbV memV : BitVec 1) (wbPc memPc : BitVec 32)
    (hInv : ActiveTrampChipInv q env ext wbV memV wbPc memPc)
    (hS1 : (Fetch.FetchStateRec.ofQ (cpuFetch qget(q.vexCore.cpuAclk))).s1InValid = 0#1 ∨
      memV = 0#1) :
    let wInp := feedChipRams18 rams (feedChipBusEnv env
      (feedChipExtPeriphs ext boot0ConcreteActiveWrapIn))
    let r := qBaochip1xSiliconWrap.stepFn q wInp
    let out2319 := projSiliconOut r.2
    let env' := Bao1xBusEnvState.step (busCmdOfSiliconOut out2319) env
    let ext' := ext.step (pAxiCmdOfSiliconOut out2319)
    (memV = 1#1 → ActiveTrampChipInv r.1 env' ext' memV 0#1 memPc 0#32) ∧
    (memV = 0#1 →
      CoreBridge.absPc qget(r.1 .vexCore.cpuAclk) = Boot0.PC_START ∧
      Boot0ChipKrakenRel r.1 env' ext' (mkTrampMmioState Boot0.PC_START 2)) := by
  intro wInp r out2319 env' ext'
  have hSe : qget(wInp.testSe) = 0#1 := rfl
  have hAtpg : qget(wInp.func.cacheSramExt.cmAtpg) = 0#1 := rfl
  have hDec := qBaochip1xSiliconWrap_step_decompose q wInp hSe hAtpg
  dsimp only at hDec
  change qget(r.1 .vexCore) = _ ∧ qget(r.1 .soc) = _ ∧ r.2 = _ at hDec
  let socIn := socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func)
  obtain ⟨v⟩ := qCramAxiSoc_step_view qget(q.soc) socIn
  have hSocNext := v.hNextState; dsimp only [SocNextStateMatch] at hSocNext
  have hSub := v.hSubSteps; dsimp only [SocSubStepsMatch] at hSub
  have hRstIn : qget(socIn.rst) = 0#1 := rfl
  have hAclkIn : qget(socIn.ticks.tickAclkPos) = 1#1 := rfl
  have hAonIn : qget(socIn.ticks.tickAonPos) = 0#1 := rfl
  rw [hRstIn, hAclkIn] at hSocNext
  simp only [show (0#1 != 0#1) = false by decide, show (1#1 != 0#1) = true by decide,
    Bool.false_eq_true, ↓reduceIte] at hSocNext
  have hDbus0 := dbusAxiFullOut_idle_valids0 qget(q.vexCore.cpuAclk.dbusAxi) hInv.cpu.s2mV0
  have hCbSp := qAxiCrossbar_stepFn_split qget(q.soc.crossbar) v.cbIn
  have hCbEq : (qAxiCrossbar.stepFn qget(q.soc.crossbar) v.cbIn) = (v.cbRun, v.cbOut) := hSub.1.2
  have hCbInRst : qget(v.cbIn.rst) = 0#1 := by rw [hSub.1.1]; exact hRstIn
  have hCbAr0 : qget(v.cbIn.sAr.valid) = 0#1 := by rw [hSub.1.1]; exact hDbus0.2.2
  have hCbAw0 : qget(v.cbIn.sAw.valid) = 0#1 := by rw [hSub.1.1]; exact hDbus0.1
  have hCbR0 : qget((qvec3Get qget(v.cbIn.mRd.ports) ⟨0, by decide⟩) .rvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.ad0Idle.2.1
  have hCbR1 : qget((qvec3Get qget(v.cbIn.mRd.ports) ⟨1, by decide⟩) .rvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.ad1Idle.2.1
  have hCbR2 : qget((qvec3Get qget(v.cbIn.mRd.ports) ⟨2, by decide⟩) .rvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.envR0
  have hCbB0 : qget((qvec3Get qget(v.cbIn.mWr.ports) ⟨0, by decide⟩) .bvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.ad0Idle.2.2.2.2.1
  have hCbB1 : qget((qvec3Get qget(v.cbIn.mWr.ports) ⟨1, by decide⟩) .bvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.ad1Idle.2.2.2.2.1
  have hCbB2 : qget((qvec3Get qget(v.cbIn.mWr.ports) ⟨2, by decide⟩) .bvalid) = 0#1 := by
    rw [hSub.1.1]; exact hInv.envB0
  have hRdPres := qAxiCrossbar_rd_m2Idle_preserved qget(q.soc.crossbar.rd) qget(v.cbIn.sAr)
    qget(v.cbIn.sRready) qget(v.cbIn.mRd) hInv.cbIdle.1 hCbAr0 hCbR0 hCbR1 hCbR2
  have hWrPres := qAxiCrossbar_wr_m2Idle_preserved qget(q.soc.crossbar.wr) qget(v.cbIn.sAw)
    qget(v.cbIn.sW) qget(v.cbIn.sBready) qget(v.cbIn.mWr) hInv.cbIdle.2 hCbAw0 hCbB0 hCbB1 hCbB2
  rw [hCbInRst, hCbEq] at hCbSp
  have hCbRunIdle : CrossbarM2IdleInv v.cbRun :=
    ⟨by rw [hCbSp.1]; exact hRdPres.1, by rw [hCbSp.2.1]; exact hWrPres.1⟩
  have hOutM : ∀ k : Fin 3,
      qget((qvec3Get qget(v.cbOut.mAr.ports) k) .valid) = 0#1 ∧
      qget((qvec3Get qget(v.cbOut.mAw.ports) k) .valid) = 0#1 ∧
      qget((qvec3Get qget(v.cbOut.mWb.w) k) .valid) = 0#1 := fun k => by
    have hAr := congrArg Prod.fst hCbSp.2.2.2.2.1
    have hAw := congrArg Prod.fst hCbSp.2.2.2.2.2.2.2.2.2.1
    have hWb := congrArg Prod.fst hCbSp.2.2.2.2.2.2.2.2.2.2
    exact
      ⟨by change qget((qvec3Get (qget(v.cbOut.mAr)).1 k) .valid) = 0#1
          rw [hAr]; exact (hRdPres.2.2.2 k).1,
       by change qget((qvec3Get (qget(v.cbOut.mAw)).1 k) .valid) = 0#1
          rw [hAw]; exact (hWrPres.2.2.2.2 k).1,
       by change qget((qvec3Get (qget(v.cbOut.mWb)).1 k) .valid) = 0#1
          rw [hWb]; exact (hWrPres.2.2.2.2 k).2.1⟩
  have hAd0RunIdle : AdapterIdleInv v.ad0Run := by
    rw [← hSub.2.2.2.2.2.1.2]
    exact adapterIdleInv_preserved qget(q.soc.adapter0) v.ad0In hInv.ad0Idle
      (by rw [hSub.2.2.2.2.2.1.1]; exact (hOutM ⟨0, by decide⟩).1)
      (by rw [hSub.2.2.2.2.2.1.1]; exact (hOutM ⟨0, by decide⟩).2.1)
      (by rw [hSub.2.2.2.2.2.1.1]; exact (hOutM ⟨0, by decide⟩).2.2)
  have hAd1RunIdle : AdapterIdleInv v.ad1Run := by
    rw [← hSub.2.2.2.2.2.2.1.2]
    exact adapterIdleInv_preserved qget(q.soc.adapter1) v.ad1In hInv.ad1Idle
      (by rw [hSub.2.2.2.2.2.2.1.1]; exact (hOutM ⟨1, by decide⟩).1)
      (by rw [hSub.2.2.2.2.2.2.1.1]; exact (hOutM ⟨1, by decide⟩).2.1)
      (by rw [hSub.2.2.2.2.2.2.1.1]; exact (hOutM ⟨1, by decide⟩).2.2)
  have hAd0Hw' : AdapterRdMRreadyInv v.ad0Run.1 ∧ AdapterWrStateIsArch v.ad0Run.2.1 := by
    rw [← hSub.2.2.2.2.2.1.2]
    exact ⟨adapter_rd_mRready_inv_preserved _ _ hInv.adHwInv.1,
           adapter_wr_state_isArch _ _ hInv.adHwInv.2.1⟩
  have hAd1Hw' : AdapterRdMRreadyInv v.ad1Run.1 ∧ AdapterWrStateIsArch v.ad1Run.2.1 := by
    rw [← hSub.2.2.2.2.2.2.1.2]
    exact ⟨adapter_rd_mRready_inv_preserved _ _ hInv.adHwInv.2.2.1,
           adapter_wr_state_isArch _ _ hInv.adHwInv.2.2.2⟩
  have hDbgMoore := debugAclkMooreOut_quiescent qget(q.vexCore.debugAclk) hInv.dbgIdle
  have hCsrInM := hSub.2.2.2.1; dsimp only [SocCsrInMatch] at hCsrInM
  have hCsrAw0 : qget(v.csrIn.csrBus.awValid) = 0#1 := by
    change qget((qget(v.csrIn.csrBus)) .awValid) = 0#1
    rw [hCsrInM.2.2.1, hSub.2.1.1]; exact hInv.ad1Idle.2.2.2.2.2.1
  have hCsrW0 : qget(v.csrIn.csrBus.wValid) = 0#1 := by
    change qget((qget(v.csrIn.csrBus)) .wValid) = 0#1
    rw [hCsrInM.2.2.1, hSub.2.1.1]; exact hInv.ad1Idle.2.2.2.2.2.2
  have hCsrAr0 : qget(v.csrIn.csrBus.arValid) = 0#1 := by
    change qget((qget(v.csrIn.csrBus)) .arValid) = 0#1
    rw [hCsrInM.2.2.1, hSub.2.1.1]; exact hInv.ad1Idle.2.2.1
  have hCsrStep := qCsrSubsys_activeIdle_step qget(q.soc.csrSubsys) v.csrIn hInv.csrInv
    (by rw [hCsrInM.1, hAclkIn, hAonIn]) (by rw [hCsrInM.2.1]; exact hRstIn)
    (by rw [hCsrInM.2.2.2.2.2.2.1]; exact hDbgMoore.2.1) hCsrAw0 hCsrW0 hCsrAr0
  have hCsrEqN : (qCsrSubsys.stepFn qget(q.soc.csrSubsys) v.csrIn).1 = v.csrNxt :=
    congrArg Prod.fst hSub.2.2.2.2.1
  have hCsrEqO : (qCsrSubsys.stepFn qget(q.soc.csrSubsys) v.csrIn).2 = v.csrOut :=
    congrArg Prod.snd hSub.2.2.2.2.1
  dsimp only at hCsrStep
  rw [hCsrEqN, hCsrEqO] at hCsrStep
  have hSocVexRst : qget((qCramAxiSoc.stepFn qget(q.soc) socIn).2 .vexReset) = 0#1 := by
    rw [v.hCoreUser.2.2.2]; exact hCsrStep.2.1
  have hSocCpuIrq : qget((qCramAxiSoc.stepFn qget(q.soc) socIn).2 .cpuIrq) = 0#32 := by
    rw [v.hResetIrq.2, hCsrStep.2.2.1, hCsrStep.2.2.2.1]; decide
  let vexIn := vexInOfBaochip1x q wInp
  have hNoEb : qget((Core.combEval Core.stepCpuAclk
      (qget(q.vexCore.cpuAclk),
        (qget(vexIn.rst), qget(vexIn.externalResetVector), qget(vexIn.extIrq), qget(vexIn.ibusRsp),
         qget(vexIn.dbusAxi), qget(vexIn.sramRd),
         Core.combEval Debug.debugAclkMooreOut qget(q.vexCore.debugAclk),
         qget(q.vexCore.jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1 :=
    (stepCpuAclk_dbgTap_execEbreak_eq _ _).trans hInv.cpu.exEb0
  have hVexDec := CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu qget(q.vexCore) vexIn
    hInv.dbgIdle rfl hInv.fccEq hNoEb
  have hVexQ := CoreBridge.qVexRiscvCore_domain_quiescence qget(q.vexCore) vexIn
  have hTckHold : qget((qVexRiscvCore.stepFn qget(q.vexCore) vexIn).1 .jtagTckPos) =
      qget(q.vexCore.jtagTckPos) := hVexQ.2.1 rfl
  have hBuf0Eq := qVexRiscvCore_aclk1_buf0_eq qget(q.vexCore) vexIn rfl
  have hDbgMQ : DebugMooreQuiescent
      (Core.combEval Debug.debugAclkMooreOut qget(q.vexCore.debugAclk)) :=
    debugMooreQuiescent_of_debugAclkIdle qget(q.vexCore.debugAclk) hInv.dbgIdle
  have hCpuStep := tramp_cpu_step qget(q.vexCore.cpuAclk)
    (qget(vexIn.rst), qget(vexIn.externalResetVector), qget(vexIn.extIrq), qget(vexIn.ibusRsp),
     qget(vexIn.dbusAxi), qget(vexIn.sramRd),
     Core.combEval Debug.debugAclkMooreOut qget(q.vexCore.debugAclk),
     qget(q.vexCore.jtagTckNeg.tdoReg), ())
    wbV memV wbPc memPc hInv.cpu hS1 hSocVexRst hSocCpuIrq hDbgMQ
  have hBusCmd0 :
      (busCmdOfSiliconOut out2319).awValid = 0#1 ∧
      (busCmdOfSiliconOut out2319).wValid = 0#1 ∧
      (busCmdOfSiliconOut out2319).arValid = 0#1 := by
    dsimp only [out2319]
    rw [busCmdOfSiliconOut_projSiliconOut]
    dsimp only [busCmdOfChipOut]
    rw [hDec.2.2]
    exact ⟨by rw [(baochip1xOutOfParts_m2_valid_eq _ _ _).1, v.hBusMboxOut.2.2.2.2.2.1]
              exact (hOutM ⟨2, by decide⟩).2.1,
      by rw [(baochip1xOutOfParts_m2_valid_eq _ _ _).2.1, v.hBusMboxOut.2.2.2.2.2.2.1]
         exact (hOutM ⟨2, by decide⟩).2.2,
      by rw [(baochip1xOutOfParts_m2_valid_eq _ _ _).2.2, v.hBusMboxOut.2.2.2.2.2.2.2.2.1]
         exact (hOutM ⟨2, by decide⟩).1⟩
  have hEnv' : env'.extMem = boot0ConcretePhysMem ∧ env'.rValid = 0#1 ∧ env'.bValid = 0#1 := by
    dsimp only [env']
    simp [Bao1xBusEnvState.step, hBusCmd0.1, hBusCmd0.2.1, hBusCmd0.2.2,
      hInv.extMemEq, hInv.envR0, hInv.envB0]
  have hPAxi := qBaochip1xSiliconWrap_pAxi_all_pins q wInp
  have hExt' : ext' = { regs := fun _ => 0#32, m0Log := [] } := by
    dsimp only [ext', out2319, r]; rw [hInv.extEq]
    have hAw0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).awValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.1]; exact hInv.ad0Idle.2.2.2.2.2.1
    have hW0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).wValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.2.1]; exact hInv.ad0Idle.2.2.2.2.2.2
    have hAr0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).arValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.2.2.2.1]; exact hInv.ad0Idle.2.2.1
    simp [ExtSocPeriphsState.step, hAw0, hW0, hAr0]
  have hCpuEq : qget(r.1 .vexCore.cpuAclk) =
      (Core.combEval Core.stepCpuAclk
        (qget(q.vexCore.cpuAclk),
          (qget(vexIn.rst), qget(vexIn.externalResetVector), qget(vexIn.extIrq),
           qget(vexIn.ibusRsp), qget(vexIn.dbusAxi), qget(vexIn.sramRd),
           Core.combEval Debug.debugAclkMooreOut qget(q.vexCore.debugAclk),
           qget(q.vexCore.jtagTckNeg.tdoReg), ()))).1 := by
    change qget((qget(r.1 .vexCore)) .cpuAclk) = _
    rw [hDec.1]; exact hVexDec.2.1
  have hDbg' : DebugAclkIdle qget(r.1 .vexCore.debugAclk) := by
    change DebugAclkIdle qget((qget(r.1 .vexCore)) .debugAclk)
    rw [hDec.1]; exact hVexDec.1
  have hAdHw' : BothAdaptersHwInv r.1 :=
    bothAdaptersHwInv_of_soc hDec.2.1
      (by rw [hSocNext.2.1]; exact hAd0Hw'.1) (by rw [hSocNext.2.1]; exact hAd0Hw'.2)
      (by rw [hSocNext.2.2.1]; exact hAd1Hw'.1) (by rw [hSocNext.2.2.1]; exact hAd1Hw'.2)
  have hCsrInv' : CsrSubsysActiveIdleInv qget(r.1 .soc.csrSubsys) := by
    change CsrSubsysActiveIdleInv qget((qget(r.1 .soc)) .csrSubsys)
    rw [hDec.2.1, hSocNext.2.2.2.2.2.2]; exact hCsrStep.1
  refine ⟨fun hM1 => ?_, fun hM0 => ?_⟩
  · exact
      { cpu      := by rw [hCpuEq]; exact hCpuStep.1 hM1
      , dbgIdle  := hDbg'
      , fccEq    := by
          change qget((qget(r.1 .vexCore)) .jtagTckPos.flowCcSrc.target) =
            qget((qget(r.1 .vexCore)) .debugAclk.jtagAclk.flowCcDst.buf0)
          rw [hDec.1, hBuf0Eq]
          exact congrArg (fun (tp : Debug.JtagTckPosState.interp) => qget(tp.flowCcSrc.target))
            hTckHold
      , cbIdle   := by
          change CrossbarM2IdleInv qget((qget(r.1 .soc)) .crossbar)
          rw [hDec.2.1, hSocNext.1]; exact hCbRunIdle
      , ad0Idle  := by
          change AdapterIdleInv qget((qget(r.1 .soc)) .adapter0)
          rw [hDec.2.1, hSocNext.2.1]; exact hAd0RunIdle
      , ad1Idle  := by
          change AdapterIdleInv qget((qget(r.1 .soc)) .adapter1)
          rw [hDec.2.1, hSocNext.2.2.1]; exact hAd1RunIdle
      , adHwInv  := hAdHw'
      , csrInv   := hCsrInv'
      , extMemEq := hEnv'.1
      , envR0    := hEnv'.2.1
      , envB0    := hEnv'.2.2
      , extEq    := hExt' }
  · obtain ⟨hD2, hE2, hM2, hW2, hR2, hC2, hN2, hH2, hX2, hM2s2, hS2m2⟩ := hCpuStep.2 hM0
    have hPc2 : CoreBridge.absPc qget(r.1 .vexCore.cpuAclk) = Boot0.PC_START := by
      rw [hCpuEq, absPc_of_zeroExc _ hH2 hX2]; simp [hW2, hM2, hE2, hD2]
    have hRegs2 : regsAgree32
        (qvecGet (cpuRegFile qget(r.1 .vexCore.cpuAclk)).2.2.1)
        (mkTrampMmioState Boot0.PC_START 2).mach.data.regs := by
      intro rIdx; rw [hCpuEq, hR2]; cases rIdx <;> rfl
    have hMem2 : memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(r.1 .vexCore.cpuAclk)) env'.extMem)
        (mkTrampMmioState Boot0.PC_START 2).mach.data.dmem := by
      rw [hCpuEq, applyPendingDbusWrites_idle _ _ hS2m2 hM2s2, hEnv'.1]
      intro a b hg
      change Boot0.boot0ConcreteDmem.get? a = some b at hg
      change (match Boot0.boot0ConcreteDmem.get? a with | some b => b.toBitVec | none => 0#8) =
        b.toBitVec
      rw [hg]
    have hCsrF := csrSubsysActiveIdleInv_chipFields hCsrInv'
    have hCN := chip_csrs_noIrq_of_cpu hCpuEq hC2 hN2
    refine ⟨hPc2,
      { regsEq       := hRegs2
      , memEq        := hMem2
      , memLayout    := Boot0.bao1xBoot0_endToEnd_nonvacuity_witness.1
      , pcEq         := by rw [hPc2]; rfl
      , csrsEq       := hCN.1
      , noActiveIrq  := hCN.2
      , m0LogRefines := by rw [hExt']; exact .nil
      , debugIdle    := hDbg'
      , dbgRstZero   := hCsrF.1
      , adaptersInv  := hAdHw'
      , csrBridgeInv := hCsrF.2.1
      , rstVecBoot0  := hCsrF.2.2 }⟩

private theorem siliconFunctionalPins_activeWithRst (r : BitVec 1) :
    SiliconFunctionalPins (qupd(boot0ConcreteActiveWrapIn with func.rst := r)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨w, hw⟩ =>
    match w, hw with
    | 0, _ | 1, _ | 2, _ | 3, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem boot0ConcreteActiveWrapIn_pins :
    SiliconFunctionalPins boot0ConcreteActiveWrapIn :=
  siliconFunctionalPins_activeWithRst 0#1

private theorem boot0Tramp0_bareMModeInv (rams0 : CacheRams16)
    (hZeroIc : ∀ w s, tagWordValid ((rams0.icacheTags w).mem s) = 0#1)
    (hZeroDc : ∀ w s, tagWordValid ((rams0.dcacheTags w).mem s) = 0#1) :
    CoreBareMModeInv (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), rams0) := by
  let s : CoreBridge.CoreWithRams := (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), rams0)
  have hEx0 : (StageRegs.PipeStagesStateRec.ofQ (cpuStages s.1)).ex.valid = 0#1 := rfl
  have hM2s0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).m2s.valid = 0#1 := rfl
  have hS2m0 : (DbusAxi.DbusAxiStateRec.ofQ (cpuDbusAxi s.1)).s2m.valid = 0#1 := rfl
  have hPrivArch : Specs.CoreStageSpecs.privBitsIsArch Arch.VexRiscv.PrivMode.machine.toQ := by
    simp [Specs.CoreStageSpecs.privBitsIsArch, Arch.VexRiscv.PrivMode.toQ,
      Arch.VexRiscv.PrivMode.ofQ, Arch.VexRiscv.PrivMode.isArch]
  have hPcAl : Boot0.PC_START.extractLsb' 0 2 = 0#2 := by decide
  exact
    { coreInv := CoreInvBundle.holds_intro coreInvConcrete s
        ⟨fun _ => (by change Boot0.PC_START.extractLsb' 0 1 = 0#1; decide),
         fun ⟨h, _⟩ => (by cases h)⟩
        ⟨fun h => (by rw [hEx0] at h; cases h), fun _ h => (by cases h), fun _ h => (by cases h),
         fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
        ⟨fun _ => rfl, fun h => (by cases h)⟩
        (by change (0#6 : BitVec 6).toNat ≤ 33; decide) (fun _ h => (by cases h))
        ⟨hPrivArch, hPrivArch, fun h => (by cases h), Or.inl rfl⟩
        ⟨(by change (0#3 : BitVec 3).ule 4#3 = true; decide), fun h => absurd rfl h⟩
        ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl⟩, Or.inl rfl, fun _ => ⟨rfl, rfl⟩,
         fun h => (by cases h), fun set _ _ _ w1 _ h1 => (by rw [hZeroIc w1 set] at h1; cases h1),
         fun set _ _ w1 _ h1 => (by rw [hZeroDc w1 set] at h1; cases h1)⟩
        ⟨⟨fun h => (by rw [hM2s0] at h; cases h), Or.inl rfl,
          (by change (0#3 : BitVec 3).toNat ≤ 7; decide)⟩,
         ⟨rfl, fun h => (by rw [hS2m0] at h; cases h), fun h => (by rw [hM2s0] at h; cases h)⟩⟩
        (fun h => by rw [hEx0] at h; cases h)
    , aesMutex := ⟨fun h => (by rw [hEx0] at h; cases h), fun _ h => (by cases h),
                   fun _ h => (by cases h)⟩
    , bootX0ClrZero := rfl, fetchBooted := rfl
    , privMachine := by change (boot0TrampCsrFile.toQ).1 = _; rfl
    , satpBare := rfl, mieZero := rfl, sieZero := rfl
    , hadExcZero := rfl, excValidsZero := rfl, pendingIrqZero := rfl
    , decompBufZero := rfl, decompThrow2Zero := rfl
    , pcRegAligned := hPcAl, s2PcAligned := hPcAl, decodePcAligned := hPcAl
    , dcFlushWaitDoneZero := rfl, dcFlushStartZero := rfl
    , dcFlushDone := by change (0x80#8 : BitVec 8).extractLsb' 7 1 = 1#1; decide
    , icFlushPendZero := rfl
    , icFlushDone := by change (0x80#8 : BitVec 8).extractLsb' 7 1 = 1#1; decide
    , icFlushReadyPrevOne := rfl
    , ptwIdle := rfl, ptwShareZero := ⟨rfl, rfl⟩, dbusForkEnOne := ⟨rfl, rfl⟩
    , icDecTlbBypass := fun h => by cases h }

/-- **Active-Clock (`aclkPos = 1#1`) Live `k = 2, n = 2` Pre-Loaded Trampoline Drain Witness
(`boot0_trampoline_k2_n2_coupled`, `<= std3`):**
Starts from `boot0ConcreteTramp0Quartz` — which satisfies `CoreBareMModeInv` (incl.
`coreInvConcrete.holds`), POR-reset CSRs (`mstatus = 0x1900`, `mtvec = 0x6000_0000`), and exact
`sliceWbInst`/`sliceMemInst` slices of `bao1x-boot0.img`'s two entry `jal x0` instructions — and
clocks the full `11,548`-FF `qBaochip1xSiliconWrap` for **2 genuinely active clock cycles
(`aclkPos = 1#1`, `SiliconFunctionalPins`, `rst = 0#1`)**, proving per-cycle `Boot0ChipKrakenRel`
(`relAt 0/1/2`), `tickToCycle`/`extMipFn`/`m1Read` coupling, and live hardware PC drain
`0x6000_0000 → 0x6000_0300 → 0x6000_0400` in lockstep with `Boot0.Boot0Step` (scope: drains the
two pre-loaded WB/MEM stages; does NOT prove a POR-to-trampoline ICache fetch/decode prefix). -/
theorem boot0_trampoline_k2_n2_coupled :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
      (extTrace : Nat → ExtSocPeriphsState) (stTrace : Nat → MmioState 32),
      CoreBareMModeInv (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), (ramTrace 0).cache) ∧
      (∀ k, QuartzBoot0ClosedRun boot0ConcreteTramp0Quartz
        (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace k) ∧
      Boot0QuartzTraceCoupled boot0ConcreteTramp0Quartz
        (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace
        2 id (fun _ => 0#32) (fun _ _ bits => 0#bits) 2 stTrace ∧
      (let effIn := boot0EffIn (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace
       CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 0)
         .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP0 ∧
       CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 1)
         .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP1 ∧
       CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 2)
         .vexCore.cpuAclk) = Boot0.PC_START) ∧
      (stTrace 0).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP0 ∧
      (stTrace 1).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP1 ∧
      (stTrace 2).mach.pc = Boot0.pc64 Boot0.PC_START := by
  let rams0 : ChipRams18 :=
    { cache :=
        { icacheBanks := fun _ => { mem := fun _ => 0#64, rdReg := 0#64 }
        , icacheTags  := fun _ => { mem := fun _ => 0#22, rdReg := 0#22 }
        , dcacheTags  := fun _ => { mem := fun _ => 0#22, rdReg := 0#22 }
        , dcacheData  := fun _ => { mem := fun _ => 0#32, rdReg := 0#32 } }
    , mbox := fun _ => { mem := fun _ => 0#32, rdReg := 0#32 } }
  let ext0 : ExtSocPeriphsState := { regs := fun _ => 0#32, m0Log := [] }
  obtain ⟨ramTr, envTr, extTr, hRam0, hEnv0, hExt0, hQAll⟩ :=
    QuartzBoot0ClosedRun.exists_run boot0ConcreteTramp0Quartz rams0 boot0ConcreteBusEnv ext0
      (fun _ => boot0ConcreteActiveWrapIn)
  have hBare0 : CoreBareMModeInv
      (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), (ramTr 0).cache) := by
    rw [hRam0]; exact boot0Tramp0_bareMModeInv rams0.cache (fun _ _ => rfl) (fun _ _ => rfl)
  have hInv0 : ActiveTrampChipInv boot0ConcreteTramp0Quartz (envTr 0) (extTr 0)
      1#1 1#1 Boot0.PC_ENTRY_TRAMP0 Boot0.PC_ENTRY_TRAMP1 := by
    have hCsr : CsrFileRec.ofQ (cpuCsrTrap qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk)).1 =
        boot0TrampCsrFile := CsrFileRec.ofQ_toQ _
    have hCsrsAgree : csrsAgree32 (cpuCsrTrap qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk)).1
        boot0TrampKrakenCsrs :=
      ⟨by rw [hCsr]; rfl, by rw [hCsr]; rfl, by rw [hCsr]; decide, by rw [hCsr]; decide,
       by rw [hCsr]; decide, by rw [hCsr]; decide, by rw [hCsr]; rfl, by rw [hCsr]; rfl,
       by rw [hCsr]; decide, by rw [hCsr]; rfl, by rw [hCsr]; rfl, by rw [hCsr]; decide,
       by decide, by decide, by decide⟩
    have hNoIrq : NoActiveIrq (cpuCsrTrap qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk)) :=
      ⟨by rw [hCsr]; rfl, rfl, Or.inl (by rw [hCsr]; decide), Or.inl (by rw [hCsr]; rfl),
       by rw [hCsr]; rfl, by rw [hCsr]; rfl, by rw [hCsr]; rfl⟩
    have hRegs0 : qvecGet (cpuRegFile qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk)).2.2.1 =
        fun _ => 0#32 := by
      funext ⟨i, hi⟩
      exact (by decide : ∀ k : Fin 32, qvecGet (QVec.replicate 32 0#32) k = 0#32) ⟨i, hi⟩
    have hCb0 : CrossbarM2IdleInv qget(boot0ConcreteTramp0Quartz.soc.crossbar) :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨i, hi⟩ =>
          match i, hi with | 0, _ | 1, _ | 2, _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨i, hi⟩ =>
          match i, hi with | 0, _ | 1, _ | 2, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
    have hAdHw0 : BothAdaptersHwInv boot0ConcreteTramp0Quartz :=
      ⟨fun h => absurd h (by decide), trivial, fun h => absurd h (by decide), trivial⟩
    have hIrqAon0 : ∀ i : Fin 20,
        qget((qget(boot0ConcreteTramp0Quartz.soc.csrSubsys.irqBanks).getD
          IrqBankState.default i.val) .aon.pending) = 0#16 := fun ⟨i, hi⟩ => by
      have hAll : ∀ k : Fin 20,
          qget(((QVec.replicate 20 IrqBankState.default).getD
            IrqBankState.default k.val) .aon.pending) = 0#16 := by decide
      exact hAll ⟨i, hi⟩
    have hRstV0 : (ResetStatusState.ofQ
        qget(boot0ConcreteTramp0Quartz.soc.csrSubsys.resetStatus)).latchedValue =
        BOOT0_RESET_PC := by
      change (ResetStatusState.ofQ boot0ConcreteResetStatus.toQ).latchedValue = _
      rw [ResetStatusState.ofQ_toQ]; rfl
    refine
      { cpu :=
          { s2V0 := rfl, decPcEq := rfl, exV0 := rfl, exEb0 := rfl, memV_eq := rfl,
            memInfo := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            wbV_eq := rfl, wbInfo := fun _ => ⟨rfl, rfl, rfl, rfl⟩,
            ptwSh0 := ⟨rfl, rfl⟩, bootClr0 := rfl, regsZero := hRegs0,
            csrsEq := hCsrsAgree, noIrq := hNoIrq, extPrev0 := by rw [hCsr]; rfl,
            mie0 := by rw [hCsr]; rfl, sie0 := by rw [hCsr]; rfl,
            hadExc0 := rfl, excV0 := rfl, pend0 := rfl, ptwIdle := rfl, m2sV0 := rfl, s2mV0 := rfl }
      , dbgIdle := ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
                    rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      , fccEq := rfl
      , cbIdle := hCb0
      , ad0Idle := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      , ad1Idle := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      , adHwInv := hAdHw0
      , csrInv := ⟨rfl, rfl, rfl, hIrqAon0, rfl, rfl, rfl, rfl, rfl, hRstV0, rfl⟩
      , extMemEq := by rw [hEnv0]; rfl
      , envR0 := by rw [hEnv0]; rfl
      , envB0 := by rw [hEnv0]; rfl
      , extEq := hExt0 }
  let effIn := boot0EffIn (fun _ => boot0ConcreteActiveWrapIn) ramTr envTr extTr
  have hStep0 := (quartz_activeTramp_step boot0ConcreteTramp0Quartz (ramTr 0) (envTr 0) (extTr 0)
    1#1 1#1 Boot0.PC_ENTRY_TRAMP0 Boot0.PC_ENTRY_TRAMP1 hInv0 (Or.inl rfl)).1 rfl
  have hRun0 := hQAll 2 0 (by decide)
  have hInv1 : ActiveTrampChipInv
      (qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 1) (envTr 1) (extTr 1)
      1#1 0#1 Boot0.PC_ENTRY_TRAMP1 0#32 := by
    rw [hRun0.2.1, hRun0.2.2]; exact hStep0
  have hStep1 := (quartz_activeTramp_step
    (qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 1) (ramTr 1) (envTr 1) (extTr 1)
    1#1 0#1 Boot0.PC_ENTRY_TRAMP1 0#32 hInv1 (Or.inr rfl)).2 rfl
  have hRun1 := hQAll 2 1 (by decide)
  have hPc0 : CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz
      effIn 0) .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP0 := hInv0.absPc_eq_wb
  have hPc1 : CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz
      effIn 1) .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP1 := hInv1.absPc_eq_wb
  have hPc2 : CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz
      effIn 2) .vexCore.cpuAclk) = Boot0.PC_START := hStep1.1
  have hRel2 : Boot0ChipKrakenRel
      (qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 2) (envTr 2) (extTr 2)
      (mkTrampMmioState Boot0.PC_START 2) := by
    rw [hRun1.2.1, hRun1.2.2]; exact hStep1.2
  let st0 := mkTrampMmioState Boot0.PC_ENTRY_TRAMP0 0
  let st1 := mkTrampMmioState Boot0.PC_ENTRY_TRAMP1 1
  let st2 := mkTrampMmioState Boot0.PC_START 2
  let stTr : Nat → MmioState 32 := fun i => match i with | 0 => st0 | 1 => st1 | _ => st2
  let envM := extSocPeriphsMmioEnv extTr id (fun _ => 0#32) (fun _ _ bits => 0#bits)
  have hJalGen : ∀ (pc tgt : BitVec 32) (imm : Int64) (tk : Nat),
      Boot0.boot0FetchDecode pc = some (4, ⟨.JAL .x0 (.int64 imm)⟩) →
      pc + imm.toBitVec.setWidth 32 = tgt → tgt.toNat % 2 = 0 →
      Boot0.Boot0Step envM (mkTrampMmioState pc tk) (mkTrampMmioState tgt (tk + 1)) := by
    intro pc tgt imm tk hD hT hA
    have hS := Boot0.boot0Step_jal (env := envM) (st := mkTrampMmioState pc tk) rfl hD hT hA
    rwa [Boot0.regFile_set_x0] at hS
  have hIsa0 : Boot0.Boot0Step envM st0 st1 :=
    hJalGen Boot0.PC_ENTRY_TRAMP0 Boot0.PC_ENTRY_TRAMP1 0x300 0 (by decide) (by decide) (by decide)
  have hIsa1 : Boot0.Boot0Step envM st1 st2 :=
    hJalGen Boot0.PC_ENTRY_TRAMP1 Boot0.PC_START 0x100 1 (by decide) (by decide) (by decide)
  refine ⟨ramTr, envTr, extTr, stTr, hBare0, hQAll, ?_, ⟨hPc0, hPc1, hPc2⟩, rfl, rfl, rfl⟩
  exact
    { pinsOk           := fun _ _ => boot0ConcreteActiveWrapIn_pins
    , run              := hQAll 2
    , perCycleCoupling := ⟨id, rfl, rfl, fun _ _ => Or.inr rfl,
        fun t ht => by
          match t with
          | 0 => exact hInv0.toRel hPc0
          | 1 => exact hInv1.toRel hPc1
          | 2 => exact hRel2
          | m + 3 => omega,
        fun t ht _ => by
          match t with
          | 0 => exact ⟨rfl, hInv0.cpu.extPrev0.symm, fun _ _ _ _ h => by cases h⟩
          | 1 => exact ⟨rfl, hInv1.cpu.extPrev0.symm, fun _ _ _ _ h => by cases h⟩
          | m + 2 => omega⟩
    , pcEntry0         := rfl
    , mtvecInRom       := by decide
    , isaSteps         := fun i hi => by
        match i with
        | 0 => exact hIsa0
        | 1 => exact hIsa1
        | m + 2 => omega }

/-- Standalone synthetic `ExtSocPeriphsState` bus-model pin-replay witness inhabiting
`Boot0EarlyInitPinWitness` (NOTE: uses `SocStepView.boot0EarlyInit_witness_bundle`'s synthetic
bus-model pin arrays `inps`/`outs`, NOT `qBaochip1xSiliconWrap.outAt`). -/
private theorem boot0EarlyInitPinWitness_nonvacuous :
    ∃ (ext : ExtSocPeriphsState) (inps : Nat → Baochip1xSiliconWrapIn.interp)
      (outs : Nat → BitVec 2319) (k : Nat) (stEnd : MmioState 32),
      Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
        inps outs k stEnd ∧
      ExtHwInitOnPins boot0SceramWord inps outs k ∧
      ExtSocPeriphsInitialized boot0SceramWord ext ∧
      ExtPeriphsDrained ext := by
  obtain ⟨log, inps, outs, k, hEarly, hExtLog, hNoClob, hBack, hPins, hExtInit, hDr, hRef⟩ :=
    boot0EarlyInit_witness_bundle
  let ext : ExtSocPeriphsState :=
    { regs := applyM0LogWrites (fun _ => 0#32) (m0EventsOf log), m0Log := m0EventsOf log }
  let stEnd := mkConcreteMmioState Boot0.PC_ENTRY_TRAMP0 log 0
  have hRel := mkConcreteQuartzAtPc_rel Boot0.PC_ENTRY_TRAMP0 log 0 ext hRef
  have hW : Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
      inps outs k stEnd :=
    { relEnd       := hRel
    , mtvecStartTr := rfl
    , m1Init       := mkConcreteQuartzAtPc_m1 Boot0.PC_ENTRY_TRAMP0
    , earlyInit    := hEarly
    , extLog       := hExtLog
    , pinsBacked   := hBack
    , extDrained   := hDr
    , noClobber    := hNoClob }
  exact ⟨ext, inps, outs, k, stEnd, hW, hPins, hExtInit, hDr⟩

/-- **HEADLINE 4 — Zero-Hypothesis Concrete Non-Vacuity Witness
(`baochip1xSilicon_boot0_closedRun_nonvacuity`, `<= std3`):**
Proves unconditionally (ZERO uninstantiated hypotheses!) concrete inhabitation across both real
active-clock `qBaochip1xSiliconWrap` execution and unit/bus-model interfaces:
1. Concrete `Boot0QuartzInitState boot0ConcreteInitQuartz` inhabitation,
2. Live active-clock (`aclkPos = 1#1`) `qBaochip1xSiliconWrap.stepFn` on `boot0ConcreteInitQuartz`
   driving physical pin `siliconOutCoreuserVex = 0x18#8` and next-cycle `coreuserVex = 0x18#8`,
3. Live active-clock (`aclkPos = 1#1`, `rst = 1#1`) POR reset on `qBaochip1xSiliconWrap` to
   `0x6000_0000` (`CoreResetState`, `BothAdaptersHwInv`, `CsrBridgeHwInv`),
4. Live active-clock (`aclkPos = 1#1`, `SiliconFunctionalPins`) **`k = 2, n = 2`**
   `QuartzBoot0ClosedRun` + `Boot0QuartzTraceCoupled` (`boot0_trampoline_k2_n2_coupled`) advancing
   `qBaochip1xSiliconWrap`'s `CoreBridge.absPc` across `0x6000_0000 → 0x6000_0300 → 0x6000_0400`
   in per-cycle lockstep (`relAt 0/1/2`) with `Boot0.Boot0Step`,
5. Sub-word 8-bit `LBU` M0 read refinement (`M0EventRefines` at `0x5000_0001`),
6. Standalone synthetic bus-model pin-replay inhabitation of `Boot0EarlyInitPinWitness` /
   `ExtHwInitOnPins` / `ExtSocPeriphsInitialized` / `ExtPeriphsDrained` (explicitly synthetic pin
   arrays, NOT `qBaochip1xSiliconWrap.outAt`; single-transaction hardware pin backing is proved in
   `SocStepView.m0_{write,read}_roundtrip_to_pins_and_log`),
7. Universal totality of `SiliconBoot0ClosedRun.exists_run`, and
8. Zero-hypothesis RFC 8032 strict Ed25519ph signature witness, all 4 burned-in 192-byte
   `MemHasVerifyingKey` keys, and concrete `Boot0Steps` early-init execution! -/
theorem baochip1xSilicon_boot0_closedRun_nonvacuity :
    Boot0QuartzInitState boot0ConcreteInitQuartz ∧
    (let res := qBaochip1xSiliconWrap.stepFn boot0ConcreteInitQuartz boot0ConcreteActiveWrapIn
     siliconOutCoreuserVex (projSiliconOut res.2) = BOOT0_COREUSER_VEX_BOOT0 ∧
     (coreUserOf res.1).pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0) ∧
    (let rstIn := qupd(boot0ConcreteActiveWrapIn with func.rst := 1#1)
     let st1 := (qBaochip1xSiliconWrap.stepFn Baochip1xState.default rstIn).1
     let cpu1 := qget(st1.vexCore.cpuAclk)
     CoreBridge.absPc cpu1 = Boot0.BOOT0_START ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).privilege = .M ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).satp = 0#32 ∧
     (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).mtvec = Boot0.BOOT0_START ∧
     CoreResetState cpu1 ∧ BothAdaptersHwInv st1 ∧ CsrBridgeHwInv (csrBridgeOf st1)) ∧
    (∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
       (extTrace : Nat → ExtSocPeriphsState) (stTrace : Nat → MmioState 32),
       CoreBareMModeInv (qget(boot0ConcreteTramp0Quartz.vexCore.cpuAclk), (ramTrace 0).cache) ∧
       (∀ k, QuartzBoot0ClosedRun boot0ConcreteTramp0Quartz
         (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace k) ∧
       Boot0QuartzTraceCoupled boot0ConcreteTramp0Quartz
         (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace
         2 id (fun _ => 0#32) (fun _ _ bits => 0#bits) 2 stTrace ∧
       (let effIn := boot0EffIn (fun _ => boot0ConcreteActiveWrapIn) ramTrace envTrace extTrace
        CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 0)
          .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP0 ∧
        CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 1)
          .vexCore.cpuAclk) = Boot0.PC_ENTRY_TRAMP1 ∧
        CoreBridge.absPc qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteTramp0Quartz effIn 2)
          .vexCore.cpuAclk) = Boot0.PC_START) ∧
       (stTrace 0).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP0 ∧
       (stTrace 1).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP1 ∧
       (stTrace 2).mach.pc = Boot0.pc64 Boot0.PC_START) ∧
    M0EventRefines (.read 0x5000_0001#32 0xab#32 8) (.read 0x5000_0001#32 0x0000_ab00#32 32) ∧
    (∃ (ext : ExtSocPeriphsState) (inps : Nat → Baochip1xSiliconWrapIn.interp)
       (outs : Nat → BitVec 2319) (k : Nat) (stEnd : MmioState 32),
       Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
         inps outs k stEnd ∧
       ExtHwInitOnPins boot0SceramWord inps outs k ∧
       ExtSocPeriphsInitialized boot0SceramWord ext ∧
       ExtPeriphsDrained ext) ∧
    (∀ (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
         BitVec Baochip1xState.size × BitVec 2319) (a0 : BitVec Baochip1xState.size)
       (rams0 : ChipRams18),
       ∃ ramTrace envTrace extTrace,
         ramTrace 0 = rams0 ∧
         ∀ k, SiliconBoot0ClosedRun siliconStep a0 (fun _ => boot0ConcreteActiveWrapIn)
           ramTrace envTrace extTrace k) ∧
    (Boot0.rfc8032Ed25519phStrictOracle.validPubkey Boot0.rfc8032DemoPk ∧
     Boot0.rfc8032Ed25519phStrictOracle.sigAccepted Boot0.rfc8032DemoPk Boot0.rfc8032DemoSig
       Boot0.BOOT1_START 0#32 0#32 Boot0.boot0ConcreteDmem ∧
     (∀ k : Fin 4, ∃ dmemVk : Mem 32,
       Boot0.MemHasVerifyingKey dmemVk 0x611f_0000#32 (Boot0.bao1xBoot0Pubkeys k).pk ∧
       Boot0.rfc8032Ed25519phStrictOracle.validPubkey (Boot0.bao1xBoot0Pubkeys k).pk) ∧
     (∃ nCu stCu, Boot0.Boot0Steps Boot0.boot0ConcreteEnv nCu Boot0.boot0ConcreteInitState stCu ∧
       stCu.mach.pc = Boot0.pc64 0x6000_2c18#32 ∧ Boot0.RrcSecModeInit stCu.mmioLog ∧
       Boot0.CoreUserBoot0Init stCu.mmioLog)) := by
  have hInit := mkConcreteQuartzAtPc_init Boot0.PC_ENTRY_TRAMP0
  have hLive := qBaochip1x_boot0Init_coreuserVex_0x18 boot0ConcreteInitQuartz
    boot0ConcreteActiveWrapIn hInit boot0ConcreteActiveWrapIn_pins rfl rfl
  have hPor :
      let rstIn := qupd(boot0ConcreteActiveWrapIn with func.rst := 1#1)
      let st1 := (qBaochip1xSiliconWrap.stepFn Baochip1xState.default rstIn).1
      let cpu1 := qget(st1.vexCore.cpuAclk)
      CoreBridge.absPc cpu1 = Boot0.BOOT0_START ∧
      (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).privilege = .M ∧
      (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).satp = 0#32 ∧
      (CoreBridge.absCsrFile qget(cpu1.csrTrap.file)).mtvec = Boot0.BOOT0_START ∧
      CoreResetState cpu1 ∧ BothAdaptersHwInv st1 ∧ CsrBridgeHwInv (csrBridgeOf st1) := by
    let rstIn := qupd(boot0ConcreteActiveWrapIn with func.rst := 1#1)
    have hR := Boot0.qBaochip1xSiliconWrap_reset_to_boot0 Baochip1xState.default rstIn
      (siliconFunctionalPins_activeWithRst 1#1) rfl rfl rfl
    exact ⟨hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.1⟩
  have hE2e := Boot0.bao1xBoot0_endToEnd_nonvacuity_witness
  have hRfc := Boot0.rfc8032_strict_sig_nonvacuous Boot0.boot0ConcreteDmem
  refine ⟨hInit, ⟨hLive.1, hLive.2.1⟩, hPor, boot0_trampoline_k2_n2_coupled,
    m0EventRefines_lbu_nonvacuous, boot0EarlyInitPinWitness_nonvacuous, ?_,
    ⟨hRfc.1, hRfc.2.1, Boot0.memHasVerifyingKey_nonvacuous_boot0_pubkeys 0x611f_0000#32,
     hE2e.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  intro siliconStep a0 r0
  obtain ⟨rT, eT, xT, hR0, _, _, hSiAll⟩ :=
    SiliconBoot0ClosedRun.exists_run siliconStep a0 r0 boot0ConcreteBusEnv
      { regs := fun _ => 0#32, m0Log := [] } (fun _ => boot0ConcreteActiveWrapIn)
  exact ⟨rT, eT, xT, hR0, hSiAll⟩

/-! ## 5. Axiom Hygiene Audit (`<= std3`: strictly `[propext, Classical.choice, Quot.sound]`) -/

/-- Short-named `<= 100c` axiom-guard theorems transitively exercising each of the 4 headlines. -/
theorem boot0Quartz_e2e_ax
    (q0 : Baochip1xState.interp) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (tickToCycle : Nat → Nat) (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (n : Nat) (stTrace : Nat → MmioState 32) (oracle : Boot0.SigCheckOracle)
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
    Boot0QuartzInitState
      (qBaochip1xSiliconWrap.stateAt q0 (boot0EffIn inputs ramTrace envTrace extTrace) k) :=
  (baochip1xQuartz_boot0_earlyInit_and_security q0 inputs ramTrace envTrace extTrace k
    tickToCycle extMipFn m1Read n stTrace oracle hCoupled hEmpty0 hValidStrb
    hMtvec hM1 hEarly hExtLog hPinsBacked hExtDrained hNoClob).2.1

theorem boot0Silicon_earlyInit_ax
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat) (stEnd : MmioState 32)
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
    ExtSocPeriphsInitialized boot0SceramWord (extTrace k) :=
  (baochip1xSilicon_boot0_earlyInit_of_cert hCert a0 inputs ramTrace envTrace extTrace k
    stEnd hPins hSiRun hEmpty0 hValidWr hInitW).2.2.1

theorem boot0Silicon_secCrypto_ax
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
    Boot0.boot0AuditCaveats.holds :=
  (baochip1xSilicon_boot0_security_and_crypto_of_cert hCert extTrace tickToCycle extMipFn
    m1Read oracle).2.2.1.2

theorem boot0Silicon_nonvacuity_ax : Boot0QuartzInitState boot0ConcreteInitQuartz :=
  baochip1xSilicon_boot0_closedRun_nonvacuity.1

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0Quartz_e2e_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Quartz_e2e_ax

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0Silicon_earlyInit_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Silicon_earlyInit_ax

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0Silicon_secCrypto_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Silicon_secCrypto_ax

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.boot0Silicon_nonvacuity_ax'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Silicon_nonvacuity_ax

end -- public section

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
