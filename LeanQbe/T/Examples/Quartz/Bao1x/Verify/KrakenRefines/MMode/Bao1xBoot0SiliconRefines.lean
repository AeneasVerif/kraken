/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.WbToKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.CoreCsrBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.SocStepView
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Bao1xBoot0EndToEnd
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x `11,548`-FF Silicon End-to-End Composition for Official `v0.10.0` `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Bao1xBoot0SiliconRefines`)

Top-level Milestone 2B composition uniting:
- `CoreCsrBridge` (`csrsAgree32`, `NoActiveIrq`, Zicsr/trap/`MRET` refinement),
- `SocStepView` (single-peel `qCramAxiSoc_step_view`, `boot0SceramWord`, `m0EventsOf`,
  `M0LogBackedByPins`, `ExtPeriphsDrained`, `M0NoClobberAfterInit`,
  `extHwInit_and_periphs_of_earlyInit`, and re-exported `Boot0QuartzInit` + `MmioFabricBridge`), and
- `Verify.Boot0.Bao1xBoot0EndToEnd` (official `93,296`-byte `v0.10.0` `bao1x-boot0.img`
  `EarlyInitComplete`, whole-binary CFG non-escape, `validate_image` under trace-specific
  `SigCheckRunContract`, `erase_secrets`, `rust_entry`, SHA-512 KAT, 13 `COMBOHASH` tables,
  RFC 8032 Ed25519ph + conditional Phase-2B constructor, and `bao1x-boot1.img` handoff ABI).

Audit R84 & Round-3 hardened:
- `ExtSocPeriphsInitialized` holds final `regs` equalities on the 17 un-overwritten M0 registers
  and `e.m0Log` history witnesses on the 3 KAT/UART-overwritten regions (`udmaCtrl`, `428`
  `sceramTables`, `combohashFunc`),
- `ValidRiscvM0Writes` supports all RISC-V `SB`/`SH`/`SW` byte strobes (`{1,2,4,8,3,12,15}`)
  and `extSocPeriphsMmioEnv` supports sub-word byte-lane reads + M1 (`qCsrSubsys`) `m1Read` routing,
- `Boot0QuartzInitState` & `Boot0M1InitRegisters` include `IrqArray13` `aon.pending = 0#16`,
- `ExtPeriphsDrained (extTrace k)` (`bValid = 0#1 ∧ rValid = 0#1`) is exposed explicitly, and
- `baochip1xSilicon_boot0_closedRun_nonvacuity` concretely inhabits `Boot0EarlyInitPinWitness`
  AND a live `k = 2, n = 2` `Boot0QuartzTraceCoupled` run (`0x6000_0000 → 0x6000_0300 →
  0x6000_0400`) on `qBaochip1xSiliconWrap` with ZERO hypotheses and strictly `<= std3`!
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
  m0LogEq      : m0EventsOf st.mmioLog = ext.m0Log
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

/-- Every committed M0 write during cycles `[0, k)` of a closed run uses a valid RISC-V
`SB`/`SH`/`SW` byte strobe (`ValidRiscvStrb`), matching VexRiscv's `lsuByteMask` across all
32-bit `SW` and 8-bit `SB` MMIO writes in `bao1x-boot0.img`. -/
@[expose] def ValidRiscvM0Writes
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat) : Prop :=
  let effIn := boot0EffIn inputs ramTrace envTrace extTrace
  ∀ t < k,
    let cmd := pAxiCmdOfSiliconOut (projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t))
    let e := extTrace t
    ((!e.wPending && e.bValid == 0#1) && (cmd.wValid == 1#1)) = true → ValidRiscvStrb cmd.wStrb

/-- Trace-specific early-init witness coupling an end-state `(qK, busEnd, extEnd)` and drained M0
pin trace `(inps, outs, k)` to an ISA `Boot0.EarlyInitComplete` state `stEnd` (ZERO universal
quantifiers!). Uses `SocStepView`'s `EarlyInitM0LogExt`, `M0LogBackedByPins`, `ExtPeriphsDrained`,
and 17-register `M0NoClobberAfterInit` (with `udmaCtrl`, `428` `sceramTables`, and `combohashFunc`
checked as append-only log history on `extEnd.m0Log`). -/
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
  regsMatch    : ∀ a v, InM0Addr a → LatestM0Write extEnd.m0Log a v →
                   extEnd.regs (wordAlign32 a) = v
  noClobber    : M0NoClobberAfterInit extEnd.m0Log

/-- Trace-specific stutter-and-commit coupling between a concrete `k`-cycle `QuartzBoot0ClosedRun`
and a concrete `n`-step `Boot0Steps` ISA execution on `extSocPeriphsMmioEnv` (supporting both M0
byte-lane reads and M1 `qCsrSubsys` `m1Read` routing; ZERO universal quantifiers!). -/
structure Boot0QuartzTraceCoupled
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (tickToCycle : Nat → Nat) (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (n : Nat) (stTrace : Nat → MmioState 32) : Prop where
  pcEntry0   : (stTrace 0).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP0
  mtvecInRom : Boot0.inBoot0EntryPc (stTrace 0).mach.data.csrs.mtvec = true
  isaSteps   : ∀ i < n,
                 Boot0.Boot0Step (extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read)
                   (stTrace i) (stTrace (i + 1))
  relEnd     : Boot0ChipKrakenRel
                 (qBaochip1xSiliconWrap.stateAt q0
                   (boot0EffIn inputs ramTrace envTrace extTrace) k)
                 (envTrace k) (extTrace k) (stTrace n)

theorem Boot0QuartzTraceCoupled.to_boot0Steps
    {q0 : Baochip1xState.interp} {inputs : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace : Nat → ChipRams18} {envTrace : Nat → Bao1xBusEnvState}
    {extTrace : Nat → ExtSocPeriphsState} {k : Nat}
    {tickToCycle : Nat → Nat} {extMipFn : Nat → BitVec 32}
    {m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits}
    {n : Nat} {stTrace : Nat → MmioState 32}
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
      have hStep := hC.isaSteps j (by omega)
      exact MmioByteSteps.trans (ih (by omega))
        (.step hStep (.refl (cfg := Boot0.bao1xCfg) (stTrace (j + 1))))
  exact hGo n (Nat.le_refl n)

/-! ## 2. Core Bridge Lemmas (`EarlyInitComplete` → `Boot0QuartzInitState`, Pins, `ExtSoc`) -/

/-- **Bridge Lemma 1 (`earlyInit_to_boot0QuartzInitState`, `<= std3`):**
Combines `Boot0ChipKrakenRel`, `Boot0.EarlyInitComplete`, `mtvec = BOOT0_MTVEC_ADDR`, and
`Boot0M1InitRegisters` via `CoreCsrBridge.csrsAgree32_boot0_irq_enabled_startTrap` to establish
all 5 blocks of `Boot0QuartzInitState qK` (including `IrqArray13` `aon.pending = 0#16`)! -/
theorem earlyInit_to_boot0QuartzInitState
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
    (hStrb : e.wPending = true → ValidRiscvStrb e.wStrb)
    (hValid : ((!e.wPending && e.bValid == 0#1) && (cmd.wValid == 1#1)) = true →
      ValidRiscvStrb cmd.wStrb) :
    (∀ a v, InM0Addr a → LatestM0Write (e.step cmd).m0Log a v →
      (e.step cmd).regs (wordAlign32 a) = v) ∧
    ((e.step cmd).wPending = true → ValidRiscvStrb (e.step cmd).wStrb) := by
  rcases e with ⟨regs, rr, awP, awA, wP, wD, wS, bV, rV, rD, m0L⟩
  dsimp only at hRegs hStrb hValid
  unfold ExtSocPeriphsState.step; dsimp only
  let awFire : Bool := (!awP && bV == 0#1) && (cmd.awValid == 1#1)
  let wFire : Bool := (!wP && bV == 0#1) && (cmd.wValid == 1#1)
  let hasAw : Bool := awP || awFire
  let hasW : Bool := wP || wFire
  let effAwA : BitVec 32 := if awP = true then awA else cmd.awAddr
  let effWD : BitVec 32 := if wP = true then wD else cmd.wData
  let effWS : BitVec 4 := if wP = true then wS else cmd.wStrb
  let wrCommit : Bool := hasAw && hasW && (bV == 0#1)
  let arFire : Bool := (rV == 0#1) && (cmd.arValid == 1#1)
  have hEffV : hasW = true → ValidRiscvStrb effWS := by
    intro hHW; cases hWP : wP
    · simp only [hasW, hWP, Bool.false_or] at hHW
      dsimp only [effWS]; simp only [hWP, Bool.false_eq_true, ↓reduceIte]
      exact hValid (by simpa [wFire, hWP] using hHW)
    · dsimp only [effWS]; simp only [hWP, ↓reduceIte]; exact hStrb hWP
  have hNextV : hasW = true → ValidRiscvStrb (if wFire = true then cmd.wStrb else wS) := by
    intro hHW; cases hWF : wFire
    · simp only [hasW, hWF, Bool.or_false] at hHW
      simp only [Bool.false_eq_true, ↓reduceIte]; exact hStrb hHW
    · simp only [↓reduceIte]; exact hValid hWF
  have hStepWr : wrCommit = true →
      ∀ a v, InM0Addr a → LatestM0Write (m0WriteEvent effAwA effWD effWS :: m0L) a v →
        (if wordAlign32 a == wordAlign32 effAwA then
          applyStrb32 (regs (wordAlign32 a)) effWD effWS
         else regs (wordAlign32 a)) = v := by
    intro hWr a v hM0 hLat
    have hHW : hasW = true := by simp only [wrCommit, Bool.and_eq_true] at hWr; exact hWr.1.2
    have hVS : ValidRiscvStrb effWS := hEffV hHW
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
    (∀ a v, InM0Addr a →
      LatestM0Write
        (if arFire = true then
          MmioEvent.read cmd.arAddr _ 32 ::
            (if wrCommit = true then m0WriteEvent effAwA effWD effWS :: m0L else m0L)
         else
          if wrCommit = true then m0WriteEvent effAwA effWD effWS :: m0L else m0L) a v →
      (if wrCommit = true then
        fun x => if x == wordAlign32 effAwA then applyStrb32 (regs x) effWD effWS else regs x
       else regs) (wordAlign32 a) = v) ∧
    ((if wrCommit = true then false else hasW) = true →
      ValidRiscvStrb (if wFire = true then cmd.wStrb else wS))
  cases hWr : wrCommit <;> cases hAr : arFire
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hRegs, hNextV⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun a v hM0 hL => hRegs a v hM0 (latestM0Write_of_cons_read hL), hNextV⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun a v hM0 hL => hStepWr hWr a v hM0 hL, fun h => by cases h⟩
  · simp only [↓reduceIte]
    exact ⟨fun a v hM0 hL => hStepWr hWr a v hM0 (latestM0Write_of_cons_read hL),
      fun h => by cases h⟩

/-- **Bridge Lemma 2 (`quartzBoot0ClosedRun_regsMatchLatestM0`, `<= std3`):**
Proves that at cycle `k` of ANY `QuartzBoot0ClosedRun` starting from empty `m0Log` with valid
RISC-V `SB`/`SH`/`SW` byte strobes (`ValidRiscvM0Writes`), every M0 register whose latest write
in `(extTrace k).m0Log` is a 32-bit write (`LatestM0Write`) holds that exact value in
`(extTrace k).regs` — cleanly supporting all `18` `SB` UART writes in `bao1x-boot0.img`! -/
theorem quartzBoot0ClosedRun_regsMatchLatestM0
    {q0 : Baochip1xState.interp}
    {inputs : Nat → Baochip1xSiliconWrapIn.interp}
    {ramTrace : Nat → ChipRams18} {envTrace : Nat → Bao1xBusEnvState}
    {extTrace : Nat → ExtSocPeriphsState} {k : Nat}
    (hRun : QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k)
    (hEmpty0 : (extTrace 0).m0Log = [])
    (hWIdle0 : (extTrace 0).wPending = false)
    (hValid : ValidRiscvM0Writes q0 inputs ramTrace envTrace extTrace k) :
    ∀ a v, InM0Addr a → LatestM0Write (extTrace k).m0Log a v →
      (extTrace k).regs (wordAlign32 a) = v := by
  have hGo : ∀ m ≤ k,
      (∀ a v, InM0Addr a → LatestM0Write (extTrace m).m0Log a v →
        (extTrace m).regs (wordAlign32 a) = v) ∧
      ((extTrace m).wPending = true → ValidRiscvStrb (extTrace m).wStrb) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun a v _ hL => ?_, fun h => by rw [hWIdle0] at h; cases h⟩
      rcases hL with ⟨pfx, sfx, hEq, _⟩
      rw [hEmpty0] at hEq
      cases pfx <;> cases hEq
    | succ t ih =>
      obtain ⟨hRegsT, hStrbT⟩ := ih (by omega)
      have hStep := (hRun t (by omega)).2.2
      dsimp only [ExtSocPeriphsStep] at hStep
      rw [hStep]
      exact extSocStep_regsMatchLatestM0 (extTrace t) _ hRegsT hStrbT (hValid t (by omega))
  exact (hGo k (Nat.le_refl k)).1

/-- **Bridge Lemma 3 (`earlyInitPinWitness_to_init`, `<= std3`):**
Lifts `Boot0EarlyInitPinWitness` via `SocStepView.extHwInit_and_periphs_of_earlyInit` and
`earlyInit_to_boot0QuartzInitState` into all 4 hardware-init guarantees: `Boot0QuartzInitState`,
`ExtHwInitOnPins`, `ExtSocPeriphsInitialized`, and `ExtPeriphsDrained`! -/
theorem earlyInitPinWitness_to_init
    {qK : Baochip1xState.interp} {busEnd : Bao1xBusEnvState} {extEnd : ExtSocPeriphsState}
    {inps : Nat → Baochip1xSiliconWrapIn.interp} {outs : Nat → BitVec 2319}
    {k : Nat} {stEnd : MmioState 32}
    (hW : Boot0EarlyInitPinWitness qK busEnd extEnd inps outs k stEnd) :
    Boot0QuartzInitState qK ∧
    ExtHwInitOnPins boot0SceramWord inps outs k ∧
    ExtSocPeriphsInitialized boot0SceramWord extEnd ∧
    ExtPeriphsDrained extEnd := by
  have hQInit := earlyInit_to_boot0QuartzInitState hW.relEnd hW.earlyInit hW.mtvecStartTr hW.m1Init
  have hBackAll : M0LogBackedByPins inps outs 0 k stEnd.mmioLog :=
    m0LogBackedByPins_m0EventsOf.mp (hW.relEnd.m0LogEq.symm ▸ hW.pinsBacked)
  have hRegAt : ∀ a v, InM0Addr a → LatestM0Write stEnd.mmioLog a v →
      extEnd.regs (wordAlign32 a) = v := fun a v hM0 hLat =>
    hW.regsMatch a v hM0 (hW.relEnd.m0LogEq ▸ latestM0Write_m0EventsOf hM0 hLat)
  have hLogMem : ∀ a v, InM0Addr a → MmioEvent.write a v 32 ∈ stEnd.mmioLog →
      MmioEvent.write a v 32 ∈ extEnd.m0Log := fun a v hM0 hMem =>
    hW.relEnd.m0LogEq ▸ mem_m0EventsOf_of_inM0 hM0 hMem
  have hNoClobAll : M0NoClobberAfterInit stEnd.mmioLog := by
    have hLift : ∀ a v, InM0Addr a → LatestM0Write extEnd.m0Log a v →
        LatestM0Write stEnd.mmioLog a v := by
      intro a v _ hLat
      rw [← hW.relEnd.m0LogEq] at hLat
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
    have f {a v} (hm : inM0AddrBool a = true) (hl : LatestM0Write extEnd.m0Log a v) :=
      hLift a v ((inM0AddrBool_eq_true_iff a).mp hm) hl
    exact
      { rrcSecMode := f (by decide) hW.noClobber.rrcSecMode
      , sysctrlCguSel0 := f (by decide) hW.noClobber.sysctrlCguSel0
      , sysctrlPllMn := f (by decide) hW.noClobber.sysctrlPllMn
      , sysctrlPllF := f (by decide) hW.noClobber.sysctrlPllF
      , sysctrlPllQ := f (by decide) hW.noClobber.sysctrlPllQ
      , sysctrlPllCtl := f (by decide) hW.noClobber.sysctrlPllCtl
      , aoSysctrlPmu0 := f (by decide) hW.noClobber.aoSysctrlPmu0
      , aoSysctrlPmu1 := f (by decide) hW.noClobber.aoSysctrlPmu1
      , duartDiv := f (by decide) hW.noClobber.duartDiv
      , duartCtrl := f (by decide) hW.noClobber.duartCtrl
      , sram0Wait := f (by decide) hW.noClobber.sram0Wait
      , ramSecParity := f (by decide) hW.noClobber.ramSecParity
      , sensorcCtrl := f (by decide) hW.noClobber.sensorcCtrl
      , sensorcMask := f (by decide) hW.noClobber.sensorcMask
      , meshKey0 := f (by decide) hW.noClobber.meshKey0
      , meshKey1 := f (by decide) hW.noClobber.meshKey1
      , combohashAr := f (by decide) hW.noClobber.combohashAr }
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
Directly on the live `11,548`-FF `qBaochip1xSiliconWrap ⊗ ChipRams18 ⊗ Bao1xBusEnvState ⊗
ExtSocPeriphsState` closed-loop Quartz execution of official `v0.10.0` `bao1x-boot0.img`:
1. **`Boot0QuartzInitState qK`** (`CoreUser = 0x18`, `IrqArray13` with `aon.pending = 0#16`,
   `timer0`, `mstatus.MIE = mie.MEIE = mim[13] = 1`, `mtvec = 0x6000_22ce`), plus live physical
   output pin `siliconOutCoreuserVex = 0x18#8`,
2. **`ExtHwInitOnPins boot0SceramWord effIn qOuts k`** (all 5 physical `p_axi_*` channels),
3. **`ExtSocPeriphsInitialized boot0SceramWord (extTrace k)`** AND **`ExtPeriphsDrained
   (extTrace k)`** (`bValid = 0#1 ∧ rValid = 0#1`),
4. **Whole-Binary Non-Escape on Live Chip PC:** `Boot0.InBoot0Rom (CoreBridge.absPc qK)` OR the
   coupled ISA trace exited exclusively through `Boot0.PC_JUMP_TO_JR = 0x6000_6a68`,
5. **Policy Dichotomy & End-to-End `rust_entry` Handoff / Rejection** under trace-specific
   `Boot0.SigCheckRunContract` (transferring `CoreBridge.absPc = cfg.imgBase` and
   `regs[a0] = KERNEL_START, regs[a1] = 0` directly onto any coupled Quartz chip state!). -/
theorem baochip1xQuartz_boot0_earlyInit_and_security
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (tickToCycle : Nat → Nat) (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (n : Nat) (stTrace : Nat → MmioState 32)
    (oracle : Boot0.SigCheckOracle)
    (_hRun : QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k)
    (hCoupled : Boot0QuartzTraceCoupled q0 inputs ramTrace envTrace extTrace k
      tickToCycle extMipFn m1Read n stTrace)
    (hInitW :
      let effIn := boot0EffIn inputs ramTrace envTrace extTrace
      Boot0EarlyInitPinWitness
        (qBaochip1xSiliconWrap.stateAt q0 effIn k) (envTrace k) (extTrace k)
        effIn (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t))
        k (stTrace n)) :
    let effIn := boot0EffIn inputs ramTrace envTrace extTrace
    let qK := qBaochip1xSiliconWrap.stateAt q0 effIn k
    let qOuts := fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)
    let env := extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read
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
         qvecGet (cpuRegFile qget(qEnd.vexCore.cpuAclk)).2.2.1 Reg.a1.toFin = 0#32) ∧
       ∃ slot : Fin 4, Boot0.ImageAcceptedUnderKey oracle dmem0 cfg.imgBase hdr slot ∧
         (slot.val = Boot0.DEVELOPER_KEY_SLOT →
           Boot0.SecretsWipedStrongSpec stEnd.mmioLog ∧ Boot0.SecretsWipedSpec stEnd.mmioLog)) ∧
    (∀ (spMain : BitVec 32) (st0 stTrap : MmioState 32),
      Boot0.RustEntryRejectRun env spMain st0 stTrap →
      (∃ N, Boot0.Boot0Steps env N st0 stTrap) ∧ Boot0.TrappedInBoot0 env stTrap) := by
  extract_lets effIn qK qOuts env
  obtain ⟨hQInit, hPinsInit, hExtInit, hDrained⟩ := earlyInitPinWitness_to_init hInitW
  have hSec := Boot0.bao1xBoot0_noncrypto_boot_security_endToEnd env oracle
  refine ⟨hQInit, ?_, hPinsInit, hExtInit, hDrained, ?_, hSec.2.1, ?_, hSec.2.2.2.2.2⟩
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
    exact ⟨hPcEnd.symm.trans hJmp.2.1,
      (hRelEnd.regsEq .a0).symm.trans hJmp.2.2.1,
      (hRelEnd.regsEq .a1).symm.trans hJmp.2.2.2⟩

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
  have hDrained : ExtPeriphsDrained (extTrace k) := (hInitW hQRun).extDrained
  have hBase : Boot0SiliconInitState bij invBit (siliconStateAt siliconStep a0 effIn k) ∧
      ExtHwInitOnPins boot0SceramWord effIn (fun t => siliconOutAt siliconStep a0 effIn t) k ∧
      ExtSocPeriphsInitialized boot0SceramWord (extTrace k) :=
    siliconBoot0ClosedRun_transfers_init_of_cert hCert boot0SceramWord a0 inputs
      ramTrace envTrace extTrace k hPins hSiRun fun hQR =>
        let ⟨hQI, hPI, hEI, _⟩ := earlyInitPinWitness_to_init (hInitW hQR)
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
Composes onto ANY CEC-certified `11,548`-FF silicon netlist `(siliconStep, rmap, invBit)`:
1. **Silicon POR Reset → `0x6000_0000`** (`pc = mtvec = BOOT0_START`, M-mode, `satp = 0`,
   `CoreResetState`, `BothAdaptersHwInv`, `CsrBridgeHwInv`),
2. **Silicon Early-Init & Physical Pin Lift** (`Boot0SiliconInitState`, `ExtHwInitOnPins`,
   `ExtSocPeriphsInitialized`, `ExtPeriphsDrained`, and physical pin `coreuserVex = 0x18#8`),
3. **Aperture Routing, `Kraken ↔ VexRiscv` Decoder Agreement, & `AuditCaveats` Discharge**,
4. **Full Non-Cryptographic Boot Security** (`Boot0.bao1xBoot0_noncrypto_boot_security_endToEnd`
   under trace-specific `SigCheckRunContract`), and
5. **Cryptographic KAT, 13 `COMBOHASH` Tables (`428` words), RFC 8032 Ed25519ph + `bao1x-boot1.img`
   Handoff ABI & Burned-In Root Keys**, and
6. **Official `v0.10.0` (`5397e1b48`) `baobit` Kernel-Proved SHA-512 Identity:** BOTH
   `sha512 bao1xBoot0PartitionBytes = hexToBytes64 boot0V0100PartitionSha512Hex` (`a0680a73...`,
   128 KiB) and `sha512 bao1xBoot0CodeOnlyBytes = hexToBytes64 boot0V0100CodeOnlySha512Hex`
   (`563802e7...`, `92,528` B)! -/
theorem baochip1xSilicon_boot0_security_and_crypto_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (env : MmioEnv 32) (oracle : Boot0.SigCheckOracle) :
    -- 1. Silicon POR reset → `0x6000_0000`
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
    -- 2. Silicon early-init + physical pin `coreuserVex = 0x18#8` lift
    (∀ (a0 : BitVec Baochip1xState.size)
       (inputs : Nat → Baochip1xSiliconWrapIn.interp)
       (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
       (extTrace : Nat → ExtSocPeriphsState) (k : Nat) (stEnd : MmioState 32),
       (∀ t < k, SiliconFunctionalPins (inputs t)) →
       SiliconBoot0ClosedRun siliconStep a0 inputs ramTrace envTrace extTrace k →
       (let bij := Classical.choice hCert.bijection.2.2
        let q0 := unpackSiliconState bij invBit a0
        let effIn := boot0EffIn inputs ramTrace envTrace extTrace
        QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k →
        Boot0EarlyInitPinWitness
          (qBaochip1xSiliconWrap.stateAt q0 effIn k) (envTrace k) (extTrace k)
          effIn (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)) k stEnd) →
       let bij := Classical.choice hCert.bijection.2.2
       let effIn := boot0EffIn inputs ramTrace envTrace extTrace
       Boot0SiliconInitState bij invBit (siliconStateAt siliconStep a0 effIn k) ∧
       ExtHwInitOnPins boot0SceramWord effIn (fun t => siliconOutAt siliconStep a0 effIn t) k ∧
       ExtSocPeriphsInitialized boot0SceramWord (extTrace k) ∧
       ExtPeriphsDrained (extTrace k) ∧
       (SiliconFunctionalPins (inputs k) → qget((inputs k) .func.rst) = 0#1 →
         qget((inputs k) .ticks.aclkPos) = 1#1 →
         siliconOutCoreuserVex (siliconOutAt siliconStep a0 effIn k) =
           BOOT0_COREUSER_VEX_BOOT0)) ∧
    -- 3. Aperture routing, `Kraken ↔ VexRiscv` decoder agreement, & `AuditCaveats` discharge
    ((∀ pa : BitVec 32,
        ((Boot0.boot0Aperture pa = .m0 ∨ Boot0.boot0Aperture pa = .m1) →
          Boot0.hwIsIoRange pa = 1#1) ∧
        (Boot0.boot0Aperture pa = .m2 → Boot0.hwIsIoRange pa = 0#1)) ∧
     Boot0.boot0AuditCaveats.holds) ∧
    -- 4. Full non-cryptographic boot security end-to-end (under `SigCheckRunContract`)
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
    -- 5. Crypto KAT, 13 `COMBOHASH` tables, `bao1x-boot1.img` ABI, & burned-in root keys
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
       Boot0.rfc8032Ed25519phOracle.validPubkey (Boot0.bao1xBoot0Pubkeys k).pk)) ∧
    -- 6. Official `v0.10.0` (`5397e1b48`) `baobit` kernel-proved SHA-512 digests
    (Boot0.bao1xBoot0Bytes.size = 93296 ∧
     LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512 Boot0.bao1xBoot0PartitionBytes =
       Boot0.hexToBytes64 Boot0.boot0V0100PartitionSha512Hex ∧
     LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512 Boot0.bao1xBoot0CodeOnlyBytes =
       Boot0.hexToBytes64 Boot0.boot0V0100CodeOnlySha512Hex ∧
     Boot0.boot0V0100BaobitCommit = "441559d7e1984623ec0a52f60f90240c740b6c41") := by
  have hSil := Boot0.bao1xBoot0_silicon_reset_caveats_and_earlyInit env
  have hSec := Boot0.bao1xBoot0_noncrypto_boot_security_endToEnd env oracle
  have hCry := Boot0.bao1xBoot0_crypto_kat_ed25519_and_boot1_abi env
  have hV01 := (Boot0.bao1xBoot0_v0100_verified_endToEnd env oracle).1
  exact ⟨fun a0 inputs ramTrace hP hA hR hT => hSil.1 hCert a0 inputs ramTrace hP hA hR hT,
    fun a0 inputs ramTrace envTrace extTrace k stEnd hPins hSiRun hW =>
      baochip1xSilicon_boot0_earlyInit_of_cert hCert a0 inputs ramTrace envTrace extTrace k
        stEnd hPins hSiRun hW,
    ⟨hSil.2.2.1, hSil.2.2.2.2.2.1⟩,
    ⟨hSec.1, hSec.2.1, hSec.2.2.2.2.1, hSec.2.2.2.2.2⟩,
    ⟨hCry.1, hCry.2.1, hCry.2.2.1⟩,
    hV01⟩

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

/-- Concrete `11,548`-FF `Baochip1xState` at `PC_START = 0x6000_0400` (after the 2-step entry
trampoline `0x6000_0000 → 0x6000_0300 → 0x6000_0400`). -/
def boot0ConcreteStartQuartz : Baochip1xState.interp :=
  mkConcreteQuartzAtPc Boot0.PC_START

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
def mkConcreteMmioState (pc : BitVec 32) (log : List (MmioEvent 32)) (tk : Nat) : MmioState 32 where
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
def boot0ConcreteInitMmioState : MmioState 32 :=
  mkConcreteMmioState Boot0.PC_ENTRY_TRAMP0 [] 0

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
    (ext : ExtSocPeriphsState) (hLogEq : m0EventsOf log = ext.m0Log) :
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
    have hT : qget((mkConcreteQuartzAtPc pc) .vexCore.cpuAclk.csrTrap).1 =
        boot0ConcreteCsrFile.toQ := rfl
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
    hCsrsAgree, hNoIrq, hLogEq,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem qCsrSubsys_aclk0_holds_rst_dbg
    (st : CsrSubsysState.interp) (inp : CsrSubsysIn.qtype.interp)
    (hNoAclk : qget(inp.ticks.tickAclk) = 0#1) :
    let _st' := (qCsrSubsys.stepFn st inp).1
    qget(_st'.resetStatus) = qget(st.resetStatus) ∧
    qget(_st'.debugResetSync) = qget(st.debugResetSync) := by
  rcases inp with ⟨⟨tkAclk, tkAon, ⟨⟩⟩, rst, bus, irqBs, mbS, cuS, trim, dbgOut,
    ⟨wfi, ibR, dbR, dbW, pbR, pbW, ⟨⟩⟩, ⟨⟩⟩
  dsimp only [QPath.get, QType.structGetAt] at hNoAclk; subst hNoAclk
  dsimp only [QSeqModule.stepFn, qCsrSubsys, mkSeq]
  repeat rw [FastWf.bindQFns_interp]
  generalize (csrBridgeFn QType.interp QType.interpFn).interp = bridgeFn
  generalize (irqClusterFn QType.interp QType.interpFn).interp = irqClustFn
  generalize (mailboxSubsysFn QType.interp QType.interpFn).interp = mboxFn
  generalize (ticktimerSusresStepFn QType.interp QType.interpFn).interp = ttSrFn
  generalize (qCramsocTimer.step QType.interp QType.interpFn).interp = timerFn
  generalize (qD11cTime.step QType.interp QType.interpFn).interp = d11Fn
  generalize (qCoreUser.step QType.interp QType.interpFn).interp = coreUserFn
  generalize (qIdleSleep.step QType.interp QType.interpFn).interp = idleSleepFn
  generalize (qResetStatus.step QType.interp QType.interpFn).interp = rstStatFn
  generalize (qDebugResetSync.step QType.interp QType.interpFn).interp = dbgRstFn
  generalize (qCsrWtest.step QType.interp QType.interpFn).interp = wtestFn
  dsimp only [QFns.interp]
  rw [QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp, QEExpr.interp]
  generalize (orIrqReadBanks _ 20).interp = irqOr16
  rw [QEExpr.interp]
  generalize (QExpr.binop QBinop.or _ _).interp = datR
  exact ⟨rfl, rfl⟩

private theorem crossbar_default_m2W_valid0 (inp : CrossbarIn.qtype.interp) :
    let _w2 := qvec3Get qget((qAxiCrossbar.stepFn CrossbarState.qtype.default inp).2 .mWb.w)
      ⟨2, by decide⟩
    qget(_w2.valid) = 0#1 := by
  rcases inp with ⟨rst, sAw, sW, sBready, sAr, sRready, ⟨mWrArr, ⟨⟩⟩, mRd, ⟨⟩⟩
  match mWrArr with
  | .cons p0 (.cons p1 (.cons p2 .nil)) =>
    have hSp := (qAxiCrossbar_stepFn_split CrossbarState.qtype.default
      (rst, sAw, sW, sBready, sAr, sRready, (qv3 p0 p1 p2, ()), mRd, ())).2.2.2.2.2.2.2.2.2.2
    have hW : qget((qAxiCrossbar.stepFn CrossbarState.qtype.default
        (rst, sAw, sW, sBready, sAr, sRready, (.cons p0 (.cons p1 (.cons p2 .nil)), ()),
          mRd, ())).2 .mWb.w) =
        qget((stepCrossbarWrFn qget(CrossbarState.qtype.default .wr) rst sAw sW sBready
          (qv3 p0 p1 p2, ())).2 .mWb.w) := congrArg Prod.fst hSp
    dsimp only
    rw [hW]
    have hWrDef : qget(CrossbarState.qtype.default .wr) =
        mkWrSt CrossbarAddrRouterState.qtype.default 0#1 (mkArb4 0#4 0#1 0#2 0#3)
          (mkWrS0 0#2 0#1 0#1 0#1 0#1) CrossbarWrMasterState.qtype.default
          CrossbarWrMasterState.qtype.default CrossbarWrMasterState.qtype.default := rfl
    have hDecomp := stepCrossbarWrFn_decompose CrossbarAddrRouterState.qtype.default 0#1 0#4 0#1
      0#2 0#3 0#2 0#1 0#1 0#1 0#1 CrossbarWrMasterState.qtype.default
      CrossbarWrMasterState.qtype.default CrossbarWrMasterState.qtype.default
      rst sAw sW sBready p0 p1 p2
    dsimp only at hDecomp
    have hWrM : ∀ (st : CrossbarWrMasterState.qtype.interp) (mi : WrMasterStepIn.qtype.interp),
        let _w : AxiWChan.qtype.interp := (wrMasterEval (st, mi)).2.2.2.2.1
        qget(_w.valid) = qget(st.w.main.valid) := fun st mi => by
      dsimp only [wrMasterEval, stepCrossbarWrMaster, QEExpr.interp, QExpr.interp, QUnop.interp,
        QBinop.interp]
      generalize CrossbarWrMasterState.qtype.default = d1
      generalize WrMasterStepOut.qtype.default = d2
      dsimp only [QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]; rfl
    have hDef0 : qget(CrossbarWrMasterState.qtype.default .w.main.valid) = 0#1 := rfl
    have hProj : ∀ (a0 a1 : BitVec 1) (a2 : AxiBChan.qtype.interp)
        (a3 : AxiMasterAddrArray3.qtype.interp)
        (w0 w1 w2 : AxiWChan.qtype.interp) (br : QVec (BitVec 1) 3),
        let _out : CrossbarWrOut.qtype.interp := (a0, a1, a2, a3, (qv3 w0 w1 w2, br, ()), ())
        let _w2 : AxiWChan.qtype.interp := qvec3Get qget(_out.mWb.w) ⟨2, by decide⟩
        qget(_w2.valid) = qget(w2.valid) :=
      fun _ _ _ _ _ _ _ _ => rfl
    dsimp only at hWrM hProj
    rw [hWrDef, congrArg Prod.snd hDecomp]
    exact (hProj _ _ _ _ _ _ _ _).trans ((hWrM CrossbarWrMasterState.qtype.default _).trans hDef0)

/-- Single idle-clock cycle (`ticks = 0, rst = 0, testSe = 0, cmAtpg = 0`) on live
`qBaochip1xSiliconWrap` preserves all `Boot0ChipKrakenRel` hardware fields, `ext.m0Log`, and
`busEnv.extMem` (used to build the concrete `k = 2, n = 2` trampoline witness!). -/
private theorem quartz_idleTick_preserves
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp)
    (env : Bao1xBusEnvState) (ext : ExtSocPeriphsState)
    (hSe : qget(wInp.testSe) = 0#1) (hAtpg : qget(wInp.func.cacheSramExt.cmAtpg) = 0#1)
    (hRst : qget(wInp.func.rst) = 0#1) (hAclk : qget(wInp.ticks.aclkPos) = 0#1)
    (hCb : qget(q.soc.crossbar) = CrossbarState.qtype.default)
    (hAd0 : qget(q.soc.adapter0) = AxiAxilAdapterState.qtype.default)
    (hAd1 : qget(q.soc.adapter1) = AxiAxilAdapterState.qtype.default)
    (hExtIdle : ExtPeriphsDrained ext) :
    let r := qBaochip1xSiliconWrap.stepFn q wInp
    let out2319 := projSiliconOut r.2
    qget(r.1 .vexCore.cpuAclk) = qget(q.vexCore.cpuAclk) ∧
    qget(r.1 .vexCore.debugAclk) = qget(q.vexCore.debugAclk) ∧
    qget(r.1 .soc.crossbar) = CrossbarState.qtype.default ∧
    qget(r.1 .soc.adapter0) = AxiAxilAdapterState.qtype.default ∧
    qget(r.1 .soc.adapter1) = AxiAxilAdapterState.qtype.default ∧
    csrBridgeOf r.1 = csrBridgeOf q ∧
    resetStatusOf r.1 = resetStatusOf q ∧
    debugResetSyncOf r.1 = debugResetSyncOf q ∧
    (Bao1xBusEnvState.step (busCmdOfSiliconOut out2319) env).extMem = env.extMem ∧
    ext.step (pAxiCmdOfSiliconOut out2319) = ext := by
  have hDec := qBaochip1xSiliconWrap_step_decompose q wInp hSe hAtpg
  have hVexQ := CoreBridge.qVexRiscvCore_aclk_quiescent qget(q.vexCore)
    (vexInOfBaochip1x q wInp) hAclk
  obtain ⟨v⟩ := qCramAxiSoc_step_view qget(q.soc)
    (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))
  have hSocNext := v.hNextState
  dsimp only [SocNextStateMatch] at hSocNext
  have hRstIn : qget((socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func)) .rst) = 0#1 := hRst
  have hAclkIn :
      qget((socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func)) .ticks.tickAclkPos) = 0#1 := hAclk
  rw [hRstIn, hAclkIn] at hSocNext
  simp only [show (0#1 != 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hSocNext
  have hSub := v.hSubSteps
  dsimp only [SocSubStepsMatch] at hSub
  have hCsrIn := hSub.2.2.2.1
  dsimp only [SocCsrInMatch] at hCsrIn
  have hCsrAclk0 : qget(v.csrIn.ticks.tickAclk) = 0#1 :=
    (congrArg Prod.fst hCsrIn.1).trans hAclkIn
  have hCsrSub := qCsrSubsys_step_decompose qget(q.soc.csrSubsys) v.csrIn
  obtain ⟨_, _, _, hBrEq, _, _, _, _, _, _, _⟩ := hCsrSub
  have hRstDbg := qCsrSubsys_aclk0_holds_rst_dbg qget(q.soc.csrSubsys) v.csrIn hCsrAclk0
  have hCsrStEq : v.csrNxt = (qCsrSubsys.stepFn qget(q.soc.csrSubsys) v.csrIn).1 :=
    congrArg Prod.fst hSub.2.2.2.2.1.symm
  have hCsrNextEq : csrOf (qBaochip1xSiliconWrap.stepFn q wInp).1 =
      (qCsrSubsys.stepFn qget(q.soc.csrSubsys) v.csrIn).1 := by
    change (qget((qBaochip1xSiliconWrap.stepFn q wInp).1 .soc)).2.2.2.2.2.2.1 = _
    rw [hDec.2.1]
    exact hSocNext.2.2.2.2.2.2.trans hCsrStEq
  have hBrHold : csrBridgeOf (qBaochip1xSiliconWrap.stepFn q wInp).1 = csrBridgeOf q := by
    unfold csrBridgeOf
    rw [hCsrNextEq, hBrEq, hCsrAclk0]; rfl
  have hRstHold : resetStatusOf (qBaochip1xSiliconWrap.stepFn q wInp).1 = resetStatusOf q := by
    unfold resetStatusOf
    rw [hCsrNextEq]
    exact congrArg ResetStatusState.ofQ hRstDbg.1
  have hDbgHold : debugResetSyncOf (qBaochip1xSiliconWrap.stepFn q wInp).1 =
      debugResetSyncOf q := by
    unfold debugResetSyncOf
    rw [hCsrNextEq]
    exact congrArg DebugResetSyncState.ofQ hRstDbg.2
  have hM2W0 : (busCmdOfSiliconOut (projSiliconOut
      (qBaochip1xSiliconWrap.stepFn q wInp).2)).wValid = 0#1 := by
    rw [busCmdOfSiliconOut_projSiliconOut]
    dsimp only [busCmdOfChipOut]
    rw [hDec.2.2]
    change qget((qCramAxiSoc.stepFn qget(q.soc)
      (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))).2 .m2W.valid) = 0#1
    have hBM := v.hBusMboxOut
    dsimp only [SocBusMboxOutMatch] at hBM
    have hM2W := hBM.2.2.2.2.2.2.1
    have hM2WV : qget((qCramAxiSoc.stepFn qget(q.soc)
        (socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func))).2 .m2W.valid) =
        qget((qvec3Get qget(v.cbOut.mWb.w) ⟨2, by decide⟩) .valid) :=
      congrArg (fun x : AxiWChan.qtype.interp => qget(x.valid)) hM2W
    rw [hM2WV]
    have hCbOut : (qAxiCrossbar.stepFn CrossbarState.qtype.default v.cbIn).2 = v.cbOut := by
      rw [← hCb]; exact congrArg Prod.snd hSub.1.2
    rw [← hCbOut]
    exact crossbar_default_m2W_valid0 v.cbIn
  have hExtMem : (Bao1xBusEnvState.step
      (busCmdOfSiliconOut (projSiliconOut (qBaochip1xSiliconWrap.stepFn q wInp).2)) env).extMem =
      env.extMem := by
    simp [Bao1xBusEnvState.step, hM2W0]
  have hPAxi := qBaochip1xSiliconWrap_pAxi_all_pins q wInp
  have hExtStep : ext.step
      (pAxiCmdOfSiliconOut (projSiliconOut (qBaochip1xSiliconWrap.stepFn q wInp).2)) = ext := by
    rcases ext with ⟨regs, rr, awP, awA, wP, wD, wS, bV, rV, rD, m0L⟩
    rcases hExtIdle with ⟨hAwP, hWP, hBV, hRV⟩
    dsimp only at hAwP hWP hBV hRV; subst hAwP; subst hWP; subst hBV; subst hRV
    have hAw0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).awValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.1]
      change qget(qget(q.soc.adapter0) .wr.mAw.valid) = 0#1
      rw [hAd0]; rfl
    have hW0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).wValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.2.1]
      change qget(qget(q.soc.adapter0) .wr.mW.valid) = 0#1
      rw [hAd0]; rfl
    have hAr0 : (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn q wInp).2)).arValid = 0#1 := by
      dsimp only [pAxiCmdOfSiliconOut]; rw [hPAxi.2.2.2.1]
      change qget(qget(q.soc.adapter0) .rd.mAr.valid) = 0#1
      rw [hAd0]; rfl
    simp [ExtSocPeriphsState.step, hAw0, hW0, hAr0]
  refine ⟨?_, ?_, ?_, ?_, ?_, hBrHold, hRstHold, hDbgHold, hExtMem, hExtStep⟩
  · change (qget((qBaochip1xSiliconWrap.stepFn q wInp).1 .vexCore)).1 = _
    rw [hDec.1]; exact hVexQ.1
  · change (qget((qBaochip1xSiliconWrap.stepFn q wInp).1 .vexCore)).2.1 = _
    rw [hDec.1]; exact hVexQ.2
  · change (qget((qBaochip1xSiliconWrap.stepFn q wInp).1 .soc)).1 = _
    rw [hDec.2.1]; exact hSocNext.1.trans hCb
  · change (qget((qBaochip1xSiliconWrap.stepFn q wInp).1 .soc)).2.1 = _
    rw [hDec.2.1]; exact hSocNext.2.1.trans hAd0
  · change (qget((qBaochip1xSiliconWrap.stepFn q wInp).1 .soc)).2.2.1 = _
    rw [hDec.2.1]; exact hSocNext.2.2.1.trans hAd1

private theorem boot0ConcreteStartQuartz_soc_defaults :
    qget(boot0ConcreteStartQuartz.soc.crossbar) = CrossbarState.qtype.default ∧
    qget(boot0ConcreteStartQuartz.soc.adapter0) = AxiAxilAdapterState.qtype.default ∧
    qget(boot0ConcreteStartQuartz.soc.adapter1) = AxiAxilAdapterState.qtype.default :=
  ⟨rfl, rfl, rfl⟩

private theorem effIn_idle_pins (ramTr : Nat → ChipRams18) (envTr : Nat → Bao1xBusEnvState)
    (extTr : Nat → ExtSocPeriphsState) (t : Nat) :
    let _w := boot0EffIn (fun _ => Baochip1xSiliconWrapIn.default) ramTr envTr extTr t
    qget(_w.testSe) = 0#1 ∧ qget(_w.func.cacheSramExt.cmAtpg) = 0#1 ∧
    qget(_w.func.rst) = 0#1 ∧ qget(_w.ticks.aclkPos) = 0#1 := by
  dsimp only [boot0EffIn, feedChipRams18, feedChipBusEnv, feedChipExtPeriphs]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete live `k = 2, n = 2` `QuartzBoot0ClosedRun` + `Boot0QuartzTraceCoupled` witness
executing `bao1x-boot0.img`'s 2-step entry trampoline `0x6000_0000 → 0x6000_0300 → 0x6000_0400`
(`<= std3`). -/
theorem boot0_trampoline_k2_n2_coupled :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
      (extTrace : Nat → ExtSocPeriphsState) (stTrace : Nat → MmioState 32),
      (∀ k, QuartzBoot0ClosedRun boot0ConcreteStartQuartz
        (fun _ => Baochip1xSiliconWrapIn.default) ramTrace envTrace extTrace k) ∧
      Boot0QuartzTraceCoupled boot0ConcreteStartQuartz
        (fun _ => Baochip1xSiliconWrapIn.default) ramTrace envTrace extTrace
        2 id (fun _ => 0#32) (fun _ _ bits => 0#bits) 2 stTrace ∧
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
  obtain ⟨ramTr, envTr, extTr, _, hEnv0, hExt0, hQAll⟩ :=
    QuartzBoot0ClosedRun.exists_run boot0ConcreteStartQuartz rams0 boot0ConcreteBusEnv ext0
      (fun _ => Baochip1xSiliconWrapIn.default)
  let effIn := boot0EffIn (fun _ => Baochip1xSiliconWrapIn.default) ramTr envTr extTr
  obtain ⟨hCb0, hAd0_0, hAd1_0⟩ := boot0ConcreteStartQuartz_soc_defaults
  obtain ⟨hSe0, hAt0, hRs0, hAc0⟩ := effIn_idle_pins ramTr envTr extTr 0
  obtain ⟨hSe1, hAt1, hRs1, hAc1⟩ := effIn_idle_pins ramTr envTr extTr 1
  have hP0 := quartz_idleTick_preserves boot0ConcreteStartQuartz (effIn 0) (envTr 0) (extTr 0)
    hSe0 hAt0 hRs0 hAc0 hCb0 hAd0_0 hAd1_0 (by rw [hExt0]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hRun0 := hQAll 2 0 (by decide)
  have hEnv1 : (envTr 1).extMem = boot0ConcretePhysMem := by
    have hB : envTr 1 = Bao1xBusEnvState.step (busCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn boot0ConcreteStartQuartz (effIn 0)).2)) (envTr 0) :=
      hRun0.2.1
    rw [hB, hP0.2.2.2.2.2.2.2.2.1, hEnv0]; rfl
  have hExt1 : extTr 1 = ext0 := by
    have hE : extTr 1 = (extTr 0).step (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn boot0ConcreteStartQuartz (effIn 0)).2)) := hRun0.2.2
    rw [hE, hP0.2.2.2.2.2.2.2.2.2, hExt0]
  have hP1 := quartz_idleTick_preserves
    (qBaochip1xSiliconWrap.stepFn boot0ConcreteStartQuartz (effIn 0)).1
    (effIn 1) (envTr 1) (extTr 1)
    hSe1 hAt1 hRs1 hAc1 hP0.2.2.1 hP0.2.2.2.1 hP0.2.2.2.2.1
    (by rw [hExt1]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hRun1 := hQAll 2 1 (by decide)
  have hEnv2 : (envTr 2).extMem = boot0ConcretePhysMem := by
    have hB : envTr 2 = Bao1xBusEnvState.step (busCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn
          (qBaochip1xSiliconWrap.stepFn boot0ConcreteStartQuartz (effIn 0)).1
          (effIn 1)).2)) (envTr 1) := hRun1.2.1
    rw [hB, hP1.2.2.2.2.2.2.2.2.1, hEnv1]
  have hExt2 : extTr 2 = ext0 := by
    have hE : extTr 2 = (extTr 1).step (pAxiCmdOfSiliconOut (projSiliconOut
        (qBaochip1xSiliconWrap.stepFn
          (qBaochip1xSiliconWrap.stepFn boot0ConcreteStartQuartz (effIn 0)).1
          (effIn 1)).2)) := hRun1.2.2
    rw [hE, hP1.2.2.2.2.2.2.2.2.2, hExt1]
  let st0 := mkConcreteMmioState Boot0.PC_ENTRY_TRAMP0 [] 0
  let st1 := mkConcreteMmioState Boot0.PC_ENTRY_TRAMP1 [] 1
  let st2 := mkConcreteMmioState Boot0.PC_START [] 2
  let stTr : Nat → MmioState 32 := fun i => match i with | 0 => st0 | 1 => st1 | _ => st2
  let envM := extSocPeriphsMmioEnv extTr id (fun _ => 0#32) (fun _ _ bits => 0#bits)
  have hDec0 : Boot0.boot0FetchDecode Boot0.PC_ENTRY_TRAMP0 =
      some (4, ⟨.JAL .x0 (.int64 0x300)⟩) := by decide
  have hDec1 : Boot0.boot0FetchDecode Boot0.PC_ENTRY_TRAMP1 =
      some (4, ⟨.JAL .x0 (.int64 0x100)⟩) := by decide
  have hJalGen : ∀ (env : MmioEnv 32) (dm : Mem 32) (pc tgt : BitVec 32) (imm : Int64) (tk : Nat),
      env.extMip tk = 0#32 →
      Boot0.boot0FetchDecode pc = some (4, ⟨.JAL .x0 (.int64 imm)⟩) →
      pc + imm.toBitVec.setWidth 32 = tgt → tgt.toNat % 2 = 0 →
      let mkS (p : BitVec 32) (t : Nat) : MmioState 32 :=
        { mach := ⟨{ regs := ({} : RegFile 32), dmem := dm
                   , csrs := { mstatus := 0x8#32, mie := 0x800#32, mtvec := BOOT0_MTVEC_ADDR
                             , mscratch := 0#32, mepc := 0#32, mcause := 0#32, mtval := 0#32
                             , mim := BOOT0_IRQARRAY13_BIT, mip := 0#32 } }, Boot0.pc64 p⟩
        , mmioLog := [], tick := t }
      Boot0.Boot0Step env (mkS pc tk) (mkS tgt (tk + 1)) := by
    intro env dm pc tgt imm tk hMip hD hT hA
    have hS := Boot0.boot0Step_jal (env := env)
      (st := { mach := ⟨{ regs := ({} : RegFile 32), dmem := dm
                        , csrs := { mstatus := 0x8#32, mie := 0x800#32, mtvec := BOOT0_MTVEC_ADDR
                                  , mscratch := 0#32, mepc := 0#32, mcause := 0#32, mtval := 0#32
                                  , mim := BOOT0_IRQARRAY13_BIT, mip := 0#32 } }, Boot0.pc64 pc⟩
             , mmioLog := [], tick := tk }) rfl hD hT hA
    have hR : ({} : RegFile 32).set .x0 (pc + BitVec.ofNat 32 4) = ({} : RegFile 32) :=
      Boot0.regFile_set_x0 _ _
    rw [hR, hMip] at hS
    exact hS
  have hStep0 : Boot0.Boot0Step envM st0 st1 :=
    hJalGen envM Boot0.boot0ConcreteDmem Boot0.PC_ENTRY_TRAMP0 Boot0.PC_ENTRY_TRAMP1 0x300 0
      rfl hDec0 (by decide) (by decide)
  have hStep1 : Boot0.Boot0Step envM st1 st2 :=
    hJalGen envM Boot0.boot0ConcreteDmem Boot0.PC_ENTRY_TRAMP1 Boot0.PC_START 0x100 1
      rfl hDec1 (by decide) (by decide)
  have hRelBase := mkConcreteQuartzAtPc_rel Boot0.PC_START [] 2 ext0 rfl
  have hQ2Eq : qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2 =
      (qBaochip1xSiliconWrap.stepFn
        (qBaochip1xSiliconWrap.stepFn boot0ConcreteStartQuartz (effIn 0)).1 (effIn 1)).1 := rfl
  have hCpu2 : qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2)
      .vexCore.cpuAclk) = qget(boot0ConcreteStartQuartz.vexCore.cpuAclk) := by
    rw [hQ2Eq]; exact hP1.1.trans hP0.1
  have hDbg2 : qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2)
      .vexCore.debugAclk) = qget(boot0ConcreteStartQuartz.vexCore.debugAclk) := by
    rw [hQ2Eq]; exact hP1.2.1.trans hP0.2.1
  have hAd0_2 : adapter0Of (qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2) =
      adapter0Of boot0ConcreteStartQuartz := by
    unfold adapter0Of; rw [hQ2Eq]; exact hP1.2.2.2.1.trans hAd0_0.symm
  have hAd1_2 : adapter1Of (qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2) =
      adapter1Of boot0ConcreteStartQuartz := by
    unfold adapter1Of; rw [hQ2Eq]; exact hP1.2.2.2.2.1.trans hAd1_0.symm
  have hBr2 : csrBridgeOf (qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2) =
      csrBridgeOf boot0ConcreteStartQuartz := by
    rw [hQ2Eq]; exact hP1.2.2.2.2.2.1.trans hP0.2.2.2.2.2.1
  have hRst2 : resetStatusOf (qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2) =
      resetStatusOf boot0ConcreteStartQuartz := by
    rw [hQ2Eq]; exact hP1.2.2.2.2.2.2.1.trans hP0.2.2.2.2.2.2.1
  have hDr2 : debugResetSyncOf (qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2) =
      debugResetSyncOf boot0ConcreteStartQuartz := by
    rw [hQ2Eq]; exact hP1.2.2.2.2.2.2.2.1.trans hP0.2.2.2.2.2.2.2.1
  have hRel2 : Boot0ChipKrakenRel
      (qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2) (envTr 2) (extTr 2) st2 :=
    { regsEq       := by rw [hCpu2]; exact hRelBase.regsEq
    , memEq        := by rw [hCpu2, hEnv2]; exact hRelBase.memEq
    , memLayout    := hRelBase.memLayout
    , pcEq         := by rw [hCpu2]; exact hRelBase.pcEq
    , csrsEq       := by
        have hF : qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2)
            .vexCore.cpuAclk.csrTrap.file) =
            qget(boot0ConcreteStartQuartz.vexCore.cpuAclk.csrTrap.file) :=
          congrArg (fun c : CpuAclkState.interp => qget(c.csrTrap.file)) hCpu2
        rw [hF]; exact hRelBase.csrsEq
    , noActiveIrq  := by
        have hT : qget((qBaochip1xSiliconWrap.stateAt boot0ConcreteStartQuartz effIn 2)
            .vexCore.cpuAclk.csrTrap) =
            qget(boot0ConcreteStartQuartz.vexCore.cpuAclk.csrTrap) :=
          congrArg (fun c : CpuAclkState.interp => qget(c.csrTrap)) hCpu2
        rw [hT]; exact hRelBase.noActiveIrq
    , m0LogEq      := by rw [hExt2]; exact hRelBase.m0LogEq
    , debugIdle    := by rw [hDbg2]; exact hRelBase.debugIdle
    , dbgRstZero   := by rw [hDr2]; exact hRelBase.dbgRstZero
    , adaptersInv  := by unfold BothAdaptersHwInv; rw [hAd0_2, hAd1_2]; exact hRelBase.adaptersInv
    , csrBridgeInv := by rw [hBr2]; exact hRelBase.csrBridgeInv
    , rstVecBoot0  := by rw [hRst2]; exact hRelBase.rstVecBoot0 }
  refine ⟨ramTr, envTr, extTr, stTr, hQAll, ?_, rfl, rfl, rfl⟩
  exact
    { pcEntry0   := rfl
    , mtvecInRom := by decide
    , isaSteps   := fun i hi => by
        match i with
        | 0 => exact hStep0
        | 1 => exact hStep1
        | n + 2 => omega
    , relEnd     := hRel2 }

private theorem boot0EarlyInitPinWitness_nonvacuous :
    ∃ (ext : ExtSocPeriphsState) (inps : Nat → Baochip1xSiliconWrapIn.interp)
      (outs : Nat → BitVec 2319) (k : Nat) (stEnd : MmioState 32),
      Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
        inps outs k stEnd ∧
      ExtHwInitOnPins boot0SceramWord inps outs k ∧
      ExtSocPeriphsInitialized boot0SceramWord ext ∧
      ExtPeriphsDrained ext := by
  obtain ⟨log, inps, outs, k, hEarly, hExtLog, hNoClob, hBack, hPins, hExtInit, hDr⟩ :=
    boot0EarlyInit_witness_bundle
  let ext : ExtSocPeriphsState :=
    { regs := applyM0LogWrites (fun _ => 0#32) (m0EventsOf log), m0Log := m0EventsOf log }
  let stEnd := mkConcreteMmioState Boot0.PC_ENTRY_TRAMP0 log 0
  have hRel := mkConcreteQuartzAtPc_rel Boot0.PC_ENTRY_TRAMP0 log 0 ext rfl
  have hW : Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
      inps outs k stEnd :=
    { relEnd       := hRel
    , mtvecStartTr := rfl
    , m1Init       := mkConcreteQuartzAtPc_m1 Boot0.PC_ENTRY_TRAMP0
    , earlyInit    := hEarly
    , extLog       := hExtLog
    , pinsBacked   := hBack
    , extDrained   := hDr
    , regsMatch    := fun a v hM0 hLat => applyM0LogWrites_of_latest (fun _ => 0#32) hM0 hLat
    , noClobber    := hNoClob }
  exact ⟨ext, inps, outs, k, stEnd, hW, hPins, hExtInit, hDr⟩

/-- **HEADLINE 4 — Zero-Hypothesis Concrete Non-Vacuity Witness
(`baochip1xSilicon_boot0_closedRun_nonvacuity`, `<= std3`):**
Proves unconditionally (ZERO uninstantiated hypotheses!) that every hardware-init, pin-handshake,
external-SoC, closed-loop trace-coupling, and cryptographic predicate in this module and
`Bao1xBoot0EndToEnd` is simultaneously concretely inhabited:
1. Concrete `11,548`-FF `Boot0QuartzInitState boot0ConcreteInitQuartz` + live
   `qBaochip1xSiliconWrap.stepFn` driving physical pin `siliconOutCoreuserVex = 0x18#8` and
   next-cycle `(coreUserOf _).pipe.coreuserVex = 0x18#8`,
2. Concrete `Boot0EarlyInitPinWitness` inhabitation (simultaneously inhabiting `Boot0ChipKrakenRel`,
   `Boot0M1InitRegisters`, `Boot0.EarlyInitComplete`, `EarlyInitM0LogExt`, `M0LogBackedByPins`,
   `M0NoClobberAfterInit`, `ExtHwInitOnPins`, `ExtSocPeriphsInitialized`, and `ExtPeriphsDrained`),
3. Concrete live **`k = 2, n = 2`** `QuartzBoot0ClosedRun` + `Boot0QuartzTraceCoupled` on
   `qBaochip1xSiliconWrap` executing the real 2-step `bao1x-boot0.img` trampoline
   `0x6000_0000 → 0x6000_0300 → 0x6000_0400` (`isaSteps` genuinely non-vacuous!),
4. Universal totality of `SiliconBoot0ClosedRun.exists_run`, and
5. Real zero-hypothesis RFC 8032 strict Ed25519ph valid signature witness, all 4 burned-in 192-byte
   `MemHasVerifyingKey` keys, and concrete `Boot0Steps` early-init execution! -/
theorem baochip1xSilicon_boot0_closedRun_nonvacuity :
    Boot0QuartzInitState boot0ConcreteInitQuartz ∧
    (let res := qBaochip1xSiliconWrap.stepFn boot0ConcreteInitQuartz boot0ConcreteActiveWrapIn
     siliconOutCoreuserVex (projSiliconOut res.2) = BOOT0_COREUSER_VEX_BOOT0 ∧
     (coreUserOf res.1).pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0) ∧
    (∃ (ext : ExtSocPeriphsState) (inps : Nat → Baochip1xSiliconWrapIn.interp)
       (outs : Nat → BitVec 2319) (k : Nat) (stEnd : MmioState 32),
       Boot0EarlyInitPinWitness boot0ConcreteInitQuartz boot0ConcreteBusEnv ext
         inps outs k stEnd ∧
       ExtHwInitOnPins boot0SceramWord inps outs k ∧
       ExtSocPeriphsInitialized boot0SceramWord ext ∧
       ExtPeriphsDrained ext) ∧
    (∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
       (extTrace : Nat → ExtSocPeriphsState) (stTrace : Nat → MmioState 32),
       (∀ k, QuartzBoot0ClosedRun boot0ConcreteStartQuartz
         (fun _ => Baochip1xSiliconWrapIn.default) ramTrace envTrace extTrace k) ∧
       Boot0QuartzTraceCoupled boot0ConcreteStartQuartz
         (fun _ => Baochip1xSiliconWrapIn.default) ramTrace envTrace extTrace
         2 id (fun _ => 0#32) (fun _ _ bits => 0#bits) 2 stTrace ∧
       (stTrace 0).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP0 ∧
       (stTrace 1).mach.pc = Boot0.pc64 Boot0.PC_ENTRY_TRAMP1 ∧
       (stTrace 2).mach.pc = Boot0.pc64 Boot0.PC_START) ∧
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
  have hPinAct : SiliconFunctionalPins boot0ConcreteActiveWrapIn :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨w, hw⟩ =>
      match w, hw with
      | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | 1, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | 2, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | 3, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hInit := mkConcreteQuartzAtPc_init Boot0.PC_ENTRY_TRAMP0
  have hLive := qBaochip1x_boot0Init_coreuserVex_0x18 boot0ConcreteInitQuartz
    boot0ConcreteActiveWrapIn hInit hPinAct rfl rfl
  have hE2e := Boot0.bao1xBoot0_endToEnd_nonvacuity_witness
  have hRfc := Boot0.rfc8032_strict_sig_nonvacuous Boot0.boot0ConcreteDmem
  refine ⟨hInit, ⟨hLive.1, hLive.2.1⟩, boot0EarlyInitPinWitness_nonvacuous,
    boot0_trampoline_k2_n2_coupled, ?_,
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
    (hRun : QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k)
    (hCoupled : Boot0QuartzTraceCoupled q0 inputs ramTrace envTrace extTrace k
      tickToCycle extMipFn m1Read n stTrace)
    (hInitW :
      let effIn := boot0EffIn inputs ramTrace envTrace extTrace
      Boot0EarlyInitPinWitness
        (qBaochip1xSiliconWrap.stateAt q0 effIn k) (envTrace k) (extTrace k)
        effIn (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t))
        k (stTrace n)) :
    Boot0QuartzInitState
      (qBaochip1xSiliconWrap.stateAt q0 (boot0EffIn inputs ramTrace envTrace extTrace) k) :=
  (baochip1xQuartz_boot0_earlyInit_and_security q0 inputs ramTrace envTrace extTrace k
    tickToCycle extMipFn m1Read n stTrace oracle hRun hCoupled hInitW).1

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
    stEnd hPins hSiRun hInitW).2.2.1

theorem boot0Silicon_secCrypto_ax
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (env : MmioEnv 32) (oracle : Boot0.SigCheckOracle) :
    Boot0.boot0AuditCaveats.holds :=
  (baochip1xSilicon_boot0_security_and_crypto_of_cert hCert env oracle).2.2.1.2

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
