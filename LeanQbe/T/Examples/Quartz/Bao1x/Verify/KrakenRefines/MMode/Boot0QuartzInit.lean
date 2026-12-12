/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.MmioSem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2Base
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

/-!
# Baochip-1x `boot0` Hardware Initialization State, 5-Channel M0 Pins & `ExtSocPeriphs`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.Boot0QuartzInit`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-`bv_decide`, zero-warning
hardware-level specification of `bao1x-boot0`'s `EarlyInitComplete` directly on Baochip-1x's
`11,548`-FF Quartz RTL and CEC-certified silicon netlist (`Baochip1xSiliconCorrectness`), with
ZERO dependency on `Verify/Boot0/`:

1. **`Boot0QuartzInitState` & `Boot0SiliconInitState`:**
   Exact register-level predicate over the `11,548`-FF `Baochip1xState`:
   - CPU CSRs (`VexRiscv.CsrTrap`): M-mode, `satp.{mode,asid} = 0`, `mtvec = 0x6000_22ce`
     (`_start_trap_aligned`), `mstatus.mie = 1`, `irqCsrs.mie[2] = 1` (`MEIE`),
     `mExtIrqMask[13] = 1` (`IRQARRAY13`).
   - On-chip M1 `CoreUser` (bank `2`) & `fdreCosim`: `control = 1#2`, `enable1 = 1`,
     `invertPriv1 = 0`, `fdreCosim.q = 0`, exact 8-entry Boot0 ASID LUT (`lut = #[1..7, 0]`,
     `users = #[3,3,2,3,3,3,3,0]`, `fallbackUser = 3#2`), with direct live proofs on `qCoreUser`,
     `qCramAxiSoc`, and `qBaochip1xSiliconWrap` that `Boot0QuartzInitState` yields
     `coreuserVex = 0x18#8` (`Boot0`) on both current and closed-loop next cycles!
   - On-chip M1 `IrqArray13` (`irqBanks[13]`, bank `9`): `edgeTriggered = polarity = enable =
     0xFFFF#16`, `aon.pending = 0x0000#16` (post-`tickAon` clear).
   - On-chip M1 `CramsocTimer` (`timer0`, bank `28`): `load = 0`, `reload = 350_000`, `en = 1`,
     `enable = 0`.
   - Core/SoC hygiene: `DebugAclkIdle`, `debugResetSync = 0`, `BothAdaptersHwInv`,
     `CsrBridgeHwInv`, `resetStatus.latchedValue = 0x6000_0000`.
2. **Complete 5-Channel `SiliconOut` M0 `p_axi_*` Pin Projections & Handshakes:**
   `siliconOutPAxi{Aw,W,Bready,Ar,Rready}` + `*_projSiliconOut`, channel handshakes,
   `pAxiWriteHandshakeAt`, `pAxiReadHandshakeAt`, and live Moore projection
   `qBaochip1xSiliconWrap_pAxi_all_pins`.
3. **`ExtHwInitOnPins`:**
   Exact M0 AXI4-Lite handshake sequence of `EarlyInitComplete` (`RRC`, `SYSCTRL` 350 MHz CGU/PLL
   + lock read, `AO_SYSCTRL`, `CORESUB_SRAMTRM`, `SCERAM` 428 words + `COMBOHASH` `Init` /
   `MFSM_DONE` read, `SENSORC`, `MESH`, `UDMA_CTRL`, `DUART`) directly over `(inps, outs)`.
4. **Behavioral `ExtSocPeriphs`, `MmioEnv` Bridge & Automatic Silicon Transfer:**
   Deterministic M0 AXI4-Lite peripheral automaton (`ExtSocPeriphsState`, `ExtSocPeriphsStep`,
   `ExtSocPeriphsInitialized`), closed-loop 4-component execution (`QuartzBoot0ClosedRun`,
   `SiliconBoot0ClosedRun`, `.exists_run`), `ExtSocPeriphs_matches_MmioEnv`, and
   `siliconBoot0ClosedRun_transfers_init_of_cert` lifting `Boot0QuartzInitState ∧ ExtHwInitOnPins
   ∧ ExtSocPeriphsInitialized` from Quartz to ANY CEC-certified `11,548`-FF silicon netlist!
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
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrBus
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.IrqArray
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.Timers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CoreUser
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SysCtrl
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CsrSubsys
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.CramAxiSoc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CsrTrap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

/-! ## 1. Canonical Baochip-1x Boot0 Hardware Constants & 8-Entry `CoreUser` LUT -/

@[expose] public def BOOT0_RESET_PC           : BitVec 32 := 0x6000_0000#32
@[expose] public def BOOT0_MTVEC_ADDR         : BitVec 32 := 0x6000_22ce#32
@[expose] public def BOOT0_IRQARRAY13_BIT     : BitVec 32 := 0x0000_2000#32
@[expose] public def BOOT0_TIMER0_RELOAD      : BitVec 32 := 350000#32
@[expose] public def BOOT0_RRC_SECURITY_MODE  : BitVec 32 := 0x0000_fc00#32
@[expose] public def BOOT0_COREUSER_VEX_BOOT0 : BitVec 8  := 0x18#8

-- On-chip M1 CSR peripheral base addresses (`0xE000_0000..0xE003_FFFF`)
@[expose] public def M1_COREUSER_BASE   : BitVec 32 := 0xe000_2000#32
@[expose] public def M1_IRQARRAY13_BASE : BitVec 32 := 0xe000_9000#32
@[expose] public def M1_TIMER0_BASE     : BitVec 32 := 0xe001_c000#32

-- External M0 (`p_axi_*`) peripheral base addresses (`0x4000_0000..0x5FFF_FFFF`)
@[expose] public def M0_RRC_BASE             : BitVec 32 := 0x4000_0000#32
@[expose] public def M0_CORESUB_SRAMTRM_BASE : BitVec 32 := 0x4001_4000#32
@[expose] public def M0_SEG_LKEY_MEM         : BitVec 32 := 0x4002_0000#32
@[expose] public def M0_COMBOHASH_BASE       : BitVec 32 := 0x4002_b000#32
@[expose] public def M0_SYSCTRL_BASE         : BitVec 32 := 0x4004_0000#32
@[expose] public def M0_DUART_BASE           : BitVec 32 := 0x4004_2000#32
@[expose] public def M0_MESH_BASE            : BitVec 32 := 0x4005_2000#32
@[expose] public def M0_SENSORC_BASE         : BitVec 32 := 0x4005_3000#32
@[expose] public def M0_GLUECHAIN_BASE       : BitVec 32 := 0x4005_4000#32
@[expose] public def M0_AO_SYSCTRL_BASE      : BitVec 32 := 0x4006_0000#32
@[expose] public def M0_UDMA_CTRL_BASE       : BitVec 32 := 0x5010_0000#32

/-- Packed `CoreUser.csr.mapLo` for Boot0 ASID LUT slots `0..3` (`[1, 2, 3, 4]`). -/
@[expose] public def boot0CoreUserMapLo : BitVec 32 := 0x0403_0201#32

/-- Packed `CoreUser.csr.mapHi` for Boot0 ASID LUT slots `4..7` (`[5, 6, 7, 0]`). -/
@[expose] public def boot0CoreUserMapHi : BitVec 32 := 0x0007_0605#32

/-- Packed 18-bit `CoreUser.csr.userValue`: slots `[3,3,2,3,3,3,3,0]` + fallback `3#2`. -/
@[expose] public def boot0CoreUserUserVal : BitVec 18 := 0x33fef#18

/-- Exact 8-entry `CoreUser` ASID LUT vector `#[1, 2, 3, 4, 5, 6, 7, 0]`. -/
@[expose] public def boot0CoreUserLut : QVec (BitVec 8) 8 :=
  QVec.cons 1#8 (QVec.cons 2#8 (QVec.cons 3#8 (QVec.cons 4#8
    (QVec.cons 5#8 (QVec.cons 6#8 (QVec.cons 7#8 (QVec.cons 0#8 QVec.nil)))))))

/-- Exact 8-entry `CoreUser` user-ID vector `#[3, 3, 2, 3, 3, 3, 3, 0]`. -/
@[expose] public def boot0CoreUserUsers : QVec (BitVec 2) 8 :=
  QVec.cons 3#2 (QVec.cons 3#2 (QVec.cons 2#2 (QVec.cons 3#2
    (QVec.cons 3#2 (QVec.cons 3#2 (QVec.cons 3#2 (QVec.cons 0#2 QVec.nil)))))))

/-- Fallback `CoreUser` 2-bit ID (`3#2` = least-privileged `Fw1`). -/
@[expose] public def boot0CoreUserFallback : BitVec 2 := 3#2

/-- Sub-state projection of `resetStatus` (`SysCtrl`, bank `26`) from `Baochip1xState`. -/
public abbrev resetStatusOf (q : Baochip1xState.interp) : ResetStatusState :=
  ResetStatusState.ofQ (csrOf q).2.2.2.2.2.2.2.2.1

/-- Sub-state projection of `debugResetSync` (`SysCtrl`) from `Baochip1xState`. -/
public abbrev debugResetSyncOf (q : Baochip1xState.interp) : DebugResetSyncState :=
  DebugResetSyncState.ofQ (csrOf q).2.2.2.2.2.2.2.2.2.1

/-! ## 2. `Boot0QuartzInitState`, `Boot0SiliconInitState` & Live `coreuserVex = 0x18#8` Proof -/

/-- Exact `11,548`-FF hardware initialization state achieved by `bao1x-boot0`'s `EarlyInitComplete`
directly over Baochip-1x's live Quartz state `Baochip1xState.interp`. -/
@[expose] public def Boot0QuartzInitState (q : Baochip1xState.interp) : Prop :=
  -- (1) CPU privileged CSRs (`VexRiscv.CsrTrap.CsrFileRec`)
  let _file := qget(q.vexCore.cpuAclk.csrTrap.file)
  qget(_file.privilege) = PrivMode.machine.toQ ∧
  qget(_file.satp.mode) = 0#1 ∧
  qget(_file.satp.asid) = 0#9 ∧
  qget(_file.mTrap.tvecBase) = BOOT0_MTVEC_ADDR.extractLsb' 2 30 ∧
  qget(_file.mTrap.tvecMode) = BOOT0_MTVEC_ADDR.extractLsb' 0 2 ∧
  qget(_file.mstatus.mie) = 1#1 ∧
  qget(_file.irqCsrs.mie).extractLsb' 2 1 = 1#1 ∧
  qget(_file.irqCsrs.mExtIrqMask) &&& BOOT0_IRQARRAY13_BIT = BOOT0_IRQARRAY13_BIT ∧
  -- (2) On-chip M1 `CoreUser` (bank 2) + `fdreCosim` sticky-lock state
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
  -- (3) On-chip M1 `IrqArray13` (`irqBanks[13]`, bank 9, `cpuIrqBit = 13`):
  --     configured (`edgeTriggered = polarity = enable = 0xFFFF`) and quiescent
  --     (`aon.pending = 0#16` after the `always_on` (`tickAon`) clear cycle, preventing
  --     spurious IRQ 13 once `mstatus.mie = 1`).
  let b13 := QVec.getD IrqBankState.default (irqBanksOf q) 13
  b13.1.1.2.1 = 0xFFFF#16 ∧
  b13.1.1.2.2.1 = 0xFFFF#16 ∧
  b13.1.1.2.2.2.2.1 = 0xFFFF#16 ∧
  b13.2.1.1 = 0#16 ∧
  -- (4) On-chip M1 `CramsocTimer` (`timer0`, bank 28: 1 ms @ 350 MHz, IRQ masked)
  let tm := cramsocTimerOf q
  tm.csr.load = 0#32 ∧
  tm.csr.reload = BOOT0_TIMER0_RELOAD ∧
  tm.csr.en = 1#1 ∧
  tm.csr.enable = 0#1 ∧
  -- (5) Core & SoC hygiene invariants
  DebugAclkIdle qget(q.vexCore.debugAclk) ∧
  debugResetSyncOf q = { debugReset := 0#1, resetDebugLogic := 0#1 } ∧
  BothAdaptersHwInv q ∧
  CsrBridgeHwInv (csrBridgeOf q) ∧
  (resetStatusOf q).latchedValue = BOOT0_RESET_PC

/-- `11,548`-FF silicon-level hardware initialization state obtained via bijective `rmap`/`invBit`
unpacking of a raw silicon flip-flop vector `a : BitVec Baochip1xState.size`. -/
@[expose] public def Boot0SiliconInitState
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool)
    (a : BitVec Baochip1xState.size) : Prop :=
  Boot0QuartzInitState (unpackSiliconState hBij invBit a)

/-- Concrete zero-hypothesis inhabitance witness for `Boot0QuartzInitState` (`<= std3`). -/
public theorem Boot0QuartzInitState.exists_inhabitant : ∃ q, Boot0QuartzInitState q := by
  let csrF : CsrFileRec :=
    { (CsrFileRec.ofQ CsrFile.default) with
        privilege := PrivMode.machine
        mstatus   := { (CsrFileRec.ofQ CsrFile.default).mstatus with mie := 1#1 }
        satp      := { mode := 0#1, asid := 0#9, ppn := 0#22 }
        mTrap     := { (CsrFileRec.ofQ CsrFile.default).mTrap with
                         tvecBase := BOOT0_MTVEC_ADDR.extractLsb' 2 30
                         tvecMode := BOOT0_MTVEC_ADDR.extractLsb' 0 2 }
        irqCsrs   := { (CsrFileRec.ofQ CsrFile.default).irqCsrs with
                         mie := 4#3, mExtIrqMask := BOOT0_IRQARRAY13_BIT } }
  let cu : CoreUserState :=
    { (CoreUserState.ofQ CoreUserState.qtype.default) with
        csr  := { (CoreUserState.ofQ CoreUserState.qtype.default).csr with
                    control := 1#2, mapLo := boot0CoreUserMapLo,
                    mapHi := boot0CoreUserMapHi, userValue := boot0CoreUserUserVal }
        cam  := { lut := boot0CoreUserLut, users := boot0CoreUserUsers,
                  fallbackUser := boot0CoreUserFallback }
        pipe := { (CoreUserState.ofQ CoreUserState.qtype.default).pipe with
                    enable1 := 1#1, invertPriv1 := 0#1,
                    coreuserVex := BOOT0_COREUSER_VEX_BOOT0 } }
  let b13 : IrqBankState.interp :=
    qupd(IrqBankState.default with
      aclk.csr.edgeTriggered := 0xFFFF#16,
      aclk.csr.polarity := 0xFFFF#16,
      aclk.csr.enable := 0xFFFF#16)
  let tm : CramsocTimerState :=
    { (CramsocTimerState.ofQ CramsocTimerState.qtype.default) with
        csr := { (CramsocTimerState.ofQ CramsocTimerState.qtype.default).csr with
                   load := 0#32, reload := BOOT0_TIMER0_RELOAD, en := 1#1, enable := 0#1 } }
  let rst : ResetStatusState :=
    { (ResetStatusState.ofQ ResetStatusState.qtype.default) with
        latchedValue := BOOT0_RESET_PC }
  let q0 := Baochip1xState.default
  let q : Baochip1xState.interp :=
    qupd(q0 with
      vexCore.cpuAclk.csrTrap.file := csrF.toQ,
      soc.csrSubsys.coreUser := cu.toQ,
      soc.csrSubsys.irqBanks := QVec.modify (irqBanksOf q0) 13 (fun _ => b13),
      soc.csrSubsys.cramsocTimer := tm.toQ,
      soc.csrSubsys.resetStatus := rst.toQ)
  have hB13 : QVec.getD IrqBankState.default (irqBanksOf q) 13 = b13 := rfl
  have hCu : coreUserOf q = cu := CoreUserState.ofQ_toQ _
  have hTm : cramsocTimerOf q = tm := CramsocTimerState.ofQ_toQ _
  have hRst : resetStatusOf q = rst := ResetStatusState.ofQ_toQ _
  have hBr : CsrBridgeHwInv (csrBridgeOf q) :=
    ⟨trivial, rfl, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  refine ⟨q, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide,
    by rw [hCu], by rw [hCu], by rw [hCu], by rw [hCu],
    by rw [hCu], by rw [hCu], by rw [hCu], by rw [hCu],
    by rw [hCu], by rw [hCu], rfl,
    by rw [hB13]; rfl, by rw [hB13]; rfl, by rw [hB13]; rfl, by rw [hB13]; rfl,
    by rw [hTm], by rw [hTm], by rw [hTm], by rw [hTm],
    ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    rfl, ⟨fun h => absurd h (by decide), trivial, fun h => absurd h (by decide), trivial⟩,
    hBr, by rw [hRst]⟩

/-- Direct evaluation of live `CoreUser.qCoreUser` on the Boot0 8-entry ASID CAM with `rst = 0`,
`satpAsid = 0#9`, `privilege = PrivMode.machine.toQ`:
- Next-cycle `pipe.coreuserVex = 0x18#8` (`Boot0` = `encodeCoreUser 0#2`),
- Next-cycle `pipe.vexMm = 1#1` (M-mode with `invertPriv1 = 0#1`),
- Next-cycle CAM and control shadows match the Boot0 configuration (regardless of `protect`). -/
public theorem qCoreUser_boot0_yields_0x18
    (st : CoreUserState) (txn : CsrTxn) (side : CoreUserSideIn)
    (hCtrl : st.csr.control = 1#2)
    (hMapLo : st.csr.mapLo = boot0CoreUserMapLo)
    (hMapHi : st.csr.mapHi = boot0CoreUserMapHi)
    (hUval : st.csr.userValue = boot0CoreUserUserVal)
    (hLut : st.cam.lut = boot0CoreUserLut)
    (hUsers : st.cam.users = boot0CoreUserUsers)
    (hFb : st.cam.fallbackUser = boot0CoreUserFallback)
    (hEn1 : st.pipe.enable1 = 1#1)
    (hInv1 : st.pipe.invertPriv1 = 0#1)
    (hAsid : side.satpAsid = 0#9)
    (hPriv : side.privilege = PrivMode.machine.toQ) :
    let inp := CoreUserIn.toQ { rst := 0#1, txn := txn, side := side }
    let res := qCoreUser.stepFn (CoreUserState.toQ st) inp
    let st' := CoreUserState.ofQ res.1
    let out := CoreUserOut.ofQ res.2
    out.coreuserVex = st.pipe.coreuserVex ∧
    st'.pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0 ∧
    st'.pipe.vexMm = 1#1 ∧
    st'.cam.lut = boot0CoreUserLut ∧
    st'.cam.users = boot0CoreUserUsers ∧
    st'.cam.fallbackUser = boot0CoreUserFallback ∧
    st'.pipe.enable1 = 1#1 ∧
    st'.pipe.invertPriv1 = 0#1 := by
  rcases st with ⟨⟨ctrl, mapLo, mapHi, uval, protCsr⟩, ⟨lut, users, fb⟩,
                  ⟨en1, inv1, cv, vm, crd, mrd⟩, rb⟩
  rcases side with ⟨prot, asid, priv, defU, defMm⟩
  dsimp only at hCtrl hMapLo hMapHi hUval hLut hUsers hFb hEn1 hInv1 hAsid hPriv
  subst hCtrl; subst hMapLo; subst hMapHi; subst hUval
  subst hLut; subst hUsers; subst hFb; subst hEn1; subst hInv1
  subst hAsid; subst hPriv
  rcases bv1_cases prot with rfl | rfl <;>
  · dsimp only [QSeqModule.stepFn, qCoreUser, mkSeq, stepCoreUser, protNext, encodeCoreUser,
      lookupAsidCam, qMapArray, qMapArrayGo, arrayIdxWidth,
      boot0CoreUserMapLo, boot0CoreUserMapHi, boot0CoreUserUserVal,
      boot0CoreUserLut, boot0CoreUserUsers, boot0CoreUserFallback, BOOT0_COREUSER_VEX_BOOT0,
      PrivMode.machine, PrivMode.toQ,
      CoreUserIn.toQ, CoreUserSideIn.toQ, CoreUserState.toQ, CoreUserState.ofQ,
      CoreUserOut.ofQ, CoreUserCsrState.toQ, CoreUserCamState.toQ, CoreUserPipeState.toQ,
      CoreUserCamState.ofQ, CoreUserPipeState.ofQ,
      CoreUserState.qtype, CoreUserCsrState.qtype, CoreUserCamState.qtype,
      CoreUserPipeState.qtype, CoreUserIn.qtype, CoreUserSideIn.qtype, CoreUserOut.qtype,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt,
      QType.default, QType.defaultStruct, QType.interp, QVec.getD, QVec.modify]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Live `qCramAxiSoc` proof: whenever `coreUser` carries the Boot0 configuration and
`coreUserExt.{satpAsid, privilege} = (0#9, PrivMode.machine.toQ)`, stepping `qCramAxiSoc` with
`rst = 0#1` and `tickAclkPos = 1#1` drives `coreuserVex = 0x18#8` on the current output pin AND
computes `coreUser'.pipe.coreuserVex = 0x18#8`, `vexMm = 1#1` for the next cycle! -/
private theorem qCramAxiSoc_boot0Init_coreuserVex_0x18
    (soc : CramAxiSocState.interp) (inp : CramAxiSocIn.interp)
    (hRst : qget(inp.rst) = 0#1)
    (hAclk : qget(inp.ticks.tickAclkPos) = 1#1)
    (hAsid : qget(inp.coreUserExt.satpAsid) = 0#9)
    (hPriv : qget(inp.coreUserExt.privilege) = PrivMode.machine.toQ)
    (hCu :
      let cu := CoreUserState.ofQ qget(soc.csrSubsys.coreUser)
      cu.csr.control = 1#2 ∧ cu.csr.mapLo = boot0CoreUserMapLo ∧
      cu.csr.mapHi = boot0CoreUserMapHi ∧ cu.csr.userValue = boot0CoreUserUserVal ∧
      cu.cam.lut = boot0CoreUserLut ∧ cu.cam.users = boot0CoreUserUsers ∧
      cu.cam.fallbackUser = boot0CoreUserFallback ∧
      cu.pipe.enable1 = 1#1 ∧ cu.pipe.invertPriv1 = 0#1 ∧
      cu.pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0) :
    let res := qCramAxiSoc.stepFn soc inp
    let _out := res.2
    let cu' := CoreUserState.ofQ qget(res.1 .csrSubsys.coreUser)
    qget(_out.coreuserVex) = BOOT0_COREUSER_VEX_BOOT0 ∧
    cu'.pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0 ∧
    cu'.pipe.vexMm = 1#1 ∧
    cu'.cam.lut = boot0CoreUserLut ∧
    cu'.cam.users = boot0CoreUserUsers ∧
    cu'.cam.fallbackUser = boot0CoreUserFallback ∧
    cu'.pipe.enable1 = 1#1 ∧
    cu'.pipe.invertPriv1 = 0#1 := by
  have hSocWire :
      ∃ csrIn : CsrSubsysIn.qtype.interp,
        qget(csrIn.rst) = qget(inp.rst) ∧
        qget(csrIn.ticks.tickAclk) = qget(inp.ticks.tickAclkPos) ∧
        qget(csrIn.coreUserSide.satpAsid) = qget(inp.coreUserExt.satpAsid) ∧
        qget(csrIn.coreUserSide.privilege) = qget(inp.coreUserExt.privilege) ∧
        (qCramAxiSoc.stepFn soc inp).1.2.2.2.2.2.2.1 =
          (qCsrSubsys.stepFn soc.2.2.2.2.2.2.1 csrIn).1 ∧
        qget((qCramAxiSoc.stepFn soc inp).2 .coreuserVex) =
          qget((qCsrSubsys.stepFn soc.2.2.2.2.2.2.1 csrIn).2 .coreuserVex) := by
    dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
    repeat rw [FastWf.bindQFns_interp]
    generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
    generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
    generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
    generalize (qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
    generalize (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
    generalize (csrBridgeFn QType.interp QType.interpFn).interp = brFn
    generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    generalize CramAxiSocStateRec.qtype.default = dSt
    generalize CramAxiSocOutRec.qtype.default = dOut
    dsimp only [QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨csrIn, hCiRst, hCiAclk, hCiAsid, hCiPriv, hCsrSt, hCuOut⟩ := hSocWire
  generalize qCramAxiSoc.stepFn soc inp = socRes at hCsrSt hCuOut ⊢
  obtain ⟨csrDatR, _, _, _, _, hCuSt, hCuVex, _, _, _, _⟩ :=
    qCsrSubsys_step_decompose soc.2.2.2.2.2.2.1 csrIn
  have hR0 : qget(csrIn.rst) = 0#1 := hCiRst.trans hRst
  have hA1 : qget(csrIn.ticks.tickAclk) = 1#1 := hCiAclk.trans hAclk
  let brOut := (csrBridgeFn QType.interp QType.interpFn).interp
    (qget(csrIn.rst), soc.2.2.2.2.2.2.1.1, qget(csrIn.csrBus), csrDatR, ())
  let cu0 := CoreUserState.ofQ soc.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  let txn := CsrTxn.ofQ qget(brOut.txn)
  let side := CoreUserSideIn.ofQ qget(csrIn.coreUserSide)
  have hSideAsid : side.satpAsid = 0#9 := hCiAsid.trans hAsid
  have hSidePriv : side.privilege = PrivMode.machine.toQ := hCiPriv.trans hPriv
  have hCuStep := qCoreUser_boot0_yields_0x18 cu0 txn side
    hCu.1 hCu.2.1 hCu.2.2.1 hCu.2.2.2.1 hCu.2.2.2.2.1 hCu.2.2.2.2.2.1
    hCu.2.2.2.2.2.2.1 hCu.2.2.2.2.2.2.2.1 hCu.2.2.2.2.2.2.2.2.1 hSideAsid hSidePriv
  have hStRt : CoreUserState.toQ cu0 = soc.2.2.2.2.2.2.1.2.2.2.2.2.2.1 := CoreUserState.toQ_ofQ _
  have hInRt : CoreUserIn.toQ { rst := 0#1, txn := txn, side := side } =
      (qget(csrIn.rst), qget(brOut.txn), qget(csrIn.coreUserSide), ()) := by
    rw [hR0]; dsimp only [CoreUserIn.toQ]; rw [CsrTxn.toQ_ofQ, CoreUserSideIn.toQ_ofQ]
  rw [hStRt, hInRt] at hCuStep
  dsimp only at hCuStep ⊢
  have hNextEq : socRes.1.2.2.2.2.2.2.1.2.2.2.2.2.2.1 =
      (qCoreUser.stepFn soc.2.2.2.2.2.2.1.2.2.2.2.2.2.1
        (qget(csrIn.rst), qget(brOut.txn), qget(csrIn.coreUserSide), ())).1 := by
    rw [hCsrSt, hCuSt, hA1]
    simp only [show (1#1 != 0#1) = true by decide, ↓reduceIte]
    rfl
  have hOutEq : qget(socRes.2 .coreuserVex) = BOOT0_COREUSER_VEX_BOOT0 := by
    rw [hCuOut, hCuVex]
    exact hCuStep.1.trans hCu.2.2.2.2.2.2.2.2.2
  have hCuStateEq : CoreUserState.ofQ qget(socRes.1 .csrSubsys.coreUser) =
      CoreUserState.ofQ (qCoreUser.stepFn soc.2.2.2.2.2.2.1.2.2.2.2.2.2.1
        (qget(csrIn.rst), qget(brOut.txn), qget(csrIn.coreUserSide), ())).1 := by
    change CoreUserState.ofQ socRes.1.2.2.2.2.2.2.1.2.2.2.2.2.2.1 = _
    rw [hNextEq]
  refine ⟨hOutEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCuStateEq]; exact hCuStep.2.1
  · rw [hCuStateEq]; exact hCuStep.2.2.1
  · rw [hCuStateEq]; exact hCuStep.2.2.2.1
  · rw [hCuStateEq]; exact hCuStep.2.2.2.2.1
  · rw [hCuStateEq]; exact hCuStep.2.2.2.2.2.1
  · rw [hCuStateEq]; exact hCuStep.2.2.2.2.2.2.1
  · rw [hCuStateEq]; exact hCuStep.2.2.2.2.2.2.2

/-- **Live Whole-Chip Proof (`qBaochip1x_boot0Init_coreuserVex_0x18`, `<= std3`):**
On live `qBaochip1xSiliconWrap` (`11,548` FF), any state satisfying `Boot0QuartzInitState q`
under `SiliconFunctionalPins`, `rst = 0#1`, `aclkPos = 1#1`:
1. Drives `siliconOutCoreuserVex (projSiliconOut out) = 0x18#8` (`Boot0`) on the physical output
   pins of `cram_axi`, AND
2. Closed-loop wires `q.vexCore.cpuAclk.csrTrap.file.{satp.asid, privilege}` (`0#9`, M-mode) into
   `CoreUser`, computing next-state `(coreUserOf q').pipe.coreuserVex = 0x18#8` and `vexMm = 1#1`
   via the live 8-entry ASID CAM + `encodeCoreUser`! -/
public theorem qBaochip1x_boot0Init_coreuserVex_0x18
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp)
    (hInit : Boot0QuartzInitState q)
    (hPins : SiliconFunctionalPins wInp)
    (hRst : qget(wInp.func.rst) = 0#1)
    (hAclk : qget(wInp.ticks.aclkPos) = 1#1) :
    let res := qBaochip1xSiliconWrap.stepFn q wInp
    let cu' := coreUserOf res.1
    siliconOutCoreuserVex (projSiliconOut res.2) = BOOT0_COREUSER_VEX_BOOT0 ∧
    cu'.pipe.coreuserVex = BOOT0_COREUSER_VEX_BOOT0 ∧
    cu'.pipe.vexMm = 1#1 ∧
    cu'.cam.lut = boot0CoreUserLut ∧
    cu'.cam.users = boot0CoreUserUsers ∧
    cu'.cam.fallbackUser = boot0CoreUserFallback ∧
    cu'.pipe.enable1 = 1#1 ∧
    cu'.pipe.invertPriv1 = 0#1 := by
  have hSoc := qBaochip1xSiliconWrap_step_soc q wInp hPins.1 hPins.2.2.2.2.1
  let sIn := socInOfBaochip1x q qget(wInp.ticks) qget(wInp.func)
  have hPriv : qget(sIn.coreUserExt.privilege) = PrivMode.machine.toQ := by
    have hP0 : qget(q.vexCore.cpuAclk.csrTrap.file.privilege) = PrivMode.machine.toQ := hInit.1
    change (if _ then 3#2 else qget(q.vexCore.cpuAclk.csrTrap.file.privilege)) =
      PrivMode.machine.toQ
    rw [hP0]
    exact ite_self _
  have hAsid : qget(sIn.coreUserExt.satpAsid) = 0#9 := hInit.2.2.1
  have hCuInit := hInit.2.2.2.2.2.2.2.2
  have hSocRes := qCramAxiSoc_boot0Init_coreuserVex_0x18 (socOf q) sIn hRst hAclk hAsid hPriv
    ⟨hCuInit.1, hCuInit.2.1, hCuInit.2.2.1, hCuInit.2.2.2.1, hCuInit.2.2.2.2.1,
     hCuInit.2.2.2.2.2.1, hCuInit.2.2.2.2.2.2.1, hCuInit.2.2.2.2.2.2.2.1,
     hCuInit.2.2.2.2.2.2.2.2.1, hCuInit.2.2.2.2.2.2.2.2.2.1⟩
  dsimp only at hSocRes ⊢
  rw [siliconOutCoreuserVex_projSiliconOut, hSoc.2.2.1]
  have hCuEq : coreUserOf (qBaochip1xSiliconWrap.stepFn q wInp).1 =
      CoreUserState.ofQ qget((qCramAxiSoc.stepFn (socOf q) sIn).1 .csrSubsys.coreUser) := by
    dsimp only [coreUserOf, csrOf]; rw [hSoc.2.1]; rfl
  rw [hCuEq]
  exact hSocRes

/-! ## 3. Complete 5-Channel `SiliconOut` M0 `p_axi_*` Pin Projections & Handshakes -/

/-- Extract physical M0 `p_axi_aw*` write-address pins from `BitVec 2319` (`SiliconOut`). -/
@[expose] public def siliconOutPAxiAw (out2319 : BitVec 2319) : SiliconAxiLiteAddr.interp :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiAw)

/-- Extract physical M0 `p_axi_w*` write-data pins from `BitVec 2319` (`SiliconOut`). -/
@[expose] public def siliconOutPAxiW (out2319 : BitVec 2319) : AxiLiteW.qtype.interp :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiW)

/-- Extract physical M0 `p_axi_bready` pin from `BitVec 2319` (`SiliconOut`). -/
@[expose] public def siliconOutPAxiBready (out2319 : BitVec 2319) : BitVec 1 :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiBready)

/-- Extract physical M0 `p_axi_ar*` read-address pins from `BitVec 2319` (`SiliconOut`). -/
@[expose] public def siliconOutPAxiAr (out2319 : BitVec 2319) : SiliconAxiLiteAddr.interp :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiAr)

/-- Extract physical M0 `p_axi_rready` pin from `BitVec 2319` (`SiliconOut`). -/
@[expose] public def siliconOutPAxiRready (out2319 : BitVec 2319) : BitVec 1 :=
  let _s := SiliconOut.unpack out2319
  qget(_s.pAxiRready)

public theorem siliconOutPAxiAw_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiAw (projSiliconOut out) = projSiliconAxiLiteAddr qget(out.pAxiReq.aw) := by
  unfold siliconOutPAxiAw projSiliconOut; rw [QType.unpack_pack]; rfl

public theorem siliconOutPAxiW_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiW (projSiliconOut out) = qget(out.pAxiReq.w) := by
  unfold siliconOutPAxiW projSiliconOut; rw [QType.unpack_pack]; rfl

public theorem siliconOutPAxiBready_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiBready (projSiliconOut out) = qget(out.pAxiReq.bready) := by
  unfold siliconOutPAxiBready projSiliconOut; rw [QType.unpack_pack]; rfl

public theorem siliconOutPAxiAr_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiAr (projSiliconOut out) = projSiliconAxiLiteAddr qget(out.pAxiReq.ar) := by
  unfold siliconOutPAxiAr projSiliconOut; rw [QType.unpack_pack]; rfl

public theorem siliconOutPAxiRready_projSiliconOut (out : Baochip1xOut.interp) :
    siliconOutPAxiRready (projSiliconOut out) = qget(out.pAxiReq.rready) := by
  unfold siliconOutPAxiRready projSiliconOut; rw [QType.unpack_pack]; rfl

/-- Physical M0 `p_axi_aw` channel handshake at cycle `t`. -/
@[expose] public def pAxiAwHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (addr : BitVec 32) : Prop :=
  let _aw := siliconOutPAxiAw (outs t)
  qget(_aw.valid) = 1#1 ∧ qget((inps t) .func.pAxiRsp.awready) = 1#1 ∧ qget(_aw.addr) = addr

/-- Physical M0 `p_axi_w` channel handshake at cycle `t`. -/
@[expose] public def pAxiWHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (data : BitVec 32) (strb : BitVec 4) : Prop :=
  let _w := siliconOutPAxiW (outs t)
  qget(_w.valid) = 1#1 ∧ qget((inps t) .func.pAxiRsp.wready) = 1#1 ∧
  qget(_w.data) = data ∧ qget(_w.strb) = strb

/-- Physical M0 `p_axi_b` write-response handshake at cycle `t`. -/
@[expose] public def pAxiBHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (resp : BitVec 2) : Prop :=
  siliconOutPAxiBready (outs t) = 1#1 ∧
  qget((inps t) .func.pAxiRsp.b.valid) = 1#1 ∧
  qget((inps t) .func.pAxiRsp.b.resp) = resp

/-- Physical M0 `p_axi_ar` read-address handshake at cycle `t`. -/
@[expose] public def pAxiArHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (addr : BitVec 32) : Prop :=
  let _ar := siliconOutPAxiAr (outs t)
  qget(_ar.valid) = 1#1 ∧ qget((inps t) .func.pAxiRsp.arready) = 1#1 ∧ qget(_ar.addr) = addr

/-- Physical M0 `p_axi_r` read-data handshake at cycle `t`. -/
@[expose] public def pAxiRHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (t : Nat) (data : BitVec 32) (resp : BitVec 2) : Prop :=
  siliconOutPAxiRready (outs t) = 1#1 ∧
  qget((inps t) .func.pAxiRsp.r.valid) = 1#1 ∧
  qget((inps t) .func.pAxiRsp.r.data) = data ∧
  qget((inps t) .func.pAxiRsp.r.resp) = resp

/-- Complete physical M0 AXI4-Lite write transaction (`AW` at `tAw`, `W` at `tW`, `B` at `tB`). -/
@[expose] public def pAxiWriteHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (tAw tW tB : Nat) (addr data : BitVec 32) (strb : BitVec 4) (resp : BitVec 2) : Prop :=
  tAw ≤ tB ∧ tW ≤ tB ∧
  pAxiAwHandshakeAt inps outs tAw addr ∧
  pAxiWHandshakeAt inps outs tW data strb ∧
  pAxiBHandshakeAt inps outs tB resp

/-- Complete physical M0 AXI4-Lite read transaction (`AR` at `tAr`, `R` at `tR`). -/
@[expose] public def pAxiReadHandshakeAt
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (tAr tR : Nat) (addr data : BitVec 32) (resp : BitVec 2) : Prop :=
  tAr ≤ tR ∧
  pAxiArHandshakeAt inps outs tAr addr ∧
  pAxiRHandshakeAt inps outs tR data resp

/-- Complete 5-channel Moore output projection of external M0 `p_axi_*` pins directly from
`qBaochip1xSiliconWrap` to `adapter0.{wr,rd}`. -/
public theorem qBaochip1xSiliconWrap_pAxi_all_pins
    (q : Baochip1xState.interp) (wInp : Baochip1xSiliconWrapIn.interp) :
    let out := (qBaochip1xSiliconWrap.stepFn q wInp).2
    siliconOutPAxiAw (projSiliconOut out) =
      projSiliconAxiLiteAddr qget((adapter0Of q) .wr.mAw) ∧
    siliconOutPAxiW (projSiliconOut out) = qget((adapter0Of q) .wr.mW) ∧
    siliconOutPAxiBready (projSiliconOut out) = qget((adapter0Of q) .wr.mBready) ∧
    siliconOutPAxiAr (projSiliconOut out) =
      projSiliconAxiLiteAddr qget((adapter0Of q) .rd.mAr) ∧
    siliconOutPAxiRready (projSiliconOut out) = qget((adapter0Of q) .rd.mRready) := by
  dsimp only
  rw [siliconOutPAxiAw_projSiliconOut, siliconOutPAxiW_projSiliconOut,
      siliconOutPAxiBready_projSiliconOut, siliconOutPAxiAr_projSiliconOut,
      siliconOutPAxiRready_projSiliconOut, qBaochip1xSiliconWrap_out_eq]
  have hSocPAxi : ∀ (socSt : CramAxiSocState.interp) (socIn : CramAxiSocIn.interp),
      let sOut := (qCramAxiSoc.stepFn socSt socIn).2
      qget(sOut.pAxiReq.aw)     = qget(socSt.adapter0.wr.mAw) ∧
      qget(sOut.pAxiReq.w)      = qget(socSt.adapter0.wr.mW) ∧
      qget(sOut.pAxiReq.bready) = qget(socSt.adapter0.wr.mBready) ∧
      qget(sOut.pAxiReq.ar)     = qget(socSt.adapter0.rd.mAr) ∧
      qget(sOut.pAxiReq.rready) = qget(socSt.adapter0.rd.mRready) := by
    intro socSt socIn
    dsimp only [QSeqModule.stepFn, qCramAxiSoc, mkSeq, cramAxiSocStepFn]
    repeat rw [FastWf.bindQFns_interp]
    generalize (qAxiCrossbar.step QType.interp QType.interpFn).interp = cbFn
    generalize (crossbarAsyncRstFn QType.interp QType.interpFn).interp = cbAsyncFn
    generalize (qAxiAxilAdapter.step QType.interp QType.interpFn).interp = adFn
    generalize (qFdreCosim.step QType.interp QType.interpFn).interp = fdFn
    generalize (qRam1024x32Unmasked.step QType.interp QType.interpFn).interp = ramFn
    generalize (csrBridgeFn QType.interp QType.interpFn).interp = brFn
    generalize (qCsrSubsys.step QType.interp QType.interpFn).interp = csrFn
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    generalize CramAxiSocStateRec.qtype.default = dSt
    generalize CramAxiSocOutRec.qtype.default = dOut
    dsimp only [QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt, adapterCombOut]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hOutWire :
      ∃ socIn : CramAxiSocIn.interp,
        qget(((baochip1xCoreStepFn QType.interp QType.interpFn).interp
          (q, (qget(wInp.ticks), qget(wInp.func)))).2 .pAxiReq) =
        qget((qCramAxiSoc.stepFn (socOf q) socIn).2 .pAxiReq) := by
    dsimp only [baochip1xCoreStepFn, socOf, QSeqModule.stepFn]
    repeat rw [FastWf.bindQFns_interp]
    generalize (DbusAxi.dbusAxiFullOut.body QType.interp QType.interpFn).interp = fAxi
    generalize (Debug.debugAclkMooreOut.body QType.interp QType.interpFn).interp = fDbg
    generalize (qCramAxiSoc.step QType.interp QType.interpFn).interp = fSoc
    generalize (Core.qVexRiscvCore.step QType.interp QType.interpFn).interp = fVex
    generalize (stepVexCacheSramsFn QType.interp QType.interpFn).interp = fSram
    dsimp only [QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp]
    generalize Baochip1xOutRec.qtype.default = dBOut
    dsimp only [QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt]
    exact ⟨_, rfl⟩
  obtain ⟨socIn, hReqEq⟩ := hOutWire
  have hP := hSocPAxi (socOf q) socIn
  generalize ((baochip1xCoreStepFn QType.interp QType.interpFn).interp
    (q, (qget(wInp.ticks), qget(wInp.func)))).2 = bOut at hReqEq ⊢
  generalize (qCramAxiSoc.stepFn (socOf q) socIn).2 = sOut at hReqEq hP
  have hAw : qget(bOut.pAxiReq.aw) = qget(sOut.pAxiReq.aw) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.1) hReqEq
  have hW : qget(bOut.pAxiReq.w) = qget(sOut.pAxiReq.w) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.2.1) hReqEq
  have hBr : qget(bOut.pAxiReq.bready) = qget(sOut.pAxiReq.bready) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.2.2.1) hReqEq
  have hAr : qget(bOut.pAxiReq.ar) = qget(sOut.pAxiReq.ar) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.2.2.2.1) hReqEq
  have hRr : qget(bOut.pAxiReq.rready) = qget(sOut.pAxiReq.rready) :=
    congrArg (fun x : CramAxiSoc.AxiLiteReq.qtype.interp => x.2.2.2.2.1) hReqEq
  rw [hAw, hW, hBr, hAr, hRr]
  exact ⟨congrArg projSiliconAxiLiteAddr hP.1, hP.2.1, hP.2.2.1,
    congrArg projSiliconAxiLiteAddr hP.2.2.2.1, hP.2.2.2.2⟩

/-! ## 4. `ExtHwInitOnPins`: Exact M0 AXI4-Lite Handshake Sequence of `EarlyInitComplete` -/

/-- A 32-bit M0 AXI4-Lite write `(addr, data, strb = 0xF, OKAY)` completed within `[0, k)`. -/
@[expose] public def HasPinWrite
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (k : Nat) (addr data : BitVec 32) : Prop :=
  ∃ tAw tW tB, tAw < k ∧ tW < k ∧ tB < k ∧
    pAxiWriteHandshakeAt inps outs tAw tW tB addr data 0xF#4 0#2

/-- A 32-bit M0 AXI4-Lite read `(addr, OKAY)` returning `v` satisfying `pred v` within `[0, k)`. -/
@[expose] public def HasPinReadWhere
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (k : Nat) (addr : BitVec 32) (pred : BitVec 32 → Prop) : Prop :=
  ∃ tAr tR v, tAr < k ∧ tR < k ∧
    pAxiReadHandshakeAt inps outs tAr tR addr v 0#2 ∧ pred v

/-- Chronologically ordered sequence of 32-bit M0 AXI4-Lite writes within `[lo, hi)`. -/
@[expose] public def HasOrderedPinWritesFrom
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (lo hi : Nat) : List (BitVec 32 × BitVec 32) → Prop
  | [] => True
  | (addr, data) :: rest =>
    ∃ tAw tW tB, lo ≤ tAw ∧ lo ≤ tW ∧ tB < hi ∧
      pAxiWriteHandshakeAt inps outs tAw tW tB addr data 0xF#4 0#2 ∧
      HasOrderedPinWritesFrom inps outs (tB + 1) hi rest

/-- Exact 37-write `SYSCTRL` + `AO_SYSCTRL` + `UDMA_CTRL` 350 MHz (348 MHz) CGU/PLL sequence. -/
@[expose] public def sysctrlClock350Writes : List (BitVec 32 × BitVec 32) :=
  [ (M0_SYSCTRL_BASE + 0x014#32, 0x7f7f#32)
  , (M0_SYSCTRL_BASE + 0x018#32, 0x7f7f#32)
  , (M0_SYSCTRL_BASE + 0x01c#32, 0x3f7f#32)
  , (M0_SYSCTRL_BASE + 0x020#32, 0x1f3f#32)
  , (M0_SYSCTRL_BASE + 0x024#32, 0x0f1f#32)
  , (M0_SYSCTRL_BASE + 0x060#32, 0x00ff#32)
  , (M0_SYSCTRL_BASE + 0x064#32, 0x00ff#32)
  , (M0_SYSCTRL_BASE + 0x068#32, 0x00ff#32)
  , (M0_SYSCTRL_BASE + 0x06c#32, 0x00ff#32)
  , (M0_SYSCTRL_BASE + 0x02c#32, 0x0032#32)
  , (M0_SYSCTRL_BASE + 0x014#32, 0x3f7f#32)
  , (M0_SYSCTRL_BASE + 0x018#32, 0x3f7f#32)
  , (M0_SYSCTRL_BASE + 0x01c#32, 0x1f3f#32)
  , (M0_SYSCTRL_BASE + 0x020#32, 0x0f1f#32)
  , (M0_SYSCTRL_BASE + 0x024#32, 0x070f#32)
  , (M0_SYSCTRL_BASE + 0x03c#32, 0x0000_9191#32)
  , (M0_SYSCTRL_BASE + 0x060#32, 0x0000#32)
  , (M0_SYSCTRL_BASE + 0x064#32, 0x0002#32)
  , (M0_SYSCTRL_BASE + 0x068#32, 0x0090#32)
  , (M0_SYSCTRL_BASE + 0x06c#32, 0x0080#32)
  , (M0_SYSCTRL_BASE + 0x02c#32, 0x0032#32)
  , (M0_AO_SYSCTRL_BASE + 0x020#32, 0x0842_0420#32)
  , (M0_AO_SYSCTRL_BASE + 0x024#32, 0x0000_0002#32)
  , (M0_SYSCTRL_BASE + 0x090#32, 0x0057#32)
  , (M0_SYSCTRL_BASE + 0x030#32, 0x0001#32)
  , (M0_SYSCTRL_BASE + 0x054#32, 48#32)
  , (M0_SYSCTRL_BASE + 0x02c#32, 0x0032#32)
  , (M0_SYSCTRL_BASE + 0x010#32, 0x0000#32)
  , (M0_SYSCTRL_BASE + 0x02c#32, 0x0032#32)
  , (M0_SYSCTRL_BASE + 0x0a0#32, 0x3057#32)
  , (M0_SYSCTRL_BASE + 0x0a4#32, 0x0080_0000#32)
  , (M0_SYSCTRL_BASE + 0x0a8#32, 0x3311#32)
  , (M0_SYSCTRL_BASE + 0x0ac#32, 0x0053#32)
  , (M0_SYSCTRL_BASE + 0x090#32, 0x0032#32)
  , (M0_SYSCTRL_BASE + 0x010#32, 0x0001#32)
  , (M0_SYSCTRL_BASE + 0x02c#32, 0x0032#32)
  , (M0_UDMA_CTRL_BASE, 0#32) ]

/-- Exact 350 MHz `DUART` (`0x4004_2000`) baud-divider & enable write sequence. -/
@[expose] public def duart350Writes : List (BitVec 32 × BitVec 32) :=
  [ (M0_DUART_BASE + 0x04#32, 0#32)
  , (M0_DUART_BASE + 0x0c#32, 48#32)
  , (M0_DUART_BASE + 0x04#32, 1#32) ]

/-- Exact `CORESUB_SRAMTRM` (`0x4001_4000`) wait-state & parity-alarm write sequence. -/
@[expose] public def sramTrimWrites : List (BitVec 32 × BitVec 32) :=
  [ (M0_CORESUB_SRAMTRM_BASE + 0x00c#32, 0x8#32)
  , (M0_CORESUB_SRAMTRM_BASE + 0x030#32, 0xf#32) ]

/-- Exact `SENSORC` (`0x4005_3000`) reactive sensor-controller arming sequence. -/
@[expose] public def sensorcInitWrites : List (BitVec 32 × BitVec 32) :=
  [ (M0_SENSORC_BASE + 0x00c#32, 0x3f#32)
  , (M0_SENSORC_BASE + 0x000#32, 0#32)
  , (M0_SENSORC_BASE + 0x04c#32, 0x1ff#32)
  , (M0_SENSORC_BASE + 0x018#32, 0xc#32)
  , (M0_SENSORC_BASE + 0x010#32, 0#32) ]

/-- Exact `MESH` (`0x4005_2000`) active-shield mesh arming sequence. -/
@[expose] public def meshInitWrites : List (BitVec 32 × BitVec 32) :=
  [ (M0_MESH_BASE + 0x010#32, 0#32)
  , (M0_MESH_BASE + 0x014#32, 0#32)
  , (M0_MESH_BASE + 0x000#32, 0xa5a5_a5a5#32)
  , (M0_MESH_BASE + 0x004#32, 0x5a5a_5a5a#32) ]

/-- Exact `COMBOHASH` (`0x4002_b000`) hardware hash-engine `Init` sequence. -/
@[expose] public def combohashInitWrites : List (BitVec 32 × BitVec 32) :=
  [ (M0_COMBOHASH_BASE + 0x018#32, 0#32)
  , (M0_COMBOHASH_BASE + 0x000#32, 0xff#32)
  , (M0_COMBOHASH_BASE + 0x00c#32, 0xf#32)
  , (M0_COMBOHASH_BASE + 0x004#32, 0x5a#32) ]

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- Complete external M0 `p_axi_*` AXI4-Lite pin-level initialization contract (`ExtHwInitOnPins`)
parameterized by the `428`-word `SCERAM` round-constant table (`Fin 428 → addr × word`) so
`MMode/` stays 100% decoupled from `Boot0ImageData`. -/
public structure ExtHwInitOnPins
    (sceramWord : Fin 428 → BitVec 32 × BitVec 32)
    (inps : Nat → Baochip1xSiliconWrapIn.interp) (outs : Nat → BitVec 2319)
    (k : Nat) : Prop where
  rrcSecMode       : HasPinWrite inps outs k M0_RRC_BASE BOOT0_RRC_SECURITY_MODE
  clock350Writes   : HasOrderedPinWritesFrom inps outs 0 k sysctrlClock350Writes
  pllLockRead      : HasPinReadWhere inps outs k (M0_SYSCTRL_BASE + 0x010#32)
                       (fun v => v &&& 1#32 = 1#32)
  duartInit        : HasOrderedPinWritesFrom inps outs 0 k duart350Writes
  sramTrim         : HasOrderedPinWritesFrom inps outs 0 k sramTrimWrites
  sensorcInit      : HasOrderedPinWritesFrom inps outs 0 k sensorcInitWrites
  meshInit         : HasOrderedPinWritesFrom inps outs 0 k meshInitWrites
  sceramTables     : ∀ i : Fin 428, HasPinWrite inps outs k (sceramWord i).1 (sceramWord i).2
  combohashInit    : HasOrderedPinWritesFrom inps outs 0 k combohashInitWrites
  combohashDoneRd  : HasPinReadWhere inps outs k (M0_COMBOHASH_BASE + 0x00c#32)
                       (fun v => v &&& 1#32 = 1#32)

/-! ## 5. Behavioral `ExtSocPeriphs`, Closed-Loop Runs, `MmioEnv` Bridge & Silicon Lift -/

/-- Apply a 4-bit byte-strobe mask to update a 32-bit peripheral register word. -/
@[expose] public def applyStrb32 (oldVal newVal : BitVec 32) (strb : BitVec 4) : BitVec 32 :=
  let b0 := if strb.getLsbD 0 then newVal.extractLsb' 0  8 else oldVal.extractLsb' 0  8
  let b1 := if strb.getLsbD 1 then newVal.extractLsb' 8  8 else oldVal.extractLsb' 8  8
  let b2 := if strb.getLsbD 2 then newVal.extractLsb' 16 8 else oldVal.extractLsb' 16 8
  let b3 := if strb.getLsbD 3 then newVal.extractLsb' 24 8 else oldVal.extractLsb' 24 8
  b3 ++ b2 ++ b1 ++ b0

public theorem applyStrb32_full (oldVal newVal : BitVec 32) :
    applyStrb32 oldVal newVal 0xF#4 = newVal := by
  unfold applyStrb32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [show (0xF#4 : BitVec 4).getLsbD 0 = true by decide,
    show (0xF#4 : BitVec 4).getLsbD 1 = true by decide,
    show (0xF#4 : BitVec 4).getLsbD 2 = true by decide,
    show (0xF#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have hlt : i - 8 < 8 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [h8, hlt, hadd]
    · by_cases h24 : i < 24
      · have h1 : ¬(i - 8 < 8) := by omega
        have hlt : i - 8 - 8 < 8 := by omega
        have hadd : 16 + (i - 8 - 8) = i := by omega
        simp [h8, h1, hlt, hadd]
      · have h1 : ¬(i - 8 < 8) := by omega
        have h2 : ¬(i - 8 - 8 < 8) := by omega
        have hlt : i - 8 - 8 - 8 < 8 := by omega
        have hadd : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [h8, h1, h2, hlt, hadd]

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- M0 `p_axi_*` master command bundle projected from `SiliconOut` (`BitVec 2319`). -/
public structure ExtSocPeriphsCmd where
  awValid : BitVec 1
  awAddr  : BitVec 32
  wValid  : BitVec 1
  wData   : BitVec 32
  wStrb   : BitVec 4
  bReady  : BitVec 1
  arValid : BitVec 1
  arAddr  : BitVec 32
  rReady  : BitVec 1
  deriving DecidableEq

/-- Project `ExtSocPeriphsCmd` directly from `BitVec 2319` (`SiliconOut`). -/
@[expose] public def pAxiCmdOfSiliconOut (out2319 : BitVec 2319) : ExtSocPeriphsCmd :=
  let _aw := siliconOutPAxiAw out2319
  let _w  := siliconOutPAxiW out2319
  let _ar := siliconOutPAxiAr out2319
  { awValid := qget(_aw.valid), awAddr := qget(_aw.addr)
  , wValid  := qget(_w.valid),  wData  := qget(_w.data), wStrb := qget(_w.strb)
  , bReady  := siliconOutPAxiBready out2319
  , arValid := qget(_ar.valid), arAddr := qget(_ar.addr)
  , rReady  := siliconOutPAxiRready out2319 }

/-- Project `ExtSocPeriphsCmd` directly from unprojected `Baochip1xOut`. -/
private def pAxiCmdOfChipOut (out : Baochip1xOut.interp) : ExtSocPeriphsCmd :=
  { awValid := qget(out.pAxiReq.aw.valid), awAddr := qget(out.pAxiReq.aw.addr)
  , wValid  := qget(out.pAxiReq.w.valid),  wData  := qget(out.pAxiReq.w.data)
  , wStrb   := qget(out.pAxiReq.w.strb),   bReady := qget(out.pAxiReq.bready)
  , arValid := qget(out.pAxiReq.ar.valid), arAddr := qget(out.pAxiReq.ar.addr)
  , rReady  := qget(out.pAxiReq.rready) }

private theorem pAxiCmdOfSiliconOut_projSiliconOut (out : Baochip1xOut.interp) :
    pAxiCmdOfSiliconOut (projSiliconOut out) = pAxiCmdOfChipOut out := by
  unfold pAxiCmdOfSiliconOut pAxiCmdOfChipOut
  rw [siliconOutPAxiAw_projSiliconOut, siliconOutPAxiW_projSiliconOut,
      siliconOutPAxiBready_projSiliconOut, siliconOutPAxiAr_projSiliconOut,
      siliconOutPAxiRready_projSiliconOut]
  rfl

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- Behavioral Moore-automaton model of the external M0 AXI4-Lite SoC peripherals
(`RRC`, `SYSCTRL`, `AO_SYSCTRL`, `CORESUB_SRAMTRM`, `SCERAM`, `COMBOHASH`, `SENSORC`, `MESH`,
`GLUECHAIN`, `UDMA_CTRL`, `DUART`, `AORAM`) coupled closed-loop on `p_axi_*`. -/
public structure ExtSocPeriphsState where
  regs      : BitVec 32 → BitVec 32
  readResp  : (BitVec 32 → BitVec 32) → BitVec 32 → BitVec 32 :=
    fun r a => r (wordAlign32 a)
  awPending : Bool := false
  awAddr    : BitVec 32 := 0#32
  wPending  : Bool := false
  wData     : BitVec 32 := 0#32
  wStrb     : BitVec 4 := 0#4
  bValid    : BitVec 1 := 0#1
  rValid    : BitVec 1 := 0#1
  rData     : BitVec 32 := 0#32
  m0Log     : List (Kraken.RISCV.MmioEvent 32) := []

/-- Pure Moore `AxiLiteRsp` slave response driven onto `cram_axi` `p_axi_*` input pins. -/
@[expose] public def ExtSocPeriphsState.pAxiRsp (e : ExtSocPeriphsState) :
    CramAxiSoc.AxiLiteRsp.qtype.interp :=
  let awRdy : BitVec 1 := BitVec.ofBool (!e.awPending && e.bValid == 0#1)
  let wRdy  : BitVec 1 := BitVec.ofBool (!e.wPending  && e.bValid == 0#1)
  let arRdy : BitVec 1 := BitVec.ofBool (e.rValid == 0#1)
  (awRdy, wRdy, (AxiResp.okay.toQ, e.bValid, ()), arRdy, (e.rData, AxiResp.okay.toQ, e.rValid, ()),
   ())

/-- Feed `ExtSocPeriphsState`'s Moore M0 response into `Baochip1xSiliconWrapIn.func.pAxiRsp`. -/
@[expose] public def feedChipExtPeriphs (e : ExtSocPeriphsState)
    (wInp : Baochip1xSiliconWrapIn.interp) : Baochip1xSiliconWrapIn.interp :=
  qupd(wInp with func.pAxiRsp := e.pAxiRsp)

public theorem siliconFunctionalPins_feedChipExtPeriphs (e : ExtSocPeriphsState)
    (wInp : Baochip1xSiliconWrapIn.interp) :
    SiliconFunctionalPins (feedChipExtPeriphs e wInp) ↔ SiliconFunctionalPins wInp := by
  dsimp only [SiliconFunctionalPins, feedChipExtPeriphs,
    QPath.get, QPath.upd, QPath.plug, QType.structGetAt, QType.structUpdAt]
  exact Iff.rfl

/-- Boolean check for M0 external peripheral aperture `[0x4000_0000, 0x6000_0000)`. -/
@[expose] public def isM0Addr (addr : BitVec 32) : Bool :=
  decide (0x4000_0000 ≤ addr.toNat ∧ addr.toNat < 0x6000_0000)

/-- Boolean check for M1 on-chip `qCsrSubsys` aperture `[0xE000_0000, 0xE004_0000)`. -/
@[expose] public def isM1CsrAddr (addr : BitVec 32) : Bool :=
  decide (0xE000_0000 ≤ addr.toNat ∧ addr.toNat < 0xE004_0000)

/-- Extract the active byte/halfword/word lane from a 32-bit bus read word `w` at byte address
`addr`, matching VexRiscv LSU `lsuLoadFormatBody` (`Arch/VexRiscv/Lsu.lean:140-146`) for all
`LB`/`LBU`/`LH`/`LHU`/`LW` accesses. -/
@[expose] public def extractLaneBits (w addr : BitVec 32) (bits : Nat) : BitVec bits :=
  (w >>> (8 * (addr &&& 3#32).toNat)).setWidth bits

public theorem extractLaneBits_aligned32 (w addr : BitVec 32) (hAl : addr &&& 3#32 = 0#32) :
    extractLaneBits w addr 32 = w := by
  unfold extractLaneBits
  rw [hAl]
  simp

/-- Decode an AXI4-Lite M0 write `(addr, data, strb)` into the exact `Kraken.RISCV.MmioEvent`
matching VexRiscv LSU byte-lane replication (`Lsu.lean:94-130`) and `Kraken.RISCV.MmioSem`:
single-bit strobes (`1, 2, 4, 8`) log 8-bit `SB` with the active lane byte; aligned 2-bit strobes
(`3, 12`) log 16-bit `SH` with the active halfword; full-word (`0xF`) and other strobes log
32-bit `SW`. -/
@[expose] public def m0WriteEvent (addr data : BitVec 32) (strb : BitVec 4) :
    Kraken.RISCV.MmioEvent 32 :=
  if strb == 0x1#4 then .write addr (data &&& 0xff#32) 8
  else if strb == 0x2#4 then .write addr ((data >>> 8) &&& 0xff#32) 8
  else if strb == 0x4#4 then .write addr ((data >>> 16) &&& 0xff#32) 8
  else if strb == 0x8#4 then .write addr ((data >>> 24) &&& 0xff#32) 8
  else if strb == 0x3#4 then .write addr (data &&& 0xffff#32) 16
  else if strb == 0xc#4 then .write addr ((data >>> 16) &&& 0xffff#32) 16
  else .write addr data 32

public theorem m0WriteEvent_full (addr data : BitVec 32) :
    m0WriteEvent addr data 0xF#4 = .write addr data 32 := rfl

/-- Valid RISC-V `SB`/`SH`/`SW` byte-strobe mask (`lsuByteMask` outputs). -/
@[expose] public def ValidRiscvStrb (strb : BitVec 4) : Prop :=
  strb = 0x1#4 ∨ strb = 0x2#4 ∨ strb = 0x4#4 ∨ strb = 0x8#4 ∨
  strb = 0x3#4 ∨ strb = 0xc#4 ∨ strb = 0xF#4

/-- Valid RISC-V `SB`/`SH`/`SW` byte-strobe mask AND address-to-lane alignment matching VexRiscv
LSU `lsuByteMask` (`Arch/VexRiscv/Lsu.lean:94-130`), ruling out mismatched `(addr, strb)` pairs
where `applyStrb32` and `m0WriteEvent` would address different byte lanes:
- `SB`: `(0x1, 0)`, `(0x2, 1)`, `(0x4, 2)`, `(0x8, 3)`
- `SH`: `(0x3, 0)`, `(0xc, 2)`
- `SW`: `(0xF, 0)`. -/
@[expose] public def ValidRiscvWriteLane (addr : BitVec 32) (strb : BitVec 4) : Prop :=
  (strb = 0x1#4 ∧ addr &&& 3#32 = 0#32) ∨
  (strb = 0x2#4 ∧ addr &&& 3#32 = 1#32) ∨
  (strb = 0x4#4 ∧ addr &&& 3#32 = 2#32) ∨
  (strb = 0x8#4 ∧ addr &&& 3#32 = 3#32) ∨
  (strb = 0x3#4 ∧ addr &&& 3#32 = 0#32) ∨
  (strb = 0xc#4 ∧ addr &&& 3#32 = 2#32) ∨
  (strb = 0xF#4 ∧ addr &&& 3#32 = 0#32)

public theorem ValidRiscvWriteLane.validStrb {addr : BitVec 32} {strb : BitVec 4}
    (h : ValidRiscvWriteLane addr strb) : ValidRiscvStrb strb := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    simp [ValidRiscvStrb]

public theorem m0WriteEvent_bits32_iff {addr data : BitVec 32} {strb : BitVec 4}
    (hV : ValidRiscvStrb strb) :
    (∃ a v, m0WriteEvent addr data strb = .write a v 32) ↔ strb = 0xF#4 := by
  rcases hV with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun h => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun h => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun h => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun h => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun h => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨addr, data, rfl⟩⟩

public theorem m0WriteEvent_bits32_lane_iff {addr data : BitVec 32} {strb : BitVec 4}
    (hV : ValidRiscvWriteLane addr strb) :
    (∃ a v, m0WriteEvent addr data strb = .write a v 32) ↔
      strb = 0xF#4 ∧ addr &&& 3#32 = 0#32 := by
  rcases hV with ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ |
    ⟨rfl, hAl⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun ⟨h, _⟩ => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun ⟨h, _⟩ => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun ⟨h, _⟩ => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun ⟨h, _⟩ => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun ⟨h, _⟩ => by cases h⟩
  · exact ⟨fun ⟨_, _, h⟩ => by simp [m0WriteEvent] at h, fun ⟨h, _⟩ => by cases h⟩
  · exact ⟨fun _ => ⟨rfl, hAl⟩, fun _ => ⟨addr, data, rfl⟩⟩

/-- Exact byte/halfword/word lane coherence between `applyStrb32` (in `ExtSocPeriphsState.regs`)
and `m0WriteEvent` (in `ExtSocPeriphsState.m0Log`) for every lane-aligned `SB`/`SH`/`SW` write. -/
private theorem m0WriteEvent_lane_matches_applyStrb32 (oldVal data addr : BitVec 32)
    (strb : BitVec 4) (hLane : ValidRiscvWriteLane addr strb) :
    ∃ v w, m0WriteEvent addr data strb = .write addr v w ∧
      extractLaneBits (applyStrb32 oldVal data strb) addr w = v.setWidth w := by
  have hBit8 : ∀ (x y : BitVec 8), (∀ i < 8, x.getLsbD i = y.getLsbD i) → x = y := fun x y h =>
    BitVec.eq_of_getLsbD_eq h
  have hBit16 : ∀ (x y : BitVec 16), (∀ i < 16, x.getLsbD i = y.getLsbD i) → x = y := fun x y h =>
    BitVec.eq_of_getLsbD_eq h
  rcases hLane with ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ |
    ⟨rfl, hAl⟩
  · refine ⟨data &&& 0xff#32, 8, rfl, hBit8 _ _ fun i hi => ?_⟩
    unfold extractLaneBits applyStrb32; rw [hAl]
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero,
      show (0x1#4 : BitVec 4).getLsbD 0 = true by decide, ↓reduceIte,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      Nat.zero_add, show (0xff#32 : BitVec 32).getLsbD i = true from
        (by revert i hi; decide : ∀ k < 8, (0xff#32 : BitVec 32).getLsbD k = true) i hi,
      Bool.and_true]
  · refine ⟨(data >>> 8) &&& 0xff#32, 8, rfl, hBit8 _ _ fun i hi => ?_⟩
    unfold extractLaneBits applyStrb32; rw [hAl]
    simp only [show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (0x2#4 : BitVec 4).getLsbD 1 = true by decide, ↓reduceIte,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      show ¬(8 * 1 + i < 8) by omega, show 8 * 1 + i - 8 < 8 by omega,
      show 8 + (8 * 1 + i - 8) = 8 + i by omega,
      show (0xff#32 : BitVec 32).getLsbD i = true from
        (by revert i hi; decide : ∀ k < 8, (0xff#32 : BitVec 32).getLsbD k = true) i hi,
      Bool.and_true]
  · refine ⟨(data >>> 16) &&& 0xff#32, 8, rfl, hBit8 _ _ fun i hi => ?_⟩
    unfold extractLaneBits applyStrb32; rw [hAl]
    simp only [show (2#32 : BitVec 32).toNat = 2 from rfl,
      show (0x4#4 : BitVec 4).getLsbD 2 = true by decide, ↓reduceIte,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      show ¬(8 * 2 + i < 8) by omega, show ¬(8 * 2 + i - 8 < 8) by omega,
      show 8 * 2 + i - 8 - 8 < 8 by omega, show 16 + (8 * 2 + i - 8 - 8) = 16 + i by omega,
      show (0xff#32 : BitVec 32).getLsbD i = true from
        (by revert i hi; decide : ∀ k < 8, (0xff#32 : BitVec 32).getLsbD k = true) i hi,
      Bool.and_true]
  · refine ⟨(data >>> 24) &&& 0xff#32, 8, rfl, hBit8 _ _ fun i hi => ?_⟩
    unfold extractLaneBits applyStrb32; rw [hAl]
    simp only [show (3#32 : BitVec 32).toNat = 3 from rfl,
      show (0x8#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      show ¬(8 * 3 + i < 8) by omega, show ¬(8 * 3 + i - 8 < 8) by omega,
      show ¬(8 * 3 + i - 8 - 8 < 8) by omega,
      show 8 * 3 + i - 8 - 8 - 8 < 8 by omega,
      show 24 + (8 * 3 + i - 8 - 8 - 8) = 24 + i by omega,
      show (0xff#32 : BitVec 32).getLsbD i = true from
        (by revert i hi; decide : ∀ k < 8, (0xff#32 : BitVec 32).getLsbD k = true) i hi,
      Bool.and_true]
  · refine ⟨data &&& 0xffff#32, 16, rfl, hBit16 _ _ fun i hi => ?_⟩
    unfold extractLaneBits applyStrb32; rw [hAl]
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero, Nat.zero_add,
      show (0x3#4 : BitVec 4).getLsbD 0 = true by decide,
      show (0x3#4 : BitVec 4).getLsbD 1 = true by decide, ↓reduceIte,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      show (0xffff#32 : BitVec 32).getLsbD i = true from
        (by revert i hi; decide : ∀ k < 16, (0xffff#32 : BitVec 32).getLsbD k = true) i hi,
      Bool.and_true]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · refine ⟨(data >>> 16) &&& 0xffff#32, 16, rfl, hBit16 _ _ fun i hi => ?_⟩
    unfold extractLaneBits applyStrb32; rw [hAl]
    simp only [show (2#32 : BitVec 32).toNat = 2 from rfl,
      show (0xc#4 : BitVec 4).getLsbD 2 = true by decide,
      show (0xc#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi, decide_true, Bool.true_and,
      show ¬(8 * 2 + i < 8) by omega, show ¬(8 * 2 + i - 8 < 8) by omega,
      show (0xffff#32 : BitVec 32).getLsbD i = true from
        (by revert i hi; decide : ∀ k < 16, (0xffff#32 : BitVec 32).getLsbD k = true) i hi,
      Bool.and_true]
    by_cases h8 : i < 8
    · simp [show 8 * 2 + i - 8 - 8 < 8 by omega, show 16 + (8 * 2 + i - 8 - 8) = 16 + i by omega]
    · simp [show ¬(8 * 2 + i - 8 - 8 < 8) by omega, show 8 * 2 + i - 8 - 8 - 8 < 8 by omega,
        show 24 + (8 * 2 + i - 8 - 8 - 8) = 16 + i by omega]
  · refine ⟨data, 32, rfl, ?_⟩
    rw [applyStrb32_full, extractLaneBits_aligned32 _ _ hAl]; rfl

public theorem m0WriteEvent_is_write (addr data : BitVec 32) (strb : BitVec 4) :
    ∃ v w, m0WriteEvent addr data strb = .write addr v w := by
  unfold m0WriteEvent
  repeat (first | exact ⟨_, _, rfl⟩ | split)

/-- Deterministic single-cycle step of `ExtSocPeriphsState` on M0 command `cmd`.
Supports both simultaneous `AW+W` and decoupled `AW`-then-`W` / `W`-then-`AW` AXI4-Lite writes,
updating `regs` via `applyStrb32` and prepending committed `Kraken.RISCV.MmioEvent`s (using
`m0WriteEvent` for exact `SB`/`SH`/`SW` width and lane decoding; AXI4-Lite reads lack an `arsize`
channel and always log the full 32-bit `rdata` word, refined against Kraken 8/16/32-bit
lane-extracted reads by `SocStepView.M0EventRefines`/`M0LogRefines`). -/
@[expose] public def ExtSocPeriphsState.step (e : ExtSocPeriphsState) (cmd : ExtSocPeriphsCmd) :
    ExtSocPeriphsState :=
  let awFire : Bool := (!e.awPending && e.bValid == 0#1) && (cmd.awValid == 1#1)
  let wFire  : Bool := (!e.wPending  && e.bValid == 0#1) && (cmd.wValid  == 1#1)
  let hasAw  : Bool := e.awPending || awFire
  let hasW   : Bool := e.wPending  || wFire
  let effAwAddr : BitVec 32 := if e.awPending then e.awAddr else cmd.awAddr
  let effWData  : BitVec 32 := if e.wPending  then e.wData  else cmd.wData
  let effWStrb  : BitVec 4  := if e.wPending  then e.wStrb  else cmd.wStrb
  let wrCommit  : Bool := hasAw && hasW && (e.bValid == 0#1)
  let regs' : BitVec 32 → BitVec 32 :=
    if wrCommit then
      fun a =>
        if a == wordAlign32 effAwAddr then applyStrb32 (e.regs a) effWData effWStrb
        else e.regs a
    else e.regs
  let awPending' : Bool := if wrCommit then false else hasAw
  let awAddr' : BitVec 32 := if awFire then cmd.awAddr else e.awAddr
  let wPending' : Bool := if wrCommit then false else hasW
  let wData' : BitVec 32 := if wFire then cmd.wData else e.wData
  let wStrb' : BitVec 4  := if wFire then cmd.wStrb else e.wStrb
  let bValid' : BitVec 1 :=
    if wrCommit then 1#1
    else if e.bValid == 1#1 && cmd.bReady == 1#1 then 0#1
    else e.bValid
  let arFire : Bool := (e.rValid == 0#1) && (cmd.arValid == 1#1)
  let rdVal : BitVec 32 := e.readResp regs' cmd.arAddr
  let rValid' : BitVec 1 :=
    if arFire then 1#1
    else if e.rValid == 1#1 && cmd.rReady == 1#1 then 0#1
    else e.rValid
  let rData' : BitVec 32 := if arFire then rdVal else e.rData
  let log1 := if wrCommit then m0WriteEvent effAwAddr effWData effWStrb :: e.m0Log else e.m0Log
  let log2 := if arFire   then MmioEvent.read  cmd.arAddr rdVal 32 :: log1 else log1
  { regs := regs', readResp := e.readResp
  , awPending := awPending', awAddr := awAddr'
  , wPending := wPending', wData := wData', wStrb := wStrb'
  , bValid := bValid', rValid := rValid', rData := rData', m0Log := log2 }

/-- Relational transition predicate for `ExtSocPeriphsState`. -/
@[expose] public def ExtSocPeriphsStep (cmd : ExtSocPeriphsCmd)
    (e e' : ExtSocPeriphsState) : Prop :=
  e' = e.step cmd

public theorem ExtSocPeriphsStep.exists_next (cmd : ExtSocPeriphsCmd) (e : ExtSocPeriphsState) :
    ∃ e', ExtSocPeriphsStep cmd e e' :=
  ⟨e.step cmd, rfl⟩

set_option genSizeOf false in set_option genSizeOfSpec false in set_option genInjectivity false in
/-- External M0 peripheral state matches `EarlyInitComplete` after `boot0` init:
the 17 un-overwritten peripheral registers hold their exact initialized values in `e.regs`,
while the 3 regions subsequently overwritten by SHA-512 KAT and post-KAT UART setup before
`0x6000_44b4` (`udmaCtrl`, 32 `sceramTables` words, `combohashFunc`) are witnessed in `e.m0Log`
(matching `ExtHwInitOnPins` and `Boot0.EarlyInitComplete`). -/
public structure ExtSocPeriphsInitialized
    (sceramWord : Fin 428 → BitVec 32 × BitVec 32) (e : ExtSocPeriphsState) : Prop where
  rrcSecMode     : e.regs M0_RRC_BASE = BOOT0_RRC_SECURITY_MODE
  sysctrlCguSel0 : e.regs (M0_SYSCTRL_BASE + 0x010#32) = 0x0001#32
  sysctrlPllMn   : e.regs (M0_SYSCTRL_BASE + 0x0a0#32) = 0x3057#32
  sysctrlPllF    : e.regs (M0_SYSCTRL_BASE + 0x0a4#32) = 0x0080_0000#32
  sysctrlPllQ    : e.regs (M0_SYSCTRL_BASE + 0x0a8#32) = 0x3311#32
  sysctrlPllCtl  : e.regs (M0_SYSCTRL_BASE + 0x0ac#32) = 0x0053#32
  aoSysctrlPmu0  : e.regs (M0_AO_SYSCTRL_BASE + 0x020#32) = 0x0842_0420#32
  aoSysctrlPmu1  : e.regs (M0_AO_SYSCTRL_BASE + 0x024#32) = 0x0000_0002#32
  udmaCtrl       : MmioEvent.write M0_UDMA_CTRL_BASE 0#32 32 ∈ e.m0Log
  duartDiv       : e.regs (M0_DUART_BASE + 0x0c#32) = 48#32
  duartCtrl      : e.regs (M0_DUART_BASE + 0x04#32) = 1#32
  sram0Wait      : e.regs (M0_CORESUB_SRAMTRM_BASE + 0x00c#32) = 0x8#32
  ramSecParity   : e.regs (M0_CORESUB_SRAMTRM_BASE + 0x030#32) = 0xf#32
  sensorcCtrl    : e.regs (M0_SENSORC_BASE + 0x00c#32) = 0x3f#32
  sensorcMask    : e.regs (M0_SENSORC_BASE + 0x04c#32) = 0x1ff#32
  meshKey0       : e.regs (M0_MESH_BASE + 0x000#32) = 0xa5a5_a5a5#32
  meshKey1       : e.regs (M0_MESH_BASE + 0x004#32) = 0x5a5a_5a5a#32
  sceramTables   : ∀ i : Fin 428,
                     MmioEvent.write (sceramWord i).1 (sceramWord i).2 32 ∈ e.m0Log
  combohashFunc  : MmioEvent.write (M0_COMBOHASH_BASE + 0x000#32) 0xff#32 32 ∈ e.m0Log
  combohashAr    : e.regs (M0_COMBOHASH_BASE + 0x004#32) = 0x5a#32

/-- Construct a `Kraken.RISCV.MmioEnv 32` oracle whose reads at ISA step `tick` route:
- M1 on-chip `qCsrSubsys` (`[0xE000_0000, 0xE004_0000)`, e.g. `CoreUser`, `Timer0`) to `m1Read`,
- M0 external `p_axi_*` (`[0x4000_0000, 0x6000_0000)`) to `ExtSocPeriphsState` at cycle
  `tickToCycle tick` with VexRiscv LSU byte-lane shift (`extractLaneBits`),
- Other unmapped IO addresses to `0#bits`. -/
@[expose] public def extSocPeriphsMmioEnv
    (extTrace : Nat → ExtSocPeriphsState) (tickToCycle : Nat → Nat)
    (extMipFn : Nat → BitVec 32 := fun _ => 0#32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits := fun _ _ bits => 0#bits) :
    MmioEnv 32 where
  mmioRead := fun tick addr bits =>
    if isM1CsrAddr addr then m1Read tick addr bits
    else if isM0Addr addr then
      let e := extTrace (tickToCycle tick)
      extractLaneBits (e.readResp e.regs addr) addr bits
    else 0#bits
  extMip := extMipFn

private theorem isM1CsrAddr_false_of_isM0Addr {addr : BitVec 32} (h : isM0Addr addr = true) :
    isM1CsrAddr addr = false := by
  unfold isM0Addr at h
  unfold isM1CsrAddr
  have hM0 := of_decide_eq_true h
  exact decide_eq_false (by omega)

/-- **`ExtSocPeriphs_matches_MmioEnv` (`<= std3`):**
Whenever `ExtSocPeriphsStep cmd (extTrace t) (extTrace (t + 1))` steps at cycle
`t = tickToCycle tick`:
1. On an accepted M0 read (`isM0Addr cmd.arAddr`, `arValid = 1#1`, `rValid = 0#1`, no write
   commit), `extractLaneBits (e'.pAxiRsp.r.data) cmd.arAddr bits` equals `env.mmioRead tick
   cmd.arAddr bits` for every access width `bits` (`8`/`16`/`32`), with direct word equality for
   word-aligned `LW` and exact `MmioEvent.read` logging,
2. On any M1 `qCsrSubsys` read (`isM1CsrAddr addr`), `env.mmioRead tick addr bits = m1Read tick
   addr bits`,
3. On any committed M0 write (`bValid = 0#1`, `arValid = 0#1`), `regs` updates via `applyStrb32`
   and `m0Log` prepends the exact strobe-decoded `m0WriteEvent` (`SB`/`SH`/`SW`)! -/
public theorem ExtSocPeriphs_matches_MmioEnv
    (extTrace : Nat → ExtSocPeriphsState) (tickToCycle : Nat → Nat)
    (extMipFn : Nat → BitVec 32)
    (m1Read : Nat → BitVec 32 → (bits : Nat) → BitVec bits)
    (tick : Nat) (cmd : ExtSocPeriphsCmd)
    (hStep : ExtSocPeriphsStep cmd
      (extTrace (tickToCycle tick)) (extTrace (tickToCycle tick + 1))) :
    let t := tickToCycle tick
    let e := extTrace t
    let e' := extTrace (t + 1)
    let env := extSocPeriphsMmioEnv extTrace tickToCycle extMipFn m1Read
    (isM0Addr cmd.arAddr = true → e.rValid = 0#1 → cmd.arValid = 1#1 →
      e.awPending = false → cmd.awValid = 0#1 →
      qget(e'.pAxiRsp.r.valid) = 1#1 ∧
      (∀ bits : Nat,
        extractLaneBits qget(e'.pAxiRsp.r.data) cmd.arAddr bits =
          env.mmioRead tick cmd.arAddr bits) ∧
      (cmd.arAddr &&& 3#32 = 0#32 →
        qget(e'.pAxiRsp.r.data) = env.mmioRead tick cmd.arAddr 32) ∧
      e'.m0Log = MmioEvent.read cmd.arAddr qget(e'.pAxiRsp.r.data) 32 :: e.m0Log) ∧
    (∀ addr bits, isM1CsrAddr addr = true →
      env.mmioRead tick addr bits = m1Read tick addr bits) ∧
    (e.bValid = 0#1 → cmd.arValid = 0#1 →
      ((e.awPending = true ∧ e.wPending = false ∧ cmd.wValid = 1#1) →
        qget(e'.pAxiRsp.b.valid) = 1#1 ∧
        e'.regs (wordAlign32 e.awAddr) =
          applyStrb32 (e.regs (wordAlign32 e.awAddr)) cmd.wData cmd.wStrb ∧
        e'.m0Log = m0WriteEvent e.awAddr cmd.wData cmd.wStrb :: e.m0Log) ∧
      ((e.awPending = false ∧ e.wPending = false ∧ cmd.awValid = 1#1 ∧ cmd.wValid = 1#1) →
        qget(e'.pAxiRsp.b.valid) = 1#1 ∧
        e'.regs (wordAlign32 cmd.awAddr) =
          applyStrb32 (e.regs (wordAlign32 cmd.awAddr)) cmd.wData cmd.wStrb ∧
        e'.m0Log = m0WriteEvent cmd.awAddr cmd.wData cmd.wStrb :: e.m0Log)) := by
  dsimp only [ExtSocPeriphsStep] at hStep
  refine ⟨?_, ?_, ?_⟩
  · intro hM0 hRv hAr hAwP hAwV
    have hNotM1 := isM1CsrAddr_false_of_isM0Addr hM0
    rw [hStep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ExtSocPeriphsState.step, ExtSocPeriphsState.pAxiRsp,
        hRv, hAr, hAwP, hAwV, QPath.get, QType.structGetAt]
    · intro bits
      simp [ExtSocPeriphsState.step, ExtSocPeriphsState.pAxiRsp, extSocPeriphsMmioEnv,
        hM0, hNotM1, hRv, hAr, hAwP, hAwV, QPath.get, QType.structGetAt]
    · intro hAl
      simp [ExtSocPeriphsState.step, ExtSocPeriphsState.pAxiRsp, extSocPeriphsMmioEnv,
        hM0, hNotM1, hRv, hAr, hAwP, hAwV, QPath.get, QType.structGetAt,
        extractLaneBits_aligned32 _ _ hAl]
    · simp [ExtSocPeriphsState.step, ExtSocPeriphsState.pAxiRsp,
        hRv, hAr, hAwP, hAwV, QPath.get, QType.structGetAt]
  · intro addr bits hM1
    simp [extSocPeriphsMmioEnv, hM1]
  · intro hBv hAr
    refine ⟨?_, ?_⟩
    · rintro ⟨hAwP, hWP, hWV⟩
      rw [hStep]
      simp [ExtSocPeriphsState.step, ExtSocPeriphsState.pAxiRsp,
        hBv, hAr, hAwP, hWP, hWV, QPath.get, QType.structGetAt]
    · rintro ⟨hAwP, hWP, hAwV, hWV⟩
      rw [hStep]
      simp [ExtSocPeriphsState.step, ExtSocPeriphsState.pAxiRsp,
        hBv, hAr, hAwP, hWP, hAwV, hWV, QPath.get, QType.structGetAt]

/-- Effective closed-loop wrapper input feeding `ChipRams18`, `Bao1xBusEnvState` (IBus+M2), and
`ExtSocPeriphsState` (M0 `p_axi_*`) into `inputs t`. -/
@[expose] public def boot0EffIn
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (t : Nat) : Baochip1xSiliconWrapIn.interp :=
  feedChipRams18 (ramTrace t) (feedChipBusEnv (envTrace t) (feedChipExtPeriphs (extTrace t)
    (inputs t)))

/-- Closed-loop `k`-cycle execution of
`(qBaochip1xSiliconWrap ⊗ ChipRams18 ⊗ Bao1xBusEnvState ⊗ ExtSocPeriphsState)`. -/
@[expose] public def QuartzBoot0ClosedRun
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat) : Prop :=
  let effIn := boot0EffIn inputs ramTrace envTrace extTrace
  ∀ t < k,
    let out2319 := projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)
    ChipRams18Step (projChipRams18Cmds out2319) (ramTrace t) (ramTrace (t + 1)) ∧
    Bao1xBusEnvStep (busCmdOfSiliconOut out2319) (envTrace t) (envTrace (t + 1)) ∧
    ExtSocPeriphsStep (pAxiCmdOfSiliconOut out2319) (extTrace t) (extTrace (t + 1))

/-- Closed-loop `k`-cycle execution of
`(siliconStep ⊗ ChipRams18 ⊗ Bao1xBusEnvState ⊗ ExtSocPeriphsState)`. -/
@[expose] public def SiliconBoot0ClosedRun
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat) : Prop :=
  let effIn := boot0EffIn inputs ramTrace envTrace extTrace
  ∀ t < k,
    let out2319 := siliconOutAt siliconStep a0 effIn t
    ChipRams18Step (projChipRams18Cmds out2319) (ramTrace t) (ramTrace (t + 1)) ∧
    Bao1xBusEnvStep (busCmdOfSiliconOut out2319) (envTrace t) (envTrace (t + 1)) ∧
    ExtSocPeriphsStep (pAxiCmdOfSiliconOut out2319) (extTrace t) (extTrace (t + 1))

private theorem exists_boot0_closed_traces {S : Type}
    (step : S → Baochip1xSiliconWrapIn.interp → S × BitVec 2319)
    (stateAt : S → (Nat → Baochip1xSiliconWrapIn.interp) → Nat → S)
    (outAt : S → (Nat → Baochip1xSiliconWrapIn.interp) → Nat → BitVec 2319)
    (hZero : ∀ s f, stateAt s f 0 = s)
    (hSucc : ∀ s f n, stateAt s f (n + 1) = (step (stateAt s f n) (f n)).1)
    (hOut : ∀ s f n, outAt s f n = (step (stateAt s f n) (f n)).2)
    (s0 : S) (rams0 : ChipRams18) (env0 : Bao1xBusEnvState) (ext0 : ExtSocPeriphsState)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
      (extTrace : Nat → ExtSocPeriphsState),
      ramTrace 0 = rams0 ∧ envTrace 0 = env0 ∧ extTrace 0 = ext0 ∧
      ∀ k t, t < k →
        let effIn := boot0EffIn inputs ramTrace envTrace extTrace
        let out2319 := outAt s0 effIn t
        ChipRams18Step (projChipRams18Cmds out2319) (ramTrace t) (ramTrace (t + 1)) ∧
        Bao1xBusEnvStep (busCmdOfSiliconOut out2319) (envTrace t) (envTrace (t + 1)) ∧
        ExtSocPeriphsStep (pAxiCmdOfSiliconOut out2319) (extTrace t) (extTrace (t + 1)) := by
  classical
  let build : Nat → S × ChipRams18 × Bao1xBusEnvState × ExtSocPeriphsState :=
    Nat.rec (s0, rams0, env0, ext0) fun t prev =>
      let res := step prev.1 (feedChipRams18 prev.2.1 (feedChipBusEnv prev.2.2.1
        (feedChipExtPeriphs prev.2.2.2 (inputs t))))
      (res.1,
        (ChipRams18Step.exists_next (projChipRams18Cmds res.2) prev.2.1).choose,
        (Bao1xBusEnvStep.exists_next (busCmdOfSiliconOut res.2) prev.2.2.1).choose,
        prev.2.2.2.step (pAxiCmdOfSiliconOut res.2))
  let ramTrace := fun t => (build t).2.1
  let envTrace := fun t => (build t).2.2.1
  let extTrace := fun t => (build t).2.2.2
  let effIn := boot0EffIn inputs ramTrace envTrace extTrace
  have hSt : ∀ t, (build t).1 = stateAt s0 effIn t := by
    intro t; induction t with
    | zero => exact (hZero s0 effIn).symm
    | succ n ih =>
      change (step (build n).1 (effIn n)).1 = _
      rw [ih, hSucc]
  refine ⟨ramTrace, envTrace, extTrace, rfl, rfl, rfl, fun _ t _ => ?_⟩
  have hO : outAt s0 effIn t = (step (build t).1 (effIn t)).2 := by rw [hOut, hSt t]
  dsimp only; rw [hO]
  exact ⟨(ChipRams18Step.exists_next _ (build t).2.1).choose_spec,
         (Bao1xBusEnvStep.exists_next _ (build t).2.2.1).choose_spec, rfl⟩

/-- Non-vacuity / totality of `QuartzBoot0ClosedRun`. -/
public theorem QuartzBoot0ClosedRun.exists_run
    (q0 : Baochip1xState.interp) (rams0 : ChipRams18) (env0 : Bao1xBusEnvState)
    (ext0 : ExtSocPeriphsState) (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
      (extTrace : Nat → ExtSocPeriphsState),
      ramTrace 0 = rams0 ∧ envTrace 0 = env0 ∧ extTrace 0 = ext0 ∧
      ∀ k : Nat, QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k :=
  exists_boot0_closed_traces
    (fun s i => let r := qBaochip1xSiliconWrap.stepFn s i; (r.1, projSiliconOut r.2))
    qBaochip1xSiliconWrap.stateAt
    (fun s f t => projSiliconOut (qBaochip1xSiliconWrap.outAt s f t))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) q0 rams0 env0 ext0 inputs

/-- Non-vacuity / totality of `SiliconBoot0ClosedRun`. -/
public theorem SiliconBoot0ClosedRun.exists_run
    (siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319)
    (a0 : BitVec Baochip1xState.size) (rams0 : ChipRams18) (env0 : Bao1xBusEnvState)
    (ext0 : ExtSocPeriphsState) (inputs : Nat → Baochip1xSiliconWrapIn.interp) :
    ∃ (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
      (extTrace : Nat → ExtSocPeriphsState),
      ramTrace 0 = rams0 ∧ envTrace 0 = env0 ∧ extTrace 0 = ext0 ∧
      ∀ k : Nat, SiliconBoot0ClosedRun siliconStep a0 inputs ramTrace envTrace extTrace k :=
  exists_boot0_closed_traces siliconStep (siliconStateAt siliconStep) (siliconOutAt siliconStep)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) a0 rams0 env0 ext0 inputs

private theorem pAxiWriteHandshakeAt_congr
    {inps : Nat → Baochip1xSiliconWrapIn.interp} {outs1 outs2 : Nat → BitVec 2319}
    {tAw tW tB : Nat} {addr data : BitVec 32} {strb : BitVec 4} {resp : BitVec 2}
    (hAw : outs1 tAw = outs2 tAw) (hW : outs1 tW = outs2 tW) (hB : outs1 tB = outs2 tB) :
    pAxiWriteHandshakeAt inps outs1 tAw tW tB addr data strb resp →
    pAxiWriteHandshakeAt inps outs2 tAw tW tB addr data strb resp := by
  unfold pAxiWriteHandshakeAt pAxiAwHandshakeAt pAxiWHandshakeAt pAxiBHandshakeAt
  rw [hAw, hW, hB]
  exact id

private theorem pAxiReadHandshakeAt_congr
    {inps : Nat → Baochip1xSiliconWrapIn.interp} {outs1 outs2 : Nat → BitVec 2319}
    {tAr tR : Nat} {addr data : BitVec 32} {resp : BitVec 2}
    (hAr : outs1 tAr = outs2 tAr) (hR : outs1 tR = outs2 tR) :
    pAxiReadHandshakeAt inps outs1 tAr tR addr data resp →
    pAxiReadHandshakeAt inps outs2 tAr tR addr data resp := by
  unfold pAxiReadHandshakeAt pAxiArHandshakeAt pAxiRHandshakeAt
  rw [hAr, hR]
  exact id

/-- **Headline Silicon Transfer Theorem (`siliconBoot0ClosedRun_transfers_init_of_cert`,
`<= std3`):**
For ANY `11,548`-FF silicon netlist `(siliconStep, rmap, invBit)` certified by
`Baochip1xSiliconCorrectness`, any `boot0` hardware-initialization guarantee proved on
`QuartzBoot0ClosedRun` (`Boot0QuartzInitState ∧ ExtHwInitOnPins ∧ ExtSocPeriphsInitialized`)
lifts AUTOMATICALLY to `SiliconBoot0ClosedRun` with exact `Boot0SiliconInitState`, bit-identical
`2,319`-bit physical pin outputs (`ExtHwInitOnPins`), and identical `ExtSocPeriphsInitialized`! -/
public theorem siliconBoot0ClosedRun_transfers_init_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (sceramWord : Fin 428 → BitVec 32 × BitVec 32)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hSiRun : SiliconBoot0ClosedRun siliconStep a0 inputs ramTrace envTrace extTrace k)
    (hQuartz :
      let bij := Classical.choice hCert.bijection.2.2
      let q0 := unpackSiliconState bij invBit a0
      let effIn := boot0EffIn inputs ramTrace envTrace extTrace
      QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k →
      Boot0QuartzInitState (qBaochip1xSiliconWrap.stateAt q0 effIn k) ∧
      ExtHwInitOnPins sceramWord effIn
        (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)) k ∧
      ExtSocPeriphsInitialized sceramWord (extTrace k)) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := boot0EffIn inputs ramTrace envTrace extTrace
    Boot0SiliconInitState bij invBit (siliconStateAt siliconStep a0 effIn k) ∧
    ExtHwInitOnPins sceramWord effIn (fun t => siliconOutAt siliconStep a0 effIn t) k ∧
    ExtSocPeriphsInitialized sceramWord (extTrace k) := by
  classical
  let bij := Classical.choice hCert.bijection.2.2
  let baseIn := fun j => feedChipBusEnv (envTrace j) (feedChipExtPeriphs (extTrace j) (inputs j))
  have hBasePins : ∀ t < k, SiliconFunctionalPins (baseIn t) := fun t ht =>
    siliconFunctionalPins_feedChipBusEnv (envTrace t) _
      ((siliconFunctionalPins_feedChipExtPeriphs (extTrace t) (inputs t)).mpr (hPins t ht))
  obtain ⟨q0, hRel0, hEq⟩ := hCert.multiClockChip18Equiv a0 (ramTrace 0)
  have hQ0Eq : q0 = unpackSiliconState bij invBit a0 :=
    (unpack_unapplyRMap_of_statesRelated bij invBit hRel0).symm
  subst hQ0Eq
  obtain ⟨_, hStRel, hOutEq⟩ := hEq baseIn ramTrace k rfl hBasePins
  have hEffEq : boot0EffIn inputs ramTrace envTrace extTrace =
      fun j => feedChipRams18 (ramTrace j) (baseIn j) := rfl
  have hOutAt : ∀ t < k,
      projSiliconOut (qBaochip1xSiliconWrap.outAt (unpackSiliconState bij invBit a0)
        (boot0EffIn inputs ramTrace envTrace extTrace) t) =
      siliconOutAt siliconStep a0 (boot0EffIn inputs ramTrace envTrace extTrace) t := by
    intro t ht; rw [hEffEq]; exact hOutEq t ht
  have hQRun : QuartzBoot0ClosedRun (unpackSiliconState bij invBit a0)
      inputs ramTrace envTrace extTrace k := by
    intro t ht
    have hs := hSiRun t ht
    dsimp only at hs ⊢
    rwa [← hOutAt t ht] at hs
  obtain ⟨hQInit, hQPins, hExtInit⟩ := hQuartz hQRun
  have hUnpK :
      unpackSiliconState bij invBit
        (siliconStateAt siliconStep a0 (boot0EffIn inputs ramTrace envTrace extTrace) k) =
      qBaochip1xSiliconWrap.stateAt (unpackSiliconState bij invBit a0)
        (boot0EffIn inputs ramTrace envTrace extTrace) k := by
    rw [hEffEq]
    exact unpack_unapplyRMap_of_statesRelated bij invBit (hStRel k (Nat.le_refl k))
  have hTrW : ∀ addr data,
      HasPinWrite (boot0EffIn inputs ramTrace envTrace extTrace)
        (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt (unpackSiliconState bij invBit a0)
          (boot0EffIn inputs ramTrace envTrace extTrace) t)) k addr data →
      HasPinWrite (boot0EffIn inputs ramTrace envTrace extTrace)
        (fun t => siliconOutAt siliconStep a0
          (boot0EffIn inputs ramTrace envTrace extTrace) t) k addr data := by
    rintro addr data ⟨tAw, tW, tB, hAwLt, hWLt, hBLt, hWr⟩
    exact ⟨tAw, tW, tB, hAwLt, hWLt, hBLt,
      pAxiWriteHandshakeAt_congr (hOutAt tAw hAwLt) (hOutAt tW hWLt) (hOutAt tB hBLt) hWr⟩
  have hTrR : ∀ addr pred,
      HasPinReadWhere (boot0EffIn inputs ramTrace envTrace extTrace)
        (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt (unpackSiliconState bij invBit a0)
          (boot0EffIn inputs ramTrace envTrace extTrace) t)) k addr pred →
      HasPinReadWhere (boot0EffIn inputs ramTrace envTrace extTrace)
        (fun t => siliconOutAt siliconStep a0
          (boot0EffIn inputs ramTrace envTrace extTrace) t) k addr pred := by
    rintro addr pred ⟨tAr, tR, v, hArLt, hRLt, hRd, hp⟩
    exact ⟨tAr, tR, v, hArLt, hRLt,
      pAxiReadHandshakeAt_congr (hOutAt tAr hArLt) (hOutAt tR hRLt) hRd, hp⟩
  have hTrOrd : ∀ (lo : Nat) (ws : List (BitVec 32 × BitVec 32)),
      HasOrderedPinWritesFrom (boot0EffIn inputs ramTrace envTrace extTrace)
        (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt (unpackSiliconState bij invBit a0)
          (boot0EffIn inputs ramTrace envTrace extTrace) t)) lo k ws →
      HasOrderedPinWritesFrom (boot0EffIn inputs ramTrace envTrace extTrace)
        (fun t => siliconOutAt siliconStep a0
          (boot0EffIn inputs ramTrace envTrace extTrace) t) lo k ws := by
    intro lo ws; induction ws generalizing lo with
    | nil => intro _; trivial
    | cons hd tl ih =>
      rintro ⟨tAw, tW, tB, hLoAw, hLoW, hBLt, hWr, hRest⟩
      have hAwLt : tAw < k := Nat.lt_of_le_of_lt hWr.1 hBLt
      have hWLt  : tW  < k := Nat.lt_of_le_of_lt hWr.2.1 hBLt
      exact ⟨tAw, tW, tB, hLoAw, hLoW, hBLt,
        pAxiWriteHandshakeAt_congr (hOutAt tAw hAwLt) (hOutAt tW hWLt) (hOutAt tB hBLt) hWr,
        ih (tB + 1) hRest⟩
  refine ⟨by unfold Boot0SiliconInitState; rw [hUnpK]; exact hQInit, ?_, hExtInit⟩
  exact
    { rrcSecMode      := hTrW _ _ hQPins.rrcSecMode
    , clock350Writes  := hTrOrd 0 _ hQPins.clock350Writes
    , pllLockRead     := hTrR _ _ hQPins.pllLockRead
    , duartInit       := hTrOrd 0 _ hQPins.duartInit
    , sramTrim        := hTrOrd 0 _ hQPins.sramTrim
    , sensorcInit     := hTrOrd 0 _ hQPins.sensorcInit
    , meshInit        := hTrOrd 0 _ hQPins.meshInit
    , sceramTables    := fun i => hTrW _ _ (hQPins.sceramTables i)
    , combohashInit   := hTrOrd 0 _ hQPins.combohashInit
    , combohashDoneRd := hTrR _ _ hQPins.combohashDoneRd }

/-- Short-named alias of `siliconBoot0ClosedRun_transfers_init_of_cert` for `<= 100c` axiom
guarding. -/
public theorem siliconBoot0_transfers_init_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (sceramWord : Fin 428 → BitVec 32 × BitVec 32)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (extTrace : Nat → ExtSocPeriphsState) (k : Nat)
    (hPins : ∀ t < k, SiliconFunctionalPins (inputs t))
    (hSiRun : SiliconBoot0ClosedRun siliconStep a0 inputs ramTrace envTrace extTrace k)
    (hQuartz :
      let bij := Classical.choice hCert.bijection.2.2
      let q0 := unpackSiliconState bij invBit a0
      let effIn := boot0EffIn inputs ramTrace envTrace extTrace
      QuartzBoot0ClosedRun q0 inputs ramTrace envTrace extTrace k →
      Boot0QuartzInitState (qBaochip1xSiliconWrap.stateAt q0 effIn k) ∧
      ExtHwInitOnPins sceramWord effIn
        (fun t => projSiliconOut (qBaochip1xSiliconWrap.outAt q0 effIn t)) k ∧
      ExtSocPeriphsInitialized sceramWord (extTrace k)) :
    let bij := Classical.choice hCert.bijection.2.2
    let effIn := boot0EffIn inputs ramTrace envTrace extTrace
    Boot0SiliconInitState bij invBit (siliconStateAt siliconStep a0 effIn k) ∧
    ExtHwInitOnPins sceramWord effIn (fun t => siliconOutAt siliconStep a0 effIn t) k ∧
    ExtSocPeriphsInitialized sceramWord (extTrace k) :=
  siliconBoot0ClosedRun_transfers_init_of_cert
    hCert sceramWord a0 inputs ramTrace envTrace extTrace k hPins hSiRun hQuartz

/-! ## 6. Axiom Hygiene Audit (`<= std3`, zero `sorry`, zero `native_decide`, zero `bv_decide`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.qCoreUser_boot0_yields_0x18'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qCoreUser_boot0_yields_0x18

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.qBaochip1x_boot0Init_coreuserVex_0x18'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBaochip1x_boot0Init_coreuserVex_0x18

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.qBaochip1xSiliconWrap_pAxi_all_pins'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qBaochip1xSiliconWrap_pAxi_all_pins

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.ExtSocPeriphs_matches_MmioEnv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExtSocPeriphs_matches_MmioEnv

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.siliconBoot0_transfers_init_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siliconBoot0_transfers_init_of_cert

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
