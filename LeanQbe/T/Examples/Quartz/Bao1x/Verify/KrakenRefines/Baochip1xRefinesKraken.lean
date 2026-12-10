/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.ByteSem
public import Kraken.RISCV.OmniSemantics
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.FabricM2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.CoreRefinesKraken
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.ChipTraceSpec
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

@[expose] public section

/-!
# Baochip-1x Whole-Chip & Silicon Netlist Refinement of Kraken RV32IM
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken`)

**Milestone 3 Connection Theorem 2B** (`0` `import all`, `<= std3`, `0` `sorry`,
`0` `native_decide`, `0` `bv_decide`, `0` warnings).

Lifts `CoreRefinesKraken.bao1xVexCore_sound_of_kraken_eventually` through `FabricM2` and the
Kraken-free `ChipTraceSpec` extraction layer (`quartzChipClosedRun_extract_vexStep`,
`ChipM2FabricCoupled`, `quartzChipClosedRun_to_vexCoreBusStep`) to:

1. **`baochip1xQuartz_sound_of_kraken_eventually`**:
   Full `11,548`-FF `qBaochip1xSiliconWrap ⊗ ChipRams18 ⊗ Bao1xBusEnvState` whole-chip closed run.
2. **`baochip1xSilicon_sound_of_kraken_eventually`**:
   Any CEC-verified `11,548`-FF silicon netlist `(siliconStep, rmap, invBit)` given
   `(hBij : BijectiveRMap Baochip1xState.size rmap)` and
   `(hStep : SiliconStepEquiv siliconStep rmap invBit)` on `SiliconChipClosedRun`.
3. **`baochip1xSilicon_sound_of_kraken_eventually_of_cert`**:
   1-line certificate corollary instantiating `(hBij, hStep)` directly from
   `Baochip1xSiliconCorrectness`.
-/

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.DebugSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInv
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreInvConcrete
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec

set_option autoImplicit false

/-! ## 1. Connection Theorem 2B — Whole-Chip Quartz Model (`qBaochip1xSiliconWrap`) -/

/-- **Whole-Chip Quartz Connection Theorem 2B (`baochip1xQuartz_sound_of_kraken_eventually`):**
Lifts `CoreRefinesKraken.bao1xVexCore_sound_of_kraken_eventually` to the full `11,548`-FF
`qBaochip1xSiliconWrap ⊗ ChipRams18 ⊗ Bao1xBusEnvState` closed-loop chip model
(`QuartzChipClosedRun`) coupled across the `754`-FF M2 `AxiCrossbar` (`ChipM2FabricCoupled`).

Whenever the architectural PC first reaches `ra` at cycle `t`, `DebugAclkIdle` and
`debugResetSync = (0#1, 0#1, ())` remain preserved, and any
`Kraken.Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)` postcondition `P` transfers
directly to the live whole-chip registers and external memory (`envTrace t`) at cycle `t`. -/
theorem baochip1xQuartz_sound_of_kraken_eventually
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (q0 : Baochip1xState.interp)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState)
    (ks0 : Kraken.RISCV.MachineState 32) (t : Nat)
    (hClean0 : Bao1xCleanChipEntry img baseAddr (q0, ramTrace 0) (envTrace 0) pc0)
    (hIcNoErr0 : ICacheNoTagError (qget(q0.vexCore.cpuAclk), (ramTrace 0).cache))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hPins : Bao1xCleanPinSchedule inputs t)
    (hRun : QuartzChipClosedRun q0 inputs ramTrace envTrace t)
    (hCoupled : ChipM2FabricCoupled q0 inputs ramTrace envTrace coreEnv t)
    (hFccAll : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEbreakAll : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      let vexIn := vexInOfBaochip1x st (effIn k)
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(st.vexCore.debugAclk)
      let effVex := feedRamsToVexCore (ramTrace k).cache (feedVexCoreBusEnv (coreEnv k) vexIn)
      let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) :=
        effVex
      qget((Core.combEval Core.stepCpuAclk
        (qget(st.vexCore.cpuAclk),
          (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
            qget(st.vexCore.jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1)
    (hGuardAll : ∀ k < t, ∀ g,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      FullCoreInv img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g →
      CoreStepGuard img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g)
    (hRegs0 : regsAgree32 (qvecGet (cpuRegFile qget(q0.vexCore.cpuAclk)).2.2.1) ks0.data.regs)
    (hMem0 : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(q0.vexCore.cpuAclk)) (envTrace 0).extMem)
      ks0.data.dmem)
    (hPc0 : ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64))
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
    (hBefore : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn k) .vexCore.cpuAclk) ≠ ra)
    (hat :
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn t) .vexCore.cpuAclk) = ra) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let _stT := qBaochip1xSiliconWrap.stateAt q0 effIn t
    DebugAclkIdle qget(_stT.vexCore.debugAclk) ∧
    qget(_stT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    ∃ ks_f,
      P ks_f ∧
      regsAgree32 (qvecGet (cpuRegFile qget(_stT.vexCore.cpuAclk)).2.2.1) ks_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (cpuDbusAxi qget(_stT.vexCore.cpuAclk)) (envTrace t).extMem)
        ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
  extract_lets effIn _stT
  let st : Nat → Baochip1xState.interp := fun j => qBaochip1xSiliconWrap.stateAt q0 effIn j
  let vs : Nat → CoreInv.CoreWithRams Core.VexCoreState.interp :=
    fun j => (qget((st j) .vexCore), (ramTrace j).cache)
  let vexIn : Nat → Core.VexCoreIn.interp := fun j => vexInOfBaochip1x (st j) (effIn j)
  obtain ⟨hVexStep, hTick, hRst, hInd⟩ :=
    quartzChipClosedRun_to_vexCoreBusStep img baseAddr pc0 q0 inputs ramTrace envTrace coreEnv t
      hClean0 hPins hRun hCoupled hFccAll hNoEbreakAll
  have hCleanVex0 : Bao1xCleanVexEntry img baseAddr (vs 0) (coreEnv 0) pc0 := by
    rw [hCoupled.initEq]
    exact hClean0.vexClean
  have hMemCore0 : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget((vs 0).1 .cpuAclk)) (coreEnv 0).extMem)
      ks0.data.dmem := by
    rw [hCoupled.initEq]
    exact hMem0
  obtain ⟨hDbgT, ks_f, hPf, hRegsF, hMemCoreF, hPcF⟩ :=
    bao1xVexCore_sound_of_kraken_eventually img baseAddr pc0 ra P vs coreEnv vexIn ks0 t
      hCleanVex0 hIcNoErr0 hM2 hRaOut hVexStep hTick hRst hFccAll hNoEbreakAll hGuardAll
      hRegs0 hMemCore0 hPc0 hev hBefore hat
  have hMemChipF : memAgrees32
      (applyPendingDbusWrites (cpuDbusAxi qget(_stT.vexCore.cpuAclk)) (envTrace t).extMem)
      ks_f.data.dmem := by
    rw [← hCoupled.finalMemEq]
    exact hMemCoreF
  exact ⟨hDbgT, (hInd t (Nat.le_refl t)).2, ks_f, hPf, hRegsF, hMemChipF, hPcF⟩

/-! ## 2. Connection Theorem 2B — Arbitrary CEC-Verified Silicon Netlist -/

/-- **Silicon Netlist Connection Theorem 2B (`baochip1xSilicon_sound_of_kraken_eventually`):**
Lifts `baochip1xQuartz_sound_of_kraken_eventually` to ANY `11,548`-FF silicon netlist
`(siliconStep, rmap, invBit)` given `(hBij : BijectiveRMap Baochip1xState.size rmap)` and
`(hStep : SiliconStepEquiv siliconStep rmap invBit)` on `SiliconChipClosedRun`.

Entry and exit architectural observations are stated directly in terms of
`unpackSiliconState hBij invBit a0`, `siliconAbsPc`, `siliconAbsReg`, `siliconDbusAxiState`,
and `envTrace`. -/
theorem baochip1xSilicon_sound_of_kraken_eventually
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (hStep : SiliconStepEquiv siliconStep rmap invBit)
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState)
    (ks0 : Kraken.RISCV.MachineState 32) (t : Nat)
    (hClean0 : Bao1xCleanChipEntry img baseAddr
      (unpackSiliconState hBij invBit a0, ramTrace 0) (envTrace 0) pc0)
    (hIcNoErr0 : ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk), (ramTrace 0).cache))
    (hM2 : InM2Aperture baseAddr img.size)
    (hRaOut : RaOutside32 baseAddr img.size ra)
    (hPins : Bao1xCleanPinSchedule inputs t)
    (hSiRun : SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace t)
    (hCoupled : ChipM2FabricCoupled
      (unpackSiliconState hBij invBit a0) inputs ramTrace envTrace coreEnv t)
    (hFccAll : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0))
    (hNoEbreakAll : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      let vexIn := vexInOfBaochip1x st (effIn k)
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(st.vexCore.debugAclk)
      let effVex := feedRamsToVexCore (ramTrace k).cache (feedVexCoreBusEnv (coreEnv k) vexIn)
      let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) :=
        effVex
      qget((Core.combEval Core.stepCpuAclk
        (qget(st.vexCore.cpuAclk),
          (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
            qget(st.vexCore.jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1)
    (hGuardAll : ∀ k < t, ∀ g,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      FullCoreInv img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g →
      CoreStepGuard img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g)
    (hRegs0 : regsAgree32 (siliconAbsReg hBij invBit a0) ks0.data.regs)
    (hMem0 : memAgrees32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem)
      ks0.data.dmem)
    (hPc0 : ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64))
    (hev : Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0)
    (hBefore : ∀ k < t,
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn k) ≠ ra)
    (hat :
      let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
      siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn t) = ra) :
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    ∃ ks_f,
      P ks_f ∧
      regsAgree32 (siliconAbsReg hBij invBit aT) ks_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem)
        ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) := by
  extract_lets effIn aT _qT
  let q0 := unpackSiliconState hBij invBit a0
  obtain ⟨hIff, hSt, _, _⟩ := siliconChipClosedRun_iff_quartz hStep
    (statesRelated_unpackSiliconState hBij invBit a0) inputs ramTrace envTrace t
    (fun j hj => (hPins j hj).1)
  have hQEq : ∀ j ≤ t,
      qBaochip1xSiliconWrap.stateAt q0 effIn j =
      unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn j) :=
    fun j hj => (unpack_unapplyRMap_of_statesRelated hBij invBit (hSt j hj)).symm
  have hRunQ : QuartzChipClosedRun q0 inputs ramTrace envTrace t := hIff.mp hSiRun
  have hFccQ : ∀ k < t,
      let _st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0) := by
    intro k hk; dsimp only; rw [hQEq k (Nat.le_of_lt hk)]; exact hFccAll k hk
  have hNoEbreakQ : ∀ k < t,
      let st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      let vexIn := vexInOfBaochip1x st (effIn k)
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(st.vexCore.debugAclk)
      let effVex := feedRamsToVexCore (ramTrace k).cache (feedVexCoreBusEnv (coreEnv k) vexIn)
      let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) :=
        effVex
      qget((Core.combEval Core.stepCpuAclk
        (qget(st.vexCore.cpuAclk),
          (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
            qget(st.vexCore.jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1 := by
    intro k hk; dsimp only; rw [hQEq k (Nat.le_of_lt hk)]; exact hNoEbreakAll k hk
  have hGuardQ : ∀ k < t, ∀ g,
      let st := qBaochip1xSiliconWrap.stateAt q0 effIn k
      FullCoreInv img baseAddr (qget(st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g →
      CoreStepGuard img baseAddr (qget(st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g := by
    intro k hk g; dsimp only; rw [hQEq k (Nat.le_of_lt hk)]; exact hGuardAll k hk g
  have hBeforeQ : ∀ k < t,
      absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn k) .vexCore.cpuAclk) ≠ ra := by
    intro k hk; rw [hQEq k (Nat.le_of_lt hk)]; exact hBefore k hk
  have hatQ : absPc qget((qBaochip1xSiliconWrap.stateAt q0 effIn t) .vexCore.cpuAclk) = ra := by
    rw [hQEq t (Nat.le_refl t)]; exact hat
  have hRes := baochip1xQuartz_sound_of_kraken_eventually img baseAddr pc0 ra P
    q0 inputs ramTrace envTrace coreEnv ks0 t
    hClean0 hIcNoErr0 hM2 hRaOut hPins hRunQ hCoupled
    hFccQ hNoEbreakQ hGuardQ hRegs0 hMem0 hPc0 hev hBeforeQ hatQ
  dsimp only at hRes
  rw [hQEq t (Nat.le_refl t)] at hRes
  exact hRes

/-! ## 3. Certificate Corollary (`Baochip1xSiliconCorrectness`) -/

/-- **1-Line Certificate Corollary (`baochip1xSilicon_sound_of_kraken_eventually_of_cert`):**
Instantiates `(hBij, hStep)` directly from `Baochip1xSiliconCorrectness` via
`FabricM2.siliconStepEquiv_of_cert`. -/
theorem baochip1xSilicon_kraken_of_cert
    {tcbProp : Prop}
    {siliconStep : BitVec Baochip1xState.size → Baochip1xSiliconWrapIn.interp →
                   BitVec Baochip1xState.size × BitVec 2319}
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    {invBit : Fin Baochip1xState.size → Bool}
    (hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit)
    (img : ByteArray) (baseAddr pc0 ra : BitVec 32)
    (P : Kraken.RISCV.MachineState 32 → Prop)
    (a0 : BitVec Baochip1xState.size)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Nat → ChipRams18)
    (envTrace coreEnv : Nat → Bao1xBusEnvState)
    (ks0 : Kraken.RISCV.MachineState 32) (t : Nat) :
    let hBij := Classical.choice hCert.bijection.2.2
    let effIn := fun j => feedChipRams18 (ramTrace j) (feedChipBusEnv (envTrace j) (inputs j))
    let aT := siliconStateAt siliconStep a0 effIn t
    let _qT := unpackSiliconState hBij invBit aT
    Bao1xCleanChipEntry img baseAddr
      (unpackSiliconState hBij invBit a0, ramTrace 0) (envTrace 0) pc0 →
    ICacheNoTagError
      (qget((unpackSiliconState hBij invBit a0) .vexCore.cpuAclk), (ramTrace 0).cache) →
    InM2Aperture baseAddr img.size →
    RaOutside32 baseAddr img.size ra →
    Bao1xCleanPinSchedule inputs t →
    SiliconChipClosedRun siliconStep a0 inputs ramTrace envTrace t →
    ChipM2FabricCoupled
      (unpackSiliconState hBij invBit a0) inputs ramTrace envTrace coreEnv t →
    (∀ k < t,
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      qget(_st.vexCore.jtagTckPos.flowCcSrc.target) =
        qget(_st.vexCore.debugAclk.jtagAclk.flowCcDst.buf0)) →
    (∀ k < t,
      let st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      let vexIn := vexInOfBaochip1x st (effIn k)
      let dbgMoore := Core.combEval Debug.debugAclkMooreOut qget(st.vexCore.debugAclk)
      let effVex := feedRamsToVexCore (ramTrace k).cache (feedVexCoreBusEnv (coreEnv k) vexIn)
      let (_ticks, rst, _debugReset, resetVec, extIrq, _jtag, ibusRsp, dbusAxi, sramRd, ()) :=
        effVex
      qget((Core.combEval Core.stepCpuAclk
        (qget(st.vexCore.cpuAclk),
          (rst, resetVec, extIrq, ibusRsp, dbusAxi, sramRd, dbgMoore,
            qget(st.vexCore.jtagTckNeg.tdoReg), ()))) .dbgTap.pipe.execEbreak) = 0#1) →
    (∀ k < t, ∀ g,
      let _st := unpackSiliconState hBij invBit (siliconStateAt siliconStep a0 effIn k)
      FullCoreInv img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g →
      CoreStepGuard img baseAddr (qget(_st.vexCore.cpuAclk), (ramTrace k).cache) (coreEnv k) g) →
    regsAgree32 (siliconAbsReg hBij invBit a0) ks0.data.regs →
    memAgrees32
      (applyPendingDbusWrites (siliconDbusAxiState hBij invBit a0) (envTrace 0).extMem)
      ks0.data.dmem →
    ks0.pc = Int64.ofBitVec (pc0.zeroExtend 64) →
    Eventually (Kraken.RISCV.byteStep1 .rv32im img baseAddr)
      (fun st => st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ P st) ks0 →
    (∀ k < t, siliconAbsPc hBij invBit (siliconStateAt siliconStep a0 effIn k) ≠ ra) →
    siliconAbsPc hBij invBit aT = ra →
    DebugAclkIdle qget(_qT.vexCore.debugAclk) ∧
    qget(_qT.soc.csrSubsys.debugResetSync) = (0#1, 0#1, ()) ∧
    ∃ ks_f,
      P ks_f ∧
      regsAgree32 (siliconAbsReg hBij invBit aT) ks_f.data.regs ∧
      memAgrees32
        (applyPendingDbusWrites (siliconDbusAxiState hBij invBit aT) (envTrace t).extMem)
        ks_f.data.dmem ∧
      ks_f.pc = Int64.ofBitVec (ra.zeroExtend 64) :=
  baochip1xSilicon_sound_of_kraken_eventually (Classical.choice hCert.bijection.2.2) invBit
    (siliconStepEquiv_of_cert hCert) img baseAddr pc0 ra P a0 inputs ramTrace envTrace coreEnv ks0 t

/-! ## 4. Strict Axiom Hygiene Audit (`<= std3`, Zero `sorry`/`native_decide`/`bv_decide`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xQuartz_sound_of_kraken_eventually'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms baochip1xQuartz_sound_of_kraken_eventually

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xSilicon_sound_of_kraken_eventually'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms baochip1xSilicon_sound_of_kraken_eventually

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.baochip1xSilicon_kraken_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms baochip1xSilicon_kraken_of_cert

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
