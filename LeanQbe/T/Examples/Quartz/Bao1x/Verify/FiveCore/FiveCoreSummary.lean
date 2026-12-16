/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioCoreProofs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioIsaProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreVexStage1Step
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreVexStage1Proof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioImemLoadHw
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBioHardwareBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Handoff
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSiliconBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreFromBoot0Entry
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0RealTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus

/-!
# Baochip-1x 5-Core End-to-End Formal Verification — Public Auditor Entrypoint
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSummary`)

Thin single-import public auditor entrypoint re-exporting all `12` Baochip-1x FiveCore modules
(`AmbaBus`, `FiveCoreSpec`, `FiveCoreBioCoreProofs`, `FiveCoreBioIsaProof`,
`FiveCoreVexStage1Step`, `FiveCoreVexStage1Proof`, `FiveCoreBioImemLoadHw`,
`FiveCoreBioHardwareBridge`, `FiveCoreBoot0Handoff`, `FiveCoreSiliconBridge`,
`FiveCoreFromBoot0Entry`, `OssBus.RefinesAmbaBus`) and proving the substantive `A2`/`A6`
assumption discharge **`fiveCore_bus_assumptions_oss_discharged`** plus the zero-hypothesis
end-to-end non-vacuity witness **`fiveCore_demo_nonvacuous`** strictly `<= std3`
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/
`unsafe`).

## Headline Verification Pillars Re-Exported
1. **Conservative Asynchronous AMBA Bus & Substantive OSS Fabric Refinement (`AmbaBus`,
   `FiveCoreSpec`, `OssBus.RefinesAmbaBus`):**
   - `Bao1xBusAssumptions` (`6` explicit hardware/system assumptions `A1..A6`), with `A2`
     (`daricFabricFaithful`) discharged for the open-source BIO-sim fabrics by
     `OssBus.OssPath1FabricFaithful ∧ OssBus.OssPath2FabricFaithful` (taped-out Daric RTL
     remains outside scope) and `A6` (`bioProgramDiscipline`) static firmware obligations
     discharged by `bioProgs_errata_free` (`fiveCore_bus_assumptions_oss_discharged`; dynamic
     race freedom and causal polling discipline are discharged by `fiveCoreBioInv_race_free` and
     `FiveCoreVexStage1Proof`),
   - `ambaBus_store_total`, `ambaBus_load_total`, `imem_double_read_exact`,
     `imem_load_verify_sound`, `ambaBus_store_sfrCtrl_partialStrb_allows_update`,
     `ambaBus_restart_clears_fifo_while_active`,
   - `bioProgs_assemble_exact`, `bioProgs_errata_free`, `vexStage1Code_assemble_exact`,
     `vexStage1Code_decode_exact`, `vexStage1_partition_and_rodata_exact`.
2. **4-Core BIO ISA Pipeline & Necessity (`FiveCoreBioCoreProofs`, `FiveCoreBioIsaProof`):**
   - `bioProg0_mul_kernel_via_kraken`, `bioProg2_mul_kernel_via_kraken`,
   - `fiveCoreBioInv_*`, `fiveCoreBioInv_race_free`, `fiveCore_bioSystem_reaches_ready_and_done`,
     `fiveCore_bioSystem_requires_all_4_cores`.
3. **VexRiscv Stage-1 Safety, Reachability & M0 Pin Bridge (`FiveCoreVexStage1*`):**
   - `vexStage1_load_verify_safety`, `fiveCore_vexStage1_safety`,
     `fiveCore_vexStage1_done_correct`, `fiveCore_vexStage1_reaches_done`,
     `fiveCore_vexStage1_m0_fabric_bridge`, `fiveCore_vexStage1_m0_pins_bridge`.
4. **`11,849`-FF BIO Hardware IMEM Load + 4× `qPicoRv32` & 4× `CoreSlice`
   (`FiveCoreBioImemLoadHw`, `FiveCoreBioHardwareBridge`):**
   - `qBioBdma_closedLoop_loads_all_4_fiveCore_programs`,
     `qBioBdma_closedLoop_readback_last_word`,
     `fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline`,
     `fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline`, `fiveCore_bioHw_nonvacuous`.
5. **End-to-End `v0.10.0` `boot0 → Vex Stage-1 → AmbaBus → 4 BIO Cores → Vex Readback`
   (`FiveCoreBoot0Handoff`):**
   - `fiveCoreBioPipelineContract`, `fiveCoreBioProgressWitness`, `fiveCoreConcreteDmem_layout`,
     `bao1xBoot0_jumpTo_exec_exact`, `fiveCore_boot0_handoff_safety`,
     `fiveCore_rustEntry_to_fiveCore_safety`, `fiveCore_boot0_jumpTo_all5Cores_endToEnd`,
     `fiveCore_boot0_handoff_witness_10`.
6. **`23,397`-FF Dual-Silicon Transfer (`FiveCoreSiliconBridge`):**
   - `fiveCore_dual_silicon_ff_count`, `fiveCore_bioSilicon_loads_all_4_programs`,
     `fiveCore_bioSilicon_imemLoad_and_all4_cores`, `fiveCore_dual_silicon_transfer`,
     `fiveCore_dual_silicon_self_nonvacuous`.
7. **Unified Entry From First `boot0` Instruction `pc = 0x6000_0000` Onwards
   (`FiveCoreFromBoot0Entry`, `FiveCoreBoot0RealTrace`):**
   - `fiveCoreSteps_of_boot0Steps_nonBio`, `boot0Peripherals_disjoint_bioM0`,
     `boot0Step_pc_is_pc64`, `boot0FromEntry_boot0Steps`, `fiveCore_from_boot0_entry_endToEnd`,
     `fiveCore_from_boot0_entry_dual_silicon`, `fiveCore_boot0_entry_to_coreUser_nonBio`,
     `fiveCore_from_boot0_entry_nonvacuous`,
   - Zero-hypothesis single-execution real POR (`22.3M+` steps, RFC 8032 Ed25519ph slot-3
     `verify_prehashed`, developer `erase_secrets`, `jump_to(0x6002_0000)` → 5-core):
     `fiveCore_boot0_real_por_run`, `fiveCore_from_boot0_real_por_endToEnd`,
     `fiveCore_from_boot0_real_por_dual_silicon`, `fiveCore_from_boot0_real_por_nonvacuous`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.SocBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.SocLiveDatasheetSpecs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

@[expose] public section

/-- Concrete `Bao1xBusAssumptions` witness whose:
- `A2` (`daricFabricFaithful`) is discharged for the open-source BIO-sim fabrics by
  `OssBus.OssPath1FabricFaithful ∧ OssBus.OssPath2FabricFaithful` (`OssBus.RefinesAmbaBus`:
  universal Path 1 `4,892`-FF `qOssPxbar2x15Full` + `9 × 2,842`-FF `qBioChannel` multi-op trace
  refinement citing M1–M9, AND universal Path 2 `91`-FF `qOssAhbToAhbSync` + `56`-FF
  `qOssAhbToApbBioMux` refinement across all 9 BIO ports `apbper[4..12]`; taped-out Daric RTL
  remains outside scope), and
- `A6` (`bioProgramDiscipline`) static per-instruction obligations are discharged directly by the
  kernel-checked `bioProgs_errata_free` certificate (`checkBioWords`, `checkBioRefinableWords`,
  `isBioNoQuantaAndNoExt` on all `25` words across all `4` BIO cores; dynamic inter-core race
  freedom and causal host polling discipline are proved in `FiveCoreBioIsaProof` and
  `FiveCoreVexStage1Proof`). -/
def fiveCoreDemoBusAssumptions : Bao1xBusAssumptions where
  clockOk              := True
  daricFabricFaithful  := OssBus.OssPath1FabricFaithful ∧ OssBus.OssPath2FabricFaithful
  soleBioHost          := True
  bioResetOk           := True
  bioFirstEnableBenign := True
  bioProgramDiscipline :=
    (∀ cid : CoreId, checkBioWords (bioProgWords cid) = true) ∧
    (∀ cid : CoreId, checkBioRefinableWords (bioProgWords cid) = true) ∧
    (∀ cid : CoreId, checkBioWordsWith isBioNoQuantaAndNoExt (bioProgWords cid) = true)

end -- @[expose] public section

public section

/-- **Substantive `Bao1xBusAssumptions` Discharge (`fiveCore_bus_assumptions_oss_discharged`,
`<= std3`):**
Discharges `A2` (`daricFabricFaithful := OssBus.OssPath1FabricFaithful ∧
OssBus.OssPath2FabricFaithful`) substantively via
`⟨OssBus.ossPath1FabricFaithful_holds, OssBus.ossPath2FabricFaithful_holds⟩` (NOT `trivial`!) and
`A6` (`bioProgramDiscipline`) via `bioProgs_errata_free`. -/
theorem fiveCore_bus_assumptions_oss_discharged : fiveCoreDemoBusAssumptions.holds :=
  ⟨trivial, ⟨OssBus.ossPath1FabricFaithful_holds, OssBus.ossPath2FabricFaithful_holds⟩,
   trivial, trivial, trivial,
   ⟨bioProgs_errata_free.1, bioProgs_errata_free.2.1, bioProgs_errata_free.2.2.1⟩⟩

/-- **ZERO-HYPOTHESIS END-TO-END 5-CORE DEMO NON-VACUITY WITNESS
(`fiveCore_demo_nonvacuous`, `<= std3`):**
Jointly packages EVERY concrete non-vacuity check across the entire 5-core stack with ZERO
uninstantiated hypotheses:
1. **`Bao1xBusAssumptions` & `AmbaBus` Totality:**
   `fiveCoreDemoBusAssumptions.holds` (discharged by `fiveCore_bus_assumptions_oss_discharged`:
   substantive `A2` via `OssBus.ossPath1FabricFaithful_holds` &
   `OssBus.ossPath2FabricFaithful_holds`, and `A6` via `bioProgs_errata_free`),
   `canonicalBusAssumptionList.length = 6`, `ambaBus_store_total`, `ambaBus_load_total`, and exact
   `vexStage1Code_assemble_exact`.
2. **Concrete Adversarial `boot0 → Stage-1 → AmbaBus → 4 BIO Cores → Vex Readback` Witness
   (`x = 10#32 → 435#32`):**
   Full `fiveCore_boot0_handoff_witness_10` with dirty `0xDEAD_BEEF` IMEMs, dirty `0xCAFE_BABE`
   `imemLatch`, dirty `0xFFFF_FFFF`/`0xFFFF`/`0xBAD0_0BAD` `pclkSnap`, official `v0.10.0`
   `Boot0V0100Sha512Certified`, `8`-step `boot0::jump_to` + continuous `FiveCoreSteps` delivering
   `a0 = 435#32` and `memLoadU32 dmem FIVE_CORE_RESULT_ADDR 435#32`, universal adversarial safety,
   and 4-core necessity (`fiveCore_bioSystem_requires_all_4_cores`).
3. **`11,849`-FF BIO Hardware Execution Witness (`fiveCore_bioHw_nonvacuous`):**
   `100`-cycle closed-loop IMEM load from `0xDEAD_BEEF` SRAM + cycle-`105` APB readback + ALL `4`
   real `1,202`-FF `qPicoRv32` hardware cores AND ALL `4` real `1,426`-FF `CoreSlice` hardware
   slices computing `435#32`.
4. **`23,397`-FF Dual-Silicon Reflexive Witness (`fiveCore_dual_silicon_self_nonvacuous`):**
   Joint reflexive satisfaction of `11,548`-FF `SiliconStepEquiv` and `11,849`-FF
   `BioSiliconStepEquiv`, direct `fiveCore_dual_silicon_transfer` invocation
   (`Baochip1xSiliconCorrectness`, `FiveCoreVexSiliconPillar`, `BioSiliconAllTopProps`, full
   `boot0 → 5-core` `435#32` + safety + 4-core necessity + `100`-cycle IMEM load + cycle-`105`
   APB readback on `fiveCoreBioSelfStep`), and live `11,548`-FF VexRiscv POR reset → `0x6000_0000`
   directly on `fiveCoreVexSelfStep`. -/
theorem fiveCore_demo_nonvacuous :
    -- 1. `Bao1xBusAssumptions` + `AmbaBus` totality + binary assembly certificates
    (fiveCoreDemoBusAssumptions.holds ∧
     canonicalBusAssumptionList.length = 6 ∧
     (∀ (b : AmbaBusState) (bio : BioSystem) (w : BusWrite),
       IsBioM0Addr w.addr → ∃ b' bio', AmbaBusStep (b, bio) (.store w) (b', bio')) ∧
     (∀ (b : AmbaBusState) (bio : BioSystem) (addr : BitVec 32) (bits : Nat),
       IsBioM0Addr addr →
       ∃ val ok b' bio', AmbaBusStep (b, bio) (.load addr bits val ok) (b', bio')) ∧
     bioAssembleWords! vexStage1CodeProg VEX_STAGE1_CODE_PC = vexStage1CodeWords) ∧
    -- 2. Full concrete adversarial `boot0 -> 5-Core` witness (`10#32 -> 435#32` + 4-core need)
    (let st0 : MmioState 32 := fiveCoreConcreteJumpState 10#32
     ((∀ (cid : CoreId) (w : BitVec 10),
         (fiveCoreAdvInitRams.get cid).readWord w = 0xDEAD_BEEF#32) ∧
      fiveCoreAdvBusInit.imemLatch = 0xCAFE_BABE#32 ∧
      fiveCoreAdvBusInit.pclkSnap.eventStatus = 0xFFFF_FFFF#32 ∧
      fiveCoreAdvBusInit.pclkSnap.flevel = 0xFFFF#16 ∧
      (∀ fid : FifoId, fiveCoreAdvBusInit.pclkSnap.fdout fid = 0xBAD0_0BAD#32)) ∧
     Boot0V0100Sha512Certified ∧
     (∃ stBoot1 : MmioState 32,
       Boot0Steps boot0ConcreteEnv 8 st0 stBoot1 ∧
       stBoot1.mach.pc = pc64 BOOT1_START ∧
       JumpedToBoot1 stBoot1 BOOT1_START ∧
       (∃ fcDone : FiveCoreState,
         FiveCoreSteps boot0ConcreteEnv
           (st0, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fcDone ∧
         fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
         fcDone.1.mach.data.regs.get .a0 = 435#32 ∧
         memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32) ∧
       (∀ fc : FiveCoreState,
         FiveCoreSteps boot0ConcreteEnv (stBoot1, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fc →
         fc.1.mach.pc = pc64 VEX_DONE_PC →
         fc.1.mach.data.regs.get .a0 = 435#32 ∧
         memLoadU32 fc.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32)) ∧
     (∀ (j : CoreId) (evts : List BioEvent),
       (∀ ev ∈ evts, IsEnvBioEvent fiveCoreAdvBusInit ev) →
       let sysDis : BioSystem :=
         { BioSystem.init with
           coreEnabled := (Vec4.replicate true).set j false
           shared := { BioSystem.init.shared with
             imems := loadAllBioProgsImems fiveCoreAdvInitRams
             fifos := (Vec4.replicate {}).set 0 { entries := [10#32], lastRead := 0#32 } } }
       (runTrace sysDis evts).shared.eventBits.getLsbD 0 = false ∧
       (runTrace sysDis evts).shared.gpio.out.getLsbD 0 = false)) ∧
    -- 3. `11,849`-FF BIO hardware IMEM load + 4× `qPicoRv32` + 4× `CoreSlice` (`10#32 -> 435#32`)
    (let f0 := fiveCoreInitBioFullState fiveCoreDeadBeefInitRams
     let st100 := runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 100
     let sh0 : BioSharedState := { ({} : BioSharedState) with imems := imemsOfBioRams4 st100.rams }
     let shReady : BioSharedState := { sh0 with eventBits := sh0.eventBits ||| 2#24 }
     let shSeed : BioSharedState :=
       { shReady with fifos := shReady.fifos.set 0 ((shReady.fifos.get 0).push 10#32) }
     let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn witnessQ0.toQ witnessRstInp.toQ).1
     let sInit (c : CoreId) : CoreSliceLocalState :=
       { coreSt := qRst, pcSt := fiveCoreWitnessPcInit
       , imemSt := { undft_q := 0#32 }, ram := st100.rams c }
     (∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
       (st100.rams c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) ∧
     bioOutApbxImem
       (stepBioBdmaClosedLoop (runBioBdmaClosedLoop f0 fiveCoreImemLoadTrace 105)
         (fiveCoreImemLoadTrace 105)).2 3 =
       { prdata := bioProg3Words[7]'(by decide), pready := 1#1, pslverr := 0#1 } ∧
     (∃ (K0a K0b K1 K2 K3 : Nat)
       (q0Ready q0Done q1Done q2Done q3Done : PicoRv32State)
       (sh1 sh2 sh3 shFinal : BioSharedState),
       runPicoCoreStream 0 qRst sh0 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K0a) =
         (q0Ready, shReady) ∧
       runPicoCoreStream 0 q0Ready shSeed witnessSiliconEnvs witnessSiliconReadys (1 + K0a) K0b =
         (q0Done, sh1) ∧
       runPicoCoreStream 1 qRst sh1 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K1) =
         (q1Done, sh2) ∧
       runPicoCoreStream 2 qRst sh2 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K2) =
         (q2Done, sh3) ∧
       runPicoCoreStream 3 qRst sh3 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K3) =
         (q3Done, shFinal) ∧
       shFinal.eventBits.getLsbD 1 = true ∧ shFinal.eventBits.getLsbD 0 = true ∧
       shFinal.gpio.out.getLsbD 0 = true ∧ (shFinal.fifos.get 0).pop.1 = 435#32) ∧
     (∃ (K0a K0b K1 K2 K3 : Nat)
       (s0Ready s0Done s1Done s2Done s3Done : CoreSliceLocalState)
       (sh1 sh2 sh3 shFinal : BioSharedState),
       runCoreSliceClosedLoop 0 (sInit 0) sh0 (fun _ => {}) 0 (1 + K0a) = (s0Ready, shReady) ∧
       runCoreSliceClosedLoop 0 s0Ready shSeed (fun _ => {}) (1 + K0a) K0b = (s0Done, sh1) ∧
       runCoreSliceClosedLoop 1 (sInit 1) sh1 (fun _ => {}) 0 (1 + K1) = (s1Done, sh2) ∧
       runCoreSliceClosedLoop 2 (sInit 2) sh2 (fun _ => {}) 0 (1 + K2) = (s2Done, sh3) ∧
       runCoreSliceClosedLoop 3 (sInit 3) sh3 (fun _ => {}) 0 (1 + K3) = (s3Done, shFinal) ∧
       shFinal.eventBits.getLsbD 1 = true ∧ shFinal.eventBits.getLsbD 0 = true ∧
       shFinal.gpio.out.getLsbD 0 = true ∧ (shFinal.fifos.get 0).pop.1 = 435#32)) ∧
    -- 4. `23,397`-FF dual-silicon reflexive witness (Vex `11,548` + BIO `11,849`) + direct
    --    `fiveCore_dual_silicon_transfer` invocation
    (let aDefVex := Baochip1xState.pack Baochip1xState.default
     let stVex1 := Baochip1xState.unpack
       (fiveCoreVexSelfStep aDefVex fiveCoreVexPorResetWrapIn).1
     let aDefBio := BioBdmaState.qtype.pack (QType.default BioBdmaState.qtype)
     let siRun := runBioSiliconClosedLoop fiveCoreBioSelfStep fiveCoreBioImemDec
       (aDefBio, fiveCoreDeadBeefInitRams) fiveCoreImemLoadTrace
     let siOut := outBioSiliconClosedLoop fiveCoreBioSelfStep fiveCoreBioImemDec
       (aDefBio, fiveCoreDeadBeefInitRams) fiveCoreImemLoadTrace
     (Baochip1xState.size = 11548 ∧ BioBdmaState.qtype.size = 11849 ∧
      Baochip1xState.size + BioBdmaState.qtype.size = 23397) ∧
     SiliconStepEquiv fiveCoreVexSelfStep (fun i => i) (fun _ => false) ∧
     (∀ (tcbVex : Prop), SiliconArtifactRoot tcbVex →
       ∃ (hVex : Baochip1xSiliconCorrectness tcbVex fiveCoreVexSelfStep
           (fun i => i) (fun _ => false)),
         let st0 : MmioState 32 := fiveCoreConcreteJumpState 10#32
         FiveCoreVexSiliconPillar hVex fiveCoreConcreteEnv Boot0.rfc8032Ed25519phStrictOracle ∧
         (∃ stBoot1 : MmioState 32,
           Boot0Steps fiveCoreConcreteEnv 8 st0 stBoot1 ∧
           stBoot1.mach.pc = pc64 BOOT1_START ∧
           JumpedToBoot1 stBoot1 BOOT1_START ∧
           (∃ fcDone : FiveCoreState,
             FiveCoreSteps fiveCoreConcreteEnv
               (st0, fiveCoreAdvBusInit, fiveCoreAdvBioInit) fcDone ∧
             fcDone.1.mach.pc = pc64 VEX_DONE_PC ∧
             fcDone.1.mach.data.regs.get .a0 = 435#32 ∧
             memLoadU32 fcDone.1.mach.data.dmem FIVE_CORE_RESULT_ADDR 435#32)) ∧
         BioSiliconAllTopProps (fun w => bioWrapTestSe w = 0#1) fiveCoreBioSelfStep
           (invBit := fun _ => false) (BijectiveRMap.id BioBdmaState.qtype.size) ∧
         (∀ (c : CoreId) (i : Nat) (hi : i < (bioProgWords c).length),
           ((siRun 100).2 c).mem (BitVec.ofNat 10 i) = (bioProgWords c)[i]) ∧
         bioOutApbxImem (BioBdmaOut.qtype.unpack (siOut 105)) 3 =
           { prdata := bioProg3Words[7]'(by decide), pready := 1#1, pslverr := 0#1 }) ∧
     BioSiliconStepEquiv (fun w => bioWrapTestSe w = 0#1) BioBdmaOut.qtype.pack
       fiveCoreBioSelfStep (fun i => i) (fun _ => false) ∧
     (CoreBridge.absPc stVex1.1.1 = Boot0.BOOT0_START ∧
      BothAdaptersHwInv stVex1 ∧ CsrBridgeHwInv (csrBridgeOf stVex1))) := by
  have hW10 := fiveCore_boot0_handoff_witness_10
  have hHw := fiveCore_bioHw_nonvacuous
  have hDual := fiveCore_dual_silicon_self_nonvacuous
  refine ⟨⟨fiveCore_bus_assumptions_oss_discharged, canonicalBusAssumptionList_count,
      fun b bio w hA => ambaBus_store_total b bio w hA,
      fun b bio addr bits hA => ambaBus_load_total b bio addr bits hA,
      vexStage1Code_assemble_exact.2⟩,
    ⟨hW10.1, hW10.2.1, ?_, hW10.2.2.2.2⟩, hHw,
    ⟨hDual.1, hDual.2.1, ?_, hDual.2.2.2.1,
     hDual.2.2.2.2.2.2.1.1, hDual.2.2.2.2.2.2.1.2.2.2.2.2.1,
     hDual.2.2.2.2.2.2.1.2.2.2.2.2.2⟩⟩
  · rcases hW10.2.2.2.1 with
      ⟨stBoot1, hB0, _, hPcB1, hJmp, ⟨fcDone, hFcAll, hDonePc, hA0, hRes, _⟩, hSafe⟩
    exact ⟨stBoot1, hB0, hPcB1, hJmp, ⟨fcDone, hFcAll, hDonePc, hA0, hRes⟩, hSafe⟩
  · intro tcbVex hArt
    rcases hDual.2.2.1 tcbVex hArt with
      ⟨hVex, hPillar, _, ⟨stB1, hB0, _, hPcB1, hJmp, _,
        ⟨fcDone, _, hFcAll, hDonePc, hA0, hRes, _⟩, _⟩, _, hAllTop, hMem, hApb⟩
    exact ⟨hVex, hPillar, ⟨stB1, hB0, hPcB1, hJmp, ⟨fcDone, hFcAll, hDonePc, hA0, hRes⟩⟩,
      hAllTop, hMem, hApb⟩

/-- Fast-auditable core bus & assembly certificate (`fiveCore_bus_and_firmware_certified`,
`<= std3`). -/
theorem fiveCore_bus_and_firmware_certified :
    fiveCoreDemoBusAssumptions.holds ∧
    canonicalBusAssumptionList.length = 6 ∧
    fiveCoreSpec 10#32 = 435#32 ∧
    allBioProgWords.length = 25 ∧
    vexStage1Bytes.size = 1056 ∧
    readU32LE vexStage1Bytes 0x00 = 0x3000_006f#32 ∧
    vexStage1BioM0Addrs.length = 29 :=
  ⟨fiveCore_bus_assumptions_oss_discharged,
   canonicalBusAssumptionList_count, fiveCoreSpec_10, allBioProgWords_length,
   vexStage1_partition_and_rodata_exact.2.2.2.1, vexStage1_sigHeader_valid.1,
   vexStage1BioM0Addrs_length⟩

end -- public section

/-! ## Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_bus_assumptions_oss_discharged'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_bus_assumptions_oss_discharged

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_bus_and_firmware_certified'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_bus_and_firmware_certified

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_demo_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_demo_nonvacuous

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_jumpTo_all5Cores_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_boot0_jumpTo_all5Cores_endToEnd

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_dual_silicon_transfer'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_dual_silicon_transfer

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_dual_silicon_self_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_dual_silicon_self_nonvacuous

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_entry_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_entry_endToEnd

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_entry_dual_silicon'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_entry_dual_silicon

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_entry_to_coreUser_nonBio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_boot0_entry_to_coreUser_nonBio

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_entry_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_entry_nonvacuous

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_boot0_real_por_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_boot0_real_por_run

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_real_por_endToEnd'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_real_por_endToEnd

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_real_por_dual_silicon'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_real_por_dual_silicon

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fiveCore_from_boot0_real_por_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fiveCore_from_boot0_real_por_nonvacuous

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
