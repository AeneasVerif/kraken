/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopDatasheetLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreProgramBridge

/-!
# Baochip-1x BIO Wave-3 Top-Level Composition Umbrella
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSummary`)

Thin umbrella re-exporting all Wave-3 top-level composition bridges closing the cross-layer gaps
documented in `Bio/README.md` (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/
`unsafe`, zero CEC/AIG/solver imports):

1. **`TopDatasheetLift`** (backed by `TopBdmaProj`, `TopImemNiLeaf`, `TopImemNiProj`,
   `TopIrqTraceLeaf`, `TopIrqTrace`):
   Lifts Layer L4 security & datasheet properties directly onto the real `11,849`-FF `qBioBdma`,
   `qBioBdmaSiliconWrap` (`test_se = 0#1`), and closed-loop `stepBioBdmaClosedLoop` (with all 4
   `bioram1kx32` RAMs closed-loop):
   - `axi_aw_bodge_word_and_page`, `qBioBdma_bdma_protected_exclusion`,
     `qBioBdmaSiliconWrap_bdma_protected_exclusion`, `qBioBdma_top_page_always_gutter`,
     `qBioBdma_sfr_config_bit6_bit7_quirk`
   - `stepBioBdmaClosedLoop_enSync_preserved`, `stepBioBdmaClosedLoop_imem_enabled_noninterference`
   - `qBioBdma_sfr_cfginfo`, `qBioBdma_alias_page_eq`, `qBioBdma_irq_silicon_spec`,
     `qBioBdma_irq_silicon_bug_witness`, `qBioBdma_disabled_cores_cannot_op_fifo`
   - `qBioBdma_top_datasheet_nonvacuous`
2. **`TopCoreProgramBridge`**:
   Composes Layer L3 core refinement (`qPicoRv32_refines_bioCoreSteps` and
   `qPicoRv32_reset_and_run_refines`) directly with Layer L5 symbolic firmware programs on
   fabricated `1,202`-FF `qPicoRv32`:
   - `qPicoRv32_exec_gpioPulseProg` & `qPicoRv32_gpioPulse_blocks_without_quantum`
   - `qPicoRv32_exec_bdmaFilterProg_{allowed,disallowed,unmapped}` & `qPicoRv32_exec_bdmaFilterProg`
   - `qPicoRv32_refines_bioCoreSteps_of_inv`, `qPicoRv32_exec_fifoCore0Kernel` (**`Kraken.RISCV →
     BioMachine → qPicoRv32`** vertical chain!), & `qPicoRv32_exec_fifoCore0_from_reset`
   - `qPicoRv32_l5_programs_nonvacuous`
3. **`TopSiliconTransfer`**:
   L2/L6 silicon step-equivalence transfer bridge parameterized over `BioSiliconStepEquiv`
   (definitionally matching `ZeroGapGeneric.QSeqSiliconStepEquiv qBioBdmaSiliconWrap ...`):
   - `bioSiliconStepEquiv_trace`, `bioSiliconClosedLoop_trace`,
     `bioSilicon_transfer_hyperproperty`, `siliconStep_inherits_top_props`,
     `bioSiliconStepEquiv_self_nonvacuous`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.RegFifo
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ApbSfr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBankProofs
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Filter
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaProps
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaClosedLoop
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

public section

/-- **Unified Wave-3 Top-Level Composition Non-Vacuity Witness (`bio_top_compose_nonvacuous`,
`<= std3`):** Jointly witnesses constructive non-vacuity across all three top-level bridges:
1. Top-level Layer L4 datasheet & security theorems lifted onto `11,849`-FF `qBioBdma` and
   closed-loop `stepBioBdmaClosedLoop` (`qBioBdma_top_datasheet_nonvacuous`).
2. Layer L5 firmware (`GpioPulseProg`, `BdmaFilterProg`, `FifoPipelineProg` `Kraken.RISCV` kernel)
   executing from hardware reset on fabricated `1,202`-FF `qPicoRv32`
   (`qPicoRv32_l5_programs_nonvacuous`).
3. `BioSiliconStepEquiv` & `siliconStep_inherits_top_props` silicon transfer contract
   (`bioSiliconStepEquiv_self_nonvacuous`). -/
theorem bio_top_compose_nonvacuous :
    -- 1. Top-level `11,849`-FF `qBioBdma` / `stepBioBdmaClosedLoop` datasheet witness
    (let Protected : BitVec 32 → Prop := fun a => pageOf a = 0x60020#20
     let sEn := mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24
     let fEn : BioBdmaFullState := { chip := sEn, rams := BioRams4.zero }
     let iCfg := mkTopWitnessClosedIn 0#1 0#1 (apbReadAccessRec 0x004#12) apbIdleRec apbIdleRec
     let iWrImem := mkTopWitnessClosedIn 0#1 0#1 apbIdleRec
       (apbWriteAccessRec 0x000#12 0xDEADBEEF#32) apbIdleRec
     let iIdle := mkTopWitnessClosedIn 0#1 0#1 apbIdleRec apbIdleRec apbIdleRec
     let out := qBioBdma.outAt sEn (fun _ => feedBioRams4 BioRams4.zero iIdle) 0
     ¬ Protected (bioOutAximAxil out).aw.addr ∧
     (runBioBdmaClosedLoop fEn (fun _ => iWrImem) 2).rams =
       (runBioBdmaClosedLoop fEn (fun _ => iIdle) 2).rams ∧
     bioOutApbx (stepBioBdmaClosedLoop fEn iCfg).2 = (0x10000408#32, 1#1, 0#1, ())) ∧
    -- 2. Cycle-accurate `qPicoRv32` L5 firmware execution (`Kraken → BioMachine → qPicoRv32`)
    (let q0 := mkWitnessQ0Regs 0#32 6#32 5#32
     let sh0 : BioSharedState :=
       { ({} : BioSharedState) with
         imems := ({} : BioSharedState).imems.set 0 (({} : Imem).loadWords 0#10 fifoPipeCore0Words)
         fifos := ({} : BioSharedState).fifos.set 0 (({} : BioFifo).push 7#32) }
     let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ witnessRstInp.toQ).1
     ∃ (tr : List (BioCoreEnv × Bool)) (qF : PicoRv32State) (shF : BioSharedState),
       runPicoCoreTrace 0 qRst sh0 ((({} : BioCoreEnv), true) :: tr) = (qF, shF) ∧
       (shF.fifos.get 1).pop.1 = 47#32) ∧
    -- 3. `BioSiliconStepEquiv` transfer contract witness
    (let selfStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
        BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size :=
      fun a wInp =>
        let r := qBioBdmaSiliconWrap.stepFn (BioBdmaState.qtype.unpack a) wInp
        (BioBdmaState.qtype.pack r.1, BioBdmaOut.qtype.pack r.2)
     BioSiliconStepEquiv (fun w => bioWrapTestSe w = 0#1) BioBdmaOut.qtype.pack selfStep
       (fun i => i) (fun _ => false)) :=
  ⟨⟨qBioBdma_top_datasheet_nonvacuous.1.1,
    qBioBdma_top_datasheet_nonvacuous.2.1,
    qBioBdma_top_datasheet_nonvacuous.2.2.1.1⟩,
   qPicoRv32_l5_programs_nonvacuous.2.2,
   bioSiliconStepEquiv_self_nonvacuous.1⟩

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.bio_top_compose_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bio_top_compose_nonvacuous

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
