/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopDatasheetLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreProgramBridge

/-!
# Baochip-1x BIO Top-Level Composition Umbrella
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSummary`)

Thin umbrella re-exporting the top-level composition bridges (`<= std3`, zero `sorry`/
`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero CEC/AIG/solver imports):

1. **`TopDatasheetLift` & `TopImemLoadLift`** (backed by `TopBdmaProj`, `TopImemNiLeaf`,
   `TopImemNiProj`, `TopIrqTraceLeaf`, `TopIrqTrace`):
   Lifts core Layer L4 security and datasheet properties onto `11,849`-FF `qBioBdma`,
   `qBioBdmaSiliconWrap` (`test_se = 0#1`), and closed-loop `stepBioBdmaClosedLoop` (coupled with
   all four `bioram1kx32` RAMs):
   - `axi_aw_bodge_word_and_page`, `qBioBdma_bdma_protected_exclusion`,
     `qBioBdmaSiliconWrap_bdma_protected_exclusion`, `qBioBdma_top_page_always_gutter`,
     `qBioBdma_sfr_config_bit6_bit7_quirk`
   - `stepBioBdmaClosedLoop_enSync_preserved`, `stepBioBdmaClosedLoop_sfrCtrl_preserved`,
     `stepBioBdmaClosedLoop_imem_enabled_noninterference` (host-to-chip integrity excluding
     `apbx_imem[*].prdata`), `stepBioBdmaClosedLoop_imem_disabled_load_readback`
   - `qBioBdma_sfr_cfginfo`, `qBioBdma_alias_page_eq`, `qBioBdma_irq_silicon_spec`,
     `qBioBdma_irq_silicon_bug_witness` (18-cycle clocked from-reset trace),
     `qBioBdma_disabled_cores_cannot_op_fifo` (single-step all-cores-disabled FIFO hold)
   - `qBioBdma_top_datasheet_nonvacuous` & `stepBioBdmaClosedLoop_imem_disabled_load_witness`
     (active-clock `BioClockTicks.allActive` witnesses).
2. **`TopCoreProgramBridge`**, **`TopCoreGpioBridge`**, & **`TopCoreEventBridge`**:
   Composes Layer L3 streaming core refinement (`qPicoRv32_refines_stepCore_stream`,
   `qPicoRv32_refines_bioCoreSteps_stream`, `qPicoRv32_reset_establishes_rel_any_mr`, and
   `coreBoundaryRel_frame_imem`) directly with all four Layer L5 symbolic firmware suites on
   `1,202`-FF `qPicoRv32` inside `CoreRefinesRel.stepPicoCore` under arbitrary `BusLive readys`
   wait-state streams (including silicon `REGISTER_RAM` 1-cycle waits `t % 2 == 1`) and per-cycle
   varying `envs : Nat → BioCoreEnv`:
   - `qPicoRv32_exec_gpioPulseProg` & `qPicoRv32_gpioPulse_blocks_without_quantum`
   - `qPicoRv32_exec_bdmaFilterProg_{allowed,disallowed,unmapped}` & `qPicoRv32_exec_bdmaFilterProg`
   - `qPicoRv32_refines_bioCoreSteps_of_inv`, `qPicoRv32_exec_fifoCore0Kernel` (`Kraken.RISCV →
     BioMachine → streaming qPicoRv32`), & `qPicoRv32_exec_fifoCore0_from_reset`
   - `qPicoRv32_eventSync_blocks_before_signal` & `qPicoRv32_exec_eventSyncProg_handshake`
   - `qPicoRv32_l5_programs_nonvacuous`.
   *(Scope boundary: L5 → L3 runs `qPicoRv32` inside `CoreRefinesRel.stepPicoCore` with
   existential retirement cycle counts `∃ K`; coupling `stepPicoCore` to the four cores embedded
   in `11,849`-FF `qBioBdma` is separate L3 ↔ L1 work.)*
3. **`TopSiliconTransfer`**:
   L2/L6 silicon step-equivalence transfer bridge parameterized over `BioSiliconStepEquiv`
   (definitionally matching `ZeroGapGeneric.QSeqSiliconStepEquiv qBioBdmaSiliconWrap ...`):
   - `bioSiliconStepEquiv_trace`, `bioSiliconClosedLoop_trace`,
     `bioSilicon_transfer_hyperproperty`, `siliconStep_inherits_top_props`,
     `siliconStep_inherits_all_top_props` (all 11 lifted properties), and
     `bioSiliconStepEquiv_self_nonvacuous` (reflexive active-clock satisfiability witness).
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

/-- **Unified Top-Level Composition Non-Vacuity Witness (`bio_top_compose_nonvacuous`,
`<= std3`):** Jointly witnesses constructive satisfiability across all three top-level bridges:
1. Active-clock (`BioClockTicks.allActive`) Layer L4 datasheet and security theorems lifted onto
   `11,849`-FF `qBioBdma` and closed-loop `stepBioBdmaClosedLoop` (including enabled-core 4-cycle
   IMEM host-APB integrity and disabled-core 9-cycle IMEM load/readback contrast).
2. Silicon-stream (`witnessSiliconEnvs`, `witnessSiliconReadys`) Layer L5 firmware execution
   from hardware reset on `1,202`-FF `qPicoRv32` inside `stepPicoCore` (FifoPipeline Core 0 via
   `Kraken.RISCV`; all four suites including 2-core `EventSyncProg` are witnessed in
   `qPicoRv32_l5_programs_nonvacuous`).
3. Reflexive satisfiability of `BioSiliconStepEquiv` and `siliconStep_inherits_all_top_props`. -/
theorem bio_top_compose_nonvacuous :
    -- 1. Active-clock `11,849`-FF `qBioBdma` / `stepBioBdmaClosedLoop` datasheet witness
    (let Protected : BitVec 32 → Prop := fun a => pageOf a = 0x60020#20
     let sEn := mkTopWitnessChip 1#1 0b0001#4 0x1#32 0x2#32 0b0010#4 0x0#24
     let fEn : BioBdmaFullState := { chip := sEn, rams := BioRams4.zero }
     let fDisLoad : BioBdmaFullState :=
       { chip := QType.default BioBdmaState.qtype
       , rams := fun _ => { mem := fun _ => 0x11223344#32, q := 0#32 } }
     let iCfg := mkTopWitnessClosedIn BioClockTicks.allActive
       (apbReadAccessRec 0x004#12) apbIdleRec apbIdleRec
     let iIdle := mkTopWitnessClosedIn BioClockTicks.allActive apbIdleRec apbIdleRec apbIdleRec
     let out := qBioBdma.outAt sEn (fun _ => feedBioRams4 BioRams4.zero iIdle) 0
     ¬ Protected (bioOutAximAxil out).aw.addr ∧
     (runBioBdmaClosedLoop fEn imemLoadWitnessTr 4).rams =
       (runBioBdmaClosedLoop fEn (fun _ => iIdle) 4).rams ∧
     ((runBioBdmaClosedLoop fDisLoad imemLoadWitnessTr 4).rams 0).mem 42#10 = 0xDEADBEEF#32 ∧
     bioOutApbx (stepBioBdmaClosedLoop fEn iCfg).2 = (0x10000408#32, 1#1, 0#1, ())) ∧
    -- 2. Streaming `qPicoRv32` L5 firmware (`Kraken → BioMachine → qPicoRv32`, `t % 2 == 1`)
    (let q0 := mkWitnessQ0Regs 0#32 6#32 5#32
     let sh0 : BioSharedState :=
       { ({} : BioSharedState) with
         imems := ({} : BioSharedState).imems.set 0 (({} : Imem).loadWords 0#10 fifoPipeCore0Words)
         fifos := ({} : BioSharedState).fifos.set 0 (({} : BioFifo).push 7#32) }
     let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ witnessRstInp.toQ).1
     ∃ (K : Nat) (qF : PicoRv32State) (shF : BioSharedState),
       runPicoCoreStream 0 qRst sh0 witnessSiliconEnvs witnessSiliconReadys 0 (1 + K) =
         (qF, shF) ∧
       (shF.fifos.get 1).pop.1 = 47#32) ∧
    -- 3. Reflexive `BioSiliconStepEquiv` transfer contract satisfiability witness
    (let selfStep : BitVec BioBdmaState.qtype.size → BioBdmaSiliconWrapIn.qtype.interp →
        BitVec BioBdmaState.qtype.size × BitVec BioBdmaOut.qtype.size :=
      fun a wInp =>
        let r := qBioBdmaSiliconWrap.stepFn (BioBdmaState.qtype.unpack a) wInp
        (BioBdmaState.qtype.pack r.1, BioBdmaOut.qtype.pack r.2)
     BioSiliconStepEquiv (fun w => bioWrapTestSe w = 0#1) BioBdmaOut.qtype.pack selfStep
       (fun i => i) (fun _ => false)) :=
  ⟨⟨qBioBdma_top_datasheet_nonvacuous.1.1,
    qBioBdma_top_datasheet_nonvacuous.2.1,
    qBioBdma_top_datasheet_nonvacuous.2.2.1.1,
    qBioBdma_top_datasheet_nonvacuous.2.2.2.1.1⟩,
   qPicoRv32_l5_programs_nonvacuous.2.2.1,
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
