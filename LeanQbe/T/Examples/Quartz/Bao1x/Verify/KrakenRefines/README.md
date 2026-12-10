# `LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines`: Bao1x Refines `Kraken.RISCV` (Milestone 3)

Proves that the Quartz model of the Bao1x `VexRiscvAxi4` core, the whole chip, and any
CEC-verified `11,548`-FF silicon netlist refine Kraken's RV32IM byte-fetching semantics
(`Kraken.RISCV.byteStep1 .rv32im img baseAddr`, `Kraken/RISCV/ByteSem.lean`): every
`Kraken.Eventually` postcondition proved for a program image transfers to the hardware
architectural state when execution reaches the return address.

Landed in 65f77603d (merge of 9524f010a). Its commit message reports 17 modules, +25,915 LOC,
597/597 `--wfail` jobs, `<= std3`, 0/17 firewall, and "full 49-instr RV32IM+RVC datapath
equivalence"; `wc -l` at HEAD gives 25,897 lines for the 17 modules.

## Connection theorems

| Theorem | File | Statement (informal) |
| :--- | :--- | :--- |
| `bao1xCore_sound_of_kraken_eventually` (2A) | [`CoreRefinesKraken.lean`](CoreRefinesKraken.lean) | Live `Core.stepCpuAclk` traces (`CoreBusStep`) satisfy any `Kraken.Eventually (byteStep1 .rv32im ...)` postcondition at `ra`. |
| `bao1xVexCore_sound_of_kraken_eventually` (2A) | [`CoreRefinesKraken.lean`](CoreRefinesKraken.lean) | Same, for the 3-clock-domain `Core.qVexRiscvCore` (`VexCoreBusStep`). |
| `baochip1xQuartz_sound_of_kraken_eventually` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Whole-chip closed run of `qBaochip1xSiliconWrap ⊗ ChipRams18 ⊗ Bao1xBusEnvState`. |
| `baochip1xSilicon_sound_of_kraken_eventually` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Any silicon step function given `BijectiveRMap` and `SiliconStepEquiv` (`SiliconChipClosedRun`). |
| `baochip1xSilicon_kraken_of_cert` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Corollary taking both hypotheses from a `Baochip1xSiliconCorrectness` certificate (`Verify/Baochip1xCorrectnessSpec.lean`). |

## Modules

Five modules import `Kraken.*` directly (marked K); the other twelve are Kraken-free.

| Module | Role |
| :--- | :--- |
| [`DecodeBridge.lean`](DecodeBridge.lean) (K) | Immediates (`imm_extract_eq_kraken`), RV32M `DIV`/`REM` (`div_rv32m_signed_complete`) and `MUL*` (`mul_3stage_eq_kraken_rv32m`), and decode/RVC/control agreement (`bao1x_decode_legal_of_kraken`). |
| [`DecodeDatapath.lean`](DecodeDatapath.lean) (K) | LSU agreement (`lsu_load_eq_kraken`, ...) and the datapath step theorem `bao1x_datapath_eq_kraken_rv32im`. |
| [`BusModel.lean`](BusModel.lean) | Physical memory predicates, DbusAxi write-buffer abstraction, the two-port bus automaton `Bao1xBusEnvStep`, and M2-aperture routing transparency. |
| [`PipeInvBase.lean`](PipeInvBase.lean) | Pipeline invariant definitions, cache coherence predicates, ghost-queue stage correspondence, and unit lemmas on `Core.stepCpuAclk`. |
| [`PipeInv.lean`](PipeInv.lean) | `coreWbCommit`, `PipeStepView`, shared `CoreBusStep` helpers, and WriteBack commit/stutter theorems. |
| [`PipeStepHelpers.lean`](PipeStepHelpers.lean) | `PipeFullViewAt` datapath view, forwarding, branch prediction, `MulDiv`/`Div` step lemmas, and `DataCache` stage helpers. |
| [`PipeStepStages.lean`](PipeStepStages.lean) | 1-step preservation of the per-stage parts of `PipeGhostInv` (`WbStageSpec`, `MemStageSpec`, ...). |
| [`PipeStepPreserve.lean`](PipeStepPreserve.lean) | Combined 1-step preservation `pipeStage_step_preserve`. |
| [`ICacheCoh.lean`](ICacheCoh.lean) | ICache-bus coupling, refill coherence, tag uniqueness (`icacheBusInv_preserve`). |
| [`DCacheCoh.lean`](DCacheCoh.lean) | Write-through DCache-DBus coherence and tag uniqueness (`dcacheBusInv_preserve`). |
| [`PipeAuxPreserve.lean`](PipeAuxPreserve.lean) | `pipeAuxInv_preserve` and the full core invariant `FullCoreInv` (`fullCoreInv_of_cleanEntry`, `fullCoreInv_preserve`). |
| [`WbToKraken.lean`](WbToKraken.lean) (K) | State relation `Bao1xKrakenRel`, `instExec_refines_kraken_byteStep1`, and `Eventually` elimination `coreTrace_sound_of_kraken_eventually_at_ra`. |
| [`CoreRefinesKraken.lean`](CoreRefinesKraken.lean) (K) | Connection Theorem 2A (`coreBusStep_refines_kraken_step`, `bao1xCore_sound_of_kraken_eventually`, `bao1xVexCore_sound_of_kraken_eventually`). |
| [`FabricM2Base.lean`](FabricM2Base.lean) | Closed-loop chip + 18-SRAM + bus runs (`QuartzChipClosedRun`, `SiliconChipClosedRun`) and the silicon-to-Quartz lift (`siliconChip_transfer_of_cert`). |
| [`FabricM2.lean`](FabricM2.lean) | Exact 6-cycle M2 read / 7-cycle M2 write crossbar round-trips (`qAxiCrossbar_m2_{read,write}_single_roundtrip`) and core + M2 step extraction. |
| [`ChipTraceSpec.lean`](ChipTraceSpec.lean) | Whole-chip-to-core extraction (`quartzChipClosedRun_extract_vexStep`) and `quartzChipClosedRun_to_vexCoreBusStep`. |
| [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) (K) | Connection Theorem 2B (whole chip and silicon). |

## Build & axiom status

All 17 modules are imported by [`LeanQbe/T/Examples/Hub.lean`](../../../../Hub.lean), so they build
with the default `LeanQbe` library. To build only this layer:

```bash
lake build LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken
```

Headline theorems are pinned in-file with `#guard_msgs in #print axioms` to
`[propext, Classical.choice, Quot.sound]` (`<= std3`); module docstrings state zero `sorry`,
`native_decide`, and `bv_decide`. None of these theorems are listed in `scripts/headlines.d/` yet.

## Related

- [`../../Netlist/README.md`](../../Netlist/README.md): silicon TCB and the certificate consumed by
  `baochip1xSilicon_kraken_of_cert`.
- [`../../../../../Rv32/README.md`](../../../../../Rv32/README.md): Milestone 2 RV32IM compiler whose
  `byteStep1` soundness theorems compose with these refinements.
- [`Kraken/RISCV/Test/README.md`](../../../../../../../Kraken/RISCV/Test/README.md): differential tests
  for Kraken's RISC-V semantics.
- [Bao1x verification architecture](../../BAOCHIP_VERIFICATION_ARCHITECTURE.md).
