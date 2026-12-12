# `LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines` & `EndToEnd`: Bao1x `Kraken.RISCV` Refinement (M3) & TCB-Free End-to-End Silicon Execution (M4)

**Milestone 3 (`KrakenRefines/`)** proves that the Quartz model of the Bao1x `VexRiscvAxi4` core,
the whole chip, and any CEC-verified `11,548`-FF silicon netlist refine Kraken's RV32IM
byte-fetching semantics (`Kraken.RISCV.byteStep1 .rv32im img baseAddr`, `Kraken/RISCV/ByteSem.lean`):
every `Kraken.Eventually` postcondition proved for a program image transfers to the hardware
architectural state when execution reaches the return address.

**Milestone 4 (`../EndToEnd/`)** composes Milestone 3 with the Milestone 2 RV32IM compiler
([`LeanQbe/T/Rv32/`](../../../../../Rv32/README.md)) to establish **TCB-free end-to-end execution**
of LeanQbe-compiled RV32IM machine code (`addMul32Bytes`, `sumArray32Bytes`) across the `4,625`-FF
`qVexRiscvCore`, the `11,548`-FF whole-chip Quartz RTL (`qBaochip1xSiliconWrap`), and any coupled
`11,548`-FF synthesized gate-level netlist — with both `Kraken.RISCV` and the RV32 compiler
completely outside the exported TCB.

Milestone 3 landed in `65f77603d` (merge of `9524f010a`, 17 base modules, `<= std3`, 0/17 firewall,
full 49-instr RV32IM+RVC datapath equivalence; `c3df19f8f` later gated `memLrsc`/`memAmo` by
`memEn` in bare-M-mode predicates so VexRiscv Espresso PLA don't-care bits on `JAL` instructions
pass cleanly; Audit R72 `ab4c561b7` cut `12.86 MB` [`-96.74%`] public `.olean` and `14.61 MB`
[`-48.75%`] total `.olean` across `DecodeBridge` [`3.836 → 0.181 MB`, `-95.28%`], `DecodeDatapath`
[`2.406 → 0.164 MB`, `-93.19%`], and `Rv32/Examples/SumArray32Spec` [`7.056 → 0.089 MB`, `-98.74%`,
`12.46×` faster cold elab], with `congr_eq 191 → 0`, `simp-bombs 22 → 0`, `split-bombs 45 → 0`).
Milestone 4 landed in `69b7dafe9` (merge of `29bc43238`, `8` base modules, `9` exported `<= std3`
theorems, compile-time `TCB_FIREWALL_OK`). Building on them, **`CT-2` + `CT-3` + `CT-3B`**
(`21f77d55a`, capstone `71df9ef57`, M-mode `MachineData` alignment `a1921e80d`/`6ccc63db1`, plus
R2-W1/W2 `.olean` diets in `24edf1d63`/`f26c78ac1`/`746080463`) added `9` constant-time
refinement modules under `KrakenRefines/` (`26` `.lean` modules total, `42,919` LOC) and `25`
TCB-free constant-time end-to-end modules under `EndToEnd/` (`33` `.lean` modules total, `42,869`
LOC), proving `ct_memequal32` and `addMul32` constant-time and functionally correct on Bao1x
silicon (`6` exported `<= std3` theorems in `Bao1xCtEndToEnd.lean`, `TCB_FIREWALL_OK`).

## Connection theorems

| Theorem | File | Statement (informal) |
| :--- | :--- | :--- |
| `bao1xCore_sound_of_kraken_eventually` (2A) | [`CoreRefinesKraken.lean`](CoreRefinesKraken.lean) | Live `Core.stepCpuAclk` traces (`CoreBusStep`) satisfy any `Kraken.Eventually (byteStep1 .rv32im ...)` postcondition at `ra`. |
| `bao1xVexCore_sound_of_kraken_eventually` (2A) | [`CoreRefinesKraken.lean`](CoreRefinesKraken.lean) | Same, for the 3-clock-domain `Core.qVexRiscvCore` (`VexCoreBusStep`). |
| `baochip1xQuartz_sound_of_kraken_eventually` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Whole-chip closed run of `qBaochip1xSiliconWrap ⊗ ChipRams18 ⊗ Bao1xBusEnvState`. |
| `baochip1xSilicon_sound_of_kraken_eventually` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Any silicon step function given `BijectiveRMap` and `SiliconStepEquiv` (`SiliconChipClosedRun`). |
| `baochip1xSilicon_kraken_of_cert` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Corollary taking both hypotheses from a `Baochip1xSiliconCorrectness` certificate (`Verify/Baochip1xCorrectnessSpec.lean`). |

## Modules

For the `17` base Milestone 3 modules below, five import `Kraken.*` directly (marked K) and twelve
are Kraken-free; `KrakenRefines/` additionally houses `9` **`CT-2`** constant-time refinement
modules (`Bao1xCt{HwObsBase,HwObs,CoreRefinesBase,CoreLockstepNS,CoreRefines,ChipLockstep,ChipStep2k,SocLockstep,RefinesKraken}.lean`,
`26` `.lean` modules total, `42,919` LOC).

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

## Milestone 4: TCB-Free End-to-End Compiled RV32IM Execution (`../EndToEnd/`)

[`Bao1xEndToEnd.lean`](../EndToEnd/Bao1xEndToEnd.lean) exports `9` whole-system `<= std3`
theorems whose public types mention **only** concrete machine-code byte arrays (`addMul32Bytes`,
`sumArray32Bytes`, `rv32NopPad16`), Bao1x RTL / `11,548`-FF silicon netlist definitions
(`qVexRiscvCore` `4,625` FF, `qBaochip1xSiliconWrap` `11,548` FF, `Baochip1xSiliconCorrectness`,
`SiliconStepEquiv`), bus/SRAM trace predicates, and pure Lean arithmetic (`a * b + c`,
`xs.foldl (· + ·) 0#32`). A compile-time `run_meta` transitive closure check (`TCB_FIREWALL_OK`)
verifies that zero `Kraken.*`, IR, compiler, `CoreStepGuard`, `PipeGhost`, or `hNoEbreak`
constants appear anywhere in the exported theorem statements.

### Exported M4 theorems (`Bao1xEndToEnd.lean`)

| Theorem | Hardware tier & guarantee |
| :--- | :--- |
| `bao1xVexCore_runs_{addMul32,sumArray32}_correct` | 3-clock-domain `4,625`-FF `qVexRiscvCore` (`VexCoreBusStep`) + 16 cache SRAMs + M2 bus: returns `a * b + c` / `xs.foldl (· + ·) 0#32` in `a0`, preserves `sp`, `x0 = 0`, `s0..s11`, `DebugAclkIdle`, `codeMem` (and input array `xs`). |
| `bao1xQuartz_runs_{addMul32,sumArray32}_correct` | 5-clock-domain `11,548`-FF whole-chip Quartz RTL `qBaochip1xSiliconWrap` (`QuartzChipClosedRun`) + 18 SRAMs + `debugResetSync = (0, 0)`. |
| `bao1xSilicon_runs_{addMul32,sumArray32}_correct` | Coupled `11,548`-FF synthesized gate-level netlist (`SiliconChipClosedRun` via `BijectiveRMap` + `SiliconStepEquiv`). |
| `bao1xSilicon_runs_{addMul32,sumArray32}_of_cert` | 1-line corollaries consuming an auditor-facing `Baochip1xSiliconCorrectness` certificate directly. |
| `bao1x_endToEnd_nonvacuity_witness` | Live 41-cycle `kernel_rfl` concrete execution of `addMul32(6, 7, 0) = 42` on `qVexRiscvCore` + 16 SRAMs + M2 bus, plus a live `11,548`-FF `qBaochip1xSiliconWrap` cycle-1 step and a `sumArray32([42#32])` entry step. |

### M4 modules (`8` modules, `11,258` LOC)

| Module | LOC | Role |
| :--- | ---: | :--- |
| [`Bao1xFetchLockstep.lean`](../EndToEnd/Bao1xFetchLockstep.lean) | 1,772 | Kraken-free `FetchStageViewAt`, `FetchPcLockstepInv`, and `SpecDecodeBoundInv` proving fetch-stage lockstep and speculative BTFN decode bounds. |
| [`Bao1xEndToEndCore.lean`](../EndToEnd/Bao1xEndToEndCore.lean) | 1,249 | Internal joint-induction drivers (`bao1x{Core,VexCore,Quartz,Silicon}_joint_sound`) eliminating `CoreStepGuard`, `PipeGhost`, and `hNoEbreakAll`. |
| [`Bao1xEndToEndAddMul.lean`](../EndToEnd/Bao1xEndToEndAddMul.lean) | 1,399 | Internal four-tier bridge (`addMul32_{vexCore,quartz,silicon,silicon_cert}_bridge`) composing `Rv32` `ByteSemBridge` with `KrakenRefines`. |
| [`Bao1xSumArrayDatapath.lean`](../EndToEnd/Bao1xSumArrayDatapath.lean) | 1,426 | Kernel-decidable static certificates on `sumArray32Bytes ++ nopPad16` and per-instruction datapath / BTFN / `sp`-`ra` lemmas. |
| [`Bao1xEndToEndSumArray.lean`](../EndToEnd/Bao1xEndToEndSumArray.lean) | 1,688 | Internal four-tier bridge (`sumArray32_{vexCore,quartz,silicon,silicon_cert}_bridge`). |
| [`Bao1xConcreteWitnessData.lean`](../EndToEnd/Bao1xConcreteWitnessData.lean) | 1,114 | Zero-import packed `BitVec` hardware checkpoints (`addMulCpuSt_0..41`, outputs, TAPs, whole-chip SoC output, `sumArray32` step 1). |
| [`Bao1xConcreteWitness.lean`](../EndToEnd/Bao1xConcreteWitness.lean) | 1,918 | `kernel_rfl`-verified 41-cycle concrete witness (`bao1x_core_exec_addMul32_witness`) plus whole-chip and `sumArray32` entry steps. |
| [`Bao1xEndToEnd.lean`](../EndToEnd/Bao1xEndToEnd.lean) | 692 | Public auditor entrypoint exporting all `9` TCB-free theorems, `TCB_FIREWALL_OK`, and `#guard_msgs in #print axioms` guards. |

### Constant-Time Hardware Refinement (`CT-2`) & TCB-Free Silicon CT (`CT-3` / `CT-3B`)

- **`CT-2` (`KrakenRefines/Bao1xCt*.lean`, `9` modules):** refines `Kraken.RISCV.CT` (`ByteIsConstantTimeAt .rv32im .zkt`) through `VexCoreBusStep`, `11,548`-FF `QuartzChipClosedRun`, and coupled `11,548`-FF `SiliconChipClosedRun` (`Bao1xCtCoreRefines.lean`: `bao1xCore_ct_refines_kraken_zkt`, `bao1xVexCore_ct_refines_kraken_zkt`; `Bao1xCtRefinesKraken.lean`: `baochip1xQuartz_ct_refines_kraken_zkt`, `baochip1xSilicon_ct_of_cert`), plus joint-induction drivers eliminating `CoreStepGuard`/`PipeGhost`/`hNoEbreakAll` for CT-3.
- **`CT-3` (`EndToEnd/Bao1xCtEndToEnd.lean` + policies/bridges, `6` modules):** [`Bao1xCtEndToEnd.lean`](../EndToEnd/Bao1xCtEndToEnd.lean) exports `6` `<= std3` theorems (`bao1x{VexCore,Quartz,Silicon}_ct_memequal32_correct_and_ct`, `bao1xSilicon_ct_{memequal32,addMul32}_of_cert`, `bao1x_ct_endToEnd_nonvacuity_witness`) with `TCB_FIREWALL_OK` (`0` `Kraken.*` or compiler constants in public statements). [`Bao1xCtMemEqualPolicy.lean`](../EndToEnd/Bao1xCtMemEqualPolicy.lean) discharges all hardware guards unconditionally for the 408-byte `ctMemEqual32Bytes` binary.
- **`CT-3B` (`EndToEnd/Bao1xCtWitness*.lean`, `19` modules):** [`Bao1xCtConcreteWitness.lean`](../EndToEnd/Bao1xCtConcreteWitness.lean) proves equal-cycle two-secret `VexCoreBusStep` timing-trace noninterference witnesses for both `addMul32Bytes` (`41` cycles, `(6,7,0) -> 42#32` vs `(13,19,5) -> 252#32`) and `ctMemEqual32Bytes` (`242` cycles, equal -> `1#32` vs mismatched -> `0#32`).

### Unified M-Mode & `boot0` Refinement (`MMode/`)

Seven additional modules under `MMode/` extend Milestone 3 to unified M-mode `Kraken.RISCV.MmioByteSteps .rv32imacM` and the `v0.10.0` `bao1x-boot0.img` bootloader without modifying Milestone 3 modules:
- [`MMode/CoreCsrBridge.lean`](MMode/CoreCsrBridge.lean), [`MMode/CoreBoot0OpsBridge.lean`](MMode/CoreBoot0OpsBridge.lean), and [`MMode/CoreMModeRefines.lean`](MMode/CoreMModeRefines.lean): WARL-masked 9-CSR coupling, `NoActiveIrq`, live multi-cycle RV32IM M2 `CoreBusStep` refinement (`bao1xCore_mmode_trace_refines_kraken`), and standalone per-instruction unit bridges (`Zicsr`, synchronous traps, `MRET`, 16-bit RVC, 32-bit M0/M1 IO `LW`/`SW`, `cflush.d.l1`/`fence.i`, M2 `AMO_W`).
- [`MMode/Boot0QuartzInit.lean`](MMode/Boot0QuartzInit.lean), [`MMode/MmioFabricBridge.lean`](MMode/MmioFabricBridge.lean), [`MMode/SocStepView.lean`](MMode/SocStepView.lean), and [`MMode/Bao1xBoot0SiliconRefines.lean`](MMode/Bao1xBoot0SiliconRefines.lean): M0/M1 fabric unit round-trips, single-peel `qCramAxiSoc` view, coupled `Boot0QuartzTraceCoupled` silicon certificate transport, and active-clock POR + 2-cycle trampoline drain witnesses.

See [`../Boot0/README.md`](../Boot0/README.md) for the full `boot0` verification overview, assumptions, and module inventory (`50` theorems in [`scripts/headlines.d/bao1x_mmode.txt`](../../../../../../../scripts/headlines.d/bao1x_mmode.txt) and `175` in [`scripts/headlines.d/bao1x_boot0.txt`](../../../../../../../scripts/headlines.d/bao1x_boot0.txt)).

## Build & axiom status

All `26` `KrakenRefines` modules and all `33` `EndToEnd` modules (`42,869` LOC total across M4 + `CT-3` + `CT-3B`) are imported by
[`LeanQbe/T/Examples/Hub.lean`](../../../../Hub.lean), so they build with the default `LeanQbe`
library. To build only these layers:

```bash
lake build LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtRefinesKraken \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEnd \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtEndToEnd
```

Headline theorems are pinned in-file with `#guard_msgs in #print axioms` to
`[propext, Classical.choice, Quot.sound]` (`<= std3`; zero `sorry`, `native_decide`, or
`bv_decide`) and registered in the Tier-0 strict-`std3` manifests:
- [`scripts/headlines.d/riscv.txt`](../../../../../../../scripts/headlines.d/riscv.txt): `62`
  entries (`19` from `KrakenRefines` + `15` from `Kraken.RISCV` + `28` from `LeanQbe.T.Rv32`).
- [`scripts/headlines.d/bao1x.txt`](../../../../../../../scripts/headlines.d/bao1x.txt): `23`
  Milestone 3/4 & `CT-2`/`CT-3` entries (`baochip1xSilicon_kraken_of_cert`,
  `bao1x_core_exec_addMul32_witness`, `9` `Bao1xEndToEnd` theorems, `4` `CT-2` theorems in
  `Bao1xCt*`, `2` `CT-3B` witness theorems in `Bao1xCtConcreteWitness`, and `6` `CT-3` theorems in
  `Bao1xCtEndToEnd`; `339` total entries in `bao1x.txt`).

## Related

- [`../Boot0/README.md`](../Boot0/README.md): `v0.10.0` `bao1x-boot0.img` verification (`89` `Boot0/` modules + `7` `KrakenRefines/MMode/` modules), digests, assumptions, and module inventory.
- [`../../Netlist/README.md`](../../Netlist/README.md): silicon TCB and the certificate consumed by
  `baochip1xSilicon_kraken_of_cert`.
- [`../../../../../Rv32/README.md`](../../../../../Rv32/README.md): Milestone 2 RV32IM compiler whose
  `byteStep1` soundness theorems compose with these refinements, plus `CT-3A` constant-time compiler
  preservation ([`CtCompileProof.lean`](../../../../../Rv32/CtCompileProof.lean)).
- [`Kraken/RISCV/Test/README.md`](../../../../../../../Kraken/RISCV/Test/README.md) & [`Kraken/RISCV/CT.lean`](../../../../../../../Kraken/RISCV/CT.lean):
  differential tests for Kraken's RISC-V semantics, plus `CT-1` Zkt/Bao1x constant-time profiles
  (`CtProfile.zkt_refines_bao1x`, `0` `import all` under `Kraken/RISCV/`, `[J1-b]` scanned).
- [Bao1x verification architecture](../../BAOCHIP_VERIFICATION_ARCHITECTURE.md).
