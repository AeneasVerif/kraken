# `LeanQbe/T/Examples/Quartz/Bao1x/Verify/KrakenRefines` & `EndToEnd`: Bao1x `Kraken.RISCV` Refinement (M3), End-to-End Execution (M4), Constant-Time (`CT-2`/`CT-3`), and M-Mode (`MMode/`)

**Milestone 3 (`KrakenRefines/`)** proves that the Quartz model of the Baochip-1x `VexRiscvAxi4`
core (`4,625` FF), the whole chip (`11,548` FF `qBaochip1xSiliconWrap`), and any silicon netlist
satisfying `Baochip1xSiliconCorrectness` refine Kraken's RV32IM byte-fetching semantics
(`Kraken.RISCV.byteStep1 .rv32im img baseAddr`, `Kraken/RISCV/ByteSem.lean`): every
`Kraken.Eventually` postcondition proved for a program image transfers to the hardware
architectural state when execution reaches the return address.

**Milestone 4 (`../EndToEnd/`)** composes Milestone 3 with the Milestone 2 RV32IM compiler
([`LeanQbe/T/Rv32/`](../../../../../Rv32/README.md)) to prove execution of LeanQbe-compiled RV32IM
machine code (`addMul32Bytes`, `sumArray32Bytes`) across `qVexRiscvCore`, `qBaochip1xSiliconWrap`,
and any coupled `11,548`-FF silicon step function — with `Kraken.RISCV` and the RV32 compiler
eliminated from the public theorem statements (`TCB_FIREWALL_OK`).

**Constant-Time Refinement (`CT-2`, `CT-3`, `CT-3B`)** extends M3 and M4 to prove timing-trace
refinement (`Kraken.RISCV.CT` `.zkt`) and equal-cycle noninterference for `ctMemEqual32Bytes` and
`addMul32Bytes` across the same hardware tiers.

**Unified M-Mode (`MMode/`)** extends the refinement interface toward `Kraken.RISCV.MmioByteSteps
.rv32imacM` for the `v0.10.0` `bao1x-boot0.img` verification effort (see
[`../Boot0/README.md`](../Boot0/README.md)).

All modules in `KrakenRefines/` (`26` direct `.lean` files, `39,761` LOC; `7` `MMode/` `.lean`
files, `14,676` LOC; `33` files / `54,437` LOC total) and `EndToEnd/` (`33` `.lean` files,
`30,061` LOC) are pure Tier-0 Lean (`<= std3`, zero `sorry`, zero `native_decide`, zero
`bv_decide`).

---

## Connection Theorems (Milestone 3)

| Theorem | File | Statement (informal) |
| :--- | :--- | :--- |
| `bao1xCore_sound_of_kraken_eventually` (2A) | [`CoreRefinesKraken.lean`](CoreRefinesKraken.lean) | `Core.stepCpuAclk` traces (`CoreBusStep`) satisfy any `Kraken.Eventually (byteStep1 .rv32im ...)` postcondition at `ra`. |
| `bao1xVexCore_sound_of_kraken_eventually` (2A) | [`CoreRefinesKraken.lean`](CoreRefinesKraken.lean) | Same, for the 3-clock-domain `4,625`-FF `Core.qVexRiscvCore` (`VexCoreBusStep`). |
| `baochip1xQuartz_sound_of_kraken_eventually` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Whole-chip closed run of `qBaochip1xSiliconWrap ⊗ ChipRams18 ⊗ Bao1xBusEnvState`. |
| `baochip1xSilicon_sound_of_kraken_eventually` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Any silicon step function given `BijectiveRMap` and `SiliconStepEquiv` (`SiliconChipClosedRun`). |
| `baochip1xSilicon_kraken_of_cert` (2B) | [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) | Corollary taking both hypotheses from a `Baochip1xSiliconCorrectness` certificate (`Verify/Baochip1xCorrectnessSpec.lean`). |

---

## Modules

### Milestone 3 Base Modules (`17` files in `KrakenRefines/`)

Five modules import `Kraken.*` directly (marked K) and twelve are Kraken-free.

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
| [`FabricM2.lean`](FabricM2.lean) | 6-cycle M2 read / 7-cycle M2 write crossbar round-trips (`qAxiCrossbar_m2_{read,write}_single_roundtrip`) and core + M2 step extraction. |
| [`ChipTraceSpec.lean`](ChipTraceSpec.lean) | Whole-chip-to-core extraction (`quartzChipClosedRun_extract_vexStep`) and `quartzChipClosedRun_to_vexCoreBusStep`. |
| [`Baochip1xRefinesKraken.lean`](Baochip1xRefinesKraken.lean) (K) | Connection Theorem 2B (whole chip and silicon). |

### Constant-Time Hardware Refinement (`CT-2`: `9` files in `KrakenRefines/`)

Nine additional modules (`Bao1xCt{HwObsBase,HwObs,CoreRefinesBase,CoreLockstepNS,CoreRefines,ChipLockstep,ChipStep2k,SocLockstep,RefinesKraken}.lean`)
refine `Kraken.RISCV.CT` (`ByteIsConstantTimeAt .rv32im .zkt`) through `VexCoreBusStep`,
`11,548`-FF `QuartzChipClosedRun`, and coupled `11,548`-FF `SiliconChipClosedRun`
(`Bao1xCtCoreRefines.lean`: `bao1xCore_ct_refines_kraken_zkt`, `bao1xVexCore_ct_refines_kraken_zkt`;
`Bao1xCtRefinesKraken.lean`: `baochip1xQuartz_ct_refines_kraken_zkt`,
`baochip1xSilicon_ct_of_cert`), plus joint-induction drivers eliminating
`CoreStepGuard`/`PipeGhost`/`hNoEbreakAll` for `CT-3`.

### Milestone 4 & `CT-3` / `CT-3B` (`33` files in `../EndToEnd/`, `30,061` LOC)

[`Bao1xEndToEnd.lean`](../EndToEnd/Bao1xEndToEnd.lean) exports `9` `<= std3` theorems whose
public types mention only concrete machine-code byte arrays (`addMul32Bytes`, `sumArray32Bytes`,
`rv32NopPad16`), Bao1x RTL / `11,548`-FF silicon netlist definitions (`qVexRiscvCore`,
`qBaochip1xSiliconWrap`, `Baochip1xSiliconCorrectness`, `SiliconStepEquiv`), bus/SRAM trace
predicates, and pure Lean arithmetic (`a * b + c`, `xs.foldl (· + ·) 0#32`). A compile-time
`run_meta` transitive-closure check (`TCB_FIREWALL_OK`) verifies that no `Kraken.*`, IR, compiler,
`CoreStepGuard`, `PipeGhost`, or `hNoEbreak` constants appear in the exported theorem statements.

| Theorem (`Bao1xEndToEnd.lean`) | Hardware tier & guarantee |
| :--- | :--- |
| `bao1xVexCore_runs_{addMul32,sumArray32}_correct` | 3-clock-domain `4,625`-FF `qVexRiscvCore` (`VexCoreBusStep`) + `16` cache SRAMs + M2 bus: returns `a * b + c` / `xs.foldl (· + ·) 0#32` in `a0`, preserves `sp`, `x0 = 0`, `s0..s11`, `DebugAclkIdle`, `codeMem` (and input array `xs`). |
| `bao1xQuartz_runs_{addMul32,sumArray32}_correct` | 5-clock-domain `11,548`-FF whole-chip Quartz RTL `qBaochip1xSiliconWrap` (`QuartzChipClosedRun`) + `18` SRAMs + `debugResetSync = (0, 0)`. |
| `bao1xSilicon_runs_{addMul32,sumArray32}_correct` | Coupled `11,548`-FF gate-level netlist (`SiliconChipClosedRun` via `BijectiveRMap` + `SiliconStepEquiv`). |
| `bao1xSilicon_runs_{addMul32,sumArray32}_of_cert` | Corollaries consuming a `Baochip1xSiliconCorrectness` certificate directly. |
| `bao1x_endToEnd_nonvacuity_witness` | Concrete `kernel_rfl`-checked 41-cycle execution of `addMul32(6, 7, 0) = 42` on `qVexRiscvCore` + `16` SRAMs + M2 bus, plus a `11,548`-FF `qBaochip1xSiliconWrap` cycle-1 step and a `sumArray32([42#32])` entry step. |

M4 base modules (`8` files, `10,875` LOC):

| Module | LOC | Role |
| :--- | ---: | :--- |
| [`Bao1xFetchLockstep.lean`](../EndToEnd/Bao1xFetchLockstep.lean) | `1,605` | Kraken-free `FetchStageViewAt`, `FetchPcLockstepInv`, and `SpecDecodeBoundInv` proving fetch-stage lockstep and speculative BTFN decode bounds. |
| [`Bao1xEndToEndCore.lean`](../EndToEnd/Bao1xEndToEndCore.lean) | `1,264` | Internal joint-induction drivers (`bao1x{Core,VexCore,Quartz,Silicon}_joint_sound`) eliminating `CoreStepGuard`, `PipeGhost`, and `hNoEbreakAll`. |
| [`Bao1xEndToEndAddMul.lean`](../EndToEnd/Bao1xEndToEndAddMul.lean) | `1,618` | Internal four-tier bridge (`addMul32_{vexCore,quartz,silicon,silicon_cert}_bridge`) composing `Rv32` `ByteSemBridge` with `KrakenRefines`. |
| [`Bao1xSumArrayDatapath.lean`](../EndToEnd/Bao1xSumArrayDatapath.lean) | `1,525` | Kernel-decidable static certificates on `sumArray32Bytes ++ nopPad16` and per-instruction datapath / BTFN / `sp`-`ra` lemmas. |
| [`Bao1xEndToEndSumArray.lean`](../EndToEnd/Bao1xEndToEndSumArray.lean) | `1,382` | Internal four-tier bridge (`sumArray32_{vexCore,quartz,silicon,silicon_cert}_bridge`). |
| [`Bao1xConcreteWitnessData.lean`](../EndToEnd/Bao1xConcreteWitnessData.lean) | `1,106` | Zero-import packed `BitVec` hardware checkpoints (`addMulCpuSt_0..41`, outputs, TAPs, whole-chip SoC output, `sumArray32` step 1). |
| [`Bao1xConcreteWitness.lean`](../EndToEnd/Bao1xConcreteWitness.lean) | `1,679` | `kernel_rfl`-verified 41-cycle concrete witness (`bao1x_core_exec_addMul32_witness`) plus whole-chip and `sumArray32` entry steps. |
| [`Bao1xEndToEnd.lean`](../EndToEnd/Bao1xEndToEnd.lean) | `696` | Public entrypoint exporting all `9` `<= std3` theorems (eliminating `Kraken.RISCV` and the RV32 compiler from exported statements), `TCB_FIREWALL_OK`, and `#guard_msgs in #print axioms` guards. |

`CT-3` and `CT-3B` modules (`25` files in `../EndToEnd/`, `19,186` LOC):
- **`CT-3` (`6` modules, `6,388` LOC):** [`Bao1xCtEndToEnd.lean`](../EndToEnd/Bao1xCtEndToEnd.lean) exports `6`
  `<= std3` theorems (`bao1x{VexCore,Quartz,Silicon}_ct_memequal32_correct_and_ct`,
  `bao1xSilicon_ct_{memequal32,addMul32}_of_cert`, `bao1x_ct_endToEnd_nonvacuity_witness`) with
  `TCB_FIREWALL_OK`. [`Bao1xCtMemEqualPolicy.lean`](../EndToEnd/Bao1xCtMemEqualPolicy.lean)
  discharges hardware guards for the 408-byte `ctMemEqual32Bytes` binary.
- **`CT-3B` (`19` modules, `12,798` LOC):** [`Bao1xCtConcreteWitness.lean`](../EndToEnd/Bao1xCtConcreteWitness.lean)
  proves equal-cycle two-secret `VexCoreBusStep` timing-trace noninterference witnesses for
  `addMul32Bytes` (`41` cycles, `(6,7,0) -> 42#32` vs `(13,19,5) -> 252#32`) and
  `ctMemEqual32Bytes` (`242` cycles, equal -> `1#32` vs mismatched -> `0#32`).

### Unified M-Mode & `boot0` Refinement (`MMode/`, `7` files, `14,676` LOC)

Seven modules under `MMode/` extend the refinement stack toward `Kraken.RISCV.MmioByteSteps
.rv32imacM` and the `v0.10.0` `bao1x-boot0.img` bootloader without modifying M3 modules:
- [`MMode/CoreCsrBridge.lean`](MMode/CoreCsrBridge.lean),
  [`MMode/CoreBoot0OpsBridge.lean`](MMode/CoreBoot0OpsBridge.lean), and
  [`MMode/CoreMModeRefines.lean`](MMode/CoreMModeRefines.lean): WARL-masked 9-CSR coupling,
  `NoActiveIrq`, live multi-cycle RV32IM M2 `CoreBusStep` refinement
  (`bao1xCore_mmode_trace_refines_kraken`), and standalone per-instruction unit bridges (`Zicsr`,
  synchronous traps, `MRET`, 16-bit RVC, 32-bit M0/M1 IO `LW`/`SW`, `cflush.d.l1`/`fence.i`, M2
  `AMO_W`).
- [`MMode/Boot0QuartzInit.lean`](MMode/Boot0QuartzInit.lean),
  [`MMode/MmioFabricBridge.lean`](MMode/MmioFabricBridge.lean),
  [`MMode/SocStepView.lean`](MMode/SocStepView.lean), and
  [`MMode/Bao1xBoot0SiliconRefines.lean`](MMode/Bao1xBoot0SiliconRefines.lean): M0/M1 fabric unit
  round-trips, single-peel `qCramAxiSoc` view, coupled `Boot0QuartzTraceCoupled` silicon
  certificate transport, and active-clock POR + 2-cycle trampoline drain witnesses.

See [`../Boot0/README.md`](../Boot0/README.md) for the full `boot0` verification overview,
hypotheses, and module inventory (`50` theorems in
[`scripts/headlines.d/bao1x_mmode.txt`](../../../../../../../scripts/headlines.d/bao1x_mmode.txt)
and `175` in [`scripts/headlines.d/bao1x_boot0.txt`](../../../../../../../scripts/headlines.d/bao1x_boot0.txt)).

---

## Assumptions, Scope, and Limitations

1. **Operating mode and memory aperture (M3, M4, `CT-2`, `CT-3`):**
   - Multi-cycle pipeline refinement (`CoreRefinesKraken`, `Baochip1xRefinesKraken`, `Bao1xCt*`)
     assumes bare M-mode (`satp = 0`, no Sv32 translation), quiet external IRQs, `DebugIdle` /
     `DebugAclkIdle` (no active JTAG halt or debug injection), and instruction/data traffic on the
     M2 AXI4 memory aperture (`0x6000_0000..0x7FFF_FFFF`).
   - M3 connection theorems take explicit pipeline/guard hypotheses (`CoreStepGuard`, `PipeGhost`,
     `hNoEbreakAll`); M4 (`Bao1xEndToEnd`) and `CT-3` (`Bao1xCtEndToEnd`) discharge those guards
     via joint induction specifically for the concrete `addMul32Bytes`, `sumArray32Bytes`, and
     `ctMemEqual32Bytes` binaries, not for arbitrary user programs.
2. **Constant-time observation model (`CT-2` / `CT-3`):**
   - `Bao1xCt*` proves equal-cycle architectural and bus/cache timing-trace noninterference against
     `Kraken.RISCV.CT` (`.zkt` / Bao1x profile) under deterministic bus/SRAM timing and idle debug.
   - It does not model physical power, electromagnetic, or microarchitectural analog side channels.
3. **M-mode `boot0` scope (`MMode/`):**
   - Live multi-cycle `CoreBusStep` refinement in `CoreMModeRefines` covers RV32IM M2 cycles with
     live CSR coupling; `Zicsr`, synchronous M-mode traps (`csrsAgree32ExceptMtval`), `MRET`
     (`MPP = 3`), 16-bit RVC, and M0/M1 MMIO `LW`/`SW` are proved as standalone per-instruction
     unit bridges rather than composed across the multi-cycle pipeline. See
     [`../Boot0/README.md`](../Boot0/README.md#assumptions-scope-and-limitations).
4. **Silicon certificate and caveats:**
   - The `*_of_cert` theorems are parametric over a `Baochip1xSiliconCorrectness` certificate;
     instantiating them on real public
     [`vex-labeled-redacted-clean.v`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v)
     (`9,602,800` bytes, SHA-256 `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`)
     silicon bytes requires building the opt-in
     Tier-1 target `Bao1xLiveWholeChip` (see [`../../Netlist/README.md`](../../Netlist/README.md))
     and inherits the `18`-SRAM behavioral model (`ChipRams18`), `SiliconFunctionalPins` ties, and
     [`../AuditCaveats.lean`](../AuditCaveats.lean).

---

## Build & Axiom Status

All `33` `KrakenRefines` modules (including `7` in `MMode/`) and all `33` `EndToEnd` modules are
imported by [`LeanQbe/T/Examples/Hub.lean`](../../../../Hub.lean), so they build with the default
`LeanQbe` library. To build only these layers:

```bash
lake build LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Baochip1xRefinesKraken \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xCtRefinesKraken \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xEndToEnd \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd.Bao1xCtEndToEnd
```

Headline theorems are checked in-file with `#guard_msgs in #print axioms` to depend only on
`[propext, Classical.choice, Quot.sound]` (`<= std3`) and are registered in:
- [`scripts/headlines.d/riscv.txt`](../../../../../../../scripts/headlines.d/riscv.txt): `62`
  entries (`19` from `KrakenRefines` + `14` from `Kraken.*` + `29` from `LeanQbe.T.Rv32.*`).
- [`scripts/headlines.d/bao1x.txt`](../../../../../../../scripts/headlines.d/bao1x.txt): `23`
  Milestone 3/4 & `CT-2`/`CT-3`/`CT-3B` entries (`baochip1xSilicon_kraken_of_cert`,
  `bao1x_core_exec_addMul32_witness`, `9` `Bao1xEndToEnd` theorems, `4` `CT-2` theorems in
  `Bao1xCt*`, `2` `CT-3B` witness theorems in `Bao1xCtConcreteWitness`, and `6` `CT-3` theorems in
  `Bao1xCtEndToEnd`; `333` total entries in `bao1x.txt`).
- [`scripts/headlines.d/bao1x_mmode.txt`](../../../../../../../scripts/headlines.d/bao1x_mmode.txt):
  `50` entries (`MMode/*`).

## Related

- [`../../README.md`](../../README.md): Baochip-1x top-level verification index.
- [`../../Arch/VexRiscv/README.md`](../../Arch/VexRiscv/README.md): Quartz `VexRiscvAxi4` core model.
- [`../Boot0/README.md`](../Boot0/README.md): `v0.10.0` `bao1x-boot0.img` verification (`89`
  `Boot0/` modules + `7` `KrakenRefines/MMode/` modules).
- [`../../Netlist/README.md`](../../Netlist/README.md): silicon TCB and `Baochip1xSiliconCorrectness`
  certificate construction.
- [`../../../../../Rv32/README.md`](../../../../../Rv32/README.md): Milestone 2 RV32IM compiler and
  `CT-3A` constant-time compiler preservation ([`CtCompileProof.lean`](../../../../../Rv32/CtCompileProof.lean)).
- [`Kraken/RISCV/Test/README.md`](../../../../../../../Kraken/RISCV/Test/README.md) &
  [`Kraken/RISCV/CT.lean`](../../../../../../../Kraken/RISCV/CT.lean): differential tests for
  Kraken's RISC-V semantics and `CT-1` Zkt/Bao1x constant-time profiles.
- [`../../BAOCHIP_VERIFICATION_ARCHITECTURE.md`](../../BAOCHIP_VERIFICATION_ARCHITECTURE.md).
