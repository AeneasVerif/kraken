# Baochip-1x 5-Core End-to-End Verification (`LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore`)

This directory contains the Lean 4 Tier-0 (`<= std3`) formal models and proofs for a 5-core
Baochip-1x verification case study coupling the main `VexRiscv` processor (`cram_axi`, `11,548`
physical flip-flops) with all four `PicoRV32`-derived cores of the BIO coprocessor (`bio_bdma`,
`11,849` physical flip-flops; `23,397` flip-flops combined across both certified silicon netlists),
together with open-source BIO-simulation bus verification in [`OssBus/`](OssBus/).

Across the directory there are `24` Tier-0 `.lean` files (`38,659` LOC, `161` registered `<= std3`
headlines):
- `13` core `FiveCore/` modules (`21,481` LOC, `75` registered `<= std3` headlines in
  [`scripts/headlines.d/bao1x_fivecore.txt`](../../../../../../../scripts/headlines.d/bao1x_fivecore.txt),
  verified by `audit_axioms --strict-std3`, plus `5` additional `<= std3` theorems checked by
  in-file `#guard_msgs` axiom guards).
- `11` `OssBus/` modules (`17,178` LOC, `86` registered `<= std3` headlines in
  [`scripts/headlines.d/bao1x_ossbus.txt`](../../../../../../../scripts/headlines.d/bao1x_ossbus.txt)),
  paired with Tier-1 Yosys `0.65` gate-level netlist equivalence drivers in
  [`tier1/Bao1xOssBusNetlist/`](../../../../../../../tier1/Bao1xOssBusNetlist/README.md) (`21`
  `.lean` files, `6,375` LOC + `581`-LOC `synth_oss_bus.sh`; `11/11` synthesized netlists covering
  `16,193` verified flip-flops and `8/8` structurally linked mutants verified live via `5` x86-64
  JIT images, `70` pinned `_native_obs`).

All Tier-0 theorems depend only on Lean's standard three axioms
`[propext, Classical.choice, Quot.sound]`, with no `sorry`, `native_decide`, `bv_decide`, or
`unsafe` declarations. Explicit hypotheses, modeling assumptions (`A1`–`A6`), open-source RTL
quirks (`M1`–`M9`), and unproved boundaries are documented in
[Section 3](#3-conservative-amba-bus-model-and-assumption-ledger-a1a6),
[Section 4](#4-open-source-bio-simulation-bus-verification-ossbus-and-tier1bao1xossbusnetlist), and
[Section 5](#5-what-is-proved-vs-not-proved-and-explicit-boundaries).

---

## 1. End-to-End 5-Core Scenario

The demo traces a single coupled execution from power-on reset on `VexRiscv` through `v0.10.0`
`bao1x-boot0.img`, a verified RV32IM Stage-1 image (`vexStage1Bytes`, carrying a `768`-byte Bao1x
`SignatureInFlash` header and entry trampoline), a conservative asynchronous AMBA bus model
(`AmbaBusStep`), and a four-core cooperative BIO pipeline computing a 32-bit arithmetic transform
back to Main SRAM:

```text
POR -> pc = 0x6000_0000 (v0.10.0 bao1x-boot0.img, 93,296 B)
  -> EarlyInitComplete (0x6000_0000 .. 0x6000_44b4: _start with 2 MiB SRAM wipe,
     DUART, mtvec, RRC, Coreuser::set @ 0x6000_2c18, 350 MHz clock, IRQ/sensors,
     Timer0, COMBOHASH init_hash, mesh)
  -> RustEntryBootRun (validate_image Ed25519 + SHA-512; dev-key SecretsWipedStrongSpec)
  -> jump_to(0x6002_0000) (PC_JUMP_TO_ENTRY = 0x6000_6a54, 8 steps -> BOOT1_START)
  -> vexStage1Bytes @ 0x6002_0000 (1,056 B = 264 words):
     - 768 B SignatureInFlash header (0x6002_0000..0x6002_02ff):
       word 0 = jal x0, +0x300 (0x3000_006f) -> VEX_STAGE1_CODE_PC = 0x6002_0300
     - 47 RV32IM instructions (0x6002_0300..0x6002_03bb) + 25-word .rodata (0x6002_03bc..0x6002_041f):
       1. SW SFR_CTRL, 0; poll (SFR_EVENT_STATUS & 3) == 0   (sync unreset pclkSnap)
       2. load_verify over all 25 BIO IMEM words via AmbaBusStep double-read protocol
       3. SW SFR_CTRL, 0x0FF (en = 0xF, restart = 0xF); poll event[1] (Core 0 READY)
       4. Load seed x from M2 RRAM[0x6002_0500] -> SW SFR_TXF0
  -> 4 BIO PicoRV32 cores over shared FIFOs x16..x19 (25 instruction words total):
     Core 0 (7 words): set event[1], pop x16, y0 = 3*x + 1,       push x17, park
     Core 1 (4 words):               pop x17, y1 = y0 ^^^ 0x4A,   push x18, park
     Core 2 (6 words):               pop x18, y2 = 5*y1 + 7,      push x19, park
     Core 3 (8 words):               pop x19, cid = x31[31:30]=3,
                                     y3 = y2 + 3, push x16, set event[0] & gpio[0], park
  -> Vex Stage-1 polls event[0] (DONE), reads a0 = LW SFR_RXF0,
     stores a0 -> Main SRAM[0x6101_0004], parks at VEX_DONE_PC (0x6002_0384)
```

Mathematical specification (`FiveCoreSpec.lean`):

```text
fiveCoreSpec x = (((3 * x + 1) ^^^ 0x4A) * 5 + 7) + 3    (mod 2^32)
fiveCoreSpec 10#32 = 435#32                               (fiveCoreSpec_10)
```

Key architectural details checked by kernel proofs:
- **Memory layout and `_start` SRAM-wipe survival (`FiveCoreMemLayout`, `fiveCoreMailbox_valid`, `nonSramEq_preserves_fiveCore_and_owc`):**
  `bao1x-boot0.img` occupies `[0x6000_0000, 0x6001_6c70)`, `vexStage1Bytes` (`1,056` B = `264`
  words) occupies `[0x6002_0000, 0x6002_0420)` strictly inside `[BOOT1_START, LOADER_START)`, and
  the input seed `FIVE_CORE_SEED_ADDR = 0x6002_0500` sits in M2 RRAM outside
  `[SRAM_BASE, SRAM_TOP)` so it survives `_start`'s 2 MiB SRAM-zeroing loop (`NonSramEq`). The
  writable output mailbox (`FIVE_CORE_RESULT_BASE = 0x6101_0000`,
  `FIVE_CORE_RESULT_ADDR = 0x6101_0004`) sits in Main SRAM disjoint from `boot0`'s `.data`
  `[0x6100_0000, 0x6100_5000)` and stack `[0x611f_0000, 0x6120_0000)`.
- **Bao1x `SignatureInFlash` header and real `boot0` gate execution (`vexStage1_sigHeader_valid`, `fiveCore_boot0_header_and_gates_sound`, `fiveCore_from_boot0_entry_nonvacuous`):**
  `vexStage1Bytes` begins at `BOOT1_START = 0x6002_0000` with a `768`-byte `SignatureInFlash`
  header (`0x3000_006f` trampoline `jal x0, +0x300`, `BAOCHIP_SIG_VER = 0x0000_0100`,
  `MAGIC_WORD0` / `MAGIC_WORD1`, `signedLen = 924`, `functionCode = 2` [`Boot1`],
  `antiRollback = 1`, `aadLen = 0`). With the 4 KiB zeroed OWC bank
  `[ONEWAY_START, ONEWAY2_START)` mapped, `fiveCore_boot0_header_and_gates_sound` and
  `fiveCore_from_boot0_entry_nonvacuous` constructively execute all `8` `v0.10.0` `validate_image`
  and `rust_entry` machine-code gates (`sigMagic`, `version`, `funcCode_loop`, 138-step
  `revocation_check_exact`, `aadLenMax`, `jumpTable_safe`, `bootOrder_select`,
  `skipDisable_and_jumpTo`) directly on post-`_start` memory `stCu.mach.data.dmem`.
- **BIO firmware properties (`bioProgs_assemble_exact`, `bioProgs_errata_free`):**
  All `25` instruction words across the four BIO programs (`7 + 4 + 6 + 8`) match
  `bioAssembleWords` bit-for-bit and pass Tier-2 `checkBioWords`, Tier-1 `checkBioRefinableWords`,
  and `isBioNoQuantaAndNoExt` (zero E1–E16 errata, zero `x20` quanta reads, zero external BDMA
  loads/stores). Core 3 extracts `core_id = 3` from `x31[31:30]` using two `srli 15` shifts rather
  than a single `srli 30` to avoid BIO erratum E2 on `shamt = 20` and stay within standard RV32E
  shift bounds.
- **Four-core necessity (`fiveCore_bioSystem_requires_all_4_cores`):**
  Disabling any single BIO core `j : CoreId` keeps `event[0] = 0` and `gpio.out[0] = 0` across all
  `IsEnvBioEvent` traces.
- **Concrete adversarial witness (`10 -> 435`):**
  `fiveCore_boot0_handoff_witness_10`, `fiveCore_demo_nonvacuous`, and
  `fiveCore_from_boot0_entry_nonvacuous` instantiate `x = 10#32` starting from non-zero dirty
  power-on state (`0xDEAD_BEEF` in all 4 IMEMs, `0xCAFE_BABE` in `imemLatch`, and `0xFFFF_FFFF` /
  `0xFFFF` / `0xBAD0_0BAD` in `pclkSnap`), reaching `a0 = SRAM[0x6101_0004] = 435#32`.

---

## 2. Module Inventory

### Core `FiveCore/` Modules (`13` files, `21,481` LOC, `75` headlines in `bao1x_fivecore.txt`)

| Module | LOC | Headlines | Role |
| :--- | ---: | ---: | :--- |
| [`AmbaBus.lean`](AmbaBus.lean) | `1,103` | `6` | Explicit `Bao1xBusAssumptions` (`A1`–`A6`), exact taped-out M0 BIO address map (`0x5012_4000..0x5012_CFFF`, `bioM0Addr_in_m0`), `AmbaBusState`, per-address FIFO `CanCommit`, total pure-safety `AmbaBusStep`, separated `BusFair`, and double-read IMEM soundness (`imem_double_read_exact`, `imem_load_verify_sound`). |
| [`FiveCoreSpec.lean`](FiveCoreSpec.lean) | `1,002` | `8` | Pure `fiveCoreSpec` (`fiveCoreSpec_10`), RRAM seed (`0x6002_0500`) + Main SRAM result (`0x6101_0004`) mailbox layout, all `4` BIO programs (`25` words, `bioProgs_assemble_exact`, `bioProgs_errata_free`), `1,056`-byte `vexStage1Bytes` (`768`-byte `SignatureInFlash` header + `jal x0, +0x300` + `47` RV32IM instructions + `25`-word `.rodata`, `vexStage1_sigHeader_valid`, `vexStage1Code_assemble_exact`, `vexStage1Code_decode_exact`, `vexStage1_partition_and_rodata_exact`), coupled `FiveCoreState` / `FiveCoreStep` / `FiveCoreSteps`, and `fiveCoreSteps_of_boot0Steps`. |
| [`FiveCoreBioCoreProofs.lean`](FiveCoreBioCoreProofs.lean) | `1,444` | `7` | Per-core symbolic execution of `bioProg0Words..bioProg3Words` on `BioIsa.Step.stepCore` (`bioProg0_ready_step`, `bioProg0..3_compute_steps`) and `KrakenBridge` arithmetic kernel lifts for Cores 0 and 2 (`bioProg0_mul_kernel_via_kraken`, `bioProg2_mul_kernel_via_kraken`). |
| [`FiveCoreBioIsaProof.lean`](FiveCoreBioIsaProof.lean) | `2,068` | `8` | Arbitrary-interleaving 4-core `BioSystem` invariant (`FiveCoreBioInv`), race-freedom (`fiveCoreBioInv_race_free`), pre-seed/post-seed safety (`fiveCoreBioInv_done_implies_result`), constructive multi-core reachability (`fiveCore_bioSystem_reaches_ready_and_done`), and 4-core necessity (`fiveCore_bioSystem_requires_all_4_cores`). |
| [`FiveCoreVexStage1Step.lean`](FiveCoreVexStage1Step.lean) | `2,339` | `4` | Abstract `BioPipelineContract` and `BioProgressWitness`, universal single-instruction fetch/decode across the `0x6002_0000` trampoline (`vexStage1_fetchDecode_trampoline`) and all `47` Stage-1 instructions (`vexStage1_fetchDecode_at`), and `load_verify` subroutine safety and reachability (`vexStage1_load_verify_safety`, `load_verify_loop_reaches`). |
| [`FiveCoreVexStage1Proof.lean`](FiveCoreVexStage1Proof.lean) | `2,121` | `4` | Full `vexStage1Bytes` safety (`fiveCore_vexStage1_safety`, `fiveCore_vexStage1_done_correct`), constructive reachability (`fiveCore_vexStage1_reaches_done`), and `29`-address M0 fabric and `qCramAxiSoc` `p_axi_*` pin bridges (`fiveCore_vexStage1_m0_fabric_bridge`, `fiveCore_vexStage1_m0_pins_bridge`). |
| [`FiveCoreBioImemLoadHw.lean`](FiveCoreBioImemLoadHw.lean) | `1,743` | `8` | `100`-cycle closed-loop IMEM loading of all `25` words on `11,849`-FF `qBioBdma ⊗ BioRams4` from arbitrary power-on SRAM (`qBioBdma_closedLoop_loads_all_4_fiveCore_programs`), cycle-`105` APB readback on `apbx_imem[3]` (`qBioBdma_closedLoop_readback_last_word`), and `Bioram1kx32State -> Imem` bridge. |
| [`FiveCoreBioSliceLift.lean`](FiveCoreBioSliceLift.lean) | `1,888` | `0` | Supporting `1,426`-FF `CoreSlice` bridge (`CoreSliceLocalOrIdleOk`, `CoreSliceStreamOk`, periodic-orbit lift, and `fiveCore_deadbeef_all5_coreSliceStreamOk`) imported by `FiveCoreBioHardwareBridge`. |
| [`FiveCoreBioHardwareBridge.lean`](FiveCoreBioHardwareBridge.lean) | `2,303` | `6` | Chains `100`-cycle `11,849`-FF closed-loop IMEM loading into all `4` `1,202`-FF `qPicoRv32` hardware cores (`qPicoRv32_exec_fiveCore_core0..3`, `fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline`, including `133`-FF `PicoFastMul` and `REGISTER_RAM` wait states) and `1,426`-FF `CoreSlice` pipeline (`fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline`), plus `fiveCore_bioHw_nonvacuous`. |
| [`FiveCoreBoot0Handoff.lean`](FiveCoreBoot0Handoff.lean) | `1,953` | `14` | Closes `BioPipelineContract` / `BioProgressWitness`, defines unified M2 `fiveCoreConcreteDmem` (including the zeroed 4 KiB OWC bank and RRAM seed), proves `NonSramEq` survival (`nonSramEq_preserves_fiveCore_and_owc`), `8`-step `v0.10.0` `boot0::jump_to` (`bao1xBoot0_jumpTo_exec_exact`), direct `Boot0Steps` execution of all `8` `validate_image` and `rust_entry` gates (`fiveCore_boot0_header_and_gates_sound`), end-to-end composition (`fiveCore_boot0_handoff_safety`, `fiveCore_rustEntry_to_fiveCore_safety`, `fiveCore_boot0_jumpTo_all5Cores_endToEnd`), and `fiveCore_boot0_handoff_witness_10`. |
| [`FiveCoreSiliconBridge.lean`](FiveCoreSiliconBridge.lean) | `718` | `3` | `23,397`-FF (`11,548 + 11,849`) dual-silicon transfer seam parameterized over `Baochip1xSiliconCorrectness` and `BioSiliconStepEquiv` + `BijectiveRMap` (`fiveCore_bioSilicon_loads_all_4_programs`, `fiveCore_bioSilicon_imemLoad_and_all4_cores`, `fiveCore_dual_silicon_transfer`, and reflexive `fiveCore_dual_silicon_self_nonvacuous`). |
| [`FiveCoreFromBoot0Entry.lean`](FiveCoreFromBoot0Entry.lean) | `2,487` | `6` | Unifies the entire boot-to-readback chain from `st0.mach.pc = pc64 0x6000_0000`: `Boot0NoBioMmio`, `boot0Peripherals_disjoint_bioM0` (`18` `boot0` M0/M1 peripherals including `HW_IFRAM0_MEM`, `HW_IOX_BASE`, `HW_AORAM_MEM`), `Boot0FromEntryToBoot1Run`, `fiveCore_from_boot0_entry_endToEnd`, `fiveCore_from_boot0_entry_dual_silicon`, constructive `0x6000_0000 -> 0x6000_2c18` (`Coreuser::set`, `1,314` steps) `fiveCore_boot0_entry_to_coreUser_nonBio` preserving `NonSramEq`, and `fiveCore_from_boot0_entry_nonvacuous` executing all `8` `validate_image` / `rust_entry` gates on post-`_start` memory. |
| [`FiveCoreSummary.lean`](FiveCoreSummary.lean) | `312` | `1` | Single-import public auditor entrypoint re-exporting `FiveCore` modules (`FiveCoreBioSliceLift` transitively via `FiveCoreBioHardwareBridge`), proving `fiveCore_bus_and_firmware_certified` and zero-hypothesis `fiveCore_demo_nonvacuous`. |

*Note on `audit_axioms --strict-std3` vs. in-file `#guard_msgs`:* All `75` theorems in
[`scripts/headlines.d/bao1x_fivecore.txt`](../../../../../../../scripts/headlines.d/bao1x_fivecore.txt)
pass `audit_axioms --strict-std3` (`visited=21520, bad=0, 0 unsafe, <= std3`). Five additional
top-level theorems referencing upstream `Baochip1x` `@[csimp]` step functions
(`fiveCore_dual_silicon_transfer`, `fiveCore_dual_silicon_self_nonvacuous`,
`fiveCore_from_boot0_entry_dual_silicon`, `fiveCore_from_boot0_entry_nonvacuous`, and
`fiveCore_demo_nonvacuous`) are checked strictly `[propext, Classical.choice, Quot.sound]` via
in-file `#guard_msgs (whitespace := lax) in #print axioms` guards in `FiveCoreSiliconBridge.lean`,
`FiveCoreFromBoot0Entry.lean`, and `FiveCoreSummary.lean`.

### `OssBus/` Modules (`11` files, `17,178` LOC, `86` headlines in `bao1x_ossbus.txt`)

| Module | LOC | Headlines | Role |
| :--- | ---: | ---: | :--- |
| [`OssBus/Artifacts.lean`](OssBus/Artifacts.lean) | `378` | `6` | `6` upstream public repository/submodule commit pins (`allOssRepoPins`), `12` Yosys `0.65` synthesized gate-level netlist SHA-256 and flop-count pins (`allOssSynthPins`), `ossBusEnvDirVar = "BAOCHIP_OSS_BUS_NETLIST_DIR"`, and the `M1`–`M9` RTL bug/quirk catalog (`allOssBusQuirks`). |
| [`OssBus/Ahb2Apb.lean`](OssBus/Ahb2Apb.lean) | `536` | `9` | Cycle-exact, flop-exact `84`-FF Quartz model of Migen `deps/soc_oss/apb.py` (`qAhb2Apb`), read/write transaction lemmas, and mechanized witnesses for quirks `M1`, `M3`, and `M4`. |
| [`OssBus/Axi2Ahb.lean`](OssBus/Axi2Ahb.lean) | `1,794` | `12` | Cycle-exact, flop-exact `2,428`-FF Quartz model of Provartec `deps/axi2ahb/*.v` (`qAxi2Ahb`), reset/write/read proofs, and mechanized witnesses for quirks `M2`, `M5`, and `M6`. |
| [`OssBus/BioChannel.lean`](OssBus/BioChannel.lean) | `2,476` | `10` | Two-clock (`sys_clk`, `p_clk`) Quartz composition `qBioChannel` (`2,842` FF compositional = `330` `axil_cdc` + `2,428` `axi2ahb` + `84` `AHB2APB`; `2,607`-FF Yosys-specialized projection with `235` dead/constant/merged FFs accounted for via `OssAxi2AhbCmdState` `cmdAddr23`/`cmdSize0` and `BioChanDeadBitsInv` `cmdAddr[0] = cmdErr`), reset reachability, CDC payload stability, and single-channel APB refinement. |
| [`OssBus/DaricOssBridge.lean`](OssBus/DaricOssBridge.lean) | `1,723` | `11` | Path 2 open-source Daric replacement bridges: `56`-FF `qOssAhbToApb`, combinational `qApbMux16`, `56`-FF `qOssAhbToApbBioMux` (`apbper[4..12]`), and `83`/`91`-FF `qOssAhbToAhbSyncB0` / `qOssAhbToAhbSync`, plus exact single-transfer read/write theorems. |
| [`OssBus/PxbarCore.lean`](OssBus/PxbarCore.lean) | `1,787` | `7` | Path 1 `axil_crossbar` Quartz models aligned with quirk `M8` (`M_B_REG_TYPE = 0`, `M_R_REG_TYPE = 0`, `prot` pruned): `qOssPxbar1x9Bio` (`2,158` FF), `qOssPxbar2x9Bio` (`3,416` FF), and `qOssPxbar2x15Full` (`4,892` FF). |
| [`OssBus/PxbarLeaves.lean`](OssBus/PxbarLeaves.lean) | `1,898` | `7` | Exact `AmbaBus.decodeBioPort` to `pxbar` slot mapping (`0..8` for `1x9`, `2..10` for `2x15`), read/write channel decomposition (`qOssPxbar2x15Full_step_decomposes`), and inductive idle invariant `Pxbar2x15IdleInv`. |
| [`OssBus/Pxbar.lean`](OssBus/Pxbar.lean) | `2,284` | `2` | Generalized exact BIO routing, zero-crosstalk across all `14` other master ports, strict `RVALID`/`BVALID` response ordering, and post-transaction `Pxbar2x15IdleInv` preservation on `4,892`-FF `qOssPxbar2x15Full` (`qOssPxbar2x15Full_bio_{read,write}_exact`). |
| [`OssBus/RefinesSched.lean`](OssBus/RefinesSched.lean) | `1,204` | `3` | Universal two-clock input-discipline predicates (`PaddedPrefix`, `BioChanCleanWriteSched`, `BioChanCleanReadSched`, `PxbarCleanWriteSched`, `PxbarCleanReadSched`) modeling arbitrary `f_sys : f_p` clock ratios and idle padding. |
| [`OssBus/RefinesPath1.lean`](OssBus/RefinesPath1.lean) | `1,527` | `6` | Universal (`∀ insPre insPost`) `2,842`-FF `qBioChannel` APB write/read refinement (`bioChannel_write_clean_apb`, `bioChannel_read_clean_apb`) plus unpadded and multi-ratio padded inhabitation witnesses. |
| [`OssBus/RefinesAmbaBus.lean`](OssBus/RefinesAmbaBus.lean) | `1,571` | `13` | Universal Path 1 (`ossBioBus_path1_{write,read,trace}_refines_ambaBus`, `ossPath1FabricFaithful_holds`) and Path 2 (`daricOssBridge_path2_{write,read}_refines_ambaBus`, `ossPath2FabricFaithful_holds`) refinement against unmodified `AmbaBus.lean`, gate-level netlist transfer seams (`OssBusNetlistStepEquiv`, `ossBusNetlist_path{1,2}_refines_ambaBus`), and zero-hypothesis `ossBus_refines_ambaBus_nonvacuous`. |

---

## 3. Conservative AMBA Bus Model and Assumption Ledger (`A1`–`A6`)

[`AmbaBus.lean`](AmbaBus.lean) was synthesized from a 5-model independent standards and RTL review
against ARM AMBA (AXI4/AXI4-Lite IHI 0022, AHB IHI 0033, APB IHI 0024) and the taped-out
Baochip-1x (`tapeout-a1`) interconnect (`cram_axi` -> `p_axi_*` -> Daric AHB/APB -> `bio_bdma`
`apbper[4..12]`, physical range `0x5012_4000..0x5012_CFFF`, proved in `.m0` by `bioM0Addr_in_m0`).

### Explicit Hardware and System Assumption Ledger (`Bao1xBusAssumptions`)

All six assumptions are collected in the explicit record `Bao1xBusAssumptions`
(`canonicalBusAssumptionList_count : length = 6`) rather than buried inside transition rules:

| ID | Field | Statement | Discharge Status |
| :--- | :--- | :--- | :--- |
| `A1` | `clockOk` | `bio_bdma` `aclk` and `pclk` are free-running and synchronous with `f_aclk >= 2 * f_pclk` (every APB `SETUP`/`ACCESS` spans at least `2` `aclk` edges so `PerCoreGlue` IMEM writes avoid drop/address-skew corruption and `CdcL2pBank` captures pulses), with stable CGU/RCU clocks. | Explicit system assumption (satisfied by Verilator `realistic=True` `800/100` MHz; violated by `xsim` `100/100` MHz, see `M9`). |
| `A2` | `daricFabricFaithful` | The interconnect delivers each aligned 32-bit `cram_axi` `adapter0` AXI4-Lite beat 1:1 to `apbper[4..12]` without merging, splitting, duplicating, dropping, aliasing, or `AxPROT = 0b010` filtering. | Discharged for the public open-source BIO-simulation buses by `OssBus/RefinesAmbaBus.lean` (`ossPath1FabricFaithful_holds`, `ossPath2FabricFaithful_holds`) and live Yosys `0.65` netlists in `tier1/Bao1xOssBusNetlist/`; explicit assumption for taped-out Daric silicon RTL. |
| `A3` | `soleBioHost` | Other SoC masters (uDMA, USB, JTAG debug, and BIO BDMA) do not access `0x5012_4000..0x5012_CFFF` or VexRiscv's M2 SRAM mailbox slots. | Explicit system assumption (BIO firmware `NoExt` ensures BIO BDMA makes zero external accesses). |
| `A4` | `bioResetOk` | `reset_n` was held low for at least `4` `aclk` and `3` `pclk` cycles before the first BIO access (clearing resettable FFs and CDC synchronizers; `bioram1kx32`, `pclkSnap`, and `imemLatch` remain unconstrained). | Explicit reset assumption (`AmbaBusState.Init` leaves `pclkSnap` and `imemLatch` arbitrary). |
| `A5` | `bioFirstEnableBenign` | Reflecting BIO erratum E15: until its first `a_restart` completes, a newly enabled BIO core has no shared-state side effects and is unstalled so synchronous `a_restart` resets `picorv32`. | Explicit hardware assumption (modeled in `IsEnvBioEvent` by blocking `coreStep`/`quantumTick` while `restartActive` is set). |
| `A6` | `bioProgramDiscipline` | All 4 BIO firmware programs satisfy Tier-1 `bioRefinableInstr`, `NoExt`, and `BioMachine` single-writer discipline. | Discharged statically by `bioProgs_errata_free` (`FiveCoreSpec.lean`) and `fiveCoreBioInv_race_free` (`FiveCoreBioIsaProof.lean`). |

### Key Conservative Mechanisms in `AmbaBusState` and `AmbaBusStep`

1. **Per-Address FIFO (`CanCommit`) with Cross-Address Reordering:**
   Posted `pclk -> aclk` operations (`BusOp.write` and `BusOp.fifoPop`) sit in a single flat tagged
   queue `wq : List (Nat × BusOp)`. `CanCommit q i` allows entry `i` to commit whenever no strictly
   older entry shares the same `sameKey` (same word-aligned 32-bit address for `.write`, same
   `FifoId` for `.fifoPop`, false across kinds), permitting arbitrary cross-address, cross-slave,
   and CDC reordering while guaranteeing the oldest entry can always commit (`canCommit_head`).
2. **Unreset `PclkSnap` and Asynchronous `.fifoPop`:**
   `pclkSnap : PclkSnap` (`eventStatus`, `flevel`, `fdout`) carries no reset default. `SFR_RXF*`
   reads return `pclkSnap.fdout fid` (when readable with no pending pop) and post `.fifoPop fid`
   into `wq` rather than popping synchronously. `refreshPclkSnap` snapshots `aclk` state into
   `pclkSnap`; `vexStage1Bytes` polls `(SFR_EVENT_STATUS & 3) == 0` at `VEX_SCRUB_POLL_PC`
   (`0x6002_0308`) to synchronize `pclkSnap` before relying on `READY` or `DONE`.
3. **Always-Refreshing Unreset `imemLatch` and Double-Read `load_verify`:**
   `imemLatch : BitVec 32` (`HostSyncGlue.host_mem_rdata`) carries no reset default. Reading a
   disabled core's IMEM word returns `val ∈ {fresh, imemLatch}` and always updates
   `imemLatch' := fresh`. Consequently, two consecutive reads of the same word
   (`imem_double_read_exact`) return the exact RAM word on the second read regardless of initial
   `imemLatch`. Under `ImemVerifyPhaseInv`, `imem_load_verify_sound` proves that when `load_verify`'s
   double-read matches `target`, both `RAM[cid][word] = target` and zero pending writes to that
   word remain in `wq`.
4. **Deferred `SFR_CTRL` `restartActive` Window and Core 0 `READY` Handshake:**
   Committing `SFR_CTRL` updates `coreEnabled` and records `restartActive := rst`; `finishRestart`
   later closes `restartActive` atomically, resetting all selected cores and FIFOs together. Core 0
   sets `event[1]` (`READY`) as its first instruction; polling `event[1]` at `VEX_READY_POLL_PC`
   (`0x6002_0354`) causally establishes that `finishRestart` has completed before VexRiscv pushes
   the seed `x`.
5. **Total Safety Relation (Zero Vacuity) and Separated Liveness:**
   `ambaBus_store_total` and `ambaBus_load_total` prove that every BIO-range store and load is
   enabled. Out-of-spec, unaligned, partial-strobe (`strb ≠ 0xF`), unmapped, or hazard-window
   accesses transition totally (`True`, havoc, matching `PSLVERR = 0`) instead of pruning
   executions. Fairness (`BusFair`: `wqDrains`, `restartCloses`, `snapRefreshes`) is separated from
   pure-safety `AmbaBusStep`.

---

## 4. Open-Source BIO-Simulation Bus Verification (`OssBus/` and `tier1/Bao1xOssBusNetlist/`)

To check `AmbaBus.lean` against concrete RTL without access to taped-out Daric interconnect RTL,
[`OssBus/`](OssBus/) models and verifies the two public open-source VexRiscv-to-BIO interconnects
from `github.com/baochip/*` against **unmodified `AmbaBus.lean`** (`0`-line diff in `AmbaBus.lean`
relative to its Wave 1 merge commit `d297f8463`).

### Upstream Public Provenance (`OssBus/Artifacts.lean`)

| Repository | Ref / Submodule Path | Pinned Commit | Role |
| :--- | :--- | :--- | :--- |
| `github.com/baochip/baochip-1x` | `oss-sim` | `40a7b05be7688a2217251cc82cfd505146ad7788` | Primary OSS SoC/BIO simulation RTL, Migen builders (`bao_common.py`, `bao_soc.py`), and `oss_ahb_*` bridges |
| `github.com/baochip/vex-sim` | `main` | `8467185d88c6977ac13671538ccf8bf9906b3f70` | Verilator runner (default `--view bao_soc.py`) |
| `github.com/baochip/bio-sim` | `main` | `7e9c9615e1c900c7ddae1c4645a87078b217abc3` | Standalone BIO harness (identical `rtl/axi2ahb/*.v`) |
| `github.com/buncram/verilog-axi` | `baochip-1x/deps/verilog-axi` | `cef527cca80841c2da8fe111a186a557767aebd1` | Alex Forencich `axil_crossbar` / `axil_cdc` / `axil_register` (without ECO 13) |
| `github.com/buncram/migen` | `baochip-1x/deps/migen` | `991c796f804e258baa7a57c8d1307b927d51851d` | Migen FHDL compiler emitting `AHB2APB` (`deps/soc_oss/apb.py`) |
| `github.com/buncram/litex` | `baochip-1x/deps/litex` | `ed2b52efce707f8aef6f93379f692ecec87b4d8d` | LiteX `AXILiteInterface` / `AHBInterface` definitions |

All `12` Yosys gate-level netlist pins in `OssBus/Artifacts.lean` were synthesized with
`Yosys 0.65 (git sha1 b85cad634782fafac275e5f540c056bfacb2b5d2)` targeting
`Cec.Netlist.Cells.genericCellLib`.

### Verified Bus Paths Against Unmodified `AmbaBus.lean`

- **Path 1 (`bao_soc.py` / `bao_common.py`):** `4,892`-FF `qOssPxbar2x15Full` (`2×15` AXI4-Lite
  peripheral crossbar, BIO slots `2..10`) paired with `9 × 2,842`-FF `qBioChannel` (`330`-FF
  `axil_cdc` + `2,428`-FF `axi2ahb` + `84`-FF `AHB2APB`; Yosys-specialized `2,607`-FF
  `oss_bio_chan_gl.v` with `235` constant/dead/merged FFs accounted for via `BioChanDeadBitsInv`).
  `ossBioBus_path1_write_refines_ambaBus`, `ossBioBus_path1_read_refines_ambaBus`, and
  `ossBioBus_path1_trace_refines_ambaBus` prove universal (`∀`) refinement over arbitrary wait
  counts `w`, arbitrary non-target responses on the other `14` crossbar ports, and arbitrary
  asynchronous two-clock `PaddedPrefix` schedules, discharging `OssPath1FabricFaithful` (`A2`).
- **Path 2 (`rtl/modules/amba/rtl/oss_ahb_*.sv` + `apb_mux`):** `91`-FF `qOssAhbToAhbSync`
  (`BURST = 1`; plus `83`-FF `BURST = 0`) paired with `56`-FF `qOssAhbToApbBioMux`
  (`oss_ahb_to_apb` + 1-to-16 `apb_mux` routing `apbper[4..12]`).
  `daricOssBridge_path2_write_refines_ambaBus` and `daricOssBridge_path2_read_refines_ambaBus`
  prove universal refinement across all `9` BIO ports with zero `M1`–`M6` quirks, discharging
  `OssPath2FabricFaithful` (`A2`).
- **Gate-Level Transfer Seams and Live Tier-1 Closure (`tier1/Bao1xOssBusNetlist/`):**
  `ossBusNetlist_path1_refines_ambaBus` and `ossBusNetlist_path2_refines_ambaBus` lift any verified
  `OssBusNetlistStepEquiv` netlist equivalence theorem directly into unmodified `AmbaBus.lean`
  refinement. In opt-in Tier-1
  [`tier1/Bao1xOssBusNetlist/OssBusLiveRefinesAmbaBus.lean`](../../../../../../../tier1/Bao1xOssBusNetlist/OssBusLiveRefinesAmbaBus.lean),
  all `11/11` individual/subsystem Yosys `0.65` netlists (`16,193` verified flip-flops) and `8/8`
  structurally linked negative-control mutants (`oss_mutant_nonequiv_linked`, exact 1-bit output-0
  flip `l1 ^^^ 1` of verified `origSb`, `rc = 10` SAT) are verified live via `5` verified x86-64
  JIT images (`NativeHmacHkdf.sha256HashProc`, `NativeWordAig.modWordToMiterCheckProc`,
  `NativeElabAig.{elabAigCheckProc, elabToMiterCheckProc}`,
  `NativeVerilogSpan.verilogSpanCheckProc`, `Tier1.Host.CecX64.cecProc`; `imgs = 5`, `flat = 0`,
  `70` pinned `_native_obs`, zero open netlist-linkage hypotheses), establishing:
  - `Live.synthesized_oss_path1_refines_ambaBus`: `oss_pxbar_2x15_full_gl.v` (`4,892` FF) +
    `oss_bio_chan_gl.v` (`2,607` FF, `.sfr` port `bioPortBase24 .sfr = 0x124000#24`) refining
    unmodified `AmbaBus.lean` under `Pxbar2x15IdleInv` and `BioChanIdleInv` / `BioChanDeadBitsInv`.
  - `Live.synthesized_oss_path2_refines_ambaBus`: `oss_ahb_to_ahb_sync_b1_gl.v` (`91` FF) +
    `oss_ahb_to_apb_bio_mux_gl.v` (`56` FF) refining unmodified `AmbaBus.lean` across all `9`
    `BioPort`s.
  - `Live.oss_bus_all_11_netlists_verified` and `Live.oss_bus_refines_all_verified` (`70` pinned
    `_native_obs`).
  - The 12th pin in `OssBus/Artifacts.lean` (`oss_bio_bus_1x9_gl.v`, `25,397` FF flat combined
    `1×9` bus) is not individually CEC-verified as one flat `QSeqModule`; see
    [`tier1/Bao1xOssBusNetlist/README.md`](../../../../../../../tier1/Bao1xOssBusNetlist/README.md)
    for per-netlist miter dimensions, runtimes, and exact trust boundaries.

### Audited Open-Source RTL Bugs and Quirks (`M1`–`M9`, `OssBus/Artifacts.lean`)

The Quartz models in `OssBus/` preserve the observed upstream RTL behavior (including bugs) rather
than idealizing it, and include mechanized counterexample/witness theorems for `M1`–`M6`:

| Code | Location | Kind | Behavior & Impact on `AmbaBus.lean` |
| :--- | :--- | :--- | :--- |
| `M1` | `axil_ahb_adapter.py:142,164`, `apb.py:38-44,66,78` | RTL bug (`ahb2Apb_quirk_m1_hsize1_pstrb`) | `AWSIZE`/`ARSIZE` drives `log2_int(32) = 5` truncated to `2'b01` (16-bit); `AHB2APB` emits `PSTRB = 4'b0011` (`pstrb[3:2]` constant zero) on both writes and reads. Benign for `bio_bdma` (all 32 data bits pass intact, `ALEN = 0`, `bio_bdma` ignores `PSTRB`). |
| `M2` | `axi2ahb_wr_fifo.v:46` | RTL bug (`axi2Ahb_quirk_m2_ignores_wstrb`) | `WSTRB` is declared and ignored; partial-strobe writes execute as full 32-bit writes. Covered conservatively by `AmbaBus.lean` (`w.strb ≠ 0xF#4` havocs to `True`). |
| `M3` | `apb.py:86-96` | APB protocol violation (`ahb2Apb_quirk_m3_read_phantom_psel`) | `DATA-PHASE-READ` omits clearing `psel`, emitting a 1-cycle `PSEL = 1, PENABLE = 0` phantom SETUP phase before IDLE. Benign for `bio_bdma`, which gates actions on `psel & penable`. |
| `M4` | `apb.py:109-115` | APB protocol violation (`ahb2Apb_quirk_m4_write_ignores_pready`) | `DATA-PHASE-WRITE2` ignores `pready` and terminates after 1 ACCESS cycle; `ahb.resp` drops before `HREADY = 1`. Benign for `bio_bdma`, whose 9 APB ports tie `pready = 1, pslverr = 0`. |
| `M5` | `axi2ahb_wr_fifo.v:121-131` | RTL bug (`axi2Ahb_quirk_m5_resp_full_drops_bvalid`) | 1-entry `resp_fifo.full` is unconnected; a second completing AHB write while `BREADY = 0` silently drops `BVALID`. Unreachable behind 1-outstanding `axil_cdc_wr`. |
| `M6` | `axi2ahb_cmd.v:143`, `{wr,rd}_fifo.v` | RTL bug (`axi2Ahb_quirk_m6_cmd_pop_clears_err`) | `cmd_fifo` pops in AHB address phase before data-phase `cmd_err`/`cmd_id` sampling. Benign on aligned 32-bit accesses (`cmd_err = 0`, `AID = 0`); unaligned accesses havoc in `AmbaBus.lean`. |
| `M7` | `AmbaBus.lean:548,608` vs. independent WR/RD paths | Compositional precondition | `pxbar`, `axil_cdc`, and `axi2ahb` do not order an AR read behind an in-flight AW+W write. Sound with unmodified `AmbaBus.lean` because `cram_axi` `DbusAxi.haltWhen` stalls AR while `pendingWrites ≠ 0`, `adapter0` waits for `p_axi_bvalid`, and `qBioChannel` asserts `BVALID` strictly after APB ACCESS updates `sfr_ctrl`. |
| `M8` | `axil_crossbar.v:165-167,217-218` | Wiring quirk | `axil_crossbar.v` omits forwarding `M_*_REG_TYPE`, leaving master B/R register slices bypassed (`M_B = 0`, `M_R = 0`). Modeled 1:1 in `PxbarCore.lean`. |
| `M9` | `bao_soc.py:368-370,523-537`, `apb.py:45,58-59` | Sim configuration note | Verilator `realistic=True` runs `f_aclk = 800 MHz`, `f_pclk = 100 MHz` (`8x >= 2x`, satisfying `A1`); `xsim` runs `100/100 MHz` (violating `A1`). `AHB2APB` masks `addr[31:24]` (safe behind `pxbar`) and leaves `ahb.sel = 0`. |

---

## 5. What Is Proved vs. Not Proved and Explicit Boundaries

### Proved in Tier-0 (`<= std3`, `75 + 86 = 161` registered headlines) and Tier-1 (`70` pinned `_native_obs`)

- **Boot0 entry to Vex Stage-1 to 4 BIO cores to Vex readback (`FiveCoreFromBoot0Entry`, `FiveCoreBoot0Handoff`):**
  Unbroken `FiveCoreSteps` from `st0.mach.pc = pc64 0x6000_0000` through `v0.10.0` `bao1x-boot0.img`,
  `vexStage1Bytes` (`1,056` B with `768`-byte `SignatureInFlash` header + `jal x0, +0x300`),
  conservative `AmbaBusStep`, and all `4` BIO cores to `VEX_DONE_PC` (`0x6002_0384`) with
  `a0 = SRAM[0x6101_0004] = fiveCoreSpec x`, universal adversarial safety from `stBoot1` across all
  `AmbaBusStep` / 4-core `BioSystem` schedules, all-4-BIO-cores necessity, constructive post-`_start`
  execution of all `8` `validate_image` / `rust_entry` machine-code gates
  (`fiveCore_boot0_header_and_gates_sound`, `fiveCore_from_boot0_entry_nonvacuous`), and concrete
  `10 -> 435` witnesses from dirty power-on state (`0xDEAD_BEEF`, `0xCAFE_BABE`, `0xFFFF_FFFF`).
- **Hardware bridges and dual-silicon transfer (`FiveCoreVexStage1Proof`, `FiveCoreBioImemLoadHw`, `FiveCoreBioHardwareBridge`, `FiveCoreSiliconBridge`):**
  `29`-address M0 fabric and `qCramAxiSoc` `p_axi_*` pin bridges; `100`-cycle closed-loop IMEM load
  of all `25` words and cycle-`105` APB readback on `11,849`-FF `qBioBdma ⊗ BioRams4` (and any
  certified `bioSiliconStep`); `1,202`-FF `qPicoRv32` and `1,426`-FF `CoreSlice` execution of all
  `4` BIO cores (including `133`-FF `PicoFastMul` and `REGISTER_RAM` wait states); and the
  `23,397`-FF dual-silicon transfer theorems (`fiveCore_dual_silicon_transfer`,
  `fiveCore_from_boot0_entry_dual_silicon`).
- **Open-source BIO-simulation bus refinement (`OssBus/` + `tier1/Bao1xOssBusNetlist/`):**
  Universal Path 1 (`4,892`-FF `qOssPxbar2x15Full` + `9 × 2,842`-FF `qBioChannel`) and Path 2
  (`91`-FF `qOssAhbToAhbSync` + `56`-FF `qOssAhbToApbBioMux`) refinement against unmodified
  `AmbaBus.lean`, mechanized `M1`–`M6` quirk witnesses, gate-level transfer seams, constructive
  non-vacuity (`ossBus_refines_ambaBus_nonvacuous`), and opt-in Tier-1 live 5-image x86-64 JIT
  netlist equivalence across `11/11` synthesized netlists (`16,193` FFs) and `8/8` linked mutants
  (`Live.synthesized_oss_path{1,2}_refines_ambaBus`, `Live.oss_bus_refines_all_verified`).

### Explicit Hypotheses and Open Boundaries (Not Proved)

1. **`boot0` single-execution trace and cryptographic oracle boundaries (`Boot0FromEntryToBoot1Run`, `acceptAllSigOracle`):**
   `fiveCore_from_boot0_entry_endToEnd` and `fiveCore_from_boot0_entry_dual_silicon` explicitly
   take `Boot0FromEntryToBoot1Run`, which exposes `EarlyInitGlueRun` (the `6` concrete inter-block
   glue legs between the `7` proved early-init blocks), `hToRust`, `RustEntryBootRun`,
   `SigCheckRunContract` (bound to an abstract `SigCheckOracle`), hardware polling liveness
   (`DuartReadyLiveness`, `Timer0PendingLiveness`, PLL lock, `CombohashDoneLiveness`), and
   `Boot0NoBioMmio` (constructively discharged for `0x6000_0000 -> 0x6000_2c18` in
   `fiveCore_boot0_entry_to_coreUser_nonBio` and statically for all `18` `boot0` M0/M1 peripheral
   windows in `boot0Peripherals_disjoint_bioM0`). Inside the `FiveCore` Stage-1 handoff witnesses
   (`fiveCore_boot0_header_and_gates_sound`, `fiveCore_from_boot0_entry_nonvacuous`),
   `acceptAllSigOracle` is used for the cryptographic signature check because `vexStage1Bytes`
   carries a placeholder zero signature rather than an externally signed Ed25519ph signature under
   one of the four burned-in `v0.10.0` root keys; the `v0.10.0` Ed25519 / Ed25519ph verification
   path is proved separately in [`../Boot0/Boot0Ed25519Finale.lean`](../Boot0/Boot0Ed25519Finale.lean)
   (see [`../Boot0/README.md`](../Boot0/README.md)).
2. **Conservative AMBA bus assumptions (`Bao1xBusAssumptions` `A1`–`A6`):**
   Taped-out Daric SoC interconnect RTL (`NIC-400` -> `axi_ahb_bdg` -> `ahb_syncdown` ->
   `ahb_bmxif` -> `apb_bdg` -> `apb_mux`) is not gate-level refined; `AmbaBus` conservatively
   abstracts it under explicit assumptions `A1`–`A5` (`A6` is statically discharged, and `A2` is
   discharged for the public `oss-sim` buses by `OssBus/` + `tier1/Bao1xOssBusNetlist/`).
3. **Path 1 compositional and port-scope boundaries:**
   `ossBioBus_path1_*` and `ossBusNetlist_path1_refines_ambaBus` compose `qOssPxbar2x15Full`
   (`4,892` FF) and `qBioChannel` (`2,842` / `2,607` FF) as separate modules matched by `(addr,
   data, port)` rather than modeling and proving the flat `25,397`-FF `QSeqModule`
   (`oss_bio_bus_1x9_gl.v`, the 12th pin in `OssBus/Artifacts.lean`). In live Tier-1,
   `Live.synthesized_oss_path1_refines_ambaBus` instantiates the `.sfr` channel
   (`bioPortBase24 .sfr = 0x124000#24`, with `10` zero-fanout LiteX Endpoint framing pins explicitly
   allowlisted in `OssBusLiveBioChanCec.lean`) under clean single-transaction schedules
   (`Pxbar2x15IdleInv`, `BioChanIdleInv`, `BioChanDeadBitsInv`), whereas
   `Live.synthesized_oss_path2_refines_ambaBus` covers all `9` `BioPort`s.
4. **No full simultaneous 4-core hardware interleaving (`qBioBdma ⊑ BioSystem`):**
   Simultaneous 4-core whole-block hardware interleaving refinement
   `(qBioBdma ⊗ BioRams4) ⊑ BioSystem` is **not proved**. Part 1 loads all `25` IMEM words across
   all `4` cores on `11,849`-FF `qBioBdma` / `bioSiliconStep ⊗ BioRams4`, Part 2 executes each of
   the `4` cores on `1,202`-FF `qPicoRv32` and `1,426`-FF `CoreSlice` hardware over shared
   `BioSharedState`, and `FiveCoreBioIsaProof` proves arbitrary 4-core interleaving at the
   `BioSystem` ISA level.
5. **Reflexive Tier-0 witnesses vs. opt-in Tier-1 live netlist CEC and `VSP1` TCB:**
   Tier-0 `fiveCore_dual_silicon_self_nonvacuous`, `fiveCore_demo_nonvacuous`, and
   `fiveCore_from_boot0_entry_nonvacuous` check joint satisfiability using bit-packed Quartz
   self-step functions (`fiveCoreVexSelfStep`, `fiveCoreBioSelfStep`). Independent live gate-level
   netlist equivalence lives in opt-in Tier-1:
   [`tier1/Bao1xNetlist/`](../../../../../../../tier1/Bao1xNetlist/README.md) (`11,548`-FF
   `vex-redacted-clean.v`),
   [`tier1/Bao1xBioNetlist/`](../../../../../../../tier1/Bao1xBioNetlist/README.md) (`11,849`-FF
   `bio_netlist_redacted.v`), and
   [`tier1/Bao1xOssBusNetlist/`](../../../../../../../tier1/Bao1xOssBusNetlist/README.md) (`11/11`
   Yosys `0.65` OSS bus netlists). Across all Tier-1 live builds, `VSP1` verifies contiguous
   byte-span partitioning and `ELAG` structural consistency rather than Verilog cell semantics, so
   the Lean netlist elaborator and primitive cell library remain in the front-end TCB alongside
   Lean's kernel and the pinned `_native_obs` runtime execution axioms.
6. **Physical and electrical effects out of scope:**
   Analog timing, setup/hold margins, CDC metastability, power/EM side channels, and physical fault
   injection are not modeled.

---

## 6. Build and Audit Commands

```bash
# Build the public FiveCore and OssBus Tier-0 entrypoints (no external netlists required)
lake build \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSummary \
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesAmbaBus

# Audit all 75 FiveCore headlines and 86 OssBus headlines strictly <= std3
lake build audit_axioms
lake env .lake/build/bin/audit_axioms --strict-std3 \
  <(printf 'GROUP bao1x_fivecore\n'; cat scripts/headlines.d/bao1x_fivecore.txt)
lake env .lake/build/bin/audit_axioms --strict-std3 \
  <(printf 'GROUP bao1x_ossbus\n'; cat scripts/headlines.d/bao1x_ossbus.txt)

# Run the BIO netlist confidentiality guard
bash scripts/check_bio_netlist_placeholder.sh
```

See [`../../README.md`](../../README.md) for the broader Baochip-1x directory map,
[`../../Bio/README.md`](../../Bio/README.md) for the BIO subsystem stack, and
[`tier1/Bao1xOssBusNetlist/README.md`](../../../../../../../tier1/Bao1xOssBusNetlist/README.md)
for Tier-1 Yosys `0.65` OSS bus netlist verification.
