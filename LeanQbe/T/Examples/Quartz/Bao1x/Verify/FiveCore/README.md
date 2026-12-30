# Baochip-1x 5-Core End-to-End Verification (`LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore`)

This directory contains the Lean 4 Tier-0 (`<= std3`) formal models and proofs for a 5-core
Baochip-1x verification case study coupling the main `VexRiscv` processor (`cram_axi`, `11,548`
physical flip-flops) with all four `PicoRV32`-derived cores of the BIO coprocessor (`bio_bdma`,
`11,849` physical flip-flops; `23,397` flip-flops combined across both certified silicon netlists),
together with open-source BIO-simulation bus verification in [`OssBus/`](OssBus/).

Across the directory there are `77` Tier-0 `.lean` files (`107,632` LOC, `171` registered `<= std3`
headlines):
- `66` direct `FiveCore/` modules (`90,332` LOC: `13` core modules at `21,642` LOC + `53` real-POR
  and RFC 8032 Ed25519ph `boot0` trace modules at `68,690` LOC), with `85` registered `<= std3`
  headlines in
  [`scripts/headlines.d/bao1x_fivecore.txt`](../../../../../../../scripts/headlines.d/bao1x_fivecore.txt)
  and in-file `#guard_msgs` `[propext, Classical.choice, Quot.sound]` guards on all top-level
  dual-silicon and real-POR non-vacuity theorems.
- `11` `OssBus/` modules (`17,300` LOC, `86` registered `<= std3` headlines in
  [`scripts/headlines.d/bao1x_ossbus.txt`](../../../../../../../scripts/headlines.d/bao1x_ossbus.txt)),
  paired with Tier-1 Yosys `0.65` gate-level netlist equivalence drivers in
  [`tier1/Bao1xOssBusNetlist/`](../../../../../../../tier1/Bao1xOssBusNetlist/README.md) (`24`
  `.lean` files, `7,273` LOC + `617`-LOC `synth_oss_bus.sh`; `19/20` synthesized netlists across
  all `9/9` BIO ports covering `37,049` verified flip-flops, `8/8` structurally linked mutants, and
  a live chained `ElabAigWire` non-vacuity witness across `5` x86-64 JIT images (`18/19` 5-image +
  `ahb2apb_bio_sfr_gl.v` 2-image), `118` pinned `_native_obs`).

All Tier-0 theorems depend only on Lean's standard three axioms
`[propext, Classical.choice, Quot.sound]`, with no `sorry`, `native_decide`, `bv_decide`, or
`unsafe` declarations. Explicit hypotheses, modeling assumptions (`A1`–`A6`), open-source RTL
quirks (`M1`–`M9`), and unproved boundaries are documented in
[Section 3](#3-conservative-amba-bus-model-and-assumption-ledger-a1a6),
[Section 4](#4-open-source-bio-simulation-bus-verification-ossbus-and-tier1bao1xossbusnetlist), and
[Section 5](#5-what-is-proved-vs-not-proved-and-explicit-boundaries).

---

## 1. End-to-End 5-Core Scenario (`Boot0 -> Vex -> 4x BIO`)

The demo traces a single continuous execution from power-on reset on `VexRiscv` through `v0.10.0`
`bao1x-boot0.img` (`22.3M+` steps with real RFC 8032 Ed25519ph developer-key signature verification
and zero signature-oracle or trace-witness hypotheses), a verified RV32IM Stage-1 image
(`vexStage1Bytes`, carrying a `768`-byte Bao1x `SignatureInFlash` header and entry trampoline), a
conservative asynchronous AMBA bus model (`AmbaBusStep`), and a four-core cooperative BIO pipeline
computing a 32-bit arithmetic transform back to Main SRAM:

```text
POR -> pc = 0x6000_0000 (fiveCoreRealBootEntryState x, v0.10.0 bao1x-boot0.img, 93,296 B)
  -> early_init (1,666,159 steps, 0x6000_0000..0x6000_44b4: _start with 2 MiB SRAM wipe,
     DUART, mtvec preservation, RRC, Coreuser::set @ 0x6000_2c18, 350 MHz clock, IRQ/sensors,
     Timer0, COMBOHASH init_hash, mesh -> EarlyInitComplete)
  -> boot0 self-check + erase_secrets passes 1-2 (0x6000_44b4..0x6000_5c22)
  -> validate_image on BOOT1_START = 0x6002_0000:
     slots 0-2 rejected, slot 3 ("dev ") accepted via RFC 8032 Ed25519ph verify_prehashed
  -> developer erase_secrets pass 3 (SecretsWipedStrongSpec /\ SecretsWipedSpec)
  -> jump_to(0x6002_0000) (PC_JUMP_TO_ENTRY = 0x6000_6a54 -> BOOT1_START)
  -> vexStage1Bytes @ 0x6002_0000 (1,056 B = 264 words):
     - 768 B SignatureInFlash header (0x6002_0000..0x6002_02ff):
       word 0 = jal x0, +0x300 (0x3000_006f) -> VEX_STAGE1_CODE_PC = 0x6002_0300,
       real 64-byte RFC 8032 Ed25519ph slot-3 signature at +0x04..+0x43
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
- **Zero-oracle RFC 8032 Ed25519ph signature (`FiveCoreBoot0Ed25519Sig.lean`, `FiveCoreSpec.lean`):**
  `vexStage1Bytes` embeds a real 64-byte RFC 8032 Ed25519ph developer-key signature at `+0x04..+0x43`
  under burned-in Slot 3 (`TAG_DEV = "dev "` in `v0.10.0` `bao1x-boot0.img`), with zero private key
  material stored in the repository. `vexStage1_rfc8032_ed25519ph_valid` proves the exact FIPS 180-4
  SHA-512 prehash (`924` B), Ed25519ph challenge digest (`162` B), canonical non-small-order `A` and
  `R`, canonical `S < edL`, and twisted-Edwards equation `[8S]B = [8]R + [8h]A` in Lean's kernel.
  No permissive signature oracle is used; `fiveCoreConcreteDmem_imageAccepted_rfc8032` directly
  proves `ImageAcceptedUnderKey` under both `rfc8032Ed25519phStrictOracle` and
  `rfc8032Ed25519phOracle`.
- **Zero-hypothesis continuous POR trace (`FiveCoreBoot0RealTrace.lean`, `FiveCoreFromBoot0Entry.lean`):**
  For arbitrary symbolic RRAM seed `x : BitVec 32`, `fiveCore_boot0_real_por_run` constructively
  inhabits `Boot0FromEntryToBoot1Run envFinal x (fiveCoreRealBootEntryState x) stBoot1` across the
  continuous `22.3M+`-step POR trace (`early_init` + `mtvec` preservation, `boot0` self-check +
  `erase_secrets` passes 1–2, `validate_image` slots 0–2 rejection & slot 3 RFC 8032 Ed25519ph
  acceptance, `erase_secrets` pass 3 `SecretsWipedStrongSpec ∧ SecretsWipedSpec`, and
  `jump_to(BOOT1_START)`), feeding directly into `fiveCore_from_boot0_real_por_endToEnd`,
  `fiveCore_from_boot0_real_por_dual_silicon` (`23,397`-FF dual-silicon), and the concrete
  single-execution witness `fiveCore_from_boot0_real_por_nonvacuous` (`10 -> 435`, without
  fabricated intermediate states; `fiveCore_from_boot0_entry_nonvacuous` remains as a legacy
  per-gate witness).
- **Memory layout and `_start` SRAM-wipe survival (`FiveCoreMemLayout`, `fiveCoreMailbox_valid`, `nonSramEq_preserves_fiveCore_and_owc`):**
  `bao1x-boot0.img` occupies `[0x6000_0000, 0x6001_6c70)`, `vexStage1Bytes` (`1,056` B = `264`
  words) occupies `[0x6002_0000, 0x6002_0420)` strictly inside `[BOOT1_START, LOADER_START)`, and
  the input seed `FIVE_CORE_SEED_ADDR = 0x6002_0500` sits in M2 RRAM outside
  `[SRAM_BASE, SRAM_TOP)` so it survives `_start`'s 2 MiB SRAM-zeroing loop (`NonSramEq`). The
  writable output mailbox (`FIVE_CORE_RESULT_BASE = 0x6101_0000`,
  `FIVE_CORE_RESULT_ADDR = 0x6101_0004`) sits in Main SRAM disjoint from `boot0`'s `.data`
  `[0x6100_0000, 0x6100_5000)` and stack `[0x611f_0000, 0x6120_0000)`.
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
- **Concrete adversarial witnesses (`10 -> 435`):**
  `fiveCore_from_boot0_real_por_nonvacuous`, `fiveCore_boot0_handoff_witness_10`, and
  `fiveCore_demo_nonvacuous` instantiate `x = 10#32` starting from non-zero dirty power-on BIO/bus
  state (`0xDEAD_BEEF` in all 4 IMEMs, `0xCAFE_BABE` in `imemLatch`, and `0xFFFF_FFFF` / `0xFFFF` /
  `0xBAD0_0BAD` in `pclkSnap`), reaching `a0 = SRAM[0x6101_0004] = 435#32`.

---

## 2. Module Inventory

### Core `FiveCore/` Modules (`13` files, `21,642` LOC, `78` headlines in `bao1x_fivecore.txt`)

| Module | LOC | Headlines | Role |
| :--- | ---: | ---: | :--- |
| [`AmbaBus.lean`](AmbaBus.lean) | `1,438` | `8` | Explicit `Bao1xBusAssumptions` (`A1`–`A6`), exact taped-out M0 BIO address map (`0x5012_4000..0x5012_CFFF`, `bioM0Addr_in_m0`), `AmbaBusState` with sticky `cfgTainted`, per-address FIFO `CanCommit`, word-aligned `isWriteToFifoId` and `isWriteToImemPort`, relational `NextPclkCtrlEnRel` and `SnapOfBioRel`, split `applyRestartReset` + `finishRestart`, total pure-safety `AmbaBusStep`, separated `BusFair`, double-read IMEM soundness (`imem_double_read_exact`, `imem_load_verify_sound`), and regression theorems (`ambaBus_store_sfrCtrl_partialStrb_allows_update`, `ambaBus_restart_clears_fifo_while_active`). |
| [`FiveCoreSpec.lean`](FiveCoreSpec.lean) | `1,098` | `8` | Pure `fiveCoreSpec` (`fiveCoreSpec_10`), RRAM seed (`0x6002_0500`) + Main SRAM result (`0x6101_0004`) mailbox layout, all `4` BIO programs (`25` words, `bioProgs_assemble_exact`, `bioProgs_errata_free`), `1,056`-byte `vexStage1Bytes` (`768`-byte `SignatureInFlash` header with real slot-3 Ed25519ph signature + `jal x0, +0x300` + `47` RV32IM instructions + `25`-word `.rodata`, `vexStage1_sigHeader_valid`, `vexStage1Code_assemble_exact`, `vexStage1Code_decode_exact`, `vexStage1_partition_and_rodata_exact`), coupled `FiveCoreState` / `FiveCoreStep` / `FiveCoreSteps`, and `fiveCoreSteps_of_boot0Steps`. |
| [`FiveCoreBioCoreProofs.lean`](FiveCoreBioCoreProofs.lean) | `1,444` | `7` | Per-core symbolic execution of `bioProg0Words..bioProg3Words` on `BioIsa.Step.stepCore` (`bioProg0_ready_step`, `bioProg0..3_compute_steps`) and `KrakenBridge` arithmetic kernel lifts for Cores 0 and 2 (`bioProg0_mul_kernel_via_kraken`, `bioProg2_mul_kernel_via_kraken`). |
| [`FiveCoreBioIsaProof.lean`](FiveCoreBioIsaProof.lean) | `2,068` | `8` | Arbitrary-interleaving 4-core `BioSystem` invariant (`FiveCoreBioInv`), race-freedom (`fiveCoreBioInv_race_free`), pre-seed/post-seed safety (`fiveCoreBioInv_done_implies_result`), constructive multi-core reachability (`fiveCore_bioSystem_reaches_ready_and_done`), and 4-core necessity (`fiveCore_bioSystem_requires_all_4_cores`). |
| [`FiveCoreVexStage1Step.lean`](FiveCoreVexStage1Step.lean) | `2,391` | `4` | Abstract `BioPipelineContract` and `BioProgressWitness`, universal single-instruction fetch/decode across the `0x6002_0000` trampoline (`vexStage1_fetchDecode_trampoline`) and all `47` Stage-1 instructions (`vexStage1_fetchDecode_at`), and `load_verify` subroutine safety and reachability (`vexStage1_load_verify_safety`, `load_verify_loop_reaches`). |
| [`FiveCoreVexStage1Proof.lean`](FiveCoreVexStage1Proof.lean) | `2,249` | `4` | Full `vexStage1Bytes` safety under hardened `AmbaBusStep` (`fiveCore_vexStage1_safety`, `fiveCore_vexStage1_done_correct`), constructive reachability (`fiveCore_vexStage1_reaches_done`), and `29`-address M0 fabric and `qCramAxiSoc` `p_axi_*` pin bridges (`fiveCore_vexStage1_m0_fabric_bridge`, `fiveCore_vexStage1_m0_pins_bridge`). |
| [`FiveCoreBioImemLoadHw.lean`](FiveCoreBioImemLoadHw.lean) | `1,743` | `8` | `100`-cycle closed-loop IMEM loading of all `25` words on `11,849`-FF `qBioBdma ⊗ BioRams4` from arbitrary power-on SRAM (`qBioBdma_closedLoop_loads_all_4_fiveCore_programs`), cycle-`105` APB readback on `apbx_imem[3]` (`qBioBdma_closedLoop_readback_last_word`), and `Bioram1kx32State -> Imem` bridge. |
| [`FiveCoreBioSliceLift.lean`](FiveCoreBioSliceLift.lean) | `1,888` | `0` | Supporting `1,426`-FF `CoreSlice` bridge (`CoreSliceLocalOrIdleOk`, `CoreSliceStreamOk`, periodic-orbit lift, and `fiveCore_deadbeef_all5_coreSliceStreamOk`) imported by `FiveCoreBioHardwareBridge`. |
| [`FiveCoreBioHardwareBridge.lean`](FiveCoreBioHardwareBridge.lean) | `2,326` | `6` | Chains `100`-cycle `11,849`-FF closed-loop IMEM loading into all `4` `1,202`-FF `qPicoRv32` hardware cores (`qPicoRv32_exec_fiveCore_core0..3`, `fiveCore_hw_imemLoad_and_all4_qPicoRv32_pipeline`, including `133`-FF `PicoFastMul` and `REGISTER_RAM` wait states) and `1,426`-FF `CoreSlice` pipeline (`fiveCore_hw_imemLoad_and_all4_coreSlice_pipeline`); unified `fiveCore_bioHw_nonvacuous` exercises both `qPicoRv32` and `CoreSlice` pipelines directly on `10 -> 435`. |
| [`FiveCoreBoot0Handoff.lean`](FiveCoreBoot0Handoff.lean) | `1,976` | `14` | Closes `BioPipelineContract` / `BioProgressWitness`, defines unified M2 `fiveCoreConcreteDmem` (zeroed 4 KiB OWC bank + RRAM seed), proves `fiveCoreConcreteDmem_imageAccepted_rfc8032` (real RFC 8032 Ed25519ph `ImageAcceptedUnderKey` with zero signature-oracle stub), `NonSramEq` survival (`nonSramEq_preserves_fiveCore_and_owc`), `8`-step `v0.10.0` `boot0::jump_to` (`bao1xBoot0_jumpTo_exec_exact`), direct `Boot0Steps` execution of all `8` `validate_image` / `rust_entry` gates (`fiveCore_boot0_header_and_gates_sound`), end-to-end handoff composition, and `fiveCore_boot0_handoff_witness_10`. |
| [`FiveCoreSiliconBridge.lean`](FiveCoreSiliconBridge.lean) | `803` | `3` | `23,397`-FF (`11,548 + 11,849`) dual-silicon transfer seam parameterized over `Baochip1xSiliconCorrectness` and `BioSiliconStepEquiv` + `BijectiveRMap` (`fiveCore_bioSilicon_loads_all_4_programs`, `fiveCore_bioSilicon_imemLoad_and_all4_cores`, `fiveCore_dual_silicon_transfer`); `fiveCore_dual_silicon_self_nonvacuous` directly invokes `fiveCore_dual_silicon_transfer` on `(fiveCoreVexSelfStep, fiveCoreBioSelfStep)`. |
| [`FiveCoreFromBoot0Entry.lean`](FiveCoreFromBoot0Entry.lean) | `1,792` | `6` | Re-exports `FiveCoreFromBoot0Core` and `FiveCoreBoot0RealTrace`, proves `fiveCore_boot0_entry_to_coreUser_nonBio` (`0x6000_0000 -> 0x6000_2c18`, `1,314` steps), proves the single-execution zero-hypothesis real-POR witness `fiveCore_from_boot0_real_por_nonvacuous` (`10 -> 435`), and retains legacy per-gate witness `fiveCore_from_boot0_entry_nonvacuous`. |
| [`FiveCoreSummary.lean`](FiveCoreSummary.lean) | `426` | `2` | Single-import public entrypoint re-exporting `FiveCore` modules, `FiveCoreBoot0RealTrace`, and `OssBus.RefinesAmbaBus` (`FiveCoreBioSliceLift` transitively via `FiveCoreBioHardwareBridge`), proving substantive `A2`/`A6` discharge (`fiveCore_bus_assumptions_oss_discharged`), `fiveCore_bus_and_firmware_certified`, and zero-hypothesis `fiveCore_demo_nonvacuous`. |

### Real-POR `boot0` Trace & RFC 8032 Ed25519ph Modules (`53` files, `68,690` LOC, `7` headlines in `bao1x_fivecore.txt`)

| Module Group | Files | LOC | Headlines | Representative Modules & Role |
| :--- | ---: | ---: | ---: | :--- |
| RFC 8032 Ed25519ph signature & `COMBOHASH` certs | `8` | `9,772` | `1` | [`FiveCoreBoot0Ed25519Sig.lean`](FiveCoreBoot0Ed25519Sig.lean) (`vexStage1_rfc8032_ed25519ph_valid`), `FiveCoreBoot0Crypto{Certs,Leaf,Wrap}`, `FiveCoreBoot0Slot3{Ch,Nz,NzCore,NzZ}`: FIPS 180-4 SHA-512 prehash/challenge proofs, Curve25519 verification, and slot-3 `COMBOHASH` certificates. |
| Real-POR environment, symbolic execution & frame/avoidance kits | `24` | `30,690` | `0` | `FiveCoreBoot0{RealEnv,Direct,Exec,ByteOps,Carve,CuHelper,DieSled,Loops,Mtvec,P2Helpers,FastProt,FastRx*,RxFrame,AvEngine*,NafAvoid,OuterAvoid,TryFromAv,VerifyAvoid,VerifyCal,VerifyRawTail,VkCopy*}`: constructive `envFinal` MMIO environment, `mtvec` preservation, separation-logic SRAM carving, and `FirstReturnSteps` avoidance lemmas. |
| Early-init POR trace segments (`0x6000_0000 -> 0x6000_44b4`) | `6` | `5,346` | `2` | [`FiveCoreBoot0EarlyTrace.lean`](FiveCoreBoot0EarlyTrace.lean) (`fiveCore_earlyInit_trace`, `fiveCore_earlyInitGlueRun`), `FiveCoreBoot0Early{Snaps,Seg1..Seg4}`: constructive `1,666,159`-step `early_init` trace discharging `EarlyInitGlueRun` and `Boot0NoBioMmio`. |
| Self-check & `erase_secrets` passes 1–2 (`0x6000_44b4 -> 0x6000_5c22`) | `7` | `11,352` | `1` | [`FiveCoreBoot0Sc1Mid.lean`](FiveCoreBoot0Sc1Mid.lean) (`fiveCore_sc1_mid_trace`), `FiveCoreBoot0Sc1{Pre*,NoRev,Erase1,Erase2*}`: constructive `boot0` self-check and first two `erase_secrets` passes. |
| Target `validate_image` slots 0–3, `erase_secrets` pass 3 & top-level real-POR assembly | `8` | `11,530` | `3` | [`FiveCoreBoot0ValSlot3.lean`](FiveCoreBoot0ValSlot3.lean) (`fiveCore_val_slot3_and_erase3_trace`), `FiveCoreBoot0Val{Common,Slot0..Slot2}`, `FiveCoreBoot0Erase3`, [`FiveCoreFromBoot0Core.lean`](FiveCoreFromBoot0Core.lean), [`FiveCoreBoot0RealTrace.lean`](FiveCoreBoot0RealTrace.lean) (`fiveCore_boot0_real_por_run`, `fiveCore_from_boot0_real_por_endToEnd`, `fiveCore_from_boot0_real_por_dual_silicon`): chains all 9 segments across `22.3M+` steps into `Boot0FromEntryToBoot1Run` for symbolic `x`. |

*Note on `audit_axioms --strict-std3` vs. in-file `#guard_msgs`:* All `85` registered headlines in
[`scripts/headlines.d/bao1x_fivecore.txt`](../../../../../../../scripts/headlines.d/bao1x_fivecore.txt)
are checked by `audit_axioms --strict-std3` (with zero non-standard axioms). Top-level theorems
referencing upstream `Baochip1x` `@[csimp]` step functions (`fiveCore_dual_silicon_transfer`,
`fiveCore_dual_silicon_self_nonvacuous`, `fiveCore_from_boot0_entry_dual_silicon`,
`fiveCore_from_boot0_entry_nonvacuous`, `fiveCore_from_boot0_real_por_dual_silicon`,
`fiveCore_from_boot0_real_por_nonvacuous`, and `fiveCore_demo_nonvacuous`) are checked strictly
`[propext, Classical.choice, Quot.sound]` via in-file
`#guard_msgs (whitespace := lax) in #print axioms` guards in `FiveCoreSiliconBridge.lean`,
`FiveCoreFromBoot0Entry.lean`, `FiveCoreBoot0RealTrace.lean`, and `FiveCoreSummary.lean`.

### `OssBus/` Modules (`11` files, `17,300` LOC, `86` headlines in `bao1x_ossbus.txt`)

| Module | LOC | Headlines | Role |
| :--- | ---: | ---: | :--- |
| [`OssBus/Artifacts.lean`](OssBus/Artifacts.lean) | `452` | `6` | `6` upstream public repository/submodule commit pins (`allOssRepoPins`), `20` Yosys `0.65` synthesized gate-level netlist SHA-256 and flop-count pins (`allOssSynthPins`, covering all `9/9` BIO ports plus the 20th flat `1×9` bus), `ossBusEnvDirVar = "BAOCHIP_OSS_BUS_NETLIST_DIR"`, and the `M1`–`M9` RTL bug/quirk catalog (`allOssBusQuirks`). |
| [`OssBus/Ahb2Apb.lean`](OssBus/Ahb2Apb.lean) | `536` | `9` | Cycle-exact, flop-exact `84`-FF Quartz model of Migen `deps/soc_oss/apb.py` (`qAhb2Apb`), read/write transaction lemmas, and mechanized witnesses for quirks `M1`, `M3`, and `M4`. |
| [`OssBus/Axi2Ahb.lean`](OssBus/Axi2Ahb.lean) | `1,794` | `12` | Cycle-exact, flop-exact `2,428`-FF Quartz model of Provartec `deps/axi2ahb/*.v` (`qAxi2Ahb`), reset/write/read proofs, and mechanized witnesses for quirks `M2`, `M5`, and `M6`. |
| [`OssBus/BioChannel.lean`](OssBus/BioChannel.lean) | `2,476` | `10` | Two-clock (`sys_clk`, `p_clk`) Quartz composition `qBioChannel` (`2,842` FF compositional = `330` `axil_cdc` + `2,428` `axi2ahb` + `84` `AHB2APB`; `2,607`-FF Yosys-specialized projection with `235` dead/constant/merged FFs accounted for via `OssAxi2AhbCmdState` `cmdAddr23`/`cmdSize0` and `BioChanDeadBitsInv` `cmdAddr[0] = cmdErr`), reset reachability, CDC payload stability, and single-channel APB refinement. |
| [`OssBus/DaricOssBridge.lean`](OssBus/DaricOssBridge.lean) | `1,723` | `11` | Path 2 open-source Daric replacement bridges: `56`-FF `qOssAhbToApb`, combinational `qApbMux16`, `56`-FF `qOssAhbToApbBioMux` (`apbper[4..12]`), and `83`/`91`-FF `qOssAhbToAhbSyncB0` / `qOssAhbToAhbSync`, plus exact single-transfer read/write theorems. |
| [`OssBus/PxbarCore.lean`](OssBus/PxbarCore.lean) | `1,787` | `7` | Path 1 `axil_crossbar` Quartz models aligned with quirk `M8` (`M_B_REG_TYPE = 0`, `M_R_REG_TYPE = 0`, `prot` pruned): `qOssPxbar1x9Bio` (`2,158` FF), `qOssPxbar2x9Bio` (`3,416` FF), and `qOssPxbar2x15Full` (`4,892` FF). |
| [`OssBus/PxbarLeaves.lean`](OssBus/PxbarLeaves.lean) | `1,898` | `7` | Exact `AmbaBus.decodeBioPort` to `pxbar` slot mapping (`0..8` for `1x9`, `2..10` for `2x15`), read/write channel decomposition (`qOssPxbar2x15Full_step_decomposes`), and inductive idle invariant `Pxbar2x15IdleInv`. |
| [`OssBus/Pxbar.lean`](OssBus/Pxbar.lean) | `2,284` | `2` | Generalized exact BIO routing, zero-crosstalk across all `14` other master ports, strict `RVALID`/`BVALID` response ordering, and post-transaction `Pxbar2x15IdleInv` preservation on `4,892`-FF `qOssPxbar2x15Full` (`qOssPxbar2x15Full_bio_{read,write}_exact`). |
| [`OssBus/RefinesSched.lean`](OssBus/RefinesSched.lean) | `1,204` | `3` | Universal two-clock input-discipline predicates (`PaddedPrefix`, `BioChanCleanWriteSched`, `BioChanCleanReadSched`, `PxbarCleanWriteSched`, `PxbarCleanReadSched`) modeling arbitrary `f_sys : f_p` clock ratios and idle padding. |
| [`OssBus/RefinesPath1.lean`](OssBus/RefinesPath1.lean) | `1,527` | `6` | Universal (`∀ insPre insPost`) `2,842`-FF `qBioChannel` APB write/read refinement (`bioChannel_write_clean_apb`, `bioChannel_read_clean_apb`) plus unpadded and multi-ratio padded inhabitation witnesses. |
| [`OssBus/RefinesAmbaBus.lean`](OssBus/RefinesAmbaBus.lean) | `1,619` | `13` | Universal Path 1 (`ossBioBus_path1_{write,read,trace}_refines_ambaBus`, `ossPath1FabricFaithful_holds`) and Path 2 (`daricOssBridge_path2_{write,read}_refines_ambaBus`, `ossPath2FabricFaithful_holds`) refinement against `AmbaBus.lean` (including `cfgTainted` compatibility), gate-level netlist transfer seams (`OssBusNetlistStepEquiv`, `ossBusNetlist_path{1,2}_refines_ambaBus`), and zero-hypothesis `ossBus_refines_ambaBus_nonvacuous`. |

---

## 3. Conservative AMBA Bus Model and Assumption Ledger (`A1`–`A6`)

[`AmbaBus.lean`](AmbaBus.lean) (`1,438` LOC) models the asynchronous VexRiscv-to-BIO interconnect
against ARM AMBA specifications (AXI4/AXI4-Lite IHI 0022, AHB IHI 0033, APB IHI 0024) and the
taped-out Baochip-1x (`tapeout-a1`) fabric (`cram_axi` -> `p_axi_*` -> Daric AHB/APB -> `bio_bdma`
`apbper[4..12]`, physical range `0x5012_4000..0x5012_CFFF`, proved in `.m0` by `bioM0Addr_in_m0`).

### Explicit Hardware and System Assumption Ledger (`Bao1xBusAssumptions`)

All six assumptions are surfaced in the explicit record `Bao1xBusAssumptions`
(`canonicalBusAssumptionList_count : length = 6`) rather than buried inside transition rules:

| ID | Field | Statement | Discharge Status |
| :--- | :--- | :--- | :--- |
| `A1` | `clockOk` | `bio_bdma` clocks are free-running, synchronous, and CGU-derived with `f_aclk >= 3 * f_pclk` (so `cdc_level_to_pulse` 3-FF synchronizers capture every APB pulse and the 2-FF IMEM synchronizer avoids drop/address-skew corruption), shared gated `hclk = dmaclk`, `iclksubgate[7] = 1` enabled and stable, and synchronous STA capture for `pclk` status latches (`pclkSnap`). Hardware reset defaults CGU dividers to equal frequencies (`1:1`), requiring firmware CGU initialization before the first BIO access. | Explicit system assumption (`Boot0ClockInitProof.lean` verifies `8:1` + `iclksubgate[7] = 1` in `boot0`; Verilator `realistic=True` runs `800/100` MHz `8x >= 3x`, whereas `xsim` runs `100/100` MHz, see `M9`). |
| `A2` | `daricFabricFaithful` | Daric `p_axi_* -> apbper[4..12]` (single-outstanding AXI4-Lite -> AXI-to-AHB bridge + AHB sync-down -> core AHB mux -> core AHB matrix -> peripheral-subsystem AHB sync-down -> peripheral-subsystem AHB matrix -> AHB address demux -> AHB-to-APB bridge with `WB = 0` -> APB mux -> `apbper[4..12]`) delivers each aligned contiguous-strobe VexRiscv beat 1:1 without merging, splitting, duplicating, dropping, aliasing, or `AxPROT`/`HPROT` filtering, with VexRiscv stalling reads while `pendingWrites ≠ 0`. | Discharged substantively for the public open-source BIO-simulation fabrics by `fiveCore_bus_assumptions_oss_discharged` (`OssPath1FabricFaithful ∧ OssPath2FabricFaithful`) and `19/20` live Yosys `0.65` netlists in `tier1/Bao1xOssBusNetlist/`; explicit assumption for taped-out Daric AHB/APB RTL (`cram_axi` `qAxiCrossbar` + `adapter0` stripping `AxCACHE = 0xF` is proved directly in Quartz). |
| `A3` | `soleBioHost` | Firmware/system configuration discipline (not hardware-enforced): NVR core-select enables VexRiscv while holding the alternate CPU core in reset, and other masters capable of reaching `0x5012_4000..0x5012_CFFF` or VexRiscv's M2 SRAM mailbox (main DMA, cryptographic engine, JTAG debug, alternate CPU core, and BIO BDMA) remain quiescent on those regions. | Explicit system assumption (BIO firmware `NoExt` ensures BIO BDMA issues zero external accesses). |
| `A4` | `bioResetOk` | `reset_n` was held low for at least `4` `aclk` and `3` `pclk` cycles before the first BIO access in functional non-test mode (scan/ATPG and BIST reset bypasses inactive), initializing resettable registers (`sfr_dmareq_map = 0`, `sfr_etype = 0`, etc.) and flushing unreset CDC synchronizers; `bioram1kx32`, `imemLatch`, and `pclkSnap` (including unreset FIFO output stage `fdout`) remain unconstrained. | Explicit reset assumption (`AmbaBusState.Init` leaves `pclkSnap`, `fdout`, and `imemLatch` arbitrary). |
| `A5` | `bioFirstEnableBenign` | Reflecting BIO erratum E15: newly enabled or restarted BIO cores have no shared-state side effects and remain unstalled during the `ctl_action_sync -> a_restart` window so synchronous `a_restart` resets `picorv32`, and consecutive `SFR_CTRL` writes are separated by the `cdc_blinded` `ctl_action_sync_ack` recovery window (`>= 4 pclk + 3 aclk`, e.g., at least `2` intervening blocking APB transfers). | Explicit hardware/protocol assumption (`IsEnvBioEvent` blocks `coreStep`/`quantumTick` while `restartActive` is set; Stage-1 separates `SFR_CTRL := 0` and `SFR_CTRL := 0x0FF` by `scrub_poll` and `load_verify`). |
| `A6` | `bioProgramDiscipline` | Tier-1 `bioRefinableInstr`, `NoExt` (`addr[31:28] = 0`, keeping unmodeled Path B external master accesses quiescent), `BioMachine` single-writer FIFO/event freedom including dynamic host-vs-core causal disjointness (preventing same-`aclk` priority drops), and polling discipline avoiding single-cycle `SFR_FLEVEL = 1` FIFO-refill transients without causal event synchronization. | Static firmware obligations discharged by `bioProgs_errata_free` (`fiveCore_bus_assumptions_oss_discharged`); dynamic inter-core race freedom and causal event polling proved in `FiveCoreBioIsaProof` and `FiveCoreVexStage1Proof`. |

### Conservative Mechanisms and Hardening in `AmbaBusState` and `AmbaBusStep`

1. **Per-Address FIFO (`CanCommit`) and Concurrent-Write Guards:**
   Posted `pclk -> aclk` operations (`BusOp.write` and `BusOp.fifoPop`) sit in a flat tagged queue
   `wq : List (Nat × BusOp)`. `CanCommit q i` allows entry `i` to commit whenever no strictly older
   entry shares the same `sameKey` (same word-aligned 32-bit address for `.write`, same `FifoId`
   for `.fifoPop`, false across kinds), permitting arbitrary cross-address, cross-slave, and CDC
   reordering (`canCommit_head` shows the oldest entry is always eligible). In `CommitOpSem`,
   `isWriteToImemPort` and word-aligned `isWriteToFifoId` (`AmbaBus.lean:547`, masking
   `bw.addr &&& ~~~3#32` so sub-word writes targeting a FIFO push word also match) guard against
   concurrent in-flight writes
   to the same core's IMEM page or the same FIFO id (`countP <= 1`), transitioning to havoc (`True`)
   if violated.
2. **Relational `NextPclkCtrlEnRel` and Sticky `cfgTainted` Latch:**
   `AmbaBusState` carries a sticky 1-bit `cfgTainted : Bool` (default `false`; `AmbaBusState.Init`
   requires `cfgTainted = false`). On `AmbaBusStep.store`, `NextPclkCtrlEnRel` updates `pclkCtrlEn`
   to `w.data[3:0]` on aligned full-strobe `SFR_CTRL` writes, leaves it unconstrained (havoc) on
   partial-strobe or sub-word writes hitting the `SFR_CTRL` word (covering APB slaves that ignore
   `PSTRB` and bridges that word-align `PADDR[1:0]`), and latches `storeTaintsCfg w` into
   `cfgTainted`. On `commitOp`, committing any unmodeled or malformed write (`!isModeledBusOp`,
   including non-zero `clkdiv_restart` `SFR_CTRL[11:8] ≠ 0` rejected by `decodeBioWrite`) latches
   `cfgTainted := true`. Once `cfgTainted = true`, `store`, `commitOp`, `refreshPclkSnap`, `load`,
   and `bioStep` (including `.dmaReqSet`) all allow unconstrained havoc transitions while keeping
   `cfgTainted = true` for multi-step post-havoc trace inclusion.
3. **Split Restart Window (`applyRestartReset` + `finishRestart`) and Core 0 `READY` Handshake:**
   Committing `SFR_CTRL` updates `coreEnabled` and opens `restartActive := rst`. While
   `restartActive ≠ 0#4`, `AmbaBusStep.applyRestartReset` may apply core and FIFO reset on any
   nonempty subset `mask` of `restartActive` before `AmbaBusStep.finishRestart` closes
   `restartActive` atomically (`ctl_action_sync_ack`). Core 0 sets `event[1]` (`READY`) as its first
   instruction; polling `event[1]` at `VEX_READY_POLL_PC` (`0x6002_0354`) causally establishes that
   `finishRestart` has closed before VexRiscv pushes the seed `x`.
4. **Unreset `PclkSnap`, `SnapOfBioRel` Event Lag, and Asynchronous `.fifoPop`:**
   `pclkSnap : PclkSnap` (`eventStatus`, `flevel`, `fdout`) carries no reset default. `SFR_RXF*`
   reads return `pclkSnap.fdout fid` (when readable with no pending pop) and post `.fifoPop fid`
   into `wq`. `refreshPclkSnap` uses `SnapOfBioRel`, keeping `flevel`, `fdout`, and
   `eventStatus[23:0]` exact while leaving `eventStatus[31:24]` unconstrained whenever FIFO-level
   event triggers (`fifoEvents ≠ {}`) are configured (conservatively modeling registered
   `aggregated_events[31:24]` lag). `vexStage1Bytes` polls `(SFR_EVENT_STATUS & 3) == 0` at
   `VEX_SCRUB_POLL_PC` (`0x6002_0308`) to synchronize `pclkSnap` before relying on `READY` or `DONE`.
5. **Always-Refreshing Unreset `imemLatch` and Double-Read `load_verify`:**
   `imemLatch : BitVec 32` (`host_mem_rdata`) carries no reset default. Reading a disabled core's
   IMEM word returns `val ∈ {fresh, imemLatch}` and always updates `imemLatch' := fresh`. Two
   consecutive reads (`imem_double_read_exact`) return the exact RAM word regardless of initial
   `imemLatch`, and `imem_load_verify_sound` proves that when `load_verify`'s double-read matches
   `target`, both `RAM[cid][word] = target` and zero pending writes to that word remain in `wq`.
6. **Total Safety, Regression Witnesses, and Separated Liveness:**
   `ambaBus_store_total` and `ambaBus_load_total` prove every BIO-range store and load is enabled
   (zero vacuity). Two regression theorems check the conservative behaviors directly:
   - `ambaBus_store_sfrCtrl_partialStrb_allows_update`: a partial-strobe write (`strb = 0x1`) to
     `HW_BIO_SFR_CTRL` can update `pclkCtrlEn`, latch `cfgTainted = true`, and be read back.
   - `ambaBus_restart_clears_fifo_while_active`: posting and committing `SFR_CTRL (en = 1, rst = 1)`
     followed by `applyRestartReset` and `refreshPclkSnap` reaches a state with `restartActive ≠ 0`
     and `pclkSnap.flevel = 0` (FIFO cleared on `aclk` before `pclk` ack closes `restartActive`).
   Fairness (`BusFair`: `wqDrains`, `restartCloses`, `snapRefreshes`) is separated from pure-safety
   `AmbaBusStep`.

---

## 4. Open-Source BIO-Simulation Bus Verification (`OssBus/` and `tier1/Bao1xOssBusNetlist/`)

To check `AmbaBus.lean` against concrete RTL without access to taped-out Daric interconnect RTL,
[`OssBus/`](OssBus/) models and verifies the two public open-source VexRiscv-to-BIO interconnects
from `github.com/baochip/*` against `AmbaBus.lean` (including `cfgTainted` compatibility).

### Upstream Public Provenance (`OssBus/Artifacts.lean`)

| Repository | Ref / Submodule Path | Pinned Commit | Role |
| :--- | :--- | :--- | :--- |
| `github.com/baochip/baochip-1x` | `oss-sim` | `40a7b05be7688a2217251cc82cfd505146ad7788` | Primary OSS SoC/BIO simulation RTL, Migen builders (`bao_common.py`, `bao_soc.py`), and `oss_ahb_*` bridges |
| `github.com/baochip/vex-sim` | `main` | `8467185d88c6977ac13671538ccf8bf9906b3f70` | Verilator runner (default `--view bao_soc.py`) |
| `github.com/baochip/bio-sim` | `main` | `7e9c9615e1c900c7ddae1c4645a87078b217abc3` | Standalone BIO harness (identical `rtl/axi2ahb/*.v`) |
| `github.com/buncram/verilog-axi` | `baochip-1x/deps/verilog-axi` | `cef527cca80841c2da8fe111a186a557767aebd1` | Alex Forencich `axil_crossbar` / `axil_cdc` / `axil_register` (without ECO 13) |
| `github.com/buncram/migen` | `baochip-1x/deps/migen` | `991c796f804e258baa7a57c8d1307b927d51851d` | Migen FHDL compiler emitting `AHB2APB` (`deps/soc_oss/apb.py`) |
| `github.com/buncram/litex` | `baochip-1x/deps/litex` | `ed2b52efce707f8aef6f93379f692ecec87b4d8d` | LiteX `AXILiteInterface` / `AHBInterface` definitions |

All `20` Yosys gate-level netlist pins in `OssBus/Artifacts.lean` were synthesized with
`Yosys 0.65 (git sha1 b85cad634782fafac275e5f540c056bfacb2b5d2)` targeting
`Cec.Netlist.Cells.genericCellLib`.

### Verified Bus Paths Against `AmbaBus.lean`

- **Path 1 (`bao_soc.py` / `bao_common.py`):** `4,892`-FF `qOssPxbar2x15Full` (`2×15` AXI4-Lite
  peripheral crossbar, BIO slots `2..10`) paired with `9 × 2,842`-FF `qBioChannel` (`330`-FF
  `axil_cdc` + `2,428`-FF `axi2ahb` + `84`-FF `AHB2APB`; Yosys-specialized `2,607`-FF per-port
  `oss_bio_chan*` netlists with `235` constant/dead/merged FFs accounted for via
  `BioChanDeadBitsInv`). `ossBioBus_path1_write_refines_ambaBus`,
  `ossBioBus_path1_read_refines_ambaBus`, and `ossBioBus_path1_trace_refines_ambaBus` prove
  universal (`∀`) refinement over arbitrary wait counts `w`, arbitrary non-target responses on the
  other `14` crossbar ports, and arbitrary asynchronous two-clock `PaddedPrefix` schedules,
  discharging `OssPath1FabricFaithful` (`A2`).
- **Path 2 (`rtl/modules/amba/rtl/oss_ahb_*.sv` + `apb_mux`):** `91`-FF `qOssAhbToAhbSync`
  (`BURST = 1`; plus `83`-FF `BURST = 0`) paired with `56`-FF `qOssAhbToApbBioMux`
  (`oss_ahb_to_apb` + 1-to-16 `apb_mux` routing `apbper[4..12]`).
  `daricOssBridge_path2_write_refines_ambaBus` and `daricOssBridge_path2_read_refines_ambaBus`
  prove universal refinement across all `9` BIO ports with zero `M1`–`M6` quirks, discharging
  `OssPath2FabricFaithful` (`A2`).
- **Gate-Level Transfer Seams and Live Tier-1 Closure (`tier1/Bao1xOssBusNetlist/`):**
  `ossBusNetlist_path1_refines_ambaBus` and `ossBusNetlist_path2_refines_ambaBus` lift any verified
  `OssBusNetlistStepEquiv` netlist equivalence theorem directly into `AmbaBus.lean` refinement. In
  opt-in Tier-1
  [`tier1/Bao1xOssBusNetlist/OssBusLiveRefinesAmbaBus.lean`](../../../../../../../tier1/Bao1xOssBusNetlist/OssBusLiveRefinesAmbaBus.lean),
  all `19/20` individual/subsystem Yosys `0.65` netlists (`37,049` verified flip-flops across all
  `9/9` BIO ports `sfr`, `imem0..3`, `fifo0..3`) and `8/8` structurally linked negative-control
  mutants (`oss_mutant_nonequiv_linked`, exact 1-bit output-0 flip `l1 ^^^ 1` of verified `origSb`,
  `rc = 10` SAT) are verified live (`18/19` netlists via all `5` verified x86-64 JIT images
  `NativeHmacHkdf.sha256HashProc`, `NativeWordAig.modWordToMiterCheckProc`,
  `NativeElabAig.{elabAigCheckProc, elabToMiterCheckProc}`,
  `NativeVerilogSpan.verilogSpanCheckProc`, `Tier1.Host.CecX64.cecProc`, plus
  `ahb2apb_bio_sfr_gl.v` (`84` FF) via direct in-kernel `ElabNetlist` + `2` JIT images
  `sha256HashProc` and `cecProc`, `3` `_native_obs`, no `VSP1`; `imgs = 5`, `flat = 0`, `118`
  pinned `_native_obs`, zero open netlist-linkage hypotheses), establishing:
  - `Live.synthesized_oss_path1_refines_ambaBus` (`∀ port : BioPort`): `oss_pxbar_2x15_full_gl.v`
    (`4,892` FF) + the matching per-port `2,607`-FF `oss_bio_chan*` netlist across all `9/9` BIO
    ports refining `AmbaBus.lean` under `Pxbar2x15IdleInv` and `BioChanIdleInv` /
    `BioChanDeadBitsInv`.
  - `Live.synthesized_oss_path2_refines_ambaBus` (`∀ port : BioPort`):
    `oss_ahb_to_ahb_sync_b1_gl.v` (`91` FF) + `oss_ahb_to_apb_bio_mux_gl.v` (`56` FF) refining
    `AmbaBus.lean` across all `9/9` `BioPort`s.
  - `Live.synthesized_oss_bus_refines_ambaBus_nonvacuous`: zero-hypothesis live witness stepping the
    Yosys `0.65` `ElabAigWire` circuits across chained 4-operation `.imem 0` and `.sfr` write/read
    sequences into `AmbaBusStep`.
  - `Live.oss_bus_all_19_netlists_verified` and `Live.oss_bus_refines_all_verified` (`118` pinned
    `_native_obs`).
  - The 20th pin in `OssBus/Artifacts.lean` (`oss_bio_bus_1x9_gl.v`, `25,397`-FF flat combined
    `1×9` bus) is not flat-CEC-verified as one `QSeqModule`; see
    [`tier1/Bao1xOssBusNetlist/README.md`](../../../../../../../tier1/Bao1xOssBusNetlist/README.md)
    for the per-netlist ledger and exact trust boundaries.

### Open-Source RTL Bugs and Quirks (`M1`–`M9`, `OssBus/Artifacts.lean`)

The Quartz models in `OssBus/` preserve the observed upstream RTL behavior (including bugs) rather
than idealizing it, and include mechanized witness theorems for `M1`–`M6`:

| Code | Location | Kind | Behavior & Impact on `AmbaBus.lean` |
| :--- | :--- | :--- | :--- |
| `M1` | `axil_ahb_adapter.py:142,164`, `apb.py:38-44,66,78` | RTL bug (`ahb2Apb_quirk_m1_hsize1_pstrb`) | `AWSIZE`/`ARSIZE` drives `log2_int(32) = 5` truncated to `2'b01` (16-bit); `AHB2APB` emits `PSTRB = 4'b0011` (`pstrb[3:2]` constant zero) on both writes and reads. Benign for `bio_bdma` (all 32 data bits pass intact, `ALEN = 0`, `bio_bdma` ignores `PSTRB`). |
| `M2` | `axi2ahb_wr_fifo.v:46` | RTL bug (`axi2Ahb_quirk_m2_ignores_wstrb`) | `WSTRB` is declared and ignored; partial-strobe writes execute as full 32-bit writes. Covered conservatively by `AmbaBus.lean` (`NextPclkCtrlEnRel` and `CommitOpSem` havoc `w.strb ≠ 0xF#4` and latch `cfgTainted`). |
| `M3` | `apb.py:86-96` | APB protocol violation (`ahb2Apb_quirk_m3_read_phantom_psel`) | `DATA-PHASE-READ` omits clearing `psel`, emitting a 1-cycle `PSEL = 1, PENABLE = 0` phantom SETUP phase before IDLE. Benign for `bio_bdma`, which gates actions on `psel & penable`. |
| `M4` | `apb.py:109-115` | APB protocol violation (`ahb2Apb_quirk_m4_write_ignores_pready`) | `DATA-PHASE-WRITE2` ignores `pready` and terminates after 1 ACCESS cycle; `ahb.resp` drops before `HREADY = 1`. Benign for `bio_bdma`, whose 9 APB ports tie `pready = 1, pslverr = 0`. |
| `M5` | `axi2ahb_wr_fifo.v:121-131` | RTL bug (`axi2Ahb_quirk_m5_resp_full_drops_bvalid`) | 1-entry `resp_fifo.full` is unconnected; a second finishing AHB write while `BREADY = 0` silently drops `BVALID`. Unreachable behind 1-outstanding `axil_cdc_wr`. |
| `M6` | `axi2ahb_cmd.v:143`, `{wr,rd}_fifo.v` | RTL bug (`axi2Ahb_quirk_m6_cmd_pop_clears_err`) | `cmd_fifo` pops in AHB address phase before data-phase `cmd_err`/`cmd_id` sampling. Benign on aligned 32-bit accesses (`cmd_err = 0`, `AID = 0`); unaligned accesses havoc in `AmbaBus.lean`. |
| `M7` | `AmbaBus.lean` (`pclkCtrlEn`) vs. independent WR/RD paths | Compositional precondition | `pxbar`, `axil_cdc`, and `axi2ahb` do not order an AR read behind an in-flight AW+W write. Sound with `AmbaBus.lean` because `cram_axi` `DbusAxi.haltWhen` stalls AR while `pendingWrites ≠ 0`, `adapter0` waits for `p_axi_bvalid`, and `qBioChannel` asserts `BVALID` strictly after APB ACCESS updates `sfr_ctrl`. |
| `M8` | `axil_crossbar.v:165-167,217-218` | Wiring quirk | `axil_crossbar.v` omits forwarding `M_*_REG_TYPE`, leaving master B/R register slices bypassed (`M_B = 0`, `M_R = 0`). Modeled 1:1 in `PxbarCore.lean`. |
| `M9` | `bao_soc.py:368-370,523-537`, `apb.py:45,58-59` | Sim configuration note | Verilator `realistic=True` runs `f_aclk = 800 MHz`, `f_pclk = 100 MHz` (`8x >= 3x`, satisfying `A1`); `xsim` runs `100/100 MHz` (violating `A1`). `AHB2APB` masks `addr[31:24]` (safe behind `pxbar`) and leaves `ahb.sel = 0`. |

---

## 5. What Is Proved vs. Not Proved and Explicit Boundaries

### Proved in Tier-0 (`<= std3`, `85 + 86 = 171` registered headlines) and Tier-1 (`118` pinned `_native_obs`)

- **Zero-hypothesis real POR `0x6000_0000 -> 0x6002_0000 -> VEX_DONE_PC` (`FiveCoreBoot0RealTrace`, `FiveCoreBoot0Ed25519Sig`, `FiveCoreFromBoot0Entry`, `FiveCoreBoot0Handoff`):**
  Constructive inhabitation of `Boot0FromEntryToBoot1Run envFinal x (fiveCoreRealBootEntryState x)
  stBoot1` for arbitrary symbolic `x : BitVec 32` across the continuous `22.3M+`-step POR execution
  of `v0.10.0` `bao1x-boot0.img` (`fiveCore_boot0_real_por_run`: `early_init` `1,666,159` steps +
  `mtvec` preservation, `boot0` self-check + `erase_secrets` passes 1–2, `validate_image` slots
  0–2 rejection & slot 3 RFC 8032 Ed25519ph `verify_prehashed` acceptance under
  `vexStage1_rfc8032_ed25519ph_valid`, `erase_secrets` pass 3 `SecretsWipedStrongSpec ∧
  SecretsWipedSpec`, `jump_to(BOOT1_START)`), composed with `vexStage1Bytes`, hardened `AmbaBusStep`,
  and all `4` BIO cores to `VEX_DONE_PC` (`0x6002_0384`) with `a0 = SRAM[0x6101_0004] =
  fiveCoreSpec x` (`fiveCore_from_boot0_real_por_endToEnd`,
  `fiveCore_from_boot0_real_por_dual_silicon`), universal post-`BOOT1_START` adversarial safety,
  all-4-BIO-cores necessity, and the zero-hypothesis single-execution witness
  `fiveCore_from_boot0_real_por_nonvacuous` (`10 -> 435` from dirty BIO/bus reset state).
- **Hardware bridges, dual-silicon transfer, and substantive assumption discharge (`FiveCoreVexStage1Proof`, `FiveCoreBioImemLoadHw`, `FiveCoreBioHardwareBridge`, `FiveCoreSiliconBridge`, `FiveCoreSummary`):**
  `29`-address M0 fabric and `qCramAxiSoc` `p_axi_*` pin bridges; `100`-cycle closed-loop IMEM load
  of all `25` words and cycle-`105` APB readback on `11,849`-FF `qBioBdma ⊗ BioRams4` (and any
  certified `bioSiliconStep`); unified `fiveCore_bioHw_nonvacuous` exercising both `1,202`-FF
  `qPicoRv32` and `1,426`-FF `CoreSlice` 4-core hardware pipelines (including `133`-FF `PicoFastMul`
  and `REGISTER_RAM` wait states); `23,397`-FF dual-silicon transfer (`fiveCore_dual_silicon_transfer`,
  directly invoked inside `fiveCore_dual_silicon_self_nonvacuous`, plus
  `fiveCore_from_boot0_real_por_dual_silicon`); and substantive `A2`/`A6` assumption discharge
  (`fiveCore_bus_assumptions_oss_discharged`).
- **Open-source BIO-simulation bus refinement (`OssBus/` + `tier1/Bao1xOssBusNetlist/`):**
  Universal Path 1 (`4,892`-FF `qOssPxbar2x15Full` + `9 × 2,842`-FF `qBioChannel`) and Path 2
  (`91`-FF `qOssAhbToAhbSync` + `56`-FF `qOssAhbToApbBioMux`) refinement against `AmbaBus.lean`
  (with `cfgTainted` compatibility), mechanized `M1`–`M6` quirk witnesses, gate-level transfer
  seams, constructive non-vacuity (`ossBus_refines_ambaBus_nonvacuous`), and opt-in Tier-1 live
  x86-64 JIT netlist equivalence across `19/20` synthesized netlists (`37,049` FFs covering all
  `9/9` BIO ports; `18/19` 5-image + `ahb2apb_bio_sfr_gl.v` 2-image), `8/8` linked mutants, and
  live chained `ElabAigWire` non-vacuity (`Live.synthesized_oss_path{1,2}_refines_ambaBus`,
  `Live.synthesized_oss_bus_refines_ambaBus_nonvacuous`, `Live.oss_bus_refines_all_verified`).

### Explicit Hypotheses and Open Boundaries (Not Proved)

1. **ISA-level `boot0` execution environment and developer-key signing slot (`FiveCoreBoot0RealTrace`, `FiveCoreBoot0Ed25519Sig`):**
   - `fiveCore_boot0_real_por_run` constructively discharges `Boot0FromEntryToBoot1Run` for a
     concrete non-BIO MMIO environment `envFinal : MmioEnv 32` modeling the external M0 peripherals
     (`DUART`, `Timer0`, `SYSCTRL` PLL lock, and the `COMBOHASH` SHA-512 accelerator) at the
     `Kraken.RISCV.MmioByteSteps` ISA level rather than stepping `22.3M+` gate-level cycles of
     `VexRiscv` + external M0 hardware (see [`../Boot0/README.md`](../Boot0/README.md) for the
     M-mode ISA-to-RTL refinement boundary).
   - `vexStage1Bytes` carries a real RFC 8032 Ed25519ph signature under the public burned-in
     developer key (`Slot 3`, `"dev "`), exercising slots 0–2 rejection, slot-3 acceptance, and
     developer `erase_secrets` (`SecretsWipedStrongSpec ∧ SecretsWipedSpec`); zero private key
     material is stored in the repository.
   - The parametric entry theorems (`fiveCore_from_boot0_entry_endToEnd`,
     `fiveCore_from_boot0_entry_dual_silicon`) continue to accept an arbitrary `Boot0FromEntryToBoot1Run`,
     and `fiveCore_from_boot0_entry_nonvacuous` remains as a legacy post-`_start` per-gate witness.
2. **Conservative AMBA bus assumptions (`Bao1xBusAssumptions` `A1`–`A6`):**
   Taped-out Daric SoC AHB/APB interconnect RTL (AXI-to-AHB bridge + AHB sync-down -> core AHB
   mux/matrix -> peripheral AHB sync-down/matrix -> AHB address demux -> AHB-to-APB bridge with
   `WB = 0` -> APB mux -> `apbper[4..12]`) is not gate-level refined; `AmbaBus` conservatively
   abstracts it under explicit assumptions `A1`–`A5` (`A6` static obligations are discharged by
   `bioProgs_errata_free`, and `A2` is discharged for the public `oss-sim` buses by `OssBus/` +
   `tier1/Bao1xOssBusNetlist/`).
3. **Path 1 compositional boundary (separate `pxbar` and per-port `qBioChannel` vs. flat `25,397`-FF module):**
   `ossBioBus_path1_*`, `ossBusNetlist_path1_refines_ambaBus`, and live
   `Live.synthesized_oss_path1_refines_ambaBus` compose `qOssPxbar2x15Full` (`4,892` FF) and each
   of the `9` per-port `qBioChannel` (`2,842` / `2,607` FF) netlists as separate modules matched by
   `(addr, data, port)` (with `10` zero-fanout LiteX Endpoint framing pins explicitly allowlisted in
   `OssBusRefinesBridge.lean`) rather than modeling and CEC-verifying the 20th pinned flat
   `25,397`-FF `QSeqModule` (`oss_bio_bus_1x9_gl.v`).
4. **No full simultaneous 4-core hardware interleaving (`qBioBdma ⊑ BioSystem`):**
   Simultaneous 4-core whole-block hardware interleaving refinement
   `(qBioBdma ⊗ BioRams4) ⊑ BioSystem` is **not proved**. Part 1 loads all `25` IMEM words across
   all `4` cores on `11,849`-FF `qBioBdma` / `bioSiliconStep ⊗ BioRams4`, Part 2 executes each of
   the `4` cores on `1,202`-FF `qPicoRv32` and `1,426`-FF `CoreSlice` hardware over shared
   `BioSharedState`, and `FiveCoreBioIsaProof` proves arbitrary 4-core interleaving at the
   `BioSystem` ISA level.
5. **Reflexive Tier-0 witnesses vs. opt-in Tier-1 live netlist CEC and `VSP1` TCB:**
   Tier-0 `fiveCore_dual_silicon_self_nonvacuous`, `fiveCore_demo_nonvacuous`, and
   `fiveCore_from_boot0_real_por_nonvacuous` check joint dual-silicon satisfiability using
   bit-packed Quartz self-step functions (`fiveCoreVexSelfStep`, `fiveCoreBioSelfStep`).
   Independent live gate-level netlist equivalence lives in opt-in Tier-1:
   [`tier1/Bao1xNetlist/`](../../../../../../../tier1/Bao1xNetlist/README.md) (`11,548`-FF
   [`vex-labeled-redacted-clean.v`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v),
   SHA-256 `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`),
   [`tier1/Bao1xBioNetlist/`](../../../../../../../tier1/Bao1xBioNetlist/README.md) (`11,849`-FF
   [`bio-labeled-redacted.v`](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/bio-labeled-redacted.v),
   SHA-256 `8c50c892313ad792b16270250478fd12828018a61ac608c5a70a52167a01c483`), and
   [`tier1/Bao1xOssBusNetlist/`](../../../../../../../tier1/Bao1xOssBusNetlist/README.md) (`19/20`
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

# Audit all 85 FiveCore headlines and 86 OssBus headlines strictly <= std3
lake build audit_axioms
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bao1x_fivecore\n'; cat scripts/headlines.d/bao1x_fivecore.txt)
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bao1x_ossbus\n'; cat scripts/headlines.d/bao1x_ossbus.txt)

# Fetch the public upstream Vex and BIO gate-level netlists externally (not committed to git)
LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh
LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/fetch_bio_netlist.sh
```

See [`../../README.md`](../../README.md) for the broader Baochip-1x directory map,
[`../../Bio/README.md`](../../Bio/README.md) for the BIO subsystem stack, and
[`tier1/Bao1xOssBusNetlist/README.md`](../../../../../../../tier1/Bao1xOssBusNetlist/README.md)
for Tier-1 Yosys `0.65` OSS bus netlist verification.
