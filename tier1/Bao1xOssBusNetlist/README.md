# `tier1/Bao1xOssBusNetlist`: Open-Source BIO-Simulation Bus Tier-1 Netlist Equivalence

This directory (`24` `.lean` files, `7,273` LOC, plus [`synth_oss_bus.sh`](synth_oss_bus.sh), `617`
LOC; built via [`../lakefile.toml`](../lakefile.toml)) holds the Tier-1 fail-closed netlist loader,
pure `<= std3` linkage core, CI-safe self-test, and opt-in x86-64 JIT equivalence drivers checking
Yosys `0.65` gate-level netlists of the public open-source Baochip-1x BIO-simulation interconnects
against the Tier-0 Quartz models and universal `AmbaBus` transfer seams in
[`LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/OssBus/`](../../LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/README.md).

---

## External Yosys `0.65` Netlist Policy

No synthesized `.v` or `.sv` netlists are committed to git. All `20` pinned gate-level netlists are
reproducible locally from public upstream `github.com/baochip/baochip-1x` (`oss-sim` @
`40a7b05be7688a2217251cc82cfd505146ad7788`, with submodules `deps/verilog-axi` `cef527cca`,
`deps/migen` `991c796f8`, and `deps/litex` `ed2b52efc`) using
`Yosys 0.65 (git sha1 b85cad634782fafac275e5f540c056bfacb2b5d2)` targeting
`Cec.Netlist.Cells.genericCellLib` via [`synth_oss_bus.sh`](synth_oss_bus.sh).

- **Lookup and fail-closed validation (`OssBusNetlistLocate`):** Reads strictly from
  `$BAOCHIP_OSS_BUS_NETLIST_DIR/<fileName>` (matching `Artifacts.ossBusEnvDirVar =
  "BAOCHIP_OSS_BUS_NETLIST_DIR"` in
  [`OssBus/Artifacts.lean`](../../LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/OssBus/Artifacts.lean)),
  failing closed when the variable is unset or empty, when `<fileName>` is not pinned in
  `allOssSynthPins`, or when the byte size or pure-Lean SHA-256 digest differs. Live Tier-1 proof
  modules additionally attest each loaded buffer in-process with verified x86-64
  `NativeHmacHkdf.sha256HashProc`.
- **`19/20` pinned netlists verified live (`37,049` verified FFs across all `9/9` BIO ports):**
  `OssBus/Artifacts.lean` pins `20` synthesized netlists (`allOssSynthPins_count : length = 20`).
  All `19` individual and subsystem netlists — covering the `3` Path 1 channel leaves, all `9/9`
  per-port dual-clock Path 1 BIO channels (`sfr`, `imem0..3`, `fifo0..3` over
  `0x5012_4000..0x5012_CFFF`), all `3` `pxbar` crossbars (`1×9`, `2×9`, `2×15`), and all `4` Path 2
  Daric OSS bridges — are verified live together with `8/8` structurally linked negative-control
  mutants (`rc = 10` SAT): `18/19` netlists run all `5` verified x86-64 JIT images (including
  `VSP1`), while `ahb2apb_bio_sfr_gl.v` (`84` FF, `OssBusLiveLeafCec.lean`) uses direct in-kernel
  `ElabNetlist` lowering with `2` verified x86-64 JIT images (`NativeHmacHkdf.sha256HashProc` and
  `Tier1.Host.CecX64.cecProc`, `3` `_native_obs`, no `VSP1`). The 20th pin
  (`oss_bio_bus_1x9_gl.v`, `25,397`-FF flat combined `1×9` bus, generated only with
  `--with-flat-bus`) is not flat-CEC-verified as a single `QSeqModule`; Path 1 instead verifies
  `oss_pxbar_2x15_full_gl.v` (`4,892` FF) and all `9` per-port `oss_bio_chan*` netlists (`2,607` FF
  each) separately and composes them in `OssBusLiveRefinesAmbaBus`.

### Live Verification Ledger Across All `20` Pinned Netlists (`19/19` Individual/Subsystem Verified = `37,049` FFs + `8/8` Linked Mutants)

Where recorded, timings report measured `(prep / emit / cec)` wall-clock durations from live x86-64
JIT runs (`18/19` netlists via all `5` verified images + `ahb2apb_bio_sfr_gl.v` via direct
in-kernel `ElabNetlist` and `2` verified images; `imgs = 5`, `flat = 0`, `118` total pinned
`_native_obs` in `Live.oss_bus_refines_all_verified`):

| Synthesized File | FFs (Map) | Bytes | Miter / Port Scope | Live CEC & Linked Mutant | Recorded Timing |
| :--- | :--- | ---: | :--- | :--- | :--- |
| `ahb2apb_bio_sfr_gl.v` | `84` (bij) | `26,849` | `G=841, O=173, merges=52, maxCone=80` | UNSAT `rc=20` + linked mutant `rc=10` | `49.2s / 114.9s / 0.9s` (cold) |
| `axil_cdc_gl.v` (dual-clk) | `322/330` (proj) | `92,914` | `G=4494, O=474, merges=164, maxCone=35` | UNSAT `rc=20` + linked mutant `rc=10` | `1.4s / 10.0s / 8.1s` |
| `axi2ahb_gl.v` | `2,428` (bij) | `1,024,594` | `G=35675, O=2550, merges=2429, maxCone=390` | UNSAT `rc=20` + linked mutant `rc=10` | `53.1s / 84.6s / 17.9s` |
| `oss_bio_chan_gl.v` (`.sfr`, dual-clk) | `2,607/2,842` (proj) | `1,137,643` | `base=0x124000`; `G=53468, O=2700, merges=2453, maxCone=401` | UNSAT `rc=20` + linked mutant `rc=10` | `57.8s / 65.1s / 30.6s` |
| `oss_bio_chan_imem0_gl.v` (dual-clk) | `2,607/2,842` (proj) | `1,138,210` | `base=0x125000` (`.imem 0`, `BioChanDeadBitsInv`) | UNSAT `rc=20` | *(5-image live pass)* |
| `oss_bio_chan_imem1_gl.v` (dual-clk) | `2,607/2,842` (proj) | `1,136,885` | `base=0x126000` (`.imem 1`, `BioChanDeadBitsInv`) | UNSAT `rc=20` | *(5-image live pass)* |
| `oss_bio_chan_imem2_gl.v` (dual-clk) | `2,607/2,842` (proj) | `1,137,342` | `base=0x127000` (`.imem 2`, `BioChanDeadBitsInv`) | UNSAT `rc=20` | *(5-image live pass)* |
| `oss_bio_chan_imem3_gl.v` (dual-clk) | `2,607/2,842` (proj) | `1,136,909` | `base=0x128000` (`.imem 3`, `BioChanDeadBitsInv`) | UNSAT `rc=20` | *(5-image live pass)* |
| `oss_bio_chan_fifo0_gl.v` (dual-clk) | `2,607/2,842` (proj) | `1,136,971` | `base=0x129000` (`.fifo 0`, `BioChanDeadBitsInv`) | UNSAT `rc=20` | *(5-image live pass)* |
| `oss_bio_chan_fifo1_gl.v` (dual-clk) | `2,607/2,842` (proj) | `1,136,461` | `base=0x12A000` (`.fifo 1`, `BioChanDeadBitsInv`) | UNSAT `rc=20` | *(5-image live pass)* |
| `oss_bio_chan_fifo2_gl.v` (dual-clk) | `2,607/2,842` (proj) | `1,136,834` | `base=0x12B000` (`.fifo 2`, `BioChanDeadBitsInv`) | UNSAT `rc=20` | *(5-image live pass)* |
| `oss_bio_chan_fifo3_gl.v` (dual-clk) | `2,607/2,842` (proj) | `1,136,079` | `base=0x12C000` (`.fifo 3`, `BioChanDeadBitsInv`) | UNSAT `rc=20` | *(5-image live pass)* |
| `oss_ahb_to_apb_gl.v` | `56` (bij) | `15,995` | `G=552, O=149, merges=59, maxCone=45` | UNSAT `rc=20` + linked mutant `rc=10` | `38.5s / 59.2s / 1.9s` (cold) |
| `oss_ahb_to_apb_bio_mux_gl.v` | `56` (bij) | `79,106` | `G=3243, O=160, merges=76, maxCone=238` | UNSAT `rc=20` + linked mutant `rc=10` | `1.2s / 2.8s / 4.5s` |
| `oss_ahb_to_ahb_sync_b0_gl.v` | `83` (bij) | `24,930` | `G=926, O=199, merges=83, maxCone=74` | UNSAT `rc=20` | `0.7s / 3.2s / 0.04s` |
| `oss_ahb_to_ahb_sync_b1_gl.v` | `91` (bij) | `28,407` | `G=1055, O=207, merges=93, maxCone=91` | UNSAT `rc=20` + linked mutant `rc=10` | `0.8s / 2.6s / 3.5s` |
| `oss_pxbar_1x9_bio_gl.v` | `2,158` (bij) | `1,253,443` | `G=27474, O=3144, merges=1202, maxCone=372` | UNSAT `rc=20` | `44.9s / 68.9s / 1.0s` |
| `oss_pxbar_2x9_bio_gl.v` | `3,416` (bij) | `2,533,731` | `G=58762, O=4443, merges=2388, maxCone=2572` | UNSAT `rc=20` | `59.6s / 58.5s / 1.3s` |
| `oss_pxbar_2x15_full_gl.v` | `4,892` (bij) | `3,766,090` | `G=87709, O=6549, merges=3274, maxCone=4066` | UNSAT `rc=20` + linked mutant `rc=10` | `59.6s / 64.3s / 189.3s` |
| `oss_bio_bus_1x9_gl.v` *(20th pin)* | `25,397` *(flat)* | `12,039,684` | *(not flat-CEC'd)* | Pinned in `Artifacts.lean`; Path 1 verified compositionally | — |

---

## Module and Lake Target Inventory (`24` `.lean` Modules, `7,273` LOC + `synth_oss_bus.sh`)

| Module | LOC | Lake Target (`tier1/lakefile.toml`) | CI Default | External Netlist | Trust Level | Role |
| :--- | ---: | :--- | :--- | :--- | :--- | :--- |
| [`OssBusNetlistLocate.lean`](OssBusNetlistLocate.lean) | `114` | `Bao1xOssBusNetlist` (lib) | Yes | No (lib) | Pure `IO` | Fail-closed `$BAOCHIP_OSS_BUS_NETLIST_DIR` loader with byte-size and pure-Lean SHA-256 verification against all `20` `allOssSynthPins`. |
| [`OssBusNetlistTest.lean`](OssBusNetlistTest.lean) | `84` | `oss_bus_netlist_test` (exe) | Opt-in build (CI-safe run) | Optional | Pure `IO` | Self-test checking all `20` pins, fail-closed rejection on unknown/short/corrupt/unset inputs, and optional live checks across all `12` Path 1 channel netlists. |
| [`OssBusChanCommon.lean`](OssBusChanCommon.lean) | `637` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` + `MetaM` | Shared host-image-free lifting lemmas and Yosys `0.65` `.Q(...)` net-name alignment helpers for Path 1 channel netlists. |
| [`OssBusWordPkgsChan.lean`](OssBusWordPkgsChan.lean) | `513` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` | Kernel-checked modular `W2AG` v1 packages for all `4` Path 2 bridges + `qAxilCdc`, `qAxi2Ahb`, `qBioChannel` (`.sfr`), plus `AxilCdcClkModeInv` / `BioChanDeadBitsInv` preservation. |
| [`OssBusWordPkgsChanPorts.lean`](OssBusWordPkgsChanPorts.lean) | `347` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` | Kernel-checked modular `W2AG` v1 packages for the `8` remaining Path 1 BIO ports (`.imem 0..3`, `.fifo 0..3`) plus uniform `bioChanPortCert (port : BioPort)`. |
| [`OssBusWordPkgsPx1x9.lean`](OssBusWordPkgsPx1x9.lean) | `154` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` | Shared `pxbar` leaf `ModWordFn` definitions and kernel-checked `W2AG` package `pxbar1x9Cert` (`2,158` FF). |
| [`OssBusWordPkgsPx2x9.lean`](OssBusWordPkgsPx2x9.lean) | `129` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` | Kernel-checked modular `W2AG` package `pxbar2x9Cert` (`3,416` FF). |
| [`OssBusWordPkgsPx2x15.lean`](OssBusWordPkgsPx2x15.lean) | `129` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` | Kernel-checked modular `W2AG` package `pxbar2x15Cert` (`4,892` FF). |
| [`OssBusWordPkgs.lean`](OssBusWordPkgs.lean) | `19` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` | Umbrella re-exporting all modular `OssModWordCert` certificates across all `9` BIO ports, crossbars, and Path 2 bridges. |
| [`OssBusRefinesBridge.lean`](OssBusRefinesBridge.lean) | `442` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` | Host-image-free bridges lifting verified `cecProc` miters into `OssBusNetlistStepEquiv`, `pxbar` alignment helpers, and shared fail-closed 10-pin zero-fanout LiteX Endpoint allowlist (`bioChanPiMap`). |
| [`OssBusProjHelpers.lean`](OssBusProjHelpers.lean) | `570` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` | Pure `<= std3` projected bit-offset lemmas connecting `AxilCdcClkModeInv` (`322/330`) and `BioChanDeadBitsInv` (`2,607/2,842`) into `mwwRootInSt_proj_of_slice`. |
| [`OssBusZeroGap.lean`](OssBusZeroGap.lean) | `1,568` | `Bao1xOssBusZeroGapCore` (lib) | Opt-in build (CI-safe) | No | `<= std3` + `MetaM` | Pure `<= std3` bijective, projected, and structurally linked mutant (`oss_mutant_nonequiv_linked`) composition theorems plus reusable 5-image `MetaM` drivers. |
| [`OssBusLiveLeafCec.lean`](OssBusLiveLeafCec.lean) | `356` | `Bao1xOssBusLiveChanCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Live x86-64 CEC for `ahb2apb_bio_sfr_gl.v` (`84` FF, direct in-kernel `ElabNetlist` + `2` JIT images `sha256`/`cec`, `3` `_native_obs` + mutant, no `VSP1`) and dual-clock `axil_cdc_gl.v` (`322/330` FF, `5` JIT images + mutant). |
| [`OssBusLiveAxi2AhbCec.lean`](OssBusLiveAxi2AhbCec.lean) | `141` | `Bao1xOssBusLiveChanCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Live 5-image x86-64 CEC for `axi2ahb_gl.v` (`2,428` FF + mutant). |
| [`OssBusLiveBioChanCec.lean`](OssBusLiveBioChanCec.lean) | `90` | `Bao1xOssBusLiveChanCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Live 5-image x86-64 CEC for dual-clock `.sfr` channel `oss_bio_chan_gl.v` (`2,607/2,842` FF + mutant). |
| [`OssBusLiveChanCec.lean`](OssBusLiveChanCec.lean) | `54` | `Bao1xOssBusLiveChanCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Umbrella re-exporting the `3` core Path 1 channel live CEC modules (`4` netlists + `4` mutants). |
| [`OssBusLiveBioChanImemCec.lean`](OssBusLiveBioChanImemCec.lean) | `120` | `Bao1xOssBusLiveBioChanImemCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `24` `_native_obs` | Live 5-image x86-64 CEC for all `4` BIO IMEM channels `oss_bio_chan_imem{0..3}_gl.v` (`2,607/2,842` FF each, `0x125000..0x128000`). |
| [`OssBusLiveBioChanFifoCec.lean`](OssBusLiveBioChanFifoCec.lean) | `120` | `Bao1xOssBusLiveBioChanFifoCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `24` `_native_obs` | Live 5-image x86-64 CEC for all `4` BIO FIFO channels `oss_bio_chan_fifo{0..3}_gl.v` (`2,607/2,842` FF each, `0x129000..0x12C000`). |
| [`OssBusLiveDaricCec.lean`](OssBusLiveDaricCec.lean) | `228` | `Bao1xOssBusLiveDaricCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Live 5-image x86-64 CEC for all `4` Path 2 bridges (`oss_ahb_to_apb` `56` FF + mutant, `oss_ahb_to_apb_bio_mux` `56` FF + mutant, `oss_ahb_to_ahb_sync_b0` `83` FF, `oss_ahb_to_ahb_sync_b1` `91` FF + mutant). |
| [`OssBusLivePxbar1x9Cec.lean`](OssBusLivePxbar1x9Cec.lean) | `106` | `Bao1xOssBusLivePxbarCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Live 5-image x86-64 CEC for `oss_pxbar_1x9_bio_gl.v` (`2,158` FF). |
| [`OssBusLivePxbar2x9Cec.lean`](OssBusLivePxbar2x9Cec.lean) | `106` | `Bao1xOssBusLivePxbarCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Live 5-image x86-64 CEC for `oss_pxbar_2x9_bio_gl.v` (`3,416` FF). |
| [`OssBusLivePxbar2x15Cec.lean`](OssBusLivePxbar2x15Cec.lean) | `112` | `Bao1xOssBusLivePxbarCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Live 5-image x86-64 CEC for `oss_pxbar_2x15_full_gl.v` (`4,892` FF + mutant). |
| [`OssBusLivePxbarCec.lean`](OssBusLivePxbarCec.lean) | `20` | `Bao1xOssBusLivePxbarCec` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `_native_obs` | Umbrella re-exporting all `3` Path 1 crossbar live CEC modules. |
| [`OssBusLiveRefinesAmbaBus.lean`](OssBusLiveRefinesAmbaBus.lean) | `1,114` | `Bao1xOssBusLiveRefinesAmbaBus` (lib) | Opt-in (not in `defaultTargets`) | Yes (x64) | `<= std3` + `118` `_native_obs` | Ground theorems `Live.synthesized_oss_path1_refines_ambaBus` (`∀ port : BioPort`), `Live.synthesized_oss_path2_refines_ambaBus` (`∀ port : BioPort`), live chained `ElabAigWire` non-vacuity witness `Live.synthesized_oss_bus_refines_ambaBus_nonvacuous`, `Live.oss_bus_all_19_netlists_verified`, and `Live.oss_bus_refines_all_verified` (`118` `_native_obs` inline check). |
| [`synth_oss_bus.sh`](synth_oss_bus.sh) | `617` | *(shell script)* | — | Input RTL checkout | — | Reproducible Yosys `0.65` synthesis script from public `baochip/baochip-1x` (`oss-sim` @ `40a7b05be`) for all `19` netlists (and optional `--with-flat-bus` 20th netlist). |

---

## Trust Boundary (`<= std3` + `118` Pinned `_native_obs`)

- **Pure `<= std3` (Lean kernel only):** All `11` Tier-0 `OssBus/` modules (`86` headlines in
  `scripts/headlines.d/bao1x_ossbus.txt`) and all `10` modules in `Bao1xOssBusZeroGapCore`
  (including `oss_zero_gap_bijective_live`, `oss_zero_gap_projected_live`,
  `oss_mutant_nonequiv_linked`, and all modular `OssModWordCert` packages) depend only on
  `[propext, Classical.choice, Quot.sound]` with zero host images.
- **Verified x86-64 JIT (`<= std3` + `118` pinned `_native_obs`):** Live targets execute up to `5`
  QBE-compiled, machine-checked x86-64 images in-process via `LeanQbe.Attest.runExec`
  (`imgs = 5`, `flat = 0`): `18/19` netlists run all `5` images below (including `VSP1`), while
  `ahb2apb_bio_sfr_gl.v` (`84` FF, `OssBusLiveLeafCec.lean`) uses direct in-kernel `ElabNetlist`
  lowering plus `2` images (`sha256HashProc` and `cecProc`, `3` `_native_obs`, no `VSP1`):
  1. `NativeHmacHkdf.sha256HashProc` (in-process SHA-256 attestation of each `*_gl.v` buffer),
  2. `NativeWordAig.modWordToMiterCheckProc` (`MWW1` modular Quartz-to-miter left-side check),
  3. `NativeElabAig.{elabAigCheckProc, elabToMiterCheckProc}` (`ELAG` + `EMAP` right-side check),
  4. `NativeVerilogSpan.verilogSpanCheckProc` (`VSP1` byte-span partitioning and `ELAG` consistency,
     on `18/19` netlists),
  5. `Tier1.Host.CecX64.cecProc` (`rc = 20` UNSAT positive equivalence across all `19` netlists and
     `rc = 10` SAT on all `8` structurally linked mutants).
  `OssBusLiveRefinesAmbaBus.lean` runs `JitCecCore.auditStd3PlusNativeObs` at compile time on
  `Live.oss_bus_refines_all_verified`, checking `<= std3` plus `118` pinned `_native_obs` axioms
  and zero custom or unpinned axioms.
- **Compatibility with hardened `AmbaBus.lean` (`cfgTainted`):** Tier-0 `OssBus/RefinesAmbaBus.lean`
  and the live Tier-1 theorems preserve `AmbaBusState.cfgTainted` propagation across `store`,
  `commitOp`, `load`, and multi-op traces (with aligned full-strobe modeled BIO transactions
  keeping `cfgTainted` clean).
- **Front-end elaborator, `VSP1`, and cell-library TCB:** `VSP1` (`ByteSpanNetlistSat`) verifies
  contiguous byte-span partitioning of SHA-256-pinned netlist bytes and `ELAG` structural
  consistency; it does not parse Verilog cell semantics. Structural Verilog parsing/elaboration,
  clock tracing, and `Cec.Netlist.Cells.genericCellLib` gate definitions remain in the front-end
  TCB alongside Lean's kernel and the `118` pinned `_native_obs` runtime execution axioms.
- **Explicit scope boundaries:**
  - `Live.synthesized_oss_path1_refines_ambaBus` quantifies universally over all `9` `BioPort`s
    (`.sfr`, `.imem 0..3`, `.fifo 0..3`), composing `oss_pxbar_2x15_full_gl.v` (`4,892` FF) with
    each matching `2,607`-FF per-port `oss_bio_chan*` netlist (sharing the fail-closed 10-pin
    allowlist in `OssBusRefinesBridge.lean` for zero-fanout LiteX Endpoint framing pins
    `s_axil_{first,last}{,_1.._4}`) under clean single-transaction schedules (`Pxbar2x15IdleInv`,
    `BioChanIdleInv`, `BioChanDeadBitsInv`), while retaining all `6` byte-to-circuit linkage
    conjuncts inside the existential scope. It does not CEC-verify the 20th pinned flat
    `25,397`-FF `oss_bio_bus_1x9_gl.v` netlist as one `QSeqModule`.
  - `Live.synthesized_oss_path2_refines_ambaBus` composes `oss_ahb_to_ahb_sync_b1_gl.v` (`91` FF)
    and `oss_ahb_to_apb_bio_mux_gl.v` (`56` FF) across all `9` `BioPort`s (`apbper[4..12]`),
    retaining all `6` byte-to-circuit linkage conjuncts inside the existential scope.
  - `Live.synthesized_oss_bus_refines_ambaBus_nonvacuous` directly invokes both Path 1 and Path 2
    live theorems on concrete `.imem 0` (`0x5012_5000`) and `.sfr` (`0x5012_4000`, `0x5012_4040`)
    transactions, stepping the actual Yosys `0.65` `ElabAigWire` netlist steppers (`pxNet`,
    `chNet`, `syNet`, `apNet`) across chained 4-operation write/read sequences into `AmbaBusStep`.
  - These netlists represent the public `oss-sim` BIO-simulation buses, not the taped-out Daric
    AHB/APB interconnect RTL.
  - Analog timing, setup/hold, CDC metastability, power, and fault injection are out of scope.

---

## Commands

### CI-Safe (No External Synthesized Netlists Required)

```bash
# Audit all 86 Tier-0 OssBus headlines (<= std3)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bao1x_ossbus\n'; cat scripts/headlines.d/bao1x_ossbus.txt)

# Build CI-safe Tier-1 loader, pure <= std3 linkage core, and run self-test with env unset
(cd tier1 && lake build --wfail Bao1xOssBusNetlist Bao1xOssBusZeroGapCore oss_bus_netlist_test)
(cd tier1 && env -u BAOCHIP_OSS_BUS_NETLIST_DIR .lake/build/bin/oss_bus_netlist_test)
```

### Opt-In Live Synthesis and Verification (x86-64, Requires `BAOCHIP_OSS_BUS_NETLIST_DIR`)

```bash
# 1. Synthesize all 19 Yosys 0.65 gate-level netlists from a public baochip-1x (oss-sim @ 40a7b05be) checkout
#    (pass --with-flat-bus to also generate the 20th pinned 25,397-FF flat oss_bio_bus_1x9_gl.v)
tier1/Bao1xOssBusNetlist/synth_oss_bus.sh \
  --repo /path/to/baochip-1x-oss-sim \
  --out /tmp/bao1x_oss_bus_netlists

export BAOCHIP_OSS_BUS_NETLIST_DIR=/tmp/bao1x_oss_bus_netlists

# 2. Verify all 12 Path 1 channel netlist sizes and SHA-256 digests in live mode
(cd tier1 && .lake/build/bin/oss_bus_netlist_test)

# 3. Build all 6 opt-in live 5-image x86-64 JIT CEC & closed AmbaBus refinement targets
(cd tier1 && lake build --wfail \
  Bao1xOssBusLiveChanCec \
  Bao1xOssBusLiveBioChanImemCec \
  Bao1xOssBusLiveBioChanFifoCec \
  Bao1xOssBusLiveDaricCec \
  Bao1xOssBusLivePxbarCec \
  Bao1xOssBusLiveRefinesAmbaBus)
```

See [`LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/README.md`](../../LeanQbe/T/Examples/Quartz/Bao1x/Verify/FiveCore/README.md)
for the 5-core and `OssBus/` verification overview.
