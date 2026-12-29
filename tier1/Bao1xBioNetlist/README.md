# `tier1/Bao1xBioNetlist`: BIO Subsystem Tier-1 Netlist Front-End, Companion Audit, Leaf/Whole-Block CEC, and Live Drivers

This directory (`16` `.lean` files, `10,651` LOC, built via [`../lakefile.toml`](../lakefile.toml))
contains the Tier-1 drivers, tests, and opt-in theorem/executable targets for the Baochip-1x BIO
(`bio_bdma`, `11,849` physical flip-flops) gate-level netlist verification stack. Pure Tier-0
definitions (`BioArtifacts`, `BioCells`, `BioCellAudit`, `BioAlign`, `BioAlignBatch2`,
`BioWholeBlockAlign`, `BioWholeBlockShards`, `BioZeroGapCore`, `BioZeroGapTransfer`) live in
[`LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/`](../../LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/README.md).

---

## Module and Lake Target Inventory (`16` Modules)

| Module | LOC | Lake Target (`tier1/lakefile.toml`) | CI Default | External Netlist Needed | Trust Level | Role |
| :--- | ---: | :--- | :--- | :--- | :--- | :--- |
| [`BioNetlistLocate.lean`](BioNetlistLocate.lean) | `289` | `Bao1xBioNetlist` (lib) | Yes | No (lib) | Pure `IO` | Architecture-independent fail-closed loader (`bioNetlistPath`, `readBioNetlist`, `readBioCompanion`) with pure-Lean SHA-256 verification against `BioArtifacts`. |
| [`BioElab.lean`](BioElab.lean) | `1,288` | `Bao1xBioNetlist` (lib) | Yes | No (lib) | Pure `IO` (in front-end TCB) | Whole-block (`11,849` FF) and per-module (`lowerBioSubmoduleFromDesign` / `lowerBioSubmodule`) structural-Verilog elaboration, wrapper expansion, CTS aliasing, `tieUndrivenBioModOutputs`, blackbox cutting, and `AigerSeq` lowering. |
| [`BioNetlistLocateTest.lean`](BioNetlistLocateTest.lean) | `102` | `bio_netlist_locate_test` (exe) | Opt-in build (CI-safe run) | Optional | Pure `IO` | Self-test: verifies NIST SHA-256 vectors and fail-closed rejection on missing/bad files; when `BAOCHIP_BIO_NETLIST_DIR` is set, checks sizes and SHA-256 digests of `bio-labeled-redacted.v` and all `4` companions. |
| [`BioElabTest.lean`](BioElabTest.lean) | `264` | `bio_elab_test` (exe) | Opt-in build (CI-safe run) | No | Pure `IO` | Synthetic unit tests exercising `BioCells`, `bioCompositeWrapperModules`, `classifyBioDesign`, single/dual-clock lowering, and `rebuildIcg` on hand-written synthetic Verilog. |
| [`BioCensus.lean`](BioCensus.lean) | `234` | `bio_census` (exe) | Opt-in | Yes | Pure `IO` | Live census executable: parses `bio-labeled-redacted.v`, verifies module/cell/flop counts (`971` modules), flattens `bio_bdma`, traces clocks (`--trace`), and runs worked submodule lowerings (`--m4`). |
| [`BioCellLiveAudit.lean`](BioCellLiveAudit.lean) | `786` | `bio_cell_audit` (exe) | Opt-in | Yes (companions) | Pure `IO` | Live Level-(a) companion cell auditor: parses external `stdcells_rtl.v`, `mbdff.v`, and `oss_replacements.v` and exhaustively compares all `130` BIO leaf cell types (plus `SDFSNQD`) against `BioCells`. |
| [`BioModuleCec.lean`](BioModuleCec.lean) | `950` | `Bao1xBioModuleCec` (lib) | Opt-in | No (lib) | `MetaM` / QBE-IR interp (`Tier1.Host.None`) | Reusable Layer L2 per-module CEC engine (`VerifiedCecSession`, 64-way bit-parallel simulation, flop-polarity inference, counterexample diagnostics, `checkBioModuleEquiv`, `declareElabTraceEquivLive`). |
| [`BioModuleCecTest.lean`](BioModuleCecTest.lean) | `383` | `bio_module_cec_test` (exe) | Opt-in build (CI-safe run) | No | `<= std3` cond. + QBE-IR interp (`IO`) | Synthetic Layer L2 unit tests: checks an `8`-FF single-clock synthetic unit (with inverted QN-only flop), rejects a mutant (`rc = 10`), checks a `3`-FF dual-clock CDC unit, and declares `BioModuleCecTest.Live.synthBio_bv_traceEquiv_of_cecPost`. |
| [`BioLiveLeafCec.lean`](BioLiveLeafCec.lean) | `165` | `bio_live_leaf_cec` (exe) | Opt-in | Yes | QBE-IR interp (`IO`) | Batch 1 live leaf-module CEC runner checking `17` silicon leaf modules (`3,613` unique FFs: `4× pio_divider`, `cdc_blinded`, `4× regfifo`, `4× Ram_1rw_s`, `4× picorv32_regs_bio`) plus `1` mutant (`qPioDividerMut`, `rc = 10`). |
| [`BioLivePioDividerThm.lean`](BioLivePioDividerThm.lean) | `238` | `Bao1xBioLiveLeafThm` (lib) | Opt-in | Yes (x64) | `<= std3` + `1` `_native_obs` (SHA-256) + cond. `<= std3` | Attests `bio-labeled-redacted.v` (`10,399,630` B) in-process via verified x86-64 `NativeHmacHkdf.sha256HashProc` (`Live.bioNetlist_sha256_verified`, `1` `_native_obs`), slices `cdc_blinded` (`9` FF) and `pio_divider0` (`26` FF), and declares conditional `Live.{cdcBlinded,pioDivider0}_bv_traceEquiv_of_cecPost` (imports `Tier1.Host.None`; verified live in `Bao1xBioLiveLeafThm`). |
| [`BioLiveBatch2Cec.lean`](BioLiveBatch2Cec.lean) | `1,416` | `bio_live_batch2_cec` (exe) | Opt-in | Yes | QBE-IR interp (`IO`) | Batch 2 live per-module CEC runner checking `133` silicon modules (`5,826` unique FFs: `31` S8 primitives, `8` S6b AXI-Lite host filters/CDCs, `16` S6a AXI-Lite core modules + ECO 13 negative control, `74` S5 `apb_sfr2_*`, `4` S4 `picorv32` core shells; combined Batch 1 + Batch 2 = `150` modules covering `9,439 / 11,849` unique FFs) via QBE-IR `cecPlanLinkedMod`. |
| [`BioMulAriscaTest.lean`](BioMulAriscaTest.lean) | `620` | `bio_mul_arisca_test` (exe) | Opt-in build (CI-safe on x64) | No | `<= std3` + `_native_obs` (`ariscaReal`) | CI-safe synthetic 4×4 signed Baugh-Wooley multiplier test exercising verified x86-64 `NativeAriscaCheck.ariscaReal` (Route A `spec = 1` transitivity & Route B `spec = 2`), mutant rejection (`rc = 0 ≠ 20`), and kernel `chip_zero_gap_live_with_aigCuts_smoke`. |
| [`BioMulAriscaLive.lean`](BioMulAriscaLive.lean) | `724` | `Bao1xBioMulAriscaLive` (lib) / `bio_mul_arisca_live` (exe) | Opt-in | Yes (x64) | `<= std3` + `_native_obs` (`sha256HashProc` + `ariscaReal`) | Standalone combinational `33×33→64` multiplier cone closure for all four `picorv32_pcpi_fast_mul0..3` instances: declares `Live.bioNetlist_sha256_verified` (`1` `_native_obs`), `Live.bio_mul_gold_eq_signedMul64`, `Live.bio_mul0..3_eq_gold`, and `Live.bio_mul_all4_eq_gold` (`5` `ariscaReal` `_native_obs`), plus 1-bit mutant rejection. |
| [`BioWholeBlockProbe.lean`](BioWholeBlockProbe.lean) | `699` | `bio_whole_block_probe` (exe) | Opt-in | Yes | Pure `IO` + QBE-IR interp | Whole-block diagnostic (`--m1`..`--m4`, `--all`): `59`-fn `W2AG` lowering, `11,849` bijective `RMap`, `1,536` bit-parallel simulation patterns across all `16` clock combinations, and `47`-shard `ShardCoverNative` + `135` bridge tie-off checks. |
| [`BioLiveWholeBlockCec.lean`](BioLiveWholeBlockCec.lean) | `650` | `bio_live_whole_block_cec` (exe) | Opt-in | Yes (x64) | Verified x86-64 images in `IO` (no Lean theorem) | Runs verified x86-64 images (`NativeShardCover`, `NativeCec`, `NativeMulCut`, `NativeAriscaCheck`) in `IO` across all `47/47` whole-block shards (`13,146` outputs), `135/135` `peri_axi2ahb` constant tie-offs (`rc = 20`), and live mutant `mut_po_irq0` (`rc = 10`) in `20.8 s` (`926 MiB` peak RSS). |
| [`BioLiveWholeBlock.lean`](BioLiveWholeBlock.lean) | `998` | `Bao1xBioLiveWholeBlock` (lib) | Opt-in | Yes (x64) | `<= std3` + `_native_obs` (`8` x86-64 images) | Executes `8` verified x86-64 JIT images (`imgs=8, flat=0`, no `Tier1.Host.X64` umbrella) on `bio-labeled-redacted.v` and declares kernel `Live.bijective_rmap_11849` (`<= std3`), unconditional `47/47`-shard `Live.bio_silicon_verified`, `Live.bio_silicon_inherits_all_top_props` (`BioSiliconAllTopProps`, all 11 lifted properties), and `Live.bio_silicon_inherits_top_props` (`<= std3` + `111` pinned `_native_obs`), plus `1`-`_native_obs` theorems `Live.bioNetlist_sha256_verified`, `Live.elab_aig_11849_verified`, standalone `Live.po_bridge_tieoffs_135_unsat_post`, and mutant `Live.mut_po_irq0_sat_post`. |

---

## External Public Netlist Fetch and `BAOCHIP_BIO_NETLIST_DIR`

The public Baochip-1x BIO gate-level netlist
([`bio-labeled-redacted.v`](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/bio-labeled-redacted.v),
`10,399,630` bytes, SHA-256 `8c50c892313ad792b16270250478fd12828018a61ac608c5a70a52167a01c483`,
Apache-2.0) and its four public companion files (`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`,
`bio_bdma_netlist_wrapper.v`) are fetched outside git via
[`fetch_bio_netlist.sh`](../../LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/fetch_bio_netlist.sh):

```bash
../LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/fetch_bio_netlist.sh /tmp/bao1x_bio_netlist
export BAOCHIP_BIO_NETLIST_DIR=/tmp/bao1x_bio_netlist
```

- **Lookup order (`BioNetlistLocate`):**
  1. `$BAOCHIP_BIO_NETLIST_DIR/<filename>` when `BAOCHIP_BIO_NETLIST_DIR` is set and non-empty.
  2. Fallback to gitignored `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/<filename>` (fails closed
     when absent).
- CI-safe executables (`bio_netlist_locate_test` without `BAOCHIP_BIO_NETLIST_DIR`, `bio_elab_test`,
  `bio_module_cec_test`, `bio_mul_arisca_test`) do not require external netlist files.

---

## Per-Target Trust Ledger and Explicit TCB Boundaries

| Trust Class | Targets / Declarations | What Is Checked vs. Trusted |
| :--- | :--- | :--- |
| **Pure `<= std3` (Lean kernel only)** | `BioLiveWholeBlock.Live.bijective_rmap_11849`, `BioMulAriscaTest.chip_zero_gap_live_with_aigCuts_smoke`, conditional `BioLivePioDividerThm.Live.{cdcBlinded,pioDivider0}_bv_traceEquiv_of_cecPost`, plus all Tier-0 `Bio/Netlist/` theorems | Depends only on Lean's standard three axioms (`[propext, Classical.choice, Quot.sound]`). Conditional `_of_cecPost` theorems still carry a `cecPost` hypothesis. |
| **`<= std3` + pinned `_native_obs` (verified x86-64 JIT)** | `Bao1xBioLiveWholeBlock` (`8` images, `imgs=8, flat=0`: `NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`, `NativeShardCover`, `NativeMulCut`, `Tier1.Host.CecX64`, `Tier1.Host.AriscaCheckX64`; `111` `_native_obs` for `Live.bio_silicon_verified` and `Live.bio_silicon_inherits_{all_,}top_props`; `1` `_native_obs` each for `Live.bioNetlist_sha256_verified`, `Live.elab_aig_11849_verified`, `Live.po_bridge_tieoffs_135_unsat_post`, and `Live.mut_po_irq0_sat_post`), `Bao1xBioMulAriscaLive` (`imgs=2, flat=0`, `sha256HashProc` + `5 × ariscaReal`, `69.7 s`), `BioLivePioDividerThm.Live.bioNetlist_sha256_verified` (`1 × sha256HashProc`), `BioMulAriscaTest.Synth4.*` (`ariscaReal`) | Executes QBE-compiled, machine-checked x86-64 images in-process via `LeanQbe.Attest.runExec(Batch)` and emits narrow observation axioms tied to pinned image digests. For `BioLiveWholeBlock`, `arisca_runner` generates untrusted scratch ART v1.5 certificates in `$BIO_MUL_CERT_DIR`/`$TMPDIR` that are checked in-process by verified `ariscaProc`. |
| **Verified QBE-IR interpreter or x86-64 images in `IO` (no Lean theorem)** | `bio_live_leaf_cec` (`17` Batch 1 modules = `3,613` FF), `bio_live_batch2_cec` (`133` Batch 2 modules = `5,826` FF; combined `150` modules = `9,439 / 11,849` FF), `bio_whole_block_probe`, `bio_live_whole_block_cec` (`47/47` shards + `135` bridge tie-offs) | Checks return codes at runtime in `IO`; declares no Lean proof term. `bio_live_leaf_cec` and `bio_live_batch2_cec` run the verified QBE-IR `FlatModule` interpreter; `bio_live_whole_block_cec` runs verified x86-64 images directly in `IO`. |
| **Pure `IO` utilities and auditors** | `BioNetlistLocate`, `BioElab`, `bio_netlist_locate_test`, `bio_elab_test`, `bio_census`, `bio_cell_audit` | Executable `IO` checks (not Lean proof terms). `bio_cell_audit` performs exhaustive Level-(a) comparison of `BioCells` against `stdcells_rtl.v`, `mbdff.v`, and `oss_replacements.v`. |

### Explicit `VSP1`, Elaborator, and Scope Boundaries
1. **`VSP1` and netlist-elaborator TCB:** In `BioLiveWholeBlock`, `VSP1`
   (`VerilogSpanNative.ByteSpanNetlistSat`) verifies contiguous byte-span partitioning of
   SHA-256-pinned `bio-labeled-redacted.v` and `ELAG` structural/dead-net self-consistency; it does
   **not** parse Verilog cell semantics or prove that the extracted `ElabNetlist` matches the
   Verilog gate semantics of the raw bytes. Therefore, `BioElab` (`Parser`, `Hier`, `ClockTrace`,
   `Elab`, `D-MB-CDN` async-clear override on `3,348` FFs, `tieUndrivenBioModOutputs`, CTS clock
   aliasing, `emitElabAigWitness`) and `BioCells` remain in the TCB.
2. **Standalone `peri_axi2ahb` tie-off check:** `BioLiveWholeBlock.Live.po_bridge_tieoffs_135_unsat_post`
   is a standalone verified x86-64 `cecProc` postcondition over the `135` constant `peri_axi2ahb`
   tie-off outputs constructed directly from `gImplRaw`; it is not linked via `EMAP` into
   `BioZeroGapCert`.
3. **Standalone multiplier cone closure vs. whole-block Shard 47:** `BioMulAriscaLive` proves
   combinational `33×33→64` cone equivalence (`Live.bio_mul_all4_eq_gold`), while whole-block
   Shard 47 (`mul_rd_ff_256`) composition via `NativeMulCut` (`MCL1`) + `CecX64` shell +
   `AriscaCheckX64` (`spec = 1`) lives in `BioLiveWholeBlock`.
4. **Functional ties, cuts, and unproved layers:** `BioFunctionalPins` constrains
   `test_se = cmatpg = cmbist = 0` (`sramtrm[2:0]` is unconstrained); `385` non-Quartz DFT/BIST
   inputs are held `0` by the elaboration harness and `encodePhysPiOfEmap`. `CM7AAB_DW_640` is an
   unmodeled redacted blackbox cut, `4 × bioram1kx32` are behavioral SRAM cuts, and four-core
   `qBioBdma ⊑ BioSystem` ISA refinement is not proved.
5. **Conditional leaf target (`BioLivePioDividerThm`):** Imports `Tier1.Host.None`, so while it
   attests `bio-labeled-redacted.v` via x86-64 `sha256HashProc` (`Live.bioNetlist_sha256_verified`),
   its leaf trace-equivalence theorems remain conditional on a `cecPost` hypothesis (and set
   `runInterpCheck := false` for `pio_divider0` at compile time, relying on `bio_live_leaf_cec`).
6. **Recorded live timings (commit `b63afdca9`):**
   - `Bao1xBioLiveWholeBlock` (`47/47` unconditional, `0` `hMulCut`, `sramtrm[2:0]` free, `imgs=8, flat=0`, `111` `_native_obs`): `282.5 s` across Phases 1–4 (`prep = 190.1 s` cumulative over Phases 1–3 including `sha = 58.3 s`, `gold = 20.7 s`, `elabVsp = 16.1 s`; plus `bound = 6.3 s`, `cover = 15.6 s`, `mulCut = 2.2 s`, `cec = 63.2 s`, `arisca = 5.1 s`; Phase 5 unlogged).
   - `bio_live_whole_block_cec` (`47/47` shards + `135/135` bridge tie-offs + `47/47` ShardCover + `mut_po_irq0` `rc = 10`): `20.8 s` total, `926 MiB` peak RSS (`46/46` non-mul `12.3 s`; Shard 47 `mulCut = 1/1`, `MCL1 = 1`, `shellCEC = 20`, `ARiSCA = 8/8` `rc = 20` in `1.39 s`).
   - `Bao1xBioMulAriscaLive` (`5/5` cores `rc = 20` + 1-bit mutant `rc = 0 != 20`, `imgs=2, flat=0`): `69.7 s`.
   - `Bao1xBioLiveLeafThm` (`BioLivePioDividerThm`): in-process `sha256HashProc` (`1` `_native_obs` on `10,399,630` B) + conditional `<= std3` `_of_cecPost` theorems.
   - All `4` CI-safe executables (`bio_netlist_locate_test`, `bio_elab_test`, `bio_module_cec_test`, `bio_mul_arisca_test` with `256/256` exhaustive 4×4 signed checks) pass with `BAOCHIP_BIO_NETLIST_DIR` unset.

---

## Commands (from `tier1/`)

### CI-Safe (No External Netlist Required)

```bash
cd tier1
lake build --wfail Bao1xBioNetlist bio_netlist_locate_test bio_elab_test bio_module_cec_test bio_mul_arisca_test

env -u BAOCHIP_BIO_NETLIST_DIR .lake/build/bin/bio_netlist_locate_test
.lake/build/bin/bio_elab_test
.lake/build/bin/bio_module_cec_test
.lake/build/bin/bio_mul_arisca_test
```

### Opt-In Live Commands (Requires External `BAOCHIP_BIO_NETLIST_DIR`)

```bash
cd tier1
../LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/fetch_bio_netlist.sh /tmp/bao1x_bio_netlist
export BAOCHIP_BIO_NETLIST_DIR=/tmp/bao1x_bio_netlist

# 1. Verify exact sizes & SHA-256 digests of netlist + 4 companions
.lake/build/bin/bio_netlist_locate_test

# 2. Parse, flatten, census, clock trace, and worked submodule lowerings
lake build --wfail bio_census
.lake/build/bin/bio_census --trace --m4

# 3. Level-(a) exhaustive companion cell audit (130 BIO cell types)
lake build --wfail bio_cell_audit
.lake/build/bin/bio_cell_audit

# 4. Per-module CEC via QBE-IR: Batch 1 (17 modules = 3,613 FF) + Batch 2 (133 modules = 5,826 FF)
lake build --wfail bio_live_leaf_cec bio_live_batch2_cec
.lake/build/bin/bio_live_leaf_cec
.lake/build/bin/bio_live_batch2_cec

# 5. Live MetaM leaf target (sha256HashProc + conditional cdc_blinded/pio_divider0)
lake build --wfail Bao1xBioLiveLeafThm

# 6. Standalone x86-64 ARiSCA closure of all 4 fabricated 33x33->64 multipliers
lake build --wfail Bao1xBioMulAriscaLive

# 7. Whole-block diagnostic probe and IO x86-64 CEC runner (47/47 shards + 135 bridge tie-offs)
lake build --wfail bio_whole_block_probe bio_live_whole_block_cec
.lake/build/bin/bio_whole_block_probe --all
.lake/build/bin/bio_live_whole_block_cec

# 8. Unconditional 47/47-shard live ground theorem (x86-64, 8 verified JIT images)
lake build --wfail Bao1xBioLiveWholeBlock
```

See [`LeanQbe/T/Examples/Quartz/Bao1x/Bio/README.md`](../../LeanQbe/T/Examples/Quartz/Bao1x/Bio/README.md)
and [`LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/README.md`](../../LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/README.md).
