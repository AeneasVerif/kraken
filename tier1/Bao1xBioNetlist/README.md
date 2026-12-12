# `tier1/Bao1xBioNetlist`: BIO Subsystem Tier-1 Netlist Front-End, Companion Audit, and Leaf CEC Drivers

This directory (`10` `.lean` files, `4,524` LOC, built via [`../lakefile.toml`](../lakefile.toml))
contains the Tier-1 drivers, tests, and opt-in executables for the Baochip-1x BIO (`bio_bdma`,
`11,849` physical flip-flops) gate-level netlist verification effort. Tier-0 definitions (`BioArtifacts`,
`BioCells`, `BioCellAudit`, `BioAlign`) live in
[`LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/`](../../LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/README.md).

---

## Module and Lake Target Inventory (`10` Modules)

| Module | LOC | Lake Target (`tier1/lakefile.toml`) | CI Default | External Netlist Needed | Role |
| :--- | ---: | :--- | :--- | :--- | :--- |
| [`BioNetlistLocate.lean`](BioNetlistLocate.lean) | `289` | `Bao1xBioNetlist` (lib) | Yes | No (lib) | Architecture-independent fail-closed loader (`bioNetlistPath`, `readBioNetlist`, `readBioCompanion`) with pure-Lean SHA-256 verification against `BioArtifacts`. |
| [`BioElab.lean`](BioElab.lean) | `1,288` | `Bao1xBioNetlist` (lib) | Yes | No (lib) | Whole-block (`11,849` FF) and per-module (`lowerBioSubmoduleFromDesign` / `lowerBioSubmodule`) structural-Verilog elaboration, wrapper expansion, CTS aliasing, blackbox cutting, and `AigerSeq` lowering. |
| [`BioNetlistLocateTest.lean`](BioNetlistLocateTest.lean) | `142` | `bio_netlist_locate_test` (exe) | Opt-in build (CI-safe run) | Optional | Self-test: always verifies NIST SHA-256 vectors and placeholder rejection; when `BAOCHIP_BIO_NETLIST_DIR` is set, verifies sizes and SHA-256 digests of the real netlist and all `4` companions. |
| [`BioElabTest.lean`](BioElabTest.lean) | `264` | `bio_elab_test` (exe) | Opt-in build (CI-safe run) | No | Synthetic unit tests exercising `BioCells`, `bioCompositeWrapperModules`, `classifyBioDesign`, single/dual-clock lowering, and `rebuildIcg` on hand-written synthetic Verilog. |
| [`BioCensus.lean`](BioCensus.lean) | `234` | `bio_census` (exe) | Opt-in | Yes | Live census executable: parses `bio_netlist_redacted.v`, verifies module/cell/flop counts, flattens `bio_bdma`, traces clocks (`--trace`), and runs M4 worked-example submodule lowerings (`--m4`). |
| [`BioCellLiveAudit.lean`](BioCellLiveAudit.lean) | `786` | `bio_cell_audit` (exe) | Opt-in | Yes (companions) | Live Level-(a) companion cell auditor: parses external `stdcells_rtl.v`, `mbdff.v`, and `oss_replacements.v` and exhaustively compares all `130` BIO leaf cell types (plus `SDFSNQD`) against `BioCells`. |
| [`BioModuleCec.lean`](BioModuleCec.lean) | `871` | `Bao1xBioModuleCec` (lib) | Opt-in | No (lib) | Reusable Layer L2 per-module CEC engine (`VerifiedCecSession`, 64-way bit-parallel simulation, flop-polarity inference, counterexample diagnostics, `checkBioModuleEquiv`, and `declareElabTraceEquivLive`). |
| [`BioModuleCecTest.lean`](BioModuleCecTest.lean) | `316` | `bio_module_cec_test` (exe) | Opt-in build (CI-safe run) | No | Synthetic Layer L2 unit tests: verifies an `8`-FF single-clock synthetic unit (with inverted QN-only flop), rejects a mutant (`rc = 10`), checks a `3`-FF dual-clock CDC unit, and declares a compile-time `MetaM` theorem (`BioModuleCecTest.Live.synthBio_bv_traceEquiv_of_cecPost`). |
| [`BioLiveLeafCec.lean`](BioLiveLeafCec.lean) | `165` | `bio_live_leaf_cec` (exe) | Opt-in | Yes | Live Batch 1 leaf-module CEC runner checking `17` real silicon leaf modules (`3,613` FF total: `4× pio_divider`, `cdc_blinded`, `4× regfifo`, `4× Ram_1rw_s`, `4× picorv32_regs_bio`) plus `1` mutant (`qPioDividerMut`, `rc = 10`). Supports `--only <group>` and `--no-sha`. |
| [`BioLivePioDividerThm.lean`](BioLivePioDividerThm.lean) | `169` | `Bao1xBioLiveLeafThm` (lib) | Opt-in | Yes | Live `MetaM` theorem module slicing `cdc_blinded` (`9` FF) and `pio_divider0` (`26` FF) from `bio_netlist_redacted.v` and declaring `Live.cdcBlinded_bv_traceEquiv_of_cecPost` and `Live.pioDivider0_bv_traceEquiv_of_cecPost`. |

---

## Placeholder Policy and `BAOCHIP_BIO_NETLIST_DIR`

The real BIO netlist (`bio_netlist_redacted.v`) and its four non-public companion files
(`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`, `bio_bdma_netlist_wrapper.v`) are confidential
external files and must never be committed to git.

- **Lookup order (`BioNetlistLocate`):**
  1. `$BAOCHIP_BIO_NETLIST_DIR/<filename>` when `BAOCHIP_BIO_NETLIST_DIR` is set and non-empty.
  2. Fallback to `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/<filename>` (where the tracked
     `bio_netlist_redacted.v` is a 293-byte invalid-Verilog placeholder that `readBioNetlist`
     rejects fail-closed).
- CI-safe executables (`bio_netlist_locate_test` without `BAOCHIP_BIO_NETLIST_DIR`, `bio_elab_test`,
  `bio_module_cec_test`) never read any external confidential file.

---

## Current Trust Status and Exact Limitations

This section describes the exact trust status of the code currently merged in `tier1/Bao1xBioNetlist/`:

1. **QBE-IR `cecInterpRealization` vs. native x86-64 `Tier1.Host.CecX64`:**
   - Although `BioModuleCec.VerifiedCecSession` has a `.nativeX64` constructor and
     `declareElabTraceEquivLive` has a branch for native `Tier1.Host.CecX64`, `BioModuleCec.lean`,
     `BioModuleCecTest.lean`, `BioLiveLeafCec.lean`, and `BioLivePioDividerThm.lean` currently
     import `Tier1.Host.None` (not `Tier1.Host.CecX64`).
   - Consequently, `bio_live_leaf_cec` and `bio_module_cec_test` run LeanQbe's kernel-verified
     `520`-function QBE-IR `FlatModule` interpreter (`cecInterpRealization`) in `IO` rather than
     emitting native x86-64 `_native_obs` certificates.
2. **Conditional `_of_cecPost` theorems in `BioLivePioDividerThm`:**
   - Because `Tier1.Host.None` is imported, `declareElabTraceEquivLive` declares `<= std3`
     **conditional** theorems (`Live.cdcBlinded_bv_traceEquiv_of_cecPost`,
     `Live.pioDivider0_bv_traceEquiv_of_cecPost`) whose conclusions are guarded by a `cecPost`
     hypothesis rather than unconditional `_native_obs` ground theorems.
   - During `run_meta`, `BioLivePioDividerThm` checks exact byte size (`checkSha := false`), runs
     `cecInterpRealization` at compile time for `cdc_blinded` (`runInterpCheck := true`), and sets
     `runInterpCheck := false` for `pio_divider0` (relying on `bio_live_leaf_cec` for the `rc = 20`
     check).
   - `BioLivePioDividerThm` links `ElabNetlist` to `qCdcBlinded`/`qPioDivider` via kernel-checked
     `fastCheckElabWf`, `fastCompileQSeqToAigSeq`, `fastElabToAigerSeq`, `PackedPerm16k`, and
     `fastBuildStepMiterProb`, but does not yet run `VSP1` raw-Verilog byte-span verification on the
     sliced Verilog text.
3. **Pure `IO` tools (`bio_census`, `bio_cell_audit`, `BioNetlistLocate`):**
   - `bio_cell_audit` exhaustively compares `BioCells` against `stdcells_rtl.v`, `mbdff.v`, and
     `oss_replacements.v` in `IO`; it is an executable audit check, not a Lean proof term.
   - `BioNetlistLocate.sha256Hex` uses pure-Lean SHA-256 in `IO`, not verified x86-64 `sha256HashProc`.
4. **Coverage gap:**
   - `bio_live_leaf_cec` covers `17` leaf modules (`3,613` of `11,849` FF). Batch 2+ submodules
     (`picorv32_pcpi_fast_mul0..3`, `picorv32_0_*`, `apb_sfr2_*`, `axil_*`, glue blocks),
     whole-block `11,849`-FF equivalence, BIO multiplier algebraic closure, and a closed L6 live
     ground theorem are not yet implemented here.

---

## Commands (from `tier1/`)

### CI-Safe (No External Netlist Required)

```bash
cd tier1
lake build --wfail Bao1xBioNetlist bio_netlist_locate_test bio_elab_test bio_module_cec_test

env -u BAOCHIP_BIO_NETLIST_DIR .lake/build/bin/bio_netlist_locate_test
.lake/build/bin/bio_elab_test
.lake/build/bin/bio_module_cec_test
```

### Opt-In Live Commands (Requires External `BAOCHIP_BIO_NETLIST_DIR`)

```bash
cd tier1
export BAOCHIP_BIO_NETLIST_DIR=/path/to/dir-with-bio-netlist-and-companions

# 1. Verify exact sizes & SHA-256 digests of netlist + 4 companions
.lake/build/bin/bio_netlist_locate_test

# 2. Parse, flatten, census, clock trace, and worked submodule lowerings
lake build --wfail bio_census
.lake/build/bin/bio_census --trace --m4

# 3. Level-(a) exhaustive companion cell audit (130 BIO cell types)
lake build --wfail bio_cell_audit
.lake/build/bin/bio_cell_audit

# 4. Batch 1 live leaf-module CEC (17 modules = 3,613 FF + 1 mutant via cecInterpRealization)
lake build --wfail bio_live_leaf_cec
.lake/build/bin/bio_live_leaf_cec

# 5. Live MetaM conditional theorem target for cdc_blinded and pio_divider0
lake build --wfail Bao1xBioLiveLeafThm
```

See [`LeanQbe/T/Examples/Quartz/Bao1x/Bio/README.md`](../../LeanQbe/T/Examples/Quartz/Bao1x/Bio/README.md)
and [`LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/README.md`](../../LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/README.md).
