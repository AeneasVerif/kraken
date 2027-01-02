# `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist`: BIO Public Netlist Fetch, Cell Library, Alignment, and Composition Core

This directory holds the Tier-0 (`<= std3`) BIO netlist definitions, SHA-256 artifact pins,
external fetch script [`fetch_bio_netlist.sh`](fetch_bio_netlist.sh), cell-library audit,
per-module and whole-block alignment specs, modular `W2AG` flattening, and silicon-miter
composition and L2↔L6 transfer seam cores for the Baochip-1x BIO (`bio_bdma`) gate-level netlist.

---

## Contents (`9` `.lean` files, `9,041` LOC)

| File | LOC | Role |
| :--- | ---: | :--- |
| [`BioArtifacts.lean`](BioArtifacts.lean) | `143` | Size and SHA-256 pins for `bio-labeled-redacted.v` and its 4 public companion files (`2` headlines in `scripts/headlines.d/bio_netlist.txt`). |
| [`BioCells.lean`](BioCells.lean) | `542` | `130`-cell BIO standard-cell library (`92` combinational cells, `24` 1-bit sequential/ICG/latch primitives + `SDFSNQD`, `12` pure-Lean composite sequential wrapper ASTs including `D-MB-CDN` async-clear `MB{2,4}SRLSDFCNQD`, `2` macro/blackbox entries `bioram1kx32` and `CM7AAB_DW_640`). |
| [`BioCellAudit.lean`](BioCellAudit.lean) | `1,086` | Kernel-checked inventory accounting, well-formedness, combinational/sequential/wrapper truth tables, and `bio_d_mb_cdn_async_vs_sync_separation` (`25` headlines in `scripts/headlines.d/bio_netlist.txt`). |
| [`BioAlign.lean`](BioAlign.lean) | `605` | Pure Tier-0 `cecPost → TraceEquiv` bridges (`quartzSeq_bvTraceEquiv_{elabNetlist,aiger}_of_cecPost`) and declarative alignment specs for the `17` Batch 1 leaf modules (`3,613` FF; `11` headlines in `scripts/headlines.d/bio_netlist.txt`). |
| [`BioAlignBatch2.lean`](BioAlignBatch2.lean) | `1,352` | Declarative alignment specs and `qPicoRv32Shell` for the `133` Batch 2 modules (`5,826` unique FFs across S8 primitives, AXI-Lite host/core fabric, `74` `apb_sfr2_*` instances, and `4` `picorv32` core shells; combined Batch 1 + Batch 2 = `150` modules / `9,439` FFs; `13` headlines in `scripts/headlines.d/bio_netlist.txt`). |
| [`BioWholeBlockAlign.lean`](BioWholeBlockAlign.lean) | `1,410` | `11,849`-FF bijective `RMap` (`buildBio11849RMap`), `1,039`-bit PI and `1,297`-bit PO alignment, and `47`-shard partition (`36` non-mul FF + `1` `mul_rd_ff_256` + `10` PO = `13,146` outputs) with kernel-checked coverage/disjointness (`bio_netlist.txt`). |
| [`BioWholeBlockShards.lean`](BioWholeBlockShards.lean) | `1,153` | Kernel-checked `59`-function modular `W2AG` v1 package for `11,849`-FF `qBioBdma` / `qBioBdmaSiliconWrap` (`bioBdmaModWordPkg_wf`, `bioBdmaModWordPkg_sound`, `bioBdmaQuartzPkgSb_{valid,parse}`; `18` total headlines in `scripts/headlines.d/bio_netlist.txt` across `BioWholeBlockAlign` + `BioWholeBlockShards`). |
| [`BioZeroGapCore.lean`](BioZeroGapCore.lean) | `2,485` | Tier-0 silicon-miter composition core instantiating `ZeroGapGeneric.ChipZeroGapSpec`: `BioFunctionalPins` (`test_se = cmatpg = cmbist = 0`, disconnected `sramtrm[2:0]` unconstrained), `canonicalBioPiLit_ok`, `projBioOut_getLsbD_eq_srcBit`, `bvp1_unsat_of_ariscaSpec1_fast` (ARiSCA `spec = 1` → `BVP1` bridge), `O(1)` boundary-slice lemmas, and `bio_zero_gap_live` (`22` headlines in `bio_netlist.txt`). |
| [`BioZeroGapTransfer.lean`](BioZeroGapTransfer.lean) | `265` | Tier-0 L2↔L6 seam connecting `BioZeroGapCert` to `TopSiliconTransfer.BioSiliconStepEquiv`, `BioSiliconTopProps`, and 11-property `BioSiliconAllTopProps`, plus `bioZeroGapCert_self_seam_check` (`5` headlines; `27` total headlines in `scripts/headlines.d/bio_netlist.txt` across `BioZeroGapCore` + `BioZeroGapTransfer`). |
| [`fetch_bio_netlist.sh`](fetch_bio_netlist.sh) | — | Fetches `bio-labeled-redacted.v` and all 4 public companion files from `baochip/bio-sim` (`32150da23303706d1ef943f08e6ef62a278ff9c2`) and verifies all 5 SHA-256 digests. |
| [`FRONTEND_NOTES.md`](FRONTEND_NOTES.md) | — | Recorded structural census, clock/reset/PO breakdown, DFT tie list, cut list, and worked per-module lowering metrics. |
| [`ZEROGAP_REUSE.md`](ZEROGAP_REUSE.md) | — | Silicon-miter pipeline reuse analysis, synthesis boundary-crossing audit, and implementation status across Baochip-1x and BIO. |

---

## Fetching the Public External Netlist

The Baochip-1x BIO gate-level netlist (`bio-labeled-redacted.v`, `10,399,630` bytes) and its four
companion files are published under Apache-2.0 in `baochip/bio-sim` (`netlist` branch, commit
`32150da23303706d1ef943f08e6ef62a278ff9c2`). They are fetched outside git rather than checked into
this repository to avoid committing a ~10.4 MB generated file (enforced by `scripts/preflight.sh`
step `1c` large-file guard and `.gitignore`).

```bash
# Fetch all 5 files into /tmp/bao1x_bio_netlist (or pass a custom DEST_DIR) and verify SHA-256:
./LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/fetch_bio_netlist.sh
export BAOCHIP_BIO_NETLIST_DIR=/tmp/bao1x_bio_netlist
```

You can also copy from a local checkout of `baochip/bio-sim` by setting
`BAOCHIP_BIO_NETLIST_SRC_DIR=/path/to/bio-sim/rtl`.

All Tier-1 live targets locate the netlist and companions via
[`tier1/Bao1xBioNetlist/BioNetlistLocate.lean`](../../../../../../../tier1/Bao1xBioNetlist/BioNetlistLocate.lean)
using `$BAOCHIP_BIO_NETLIST_DIR/<filename>` when set, and fail closed if a file is missing or its
size/SHA-256 digest does not match [`BioArtifacts.lean`](BioArtifacts.lean).

---

## Pinned Public External Artifacts (`baochip/bio-sim` @ `32150da23303706d1ef943f08e6ef62a278ff9c2`)

All five public external files are pinned in [`BioArtifacts.lean`](BioArtifacts.lean) and verified
fail-closed by `BioNetlistLocate` and `fetch_bio_netlist.sh`:

| File | Upstream Permalink | Size (bytes) | SHA-256 |
| :--- | :--- | ---: | :--- |
| `bio-labeled-redacted.v` | [GitHub blob](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/bio-labeled-redacted.v) (`510,652` lines, `971` modules, `11,849` FF bits) | `10,399,630` | `8c50c892313ad792b16270250478fd12828018a61ac608c5a70a52167a01c483` |
| `stdcells_rtl.v` | [GitHub blob](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/stdcells_rtl.v) (`238` behavioural stdcell models) | `78,181` | `652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531` |
| `mbdff.v` | [GitHub blob](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/mbdff.v) (multi-bit scan flop models) | `4,658` | `a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff` |
| `oss_replacements.v` | [GitHub blob](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/oss_replacements.v) (open-source bridge replacement models) | `11,019` | `215393d6693735afe1697259da5d76aeb09ba663c430835f46ebcfb2725c9699` |
| `bio_bdma_netlist_wrapper.v` | [GitHub blob](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/bio_bdma_netlist_wrapper.v) (netlist integration wrapper) | `78,377` | `b93c4155473c00a7a78b31e61a575518deaf2e1d20aae5fd09ab40cb76bde28c` |

Note on `CM7AAB_DW_640`: `bio-labeled-redacted.v` contains `971` module definitions (`968` modules
matching `bio_bdma` and its submodules, plus `CM7AAB_DW_640`, `cm7aab_ahb_DW320`, and
`cm7aab_axi_DW320`). `BioCells.lean` and `BioElab.lean` keep `CM7AAB_DW_640` as an explicit
blackbox cut for `bio_bdma` whole-block CEC.

---

## Trust Boundary, Assumptions, and Limitations

- **`VSP1` and netlist-elaborator TCB:** `VSP1` (`VerilogSpanNative.ByteSpanNetlistSat`) verifies
  contiguous byte-span partitioning of SHA-256-pinned `bio-labeled-redacted.v` and `ELAG`
  structural/dead-net self-consistency; it does **not** parse Verilog cell semantics or prove that
  the extracted `ElabNetlist` matches the Verilog gate semantics of the raw bytes. Therefore, the
  Lean netlist elaborator (`Parser`, `Hier`, `ClockTrace`, `BioElab`, `D-MB-CDN` async-clear
  override on `MB{2,4}SRLSDFCNQD`, `tieUndrivenBioModOutputs`, CTS clock aliasing,
  `emitElabAigWitness`) and `BioCells` remain in the TCB alongside Lean's kernel and the narrow
  `_native_obs` runtime execution axiom for the `8` verified x86-64 images.
- **Cell-library audit boundary:** `BioCellAudit.lean` checks all `130` cell entries and `12`
  pure-Lean composite wrappers inside Lean's kernel (`<= std3`), while external companion
  equivalence (`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`) is checked by the opt-in Tier-1
  `IO` executable `bio_cell_audit` rather than inside Lean's kernel.
- **`D-MB-CDN` modeling (`3,348` FFs):** Vendor `mbdff.v` models `MB{2,4}SRLSDFCNQD` with
  synchronous clear, whereas silicon `bio-labeled-redacted.v` uses them (`48` `MB2` + `813` `MB4` =
  `3,348` FF bits) for asynchronous active-low clear registers; `BioCells.lean` follows silicon
  semantics and `BioCellAudit.bio_d_mb_cdn_async_vs_sync_separation` records the difference
  explicitly.
- **Alignment, cuts, and harness ties:** `BioAlign.lean` (`17` Batch 1 modules = `3,613` FF),
  `BioAlignBatch2.lean` (`133` Batch 2 modules = `5,826` FF; combined `150` modules = `9,439` FF),
  and `BioWholeBlockAlign.lean` / `BioWholeBlockShards.lean` (`11,849` FF + `1,297` PO across `47`
  shards) cover the submodule and whole-block boundaries. `BioFunctionalPins` constrains
  `test_se = cmatpg = cmbist = 0` (`sramtrm[2:0]` is left unconstrained because it has `0` internal
  connections in both RTL and silicon), while `385` non-Quartz DFT/BIST inputs are held `0` by the
  elaboration harness and `encodePhysPiOfEmap`. `CM7AAB_DW_640` is kept as an explicit blackbox
  cut (`135` constant tie-off cut POs are checked standalone outside `BioZeroGapCert`), and the
  `4 × bioram1kx32` SRAM macros are modeled behaviorally.

---

## Running the Loader Self-Test

```bash
# Build Tier-1 loader library and CI-safe test executable (from tier1/):
cd tier1 && lake build --wfail Bao1xBioNetlist bio_netlist_locate_test

# CI mode (no external netlist present, verifies fail-closed error + NIST SHA-256 vectors):
env -u BAOCHIP_BIO_NETLIST_DIR .lake/build/bin/bio_netlist_locate_test

# Live mode (verifies exact size and SHA-256 of bio-labeled-redacted.v and all 4 companions):
../LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/fetch_bio_netlist.sh /tmp/bao1x_bio_netlist
BAOCHIP_BIO_NETLIST_DIR=/tmp/bao1x_bio_netlist .lake/build/bin/bio_netlist_locate_test
```

See [`../README.md`](../README.md) for the BIO subsystem overview and
[`tier1/Bao1xBioNetlist/README.md`](../../../../../../../tier1/Bao1xBioNetlist/README.md) for all
Tier-1 BIO drivers.
