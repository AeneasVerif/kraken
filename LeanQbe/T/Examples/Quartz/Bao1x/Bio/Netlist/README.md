# `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist`: BIO Netlist Placeholder, Cell Library, Alignment, and Confidentiality Guard

This directory holds the Tier-0 (`<= std3`) BIO netlist definitions, artifact pins, cell-library
audit, per-module and whole-block alignment specs, modular `W2AG` flattening, silicon-miter
composition and L2↔L6 transfer seam cores, and the checked-in **one-line placeholder**
[`bio_netlist_redacted.v`](bio_netlist_redacted.v) for the Baochip-1x BIO (`bio_bdma`) gate-level
netlist.

---

## Contents (`9` `.lean` files, `9,121` LOC)

| File | LOC | Role |
| :--- | ---: | :--- |
| [`BioArtifacts.lean`](BioArtifacts.lean) | `223` | Size and SHA-256 pins for `bio_netlist_redacted.v` and its 4 non-public companions, plus placeholder predicates (`8` headlines in `scripts/headlines.d/bio_s0.txt`). |
| [`BioCells.lean`](BioCells.lean) | `542` | `130`-cell BIO standard-cell library (`92` combinational cells, `24` 1-bit sequential/ICG/latch primitives + `SDFSNQD`, `12` pure-Lean composite sequential wrapper ASTs with zero checked-in `.v` files including `D-MB-CDN` async-clear `MB{2,4}SRLSDFCNQD`, `2` macro/blackbox entries `bioram1kx32` and `CM7AAB_DW_640`). |
| [`BioCellAudit.lean`](BioCellAudit.lean) | `1,086` | Kernel-checked inventory accounting, well-formedness, combinational/sequential/wrapper truth tables, and `bio_d_mb_cdn_async_vs_sync_separation` (`25` headlines in `scripts/headlines.d/bio_netlist_frontend.txt`). |
| [`BioAlign.lean`](BioAlign.lean) | `605` | Pure Tier-0 `cecPost → TraceEquiv` bridges (`quartzSeq_bvTraceEquiv_{elabNetlist,aiger}_of_cecPost`) and declarative alignment specs for the `17` Batch 1 leaf modules (`3,613` FF; `11` headlines in `scripts/headlines.d/bio_module_cec.txt`). |
| [`BioAlignBatch2.lean`](BioAlignBatch2.lean) | `1,352` | Declarative alignment specs and `qPicoRv32Shell` for the `133` Batch 2 modules (`5,826` unique FFs across S8 primitives, AXI-Lite host/core fabric, `74` `apb_sfr2_*` instances, and `4` `picorv32` core shells; combined Batch 1 + Batch 2 = `150` modules / `9,439` FFs; `13` headlines in `scripts/headlines.d/bio_module_cec_batch2.txt`). |
| [`BioWholeBlockAlign.lean`](BioWholeBlockAlign.lean) | `1,410` | `11,849`-FF bijective `RMap` (`buildBio11849RMap`), `1,039`-bit PI and `1,297`-bit PO alignment, and `47`-shard partition (`36` non-mul FF + `1` `mul_rd_ff_256` + `10` PO = `13,146` outputs) with kernel-checked coverage/disjointness (`bio_whole_block_align.txt`). |
| [`BioWholeBlockShards.lean`](BioWholeBlockShards.lean) | `1,153` | Kernel-checked `59`-function modular `W2AG` v1 package for `11,849`-FF `qBioBdma` / `qBioBdmaSiliconWrap` (`bioBdmaModWordPkg_wf`, `bioBdmaModWordPkg_sound`, `bioBdmaQuartzPkgSb_{valid,parse}`; `18` total headlines in `scripts/headlines.d/bio_whole_block_align.txt` across `BioWholeBlockAlign` + `BioWholeBlockShards`). |
| [`BioZeroGapCore.lean`](BioZeroGapCore.lean) | `2,485` | Tier-0 silicon-miter composition core instantiating `ZeroGapGeneric.ChipZeroGapSpec`: `BioFunctionalPins` (`test_se = cmatpg = cmbist = 0`, disconnected `sramtrm[2:0]` unconstrained), `canonicalBioPiLit_ok`, `projBioOut_getLsbD_eq_srcBit`, `bvp1_unsat_of_ariscaSpec1_fast` (ARiSCA `spec = 1` → `BVP1` bridge), `O(1)` boundary-slice lemmas, and `bio_zero_gap_live` (`22` headlines in `bio_zero_gap_core.txt`). |
| [`BioZeroGapTransfer.lean`](BioZeroGapTransfer.lean) | `265` | Tier-0 L2↔L6 seam connecting `BioZeroGapCert` to `TopSiliconTransfer.BioSiliconStepEquiv`, `BioSiliconTopProps`, and 11-property `BioSiliconAllTopProps`, plus `bioZeroGapCert_self_seam_check` (`5` headlines; `27` total headlines in `scripts/headlines.d/bio_zero_gap_core.txt` across `BioZeroGapCore` + `BioZeroGapTransfer`). |
| [`bio_netlist_redacted.v`](bio_netlist_redacted.v) | `1` | Canonical 1-line (`293`-byte) invalid-Verilog placeholder (never replace in git). |
| [`FRONTEND_NOTES.md`](FRONTEND_NOTES.md) | — | Recorded structural census, clock/reset/PO breakdown, DFT tie list, cut list, and worked per-module lowering metrics (names and counts only; no netlist excerpts). |
| [`ZEROGAP_REUSE.md`](ZEROGAP_REUSE.md) | — | Silicon-miter pipeline reuse analysis, synthesis boundary-crossing audit, and implementation status across Baochip-1x and BIO. |

---

## Why `bio_netlist_redacted.v` Is a Placeholder

The taped-out BIO gate-level netlist (`bio_netlist_redacted.v`) and its four non-public companion
files (`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`, `bio_bdma_netlist_wrapper.v`) are
**confidential external artifacts** and must **never** be committed to this repository — not as
files, not as excerpts, not temporarily, and not as unit-test fixtures.

To enforce this fail-closed, `bio_netlist_redacted.v` in git is a single newline-terminated line
(`293` bytes, SHA-256 `855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad`) starting
with `PLACEHOLDER_REPLACE_ME:` that is deliberately invalid Verilog and explains how to supply the
real netlist.

---

## How to Supply the Real Netlist

### Preferred: Environment Variable (`BAOCHIP_BIO_NETLIST_DIR`)

Keep the repository working tree untouched and point `BAOCHIP_BIO_NETLIST_DIR` at an external
directory containing `bio_netlist_redacted.v` and the four non-public companion files:

```bash
export BAOCHIP_BIO_NETLIST_DIR=/path/to/dir-with-bio-netlist-and-companions
```

All Tier-1 live targets locate the netlist and companions via
[`tier1/Bao1xBioNetlist/BioNetlistLocate.lean`](../../../../../../../tier1/Bao1xBioNetlist/BioNetlistLocate.lean)
using `$BAOCHIP_BIO_NETLIST_DIR/<filename>` when set.

### Alternative: Local Working-Tree Override (Never Stage)

If `BAOCHIP_BIO_NETLIST_DIR` is unset, `BioNetlistLocate.bioNetlistPath` falls back to this
directory's `bio_netlist_redacted.v`. Overwriting it locally is discouraged:
- Never run `git add` on it (nor `git add -A`, `git add .`, or `git commit -a`).
- The four companion filenames (`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`,
  `bio_bdma_netlist_wrapper.v`) are listed in [`.gitignore`](../../../../../../../.gitignore) under
  this directory, while `bio_netlist_redacted.v` itself is tracked.
- `scripts/check_bio_netlist_placeholder.sh` warns on `stderr` when the working-tree copy differs
  from the index, and `scripts/preflight.sh` step `1c` (100 KB non-`.lean` large-file guard)
  rejects a modified 9.99 MB working-tree file until restored with
  `git checkout -- LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v`.

---

## Expected External Artifacts (Sizes and SHA-256 Pins)

All five non-public external files are pinned in [`BioArtifacts.lean`](BioArtifacts.lean) and
checked fail-closed by `BioNetlistLocate`:

| File | Role | Size (bytes) | SHA-256 |
| :--- | :--- | ---: | :--- |
| `bio_netlist_redacted.v` | Redacted `bio_bdma` gate-level netlist (`488,952` lines, `968` modules, `11,849` FF bits) | `9,992,158` | `1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef` |
| `stdcells_rtl.v` | Behavioural standard-cell models (`238` cells) | `78,181` | `652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531` |
| `mbdff.v` | Multi-bit scan flip-flop behavioural models | `4,658` | `a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff` |
| `oss_replacements.v` | Open-source bridge replacement models | `11,019` | `215393d6693735afe1697259da5d76aeb09ba663c430835f46ebcfb2725c9699` |
| `bio_bdma_netlist_wrapper.v` | Netlist integration wrapper around `bio_bdma` | `78,377` | `b93c4155473c00a7a78b31e61a575518deaf2e1d20aae5fd09ab40cb76bde28c` |

Checked-in placeholder (tracked in git):

| File | Role | Size (bytes) | SHA-256 |
| :--- | :--- | ---: | :--- |
| `bio_netlist_redacted.v` (in git) | One-line invalid-Verilog placeholder (`1` line) | `293` | `855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad` |

---

## Guard Script and Preflight Enforcement

[`scripts/check_bio_netlist_placeholder.sh`](../../../../../../../scripts/check_bio_netlist_placeholder.sh)
is a thin wrapper around [`scripts/_bio_guard.py`](../../../../../../../scripts/_bio_guard.py) and
[`scripts/_bio_guard_decoders.py`](../../../../../../../scripts/_bio_guard_decoders.py) (cache
version `bio_guard_scan_v14.json`), wired into
[`scripts/preflight.sh`](../../../../../../../scripts/preflight.sh) as step `1d` and self-tested by
[`scripts/test_check_bio_netlist_placeholder.py`](../../../../../../../scripts/test_check_bio_netlist_placeholder.py)
(plus `_r103.py` and `_r104.py`). It fails closed across `HEAD`, the git index, commit messages and
tags (`<= 64 KiB`), `refs/{notes,stash,tags}`, and commit/object history (`<base>..HEAD` unioned
with the discovered branch base, or `--all-refs`) unless:

1. `HEAD`, the git index (stage `0`), and every scanned commit touching the path hold the exact
   canonical placeholder at `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v`
   (mode `100644`, `293` bytes, canonical SHA-256).
2. `Bio/Netlist/` obeys a strict allowlist: only exact `bio_netlist_redacted.v` and non-hidden
   `.lean`/`.md` files (with no forbidden stems or embedded EDA/archive extensions) are permitted;
   Verilog/EDA/archive extensions and whitespace/control-character path tricks are also rejected
   anywhere under `Bio/` or `tier1/Bao1xBioNetlist/`.
3. No tracked file anywhere in the repo (outside exact `bio_netlist_redacted.v`) matches any of the
   five confidential stems case-insensitively.
4. Every non-UTF-8 / NUL / control-byte binary blob is rejected repo-wide by default unless its
   exact `(size, SHA-256)` appears in `ALLOWED_BINARY_BLOBS` (never permitted under `Bio/` or
   `tier1/Bao1xBioNetlist/`). No tracked or pathless-tag blob may match any of the five pinned
   confidential `(size, SHA-256)` digests or contain archive/compression magic (offset-0, embedded,
   or decoded Layer-2 payloads).
5. A single-pass `O(N)` comment-stripping token accumulator (`_bio_guard_decoders.py`) decodes
   wrapped/quoted/nested Base64, Hex, Base32, Base85, Ascii85, UTF-16/UTF-32, and string escapes
   (with fail-closed cross-encoding depth caps and decoy-depth checks) and scans decoded payloads
   against confidential digests, archives, and Verilog markers.
6. Plaintext non-`.lean`/non-`.md` blobs are scanned for confidential BIO netlist/cell markers, and
   `.lean`/`.md` blobs are scanned for Verilog module-body dumps and gate-level stdcell
   instantiations (`>= 1` in `.md`, `>= 40` in `.lean`), with strict self-script caps on the guard
   modules themselves.
7. No tracked file under `Bio/` or `tier1/Bao1xBioNetlist/` exceeds `1 MiB` or uses a symlink
   (`120000`) or gitlink (`160000`).

---

## Recorded Parser and Loader Rejection Messages

The checked-in placeholder fails closed across every entry point rather than parsing as an empty
design:

- **Yosys 0.65** (`yosys -p "read_verilog LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v"`, exit code `1`):
  ```text
  LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v:1: ERROR: syntax error, unexpected TOK_ID
  ```
- **Lean structural-Verilog parser** (`LeanQbe.T.Examples.Cec.Netlist.parseDesign` / `parseModule`):
  ```text
  line 1: expected `module`, got identifier `PLACEHOLDER_REPLACE_ME`
  ```
- **Tier-1 BIO netlist loader** (`BioNetlistLocate.readBioNetlist` when `BAOCHIP_BIO_NETLIST_DIR` is unset):
  ```text
  BioNetlistLocate: `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v` is the placeholder, not the BIO netlist; set BAOCHIP_BIO_NETLIST_DIR=<dir containing bio_netlist_redacted.v and its 4 companions> (expected 9992158 bytes, sha256 1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef); see LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/README.md. NEVER commit the real netlist.
  ```

---

## Trust Boundary, Assumptions, and Limitations

- **`VSP1` and netlist-elaborator TCB:** `VSP1` (`VerilogSpanNative.ByteSpanNetlistSat`) verifies
  contiguous byte-span partitioning of SHA-256-pinned `bio_netlist_redacted.v` and `ELAG`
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
  synchronous clear, whereas silicon `bio_netlist_redacted.v` uses them (`48` `MB2` + `813` `MB4` =
  `3,348` FF bits) for asynchronous active-low clear registers; `BioCells.lean` follows silicon
  semantics and `BioCellAudit.bio_d_mb_cdn_async_vs_sync_separation` records the difference
  explicitly.
- **Alignment, cuts, and harness ties:** `BioAlign.lean` (`17` Batch 1 modules = `3,613` FF),
  `BioAlignBatch2.lean` (`133` Batch 2 modules = `5,826` FF; combined `150` modules = `9,439` FF),
  and `BioWholeBlockAlign.lean` / `BioWholeBlockShards.lean` (`11,849` FF + `1,297` PO across `47`
  shards) cover the submodule and whole-block boundaries. `BioFunctionalPins` constrains
  `test_se = cmatpg = cmbist = 0` (`sramtrm[2:0]` is left unconstrained because it has `0` internal
  connections in both RTL and silicon), while `385` non-Quartz DFT/BIST inputs are held `0` by the
  elaboration harness and `encodePhysPiOfEmap`. `CM7AAB_DW_640` is an unmodeled redacted blackbox
  cut (`135` constant tie-off cut POs are checked standalone outside `BioZeroGapCert`), and the
  `4 × bioram1kx32` SRAM macros are modeled behaviorally.

---

## Running the Loader Self-Test

```bash
# Build Tier-1 loader library and CI-safe test executable (from tier1/):
cd tier1 && lake build --wfail Bao1xBioNetlist bio_netlist_locate_test

# Placeholder-only mode (CI-safe):
env -u BAOCHIP_BIO_NETLIST_DIR .lake/build/bin/bio_netlist_locate_test

# Live mode (verifies exact size and SHA-256 of the real netlist and all 4 companions):
BAOCHIP_BIO_NETLIST_DIR=/path/to/external/rtl .lake/build/bin/bio_netlist_locate_test
```

See [`../README.md`](../README.md) for the BIO subsystem overview and
[`tier1/Bao1xBioNetlist/README.md`](../../../../../../../tier1/Bao1xBioNetlist/README.md) for all
Tier-1 BIO drivers.
