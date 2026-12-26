# Baochip-1x Silicon-Miter Pipeline Reuse Analysis & Implementation Record (`ZEROGAP_REUSE`)

Scope: Stage-by-stage audit of the main-chip (`cram_axi`, `11,548` FFs) silicon-miter verification
pipeline, empirical assessment of the compositional per-module alternative on the hierarchical BIO
(`bio_bdma`, `11,849` FFs) netlist, shared Tier-0 generic interfaces (`ZeroGapSlice`,
`ZeroGapGeneric`, `MulCutAigBridge`), and implementation status of the Wave-3 BIO whole-block
pipeline.

*Confidentiality note:* This document contains no netlist excerpts or non-public companion content
— only public RTL module/port names, cell-type names, structural counts, and Lean module
interfaces.

---

## 1. Executive Summary & Implementation Status

1. **Shared Tier-0 machinery extracted (`ZeroGapSlice`, `ZeroGapGeneric`, `MulCutAigBridge`):**
   Workstream S12 extracted the chip-agnostic wire-slicing and multi-cut miter composition
   machinery out of `Bao1x/Netlist/ZeroGapCore.lean` (now `1,373` LOC, down from `2,149` LOC) into
   shared Tier-0 modules under `LeanQbe/T/Examples/Cec/Netlist/`:
   - `ZeroGapSlice.lean` (`1,059` LOC): `O(1)` wire-parser extractors, `SizedBytes` framing, GMP
     fast concatenation, divide-and-conquer `checkSbWords`, and native postcondition lifters.
   - `ZeroGapGeneric.lean` (`391` LOC): `ChipZeroGapSpec`, `ChipZeroGapCert`, `LiveMulCutSbBundle`,
     and `chip_zero_gap_live`.
   - `SiliconMiterBridge.lean` (`656` LOC): `MulCutShardBundle`, `MultiCutFullMiterBundle`
     supporting `0`, `1`, `4`, or arbitrary `N` multiplier-cut shards, and
     `qSeqSiliconStepEquiv_of_multiCut_posts`.
   - `MulCutAigBridge.lean` (`2,055` LOC): chip-agnostic ARiSCA multiplier cut-substitution bridge.
2. **All `8` verified x86-64 JIT images and wire formats (`SHA-256`, `VSP1`, `ELAG`/`EMAP`,
   `W2AG`/`MWW1`, `ShardCover`, `MulCut` v2/`MCL1`, `CEC2`, and `ARiSCA`) are chip-agnostic**
   and accommodate BIO (`11,849` FFs fits inside `PackedPerm16k` `<= 16,384`; `checkSbWords` depth
   `16` covers `<= 65,536` `u32` words; `9.99 MB` netlist + witnesses fits well below
   `maxNativeArenaBytes = 2^40`; `cecMaxNodes = 67M`, `cecMaxOut = 1M`). For BIO's `33×33→64`
   multipliers, `BioLiveWholeBlock` pairs `MulCutNative` v2 with `NativeAriscaCheck.ariscaProc`
   (`spec = 1`, `8` calls covering `4` Gold + `4` Impl lanes) via
   `BioZeroGapCore.bvp1_unsat_of_ariscaSpec1_fast`.
3. **Hybrid Wave-2 / Wave-3 architecture adopted:**
   - **Wave 2 (Per-module leaf bring-up):** Per-module live CEC (`BioElab.lowerBioSubmodule`,
     `bio_live_leaf_cec` Batch 1 `17` modules = `3,613` FF, `bio_live_batch2_cec` Batch 2 `133`
     modules = `5,826` FF; combined `150` modules = `9,439 / 11,849` unique FFs via QBE-IR in `IO`)
     validated BIO Quartz leaves against their netlist submodules.
   - **Wave 3 (Flat whole-block miter):** Flat whole-block elaboration (`Hier.flattenDesign` →
     `cutBlackboxes` → `elaborateModuleMultiClock` → `ticksToEnables` → `ELAG`/`VSP1`/`EMAP`
     against `59`-fn modular `W2AG`/`MWW1` of `qBioBdmaSiliconWrap`, sharded into `47` shards via
     `ShardCoverNative` + `MulCutNative` v2 + `Tier1.Host.CecX64` + `Tier1.Host.AriscaCheckX64`)
     reuses the existing verified x86-64 checker architecture without introducing new hierarchical
     native images. Tier-0 composition lives in `BioWholeBlockAlign.lean`,
     `BioWholeBlockShards.lean`, `BioZeroGapCore.lean`, and `BioZeroGapTransfer.lean`; opt-in live
     execution lives in `tier1/Bao1xBioNetlist/BioLiveWholeBlock{Cec,}.lean` (`47/47` shards =
     `13,146` outputs, `<= std3` + `111` pinned `_native_obs` across `8` x86-64 images).
   - **Why pure compositional per-module proof composition was not chosen for Wave 3:** Empirical
     inspection of `bio-labeled-redacted.v` shows **0 reused module definitions across all 931
     reachable submodule instantiations** (every repeated RTL block was uniquified by synthesis),
     **169 modules with cross-boundary DFT scan ports**, and **38 modules with post-CTS /
     cross-boundary clock-gating ports** (where parent-owned ICGs drive gated clocks across child
     boundaries). Flattening before `ClockTrace` resolves cross-boundary clock/scan edges in one
     pass while `ModularFlatten` (`W2AG`) keeps the Quartz side modular and `ShardCoverNative`
     keeps the CEC side module-sharded.
4. **Explicit `VSP1` and netlist-elaborator TCB boundary:**
   Across both `cram_axi` and `bio_bdma`, `VSP1` (`VerilogSpanNative.ByteSpanNetlistSat`) verifies
   contiguous byte-span partitioning of the SHA-256-pinned netlist bytes and `ELAG`
   structural/dead-net self-consistency. It does **not** parse Verilog cell semantics or prove that
   the extracted `ElabNetlist` matches the Verilog gate semantics of the raw bytes. The Lean
   netlist elaborator (`Parser`, `Hier`, `ClockTrace`, `Elab`, `D-MB-CDN` async-clear override on
   `MB{2,4}SRLSDFCNQD`, `tieUndrivenModOutputs`, CTS clock aliasing, `emitElabAigWitness`) and
   cell library (`tsmcLib` / `BioCells`) therefore remain in the TCB for `nlBs → w : ElabAigWire`.

---

## 2. Stage-by-Stage Reuse Audit & Implementation Record

### Stage 0 — Artifact SHA-256 Pinning & Cell-Library / Wrapper Audit

Main-chip files: `Bao1x/Netlist/{StdCells51,StdCellsSeq,CellLibAudit}.lean`,
`tier1/Bao1xNetlist/{Sha256Attest,WrapperAudit}.lean`.
BIO files: `Bio/Netlist/{BioArtifacts,BioCells,BioCellAudit}.lean`,
`tier1/Bao1xBioNetlist/{BioNetlistLocate,BioCellLiveAudit}.lean`.

- **Shared / reused:** `CellLib` (`Cec/Netlist/Cells.lean`), `113` of BIO's `130` leaf cell types
  from `StdCells51` / `StdCellsSeq`, and `NativeHmacHkdf.sha256HashProc` for verified x86-64
  SHA-256 attestation.
- **BIO implementation:**
  - `BioCells.lean` (`542` LOC) extends the shared primitives with `17` BIO-specific cell types:
    `6` combinational (`INR4D`, `MUX2ND`, `MUX3D`, `MUX4D`, `ND3OPTD`, `XNR3D`), `7` one-bit
    sequential primitives (`SDFCND`, `SDFCNOPTBD`, `SDFCNQNOPTBAD`, `SDFQNOPTBAD`, `SDFQNOPTQD`,
    `SDFSND`, `SDFSYNQND`), `2` multi-bit async-set composite wrappers (`MB2SRLSDFSNQD`,
    `MB4SRLSDFSNQD`), and `2` blackboxes (`bioram1kx32`, `CM7AAB_DW_640`). All `12` composite
    wrappers are pure-Lean `NetlistModule` ASTs (no checked-in `.v` files).
  - `BioCellAudit.lean` (`1,086` LOC, `25` headlines in `bio_netlist.txt`) verifies all
    `130` cell entries and `bio_d_mb_cdn_async_vs_sync_separation` in Lean's kernel (`<= std3`).
  - `BioArtifacts.lean` (`143` LOC) pins `bio-labeled-redacted.v` and its `4` public
    companions; `BioNetlistLocate` checks sizes/digests fail-closed in `IO`, `bio_cell_audit`
    performs exhaustive Level-(a) companion comparison in `IO`, and `BioLiveWholeBlock` /
    `BioMulAriscaLive` / `BioLivePioDividerThm` attest `bio-labeled-redacted.v` via verified
    x86-64 `sha256HashProc`.

### Stage 1 — Netlist Parsing, Harnessing, Flattening, Blackbox Cutting & Multi-Clock Elaboration

Shared files: `Cec/Netlist/{Parser,Hier,Lower,ClockTrace,SiliconAlign}.lean` (`SiliconAlign.lean`:
`944` LOC).
Chip drivers: `Bao1x/Netlist/WholeChipAlign.lean` + `tier1/Bao1xNetlist/LiveWholeChip.lean`
(`1,045` LOC); `tier1/Bao1xBioNetlist/BioElab.lean` (`1,288` LOC).

- **Trust status (TCB):** Front-end elaboration (`Parser`, `Hier.flattenDesign`, `cutBlackboxes`,
  `ClockTrace`, `elaborateModuleMultiClock`, `ticksToEnables`, `D-MB-CDN` async-clear override on
  `MB{2,4}SRLSDFCNQD`, `tieUndrivenModOutputs`, CTS clock aliasing, and `emitElabAigWitness`)
  produces `ElabNetlist` / `ElabAigWire` from the SHA-256-pinned Verilog bytes. Because `VSP1`
  verifies contiguous byte-span partitioning and `ELAG` structural consistency rather than parsing
  Verilog cell semantics, **Stage 1 elaboration remains in the TCB** for the `nlBs → w` step
  (cross-checked end-to-end against `qBaochip1xSiliconWrap` / `qBioBdmaSiliconWrap` via CEC and
  ARiSCA). Note: `Lower.lowerNetlistDomains_sound` (`<= std3`) proves bit-exact semantics for
  `elaborateModuleMultiClock` + `lowerElabToAigDomains`, and `Hier.flattenAndLowerDesign_sound`
  proves single-clock flattening soundness, though the live `ELAG`/`VSP1` path uses
  `emitElabAigWitness` rather than in-kernel `lowerElabToAig`.
- **BIO front-end outcomes (resolved in `BioElab.lean`):**
  - `cutBlackboxes` handles BIO's heterogeneous blackboxes (`4 × bioram1kx32` with `15` ports each
    and `1 × CM7AAB_DW_640` with `108` ports) without modifying generic `SiliconAlign`.
  - `bio-labeled-redacted.v`'s `36` `SNPS_CLOCK_GATE_HIGH_cm7aab_*` and `3` `CM7AAB`/`cm7aab_*`
    modules pass validation and are excluded during `Hier.flattenDesign` from the top module
    because `CM7AAB_DW_640` is classified as an explicit blackbox cut.
  - Inside `rbspmux`, `CKMUX2D` + `AN2D` drives only the `bioram1kx32.clk` blackbox input pin
    (zero flip-flops sit downstream of the RAM clock mux), so `ClockTrace` traces all `11,849`
    flops across the `4` canonical domains (`8,900` `aclk↑`, `2,491` `pclk↑`, `330` `hclk↑` after
    aliasing `clock_opt_cts_func1_{ZCTSNET_7,ctosc_gls_5}` to `hclk`, and `128` `aclk↓`) with no
    changes to generic `ClockTrace`.
  - `BioElab.lowerBioSubmodule{FromDesign,}` supports Wave-2 per-module elaboration with automatic
    CTS port aliasing (`autoAliasCtsTo?`) and dual-clock `portAliases`.

### Stage 2 — Right-Half Structural Checkers (`ELAG` + `VSP1` + `EMAP`)

Shared files: `Cec/ElabAigNative/{Spec,Cert,Emit,MiterLinkSpec}.lean`,
`Cec/VerilogSpanNative/{Spec,Cert,SiliconEmit}.lean`,
`Cec/Netlist/SiliconMiterBridge.lean` (`ElabRightBundle`, `siliconStepOfElabWire`,
`encodePhysPiOfEmap`).

- **What it proves:**
  - `elabAigCheckProc` (`NativeElabAig`, `rc = 1`): `checkElabAigWire elabBs = true`, yielding
    `parseElabAigWire elabBs = some w`, `w.toAig.Wf`, and reactive agreement of PIs, flops, POs,
    and primitive ops in `w`.
  - `elabToMiterCheckProc` (`NativeElabAig`, `rc = 1`): `checkElabToMiterWire elabBs origBs emapBs
    = true`, proving `elabWire_eq_origProb_right` (`w` evaluates identically to `origProb.outs[*].2`).
  - `verilogSpanCheckProc` (`NativeVerilogSpan`, `rc = 1`): `checkVerilogSpanWire nlBs elabBs vspBs
    = true`, proving `ByteSpanNetlistSat nlBs w v env` (4 linear passes: contiguous byte-span
    partitioning of `nlBs`, acyclic span-anchored instance indices and `ELAG` port-binding
    equalities, `ELAG` op/flop/cut consistency, and clock-hop / dead-net isolation).
- **Chip-agnostic reuse:** Completely shared across `cram_axi` and `bio_bdma` with no native image
  changes; BIO's `~100k` `ELAG` variables stay far below `elabAigMaxVar = 0x3FFFFFFF`.
- **TCB boundary (aligned with `VerilogSpanNative/Spec.lean`):** `ByteSpanNetlistSat` checks
  contiguous byte-span partitioning of `nlBs` and internal self-consistency against `ELAG`. It
  does **not** parse Verilog syntax, verify cell-type truth tables or port-to-net connectivity in
  `nlBs`, require every Verilog statement to have a `VSP1` cell/instance record, or semantically
  bind `instIdx` to text inside `v.spans`. `SiliconEmit.buildElagBridgeTables` fails closed on
  `nInsts == 0` and assigns `instIdx := k % nInsts`. The Lean netlist elaborator (`Parser`, `Hier`,
  `ClockTrace`, `Elab`, `D-MB-CDN` override, `tieUndrivenModOutputs`, CTS aliasing,
  `emitElabAigWitness`) therefore remains in the TCB for `nlBs → w`.

### Stage 3 — Left-Half Modular Quartz Flattening & `MWW1` Checker (`WordAigNative`)

Shared files: `Quartz/Backend/ModularFlatten.lean`,
`Quartz/Backend/WordAigNative/{ModSpec,ModSound,ModEmit,Cert}.lean`,
`Bao1x/Netlist/QuartzWordCerts/Codec.lean` (`717` LOC, zero Bao1x imports).
Chip files: `Bao1x/Netlist/QuartzWordCerts.lean` (`62` functions);
`Bio/Netlist/BioWholeBlockShards.lean` (`1,153` LOC, `59` functions).

- **What it proves:**
  - `BioWholeBlockShards` (`<= std3`, `0` `_native_obs`): directly imports
    `QuartzWordCerts.Codec` (not yet moved to `Quartz/Backend/`) and proves `bioBdmaModWordPkg_wf`,
    `bioBdmaModWordPkg_sound`, `bioBdma_modWordPkg_sound`, `bioBdmaQuartzPkgSb_valid`, and
    `bioBdmaQuartzPkgSb_parse` across `59` modular functions (reusing replicated BIO blocks such as
    `qPicoRv32`, `qRegFifo`, `qPioDivider`, `aliasSfrBank`, `qAxilCdc`, and `qAxilFilter` via
    `.call` without inlining).
  - `modWordToMiterCheckProc` (`NativeWordAig`, `rc = 1`): proves `modWordPkg_eq_origProb_left_of_post`
    (`m.stepFn` agrees bit-for-bit with `origProb.outs[*].1`).

### Stage 4 — Register, PI, PO Alignment, Sharding & Negative-Control Mutants

Shared files: `Cec/Netlist/{RMapBuilder,RMapBijectivity,SiliconAlign,NativeWitnessEmit}.lean`.
Chip files: `Bao1x/Netlist/WholeChipAlign.lean` (`1,474` LOC);
`Bio/Netlist/BioWholeBlockAlign.lean` (`1,410` LOC).

- **Reused machinery:** `RMapBuilder.buildPermFromNetlistFlops`, `RMapBijectivity.PackedPerm16k`
  (`n <= 16,384`, covering both `11,548` and `11,849`), `SiliconAlign`, and `NativeWitnessEmit`.
- **BIO implementation (`BioWholeBlockAlign.lean`):** Maps all `11,849` elaborated flops to
  `BioBdmaState`, aligns `1,039` Gold PIs and `1,297` Gold POs (accounting for `55` undriven top
  bits, `67` scan outputs, `4` RAM `.clk` pins, `31` allowlisted bridge clock/scan/CTS pins, and
  `135` functional `peri_axi2ahb` constant tie-offs), and proves coverage and pairwise
  disjointness for the `47`-shard partition (`36` non-mul FF + `1` `mul_rd_ff_256` + `10` PO =
  `13,146` compare points).

### Stage 5 — Full-Miter Verification (`ShardCoverNative` + `MulCutNative` v2 + `CEC2` + `ARiSCA`)

Shared files: `Cec/{ShardCoverNative,MulCutNative}/*`, `Cec/Netlist/{SiliconMiterBridge,MulCutAigBridge}.lean`,
`Bao1x/Netlist/{CecCore,AriscaBridge,Layer4Core}.lean` (`1,210`, `113`, `261` LOC),
`tier1/Bao1xNetlist/{JitCecCore,AriscaMulBridge}.lean` (`475`, `213` LOC).

- **Multi-cut generalization landed:** `SiliconMiterBridge.MultiCutFullMiterBundle` generalizes
  the single-cut main-chip `FullMiterNativeBundle` to `cutShards : List MulCutShardBundle`,
  supporting `0`, `1`, or `N` multiplier-cut shards uniformly.
- **BIO multiplier closure:** All `4 × 64 = 256` multiplier `rd` flops sit in a single
  `mul_rd_ff_256` cut shard (`Shard 47`, `4` lanes of `64` bits, zero retiming, pure combinational
  cone `rs1[32:0], rs2[32:0] → rd_d[63:0]`). `BioZeroGapCore.bvp1_unsat_of_ariscaSpec1_fast`
  bridges `NativeAriscaCheck.ariscaProc` (`spec = 1`, `8` calls: `4` Gold + `4` Impl) directly into
  `LiveMulCutSbBundle.hArisca`, paired with `NativeMulCut` (`aigCutSubstCheckProc` × `2` +
  `mulCutLinkCheckProc` `MCL1` × `1`) and `Tier1.Host.CecX64` (`mul_rd_256_shell`).

### Stage 6 — Boundary Alignment, Master Composition & Tier-1 Ground Declaration

Shared Tier-0 files: `Cec/Netlist/SiliconMiterBridge.lean` (`656` LOC),
`Cec/Netlist/ZeroGapSlice.lean` (`1,059` LOC), `Cec/Netlist/ZeroGapGeneric.lean` (`391` LOC).
Main-chip files: `Bao1x/Netlist/{SiliconMiterBao1x,ZeroGapCore}.lean` (`112`, `1,373` LOC),
`tier1/Bao1xNetlist/{WholeAttest,ZeroGapBridge,LiveWholeChip}.lean` (`234`, `797`, `1,045` LOC).
BIO files: `Bio/Netlist/BioZeroGapCore.lean` (`2,485` LOC), `BioZeroGapTransfer.lean` (`265` LOC),
`tier1/Bao1xBioNetlist/{BioLiveWholeBlockCec,BioLiveWholeBlock}.lean` (`650`, `1,803` LOC).

- **Tier-0 reuse landed:** `ZeroGapSlice.lean` and `ZeroGapGeneric.lean` (`ChipZeroGapSpec`,
  `ChipZeroGapCert`, `LiveMulCutSbBundle`, `chip_zero_gap_live`) are instantiated by both
  `ZeroGapCore.lean` (`baochip1xZeroGapSpec`) and `BioZeroGapCore.lean` (`bioZeroGapSpec`).
- **Tier-1 drivers remain per-chip:** Rather than factoring a shared `ChipTier1MetaConfig` library
  (Phase C of the original proposal), `tier1/Bao1xNetlist/{ZeroGapBridge,LiveWholeChip}.lean` and
  `tier1/Bao1xBioNetlist/BioLiveWholeBlock.lean` remain separate chip-specific `MetaM` drivers
  reusing the shared Tier-0 `ZeroGapSlice` / `ZeroGapGeneric` theorems.

### Summary Table

| Stage | Shared Files | Main-Chip Specific | BIO Implementation |
| :--- | :--- | :--- | :--- |
| **0. SHA & Cells** | `Cec/Netlist/Cells`, `NativeHmacHkdf`, `113/130` `StdCells*` primitives | `CellLibAudit`, `Sha256Attest`, `WrapperAudit`, `3` `rdram*` BBs, `12` `.v` wrappers | `BioArtifacts`, `BioCells` (+17 cells, 12 pure-Lean wrappers), `BioCellAudit`, `BioNetlistLocate`, `bio_cell_audit` |
| **1. Front-end (in TCB)** | `Parser`, `Hier`, `Lower`, `ClockTrace`, `SiliconAlign` (`944` LOC) | `buildCramAxiTopHarness`, `LiveWholeChip` (`1,045` LOC) | `BioElab` (`1,288` LOC): whole-block + per-module lowering, `bioram1kx32` & `CM7AAB_DW_640` cuts, CTS aliasing |
| **2. Right Half** | `ElabAigNative/*`, `VerilogSpanNative/*` (all shared) | None | Reused unchanged (`VSP1` syntactic span + `ELAG` consistency; elaborator in TCB) |
| **3. Left Half** | `ModularFlatten`, `WordAigNative/*`, `QuartzWordCerts/Codec` (`717` LOC) | `62`-fn `baochip1xModWordPkg` | `59`-fn `bioBdmaModWordPkg` in `BioWholeBlockShards` (`1,153` LOC) |
| **4. Align & Shard** | `RMapBuilder`, `PackedPerm16k` (`<= 16,384`), `NativeWitnessEmit` | `WholeChipAlign` (`1,474` LOC), `48` shards, `6` mutants | `BioWholeBlockAlign` (`1,410` LOC), `47` shards, `mut_po_irq0` mutant |
| **5. Miter & Solvers** | `ShardCoverNative`, `MulCutNative` v2, `MulCutAigBridge`, `CecCore`, `Layer4Core`, `JitCecCore` | `1` cut shard (`4` `16×16` `AriscaWasmX64` lanes) | `1` grouped cut shard (`mul_rd_ff_256`: `4` `33×33→64` lanes via `8` `AriscaCheckX64` `spec = 1` calls + `CecX64` shell) |
| **6. Composition & Live** | `SiliconMiterBridge` (`656` LOC), `ZeroGapSlice` (`1,059` LOC), `ZeroGapGeneric` (`391` LOC) | `ZeroGapCore` (`1,373` LOC), `SiliconMiterBao1x`, `WholeAttest`, `ZeroGapBridge`, `LiveWholeChip` | `BioZeroGapCore` (`2,485` LOC), `BioZeroGapTransfer` (`265` LOC), `BioLiveWholeBlockCec` (`20.8 s`, `926 MiB` RSS), `BioLiveWholeBlock` (`1,803` LOC, `111` `_native_obs`, `8` images, `282.5 s` across Phases 1–4) |

---

## 3. Compositional Alternative Assessment (Per-Module Equivalence vs. Flat Whole-Block)

### 3.1 What a Compositional Proof Theorem Would Require

To prove whole-block step equivalence of `bio_bdma` by proving each netlist submodule equivalent
to its matching Quartz module and composing them, the composition theorem would need to prove:

> Given a top-level glue circuit `G` and `k` child modules `(M_0, ..., M_{k-1})` (nested to depth
> `4` in BIO) with matching Quartz modules `(Q_0, ..., Q_{k-1})` and glue `Q_G`, if:
> 1. **Per-module step equivalence under interface contract:** for each `s < k`, `M_s` and `Q_s`
>    are single-step equivalent under a local register bijection `rmap_s`, local clock-tick /
>    clock-enable inputs `clkIn_s`, and input precondition `Assume_s` (e.g. tied scan enable,
>    constant config pins);
> 2. **Glue equivalence & contract discharge:** the parent glue `G` matches `Q_G` on top outputs,
>    local flops, and all child input wires, and guarantees `Assume_s` on every child input;
> 3. **Field-level combinational acyclicity:** no cross-boundary combinational feedback cycle
>    exists between child modules and glue (both on functional signals and on clock/enable/reset
>    signals);
> 4. **Multi-clock & cross-boundary clock-gating soundness:** every cross-boundary clock wire
>    (including parent-owned ICG outputs and CTS splits) is faithfully modeled in both `G` and
>    `M_s`'s clock-tick/enable interface;
> 5. **Hierarchical `ELAG`/`VSP1` linkage:** the hierarchical `composeCircuit` semantics of the
>    `k + 1` separately elaborated modules is linked to the flattened netlist representation of
>    `bio-labeled-redacted.v` (including all `931` submodule port bindings);
>
> then the composed whole-block circuit is step-equivalent to `qBioBdma` under the disjoint union
> `⨆_s rmap_s`.

### 3.2 What Existing Generic Layers Provide — and Where They Stop Short

| Existing Generic Layer | What It Provides | Where It Stops Short for BIO |
| :--- | :--- | :--- |
| **`Cec/Netlist/HierCore.lean` & `Hier.lean`** (`LoweredHier`, `lowerHier_traceEquiv`, `lowerHier_reuse_traceEquiv`, `elaborateGlueModule`, `computeFieldRanks`, `FieldCompose`) | Automatic `PortLayout` extraction, per-field combinational dependency masks (`computeSubFieldMasks`, `computeGlueFieldMasks`), Kahn acyclicity checking (`computeFieldRanks`), automatic constant-tied pin discharge (`ConstPinsAssume`), and `lowerHier_traceEquiv` / `lowerHier_reuse_traceEquiv` (`<= std3`). | (1) **Single-clock only:** `lowerHierDesign` and `elaborateGlueModule` call `checkSingleClockDomain`, whereas BIO has `aclk`, `pclk`, `hclk`, RAM BIST clock mux, and 4 gated per-core clocks. (2) **Depth-1 only:** `buildElabSlotsCached` rejects nested submodules (`!cm.subInsts.isEmpty`), whereas BIO has depth `4` (`bio_bdma` → `axil_crossbar` → `axil_crossbar_wr` → `axil_register_wr` → `SNPS_CLOCK_GATE_HIGH_*`). (3) **No blackboxes in glue:** `elaborateGlueModule` rejects `.blackbox` (`CM7AAB_DW_640` is in `bio_bdma` top). (4) **Kernel AIG lowering only:** `lowerElabHierWithWf` lowers via in-kernel `lowerElabToAig` rather than `ELAG`/`VSP1`/`EMAP`. (5) **No proof reuse on uniquified netlists:** `lowerHier_reuse_traceEquiv` requires identical gate-level child circuits (`specI.subs s = coreI`). |
| **`Quartz/Backend/ModularFlatten.lean`** (`ModWordPkg`, `flattenModQSeq`, `CalleesOk`) + **`WordAigNative`** (`MWW1`) | Compiles hierarchical Quartz modules bottom-up without inlining (`ModWordFn` + `.call`), with `O(1)` compositional soundness (`calleesOk_bindQFns`) and verified native x86-64 `modWordToMiterCheckProc`. | Provides Quartz-side modularity inside the flat whole-block miter without requiring compositional netlist proofs. |
| **`Cec/ShardCoverNative`** | COI-trimmed sharding of one flat step miter into independent per-module/per-cone SAT and ARiSCA subproblems, verified by `trimWitnessProc` + `maskCoverProc`. | Provides solver-side modularity inside the flat whole-block miter. |

### 3.3 Empirical Synthesis Boundary-Crossing Audit of `bio-labeled-redacted.v`

Inspecting `bio-labeled-redacted.v` (`971` modules total: `932` reachable from `bio_bdma` top +
`36` `SNPS_CLOCK_GATE_HIGH_cm7aab_*` + `3` `CM7AAB`/`cm7aab_*` bridge modules, max hierarchy depth `4`) revealed five
empirical facts about where synthesis crosses module boundaries:

1. **Zero module reuse across the entire netlist (`0` definitions instantiated `> 1` time across
   `931` reachable submodule instances):**
   Every repeated RTL block — all `4` `picorv32` cores, `4` `picorv32_regs_bio`, `4`
   `picorv32_pcpi_fast_mul`, `4` `regfifo`, `4` `pio_divider`, `4` `Ram_1rw_s`, `4` `rbspmux`,
   `2` `axil_cdc`, `2` `axil_filter`, `28` `cdc_level_to_pulse`, `136` `priority_demux`, and all
   `apb_sfr2` instances — was uniquified by synthesis into distinct module definitions with
   distinct cell counts and scan/CTS port signatures (e.g., the 4 `regfifo` copies range from
   `657` to `1,093` cells; the 4 `picorv32_pcpi_fast_mul` copies range from `3,056` to `3,274`
   cells). Proving one gate-level instance and reusing the proof via `lowerHier_reuse_traceEquiv`
   therefore yields `0×` reuse on this netlist.
2. **Functional ports are preserved cleanly, while DFT scan ports cross `169` module boundaries:**
   Across all replicated families (`picorv32`, `picorv32_pcpi_fast_mul`, `picorv32_regs_bio`,
   `regfifo`, `pio_divider`, `axil_filter`, `axil_cdc_*`, `Ram_1rw_s`, `rbspmux`), every copy has
   the same functional port list as the RTL (no synthesized `n<digits>` functional ports).
   However, `169` modules have DFT scan ports (`test_si*`, `test_so*`, `test_se`,
   `Internal_scan_in`, `ScanCompression_mode_in`) punched through their headers, and each copy of
   a replicated module carries a different subset of scan ports (the 4 `picorv32` modules have
   `57`, `106`, `104`, and `65` scan ports respectively). Scan chains stitch across module
   boundaries, creating artificial inter-module edges unless `test_se = 0` is propagated globally.
3. **Post-CTS and clock-gating nets cross `38` module boundaries (`71` non-ICG modules have `>= 2`
   clock/CTS input ports):**
   Clock-tree synthesis and clock-gate optimization punch post-CTS clock ports (`clock_opt_cts_*`)
   across module boundaries, and parent-owned ICGs (`SNPS_CLOCK_GATE_HIGH_*`) drive gated clocks
   across child boundaries:
   - Inside `picorv32`, parent-level `SNPS_CLOCK_GATE_HIGH_*` instances drive CTS clock ports
     entering `picorv32_pcpi_fast_mul` (`2`–`5` clock/CTS inputs depending on core index).
   - Inside `bio_bdma` top, parent-level `SNPS_CLOCK_GATE_HIGH_*` instances drive CTS clock ports
     entering `axil_crossbar` and down through `axil_crossbar_{rd,wr}` into `axil_register_*`, as
     well as into `axil_cdc` (`10`–`12` clock/CTS inputs) and `scc_ff` (`4` clock/CTS inputs).
   - Proving `picorv32_pcpi_fast_mul` or `axil_crossbar` compositionally requires specifying which
     CTS port carries an ungated clock vs. a parent-ICG-gated clock and exporting the parent enable
     expression. In a flattened netlist, `ClockTrace` traces backward across the inlined ICG and
     resolves every flop to `(rootClock, polarity, effEnables)` without manual per-boundary clock
     contracts.
4. **Top-level glue is large (`8,013` direct instances, `1,878` local FF bits, `347` direct child
   instances, `1` blackbox `CM7AAB_DW_640`):**
   Even if all leaves were proved separately, the `bio_bdma` top glue alone has `1,878` FFs and
   `8,013` direct cells plus `347` child interfaces, which would require multi-clock,
   blackbox-aware, depth-4 compositional infrastructure.
5. **Automated boundary-crossing checks (used in Wave-2 per-module bring-up):**
   - *Port-list diff vs. public RTL:* partition every submodule's ports into `{functional,
     dft_scan, cts_clock, unexpected}` and fail closed if `unexpected` is non-empty.
   - *Flat vs. local `ClockTrace` comparison:* flag any flop whose flat `effEnables` contains an
     ICG outside its submodule or whose local `rootClock` is a `clock_opt_cts_*` port.
   - *`FieldCompose` / `computeSubFieldMasks` + `computeFieldRanks`:* detect combinational
     feed-through cycles across module boundaries.
   - *Local vs. global `RMap` bijectivity:* flag any flop merged, duplicated, or constant-folded
     across a boundary.

### 3.4 Decision Matrix

| Criterion | Pure Compositional (Per-Module + Compose) | Flat Whole-Block Miter | **Adopted Hybrid (Wave 2 Per-Mod + Wave 3 Flat)** |
| :--- | :--- | :--- | :--- |
| Proof reuse across 4× replicated blocks | `0×` (all 931 netlist submods uniquified) | Quartz side: `4×` (`ModularFlatten`); CEC: sharded | Quartz side: `4×`; CEC: sharded |
| Cross-boundary CTS/ICG (38 mods) & scan (169 mods) | Requires extending `Hier` to multi-clock, parent-ICG contracts, depth-4, and blackboxes | Resolved by `Hier.flattenDesign` + `ClockTrace` | Resolved in Wave 3; locally tied/aliased in Wave 2 |
| New verified x86-64 JIT images required | Yes (new hierarchical compose checker) | None (reuses all 8 existing images) | None |
| Whole-block scale risk | Unproven at 69k cells / 932 modules | Previously demonstrated on `cram_axi` (`11,548` FFs); BIO is `11,849` FFs (+2.6%) | Demonstrated in `BioLiveWholeBlock` (`111` `_native_obs`, `282.5 s` across Phases 1–4) and `bio_live_whole_block_cec` (`20.8 s`, `926 MiB` RSS) |
| Fast leaf debugging during Wave 2 | Strong | Slower without Wave-2 leaf checks | Strong (Wave 2 Batch 1 + Batch 2 leaf CEC; Wave 3 flat miter) |

### 3.5 Risk Resolution Summary

1. **Four `33×33` signed multipliers (`picorv32_pcpi_fast_mul{0..3}`) — Resolved:**
   All `4 × 64 = 256` `rd` flops sit in one `mul_rd_ff_256` cut shard (`Shard 47`, `4` lanes of
   `64` bits, `invBit = false`, zero retiming, pure combinational cone
   `rs1[32:0], rs2[32:0] → rd_d[63:0]`). `BioZeroGapCore.bvp1_unsat_of_ariscaSpec1_fast` connects
   `NativeAriscaCheck.ariscaProc` (`spec = 1`, `8` calls) directly into `MulCutNative` v2 (`MCL1`)
   and `Tier1.Host.CecX64` (`mul_rd_256_shell`), with no fallback hypothesis needed.
2. **Clock-tree tracing on `rbspmux` (`CKMUX2D` + `AN2D`) and top-level CTS ports — Resolved:**
   Confirmed that `rbspmux`'s clock mux drives only `bioram1kx32.clk` (zero flops downstream) and
   both `clock_opt_cts_func1_{ZCTSNET_7,ctosc_gls_5}` alias cleanly to `hclk`.
3. **Inverted and multi-bit scan flops — Resolved:**
   BIO uses `978` QN-only scan flops (`SDFQNOPTBAD`, `SDFQND`, `SDFCNQNOPTBAD`, `SDFSYNQND`) and
   `1,923` multi-bit scan flops (including async-set `MB{2,4}SRLSDFSNQD` and `D-MB-CDN` async-clear
   `MB{2,4}SRLSDFCNQD`). `BioWholeBlockAlign.buildBio11849RMap` establishes an exact `11,849 /
   11,849` bijection (`PackedPerm16k.checkPermBijective 11849 = true`) with per-bit `invBit` masks.
4. **Tier-1 `MetaM` memory / kernel heartbeat budget:**
   Handled via `SizedBytes` slicing and `addCheckedThm` factorization in `BioLiveWholeBlock.lean`;
   the live run completed across all `47/47` shards (`imgs=8, flat=0`, `282.5 s` across Phases
   1–4: `prep = 190.1 s` cumulative over Phases 1–3 including `sha = 58.3 s`, `gold = 20.7 s`,
   `elabVsp = 16.1 s`; plus `bound = 6.3 s`, `cover = 15.6 s`, `mulCut = 2.2 s`, `cec = 63.2 s`,
   `arisca = 5.1 s`; Phase 5 unlogged), while the standalone `IO` runner `bio_live_whole_block_cec`
   ran in `20.8 s` with `926 MiB` peak RSS.

---

## 4. Generic Chip-Description Interface & Extraction Record

### 4.1 Implemented Tier-0 Interface — `ChipZeroGapSpec` (`Cec/Netlist/ZeroGapGeneric.lean`)

Both `cram_axi` (`ZeroGapCore.baochip1xZeroGapSpec`) and `bio_bdma`
(`BioZeroGapCore.bioZeroGapSpec`) instantiate `ZeroGapGeneric.ChipZeroGapSpec`:

```lean
structure ChipZeroGapSpec where
  In            : QType
  State         : QType
  Out           : QType
  nConnPo       : Nat
  mod           : QSeqModule In State Out
  hModWf        : mod.Wf
  pkg           : ModWordPkg
  callees       : List (Option Nat)
  hPkgRoot      : pkg.fns[pkg.fns.size - 1]? = some (flattenModQSeq callees mod)
  hCallees      : CalleesOk pkg (pkg.fns.size - 1) callees (mod.step QType.interp QType.interpFn)
  pkgSb         : SizedBytes
  hPkgParse     : parseModWordPkg pkgSb.toList = some pkg
  pinPred       : In.interp → Prop
  hPinNonEmpty  : ∃ inp : In.interp, pinPred inp
  projOut       : Out.interp → BitVec nConnPo
  piLitFn       : Nat → UInt32
  hPiLitOk      : ∀ k < In.size,
    (piLitFn k >>> 1).toNat ≤ In.size ∧
    ∀ inp : In.interp, pinPred inp →
      evalPiLit (In.pack inp) (piLitFn k) = (In.pack inp).getLsbD k
  poSrcBit      : Nat → Nat
  hPoSrcOk      : ∀ (out : Out.interp) (j : Fin nConnPo),
    (Out.pack out).getLsbD (poSrcBit j.val) = (projOut out).getLsbD j.val
  h32           : 2 * (In.size + 1 + State.size) < 2 ^ 32
  netlistSha256 : List UInt8
```

Paired with `LiveMulCutSbBundle` and `MultiCutFullMiterBundle` (`0..N` cuts), the shared Tier-0
theorem `ZeroGapGeneric.chip_zero_gap_live` (`<= std3`) derives `ChipZeroGapCert spec`
(`Nonempty (BijectiveRMap spec.State.size rmap)`, `∃ inp, spec.pinPred inp`,
`QSeqSiliconStepEquiv`, `sha256Digest nlBs = spec.netlistSha256`, and `ByteSpanNetlistSat`) for
both chips. Chip-specific transfer layers (`Bao1x/Netlist/SiliconMiterBao1x.lean` for `ChipRams18`
and `Bio/Netlist/BioZeroGapTransfer.lean` for `BioRams4` + `BioSiliconAllTopProps`) wrap
`ChipZeroGapCert` with each chip's top-level correctness theorems.

### 4.2 Phase Completion Record

1. **Phase A (Tier-0 generic extraction — Landed):**
   Extracted `Cec/Netlist/ZeroGapSlice.lean` (`1,059` LOC) and `Cec/Netlist/ZeroGapGeneric.lean`
   (`391` LOC, including `MultiCutFullMiterBundle`, `ChipZeroGapSpec`, `ChipZeroGapCert`,
   `LiveMulCutSbBundle`, and `chip_zero_gap_live`), and refactored
   `Bao1x/Netlist/ZeroGapCore.lean` onto them (`2,149 → 1,373` LOC).
2. **Phase B (Codec & BIO front-end — Landed without moving `Codec.lean`):**
   `BioWholeBlockShards.lean` imports `QuartzWordCerts/Codec.lean` (`717` LOC, zero Bao1x deps)
   directly; `tier1/Bao1xBioNetlist/BioElab.lean` (`1,288` LOC) implements BIO whole-block and
   per-module front-end elaboration. Hoisting `Codec.lean` to `Quartz/Backend/` and factoring a
   shared `Cec/Netlist/ChipFrontEnd.lean` remain optional cleanup items.
3. **Phase C (Shared Tier-1 orchestration kit — Deferred):**
   `tier1/Bao1xNetlist/{Sha256Attest,ZeroGapBridge,LiveWholeChip}.lean` and
   `tier1/Bao1xBioNetlist/BioLiveWholeBlock.lean` remain separate chip-specific Tier-1 drivers
   reusing shared `JitCecCore` and Tier-0 `ZeroGapSlice` / `ZeroGapGeneric`.
4. **Phase D (BIO whole-block composition — Merged and live-verified):**
   `BioWholeBlockAlign.lean`, `BioWholeBlockShards.lean`, `BioZeroGapCore.lean`,
   `BioZeroGapTransfer.lean`, `BioLiveWholeBlockCec.lean`, and `BioLiveWholeBlock.lean` implement
   and verify the `47`-shard whole-block BIO flow (`<= std3` + `111` pinned `_native_obs` across
   `8` x86-64 images).
