# Baochip-1x Zero-Gap Pipeline Reuse Analysis & Wave-3 Architecture Proposal (`ZEROGAP_REUSE`)

Scope: Workstream S12 — stage-by-stage audit of the main-chip (`cram_axi`, `11,548` FFs) zero-gap
verification pipeline, assessment of the compositional per-module alternative on the hierarchical
BIO (`bio_bdma`, `11,849` FFs) netlist, concrete generic chip-description interface proposal, and
staged extraction plan for Wave 3.

*Confidentiality note:* This document contains no netlist excerpts or non-public companion content
— only public RTL module/port names, cell-type names, structural counts, and Lean module
interfaces.

---

## 1. Executive Summary & Wave-3 Recommendation

1. **Almost the entire zero-gap verification machinery is already chip-agnostic in design**, even
   where modules currently sit under `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/` (`Layer4Core`,
   `CecCore`, `QuartzWordCerts/Codec`, `AriscaBridge`, and ~65% of `ZeroGapCore`) or
   `tier1/Bao1xNetlist/` (`JitCecCore`, `AriscaMulBridge`, `Sha256Attest` core, and the
   mechanical slicing/proof assembly of `ZeroGapBridge`).
2. **All `8` verified x86-64 JIT images and wire formats (`SHA-256`, `VSP1`, `ELAG`/`EMAP`,
   `W2AG`/`MWW1`, `ShardCover`, `MulCut` v2/`MCL1`, `CEC2`, `BVP1`/ARiSCA) are already
   chip-agnostic** and have ample capacity for BIO (`11,849` FFs fits inside `PackedPerm16k`
   `≤ 16,384`; `checkSbWords` depth `16` covers `≤ 65,536` `u32` words; `9.99 MB` netlist +
   witnesses is `~30 MB ≪ maxNativeArenaBytes = 2^40`; `cecMaxNodes = 67M`, `cecMaxOut = 1M`).
3. **Only one structural gap in the generic Tier-0 bridge (`SiliconMiterBridge`) blocks BIO
   directly:** `FullMiterNativeBundle` currently hardcodes **exactly one** multiplier cut shard
   (`mul1Shard`). BIO has **four** `33×33` multipliers (and smaller blocks have zero), so
   `FullMiterNativeBundle` must generalize to `cutShards : List MulCutShardBundle` (`0`, `1`, `4`,
   or arbitrary `N` cut shards).
4. **Wave-3 Recommendation (Hybrid Architecture):**
   - **Wave 2 (Bring-up & Debug):** Per-module live CEC (S1's per-module lowering entry point +
     `JitCecCore`/`CecCore`) for fast isolated validation of every BIO Quartz leaf against its
     netlist module.
   - **Wave 3 (Closed Ground Theorem):** **Flat whole-block zero-gap CEC** (`Hier.flattenDesign`
     → `cutBlackboxes` → `elaborateModuleMultiClock` → `ticksToEnables` → `ELAG`/`VSP1`/`EMAP`
     against modular `W2AG`/`MWW1` of `qBioBdma`, sharded via `ShardCoverNative` + multi-cut
     `MulCutNative` v2) reusing all `8` verified x86-64 images with **zero new verified native
     images**.
   - **Why NOT pure compositional per-module proof composition for Wave 3:** Empirical analysis of
     `bio_netlist_redacted.v` shows **0 reused module definitions across all 931 reachable
     submodule instantiations** (100% uniquified by synthesis), **169 modules with cross-boundary
     DFT scan ports**, and **38 modules with post-CTS / cross-boundary clock-gating ports** (where
     parent-owned ICGs drive gated clocks across child module boundaries, e.g. `picorv32` →
     `picorv32_pcpi_fast_mul`, `bio_bdma` → `axil_crossbar` / `axil_cdc`). Moreover,
     `Cec.Netlist.Hier.lowerHierDesign` enforces single-clock, forbids nested hierarchy and
     blackboxes in glue, and lowers via kernel `lowerElabToAig` rather than `ELAG`/`VSP1`.
     Flattening before `ClockTrace` eliminates all cross-boundary clock/scan artifacts in one pass
     while `ModularFlatten` (`W2AG`) keeps the Quartz side modular and `ShardCoverNative` keeps
     the CEC side module-sharded.

---

## 2. Stage-by-Stage Gap Analysis

Each stage below lists: **(a)** what it proves and at what trust level, **(b)** current
parameterization, **(c)** already chip-agnostic pieces, **(d)** main-chip specializations, and
**(e)** what BIO needs that is missing today.

### Stage 0 — Artifact SHA-256 Pinning & Cell-Library / Wrapper Audit

Files: `Bao1x/Netlist/{StdCells51,StdCellsSeq,CellLibAudit}.lean`,
`tier1/Bao1xNetlist/{Sha256Attest,WrapperAudit}.lean`.

- **What it proves:**
  - `StdCells51` / `StdCellsSeq`: TSMC 22ULP cell library (`87` comb + `24` one-bit seq/ICG/latch
    + `3` SRAM blackboxes = `114` `tsmcLib` entries; `12` composite wrappers kept out-of-lib in
    `Cells/tsmc_seq_wrappers.v`).
  - `CellLibAudit` (`<= std3`): `6` pinned SHA-256 hex digests, inventory counts, name uniqueness,
    combinational pin WF, `8` primitive/wrapper truth tables, `TopLevelAssumptions`, `4` caveats.
  - `Sha256Attest` (`<= std3` + `1` `_native_obs` per file): verified x86-64 `sha256HashProc`
    proofs `sha256Digest bytes = hexToBytes32 expectedHex` for in-repo TCB files + reusable
    `attestSha256File`.
  - `WrapperAudit` (`<= std3` + `2` SHA-256 `_native_obs`): in-kernel structural-Verilog parse
    (`parseFlatWrappers`) + `RawNetlistReactiveRound` truth tables for all `12` composite wrappers
    directly from SHA-256-pinned bytes, plus async-vs-vendor-sync separation (`D-MB-CDN`).
- **Currently parameterized over:** `CellLib` (`Cec/Netlist/Cells.lean`) is fully parameterized.
  `Sha256Attest.{hexToBytes32, sha256Digest_eq_of_runExecPost, attestSha256File}` are parameterized
  over arbitrary `ByteArray` + 64-char hex string. `WrapperAudit.parseFlatWrappers` is generic over
  any scalar-port structural Verilog wrapper file.
- **Already chip-agnostic:** `hexNibble`, `hexCharsToBytes`, `hexToBytes32`,
  `sha256Digest_eq_of_runExecPost`, `attestSha256File`, `hasNoDups`, `combCellWf`, `isHex64`,
  `parseFlatWrappers` (and `exprToAstExpr`/`netModToExpr` AST quoters).
- **Main-chip specialized:**
  - `StdCells51` (`87` comb cells) + `StdCellsSeq` (`24` seq + `3` `rdram*` SRAMs + `12` wrapper
    names); `113` of BIO's `130` leaf cell types overlap with the main chip.
  - `CellLibAudit`: hardcoded `6` artifact paths/digests, `TopLevelAssumptions` (`18` SRAMs, `5`
    clock domains, `ZCTSNET_{22,24,26}`, `cts0`/`cts1`).
  - `Sha256Attest.locateNetlistAsset` hardcodes `Bao1x/Netlist/{relPath}` and `attest_inrepo_tcb_sha256`
    hardcodes the `3` main-chip in-repo files.
  - `WrapperAudit` hardcodes the `12` main-chip wrapper modules and imports `StdCellsSeq`.
- **What BIO needs:**
  - `17` additional BIO cell types (S1's scope): `6` comb (`INR4D`, `MUX2ND`, `MUX3D`, `MUX4D`,
    `ND3OPTD`, `XNR3D`), `7` 1-bit seq primitives (`SDFCND`, `SDFCNOPTBD`, `SDFCNQNOPTBAD`,
    `SDFQNOPTBAD`, `SDFQNOPTQD`, `SDFSND`, `SDFSYNQND`), `2` multi-bit async-set composite wrappers
    (`MB2SRLSDFSNQD`, `MB4SRLSDFSNQD`), and `2` blackboxes (`bioram1kx32`, `CM7AAB_DW_640`).
  - Shared TSMC base cell entries + per-chip extension (or BIO cell library importing/extending
    `StdCells51` + `StdCellsSeq` primitives while replacing the blackbox list).
  - External SHA-256 pinning for `bio_netlist_redacted.v` (`1e563262…04c7ef`) and its `4`
    non-public companions (kept out of repo per confidentiality rules; fail-closed placeholder
    detection in S0).
  - Wrapper audit extended with `MB2SRLSDFSNQD` and `MB4SRLSDFSNQD` (async-set multi-bit scan
    flops).

### Stage 1 — Netlist Parsing, Harnessing, Flattening, Blackbox Cutting & Multi-Clock Elaboration

Files: `Cec/Netlist/{Parser,Hier,Lower,ClockTrace,SiliconAlign}.lean`,
`Bao1x/Netlist/WholeChipAlign.lean` (§1), `tier1/Bao1xNetlist/LiveWholeChip.lean` (§1).

- **What it proves:**
  - Untrusted front-end elaboration producing `FullChipIcgElab` (`nlTicks`, `report`, `domains`,
    `cutSramPorts`, `piBitKeysMsb`, `poBitKeysMsb`, `domainAudit`). Soundness is NOT trusted here;
    it is discharged end-to-end in Stage 2 (`ELAG` + `VSP1` + `EMAP`)!
  - Note: `Lower.lowerNetlistDomains_sound` (`<= std3`) proves bit-exact semantics for
    `elaborateModuleMultiClock` + `lowerElabToAigDomains`, and `Hier.flattenAndLowerDesign_sound`
    proves single-clock flattening soundness, though the live zero-gap path bypasses kernel
    lowering and uses `ELAG`/`VSP1`.
- **Currently parameterized over:** `Hier.flattenDesign` takes `(design, topName, lib, blackboxMods)`.
  `SiliconAlign.{cutBlackboxes, pruneDeadScanLockups, appendHarnessToDesign, extractIcgConns,
  topoSortDrivers, collectPortBitKeysMsb}` are fully parameterized over `NetlistModule` and
  `CellLib`. `Lower.elaborateModuleMultiClock` + `ticksToEnables` work for arbitrary `k` clock
  domains.
- **Already chip-agnostic:**
  - `SiliconAlign.lean` (944 LOC) is already generic under `Cec/Netlist/`.
  - `LiveWholeChip.lean`'s helpers `classifyDesignMods`, `collectExprNetBits`,
    `tieUndrivenModOutputs`, `injectIcgProbes`, `rebuildIcgDrivers`, `buildDomainAudit` are
    99% chip-agnostic (only `classifyDesignMods` and `tieUndrivenModOutputs` hardcode
    `StdCellsSeq.tsmcEntries` instead of taking a `CellLib` / `(entries : List (String × CellKind))`
    parameter!).
- **Main-chip specialized:**
  - `WholeChipAlign.buildCramAxiTopHarness`: hardcodes `cramAxiTopModName`, `ZCTSNET_{22,24,26} →
    always_on`, and calls `SiliconAlign.isFunctionalZeroTiePort` + `isScanOutPort`.
  - `LiveWholeChip.elabFullCramAxiFromBytes`: hardcodes `tsmcLib`, `11548` flops, `5` clock
    domains, `buildCramAxiTopHarness`, and in-repo `Cells/tsmc_seq_wrappers.v`.
- **What BIO needs:**
  - **Generic `TopHarnessConfig`:** parameterize `buildTopHarness` over `(topModName, harnessName,
    zeroTiePorts, portAliasMap : List (String × String), openOutPorts)`. BIO needs `cmatpg`,
    `cmbist`, `test_se`, `ScanCompression_mode_in`, `Internal_scan_in`, `test_si*` tied `0`,
    `test_so*` open, and BIO's two top-level post-CTS clock-branch ports (`clock_opt_cts_*`,
    which fan into `mem_cdc` and `CM7AAB_DW_640`) either aliased to their root clock or tied as
    confirmed by S1's clock trace.
  - **Orphaned module tolerance:** `bio_netlist_redacted.v` contains `36` orphaned
    `SNPS_CLOCK_GATE_HIGH_cm7aab_*` modules left over from redacting `CM7AAB_DW_640`.
    `Hier.flattenDesign` already starts from `topName` and ignores uninstantiated modules, though
    `validateModuleDecls` runs over every module in `design` (the 36 orphans are valid 4-port
    `CKLNQD` wrappers, so this passes once `CKLNQD` is in `lib`).
  - **Heterogeneous blackbox cutting:** `cutBlackboxes` ALREADY handles arbitrary `.blackbox`
    cells uniformly — so cutting `4 × bioram1kx32` (`15` ports each) AND `1 × CM7AAB_DW_640`
    (`108` ports) works out of the box! Downstream alignment simply routes `bioram1kx32` cut ports
    to closed-loop behavioral RAMs and `CM7AAB_DW_640` cut ports to pseudo-I/O fields of `BioIn`
    / `BioOut`.
  - **Clock-tree tracing on BIO's `rbspmux` clock mux & gated per-core clocks (S1-owned front-end
    change needed!):**
    - The 4 per-core `ICG` modules (`ICG` wrapping `CKLNQD`) and 535 `CKLNQD` instances are already
      handled by `ClockTrace.traceClockSignalFast` (accumulating `EnableCond`s onto `aclk`).
    - **GAP in S1-owned `ClockTrace.lean`:** inside each `rbspmux` instance, the RAM clock path
      passes through `CKMUX2D` (muxing functional `clk` vs BIST `rbs_ramclk`) and an `AN2D` gate.
      `ClockTrace.collectCombTraceDriver` currently only marks `CombExpr.asBuffer?` as transparent
      and classifies `CKMUX2D` and `AN2D` as `.nonClockGate`, which will error during
      `traceClockSignalFast` if any flop's clock pin traces through them (or if `cmbist = 0` is not
      constant-propagated through the mux before tracing). S1 must add constant-folded mux /
      combinational-clock-enable handling in `ClockTrace.lean` (or verify whether the muxed RAM
      clock net only drives `bioram1kx32` clock pins vs local `rbspmux` flops).
    - **GAP in `LiveWholeChip.extractIcgConns` / `rebuildIcgDrivers`:** `SiliconAlign.extractIcgConns`
      matches `ci.cellType.startsWith "CKLNQ"` and requires pins `CP`, `E`, `TE`, `Q` — BIO uses
      `CKLNQD` (same pins!), so this already matches. Verify that none of `CM7AAB_DW_640`'s cut
      outputs drive a flop clock pin (otherwise it would register as an unexpected clock domain).
    - **Per-module lowering entry point (S1-owned):** for Wave-2 module-level CEC, S1 adds a
      per-module elaboration helper that flattens a chosen submodule subtree (inlining its child
      `SNPS_CLOCK_GATE_HIGH_*` / composite wrappers) and handles its DFT/CTS ports.

### Stage 2 — Right-Half Zero-Gap Checkers (`ELAG` + `VSP1` + `EMAP`)

Files: `Cec/ElabAigNative/{Spec,Cert,Emit,MiterLinkSpec}.lean`,
`Cec/VerilogSpanNative/{Spec,Cert,SiliconEmit}.lean`,
`Cec/Netlist/SiliconMiterBridge.lean` (`ElabRightBundle`, `siliconStepOfElabWire`,
`encodePhysPiOfEmap`).

- **What it proves:**
  - `elabAigCheckProc` (`NativeElabAig`, `rc = 1`): `checkElabAigWire elabBs = true`, yielding
    `parseElabAigWire elabBs = some w`, `w.toAig.Wf`, and exact reactive agreement of every PI,
    flop, PO, and primitive op in `w`.
  - `elabToMiterCheckProc` (`NativeElabAig`, `rc = 1`): `checkElabToMiterWire elabBs origBs emapBs
    = true`, proving `elabWire_eq_origProb_right` (`w` evaluates identically to `origProb.outs[*].2`).
  - `verilogSpanCheckProc` (`NativeVerilogSpan`, `rc = 1`): `checkVerilogSpanWire nlBs elabBs vspBs
    = true`, proving `ByteSpanNetlistSat nlBs w v env` (4 passes: contiguous byte coverage of
    `nlBs`, acyclic span-anchored instance tree + port literal equalities, cell/flop/cut records,
    clock-hop & dead-net isolation).
- **Currently parameterized over:** 100% chip-agnostic (`ElabNetlist`, `ByteArray`, `ElabAigWire`,
  `ElabToMiterMap`, `VerilogSpanWire`).
- **Main-chip specialized:** None inside `ElabAigNative` or `VerilogSpanNative`.
- **What BIO needs / caveats:**
  - Works on `bio_netlist_redacted.v` (`9.99 MB`, `968` modules, `11,849` FFs) without changing
    any verified native x86-64 image.
  - **Honest audit note on `VSP1` (`SiliconEmit.lean`):** `buildElagBridgeTables` currently
    assigns `instIdx := k % nInsts` modulo-style and `ByteSpanNetlistSat` checks that every byte
    of `nlBs` is covered by spans, every instance anchors in a span, and every `ELAG` op/flop/cut
    record matches `ELAG` — it does **not** re-parse Verilog expressions inside the QBE checker
    to verify cell-type truth tables against `nlBs` text (that relies on `CellLibAudit` +
    `WrapperAudit` + untrusted elaboration cross-checked against `qBioBdma` by CEC!). This is the
    same trust boundary already documented in `BAOCHIP_VERIFICATION_ARCHITECTURE.md` §1.2, and it
    carries over unchanged to BIO.
  - Note: if BIO uses `ELAG` on `bio_netlist_redacted.v`, `ElabAigWire` has `nPi + nFlop + 1 + nAnd
    ≤ elabAigMaxVar = 0x3FFFFFFF` (BIO is ~100k — 10,000× below limit).

### Stage 3 — Left-Half Modular Quartz Flattening & `MWW1` Checker (`QuartzWordCerts` + `WordAigNative`)

Files: `Quartz/Backend/ModularFlatten.lean`, `Quartz/Backend/WordAigNative/{ModSpec,ModSound,ModEmit,Cert}.lean`,
`Bao1x/Netlist/QuartzWordCerts.lean`, `Bao1x/Netlist/QuartzWordCerts/{Codec,Soc,VexComb,VexSeq}.lean`.

- **What it proves:**
  - `QuartzWordCerts` (`<= std3`, `0` `_native_obs`): proves `baochip1xModWordPkg_wf`,
    `baochip1xModWordPkg_sound` (bit-exact agreement with `qBaochip1xSiliconWrap.stepFn`),
    `baochip1xModWordPkg_calleesOk`, `baochip1xModWordPkg_root`, and
    `baochip1xQuartzPkgSb_{valid,parse}` (symbolic `W2AG` v1 `SizedBytes` roundtrip).
  - `modWordToMiterCheckProc` (`NativeWordAig`, `rc = 1`): proves `modWordPkg_eq_origProb_left_of_post`
    (`m.stepFn` agrees bit-for-bit with `origProb.outs[*].1` across all dynamic call frames).
- **Currently parameterized over:** `ModularFlatten` and `WordAigNative` (`ModSpec`, `ModSound`,
  `ModEmit`, `ModWordLeftBundle`) are 100% chip-agnostic over any `QSeqModule In State Out` and
  acyclic `ModWordPkg`!
- **Already chip-agnostic (misplaced in `Bao1x/Netlist/`):**
  - **100% of `QuartzWordCerts/Codec.lean` (717 LOC!)** has ZERO Bao1x imports (`u32Lt`,
    `modWordOpWordsU32`, `modWordFnWordsU32`, `encodeModWordPkgHdrSized`, `encodeModWordPkgSized`,
    `encodeModWordPkgSized_valid`, `parseModWordPkg_encodeModWordPkgSized`,
    `ModWordPkg.checkWf_of_forall`, `ModWordPkg.evalFn_eq_of_evalFnW_defeq`,
    `calleesOk_bindQFns_last`).
  - `ModEmit.buildBaochipModWordToMiterWitnessBA` is completely chip-agnostic despite its name
    (takes `(pkg, inSz, stateSz, outSz, goldPiAlias, fullRMap, poIdxs)`).
- **Main-chip specialized:**
  - `QuartzWordCerts.lean` + `{Soc,VexComb,VexSeq}.lean`: the specific `62`-function call-graph
    table for `qBaochip1xSiliconWrap`.
- **What BIO needs:**
  - Move or re-export `QuartzWordCerts/Codec.lean` (or place a generic copy under `Quartz/Backend/`
    / `Cec/Netlist/`) so `Bio/Netlist/BioWordCerts.lean` gets symbolic `W2AG` v1 `SizedBytes`
    roundtrip proofs for free.
  - Instantiate `bioModWordPkg : ModWordPkg` for `qBioBdmaSiliconWrap`: because BIO has 4
    identical Quartz `picorv32` cores, 4 `regfifo`s, 4 `pio_divider`s, 4 `Ram_1rw_s`/`rbspmux`es,
    28 `cdc_level_to_pulse`s, 2 `axil_cdc`s, 2 `axil_filter`s, and ~70 `apb_sfr2` instances,
    **`ModularFlatten` shines even more on BIO than on the main chip**: each replicated Quartz
    module is compiled ONCE as a `ModWordFn` and invoked via `.call`!
  - Note on `MWW1` `rmapBind`: `ModEmit.rmapToRmapBind` currently rejects `.constVal` and `.free`
    entries (enforcing a strict bijection with optional inversion bit `inv`). This matches
    BRIEF_COMMON §5's requirement that `qBioBdma` state be in bijection with fabricated flops.

### Stage 4 — Register, PI, PO Alignment, Sharding & Negative-Control Mutants

Files: `Cec/Netlist/{RMapBuilder,RMapBijectivity,SiliconAlign,NativeWitnessEmit}.lean`,
`Bao1x/Netlist/WholeChipAlign.lean`, `tier1/Bao1xNetlist/LiveWholeChip.lean` (§2).

- **What it proves:**
  - `WholeChipAlign` is **untrusted** (declarative tables for `RMap`, PI alignment, PO alignment,
    shard partitioning, multiplier cut construction, and 6 mutants).
  - `RMapBijectivity.PackedPerm16k` (`<= std3`, `0` `_native_obs`): proves `BijectiveRMap n rmap`
    in Lean's kernel via 8-chunk packed GMP arithmetic + finite pigeonhole (`n ≤ 16,384`).
- **Currently parameterized over:**
  - `RMapBuilder.buildPermFromNetlistFlops` is generic over any `QType` and resolution callback.
  - `RMapBijectivity.PackedPerm16k` is generic over any `n ≤ 16,384` (BIO's `11,849` fits!).
  - `SiliconAlign.{applyGoldPiAliases, remapImplAigerToGoldIo, slicePairCoiComb, buildNamedPoShards}`
    and `NativeWitnessEmit.{fastBuildStepMiterProb, trimCecProbShard, buildFullMiterAndTrimShards,
    projectConnectedPoShardsByOrder, buildMulCutWitnessOnSubProb, buildMulCutLinkWitness}` are
    all chip-agnostic!
- **Already chip-agnostic (misplaced in `WholeChipAlign` / `LiveWholeChip`):**
  - `WholeChipAlign`: `TopHarness`, `splitBit`, `stripRegSuf`, `qtypeBitNamesLsb`,
    `stripTrailingUnderscores`, `collectRegStripBases`, `parseBracketBit?`, `candidateSpecKeys`,
    `parseIdx?`, `lookupExactD`, `lookupPfxD`, `lookupSvD`, `findCutPort`,
    `peelIteWithElse`, `peelGoldEnableChain`.
  - `LiveWholeChip`: `packInvBitMask`, `findMutantCexHints` (64-way bit-parallel CEX finder),
    `declareKernelBijectiveRMap` (parameterizable by `n : Nat` and `stateTyName : Name`),
    `projectConnectedPoShardsByOrder` (actually duplicated from `NativeWitnessEmit`!).
- **Main-chip specialized:**
  - `WholeChipAlign`: all `cram_axi` / `VexRiscvAxi4` / `CramAxiSoc` register-name tables,
    `cramAxiCanonicalPoShardGroups` (`16` groups), `piExactTbl`/`resolvePiTarget`,
    `poExactTbl`/`buildFullPoAlignment`, `build31NonMul1FfShards`, `buildGoldMul1ShellAndLanes` /
    `buildImplMul1ShellAndLanes` (hardcoded `132` latches), and the `6` `qChipMut*` mutants.
- **What BIO needs:**
  - BIO-specific `BioWholeAlign.lean` (much smaller than `WholeChipAlign.lean` because BIO keeps
    hierarchy so every flop path already starts with its RTL module instance path:
    `mach_<i>__core/cpuregs/...`, `fifos_<i>__regfifo/...`, `axil_demux/...`, etc.!).
  - Parameterized `buildGoldMulShellAndLanes` / `buildImplMulShellAndLanes` taking `nCut : Nat`
    instead of hardcoded `132` (for BIO's 4 × `133`-FF `picorv32_pcpi_fast_mul` modules, or
    whatever cut boundary S9 selects for the `33×33` multipliers).
  - BIO negative-control mutants (e.g. core-to-FIFO, FIFO-to-APB, GPIO-to-core, BDMA address-filter
    bypass, imem host/core mux, bridge cut output).

### Stage 5 — Full-Miter Verification (`ShardCoverNative` + `MulCutNative` v2 + `CEC2` + `ARiSCA`)

Files: `Cec/{ShardCoverNative,MulCutNative}/*`, `Bao1x/Netlist/{CecCore,AriscaBridge,Layer4Core}.lean`,
`tier1/Bao1xNetlist/{JitCecCore,AriscaMulBridge,Layer4ComposeTest,SyntheticCec}.lean`,
`Cec/Netlist/SiliconMiterBridge.lean` (`FullMiterNativeBundle`, `miterEquiv_full_of_zero_gap_posts`).

- **What it proves:**
  - `ShardCoverNative` (`trimWitnessProc` × `N` + `maskCoverProc` × `1`): every COI-trimmed shard
    is a sound subgraph of `origProb` and the union of shard output indices covers `0 .. nOut - 1`.
  - `MulCutNative` v2 (`aigCutSubstCheckProc` × `2` + `mulCutLinkCheckProc` × `1`): Gold and Impl
    target cones factor structurally as `shell(lanes(pi))`, and `MCL1` links `mulSub`, `mulShell`,
    `goldCut`, `implCut`, and `bvpLanes` into `MiterEquiv mulSub.toMiter`.
  - `Tier1.Host.CecX64` (`cecProc`, `rc = 20` / `rc = 10`): SAT-verified `MiterEquiv` (or
    `MiterNonEquiv` on mutants).
  - `Tier1.Host.AriscaWasmX64` (`shippedAriscaProc`, `rc = 20`): algebraic polynomial-division
    multiplier equivalence (`BVProgInit.Unsat`).
- **Currently parameterized over:** `ShardCoverNative`, `MulCutNative` v2 (supports up to
  `mulCutLinkMaxLanes = 1024`, `mulCutLinkMaxSliceLen = 128`), `CecProc`, `AriscaWasm`, `CecCore`,
  `AriscaBridge`, `Layer4Core`, `JitCecCore`, `AriscaMulBridge` are ALL 100% chip-agnostic!
- **Already chip-agnostic (misplaced in `Bao1x/Netlist/` or `tier1/Bao1xNetlist/`):**
  - `Layer4Core.lean` (261 LOC, 0 Bao1x imports), `CecCore.lean` (1,210 LOC, 0 Bao1x imports),
    `AriscaBridge.lean` (113 LOC, 0 Bao1x imports), `JitCecCore.lean` (475 LOC, 0 Bao1x imports),
    `AriscaMulBridge.lean` (0 Bao1x imports).
- **Main-chip specialized:**
  - **`SiliconMiterBridge.FullMiterNativeBundle`** hardcodes **1** multiplier cut shard
    (`mul1Shard`, `mul1ShellBs`, `goldCutBs`, `implCutBs`, `linkWitBs`, `bvpLanes`).
  - `SyntheticCec.lean` mixes a chip-agnostic synthetic demo (`qDualPipe`) with 3 Bao1x leaf tests
    (`qFdreCosim`, `AddrMap`, `Lsu`).
- **What BIO needs:**
  - **Multi-cut `FullMiterNativeBundle` (`0`, `1`, `4`, or `N` multiplier cut shards):**
    replace the single `mul1Shard` fields with `cutShards : List (MulCutShardBundle origProb)`
    (each carrying its own `shard`, `shellBs`, `goldCutBs`, `implCutBs`, `linkWitBs`, `bvpLanes`,
    and native postconditions). This handles:
    - `cutShards.length = 0` (pure SAT shards, or fallback where multiplier shards are discharged
      by an explicit named hypothesis),
    - `cutShards.length = 1` (main chip `cram_axi` — exact backward-compatible adapter),
    - `cutShards.length = 4` (BIO's 4 × `33×33` multipliers `picorv32_pcpi_fast_mul{0..3}`,
      assuming S9 confirms ARiSCA/MulCut feasibility).

### Stage 6 — Zero-Gap Boundary Alignment, Master Composition & Tier-1 Ground Declaration

Files: `Cec/Netlist/SiliconMiterBridge.lean`, `Bao1x/Netlist/{SiliconMiterBao1x,ZeroGapCore}.lean`,
`tier1/Bao1xNetlist/{WholeAttest,ZeroGapBridge,LiveWholeChip}.lean`.

- **What it proves:**
  - `SiliconMiterBridge.qSeqSiliconStepEquiv_of_zero_gap_posts` (`<= std3`): composes
    `ModWordLeftBundle`, `ElabRightBundle`, `FullMiterNativeBundle`, and `BoundaryAlign` into
    `QSeqSiliconStepEquiv m pinPred projOut (siliconStepOfElabWire ...) rmap invBit ∧ ∃ v,
    ByteSpanNetlistSat ...`.
  - `ZeroGapCore` (`<= std3`):
    - §1 (lines 78–723): `O(1)` wire extractors, `SizedBytes` framing, GMP repeated-squaring
      `fastPow2Aux` / `sbConcatFast` / `sbConcatListFast`, balanced word-slice checker
      `checkSbWords`, and native postcondition lifters.
    - §2 (lines 724–1608): Baochip-1x's `canonicalBaochipPiLit_ok` (`2,647` PIs) and
      `projSiliconOut_getLsbD_eq_srcBit` (`2,319` POs).
    - §3 (lines 1609–1885): `Baochip1xZeroGapCert` and `baochip1x_zero_gap_live`.
    - §4 (lines 1887–2149): `O(1)` `SizedBytes` slice-to-boundary bridge lemmas (`mww*_of_slice`,
      `emap*_of_slice`).
  - `ZeroGapBridge` (Tier-1 `MetaM`, 797 LOC): constructs all `SizedBytes` split proofs, invokes
    `baochip1x_zero_gap_live`, extracts `Classical.choose` witnesses (`siliconWire`, `siliconEmap`,
    `siliconStep`), and declares `Live.baochip1x_silicon_verified`.
  - `WholeAttest` (Tier-1 auditor spec, 234 LOC): `Baochip1xWholeShardPlan`, `CellLibAuditBundle`,
    `Baochip1xTcbRoot`, `mkSiliconArtifactRoot`, `Baochip1xZeroGapSiliconCert`.
  - `LiveWholeChip` (Tier-1 driver, 994 LOC): 5-phase live execution (`phase1..phase5`) +
    corollaries + `auditStd3PlusNativeObs`.
- **Already chip-agnostic:**
  - `SiliconMiterBridge.lean` (`QSeqSiliconStepEquiv`, `ModWordLeftBundle`, `ElabRightBundle`,
    `BoundaryAlign`, `boundaryAlign_of_origEnvOfPack`, `qSeqSiliconStepEquiv_of_miter_and_posts`)
    is already 100% chip-agnostic (modulo the 1-cut vs N-cut generalization of
    `FullMiterNativeBundle`).
  - `ZeroGapCore.lean` §1 (645 LOC) and §4 (260 LOC, once `2319` / `Baochip1x*` constants are
    made parameters) are 100% chip-agnostic!
  - `ZeroGapBridge.lean` (`buildZeroGapShardAndMulProofs`, `buildZeroGapBoundaryProofs`,
    `declareLiveWholeChipCertZeroGap`) is ~95% mechanical `MetaM` proof assembly — only ~15
    `mkConst` references hardcode `Baochip1x*` names, `2319`, and `1` multiplier cut!
- **Main-chip specialized:**
  - `ZeroGapCore` §2: `canonicalBaochipPiTarget` (`7` zero ties + `36` shared-pin aliases),
    `siliconOutSrcBit` (`2,319` connected PO indices into `3,591`-bit `Baochip1xOut`), and their
    proofs (`canonicalBaochipPiLit_ok`, `projSiliconOut_getLsbD_eq_srcBit`).
  - `SiliconMiterBao1x` + `WholeAttest`: closes `QSeqSiliconStepEquiv` with
    `Baochip1xCorrectnessSpec` (coupling `ChipRams18` closed-loop and lifting to RV32 refinement +
    11 datasheet theorems).
- **What BIO needs:**
  - Generic `ZeroGapSlice.lean` + `ZeroGapGeneric.lean` (Tier-0 `<= std3`) parameterized by a
    `ChipZeroGapSpec` record (defined in §4 below) and supporting `0..N` multiplier-cut shards.
  - Generic Tier-1 `MetaM` builder (`GenericZeroGapBridge.lean`) parameterized by a
    `ChipMetaConfig` record so BIO's `BioLiveWholeBlock.lean` does NOT clone `ZeroGapBridge.lean`'s
    800 lines of `SizedBytes` slicing / `MetaM` proof construction.
  - BIO-specific `BioCorrectnessSpec.lean`: defines `BioFunctionalPins` (DFT zero ties + any shared
    physical pins), `projBioSiliconOut` (functional outputs + 4×`bioram1kx32` command cones +
    `CM7AAB_DW_640` cut inputs, dropping `test_so*` and internal/unconnected fields), closed-loop
    `(bioSiliconStep ⊗ BioRams4)` composition (mirroring `ChipRams18` with 4 single-port
    `1024×32` synchronous RAMs), and the `BioZeroGapSpec` instantiation (proving
    `canonicalBioPiLit_ok` and `projBioOut_getLsbD_eq_srcBit`).

### Summary Table

| Stage | Current Files | Chip-Agnostic Today | Main-Chip Specific | BIO Gap |
| :--- | :--- | :--- | :--- | :--- |
| **0. SHA & Cells** | `StdCells{51,Seq}`, `CellLibAudit`, `Sha256Attest`, `WrapperAudit` | `CellLib`, `attestSha256File`, `parseFlatWrappers`, 113/130 cells | 6 main digests, 3 `rdram*` BBs, 12 wrappers, `TopLevelAssumptions` | +17 cell types (S1), +2 async-set MB wrappers, external BIO SHA pins (S0), BIO `CellLibAudit` |
| **1. Front-end** | `Parser`, `Hier`, `Lower`, `ClockTrace`, `SiliconAlign`, `WholeChipAlign` §1, `LiveWholeChip` §1 | `Hier.flattenDesign`, `cutBlackboxes`, `pruneDeadScanLockups`, `elaborateModuleMultiClock`, `ticksToEnables` | `buildCramAxiTopHarness`, `tsmcEntries` in `LiveWholeChip`, 11548/5 checks | `TopHarnessConfig`, S1 `ClockTrace` for `rbspmux` `CKMUX2D`+`AN2D` & BIO CTS pins, per-mod lowering (Wave 2) |
| **2. Right Half** | `ElabAigNative/*`, `VerilogSpanNative/*` | 100% (`ELAG`, `EMAP`, `VSP1`, `SiliconEmit`) | None | None (fits easily in arena/var limits) |
| **3. Left Half** | `ModularFlatten`, `WordAigNative/*`, `QuartzWordCerts/*` | `ModularFlatten`, `WordAigNative`, `ModEmit`, `QuartzWordCerts/Codec` | 62-fn `baochip1xModWordPkg` | Export `Codec` generically; author `bioModWordPkg` for `qBioBdma` |
| **4. Align & Shard** | `RMapBuilder`, `RMapBijectivity`, `SiliconAlign`, `NativeWitnessEmit`, `WholeChipAlign` §2–7 | `RMapBuilder`, `PackedPerm16k` (≤16k), `NativeWitnessEmit`, `findMutantCexHints` | `cram_axi` RMap/PI/PO tables, 31+16+1 shard plan, `132`-FF cut, 6 mutants | `BioWholeAlign.lean`, parameterize `132`→`nCut`, BIO mutants |
| **5. Miter & Solvers** | `ShardCoverNative`, `MulCutNative`, `CecCore`, `AriscaBridge`, `Layer4Core`, `JitCecCore`, `AriscaMulBridge` | All native checkers + all `Core`/tactic files | `FullMiterNativeBundle` hardcodes 1 `mul1Shard` | Multi-cut `List MulCutShardBundle` (`0..N` cuts) for 4×33×33 multipliers (or named-hyp fallback per S9) |
| **6. Zero-Gap Bridge** | `SiliconMiterBridge`, `SiliconMiterBao1x`, `ZeroGapCore`, `WholeAttest`, `ZeroGapBridge`, `LiveWholeChip` | `SiliconMiterBridge` core, `ZeroGapCore` §1 & parameterized §4, ~95% of `ZeroGapBridge` | `canonicalBaochipPiLit`, `siliconOutSrcBit`, `Baochip1xZeroGapCert`, `ChipRams18` | Extract `ZeroGapSlice` + `ZeroGapGeneric` (`ChipZeroGapSpec`) + generic Tier-1 `ZeroGapBridge`; BIO `BioRams4` + `CM7AAB_DW_640` cut spec |

---

## 3. Compositional Alternative Assessment (Per-Module Equivalence vs Flat Whole-Block)

### 3.1 What a True Compositional Proof Theorem Would Require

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
> 5. **Raw Verilog grounding (`VSP1`):** the hierarchical `composeCircuit` semantics of the
>    `k + 1` separately elaborated modules is proved equivalent to the raw flattened netlist bytes
>    of `bio_netlist_redacted.v` (including all `931` submodule port bindings);
>
> then the composed whole-block circuit is step-equivalent to `qBioBdma` under the disjoint union
> `⨆_s rmap_s`.

### 3.2 What Existing Generic Layers Already Provide — and Where They Stop Short

| Existing Generic Layer | What It Already Provides | Where It Stops Short for BIO |
| :--- | :--- | :--- |
| **`Cec/Netlist/HierCore.lean` & `Hier.lean`** (`LoweredHier`, `lowerHier_traceEquiv`, `lowerHier_reuse_traceEquiv`, `elaborateGlueModule`, `computeFieldRanks`, `FieldCompose`) | Automatic `PortLayout` extraction, per-field combinational dependency masks (`computeSubFieldMasks`, `computeGlueFieldMasks`), Kahn acyclicity checking (`computeFieldRanks`), automatic constant-tied pin discharge (`ConstPinsAssume`), and `lowerHier_traceEquiv` / `lowerHier_reuse_traceEquiv` (`<= std3`). | **(1) Single-clock only:** `lowerHierDesign` and `elaborateGlueModule` both call `checkSingleClockDomain` — BIO has `aclk`, `pclk`, `hclk`, RAM BIST clock mux, and 4 gated per-core clocks. **(2) Depth-1 only:** `buildElabSlotsCached` explicitly rejects nested submodules (`!cm.subInsts.isEmpty → error`), whereas BIO has depth `4` (`bio_bdma` → `axil_crossbar` → `axil_crossbar_wr` → `axil_register_wr` → `SNPS_CLOCK_GATE_HIGH_*`). **(3) No blackboxes in glue:** `elaborateGlueModule` rejects `.blackbox` (`CM7AAB_DW_640` is in `bio_bdma` top!). **(4) Kernel AIG lowering only:** `lowerElabHierWithWf` lowers every child and glue via in-kernel `lowerElabToAig` — there is NO `ELAG`/`VSP1`/`EMAP` zero-gap bridge for `LoweredHier`. **(5) No proof reuse on uniquified netlists:** `lowerHier_reuse_traceEquiv` requires `specI.subs s = coreI` (identical gate-level child circuits). |
| **`Quartz/Backend/ModularFlatten.lean`** (`ModWordPkg`, `flattenModQSeq`, `CalleesOk`) + **`WordAigNative`** (`MWW1`) | Compiles hierarchical Quartz modules bottom-up **without inlining** (`ModWordFn` + `.call`), with `O(1)` compositional soundness (`calleesOk_bindQFns`) and verified native x86-64 `modWordToMiterCheckProc`. | Already gives full Quartz-side modularity inside the **flat** whole-block miter! Does NOT require compositional netlist proofs to get modular Quartz compilation. |
| **`Cec/ShardCoverNative`** | COI-trimmed sharding of one flat step miter into independent per-module/per-cone SAT & ARiSCA subproblems, verified by `trimWitnessProc` + `maskCoverProc`. | Already gives full solver-side modularity inside the **flat** whole-block miter! |

### 3.3 Empirical Synthesis Boundary-Crossing Audit of `bio_netlist_redacted.v`

Inspecting `bio_netlist_redacted.v` (`968` modules total: `932` reachable from `bio_bdma` top +
`36` orphaned clock-gate modules from the redacted bridge, max hierarchy depth `4`) reveals five
decisive empirical facts about where synthesis crosses module boundaries:

1. **Zero module reuse across the entire netlist (`0` definitions instantiated `> 1` time across
   `931` reachable submodule instances):**
   Every repeated RTL block — all `4` `picorv32` cores, `4` `picorv32_regs_bio`, `4`
   `picorv32_pcpi_fast_mul`, `4` `regfifo`, `4` `pio_divider`, `4` `Ram_1rw_s`, `4` `rbspmux`,
   `2` `axil_cdc`, `2` `axil_filter`, `28` `cdc_level_to_pulse`, `136` `priority_demux`, and all
   `apb_sfr2` instances — was **uniquified** by synthesis into distinct module definitions with
   distinct cell counts and distinct scan/CTS port signatures (e.g., the 4 `regfifo` copies range
   from `657` to `1,093` cells; the 4 `picorv32_pcpi_fast_mul` copies range from `3,056` to
   `3,274` cells). The headline attraction of compositional verification — proving one core/FIFO/
   multiplier and reusing the proof `4×` via `lowerHier_reuse_traceEquiv` — **yields `0×` reuse
   on this netlist**.
2. **Functional ports ARE preserved cleanly, while DFT scan ports cross `169` module boundaries:**
   Across all replicated families (`picorv32`, `picorv32_pcpi_fast_mul`, `picorv32_regs_bio`,
   `regfifo`, `pio_divider`, `axil_filter`, `axil_cdc_*`, `Ram_1rw_s`, `rbspmux`), every copy has
   the **exact same functional port list** as the RTL (no synthesized `n<digits>` functional
   ports). However, `169` modules have DFT scan ports (`test_si*`, `test_so*`, `test_se`,
   `Internal_scan_in`, `ScanCompression_mode_in`) punched through their headers, and each copy of
   a replicated module has a *different* subset of scan ports (e.g., the 4 `picorv32` modules have
   `57`, `106`, `104`, and `65` scan ports respectively). Scan chains stitch across module
   boundaries, creating artificial inter-module edges unless `test_se = 0` is propagated globally.
3. **Post-CTS and clock-gating nets cross `38` module boundaries (`71` non-ICG modules have `≥ 2`
   clock/CTS input ports):**
   This is the sharpest technical obstacle to compositional per-module proofs. Clock-tree
   synthesis and clock-gate optimization punch post-CTS clock ports (`clock_opt_cts_*`) across
   module boundaries — and critically, **parent-owned ICGs (`SNPS_CLOCK_GATE_HIGH_*`) drive gated
   clocks across child boundaries**:
   - Inside `picorv32`, parent-level `SNPS_CLOCK_GATE_HIGH_*` instances drive CTS clock ports
     entering `picorv32_pcpi_fast_mul` (which receives `2`–`5` clock/CTS inputs depending on the
     core index).
   - Inside `bio_bdma` top, parent-level `SNPS_CLOCK_GATE_HIGH_*` instances drive CTS clock ports
     entering `axil_crossbar` and down through `axil_crossbar_{rd,wr}` into `axil_register_*`, as
     well as into `axil_cdc` (`10`–`12` clock/CTS inputs!) and `scc_ff` (`4` clock/CTS inputs).
   - Proving `picorv32_pcpi_fast_mul` or `axil_crossbar` in isolation against a single-clock
     Quartz module requires *knowing which CTS port carries an ungated clock vs a parent-ICG-gated
     clock and what the parent's enable expression is*. In a flat netlist, `ClockTrace` simply
     traces backward across the flattened ICG and resolves every flop to `(rootClock, polarity,
     effEnables)` automatically with zero manual interface contracts!
4. **Top-level glue is large (`8,013` direct instances, `1,878` local FF bits, `347` direct child
   instances, `1` blackbox `CM7AAB_DW_640`):**
   Even if all leaves were proved separately, the `bio_bdma` top glue alone has `1,878` FFs and
   `8,013` direct cells plus `347` child interfaces to compose — requiring multi-clock,
   blackbox-aware, depth-4 compositional infrastructure that does not exist today.
5. **Automated boundary-crossing detection checks (useful for Wave-2 per-module bring-up):**
   - *Port-list diff vs public RTL:* partition every submodule's ports into `{functional, dft_scan,
     cts_clock, unexpected}`; fail closed if `unexpected ≠ ∅`.
   - *Flat vs local `ClockTrace` comparison:* run `ClockTrace` on the flattened netlist and compare
     each flop's `(rootClock, effEnables)` against tracing only inside its submodule. Any flop
     whose `effEnables` contains an ICG outside its submodule, or whose local `rootClock` is a
     `clock_opt_cts_*` port, is flagged as a cross-boundary clock crossing.
   - *`FieldCompose` / `computeSubFieldMasks` + `computeFieldRanks`:* detects any combinational
     feed-through cycles across module boundaries (which would block naive module-level
     composition).
   - *Local vs global `RMap` bijectivity:* flags any flop merged, duplicated, or constant-folded
     across a boundary.

### 3.4 Decision Matrix & Plain Recommendation for Wave 3

| Criterion | Pure Compositional (Per-Module + Compose) | Flat Whole-Block Zero-Gap | **Recommended Hybrid (Wave 2 Per-Mod + Wave 3 Flat)** |
| :--- | :--- | :--- | :--- |
| Proof reuse across 4× replicated blocks | **0×** (all 931 netlist submods uniquified) | Quartz side: **4×** (`ModularFlatten`); CEC: sharded | Quartz side: **4×**; CEC: sharded |
| Cross-boundary CTS/ICG (38 mods) & scan (169 mods) | Must extend `Hier` to multi-clock + parent-ICG contracts + depth-4 + blackboxes | **Eliminated automatically** by `Hier.flattenDesign` + `ClockTrace` | Eliminated in Wave 3; locally tied/flagged in Wave 2 |
| New verified x86-64 JIT images required | Yes (new hierarchical `VSP1`/compose checker, or cannot scale in-kernel) | **Zero** (reuses all 8 existing images!) | **Zero** |
| Whole-block runtime & memory risk | Unproven at 69k cells / 932 modules | **Proven** at 11,548 FFs (~8 min, 24 GB) — BIO is 11,849 FFs (+2.6%) | **Proven** |
| Fast leaf debugging during Wave 2 | Strong | Slow without Wave-2 leaf checks | **Strong** (Wave 2 does per-module CEC; Wave 3 does flat zero-gap) |

**Plain recommendation for Wave 3:** Use the **Hybrid architecture** — per-module live CEC in
Wave 2 for fast leaf bring-up (treating it as an untrusted/local check, or optional per-module
theorems for clean single-clock leaves like `regfifo`/`pio_divider`), and **flat whole-block
zero-gap CEC** in Wave 3 over the generalized generic pipeline (`ZeroGapSlice` + `ZeroGapGeneric`
+ generic Tier-1 `ZeroGapBridge`) reusing all `8` verified x86-64 images.

### 3.5 Risks in the Recommended Architecture

1. **Four `33×33` signed multipliers (`picorv32_pcpi_fast_mul{0..3}`) — RESOLVED BY S9 SPIKE:**
   The main chip had one `16×16×4` multiplier stage (`132` FFs) solved by `4` ARiSCA `BVP1` lanes.
   BIO has `4` uniquified `33×33→64` signed multipliers (`133` FFs, ~`3,200` cells each).
   *Update (S9 completed spike):* All `4` synthesized BIO multipliers **can be closed with zero
   gap** using LeanQbe's already-verified C0/x86-64 checkers (`NativeAriscaCheck.ariscaReal` +
   `NativeCec.cecRealX64`) — **no fallback hypothesis is needed**. All `4 × 64 = 256` `rd` flops
   fit in a single `mul_rd_ff` cut shard (`4` lanes of `64` bits, `invBit = false`, zero retiming,
   pure combinational cone `rs1[32:0], rs2[32:0] -> rd_d[63:0]`). S9's primary route (Route 2A:
   `4` `spec = 2` ART certs checked by `ariscaProc` in `~0.65 s` total, or hybrid Route 2A+2B:
   `1× ariscaProc` + `3× cecProc` with `CEH2` FRAIG hints in `2.4–4.0 ms` each) requires a small
   focused Wave-2/3 follow-up adding an AIGER-lane link option (`~200–350` LOC) to `MulCutNative`.
   Our multi-cut `MultiCutFullMiterBundle` (`0..N` cuts) supports both single-shard (`4`-lane) and
   per-core (`4`-shard) layouts cleanly.
2. **Clock-tree tracing on BIO's `rbspmux` (`CKMUX2D` + `AN2D`) and top-level CTS ports — MEDIUM
   RISK:**
   S1 must ensure `ClockTrace` handles `rbspmux`'s RAM clock mux (`CKMUX2D` selected by `cmbist =
   0` + `AN2D`) and confirm the exact root-clock mapping of BIO's two top-level post-CTS clock
   ports (`clock_opt_cts_*`) and `CM7AAB_DW_640` cut ports before Wave 3 elaboration can pass
   `elaborateModuleMultiClock` + `VSP1`.
3. **Inverted / multi-bit / constant-folded flops — LOW–MEDIUM RISK:**
   BIO uses `978` QN-only scan flops (`SDFQNOPTBAD`, `SDFQND`, `SDFCNQNOPTBAD`, `SDFSYNQND`) and
   `1,923` multi-bit scan flops (including async-set `MB{2,4}SRLSDFSNQD`). `ZeroGapCore` and
   `SiliconMiterBridge` already support arbitrary `invBit` masks, and `StdCellsSeq` handles
   QN-only flops (`qPin := ""`). However, if synthesis constant-folded or merged any RTL register
   bit, strict `BijectiveRMap` requires `qBioBdma` to omit that bit (matching BRIEF_COMMON §5's
   "model what was fabricated" rule).
4. **Tier-1 `MetaM` memory / kernel heartbeat budget — LOW RISK:**
   BIO's `11,849` FFs and `9.99 MB` netlist are within `+2.6%` / `+12%` of the main chip's
   `11,548` FFs / `8.9 MB`, and `4` multiplier cuts add `3` extra `MCL1` + `6` extra `MulCut`
   checks (`~10` extra `_native_obs` total). Factoring per-cut proof lemmas via `addCheckedThm`
   keeps kernel WHNF memory bounded within the existing `24G` live-build limit.

---

## 4. Concrete Proposal: Generic Chip-Description Interface & Extraction Order

Rather than one monolithic record mixing Tier-0 `Prop` semantics with Tier-1 `MetaM` plumbing, we
propose **three small, layered records** respecting the Tier-0 / Tier-1 firewall (`[J1]`):

### 4.1 Record 1 — `ChipZeroGapSpec` (Tier-0, `<= std3`, `Cec/Netlist/ZeroGapGeneric.lean`)

Pure mathematical specification of a chip's zero-gap verification target:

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

Both `cram_axi` (`baochip1xZeroGapSpec`) and `bio_bdma` (`bioZeroGapSpec`) instantiate
`ChipZeroGapSpec`. Paired with `LiveMulCutSbBundle` and `MultiCutFullMiterBundle` (`0..N` cuts),
a single Tier-0 theorem **`chip_zero_gap_live`** (`<= std3`) discharges `ChipZeroGapCert spec`
(`Nonempty (BijectiveRMap spec.State.size rmap)` + `∃ inp, spec.pinPred inp` +
`QSeqSiliconStepEquiv` + `sha256Digest nlBs = spec.netlistSha256` + `ByteSpanNetlistSat`) for
**any** chip! Chip-specific correctness layers (`SiliconMiterBao1x` for `ChipRams18`, or
`SiliconMiterBio` for `BioRams4` + `CM7AAB_DW_640` cut) remain ~50-line wrappers composing
`ChipZeroGapCert` with the chip's closed-loop RAM theorem.

### 4.2 Record 2 — `ChipFrontEndConfig` (Tier-0 untrusted alignment/elaboration config)

Parameterizes netlist loading, top-harness generation, flattening, blackbox cutting, and ICG
elaboration (used in Stage 1):

```lean
structure ChipFrontEndConfig where
  topModName       : String
  harnessName      : String
  cellEntries      : List (String × CellKind)
  zeroTiePorts     : String → Bool           -- e.g. isFunctionalZeroTiePort
  portAliasMap     : List (String × String)  -- e.g. [("clock_opt_cts_..._22", "always_on"), ...]
  openOutPorts     : String → Bool           -- e.g. isScanOutPort
  expectedFlops    : Nat
  expectedDomains  : Nat
  expectedConnPos  : Nat
  buildRMap        : FullChipIcgElab → Except String (Array Nat × RMap)
  buildPiAlign     : FullChipIcgElab →
    Except String (Array (Option Nat) × Std.HashMap Nat Nat × List (Nat × Bool))
  buildPoAlign     : FullChipIcgElab → Except String (Array (Option Nat) × Array String × Nat)
  buildFfShards    : RMap → IO (Array CecShard)
  poShardGroups    : Array (String × (String → Bool) × String)
  mulCutSpecs      : Array MulCutShardConfig -- 0, 1 (Bao1x), or 4 (BIO)
```

where `MulCutShardConfig` specifies `(name, goldLatchPath, nCut, laneRanges, buildGoldCut,
buildImplCut)`.

### 4.3 Record 3 — `ChipTier1MetaConfig` (Tier-1 `MetaM` declaration builder config)

Parameterizes `declareLiveChipCertZeroGap` (replacing the ~15 hardcoded Bao1x `mkConst` calls in
`ZeroGapBridge.lean`):

```lean
structure ChipTier1MetaConfig where
  specConstName   : Name   -- e.g. ``ZeroGapCore.baochip1xZeroGapSpec or ``BioZeroGapCore.bioSpec
  inTyName        : Name   -- e.g. ``Baochip1xSiliconWrapIn
  stateTyName     : Name   -- e.g. ``Baochip1xState
  outTyName       : Name   -- e.g. ``Baochip1xOut
  pkgConstName    : Name   -- e.g. ``QuartzWordCerts.baochip1xModWordPkg
  piLitFnName     : Name   -- e.g. ``ZeroGapCore.canonicalBaochipPiLit
  poSrcBitName    : Name   -- e.g. ``ZeroGapCore.siliconOutSrcBit
  inSize          : Nat
  stateSize       : Nat
  outSize         : Nat
  nConnPo         : Nat
  mainThmName     : Name   -- e.g. `baochip1x_silicon_verified or `bio_silicon_verified
```

### 4.4 Extraction Order

1. **Phase A (S12 today — Tier-0 `<= std3`, additive + low-risk):**
   - Extract **`LeanQbe/T/Examples/Cec/Netlist/ZeroGapSlice.lean`**: all chip-agnostic wire-parser
     extractors, `SizedBytes` framing (`u32Sb`, `frameSbList`, `packFramedBytes_eq_sbConcatList`),
     GMP `fastPow2Aux` / `sbConcatFast` / `sbConcatListFast` / `encodeModWordPkgSizedFast` +
     generic `modWordPkgSb_eq_of_{fast,fnLits}`, `sbWord32` / `checkSbWords` divide-and-conquer
     verifier, native postcondition lifters, and fully parameterized `mww*_of_slice` /
     `emap*_of_slice` lemmas.
   - Extract **`LeanQbe/T/Examples/Cec/Netlist/ZeroGapGeneric.lean`**: `MulCutShardBundle`,
     `MultiCutFullMiterBundle` (`0..N` multiplier cuts!), `miterEquiv_of_multiCut_bundle`,
     `qSeqSiliconStepEquiv_of_multiCut_posts`, `ChipZeroGapSpec`, `ChipZeroGapCert`,
     `LiveMulCutSbBundle`, and master generic `chip_zero_gap_live`.
   - Re-express `Bao1x/Netlist/ZeroGapCore.lean` on top of `ZeroGapSlice` + `ZeroGapGeneric`
     (instantiating `baochip1xZeroGapSpec` while keeping every existing declaration and headline
     theorem signature byte-for-byte intact), and verify Tier-0 + Tier-1 + live `Bao1xLiveWholeChip`.
2. **Phase B (Early Wave 2 — Tier-0 codec & front-end config):**
   - Hoist `QuartzWordCerts/Codec.lean` (717 LOC, 0 Bao1x deps) to
     `LeanQbe/T/Examples/Quartz/Backend/ModWordCodec.lean` (re-exported by `QuartzWordCerts/Codec`)
     so BIO's `BioWordCerts` uses it directly.
   - Hoist generic front-end elaboration helpers (`buildTopHarness`, `classifyDesignMods`,
     `tieUndrivenModOutputs`, `injectIcgProbes`, `rebuildIcgDrivers`, `buildDomainAudit`,
     `findMutantCexHints`, `packInvBitMask`) into `Cec/Netlist/ChipFrontEnd.lean` parameterized by
     `ChipFrontEndConfig`.
   - Coordinate with S1 on the two S1-owned front-end gaps: `ClockTrace` handling of `rbspmux`'s
     `CKMUX2D` + `AN2D` clock path, and per-module lowering for Wave-2 bring-up.
3. **Phase C (Late Wave 2 / Early Wave 3 — Tier-1 generic orchestration):**
   - Hoist `Sha256Attest` core (`hexToBytes32`, `sha256Digest_eq_of_runExecPost`,
     `attestSha256File`), `JitCecCore`, `AriscaMulBridge`, and parameterized `ZeroGapBridge`
     (`ChipTier1MetaConfig` supporting `0..N` `LiveMulCutBundle`s) into a shared Tier-1 library
     (e.g. `tier1/Tier1/NetlistKit/` or `tier1/SiliconKit/`), with `tier1/Bao1xNetlist/` becoming
     thin main-chip instantiations and `tier1/BioNetlist/` instantiating the same kit for BIO.
4. **Phase D (Wave 3 — BIO Live Whole-Block Closure):**
   - Instantiate `bioZeroGapSpec`, `bioFrontEndConfig`, `bioTier1MetaConfig`, `BioCorrectnessSpec`
     (`BioRams4` closed-loop + `CM7AAB_DW_640` cut + `BioFunctionalPins`), and `BioLiveWholeBlock`
     — ~600–900 LOC of BIO-specific glue instead of cloning ~5,000 LOC.
