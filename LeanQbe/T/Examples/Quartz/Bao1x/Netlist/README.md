# `LeanQbe/T/Examples/Quartz/Bao1x/Netlist`: Bao1x Main-Chip Silicon TCB & Tier-0 Netlist Bridge

This directory (`14` `.lean` modules, `7,475` LOC, plus `2` Verilog wrapper files in `Cells/` and
`fetch_netlist.sh`) holds the Tier-0 (`<= std3`) cell library, artifact digests, modular Quartz
word-level package, alignment glue, and sequential miter bridges for the taped-out Baochip-1x main
SoC (`cram_axi` + `VexRiscvAxi4`, `11,548` physical flip-flops, `2,319` connected functional POs).

The netlist verification stack follows the repository's two-tier separation
([`docs/two_tier_policy.md`](../../../../../../docs/two_tier_policy.md), enforced by firewall rule
`[J1]`):

- **Tier-0 (this directory):** Pure `<= std3` definitions and theorem cores with zero
  `LeanQbeAttest` or `MetaM` JIT dependencies. Imported by
  [`LeanQbe/T/Examples/Hub.lean`](../../../Hub.lean) and built by the default `LeanQbe` target
  without any external netlist file.
- **Tier-1 ([`tier1/Bao1xNetlist/README.md`](../../../../../../tier1/Bao1xNetlist/README.md)):**
  Separate Lake workspace (`tier1/lakefile.toml`, `9` `.lean` modules) containing `MetaM` builders
  and live JIT-attested theorems that invoke QBE-compiled, machine-checked x86-64 images in-process
  via `LeanQbe.Attest.runExec` / `runExecBatch` (no external solver or EDA binaries).

The external public taped-out netlist
([`vex-labeled-redacted-clean.v`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v),
`9,602,800` bytes, SHA-256 `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`,
pinned in `CellLibAudit.lean`) is required only when building the opt-in Tier-1 target
`Bao1xLiveWholeChip`.

---

## Tier-0 Modules (`14` `.lean` files)

| Module | LOC | Role |
| :--- | ---: | :--- |
| [`StdCells51.lean`](StdCells51.lean), [`StdCellsSeq.lean`](StdCellsSeq.lean) | `371`, `323` | Standard-cell library: `87` combinational cells (`51` equations) + `24` single-bit sequential/ICG/latch primitives (`21` DFFs, `1` `CKLNQD` ICG, `2` latches) + `3` SRAM blackboxes = `114` `tsmcLib` entries (`tsmcEntries_length`). The `12` composite wrappers live in [`Cells/`](Cells/) and are kept outside `tsmcLib`. |
| [`CellLibAudit.lean`](CellLibAudit.lean) | `355` | TCB root: `6` pinned SHA-256 digests (`pinnedArtifactDigests`), cell-inventory accounting (`cell_inventory_accounting`), `13` kernel-checked truth-table/sanity theorems, `TopLevelAssumptions`, and the `4` confirmed silicon caveats from `Verify/AuditCaveats.lean`. |
| [`QuartzWordCerts.lean`](QuartzWordCerts.lean) + [`QuartzWordCerts/`](QuartzWordCerts/) (`Codec`, `Soc`, `VexComb`, `VexSeq`) | `1,853` total | Kernel-checked `62`-function modular `W2AG` v1 package for `11,548`-FF `qBaochip1xSiliconWrap` (`baochip1xModWordPkg_{wf,sound}`, `baochip1xQuartzPkgSb_{valid,parse}`), `<= std3`, zero `_native_obs`. |
| [`WholeChipAlign.lean`](WholeChipAlign.lean) | `1,505` | Untrusted declarative alignment glue: `buildCramAxiTopHarness`, `16` PO shard groups, `11,548`-FF `buildFull11548RMap`, PI/PO alignment, `build31NonMul1FfShards`, the `132`-FF `MulStage1` cut, and `6` whole-chip negative-control mutants. |
| [`CecCore.lean`](CecCore.lean) | `1,210` | `FDP1` `SizedBytes` packing, per-shard `miterEquiv_of_chunkCecFdPost`, `attestedCombShardPack_of_cecFdPost`, and `MiterEquiv` → `TraceEquiv` lifts (`quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv`, `silicon_traceEquiv_of_attested_shards`). |
| [`AriscaBridge.lean`](AriscaBridge.lean) | `113` | Bao1x specialization of chip-agnostic [`AigToBvp1.lean`](../../../Cec/Seq/AigToBvp1.lean): `encodeAigPairToBvp1`, `aigPair_evalComb_eq_of_ariscaWasmPost`, and `mulStage1_uncond_equiv_of_lanes_and_shell`. |
| [`Layer4Core.lean`](Layer4Core.lean) | `261` | Native-postcondition lifters (`trimWitnessOk_of_runExecPost`, `maskCoverOk_of_runExecPost`, `mulCutPost_of_runExecPost`, `tgt_evalLit_eq_of_mulCutPosts`, `checkElabAigWire_of_runExecPost`, `miterEquiv_of_cecRunExecPost`), `SizedBytes` `sbConcat` header-splitting lemmas (`sb_toList_len_mod4_eq_zero`, `origIdx_len_eq_of_cecHdr20`, `trimWitnessPost_of_sbSplit`, `maskCoverPost_of_sbList`), and `sbTripleToShardEntry`. |
| [`ZeroGapCore.lean`](ZeroGapCore.lean) | `1,373` | Silicon miter composition core (delegating generic slice and multi-cut helpers to `Cec/Netlist/{ZeroGapSlice,ZeroGapGeneric}.lean`): `Baochip1xZeroGapCert` (including SHA-256 pinning of `nlBs` to `sha256HexVexRedactedClean` and `VSP1` `ByteSpanNetlistSat`), `2,647`-bit `canonicalBaochipPiLit_ok`, `2,319`-bit `projSiliconOut_getLsbD_eq_srcBit`, and `baochip1x_zero_gap_live` (without an abstract `FrontEndLowering` parameter). |
| [`SiliconMiterBao1x.lean`](SiliconMiterBao1x.lean) | `112` | Bao1x specialization of [`Cec/Netlist/SiliconMiterBridge.lean`](../../../Cec/Netlist/SiliconMiterBridge.lean), exporting `baochip1x_siliconStepEquiv_of_zero_gap_posts` and `baochip1xSiliconCorrectness_of_zero_gap_posts` (`<= std3`). |

Supporting assets in this directory:
- [`Cells/tsmc_seq_wrappers.v`](Cells/tsmc_seq_wrappers.v) (`4,708` B, SHA-256 `7c61b69a...`):
  `12` composite sequential wrapper definitions (`6` `SDFK*` sync-clear/set + `6` `MB2*`/`MB4*`
  banks, with async-clear `SDFCNQD` for `MB{2,4}SRLSDFCNQD`), parsed and verified in-kernel by
  `tier1/Bao1xNetlist/WrapperAudit.lean`.
- [`Cells/tsmc_seq_wrappers_vendor_sync.v`](Cells/tsmc_seq_wrappers_vendor_sync.v) (`4,356` B,
  SHA-256 `3d3c0293...`): negative-control wrapper file matching vendor `mbdff.v` sync-clear
  semantics for the `D-MB-CDN` separation theorem (`d_mb_cdn_async_vs_vendor_sync_bytes`).
- [`fetch_netlist.sh`](fetch_netlist.sh): downloads public `vex-labeled-redacted-clean.v` from
  `baochip/vex-sim` @ `5ade4340797969f90fcc6d2211759b597eab243e` by default (or copies
  `BAOCHIP_NETLIST_SRC` / downloads `BAOCHIP_NETLIST_URL`) and checks its pinned SHA-256
  (`384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`).

---

## Trust Boundary, Assumptions, Cuts, and Limitations

1. **Tier-0 vs. Tier-1 trust base:**
   - All `14` modules here are pure `<= std3`. When instantiated on the real netlist by
     `tier1/Bao1xNetlist/LiveWholeChip.lean`, the resulting theorems (`Live.baochip1x_silicon_verified`,
     `Live.silicon_correctness`, `Live.atpg_two_trace_noninterference`, `Live.silicon_runs_addMul32`,
     `Live.silicon_runs_sumArray32`) depend on Lean's standard axioms plus pinned `_native_obs`
     execution axioms (`112` positive observations across `8` verified x86-64 images, checked by
     `auditStd3PlusNativeObs ... 110`, plus `6` separate `rc = 10` mutant observations).
   - What `ZeroGapCore` / `SiliconMiterBridge` establish: they replace the earlier abstract
     `FrontEndLowering` parameter with verified native postconditions linking
     `qBaochip1xSiliconWrap.stepFn` to `origProb.outs[*].1` (`QuartzWordCerts` + `MWW1`),
     `w : ElabAigWire` to `origProb.outs[*].2` (`ELAG` + `EMAP`), the sharded miter
     (`ShardCoverNative` + `MulCutNative` v2 + `CecX64` + `AriscaWasmX64`), SHA-256 pinning of
     `vex-labeled-redacted-clean.v`, and `VSP1` `ByteSpanNetlistSat`.
   - **`VSP1` and netlist-elaborator TCB boundary:** `VSP1` (`VerilogSpanNative.ByteSpanNetlistSat`)
     verifies contiguous byte-span partitioning of the SHA-256-pinned netlist bytes and `ELAG`
     structural/dead-net self-consistency; it does **not** parse Verilog cell semantics or prove
     that the extracted `ElabNetlist` matches the Verilog gate semantics of the raw bytes.
     Therefore, the Lean netlist elaborator (`Parser`, `Hier`, `ClockTrace`, `Elab`, `D-MB-CDN`
     async-clear override on `MB{2,4}SRLSDFCNQD`, `tieUndrivenModOutputs`, CTS clock aliasing,
     `emitElabAigWitness`) remains in the TCB, along with Lean 4's kernel, the narrow `_native_obs`
     runtime execution axiom for the `8` QBE-verified x86-64 images, the `114`-entry `tsmcLib`
     primitive definitions (`StdCells51.lean`, `StdCellsSeq.lean`), and the external behavioral SRAM
     and functional-pin assumptions below.
2. **Cell-library audit boundary:**
   - `CellLibAudit.lean` pins `6` SHA-256 digests (`vex-labeled-redacted-clean.v`,
     `tsmc_seq_wrappers.v`, `tsmc_seq_wrappers_vendor_sync.v`, `StdCells51.lean`, `stdcells_rtl.v`,
     `mbdff.v`).
   - `Sha256Attest` and `LiveWholeChip` check `4` of those digests at build time via verified
     x86-64 `sha256HashProc` (`vex-labeled-redacted-clean.v`, both `Cells/tsmc_seq_wrappers*.v`,
     and `StdCells51.lean`), and `WrapperAudit` proves `RawNetlistReactiveRound` truth tables for
     all `12` composite wrappers in-kernel.
   - The `87` combinational equations in `StdCells51.lean` and `24` sequential/ICG/latch primitives
     in `StdCellsSeq.lean` are auditable Lean definitions (spot-checked by `13` kernel theorems in
     `CellLibAudit.lean`); external vendor simulation files `stdcells_rtl.v` and `mbdff.v` are not
     re-parsed during main-chip builds (unlike the BIO companion auditor `bio_cell_audit`).
3. **Physical cuts and boundary assumptions (`CellLibAudit.TopLevelAssumptions` & `Baochip1xCorrectnessSpec`):**
   - **`18` cut `rdram*` SRAM macros (`allowBlackboxOracle = false`):** `4×` ICache banks
     (`512×64`), `4×` ICache tags (`128×22`), `4×` DCache tags (`128×22`), `4×` DCache data
     (`1024×32` 4-byte-masked), and `2×` Mailbox (`1024×32`). Their `1,248` `aclk↓` wrapper flops
     are verified inside the netlist miter; the underlying RAM arrays are coupled behaviorally via
     `ChipRams18`.
   - **Functional pin ties (`SiliconFunctionalPins`):** Equivalence holds under `testSe = 0`, `7`
     zero DFT/BIST/user pin ties, and `36` shared physical pin equalities (`aclk`, `sramTrm[0..2]`,
     `16× ramclk/ramclkb`). Scan-chain behavior (`testSe = 1`) and MBIST (`cmBist = 1`) are outside
     the functional equivalence theorem.
   - **Clocks and resets:** `5` independent clock tick enables (`ClockTicks5`: `8,853 aclk↑`,
     `1,362 always_on↑`, `1,248 aclk↓`, `84 tck↑`, `1 tck↓`) and `3` reset classes (`10,335`
     sync/no-reset, `1,210` async-clear `D-MB-CDN`, `3` async-set `SDFSNQOPPSBD`). Electrical
     timing, setup/hold, metastability, and power/fault injection are not modeled.
   - **Four confirmed silicon caveats:** Exposed explicitly via [`../Verify/AuditCaveats.lean`](../Verify/AuditCaveats.lean)
     (`NoAesMemStall`, `NoIoAtomics`, `TlbSingleHitDiscipline`, `SiliconCsrSemantics`).

---

## Build & Audit (from repository root)

```bash
# Tier-0: built with the default LeanQbe library (LeanQbe.lean -> LeanQbe.T.Examples.Hub).
# 47 Tier-0 netlist/miter headlines (40 Bao1x.Netlist.* + 7 Cec.Netlist.{SeqBridge,SiliconMiterBridge})
# are pinned <= std3 in scripts/headlines.d/bao1x.txt (333 total).
lake build LeanQbe
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt

# Tier-1 CI suite (netlist-free): builds Bao1xNetlistCore; on x64 also Bao1xNetlist and
# audits scripts/headlines.d/tier1/bao1x.txt (20 theorems).
bash scripts/tier1_check.sh --suite bao1x

# Tier-1 opt-in (x64): download public vex-labeled-redacted-clean.v (9,602,800 bytes)
# and build Bao1xLiveWholeChip.
bash LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist
(cd tier1 && BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist lake build --wfail Bao1xLiveWholeChip)
```

## Related

- [`../README.md`](../README.md): Baochip-1x top-level verification index.
- [`../BAOCHIP_VERIFICATION_ARCHITECTURE.md`](../BAOCHIP_VERIFICATION_ARCHITECTURE.md): End-to-end
  main-chip architecture diagram and pipeline walkthrough.
- [`../BAOCHIP_QUARTZ_AUDIT.md`](../BAOCHIP_QUARTZ_AUDIT.md): Four-file auditor reading guide and
  TCB ledger.
- [`tier1/Bao1xNetlist/README.md`](../../../../../../tier1/Bao1xNetlist/README.md): Detailed guide
  to all `9` main-chip Tier-1 driver modules.
- [`../Verify/KrakenRefines/README.md`](../Verify/KrakenRefines/README.md): Milestone 3/4 and
  `CT-2`/`CT-3` theorems consuming `Baochip1xSiliconCorrectness`.
- [`scripts/headlines.d/tier1/README.md`](../../../../../../scripts/headlines.d/tier1/README.md):
  Tier-1 headline manifests.
