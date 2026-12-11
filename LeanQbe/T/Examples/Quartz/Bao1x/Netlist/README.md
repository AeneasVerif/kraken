# `LeanQbe/T/Examples/Quartz/Bao1x/Netlist` & `tier1/Bao1xNetlist`: Bao1x Silicon TCB & JIT-Attested Netlist Equivalence

Two-tier layout (see [`docs/two_tier_policy.md`](../../../../../../docs/two_tier_policy.md)) for the
Bao1x gate-level netlist work (`11,548` physical flip-flops, `2,319` connected POs):

- **Tier-0** (this directory): pure `<= std3` theorem cores with no `LeanQbeAttest` / `MetaM`
  plumbing, imported by [`LeanQbe/T/Examples/Hub.lean`](../../../Hub.lean) and therefore built by the
  default `LeanQbe` library.
- **Tier-1** ([`tier1/Bao1xNetlist/`](../../../../../../tier1/Bao1xNetlist/), separate
  `tier1/lakefile.toml`): thin `MetaM` builders and live JIT-attested theorems that run verified
  native procedures through `LeanQbe.Attest.runExec` / `runExecBatch` (CEC and ARiSCA included; no
  external CLI binaries or solver shared libraries). The tier boundary is enforced by firewall rule
  `[J1]` (`scripts/firewall/allowlists.py`).

The external taped-out netlist (vex-redacted-clean.v, SHA-256 pinned in `CellLibAudit`) is needed
only for the opt-in `Bao1xLiveWholeChip` target. The overall architecture is described in
[Bao1x verification architecture](../BAOCHIP_VERIFICATION_ARCHITECTURE.md).

## Tier-0 modules (`LeanQbe.T.Examples.Quartz.Bao1x.Netlist.*`)

| Module | Role |
| :--- | :--- |
| [`StdCells51.lean`](StdCells51.lean), [`StdCellsSeq.lean`](StdCellsSeq.lean) | Standard-cell library: `87` combinational cells + `24` sequential/ICG/latch primitives + `3` SRAM blackboxes = `114` `tsmcLib` entries (`tsmcEntries_length`); the `12` composite wrappers live in [`Cells/`](Cells/) and are kept out of `tsmcLib`. |
| [`CellLibAudit.lean`](CellLibAudit.lean) | TCB root: `6` pinned SHA-256 digests (`pinnedArtifactDigests`), cell-inventory accounting, `13` kernel-checked truth-table/sanity theorems, `TopLevelAssumptions`, and `4` silicon caveats. |
| [`QuartzWordCerts.lean`](QuartzWordCerts.lean) + [`QuartzWordCerts/`](QuartzWordCerts/) (`Codec`, `Soc`, `VexComb`, `VexSeq`) | Kernel-checked `62`-function modular `W2AG` v1 package for `qBaochip1xSiliconWrap` (`baochip1xModWordPkg_{wf,sound,calleesOk,root}`, `baochip1xQuartzPkgSb_{valid,parse}`), `0` `_native_obs`. |
| [`WholeChipAlign.lean`](WholeChipAlign.lean) | Untrusted declarative alignment glue: `buildCramAxiTopHarness`, `16` PO shard groups, table-driven `11,548`-FF `buildFull11548RMap`, PI/PO alignment, `build31NonMul1FfShards`, the `132`-FF `MulStage1` cut, and `6` whole-chip negative-control mutants. |
| [`CecCore.lean`](CecCore.lean) | `FDP1` `SizedBytes` packing, per-shard `miterEquiv_of_chunkCecFdPost`, `attestedCombShardPack_of_cecFdPost`, and `MiterEquiv` -> `TraceEquiv` lifts (`quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv`, `silicon_traceEquiv_of_attested_shards`). |
| [`AriscaBridge.lean`](AriscaBridge.lean) | Thin Bao1x wrapper over chip-agnostic [`AigToBvp1.lean`](../../../Cec/Seq/AigToBvp1.lean) (`184` LOC, decoupled in `52d0cc7b2`): AIG-pair -> `BVP1` encoder (`encodeAigPairToBvp1`), `aigPair_evalComb_eq_of_ariscaWasmPost`, and `mulStage1_uncond_equiv_of_lanes_and_shell`. |
| [`Layer4Core.lean`](Layer4Core.lean) | `FrontEndLowering` / `NativeLayer4Lowering` contracts, native-postcondition lifters (`trimWitnessOk_of_runExecPost`, `maskCoverOk_of_runExecPost`, `mulCutPost_of_runExecPost`, `checkElabAigWire_of_runExecPost`, `miterEquiv_of_cecRunExecPost`), and `baochip1x_silicon_correctness{,_native_layer4,_native_layer4_live}`. |
| [`ZeroGapCore.lean`](ZeroGapCore.lean) | Zero-gap composition core: `Baochip1xZeroGapCert` (including `sha256Digest nlBs = hexToBytes32Spec sha256HexVexRedactedClean`, added in `a9c755e42`), `2,647`-bit `canonicalBaochipPiLit_ok`, `2,319`-bit `projSiliconOut_getLsbD_eq_srcBit`, and master `baochip1x_zero_gap_live` (no `FrontEndLowering` hypothesis). |
| [`SiliconMiterBao1x.lean`](SiliconMiterBao1x.lean) | Thin Bao1x specialization (`52d0cc7b2`) of the chip-agnostic Tier-0 master bridge [`SiliconMiterBridge.lean`](../../../Cec/Netlist/SiliconMiterBridge.lean), exporting `baochip1x_siliconStepEquiv_of_zero_gap_posts` and `baochip1xSiliconCorrectness_of_zero_gap_posts` (`<= std3`). |
| [`fetch_netlist.sh`](fetch_netlist.sh) | Copies (`BAOCHIP_NETLIST_SRC`) or downloads (`BAOCHIP_NETLIST_URL`) the external netlist and checks its pinned SHA-256. |

## Tier-1 modules (`tier1/Bao1xNetlist/*`)

| Module | Lake target | Role |
| :--- | :--- | :--- |
| [`JitCecCore.lean`](../../../../../../tier1/Bao1xNetlist/JitCecCore.lean) | `Bao1xNetlistCore`, `Bao1xNetlist` | `runExecBatchCecFd`, `auditStd3PlusNativeObs`, and `jit_cecfd_*` tactics over `CecCore`. |
| [`AriscaMulBridge.lean`](../../../../../../tier1/Bao1xNetlist/AriscaMulBridge.lean) | `Bao1xNetlistCore`, `Bao1xNetlist` | `runExecBatchArisca` and `jit_arisca_aig_pair(s)` tactics over `AriscaBridge`. |
| [`Sha256Attest.lean`](../../../../../../tier1/Bao1xNetlist/Sha256Attest.lean) | `Bao1xNetlist` | Live verified x86-64 `sha256HashProc` attestation of the `3` in-repo artifacts (both `Cells/tsmc_seq_wrappers*.v` files and `StdCells51.lean`) plus fail-closed `attestSha256File`. |
| [`WrapperAudit.lean`](../../../../../../tier1/Bao1xNetlist/WrapperAudit.lean) | `Bao1xNetlist` | In-kernel parse and `RawNetlistReactiveRound` truth tables for all `12` composite wrappers from the SHA-256-pinned Verilog, plus the `D-MB-CDN` async-vs-vendor-sync separation (`d_mb_cdn_async_vs_vendor_sync_bytes`). |
| [`WholeAttest.lean`](../../../../../../tier1/Bao1xNetlist/WholeAttest.lean) | `Bao1xNetlist` | Auditor-facing specification (238 lines, no wire-format plumbing): `Baochip1xWholeShardPlan`, `CellLibAuditBundle`, `Baochip1xTcbRoot`, `mkSiliconArtifactRoot`, `Baochip1xSiliconCert`, `Baochip1xZeroGapSiliconCert`, `baochip1xZeroGapSiliconCert_of_posts`. |
| [`ZeroGapBridge.lean`](../../../../../../tier1/Bao1xNetlist/ZeroGapBridge.lean) | `Bao1xNetlist` | `MetaM` certificate builders `declareLiveWholeChipCert{,NativeLayer4}` over `Layer4Core`. |
| [`ZeroGapBridge.lean`](../../../../../../tier1/Bao1xNetlist/ZeroGapBridge.lean) | `Bao1xNetlist` | `LiveZeroGapBundle` / `declareLiveWholeChipCertZeroGap` wiring `ZeroGapCore` + `Baochip1xTcbRoot` into `Live.baochip1x_silicon_verified` / `Live.silicon_correctness`. |
| [`Layer4ComposeTest.lean`](../../../../../../tier1/Bao1xNetlist/Layer4ComposeTest.lean) | `Bao1xNetlist` | Live `NativeShardCover` + `NativeMulCut` composition into `layer4_e2e_miter_equiv` (`<= std3` + `5` `_native_obs`) plus non-vacuity tests (`physicalRawStep_not_singleStepEquiv`, `nonvacuity_siliconCert`, `nonvacuity_transfer_hyperproperty`). |
| [`SyntheticCec.lean`](../../../../../../tier1/Bao1xNetlist/SyntheticCec.lean) | `Bao1xSyntheticCec` (opt-in, `--with-oracle`) | Self-contained `cecFdProc` theorems (`Tier1.Host.CecFdX64`): 3-shard `qDualPipe` `TraceEquiv`, `qFdreCosim` plus a non-equivalent mutant (return code 10), and `AddrMap` / `Lsu` cones. |
| [`LiveWholeChip.lean`](../../../../../../tier1/Bao1xNetlist/LiveWholeChip.lean) | `Bao1xLiveWholeChip` (opt-in, needs netlist) | Runs the `8` verified x86-64 JIT images on the real netlist (SHA-256, `VSP1`, `ELAG`/`EMAP`, `MWW1`, `48` trim witnesses + mask cover over `13,867` outputs, `MulStage1` cut + `MCL1`, `48` CEC shards + `6` mutants, `4` ARiSCA lanes) and the kernel `Live.bijective_rmap_11548`, declaring `Live.baochip1x_silicon_verified`, `Live.silicon_correctness`, and `Live.atpg_two_trace_noninterference` (audited `<= std3` + `112` `_native_obs`). |

## Build & audit (from repository root)

```bash
# Tier-0: built with the default LeanQbe library (LeanQbe.lean -> LeanQbe.T.Examples.Hub);
# 53 Tier-0 netlist/miter headlines (46 Bao1x.Netlist/SiliconMiterBao1x + 7 Cec.Netlist)
# are pinned <= std3 in scripts/headlines.d/bao1x.txt (339 total).
lake build LeanQbe

# Tier-1: builds Bao1xNetlistCore; on x64 also Bao1xNetlist plus
# audit_axioms --allow-attest-obs on scripts/headlines.d/tier1/bao1x.txt.
bash scripts/tier1_check.sh --suite bao1x

# Opt-in (x64): adds Bao1xSyntheticCec (scripts/headlines.d/tier1/bao1x_oracle_x64.txt) and,
# when $BAOCHIP_NETLIST_DIR/vex-redacted-clean.v exists (default /tmp/bao1x_netlist),
# Bao1xLiveWholeChip.
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  bash LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist bash scripts/tier1_check.sh --suite bao1x --with-oracle
```

## History

- ed21ffeca (JIT-CONSOL-5): split the old netlist package into Tier-0 and `tier1/Bao1xNetlist`;
  6d74bb1e2 (JIT-CONSOL-7) hoisted the pure `<= std3` cores (`CecCore`, `AriscaBridge`,
  `Layer4Core`) into Tier-0.
- 990b39524: zero-gap bridge (`ZeroGapCore`, `ZeroGapBridge`, `LiveWholeChip`); a9c755e42 linked
  the netlist SHA-256 into `Baochip1xZeroGapCert` (commit message: 4/4 `ZeroGapCore` `<= std3`,
  19/19 bao1x).
- f9f1222dc (Bao1x PR 3b): `QuartzWordCerts*` updated after the `q*`-prefixed combinational
  wrappers became plain `QFns` (commit message: 6940/6940 Tier-1 bao1x jobs, 0/17 firewall).

- `292ee50ab` (Wave 3 W3-3): pruned unused flat-v1 `check_word_aig` from `WordAigNative`
  (`-7,323` net LOC, `-38.59 MiB` `.private`); [`NativeWordAig`](../../../../Amd64/Examples/NativeWordAig.lean)
  is now a **`24`-function** modular image exporting `check_mod_word_miter` only.
- `52d0cc7b2` (Wave 3 W3-2a): decoupled chip-agnostic `Cec/Netlist/SiliconMiterBridge` and hoisted
  shared `Cec/Netlist/AigToBvp1` out of `Bao1x/Netlist/` into `SiliconMiterBao1x` + `AriscaBridge`
  (`1,671 -> 184` LOC), bringing `Netlist/` to `14` `.lean` modules (`18` tracked files).

## Related

- [`../Verify/KrakenRefines/README.md`](../Verify/KrakenRefines/README.md): Milestone 3 lifts
  `Baochip1xSiliconCorrectness` to `Kraken.RISCV` refinement (+ `CT-2` `Bao1xCtRefinesKraken`), and
  Milestone 4 ([`../Verify/EndToEnd/Bao1xEndToEnd.lean`](../Verify/EndToEnd/Bao1xEndToEnd.lean),
  `9` exported `<= std3` theorems) + `CT-3`
  ([`../Verify/EndToEnd/Bao1xCtEndToEnd.lean`](../Verify/EndToEnd/Bao1xCtEndToEnd.lean), `6`
  exported `<= std3` TCB-free constant-time theorems) consume it for compiled RV32IM silicon
  execution.
- [`scripts/headlines.d/tier1/README.md`](../../../../../../scripts/headlines.d/tier1/README.md):
  Tier-1 headline manifests.
