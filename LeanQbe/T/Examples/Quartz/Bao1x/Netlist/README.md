# `LeanQbe/T/Examples/Quartz/Bao1x/Netlist`: Baochip-1x JIT-Attested Netlist Verification Sub-Package

Standalone nested Lake sub-package (exempted from root `LeanQbe`'s hub/std3-only re-exports so it
can `require leanqbe_attest` while keeping core `LeanQbe/` strictly free of `LeanQbeAttest` imports)
consolidating all JIT-CEC netlist equivalence proofs and chip-specific alignment glue for
Baochip-1x (`vex-redacted-clean.v`, `11,548` physical FFs + `2,319` connected POs) with **zero
external CLI binaries**.

## Modules

| Module | Default CI Target? | External Netlist Needed? | Description |
| :--- | :---: | :---: | :--- |
| [`JitCecCore.lean`](JitCecCore.lean) | Yes | No | Arch-free `<= std3` `SizedBytes` `FDP1` pack lemmas, per-shard `MiterEquiv` lifting (`miterEquiv_of_chunkCecFdPost`, `attestedCombShardPack_of_cecFdPost`), `ShardCover.MiterEquiv.of_trim_cover`, `StepMiter.shard_equiv_of_chunks` & `shard_equiv_of_eval_agree` → `SingleStepEquiv` → `Quartz.Backend.TraceEquiv.TraceEquiv` bridges, and reusable `jit_cecfd_{comb,seq,shard,shards,trim_shards,nonequiv}` tactics over `runExec` / `runExecBatch`. |
| [`AriscaMulBridge.lean`](AriscaMulBridge.lean) | Yes | No | Arch-free `<= std3` DAG-shared AIG-pair → `BVP1` encoder (`encodeAigPairToBvp1`) + soundness bridge `aigPair_evalComb_eq_of_ariscaWasmPost`, unconditional `132`-FF `MulStage1` congruence theorems (`mulStage1_uncond_equiv_of_lanes_and_shell`), and `jit_arisca_aig_pair` / `jit_arisca_aig_pairs` tactics over `shippedAriscaProc`. |
| [`SyntheticCec.lean`](SyntheticCec.lean) | Yes | No | Self-contained **zero-gap** JIT-attested Netlist-to-Quartz theorems (`<= std3` + `_native_obs` only): 3-shard sequential `qDualPipe` (incremental, batch, and COI-trimmed `ShardCover`), Bao1x `qFdreCosim` (+ `rc = 10#64` mutant `MiterNonEquiv`), and Bao1x `AddrMap` / `Lsu` combinational cones vs minimized gate-level netlists. |
| [`WholeChipAlign.lean`](WholeChipAlign.lean) | Yes | No | Compact declarative Baochip-1x whole-chip alignment layer: top harness (`buildCramAxiTopHarness`), `16` PO shard groups (`cramAxiCanonicalPoShardGroups`), table-driven `11,548`-FF bijective `RMap` (`buildFull11548RMap`), PI/PO alignment (`buildFullPiAlignment`, `buildFullPoAlignment`, `remapImplAigerToGoldIo`), `31` non-Mul1 FF shards (`build31NonMul1FfShards`), unconditional `132`-FF `MulStage1` cut (`buildGoldMul1ShellAndLanes`, `buildImplMul1ShellAndLanes`), and `6` cross-subsystem negative-control mutants. |
| [`WholeAttest.lean`](WholeAttest.lean) | Yes | No | Arch-free `<= std3` top-level theorem `baochip1x_silicon_correctness` → `Baochip1xSiliconCert`, bundling all `13` `CellLibAudit` theorems (`6` pinned SHA-256 digests, `114` cells + `12` wrappers), `BijectiveRMap 11548`, `52`-shard whole-chip stitching (`48` `cecFdProc` + `4` `shippedAriscaProc`), multi-cycle `TraceEquiv` across all `5` clock domains, functional transfer to `qBaochip1x`, `1,248`-FF ATPG erasure, `412`-FF Debug decoupling, and concrete `11,548`-FF Netlist → `Rv32Trace` ISA refinement (`wholeChipNetlistRefinesRv32`). |
| [`LiveWholeChip.lean`](LiveWholeChip.lean) | Opt-in | Yes (`BAOCHIP_NETLIST_DIR`) | Live-silicon zero-CLI whole-chip theorem builder: verifies pinned SHA-256 digests of `vex-redacted-clean.v` and `tsmc_seq_wrappers.v` in pure Lean (fail-closed), elaborates all `11,548` FFs via `WholeChipAlign`, dispatches `48` `cecFdProc` shards + `6` mutants via `runExecBatch` (`CecFdHost`) and `4` `16×16` `MulStage1` lanes via `runExecBatch` (`shippedAriscaRealX64`), and declares `LiveWholeChip.Live.silicon_correctness` (`<= std3` + `_native_obs` only). |

## Building & Auditing

```bash
# 1. Self-contained CI build (zero external netlist required)
./check.sh

# 2. Fetch / verify taped-out netlist (pinned SHA-256) and build the live whole-chip theorem
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  ../Silicon/fetch_netlist.sh /tmp/bao1x_netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist ./check.sh
```
