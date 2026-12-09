# `LeanQbe/T/Examples/Quartz/Bao1x/Netlist`: Baochip-1x Silicon TCB & JIT-Attested Verification Sub-Package

Standalone nested Lake sub-package (exempted from root `LeanQbe`'s hub/std3-only re-exports so it
can `require leanqbe_attest` while keeping core `LeanQbe/` strictly free of `LeanQbeAttest` imports)
consolidating the TSMC 22ULP cell-library TCB, verified native-JIT SHA-256 artifact attestation,
kernel-checked `BijectiveRMap 11548`, JIT-CEC netlist equivalence proofs, and chip-specific
alignment glue for Baochip-1x (`vex-redacted-clean.v`, `11,548` physical FFs + `2,319` connected
POs) with **zero external CLI binaries**.

## Modules

| Module | Default CI Target? | External Netlist Needed? | Description |
| :--- | :---: | :---: | :--- |
| [`StdCells51.lean`](StdCells51.lean) & [`StdCellsSeq.lean`](StdCellsSeq.lean) | Yes | No | Auditable TSMC 22ULP cell library (`87` combinational + `24` seq/ICG/latch primitives + `3` SRAM blackboxes = `114` `tsmcLib` entries), paired with `12` composite Verilog wrappers in `Cells/tsmc_seq_wrappers*.v`. |
| [`CellLibAudit.lean`](CellLibAudit.lean) | Yes | No | `<= std3` TCB root: `6` pinned SHA-256 digests, `TopLevelAssumptions`, `4` `AuditCaveats`, `13` kernel-checked cell-inventory & truth-table proofs (`#guard_msgs <= std3`). |
| [`Sha256Attest.lean`](Sha256Attest.lean) | Yes | No | Verified native x86-64 `sha256HashProc` (`NativeHmacHkdf.hmacHkdfReal`) live SHA-256 attestation over all `3` in-repo TCB artifacts (`Cells/tsmc_seq_wrappers*.v`, `StdCells51.lean`) + reusable fail-closed `attestSha256File`. |
| [`JitCecCore.lean`](JitCecCore.lean) | Yes | No | Arch-free `<= std3` `SizedBytes` `FDP1` pack lemmas, per-shard `MiterEquiv` lifting (`miterEquiv_of_chunkCecFdPost`, `attestedCombShardPack_of_cecFdPost`), `ShardCover.MiterEquiv.of_trim_cover`, `StepMiter.shard_equiv_of_chunks` & `shard_equiv_of_eval_agree` → `SingleStepEquiv` → `TraceEquiv` bridges, and `jit_cecfd_*` tactics. |
| [`AriscaMulBridge.lean`](AriscaMulBridge.lean) | Yes | No | Arch-free `<= std3` DAG-shared AIG-pair → `BVP1` encoder (`encodeAigPairToBvp1`) + soundness bridge `aigPair_evalComb_eq_of_ariscaWasmPost`, `0`-axiom `mulStage1_uncond_equiv_of_lanes_and_shell`, and `jit_arisca_aig_pair(s)` tactics over `shippedAriscaProc`. |
| [`SyntheticCec.lean`](SyntheticCec.lean) | Yes | No | Self-contained **zero-gap** JIT-attested Netlist-to-Quartz CI theorems (`<= std3` + `_native_obs` only): 3-shard sequential `qDualPipe`, Bao1x `qFdreCosim` (+ `rc = 10#64` mutant), and Bao1x `AddrMap` / `Lsu` cones. |
| [`WholeChipAlign.lean`](WholeChipAlign.lean) | Yes | No | Compact untrusted declarative alignment glue: top harness (`buildCramAxiTopHarness`), `16` PO shard groups, table-driven `11,548`-FF `RMap` (`buildFull11548RMap`), PI/PO alignment, `31` non-Mul1 FF shards, unconditional `132`-FF `MulStage1` cut, and `6` cross-subsystem negative-control mutants. |
| [`WholeAttest.lean`](WholeAttest.lean) | Yes | No | Arch-free `<= std3` top-level theorem `baochip1x_silicon_correctness` → `Baochip1xSiliconCert`, parameterized by a crisp 3-field `Baochip1xWholeWitness` (`FrontEndLowering`, `CecFdShardCover`, `MulStage1Decomposition`) and an explicit kernel-checked `BijectiveRMap 11548`, bundling `CellLibAudit`, `TraceEquiv`, `functionalTraceEquiv`, `1,248`-FF ATPG erasure, `412`-FF Debug decoupling, and concrete `wholeChipNetlistRefinesRv32`. |
| [`LiveWholeChip.lean`](LiveWholeChip.lean) | Opt-in | Yes (`BAOCHIP_NETLIST_DIR`) | Live-silicon zero-CLI whole-chip theorem builder: verifies pinned SHA-256 digests of `vex-redacted-clean.v` and `Cells/tsmc_seq_wrappers.v` via verified x86-64 `sha256HashProc`, proves `Live.bijective_rmap_11548` directly in Lean's kernel (`PackedPerm16k.bijectiveRMap_of_checkedPerm`, `<= std3`, `0` `_native_obs`), dispatches `48` `cecFdProc` shards + `6` mutants (`CecFdHost`) and `4` `16×16` `MulStage1` lanes (`shippedAriscaRealX64`), and declares `LiveWholeChip.Live.silicon_correctness` (`<= std3` + `_native_obs` only). |

## Building & Auditing

```bash
# 1. Self-contained CI build (zero external netlist required; includes live x86-64 Sha256Attest)
./check.sh

# 2. Fetch / verify taped-out netlist (pinned SHA-256) and build the live whole-chip theorem
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  ./fetch_netlist.sh /tmp/bao1x_netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist ./check.sh
```
