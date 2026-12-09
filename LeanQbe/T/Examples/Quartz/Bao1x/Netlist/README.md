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
| [`WrapperAudit.lean`](WrapperAudit.lean) | Yes | No | In-kernel parsing & `RawNetlistReactiveRound` truth-table verification of all `12/12` composite wrappers directly from SHA-256-pinned `Cells/tsmc_seq_wrappers.v`, plus `D-MB-CDN` async-vs-vendor-sync separation (`Cells/tsmc_seq_wrappers_vendor_sync.v`) (`<= std3` + `2` SHA-256 `_native_obs`). |
| [`JitCecCore.lean`](JitCecCore.lean) | Yes | No | Arch-free `<= std3` `SizedBytes` `FDP1` pack lemmas, per-shard `MiterEquiv` lifting (`miterEquiv_of_chunkCecFdPost`, `attestedCombShardPack_of_cecFdPost`), `ShardCover.MiterEquiv.of_trim_cover`, `StepMiter.shard_equiv_of_chunks` & `shard_equiv_of_eval_agree` → `SingleStepEquiv` → `TraceEquiv` bridges, and `jit_cecfd_*` tactics. |
| [`AriscaMulBridge.lean`](AriscaMulBridge.lean) | Yes | No | Arch-free `<= std3` DAG-shared AIG-pair → `BVP1` encoder (`encodeAigPairToBvp1`) + soundness bridge `aigPair_evalComb_eq_of_ariscaWasmPost`, `0`-axiom `mulStage1_uncond_equiv_of_lanes_and_shell`, and `jit_arisca_aig_pair(s)` tactics over `shippedAriscaProc`. |
| [`SyntheticCec.lean`](SyntheticCec.lean) | Yes | No | Self-contained **zero-gap** JIT-attested Netlist-to-Quartz CI theorems (`<= std3` + `_native_obs` only): 3-shard sequential `qDualPipe`, Bao1x `qFdreCosim` (+ `rc = 10#64` mutant), and Bao1x `AddrMap` / `Lsu` cones. |
| [`Layer4ComposeTest.lean`](Layer4ComposeTest.lean) | Yes | No | Self-contained live x86-64 end-to-end Layer-4 composition test executing `NativeShardCover` (`trimWitnessProc` + `maskCoverProc`) and `NativeMulCut` (`aigCutSubstCheckProc`), stitched in-kernel into `layer4_e2e_miter_equiv` (`imgs == 2`, `<= std3` + `5` `_native_obs`), PLUS concrete `<= std3` non-vacuity regression proving `¬ SingleStepEquiv` for DFT-tied circuits while concretely inhabiting `FrontEndLowering` (`SiliconStepEquiv`), `Baochip1xSiliconCert`, and `transfer_hyperproperty`. |
| [`WholeChipAlign.lean`](WholeChipAlign.lean) | Yes | No | Compact untrusted declarative alignment glue: top harness (`buildCramAxiTopHarness`), `16` PO shard groups, table-driven `11,548`-FF `RMap` (`buildFull11548RMap`), PI/PO alignment, `31` non-Mul1 FF shards, unconditional `132`-FF `MulStage1` cut, and `6` cross-subsystem negative-control mutants. |
| [`WholeAttest.lean`](WholeAttest.lean) | Yes | No | Crisp, zero-plumbing (`~200` LOC, `0` `MetaM`/`LeanQbeAttest`/`NativeObs`) auditor-facing specification: `Baochip1xWholeShardPlan`, `CellLibAuditBundle` (`13` theorems), `Baochip1xTcbRoot` (wiring `WrapperAudit.CompositeWrappersRawReactiveVerified`), non-vacuous `FrontEndLowering` (`SiliconStepEquiv` guarded by `SiliconFunctionalPins` + `2,319`-bit `projSiliconOut`), `mkSiliconArtifactRoot` (wiring live SHA-256 proofs), and **`Baochip1xSiliconCert`** (`= Baochip1xSiliconCorrectness Baochip1xTcbRoot`, `<= std3`). |
| [`Layer4Bridge.lean`](Layer4Bridge.lean) | Yes | No | Internal Layer-4 witness stitching & `MetaM` builders factored out of `WholeAttest.lean`: `CecFdShardCover`, `MulStage1Decomposition`, `Baochip1xWholeWitness`, symbolic `SizedBytes` `sbConcat` header-split lemmas, `NativeLayer4Lowering`, `baochip1x_silicon_correctness_native_layer4(_live)` (`<= std3`), and `declareLiveWholeChipCert*` (declaring `Live.baochip1x_silicon_verified` + alias `Live.silicon_correctness`). |
| [`LiveWholeChip.lean`](LiveWholeChip.lean) | Opt-in | Yes (`BAOCHIP_NETLIST_DIR`) | Live-silicon zero-CLI whole-chip Layer-4 theorem builder across `6` verified x86-64 JIT images: `sha256HashProc` (`vex-redacted-clean.v` & `Cells/tsmc_seq_wrappers.v`), kernel `Live.bijective_rmap_11548` (`<= std3`), `elabAigCheckProc` (`Live.elab_aig_11548_verified`), `48` `trimWitnessProc` + `1` `maskCoverProc` (`13,867` outputs), `2` `aigCutSubstCheckProc`, `48` `cecProc` shards (sharing exact `CEC2` buffers) + `6` mutants, and `4` `shippedAriscaProc` lanes → `LiveWholeChip.Live.baochip1x_silicon_verified` / `Live.silicon_correctness` (`Baochip1xSiliconCorrectness Baochip1xTcbRoot`, `<= std3` + `108` `_native_obs`). |

## Building & Auditing

```bash
# 1. Self-contained CI build (zero external netlist required; includes live x86-64 Sha256Attest)
./check.sh

# 2. Fetch / verify taped-out netlist (pinned SHA-256) and build the live whole-chip theorem
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  ./fetch_netlist.sh /tmp/bao1x_netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist ./check.sh
```
