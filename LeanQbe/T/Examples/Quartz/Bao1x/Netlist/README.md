# `LeanQbe/T/Examples/Quartz/Bao1x/Netlist` & `tier1/Bao1xNetlist`: Baochip-1x Silicon TCB & Tier-1 JIT-Attested Verification

Two-tier non-circular layout splitting pure `<= std3` Tier-0 modules (tracked in
`LeanQbe.T.Examples.Hub` with zero `LeanQbeAttest`/`LeanQbeNative` imports) from Tier-1
JIT-attested modules under [`tier1/Bao1xNetlist/`](../../../../../../tier1/Bao1xNetlist/)
(`tier1/lakefile.toml`, gated by `scripts/tier1_check.sh --suite bao1x` and firewall rule `[J1]`),
consolidating the TSMC 22ULP cell-library TCB, modular `W2AG` v1 word-level certificates, verified
native-JIT SHA-256 artifact attestation, kernel-checked `BijectiveRMap 11548`, JIT-CEC netlist
equivalence proofs, and chip-specific alignment glue for Baochip-1x (`vex-redacted-clean.v`,
`11,548` physical FFs + `2,319` connected POs) with **zero external CLI binaries**.

## Modules

| Module | Tier | Default CI Target? | External Netlist Needed? | Description |
| :--- | :---: | :---: | :---: | :--- |
| [`StdCells51.lean`](StdCells51.lean) & [`StdCellsSeq.lean`](StdCellsSeq.lean) | Tier-0 | Yes | No | Auditable TSMC 22ULP cell library (`87` combinational + `24` seq/ICG/latch primitives + `3` SRAM blackboxes = `114` `tsmcLib` entries), paired with `12` composite Verilog wrappers in `Cells/tsmc_seq_wrappers*.v`. |
| [`CellLibAudit.lean`](CellLibAudit.lean) | Tier-0 | Yes | No | `<= std3` TCB root: `6` pinned SHA-256 digests, `TopLevelAssumptions`, `4` `AuditCaveats`, `13` kernel-checked cell-inventory & truth-table proofs (`#guard_msgs <= std3`). |
| [`QuartzWordCerts.lean`](QuartzWordCerts.lean) (`Codec`, `Soc`, `VexComb`, `VexSeq`) | Tier-0 | Yes | No | Pure `<= std3` (`0` `_native_obs`) `62`-module, `98,160`-op modular `W2AG` v1 word-level package for all `11,548` flip-flops (`baochip1xModWordPkg_{wf,sound,calleesOk,root}`, `baochip1xQuartzPkgSb_{valid,parse}`). |
| [`WholeChipAlign.lean`](WholeChipAlign.lean) | Tier-0 | Yes | No | Compact untrusted declarative alignment glue: top harness (`buildCramAxiTopHarness`), `16` PO shard groups, table-driven `11,548`-FF `RMap` (`buildFull11548RMap`), PI/PO alignment, `31` non-Mul1 FF shards, unconditional `132`-FF `MulStage1` cut, and `6` cross-subsystem negative-control mutants. |
| [`CecCore.lean`](CecCore.lean) | Tier-0 | Yes | No | Pure `<= std3` (`0` `LeanQbeAttest`, `0` `MetaM`) `SizedBytes` `FDP1` pack lemmas, per-shard `MiterEquiv` lifting (`miterEquiv_of_chunkCecFdPost`, `attestedCombShardPack_of_cecFdPost`), and `ShardCover` / `StepMiter` -> `SingleStepEquiv` -> `TraceEquiv` bridges (`quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv`, `silicon_traceEquiv_of_attested_shards`). |
| [`AriscaBridge.lean`](AriscaBridge.lean) | Tier-0 | Yes | No | Pure `<= std3` (`0` `LeanQbeAttest`, `0` `MetaM`) DAG-shared AIG-pair -> `BVP1` encoder (`encodeAigPairToBvp1`), symbolic soundness bridge `aigPair_evalComb_eq_of_ariscaWasmPost`, and `0`-axiom `mulStage1_uncond_equiv_of_lanes_and_shell`. |
| [`Layer4Core.lean`](Layer4Core.lean) | Tier-0 | Yes | No | Pure `<= std3` (`0` `LeanQbeAttest`, `0` `MetaM`) `FrontEndLowering`, `NativeLayer4Lowering`, `SizedBytes` `sbConcat` header-split lemmas, Layer-4 postcondition lifters (`trimWitnessOk_of_runExecPost`, `maskCoverOk_of_runExecPost`, `mulCutPost_of_runExecPost`, `checkElabAigWire_of_runExecPost`, `miterEquiv_of_cecRunExecPost`), and whole-chip composition theorems (`baochip1x_silicon_correctness*`). |
| [`ZeroGapCore.lean`](ZeroGapCore.lean) | Tier-0 | Yes | No | Pure `<= std3` (`0` `LeanQbeAttest`, `0` `MetaM`) zero-gap silicon miter composition core: `Baochip1xZeroGapCert`, `O(1)` `SizedBytes` framing & `checkSbWords` slice lemmas (`mww*_of_slice`, `emap*_of_slice`), exact `2,647`-bit `canonicalBaochipPiLit_ok`, exact `2,319`-bit `projSiliconOut_getLsbD_eq_srcBit`, and master `baochip1x_zero_gap_live` (`0` `FrontEndLowering` hypotheses). |
| [`Sha256Attest.lean`](../../../../../../tier1/Bao1xNetlist/Sha256Attest.lean) | Tier-1 | Yes | No | Verified native x86-64 `sha256HashProc` (`Tier1.Host.X64` / `NativeHmacHkdf.hmacHkdfReal`) live SHA-256 attestation over all `3` in-repo TCB artifacts (`Cells/tsmc_seq_wrappers*.v`, `StdCells51.lean`) + reusable fail-closed `attestSha256File`. |
| [`WrapperAudit.lean`](../../../../../../tier1/Bao1xNetlist/WrapperAudit.lean) | Tier-1 | Yes | No | In-kernel parsing & `RawNetlistReactiveRound` truth-table verification of all `12/12` composite wrappers directly from SHA-256-pinned `Cells/tsmc_seq_wrappers.v`, plus `D-MB-CDN` async-vs-vendor-sync separation (`Cells/tsmc_seq_wrappers_vendor_sync.v`) (`<= std3` + `2` SHA-256 `_native_obs`). |
| [`JitCecCore.lean`](../../../../../../tier1/Bao1xNetlist/JitCecCore.lean) | Tier-1 | Yes | No | Thin `LeanQbe.Attest.runExec` / `runExecBatch` meta combinators (`runExecBatchCecFd`, `auditStd3PlusNativeObs`) and `jit_cecfd_*` tactics (`Tier1.PostKit`) re-exporting [`CecCore.lean`](CecCore.lean). |
| [`AriscaMulBridge.lean`](../../../../../../tier1/Bao1xNetlist/AriscaMulBridge.lean) | Tier-1 | Yes | No | Thin `LeanQbe.Attest.runExec` / `runExecBatch` meta combinators (`runExecBatchArisca`) and `jit_arisca_aig_pair(s)` tactics (`Tier1.PostKit`) re-exporting [`AriscaBridge.lean`](AriscaBridge.lean). |
| [`SyntheticCec.lean`](../../../../../../tier1/Bao1xNetlist/SyntheticCec.lean) | Tier-1 | Yes | No | Self-contained **zero-gap** JIT-attested Netlist-to-Quartz CI theorems (`Tier1.Host.CecFdX64`, `<= std3` + `_native_obs` only): 3-shard sequential `qDualPipe`, Bao1x `qFdreCosim` (+ `rc = 10#64` mutant), and Bao1x `AddrMap` / `Lsu` cones. |
| [`Layer4ComposeTest.lean`](../../../../../../tier1/Bao1xNetlist/Layer4ComposeTest.lean) | Tier-1 | Yes | No | Self-contained live x86-64 end-to-end Layer-4 composition test executing `NativeShardCover` (`trimWitnessProc` + `maskCoverProc`) and `NativeMulCut` (`aigCutSubstCheckProc`), stitched in-kernel into `layer4_e2e_miter_equiv` (`imgs == 2`, `<= std3` + `5` `_native_obs`), PLUS concrete `<= std3` non-vacuity regression proving `¬ SingleStepEquiv` for DFT-tied circuits while concretely inhabiting `FrontEndLowering` (`SiliconStepEquiv`), `Baochip1xSiliconCert`, and `transfer_hyperproperty`. |
| [`WholeAttest.lean`](../../../../../../tier1/Bao1xNetlist/WholeAttest.lean) | Tier-1 | Yes | No | Crisp, zero-plumbing (`~230` LOC, `0` `MetaM`/`LeanQbeAttest`/`NativeObs`) auditor-facing specification: `Baochip1xWholeShardPlan`, `CellLibAuditBundle` (`13` theorems), `Baochip1xTcbRoot` (wiring `WrapperAudit.CompositeWrappersRawReactiveVerified`), `mkSiliconArtifactRoot` (wiring live SHA-256 proofs), **`Baochip1xSiliconCert`**, and zero-gap **`Baochip1xZeroGapSiliconCert`** (`baochip1xZeroGapSiliconCert_of_posts`, `<= std3`). |
| [`Layer4Bridge.lean`](../../../../../../tier1/Bao1xNetlist/Layer4Bridge.lean) | Tier-1 | Yes | No | Thin Tier-1 `MetaM` Layer-4 certificate builders (`declareLiveWholeChipCert`, `declareLiveWholeChipCertNativeLayer4`) re-exporting [`Layer4Core.lean`](Layer4Core.lean). |
| [`ZeroGapBridge.lean`](../../../../../../tier1/Bao1xNetlist/ZeroGapBridge.lean) | Tier-1 | Yes | No | Thin Tier-1 `MetaM` zero-gap ground certificate builder (`LiveZeroGapBundle`, `declareLiveWholeChipCertZeroGap`) wiring [`ZeroGapCore.lean`](ZeroGapCore.lean) + `WholeAttest.Baochip1xTcbRoot` into closed zero-hypothesis `Live.baochip1x_silicon_verified` + `Live.silicon_correctness`. |
| [`LiveWholeChip.lean`](../../../../../../tier1/Bao1xNetlist/LiveWholeChip.lean) | Tier-1 | Opt-in (`Bao1xLiveWholeChip`) | Yes (`BAOCHIP_NETLIST_DIR`) | Zero-gap live-silicon whole-chip ground theorem builder across all `8` verified x86-64 JIT images (`Tier1.Host.{X64,CecX64,AriscaWasmX64}` + `NativeVerilogSpan`): `sha256HashProc` (`vex-redacted-clean.v` & `Cells/tsmc_seq_wrappers.v`), kernel `Live.bijective_rmap_11548` (`<= std3`), `verilogSpanCheckProc` (`VSP1`), `elabAigCheckProc` (`ELAG`) + `elabToMiterCheckProc` (`EMAP`), `modWordToMiterCheckProc` (`MWW1`), `48` `trimWitnessProc` + `1` `maskCoverProc` (`13,867` outputs), `2` `aigCutSubstCheckProc` + `1` `mulCutLinkCheckProc` (`MCL1`), `48` `cecProc` shards + `6` mutants, and `4` `shippedAriscaProc` lanes -> closed zero-hypothesis `Live.baochip1x_silicon_verified`, `Live.silicon_correctness`, and `Live.atpg_two_trace_noninterference` (`<= std3` + `112` `_native_obs`). |

## Building & Auditing (from repository root)

```bash
# 1. Self-contained Tier-1 CI build + `--allow-attest-obs` axiom audit (zero external netlist required)
bash scripts/tier1_check.sh --suite bao1x
# (or directly: cd tier1 && LEAN_NUM_THREADS=2 lake build --wfail Bao1xNetlist)

# 2. Fetch / verify taped-out netlist (pinned SHA-256) and build opt-in `Bao1xLiveWholeChip`
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist bash scripts/tier1_check.sh --suite bao1x
```
