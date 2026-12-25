# `tier1/Bao1xNetlist`: Main-Chip Baochip-1x Tier-1 Drivers and Live Silicon Equivalence

This directory (`9` `.lean` files, `5,674` LOC, built via [`../lakefile.toml`](../lakefile.toml))
holds the Tier-1 `MetaM` builders, tactics, and JIT-attested theorem modules for the Baochip-1x
main SoC (`cram_axi` + `VexRiscvAxi4`, `11,548` physical flip-flops, `2,319` connected functional
POs). Pure Tier-0 definitions and theorem cores live in
[`LeanQbe/T/Examples/Quartz/Bao1x/Netlist/`](../../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/README.md).

---

## Module and Lake Target Inventory (`9` Modules)

| Module | LOC | Lake Target (`tier1/lakefile.toml`) | CI Default | Trust Base | Role |
| :--- | ---: | :--- | :--- | :--- | :--- |
| [`JitCecCore.lean`](JitCecCore.lean) | `475` | `Bao1xNetlistCore`, `Bao1xNetlist` | Yes | `MetaM` / tactics | `runExecBatchCecFd`, `auditStd3PlusNativeObs`, and `jit_cecfd_*` tactics over Tier-0 `CecCore`. |
| [`AriscaMulBridge.lean`](AriscaMulBridge.lean) | `213` | `Bao1xNetlistCore`, `Bao1xNetlist` | Yes | `MetaM` / tactics | `runExecBatchArisca` and `jit_arisca_aig_pair(s)` tactics over Tier-0 `AriscaBridge`. |
| [`Sha256Attest.lean`](Sha256Attest.lean) | `244` | `Bao1xNetlist` | Yes (x64) | `<= std3` + `1` `_native_obs` per file | Verified x86-64 `sha256HashProc` (`NativeHmacHkdf`) attestation of `3` in-repo TCB files (`Cells/tsmc_seq_wrappers.v`, `Cells/tsmc_seq_wrappers_vendor_sync.v`, `StdCells51.lean`) plus reusable `attestSha256File`. |
| [`WrapperAudit.lean`](WrapperAudit.lean) | `1,248` | `Bao1xNetlist` | Yes (x64) | `<= std3` + `2` SHA-256 `_native_obs` | In-kernel structural-Verilog parsing and `RawNetlistReactiveRound` truth tables for all `12` composite wrappers in `Cells/tsmc_seq_wrappers.v`, plus byte-level `D-MB-CDN` separation (`d_mb_cdn_async_vs_vendor_sync_bytes`). |
| [`WholeAttest.lean`](WholeAttest.lean) | `237` | `Bao1xNetlist` | Yes (x64) | `<= std3` (pure spec; `mkSiliconArtifactRoot` imports `Sha256Attest` / `WrapperAudit`) | Auditor-facing specification (`Baochip1xWholeShardPlan`, `CellLibAuditBundle`, `Baochip1xTcbRoot`, `Baochip1xSiliconCert`, `Baochip1xZeroGapSiliconCert`, `baochip1xZeroGapSiliconCert_of_posts`). |
| [`ZeroGapBridge.lean`](ZeroGapBridge.lean) | `797` | `Bao1xNetlist` | Yes (x64) | `MetaM` builder | `LiveZeroGapBundle` and `declareLiveWholeChipCertZeroGap` wiring Tier-0 `ZeroGapCore` and `Baochip1xTcbRoot` into `LiveWholeChip`. |
| [`Layer4ComposeTest.lean`](Layer4ComposeTest.lean) | `660` | `Bao1xNetlist` | Yes (x64) | `<= std3` + `_native_obs` | Netlist-free live x86-64 composition test (`NativeShardCover` + `NativeMulCut` → `layer4_e2e_miter_equiv`) and non-vacuity checks (`physicalRawStep_not_singleStepEquiv`, `nonvacuity_siliconCert`, `nonvacuity_transfer_hyperproperty`, `nonvacuity_e2e_siliconCert`). |
| [`SyntheticCec.lean`](SyntheticCec.lean) | `758` | `Bao1xSyntheticCec` | Opt-in (`--with-oracle`) | `<= std3` + `_native_obs` (`Tier1.Host.CecFdX64`) | Netlist-free `cecFdProc` tests: 3-shard `qDualPipe` `TraceEquiv`, `qFdreCosim` + mutant (`rc = 10`), `AddrMap`, and `Lsu` cones. |
| [`LiveWholeChip.lean`](LiveWholeChip.lean) | `1,030` | `Bao1xLiveWholeChip` | Opt-in (needs `vex-labeled-redacted-clean.v`) | `<= std3` + `_native_obs` (`8` x86-64 images) | Executes all `8` verified x86-64 JIT images on [`vex-labeled-redacted-clean.v`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v) (`9,602,800` B, SHA-256 `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`) and declares `Live.baochip1x_silicon_verified`, `Live.silicon_correctness`, `Live.atpg_two_trace_noninterference`, `Live.silicon_runs_addMul32`, `Live.silicon_runs_sumArray32`, `Live.bijective_rmap_11548` (`<= std3`), and `6` mutant theorems (`rc = 10`). |

---

## Trust Boundary (`_native_obs` vs. `<= std3` vs. `IO`)

- **Pure `<= std3` declarations:** `WholeAttest.canonical_cellLibAuditBundle`,
  `WholeAttest.baochip1xSiliconCert_of_siliconStep`, `WholeAttest.baochip1xZeroGapSiliconCert_of_posts`,
  `Sha256Attest.sha256Digest_eq_of_runExecPost`, individual wrapper reactive proofs in `WrapperAudit`,
  and `LiveWholeChip.Live.bijective_rmap_11548` depend only on `[propext, Classical.choice, Quot.sound]`.
- **Pinned `_native_obs` execution axioms (`LeanQbe.Attest.runExec` / `runExecBatch`):**
  Live checks execute QBE-compiled, machine-checked x86-64 images in-process (no external CLI
  binaries or shared solver libraries) and emit narrow observation axioms pinned to image digests.
  In `LiveWholeChip.lean`, `auditStd3PlusNativeObs` checks that:
  - `imgs == 8` (or `imgs == 0 && fms == 8` under `LEANQBE_NATIVE_HOST=none`):
    `NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`, `NativeShardCover`,
    `NativeMulCut`, `Tier1.Host.CecX64`, and `Tier1.Host.AriscaWasmX64`.
  - `Live.baochip1x_silicon_verified` (and its alias and corollaries) depends only on `<= std3`
    plus `>= 110` pinned `_native_obs` axioms (`112` positive observations: `4` SHA-256, `1` `VSP1`,
    `1` `ELAG`, `1` `EMAP`, `1` `MWW1`, `48` `trimWitnessProc`, `1` `maskCoverProc`, `2`
    `aigCutSubstCheckProc`, `1` `mulCutLinkCheckProc`, `48` positive `cecProc`, `4`
    `shippedAriscaProc`), with `0` unpinned or custom axioms.
  - Each of the `6` negative-control mutants (`Live.mut1_*`..`Live.mut6_*`) uses `1` `_native_obs`
    confirming `rc = 10` (SAT).
- **Netlist elaborator and `VSP1` TCB:** `VSP1` (`VerilogSpanNative.ByteSpanNetlistSat`) verifies
  contiguous byte-span partitioning of `vex-labeled-redacted-clean.v` and `ELAG` structural/dead-net
  self-consistency; it does **not** parse Verilog cell semantics or prove that the extracted
  `ElabNetlist` matches the Verilog gate semantics of the raw bytes. Therefore, the Lean netlist
  elaborator (`Parser`, `Hier`, `ClockTrace`, `Elab`, `D-MB-CDN` async-clear override on
  `MB{2,4}SRLSDFCNQD`, `tieUndrivenModOutputs`, CTS clock aliasing, and `emitElabAigWitness` in
  `ElabAigNative/Emit`) remains in the TCB for `nlBs → w : ElabAigWire`.
- **Untrusted `MetaM` alignment and witness generators:** `WholeChipAlign`, `ModEmit`,
  `SiliconEmit`, and `NativeWitnessEmit` are untrusted; their emitted alignment/miter artifacts are
  checked by Lean's kernel (`Live.bijective_rmap_11548`, `BoundaryAlign`) or one of the `8` verified
  x86-64 images.

---

## Commands

### CI-Safe (No External Netlist Required)

```bash
# Build Bao1xNetlistCore; on x64 also Bao1xNetlist and audit scripts/headlines.d/tier1/bao1x.txt (20 theorems)
bash scripts/tier1_check.sh --suite bao1x

# Or build directly from tier1/
(cd tier1 && lake build --wfail Bao1xNetlistCore Bao1xNetlist)
```

### Opt-In Synthetic Oracle and Live Whole-Chip Build (x86-64)

```bash
# Download public vex-labeled-redacted-clean.v (9,602,800 bytes) and verify its pinned SHA-256
# (384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b)
bash LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist

# Build Bao1xLiveWholeChip directly from tier1/ (single command; no root pre-build needed)
(cd tier1 && BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist lake build --wfail Bao1xLiveWholeChip)

# Or run the full bao1x tier1 gate including live whole-chip verification
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist bash scripts/tier1_check.sh --suite bao1x --with-live-netlist
```

---

## Assumptions and Limitations

- **Architecture requirement for live native builds:** `Bao1xNetlist`, `Bao1xSyntheticCec`, and
  `Bao1xLiveWholeChip` target x86-64 verified JIT images (`Tier1.Host.X64`, `Tier1.Host.CecX64`,
  `Tier1.Host.CecFdX64`, `Tier1.Host.AriscaWasmX64`). Only `Bao1xNetlistCore` is built on arm64 by
  `scripts/tier1_check.sh --suite bao1x`.
- **Headline manifest coverage:** `Bao1xLiveWholeChip` is not included in CI manifests because
  `vex-labeled-redacted-clean.v` is external; its compile-time `auditStd3PlusNativeObs` block runs
  whenever `Bao1xLiveWholeChip` is built.
- **Inherited hardware and elaborator assumptions:** All `LiveWholeChip` theorems inherit the Lean
  netlist elaborator TCB (`nlBs → w`, since `VSP1` checks byte-span partitioning and `ELAG`
  consistency rather than Verilog cell semantics), the `114`-entry `tsmcLib` cell definitions
  (`StdCells51.lean`, `StdCellsSeq.lean`), `18` behavioral cut SRAMs (`ChipRams18`), `5`
  independent clock ticks (`ClockTicks5`), `SiliconFunctionalPins` ties, and the `4` silicon caveats
  in `Verify/AuditCaveats.lean`.

See [`LeanQbe/T/Examples/Quartz/Bao1x/Netlist/README.md`](../../LeanQbe/T/Examples/Quartz/Bao1x/Netlist/README.md)
and [`LeanQbe/T/Examples/Quartz/Bao1x/BAOCHIP_QUARTZ_AUDIT.md`](../../LeanQbe/T/Examples/Quartz/Bao1x/BAOCHIP_QUARTZ_AUDIT.md).
