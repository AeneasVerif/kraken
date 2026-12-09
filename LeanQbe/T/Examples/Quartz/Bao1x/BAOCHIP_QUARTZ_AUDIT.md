# Baochip-1x (`cram_axi`) Quartz Silicon-Equivalence & RV32 Refinement Audit Guide

This document is the self-contained auditor guide for the **Baochip-1x (`cram_axi` + `VexRiscvAxi4`) formal silicon-equivalence and concrete `11,548`-FF RV32 ISA refinement stack** under `LeanQbe/T/Examples/Quartz/Bao1x/`.

Everything culminates in **one comprehensive, zero-external-CLI top-level theorem**:

- **`WholeAttest.baochip1x_silicon_correctness`** (`<= std3`, arch-free, zero netlist needed), instantiated live against taped-out `vex-redacted-clean.v` as:
- **`LiveWholeChip.Live.silicon_correctness`** (`∀ w, Baochip1xSiliconCert w.lowering.netStep Live.rmap w.lowering.invBit`, strictly `<= std3` + narrow `_native_obs` execution-observation axioms only — zero custom axioms, zero external CLI binaries, zero manual JSON ledgers).

`Bao1x/` is consolidated into **strictly three directories** (`Arch/`, `Verify/`, `Netlist/`). All core Lean modules (`Arch/`, `Verify/`) and the default CI targets of `Netlist/` (`StdCells51`, `StdCellsSeq`, `CellLibAudit`, `Sha256Attest`, `JitCecCore`, `AriscaMulBridge`, `SyntheticCec`, `WholeChipAlign`, `WholeAttest`) compile with **zero compile-time dependency** on `vex-redacted-clean.v`. Building the opt-in live whole-chip theorem (`LiveWholeChip`) reads `vex-redacted-clean.v` via `BAOCHIP_NETLIST_DIR` (fallback `/tmp/bao1x_netlist`, fetched with `Netlist/fetch_netlist.sh`), verifies both pinned SHA-256 digests live via LeanQbe's verified x86-64 `sha256HashProc` (`Sha256Attest.attestSha256File`), and proves `Live.bijective_rmap_11548` directly in Lean's kernel (`<= std3`, `0` `_native_obs`).

---

## 1. Executive Summary

| Metric | Verified Result | Ground-Truth Module / Theorem |
| :--- | :--- | :--- |
| **Top-Level Silicon + ISA Certificate** | **`Baochip1xSiliconCert`** (`11,548` FF + `2,319` POs + `TraceEquiv` + concrete `Rv32Trace`) | `Netlist/WholeAttest.lean` (`baochip1x_silicon_correctness`) & `Netlist/LiveWholeChip.lean` (`Live.silicon_correctness`) |
| **Whole-Chip Functional Flip-Flops** | **`11,548 / 11,548` FF (`100.0%`)** (`hasNoPadding = true`) | `Arch/Baochip1x.lean` (`baochip1x_exact_11548_flops`) |
| **Zero-CLI Whole-Chip JIT Shards** | **`52 / 52` positive `rc=20`** (`48` `cecFdProc` + `4` `shippedAriscaProc`) + **`6 / 6` mutants `rc=10`** | `Netlist/WholeAttest.lean` (`canonicalWholeShardPlan_valid`), `Netlist/LiveWholeChip.lean` |
| **Unconditional `MulStage1` Equivalence** | **`132 / 132` FF** (`4× 16×16` lanes + cut shell composed with **`0` axioms**) | `Netlist/AriscaMulBridge.lean` (`mulStage1_uncond_equiv_of_lanes_and_shell`) |
| **Kernel-Checked Bijective `RMap`** | **`Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap`** (`<= std3`, `0` `_native_obs`!) | `Cec/Netlist/RMapBijectivity.lean` (`PackedPerm16k.bijectiveRMap_of_checkedPerm`) |
| **Verified x86-64 SHA-256 Attestation** | `Sha256Attest` (`3` in-repo TCB files) + `Live.{vexRedactedClean,tsmcSeqWrappers}_sha256_verified` | `Netlist/Sha256Attest.lean` (`sha256HashProc` / `NativeHmacHkdf.hmacHkdfReal`) |
| **Concrete `11,548`-FF RV32 ISA Refinement** | Zero-hypothesis Netlist → `qBaochip1xSiliconWrap` → `Rv32Trace` | `Verify/Invariants/Baochip1xRefinesRv32.lean` (`baochip1x_netlistTrace_refines_rv32_of_dispatch`) |
| **Auditable Silicon TCB Surface** | **`~1,000` LOC Lean** + `203` LOC Verilog (`6` pinned SHA-256 digests, `13` truth-table proofs) | `Netlist/{StdCells51,StdCellsSeq,CellLibAudit}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v` |
| **Axiom Hygiene** | `Arch/`/`Verify/`/`CellLibAudit`/`WholeAttest`/`Live.bijective_rmap_11548`: **`<= std3`**; `Sha256Attest`/`LiveWholeChip`: **`<= std3` + `_native_obs` only** | `#guard_msgs`, `audit_axioms`, `JitCecCore.auditStd3PlusNativeObs` |

---

## 2. Three-File Auditor Reading Guide

An independent auditor does **not** need to read `30,000+` lines of RTL or proof scripts to check what is proved and what is trusted. Inspect **three files in order**:

1. **`Netlist/CellLibAudit.lean` (`<= std3`):**
   - Inspect the `6` pinned SHA-256 artifact digests (`vex-redacted-clean.v`, `Netlist/Cells/tsmc_seq_wrappers*.v`, `Netlist/StdCells51.lean`, `stdcells_rtl.v`, `mbdff.v`),
   - Inspect the `114` `tsmcLib` entries (`87` combinational + `24` sequential/ICG/latch primitives + `3` SRAM blackbox macros) + `12` composite Verilog wrappers (`Netlist/Cells/tsmc_seq_wrappers.v`), and their `13` kernel-checked truth-table & inventory theorems (all `#guard_msgs <= std3`).
2. **`Netlist/WholeAttest.lean` (`<= std3`):**
   - Read the exact statement of **`Baochip1xSiliconCert`**, the crisp **3-field `Baochip1xWholeWitness`** (`lowering : FrontEndLowering`, `shardCover : CecFdShardCover`, `mulStage1 : MulStage1Decomposition`), and **`baochip1x_silicon_correctness`** (taking an explicit kernel-checked `BijectiveRMap 11548 rmap`), which bundles all `10` end-to-end guarantees in one theorem:
     1. `cellLibAudit`: all `13` `CellLibAudit` TCB theorems,
     2. `assumptionsValid`: `18` cut SRAMs (`allowBlackboxOracle = false`), `5` clock domains, `3` CTS ties, `2` tied-low CTS pins, `test_se = 0`, `4` confirmed `AuditCaveats`,
     3. `shardPlanValid`: `48` `cecFdProc` + `4` `shippedAriscaProc` = `52` positive shards covering `11,548` FFs and `2,319` connected POs,
     4. `stateSchemaNoPadding`: `Baochip1xState.size = 11548`, `hasNoPadding = true`, `4,625 + 1,120 + 5,803 = 11,548`,
     5. `bijectiveRMap`: `Nonempty (BijectiveRMap 11548 rmap)` (discharged in-kernel via `PackedPerm16k.bijectiveRMap_of_checkedPerm`, zero witness!),
     6. `singleStepEquiv`: `SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit` stitched in-kernel via `mulStage1_uncond_equiv_of_lanes_and_shell` + `StepMiter.shard_equiv_of_eval_agree`,
     7. `siliconWrapTraceEquiv`: multi-cycle `TraceEquiv` across all `5` clock domains from **every** arbitrary power-on state `a0 : BitVec 11548` (including `.undef`),
     8. `functionalTraceEquiv`: functional-mode transfer (`testSe = 0#1 ∧ ClockTicks5.allActive`) to clean `qBaochip1x`,
     9. `atpgObsErasure` & `debugDecoupling`: `1,248`-FF SRAM ATPG erasure + `412`-FF `DebugAclk` decoupling,
     10. `wholeChipNetlistRefinesRv32`: concrete, zero-hypothesis `11,548`-FF taped-out Netlist → `qBaochip1xSiliconWrap` → `Rv32Trace` ISA refinement (`Baochip1xRefinesRv32.baochip1x_netlistTrace_refines_rv32_of_dispatch`), plus generic `rv32RefinementHook`.
3. **`Netlist/LiveWholeChip.lean` (`<= std3` + `_native_obs`):**
   - Inspect `attest_baochip1x_whole_chip`: verified native x86-64 `sha256HashProc` attestation of `vex-redacted-clean.v` and `Cells/tsmc_seq_wrappers.v` (`Sha256Attest.attestSha256File`, fail-closed), kernel-checked `Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap` (`<= std3`, `0` `_native_obs`), concurrent `LeanQbe.Attest.runExecBatch` dispatch of `48` `cecFdProc` shards + `6` negative-control mutants (`CecFdHost`) and `4` `16×16` `MulStage1` lanes (`shippedAriscaRealX64`), declaration of **`LiveWholeChip.Live.silicon_correctness`**, and compile-time `auditStd3PlusNativeObs` + `#print axioms` audit (`3` verified JIT images, `2` sha256 + `52` pos + `6` mut `_native_obs` axioms, `0` custom axioms).

---

## 3. Explicit Trust Boundary Table

| Layer | Components | Trust Status | How Audited / Discharged |
| :--- | :--- | :--- | :--- |
| **1. Lean 4 Kernel** | `Arch/`, `Verify/`, `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,JitCecCore,AriscaMulBridge,WholeAttest}`, `Cec/Netlist/{SeqBridge,RMapBuilder,RMapBijectivity,SiliconAlign,ReactiveSemantics}` | **Trusted (standard Lean 4)** | `#guard_msgs`, `audit_axioms`, `scripts/headlines.d/bao1x.txt` enforce strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` unsafe). |
| **2. Verified x86-64 JIT Images** | `NativeHmacHkdf` (`sha256HashProc`), `CecFdHost` (`cecFdProc`), & `NativeAriscaWasm` (`shippedAriscaRealX64`) | **Machine-checked QBE→x86-64 proofs; narrow `_native_obs` runtime execution axiom** | Compiled & verified inside `LeanQbe`; `LeanQbe.Attest.runExec(Batch)` pins image digests and emits only narrow `_native_obs` axioms, audited by `auditStd3PlusNativeObs` (`imgs == 3`, `2` sha256 + `52` pos + `6` mut obs). |
| **3. TSMC Cell Library & Pinned Artifacts** | `Netlist/StdCells{51,Seq}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v`, `Netlist/CellLibAudit.lean` | **Auditable TCB (`~1,000` LOC Lean + `203` LOC Verilog)** | `6` pinned SHA-256 digests verified fail-closed via verified x86-64 `sha256HashProc` in `Sha256Attest` & `LiveWholeChip`; `13` kernel-checked truth-table & inventory proofs in `CellLibAudit.lean`. |
| **4. Front-End Lowering & COI-Cover Contract** | Crisp 3-field `WholeAttest.Baochip1xWholeWitness` (`FrontEndLowering`, `CecFdShardCover`, `MulStage1Decomposition`) | **Explicit, auditor-visible theorem hypothesis** | Surfaced verbatim on `Live.silicon_correctness` (note `BijectiveRMap 11548` is NOT assumed — proved in-kernel via `PackedPerm16k`); backed by `<= std3` `Cec/Netlist/{SeqBridge,ReactiveSemantics}.lean` and `Quartz/Backend/FastLower.lean`. |
| **5. Untrusted Alignment Glue** | `Netlist/WholeChipAlign.lean` (`11,548`-FF `RMap` rules, PI/PO alignment, `6` mutants, `MulStage1` lane cutter) | **Untrusted** | Checked fail-closed by kernel `Live.bijective_rmap_11548`, `0` uncovered connected POs (`2,319/2,319`), `52/52` `rc=20 EQUIVALENT` shards, and `6/6` cross-subsystem/PO mutants `rc=10 COUNTEREXAMPLE`. |

---

## 4. Minimal-TCB Artifacts, Boundary Assumptions & Silicon Caveats

### 4.1 Pinned SHA-256 Artifact Digests (`Netlist/CellLibAudit.lean`)

| Artifact | Location | SHA-256 Digest |
| :--- | :--- | :--- |
| `vex-redacted-clean.v` | External (`$BAOCHIP_NETLIST_DIR/vex-redacted-clean.v`, fetched via `Netlist/fetch_netlist.sh`) | `b04ba39c68267ed62adac10115cab848eff5302e3b9e0e75ba7295a0416c801b` |
| `tsmc_seq_wrappers.v` | `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Cells/tsmc_seq_wrappers.v` | `7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157` |
| `tsmc_seq_wrappers_vendor_sync.v` | `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Cells/tsmc_seq_wrappers_vendor_sync.v` | `3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f` |
| `StdCells51.lean` | `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/StdCells51.lean` | `4f045c0b248b0d25a97ffb84368dc636d9ff6020e1e67cc30670e644b733c163` |
| `stdcells_rtl.v` | External vendor reference (`stdcells_rtl.v`) | `652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531` |
| `mbdff.v` | External vendor reference (`mbdff.v`) | `a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff` |

### 4.2 Explicit Physical & Boundary Assumptions (`Netlist/CellLibAudit.lean` & `WholeAttest.lean`)

| Parameter | Value | Description |
| :--- | :--- | :--- |
| `cutSramMacroCount` | `18` | `4×` ICache banks (`512×64`), `4×` ICache tags (`128×22`), `4×` DCache tags (`128×22`), `4×` DCache data (`1024×32` 4-byte-masked), `2×` Mailbox (`1024×32` unmasked); their `1,248` `aclk↓` wrapper flops are verified in-netlist, while the underlying `rdram*` arrays are cut as explicit PI/PO boundaries. |
| `allowBlackboxOracle` | `false` | Zero unverified blackbox oracles anywhere in the elaboration or CEC pipeline. |
| `alwaysOnCtsNets` | `3` | `ZCTSNET_22`, `ZCTSNET_24`, `ZCTSNET_26` clock-tree synthesis always-on ties. |
| `tiedLowCtsPins` | `2` | `cts0`, `cts1` tied-low CTS pins. |
| `clockDomainCount` | `5` | Independent tick enables (`ClockTicks5`): `8,853 aclk↑` + `1,362 always_on↑` + `1,248 aclk↓` + `84 tck↑` + `1 tck↓` = `11,548` FF. |
| `functionalTestSeVal` | `0#1` | Functional mode (`test_se = 0`), disabling DFT scan shift. |
| **Reset-domain partition** | `10,335 + 1,210 + 3` | `10,335` sync/no-reset + `1,210` `D-MB-CDN` async-clear (`713` crossbar + `2×248` adapters + `1` `fdreCosim`) + `3` `SDFSNQOPPSBD` async-set (`wSelectNew` on M0/M1/M2), preserving all `38` sync-only crossbar arbiter flops. |
| **Zero-CLI Shard Plan** | `48 + 4 = 52` | `31` non-`MulStage1` FF shards (`11,416` FF) + `16` connected PO shards (`2,319` POs) + `1` unconditional `132`-FF `MulStage1` shell (`cecFdProc`) + `4` `16×16` `MulStage1` lanes (`shippedAriscaProc`), plus `6` negative-control wiring/PO mutants (`rc=10`). |

### 4.3 Explicit `AuditCaveats` (4 Confirmed Taped-Out Silicon Quirks)

Recorded verbatim in `Verify/AuditCaveats.lean` (`canonicalAuditCaveatList`) and re-exported in `Netlist/CellLibAudit.lean`:
1. **`NoAesMemStall`**: No MEM-stage stall while an AES op occupies MEM (`aes.romOut` has unconditional reload `.en(1'h1)`).
2. **`NoIoAtomics`**: No AMO or unreserved `LR.W` targeting IO-PMA addresses.
3. **`TlbSingleHitDiscipline`**: `SFENCE.VMA` required before overlapping page-size remaps; valid L0 leaf PTEs.
4. **`SiliconCsrSemantics`**: Silicon-exact `MPRV`/`SUM`/RO-CSR/PTE-A/D/`xtval`/`xtvec`/`mepc[0]`/`sepc[0]`/`MSIP`/`MTIP`/`sie`-`sip`/`LRSC`/`b_resp` behavior.

---

## 5. Consolidated Three-Directory Layout (`LeanQbe/T/Examples/Quartz/Bao1x/`)

### 5.1 Nested Silicon TCB & Zero-CLI Native-JIT Sub-Package (`Netlist/`, standalone `lakefile.lean`)

Exempted from root `LeanQbe`'s strict `<= std3`-only hub gate so it can invoke `LeanQbe.Attest.runExec(Batch)` while keeping core `LeanQbe/` completely free of `LeanQbeAttest`:

| Module / Asset (under `Bao1x/Netlist/`) | Default Target? | External Netlist? | Role |
| :--- | :---: | :---: | :--- |
| `Cells/tsmc_seq_wrappers*.v` (`203` LOC) & `fetch_netlist.sh` | — | — | `12` composite TSMC 22ULP wrappers + SHA-256 netlist fetcher |
| `StdCells51.lean` (`371`) & `StdCellsSeq.lean` (`322`) | Yes | No | `87` comb + `24` seq/ICG/latch + `3` SRAM blackboxes = `114` `tsmcLib` entries |
| `CellLibAudit.lean` (`~320`) | Yes | No | `<= std3` TCB root: `6` SHA-256 pins, `TopLevelAssumptions`, `4` caveats, `13` truth-table/inventory proofs (`#guard_msgs <= std3`) |
| `Sha256Attest.lean` (`~250`) | Yes | No | Live verified x86-64 `sha256HashProc` attestation of `Cells/tsmc_seq_wrappers*.v` & `StdCells51.lean` + fail-closed `attestSha256File` |
| `JitCecCore.lean` | Yes | No | `<= std3` `SizedBytes` `FDP1` packing, `MiterEquiv` / `ShardCover` / `StepMiter` → `TraceEquiv` bridges, `jit_cecfd_*` tactics, `auditStd3PlusNativeObs` |
| `AriscaMulBridge.lean` | Yes | No | `<= std3` DAG-shared AIG-pair → `BVP1` encoder (`encodeAigPairToBvp1`), `aigPair_evalComb_eq_of_ariscaWasmPost`, `0`-axiom `mulStage1_uncond_equiv_of_lanes_and_shell`, `jit_arisca_aig_pair(s)` tactics |
| `SyntheticCec.lean` | Yes | No | Zero-netlist end-to-end JIT-attested Netlist-to-Quartz CI suite (`qDualPipe`, `qFdreCosim` + mutant, `AddrMap`, `Lsu`) |
| `WholeChipAlign.lean` | Yes | No | Untrusted declarative `11,548`-FF `RMap` rules, PI/PO alignment, `6` cross-subsystem/PO mutants, and `MulStage1` lane/shell cutter |
| `WholeAttest.lean` | Yes | No | Arch-free `<= std3` top-level `Baochip1xSiliconCert`, 3-field `Baochip1xWholeWitness`, `baochip1x_silicon_correctness` (including concrete `wholeChipNetlistRefinesRv32`), and `declareLiveWholeChipCert` |
| `LiveWholeChip.lean` | Opt-in | Yes | Verified x86-64 `sha256HashProc` check + kernel `Live.bijective_rmap_11548` (`<= std3`) + concurrent `runExecBatch` (`48` `cecFdProc` + `4` `shippedAriscaProc` + `6` mutants) → **`LiveWholeChip.Live.silicon_correctness`** (`<= std3` + `_native_obs` only) |

*(Chip-agnostic netlist semantics, kernel `BijectiveRMap`, and alignment infrastructure live in `LeanQbe/T/Examples/Cec/Netlist/{ReactiveSemantics,SeqBridge,RMapBuilder,RMapBijectivity,SiliconAlign}.lean`.)*

### 5.2 Clean Modular Quartz RTL (`Arch/`, `36` files, `13,863` LOC, `<= std3`)

`Arch/` contains **zero mutants, stubs, or netlist parsers** — only executable PHOAS RTL, zero-padding schema proofs, `.Wf`, `stepFn_eq`, and domain-quiescence lemmas:

- **Top-Level & Shared (`3` files, `995` LOC):** `Prelude.lean` (`170`), `FastWf.lean` (`266`), `Baochip1x.lean` (`559`, **`11,548` FF** closed-loop 4-phase composition `qBaochip1x` & `qBaochip1xSiliconWrap`).
- **`VexRiscvAxi4` Core (`Arch/VexRiscv/`, `18` files, `7,719` LOC, `4,625` FF):** `Types` (`226`), `Decode` (`611`), `PipeArb` (`250`), `Fetch` (`352`, `120` FF), `StageRegs` (`333`, `508` FF), `RegFile` (`280`, `1,063` FF), `AluBranchShift` (`248`), `MulDiv` (`323`, `352` FF incl. `132`-FF `MulStage1`), `AesZkn` (`291`, `64` FF), `CsrTrap` (`975`, `709` FF), `Mmu` (`559`, `831` FF), `CacheCommon` (`254`), `ICache` (`347`, `114` FF), `Lsu` (`225`), `DataCache` (`505`, `264` FF), `DbusAxi` (`276`, `188` FF), `Debug` (`746`, `412` FF), `Core` (`895`, **`4,625` FF**).
- **`cram_axi` SoC (`Arch/Soc/`, `15` files, `5,149` LOC, `5,803` FF SoC + `1,120` FF Vex Cache SRAM Wrappers):** `AddrMap` (`160`), `AxiTypes` (`360`), `AxiFabric` (`928`, `1,250` FF), `SramWrappers` (`269`, `1,249` FF across `18` macros + `fdreCosim`), `CsrBus` (`414`, `21` FF), `Cdc` (`225`), `IrqMap` (`107`), `IrqArray` (`144`, `2,600` FF), `Mailbox` (`449`, `250` FF), `TicktimerSusres` (`361`, `926` FF), `Timers` (`253`, `265` FF), `CoreUser` (`211`, `219` FF), `SysCtrl` (`295`, `143` FF), `CsrSubsys` (`412`, `4,424` FF), `CramAxiSoc` (`584`, **`5,803` FF**).

### 5.3 Verification, Invariants & Concrete RV32 Refinement (`Verify/`, `28` files, `18,833` LOC, `<= std3`)

- **Core/Chip Invariants & Concrete RV32 Refinement (`Verify/Invariants/`, `10` files, `7,824` LOC):**
  - `Rv32IsaSpec.lean` (`483`): plain-Lean RV32IMAC+Zkn+Zicsr+Sv32 ISA spec.
  - `CoreInv.lean` (`340`), `CoreInvConcrete.lean` (`1,034`), `CoreInvPreservation.lean` (`1,898`): concrete 10-unit `CoreInvBundle` reset & preservation proofs.
  - `CoreRefinesStep.lean` (`1,212`), `CoreRefinesDispatch.lean` (`1,278`): 9-way single-step ISA refinement (`vexCore_refines_rv32_dispatch`).
  - **`Baochip1xRefinesRv32.lean` (`569`)**: lifts `vexCore_refines_rv32_dispatch` across the `16` cache SRAM wrappers (`qStepVexCacheSrams_projCmds_transparent`) to the full `11,548`-FF `qBaochip1xSiliconWrap` (`baochip1x_refines_rv32_dispatch` & `baochip1x_netlistTrace_refines_rv32_of_dispatch`).
  - `CoreBridge.lean` (`346`), `SocBridge.lean` (`419`), `Baochip1xAudit.lean` (`250`): debug decoupling (`412` FF), SoC async-reset (`1,210 + 3`), whole-chip `TraceEquiv` & `1,248`-FF ATPG erasure.
- **Component & Datasheet Specs (`Verify/Specs/` + shared, `18` files, `11,009` LOC):** `AuditCaveats`, `QuartzSimp`, `SramModel`, `RtlBridgeSpecs`, `Rv32DecodeRef`, `DecodeSpecs`, `Rv32DatapathRef`, `DatapathIsaSpecs`, `CoreStageSpecs`, `CoreUnitsSpecs`, `PipeArbFetchRegSpecs`, `CsrMmuSpecs`, `CacheSpecs`, `DebugSpecs`, `AxiFabricSpecs`, `SocDatasheetSpecs`, `SocLiveDatasheetSpecs`, `SocUnitsSpecs`.

---

## 6. One-Command Reproduction & Axiom Audit

### 6.1 Build & Audit the Netlist-Free Core Proof Stack (`<= std3`)

From the `LeanQbe` repository root:

```bash
# 1. Build whole-chip architecture, TraceEquiv audit, and concrete 11,548-FF RV32 refinement (<= std3)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake build LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit \
             LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32

# 2. Verify all curated Bao1x headlines are strictly <= std3 (0 sorry, 0 unsafe)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt

# 3. Run the self-contained zero-netlist CI targets (StdCells51/Seq, CellLibAudit, live x86-64
#    Sha256Attest, JitCecCore, AriscaMulBridge, SyntheticCec, WholeChipAlign, WholeAttest)
(cd LeanQbe/T/Examples/Quartz/Bao1x/Netlist && ./check.sh)
```

### 6.2 Fetch Netlist & Build the Live Whole-Chip Theorem (`LiveWholeChip.Live.silicon_correctness`)

```bash
# 1. Fetch / copy vex-redacted-clean.v and verify its pinned SHA-256 digest
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist

# 2. Build all default CI targets + LiveWholeChip (verified x86-64 sha256HashProc, kernel
#    BijectiveRMap 11548, 48 cecFdProc + 4 shippedAriscaProc + 6 mutants, auditStd3PlusNativeObs)
cd LeanQbe/T/Examples/Quartz/Bao1x/Netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist ./check.sh
```

A successful build of `LiveWholeChip` guarantees:
1. Both `vex-redacted-clean.v` (`b04ba39c...`) and `Cells/tsmc_seq_wrappers.v` (`7c61b69a...`) matched their pinned `CellLibAudit` SHA-256 digests via verified x86-64 `sha256HashProc`,
2. `Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap` was checked directly in Lean's kernel (`<= std3`, `0` `_native_obs`) and `0` connected POs were uncovered (`2,319/2,319`),
3. All `52/52` positive whole-chip shards returned `rc = 20#64` (`EQUIVALENT`) and all `6/6` negative-control mutants returned `rc = 10#64` (`COUNTEREXAMPLE`) via verified in-process x86-64 JIT images (`imgs == 3`, zero external CLI binaries), and
4. `LiveWholeChip.Live.silicon_correctness` passed `auditStd3PlusNativeObs` with strictly `<= std3` + `_native_obs` axioms only (`0` custom axioms, `0` `sorry`, `0` unsafe).
