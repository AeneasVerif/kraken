# Baochip-1x (`cram_axi`) Quartz Silicon-Equivalence & RV32 Refinement Audit Guide

This document is the self-contained auditor guide for the **Baochip-1x (`cram_axi` + `VexRiscvAxi4`) formal silicon-equivalence and concrete `11,548`-FF RV32 ISA refinement stack** under `LeanQbe/T/Examples/Quartz/Bao1x/`.

Everything culminates in **one comprehensive, zero-external-CLI top-level theorem**:

- **`WholeAttest.baochip1x_silicon_correctness`** (`<= std3`, arch-free, zero netlist needed), instantiated live against taped-out `vex-redacted-clean.v` as:
- **`LiveWholeChip.Live.silicon_correctness`** (`∀ w, Baochip1xSiliconCert w.netStep w.rmap w.invBit`, strictly `<= std3` + narrow `_native_obs` execution-observation axioms only — zero custom axioms, zero external CLI binaries, zero manual JSON ledgers).

All core Lean modules (`Arch/`, `Verify/`, `Silicon/`) and the default CI targets of `Netlist/` (`JitCecCore`, `AriscaMulBridge`, `SyntheticCec`, `WholeAttest`) compile with **zero compile-time dependency** on `vex-redacted-clean.v`. Building the opt-in live whole-chip theorem (`LiveWholeChip`) reads `vex-redacted-clean.v` via `BAOCHIP_NETLIST_DIR` (fallback `/tmp/bao1x_netlist`, fetched with `Silicon/fetch_netlist.sh`) and verifies both pinned SHA-256 digests in pure Lean (fail-closed) before dispatching any proof check.

---

## 1. Executive Summary

| Metric | Verified Result | Ground-Truth Module / Theorem |
| :--- | :--- | :--- |
| **Top-Level Silicon + ISA Certificate** | **`Baochip1xSiliconCert`** (`11,548` FF + `2,319` POs + `TraceEquiv` + concrete `Rv32Trace`) | `Netlist/WholeAttest.lean` (`baochip1x_silicon_correctness`) & `Netlist/LiveWholeChip.lean` (`Live.silicon_correctness`) |
| **Whole-Chip Functional Flip-Flops** | **`11,548 / 11,548` FF (`100.0%`)** (`hasNoPadding = true`) | `Arch/Baochip1x.lean` (`baochip1x_exact_11548_flops`) |
| **Zero-CLI Whole-Chip JIT Shards** | **`52 / 52` positive `rc=20`** (`48` `cecFdProc` + `4` `shippedAriscaProc`) + **`6 / 6` mutants `rc=10`** | `Silicon/AuditStatement.lean` (`canonicalWholeShardPlan_valid`), `Netlist/LiveWholeChip.lean` |
| **Unconditional `MulStage1` Equivalence** | **`132 / 132` FF** (`4× 16×16` lanes + cut shell composed with **`0` axioms**) | `Netlist/AriscaMulBridge.lean` (`mulStage1_uncond_equiv_of_lanes_and_shell`) |
| **Bijective State Mapping (`RMap`)** | **`checkBijectivePermRMap(11548) == true`** (zero dropped/aliased/duplicate flops) | `Cec/Netlist/RMapBuilder.lean`, `Netlist/WholeChipAlign.lean` |
| **Concrete `11,548`-FF RV32 ISA Refinement** | Zero-hypothesis Netlist → `qBaochip1xSiliconWrap` → `Rv32Trace` | `Verify/Invariants/Baochip1xRefinesRv32.lean` (`baochip1x_netlistTrace_refines_rv32_of_dispatch`) |
| **Auditable Silicon TCB Surface** | **`~1,100` LOC Lean** + `203` LOC Verilog (`6` pinned SHA-256 digests, `13` truth-table proofs) | `Silicon/{StdCells51,StdCellsSeq,CellLibAudit,AuditStatement}.lean`, `Silicon/Cells/tsmc_seq_wrappers*.v` |
| **Axiom Hygiene** | Core `Arch/`/`Verify/`/`Silicon/`/`WholeAttest`: **`<= std3`**; `LiveWholeChip`: **`<= std3` + `_native_obs` only** | `#guard_msgs`, `audit_axioms`, `JitCecCore.auditStd3PlusNativeObs` |

---

## 2. Three-File Auditor Reading Guide

An independent auditor does **not** need to read `30,000+` lines of RTL or proof scripts to check what is proved and what is trusted. Inspect **three files in order**:

1. **`Silicon/CellLibAudit.lean` (`~250` LOC, `<= std3`):**
   - Inspect the `6` pinned SHA-256 artifact digests (`vex-redacted-clean.v`, `Silicon/Cells/tsmc_seq_wrappers*.v`, `Silicon/StdCells51.lean`, `stdcells_rtl.v`, `mbdff.v`),
   - Inspect the `114` `tsmcLib` entries (`87` combinational + `24` sequential/ICG/latch primitives + `3` SRAM blackbox macros) + `12` composite Verilog wrappers (`Cells/tsmc_seq_wrappers.v`), and their `13` kernel-checked truth-table & inventory theorems (`cell_inventory_accounting`, `tsmcEntries_names_nodup`, `stdCells51_all_wf`, `cklnqd_icg_truth_table`, `mb_cdn_async_vs_vendor_sync`, etc.).
2. **`Netlist/WholeAttest.lean` (`~676` LOC, `<= std3`):**
   - Read the exact statement of **`Baochip1xSiliconCert`** and **`baochip1x_silicon_correctness`** (plus `Baochip1xWholeWitness`), which bundles all `10` end-to-end guarantees in one theorem:
     1. `cellLibAudit`: all `13` `CellLibAudit` TCB theorems,
     2. `assumptionsValid`: `18` cut SRAMs (`allowBlackboxOracle = false`), `5` clock domains, `3` CTS ties, `2` tied-low CTS pins, `test_se = 0`, `4` confirmed `AuditCaveats`,
     3. `shardPlanValid`: `48` `cecFdProc` + `4` `shippedAriscaProc` = `52` positive shards covering `11,548` FFs and `2,319` connected POs,
     4. `stateSchemaNoPadding`: `Baochip1xState.size = 11548`, `hasNoPadding = true`, `4,625 + 1,120 + 5,803 = 11,548`,
     5. `bijectiveRMap`: `Nonempty (BijectiveRMap 11548 rmap)`,
     6. `singleStepEquiv`: `SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit` stitched in-kernel via `mulStage1_uncond_equiv_of_lanes_and_shell` + `StepMiter.shard_equiv_of_eval_agree`,
     7. `siliconWrapTraceEquiv`: multi-cycle `TraceEquiv` across all `5` clock domains from **every** arbitrary power-on state `a0 : BitVec 11548` (including `.undef`),
     8. `functionalTraceEquiv`: functional-mode transfer (`testSe = 0#1 ∧ ClockTicks5.allActive`) to clean `qBaochip1x`,
     9. `atpgObsErasure` & `debugDecoupling`: `1,248`-FF SRAM ATPG erasure + `412`-FF `DebugAclk` decoupling,
     10. `wholeChipNetlistRefinesRv32`: concrete, zero-hypothesis `11,548`-FF taped-out Netlist → `qBaochip1xSiliconWrap` → `Rv32Trace` ISA refinement (`Baochip1xRefinesRv32.baochip1x_netlistTrace_refines_rv32_of_dispatch`), plus generic `rv32RefinementHook`.
3. **`Netlist/LiveWholeChip.lean` (`~900` LOC, `<= std3` + `_native_obs`):**
   - Inspect `attest_baochip1x_whole_chip`: pure-Lean FIPS 180-4 SHA-256 verification of `vex-redacted-clean.v` and `tsmc_seq_wrappers.v` (fail-closed), `checkBijectivePermRMap fullRMap 11548 == true`, concurrent `LeanQbe.Attest.runExecBatch` dispatch of `48` `cecFdProc` shards + `6` negative-control mutants (`CecFdHost`) and `4` `16×16` `MulStage1` lanes (`shippedAriscaRealX64`), declaration of **`LiveWholeChip.Live.silicon_correctness`**, and compile-time `auditStd3PlusNativeObs` + `#print axioms` audit (`52` positive + `6` mutant `_native_obs` axioms, `0` custom axioms).

---

## 3. Explicit Trust Boundary Table

| Layer | Components | Trust Status | How Audited / Discharged |
| :--- | :--- | :--- | :--- |
| **1. Lean 4 Kernel** | `Arch/`, `Verify/`, `Silicon/`, `Netlist/{JitCecCore,AriscaMulBridge,WholeAttest}`, `Cec/Netlist/{SeqBridge,RMapBuilder,SiliconAlign}` | **Trusted (standard Lean 4)** | `#guard_msgs`, `audit_axioms`, `scripts/headlines.d/bao1x.txt` enforce strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` unsafe). |
| **2. Verified x86-64 JIT Images** | `CecFdHost` (`cecFdProc`, 541-function `CecFrontDoor`) & `NativeAriscaWasm` (`shippedAriscaRealX64`, `shippedAriscaProc`) | **Machine-checked QBE→x86-64 proofs; narrow `_native_obs` runtime execution axiom** | Compiled & verified inside `LeanQbe`; `LeanQbe.Attest.runExecBatch` pins image digests and emits only narrow `_native_obs` axioms, audited by `auditStd3PlusNativeObs` (`imgs == 2`, `52` pos + `6` mut obs). |
| **3. TSMC Cell Library & Pinned Artifacts** | `Silicon/StdCells{51,Seq}.lean`, `Silicon/Cells/tsmc_seq_wrappers*.v`, `Silicon/CellLibAudit.lean`, `Silicon/AuditStatement.lean` | **Auditable TCB (`~1,100` LOC Lean + `203` LOC Verilog)** | `6` pinned SHA-256 digests verified fail-closed in pure Lean (`sha256HexBA`) inside `LiveWholeChip.lean`; `13` kernel-checked truth-table & inventory proofs in `CellLibAudit.lean`. |
| **4. Front-End Lowering & COI-Cover Contract** | `WholeAttest.Baochip1xWholeWitness` (`netStep`, `rmap`, `invBit`, `coi_cover_agree`, `miter_implies_step`, `MulStage1` cut correspondence) | **Explicit, auditor-visible theorem hypothesis** | Surfaced verbatim as a parameter of `Live.silicon_correctness` so zero lowering assumptions are hidden behind custom axioms; backed by `<= std3` `Cec/Netlist/SeqBridge.lean` (`fastElabToAigerSeq_toSeqCircuit_eq`, `checkRMapWf_sound`) and `Quartz/Backend/FastLower.lean`. |
| **5. Untrusted Alignment Glue** | `Netlist/WholeChipAlign.lean` (`11,548`-FF `RMap` rules, PI/PO alignment, `6` mutants, `MulStage1` lane cutter) | **Untrusted** | Checked fail-closed at attestation time by `checkBijectivePermRMap fullRMap 11548 == true`, `0` uncovered connected POs (`2,319/2,319`), `52/52` `rc=20 EQUIVALENT` shards, and `6/6` cross-subsystem/PO mutants `rc=10 COUNTEREXAMPLE`. |

---

## 4. Minimal-TCB Artifacts, Boundary Assumptions & Silicon Caveats

### 4.1 Pinned SHA-256 Artifact Digests (`Silicon/CellLibAudit.lean`)

| Artifact | Location | SHA-256 Digest |
| :--- | :--- | :--- |
| `vex-redacted-clean.v` | External (`$BAOCHIP_NETLIST_DIR/vex-redacted-clean.v`, fetched via `Silicon/fetch_netlist.sh`) | `b04ba39c68267ed62adac10115cab848eff5302e3b9e0e75ba7295a0416c801b` |
| `tsmc_seq_wrappers.v` | `LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers.v` | `7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157` |
| `tsmc_seq_wrappers_vendor_sync.v` | `LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v` | `3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f` |
| `StdCells51.lean` | `LeanQbe/T/Examples/Quartz/Bao1x/Silicon/StdCells51.lean` | `da4a49fd43f2b7aa9f69e60eedd01fc3c4c226ec4a309e933b2e0a8074dcfd74` |
| `stdcells_rtl.v` | External vendor reference (`stdcells_rtl.v`) | `652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531` |
| `mbdff.v` | External vendor reference (`mbdff.v`) | `a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff` |

### 4.2 Explicit Physical & Boundary Assumptions (`Silicon/AuditStatement.lean`)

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

Recorded verbatim in `Verify/AuditCaveats.lean` (`canonicalAuditCaveatList`) and re-exported in `Silicon/AuditStatement.lean`:
1. **`NoAesMemStall`**: No MEM-stage stall while an AES op occupies MEM (`aes.romOut` has unconditional reload `.en(1'h1)`).
2. **`NoIoAtomics`**: No AMO or unreserved `LR.W` targeting IO-PMA addresses.
3. **`TlbSingleHitDiscipline`**: `SFENCE.VMA` required before overlapping page-size remaps; valid L0 leaf PTEs.
4. **`SiliconCsrSemantics`**: Silicon-exact `MPRV`/`SUM`/RO-CSR/PTE-A/D/`xtval`/`xtvec`/`mepc[0]`/`sepc[0]`/`MSIP`/`MTIP`/`sie`-`sip`/`LRSC`/`b_resp` behavior.

---

## 5. Consolidated Directory Layout (`LeanQbe/T/Examples/Quartz/Bao1x/`)

### 5.1 Auditable Silicon TCB (`Silicon/`, ~`1,100` LOC Lean + `203` LOC Verilog, `<= std3`)

| File (under `Bao1x/Silicon/`) | Role |
| :--- | :--- |
| `Cells/tsmc_seq_wrappers.v` (`104` LOC) & `tsmc_seq_wrappers_vendor_sync.v` (`99` LOC) | `12` composite TSMC 22ULP sequential wrappers (`6` `SDFK*` + `6` `MB2*`/`MB4*`) |
| `StdCells51.lean` (`371` LOC) | `87` TSMC 22ULP combinational standard cells |
| `StdCellsSeq.lean` (`322` LOC) | `24` sequential/ICG/latch primitives across `12` archetypes + `3` SRAM blackbox macros (`114` `tsmcLib` entries total) |
| `CellLibAudit.lean` (`249` LOC) | `6` pinned SHA-256 digests + `13` kernel-checked inventory & truth-table proofs |
| `AuditStatement.lean` (`~180` LOC) | Minimal-TCB entrypoint: `TopLevelAssumptions`, `4` `AuditCaveats`, `Baochip1xWholeShardPlan` (`canonicalWholeShardPlan_valid`), and `TraceEquiv` re-exports |
| `fetch_netlist.sh` (`56` LOC) | Fetches `vex-redacted-clean.v` and checks pinned SHA-256 (`b04ba39c...`) |

*(Chip-agnostic netlist soundness and alignment infrastructure lives cleanly in `LeanQbe/T/Examples/Cec/Netlist/{SeqBridge,RMapBuilder,SiliconAlign}.lean`.)*

### 5.2 Nested Zero-CLI Native-JIT Sub-Package (`Netlist/`, standalone `lakefile.lean`)

Exempted from root `LeanQbe`'s strict `<= std3`-only hub gate so it can invoke `LeanQbe.Attest.runExecBatch` while keeping core `LeanQbe/` completely free of `LeanQbeAttest`:

| Module (under `Bao1x/Netlist/`) | Default Target? | External Netlist? | Role |
| :--- | :---: | :---: | :--- |
| `JitCecCore.lean` | Yes | No | `<= std3` `SizedBytes` `FDP1` packing, `MiterEquiv` / `ShardCover` / `StepMiter` → `TraceEquiv` bridges, `jit_cecfd_*` tactics, `auditStd3PlusNativeObs` |
| `AriscaMulBridge.lean` | Yes | No | `<= std3` DAG-shared AIG-pair → `BVP1` encoder (`encodeAigPairToBvp1`), `aigPair_evalComb_eq_of_ariscaWasmPost`, `0`-axiom `mulStage1_uncond_equiv_of_lanes_and_shell`, `jit_arisca_aig_pair(s)` tactics |
| `SyntheticCec.lean` | Yes | No | Zero-netlist end-to-end JIT-attested Netlist-to-Quartz CI suite (`qDualPipe`, `qFdreCosim` + mutant, `AddrMap`, `Lsu`) |
| `WholeChipAlign.lean` | Yes | No | Untrusted declarative `11,548`-FF `RMap` rules, PI/PO alignment, `6` cross-subsystem/PO mutants, and `MulStage1` lane/shell cutter |
| `WholeAttest.lean` | Yes | No | Arch-free `<= std3` top-level `Baochip1xSiliconCert`, `Baochip1xWholeWitness`, `baochip1x_silicon_correctness` (including concrete `wholeChipNetlistRefinesRv32`), and `declareLiveWholeChipCert` |
| `LiveWholeChip.lean` | Opt-in | Yes | Fail-closed pure-Lean SHA-256 verification + concurrent `runExecBatch` (`48` `cecFdProc` + `4` `shippedAriscaProc` + `6` mutants) → **`LiveWholeChip.Live.silicon_correctness`** (`<= std3` + `_native_obs` only) |

### 5.3 Clean Modular Quartz RTL (`Arch/`, `36` files, `13,863` LOC, `<= std3`)

`Arch/` contains **zero mutants, stubs, or netlist parsers** — only executable PHOAS RTL, zero-padding schema proofs, `.Wf`, `stepFn_eq`, and domain-quiescence lemmas:

- **Top-Level & Shared (`3` files, `995` LOC):** `Prelude.lean` (`170`), `FastWf.lean` (`266`), `Baochip1x.lean` (`559`, **`11,548` FF** closed-loop 4-phase composition `qBaochip1x` & `qBaochip1xSiliconWrap`).
- **`VexRiscvAxi4` Core (`Arch/VexRiscv/`, `18` files, `7,719` LOC, `4,625` FF):** `Types` (`226`), `Decode` (`611`), `PipeArb` (`250`), `Fetch` (`352`, `120` FF), `StageRegs` (`333`, `508` FF), `RegFile` (`280`, `1,063` FF), `AluBranchShift` (`248`), `MulDiv` (`323`, `352` FF incl. `132`-FF `MulStage1`), `AesZkn` (`291`, `64` FF), `CsrTrap` (`975`, `709` FF), `Mmu` (`559`, `831` FF), `CacheCommon` (`254`), `ICache` (`347`, `114` FF), `Lsu` (`225`), `DataCache` (`505`, `264` FF), `DbusAxi` (`276`, `188` FF), `Debug` (`746`, `412` FF), `Core` (`895`, **`4,625` FF**).
- **`cram_axi` SoC (`Arch/Soc/`, `15` files, `5,149` LOC, `5,803` FF SoC + `1,120` FF Vex Cache SRAM Wrappers):** `AddrMap` (`160`), `AxiTypes` (`360`), `AxiFabric` (`928`, `1,250` FF), `SramWrappers` (`269`, `1,249` FF across `18` macros + `fdreCosim`), `CsrBus` (`414`, `21` FF), `Cdc` (`225`), `IrqMap` (`107`), `IrqArray` (`144`, `2,600` FF), `Mailbox` (`449`, `250` FF), `TicktimerSusres` (`361`, `926` FF), `Timers` (`253`, `265` FF), `CoreUser` (`211`, `219` FF), `SysCtrl` (`295`, `143` FF), `CsrSubsys` (`412`, `4,424` FF), `CramAxiSoc` (`584`, **`5,803` FF**).

### 5.4 Verification, Invariants & Concrete RV32 Refinement (`Verify/`, `28` files, `18,833` LOC, `<= std3`)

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
# 1. Build TCB root, whole-chip architecture, and concrete 11,548-FF RV32 refinement (<= std3)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake build LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement \
             LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32

# 2. Verify all 125+ curated Bao1x headlines are strictly <= std3 (0 sorry, 0 unsafe)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt

# 3. Run the self-contained zero-netlist JIT-CEC CI targets (JitCecCore + AriscaMulBridge +
#    SyntheticCec + WholeAttest)
(cd LeanQbe/T/Examples/Quartz/Bao1x/Netlist && ./check.sh)
```

### 6.2 Fetch Netlist & Build the Live Whole-Chip Theorem (`LiveWholeChip.Live.silicon_correctness`)

```bash
# 1. Fetch / copy vex-redacted-clean.v and verify its pinned SHA-256 digest
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  LeanQbe/T/Examples/Quartz/Bao1x/Silicon/fetch_netlist.sh /tmp/bao1x_netlist

# 2. Build all default CI targets + LiveWholeChip (pure-Lean SHA-256 check, 48 cecFdProc +
#    4 shippedAriscaProc + 6 mutants via runExecBatch, #print axioms + auditStd3PlusNativeObs)
cd LeanQbe/T/Examples/Quartz/Bao1x/Netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist ./check.sh
```

A successful build of `LiveWholeChip` guarantees:
1. Both `vex-redacted-clean.v` (`b04ba39c...`) and `tsmc_seq_wrappers.v` (`7c61b69a...`) matched their pinned `CellLibAudit` SHA-256 digests in pure Lean,
2. `checkBijectivePermRMap fullRMap 11548 == true` and `0` connected POs were uncovered (`2,319/2,319`),
3. All `52/52` positive whole-chip shards returned `rc = 20#64` (`EQUIVALENT`) and all `6/6` negative-control mutants returned `rc = 10#64` (`COUNTEREXAMPLE`) via verified in-process x86-64 JIT images (`imgs == 2`, zero external CLI binaries), and
4. `LiveWholeChip.Live.silicon_correctness` passed `auditStd3PlusNativeObs` with strictly `<= std3` + `_native_obs` axioms only (`0` custom axioms, `0` `sorry`, `0` unsafe).
