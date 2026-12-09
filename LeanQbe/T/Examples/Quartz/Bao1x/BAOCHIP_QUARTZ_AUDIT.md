# Baochip-1x (`cram_axi`) Quartz Silicon-Equivalence Audit Guide

This document is the self-contained auditor guide for the **Baochip-1x (`cram_axi` + `VexRiscvAxi4`) formal silicon-equivalence and ISA-proof-ready architecture** under `LeanQbe/T/Examples/Quartz/Bao1x/`.

All `76` Lean modules under `LeanQbe/T/Examples/Quartz/Bao1x/` compile by default via `lake build` with **zero compile-time dependency** on the external taped-out netlist `vex-redacted-clean.v`. Live direct-to-silicon Native CEC runners under `Silicon/` locate `vex-redacted-clean.v` via `BAOCHIP_NETLIST_DIR` (fetched and SHA-256-verified with `Silicon/fetch_netlist.sh`).

---

## 1. Executive Summary

| Metric | Verified Result | Ground-Truth Module / Artifact |
| :--- | :--- | :--- |
| **Whole-Chip Functional Flip-Flops** | **`11,548 / 11,548` FF (`100.0%`)** (`hasNoPadding = true`) | `Arch/Baochip1x.lean` (`baochip1x_exact_11548_flops`) |
| **Whole-Chip Closed-Loop CEC** | **`58 / 58` PASS** (`52 / 52` `rc=20 EQUIVALENT` + `6 / 6` `rc=10 COUNTEREXAMPLE`) | `Silicon/Baochip1xWholeCec.lean` |
| **Whole-Chip Connected POs** | **`2,319 / 2,319`** connected POs (`16` named PO shards, `0` uncovered) | `Silicon/Baochip1xWholeCec.lean` |
| **Core & SoC Subsystem CEC** | `VexCore`: **`32 / 32`** (`4,625` FF, `1,077` POs); `CramAxiSoc`: **`27 / 27`** (`5,803` FF, `663` POs) | `Silicon/VexCoreWholeCec.lean`, `Silicon/CramAxiSocCec.lean` |
| **Canonical Direct-to-Silicon Ledger** | **`173 / 173` PASS** (`143 / 143` positive + `30 / 30` mutants across `6` canonical suites) | `Silicon/AuditStatement.lean` (`verifiedNativeCecSuites_all_passed`) |
| **Bijective State Mapping (`RMap`)** | **`checkBijectivePermRMap(11548) == true`** (zero dropped/aliased/duplicate flops) | `Silicon/RMapBuilder.lean`, `Silicon/Baochip1xWholeCec.lean` |
| **Lean Kernel & Axiom Hygiene** | **`0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` custom axioms, `0` warnings, strictly `<= std3`** | Verified via `audit_axioms` on `Silicon/AuditStatement.lean` & `Verify/` |

**What is proved:** Under the explicit minimal-TCB assumptions in Section 2, the modular Quartz specification `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.qBaochip1x` (and its 5-clock-domain wrapper `qBaochip1xSiliconWrap`) is bit-for-bit, cycle-for-cycle equivalent across all **`11,548` flip-flops** and **`2,319` connected primary outputs** to the taped-out `vex-redacted-clean.v` (`cram_axi`) post-layout gate-level netlist, and lifts from single-step bijective CEC to arbitrary-length multi-cycle `TraceEquiv` from every power-on state (including `.undef`).

---

## 2. Minimal TCB Checklist (What an Auditor Must Inspect — and Nothing Else)

An auditor only needs to inspect five concrete, pinned components:

### 2.1 Pinned Netlist & TSMC 22ULP Cell-Library Root (`Silicon/CellLibAudit.lean`, `242` LOC)

All `6` lowest-layer silicon and cell-library artifacts are cryptographically pinned by disk-verified SHA-256 digests (`CellLibAudit.pinnedArtifactDigests_wellFormed`):

| Artifact | Location | SHA-256 Digest |
| :--- | :--- | :--- |
| `vex-redacted-clean.v` | External (`$BAOCHIP_NETLIST_DIR/vex-redacted-clean.v`, fetched via `Silicon/fetch_netlist.sh`) | `b04ba39c68267ed62adac10115cab848eff5302e3b9e0e75ba7295a0416c801b` |
| `tsmc_seq_wrappers.v` | `LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers.v` | `7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157` |
| `tsmc_seq_wrappers_vendor_sync.v` | `LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v` | `3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f` |
| `StdCells51.lean` | `LeanQbe/T/Examples/Quartz/Bao1x/Silicon/StdCells51.lean` | `da4a49fd43f2b7aa9f69e60eedd01fc3c4c226ec4a309e933b2e0a8074dcfd74` |
| `stdcells_rtl.v` | External vendor reference (`vex-sim/lib/netlist/stdcells_rtl.v`) | `652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531` |
| `mbdff.v` | External vendor reference (`vex-sim/lib/netlist/mbdff.v`) | `a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff` |

- **Cell inventory (`cell_inventory_accounting`, `tsmcEntries_names_nodup`, `stdCells51_all_wf`):**
  - **`114` `tsmcLib` entries** (`87` combinational `StdCells51` cells + `24` sequential/ICG/latch primitives across `12` archetypes + `3` SRAM blackbox macros), pairwise-distinct names.
  - **`12` out-of-lib composite Verilog wrappers** (`6` `SDFK*` sync clear/set + `6` `MB2*`/`MB4*` multi-bit flops), provably disjoint from `tsmcLib`.
  - **`13` kernel-checked `<= std3` theorems** verifying truth tables for key combinational gates, `CKLNQD` ICG, `SDFQD` scan DFF, `SDFKCSND` wrapper, `MB2` daisy-chain scan, `D-MB-CDN` async-clear vs vendor-sync delta, `SDFSNQOPPSBD` async-set, and `SDFND` negedge flops.

### 2.2 Explicit Physical & Boundary Assumptions (`TopLevelAssumptions` in `Verify/Invariants/Baochip1xAudit.lean` & `Silicon/AuditStatement.lean`)

| Parameter | Value | Description |
| :--- | :--- | :--- |
| `cutSramMacroCount` | `18` | `4×` ICache banks (`512×64`), `4×` ICache tags (`128×22`), `4×` DCache tags (`128×22`), `4×` DCache data (`1024×32` 4-byte-masked), `2×` Mailbox (`1024×32` unmasked); their `1,248` `aclk↓` wrapper flops are verified in-netlist, while the underlying `rdram*` macro arrays are cut as explicit PI/PO boundaries. |
| `allowBlackboxOracle` | `false` | Zero unverified blackbox oracles anywhere in the elaboration or CEC pipeline. |
| `alwaysOnCtsNets` | `3` | `ZCTSNET_22`, `ZCTSNET_24`, `ZCTSNET_26` clock-tree synthesis always-on ties. |
| `tiedLowCtsPins` | `2` | `cts0`, `cts1` tied-low CTS pins. |
| `clockDomainCount` | `5` | Independent tick enables (`ClockTicks5`): `8,853 aclk↑` + `1,362 always_on↑` + `1,248 aclk↓` + `84 tck↑` + `1 tck↓` = `11,548` FF. |
| `functionalTestSeVal` | `0#1` | Functional mode (`test_se = 0`), disabling DFT scan shift. |
| **Reset-domain partition** | `10,335 + 1,210 + 3` | `10,335` sync/no-reset + `1,210` `D-MB-CDN` async-clear (`713` crossbar + `2×248` adapters + `1` `fdreCosim`) + `3` `SDFSNQOPPSBD` async-set (`wSelectNew` on M0/M1/M2), preserving all `38` sync-only crossbar arbiter flops. |

### 2.3 Formal Multi-Cycle `TraceEquiv` Bridge (`Quartz/Backend/TraceEquiv.lean` → `Verify/Invariants/Baochip1xAudit.lean` → `Silicon/AuditStatement.lean`)

- `LeanQbe.T.Examples.Quartz.Backend.TraceEquiv.traceEquiv_of_singleStepEquiv`: kernel-checked inductive theorem lifting any single-step bijective equivalence (`SingleStepEquiv`) to arbitrary-length multi-cycle `TraceEquiv`.
- `Verify.Invariants.Baochip1xAudit.qBaochip1xSiliconWrap_traceEquiv_of_singleStep` & `qBaochip1x_functional_traceEquiv`: instantiate `TraceEquiv` on the `11,548`-FF `Baochip1xState` (with `hasNoPadding = true`), proving that for **every** arbitrary netlist power-on state `a0` (including `.undef`), a matching Quartz initial state `q0` exists (`qBaochip1x_exists_related_quartzInit`) and all states and outputs match at every cycle `t`.
- `Arch.Baochip1x.qBaochip1xSiliconWrap_functional_transparent`: proves that at `testSe = 0#1 ∧ ClockTicks5.allActive`, `qBaochip1xSiliconWrap.stepFn = qBaochip1x.stepFn` identically.

### 2.4 Native/JIT CEC Engine, Bijective `RMap` & Negative-Control Mutants (`Silicon/*Cec.lean`)

- **Full-chip AIG sizes (`Baochip1xWholeCec`):** `91,956` silicon impl ANDs vs `210,927` Quartz gold ANDs; `checkBijectivePermRMap(11548) == true`.
- **Positive shards (`52 / 52` `rc=20 EQUIVALENT`):** `31` non-Mul1 FF shards (`11,416` FF) + `5` Mul1 shards (`132` FF: enable shell + `4× 16×16` partial-product lanes via `cec_hyb_cli --art-cut`) + `16` PO shards covering all `2,319 / 2,319` connected POs.
- **Negative-control mutants (`6 / 6` `rc=10 COUNTEREXAMPLE` in `Baochip1xWholeCec`):**
  1. `mut1_vex_to_xbar_dbus` (VexCore → Crossbar DBus wiring)
  2. `mut2_soc_to_vex_irq` (SoC → VexCore `cpuIrq` wiring)
  3. `mut3_vex_to_cache_sram` (VexCore → 16× Cache SRAM command wiring)
  4. `mut4_wfi_to_sleep_req` (VexCore `inWfi` → `IdleSleep` → `sleep_req` PO)
  5. `mut5_dbg_rst_to_sync` (VexCore `dbgResetOut` → `DebugResetSync` → `vexReset`)
  6. `mut6_po_only_ibus` (PO-only `ibus_axi` mutation proving PO cones are genuinely checked)
- **Full Canonical Native CEC Ledger (`AuditStatement.verifiedNativeCecSuites_all_passed`):** `6` canonical suites (`Baochip1xWholeCec`, `VexCoreWholeCec`, `CramAxiSocCec`, `CsrSubsysCec`, `MemMmuCec`, `AxiFabricCec`), `143 / 143` positive + `30 / 30` mutants = **`173 / 173` PASS**.

### 2.5 Explicit `AuditCaveats` (4 Confirmed Taped-Out Silicon Quirks)

Recorded verbatim in `Verify/AuditCaveats.lean` (`canonicalAuditCaveatList`) and re-exported in `Silicon/AuditStatement.lean`:
1. **`NoAesMemStall`**: No MEM-stage stall while an AES op occupies MEM (`aes.romOut` has unconditional reload `.en(1'h1)`).
2. **`NoIoAtomics`**: No AMO or unreserved `LR.W` targeting IO-PMA addresses.
3. **`TlbSingleHitDiscipline`**: `SFENCE.VMA` required before overlapping page-size remaps; valid L0 leaf PTEs.
4. **`SiliconCsrSemantics`**: Silicon-exact `MPRV`/`SUM`/RO-CSR/PTE-A/D/`xtval`/`xtvec`/`mepc[0]`/`sepc[0]`/`MSIP`/`MTIP`/`sie`-`sip`/`LRSC`/`b_resp` behavior.

---

## 3. Clean ISA-Proof-Ready Architecture (`Arch/`, `37` files, `15,739` LOC)

`Arch/Baochip1x.lean` contains **zero mutants, stubs, or netlist parsers** (all CEC harnesses and negative controls live strictly under `Silicon/`). Every module uses `camelCase`, `quartz_struct!`, totalized `quartz_enum!`s, `.array` (`QVec`) collections, explicit top-level `rst : .bool`, and modular `FastWf.QFnsRel.bindClosed` `.Wf` proofs.

### 3.1 Core Infrastructure & Top-Level Composition (`Arch/` & `Silicon/` Audit Roots)

| File (under `LeanQbe/T/Examples/Quartz/Bao1x/`) | LOC | Owned FF | Role |
| :--- | ---: | ---: | :--- |
| `Arch/Prelude.lean` | 185 | — | Shared SRAM port schemas (`Ram1w1rsCmd`), `mkComb`/`mkSeq`, core combinators |
| `Arch/WfHelpers.lean` | 131 | — | Relational parametricity (`*_rel`) helpers for shared combinators |
| `Arch/FastWf.lean` | 483 | — | Shared `bindQFns`, `QFnsRel.bindClosed`, unified `fast_quartz_wf`, 9 register/array combinators |
| `Arch/Baochip1x.lean` | 711 | **11,548** | Closed-loop 4-phase whole-chip composition (`qBaochip1x`, `qBaochip1xSiliconWrap`, `ClockTicks5`, `16×` cache SRAM array stepper) |
| `Silicon/CellLibAudit.lean` | 242 | — | 6 pinned SHA-256 digests, `114 + 12` TSMC cell inventory, 13 truth-table theorems |
| `Silicon/AuditStatement.lean` | 231 | — | Minimal-TCB top-level auditor entrypoint & `6`-suite Native CEC ledger |

### 3.2 `VexRiscvAxi4` Core (`Arch/VexRiscv/*` — `18` files, `4,625` FF)

| File (under `Arch/VexRiscv/`) | LOC | Owned FF | Role |
| :--- | ---: | ---: | :--- |
| `Types.lean` | 164 | — | Shared totalized bijective `quartz_enum!`s (`PrivMode`, `AluCtrl`, `EnvCtrl`, `PtwState`, `MulOp`, ...) and cross-unit structs |
| `Decode.lean` | 726 | 0 | Combinational RVC 16→32 decompressor & RV32IMAC+Zkn+Sv32+Zicsr decoder |
| `PipeArb.lean` | 256 | 0 | 4-stage pipeline arbitration, WB commit evaluator, jump priority mux |
| `Fetch.lean` | 453 | 120 | `FetchState` (`68`) + `DecompState` (`52`), RVC stitcher, `qNextPc` |
| `StageRegs.lean` | 365 | 508 | `ExStage` (`169`) + `MemStage` (`221`) + `WbStage` (`116`) + `PtwDbusShare` (`2`) |
| `RegFile.lean` | 320 | 1,063 | `bootX0Clr` (`1`) + `wbBuf` (`38`) + `regFile` (`1,024`), 4-tier operand forwarding |
| `AluBranchShift.lean` | 261 | 0 | `SrcPlugin`, `IntAlu`, `BranchUnit`, 2-stage shifter, `MemResultMux` |
| `MulDiv.lean` | 340 | 352 | `DivRegs` (`136`) + `MulStage1` (`132`, 4 explicit `16×16` lanes) + `MulWb` (`84`) |
| `AesZkn.lean` | 315 | 64 | `romOut` (`32`, unconditional reload) + `m2wCalc` (`32`), GF($2^8$) SBox/InvSBox |
| `CsrTrap.lean` | 974 | 709 | Privileged M/S/U CSR file (`CsrFile` 590 + `CsrMicro` 119), trap delegation, WFI, `satp` |
| `Mmu.lean` | 596 | 831 | Sv32 2-level PTW & ITLB/DTLB (`8`-way CAMs) + post-latch `itlbFault`/`dtlbFault` |
| `CacheCommon.lean` | 311 | — | Shared 4-way cache tag/address/hit/OR-select & SRAM fanout helpers |
| `ICache.lean` | 391 | 114 | 4-way ICache controller, line loader, 128-cycle post-reset flush |
| `Lsu.lean` | 231 | 0 | Load sign/zero-extension, store byte-lane alignment, RV32A AMO ALU |
| `DataCache.lean` | 521 | 264 | 4-way write-through/allocate DCache, LR/SC reservation, AMO/IO path |
| `DbusAxi.lean` | 290 | 188 | AXI4 master bridge, 2-way `StreamFork2`, W-before-R ordering fence |
| `Debug.lean` | 835 | 412 | `DebugAclk` (`327`, incl. 36-FF `DebugInject`) + `JtagTckPos` (`84`) + `JtagTckNeg` (`1`) |
| `Core.lean` | 944 | **4,625** | 4-wave acyclic `stepCpuAclk` (`4,213` FF) + 4 tick-free domain steppers + `qVexRiscvCore` |

### 3.3 `cram_axi` SoC (`Arch/Soc/*` — `15` files, `5,803` FF SoC + `1,120` FF Vex Cache SRAM Wrappers)

| File (under `Arch/Soc/`) | LOC | Owned FF | Role |
| :--- | ---: | ---: | :--- |
| `AddrMap.lean` | 188 | 0 | Disjoint M0/M1/M2/DECERR apertures, PMA `isIoRange`, CSR bridge tag `0x3800` |
| `AxiTypes.lean` | 360 | 0 | Canonical AXI4 / AXI4-Lite channel structs & totalized enums |
| `AxiFabric.lean` | 993 | 1,250 | `1→3` AXI4 crossbar (`754` FF) + `2×` AXI4→AXI4-Lite adapters (`2×248` FF) |
| `SramWrappers.lean` | 277 | 1,249 | Parametric `qRam1w1rs` (`18×` = `1,248` `aclk↓` FF: `1,120` cache + `128` mailbox) + `qFdreCosim` (`1` FF) |
| `CsrBus.lean` | 612 | 21 | Shared `21`-FF AXI4-Lite → CSR bridge, `CsrTxn`, `stepReadBankTable`, `EventMgr` |
| `Cdc.lean` | 304 | — | Dual-clock `MultiReg` (`14×1b` + `2×64b`) CDC synchronizers |
| `IrqMap.lean` | 107 | 0 | `20`-bank `irq_remap0..19` table & `25`-line `{0..23, 30}` IRQ mask |
| `IrqArray.lean` | 200 | 2,600 | `20×` dual-clock IRQ banks (`98 aclk↑ + 32 aon↑` = `130` FF each, co-owning `readBank`) |
| `Mailbox.lean` | 547 | 250 | Host `mailbox` + client `mbClient` endpoints, `SyncFifo`, `AbortFsm`, loopback |
| `TicktimerSusres.lean` | 368 | 926 | `ticktimer` + `susres` + `16×` CDC multiregs (`238 aclk↑ + 688 aon↑`) |
| `Timers.lean` | 260 | 265 | `cramsoc_timer` (`168` FF) + dual-clock `d11ctime` (`64 aclk↑ + 33 aon↑` = `97` FF) |
| `CoreUser.lean` | 220 | 219 | 8-entry `.array` ASID→user CAM, 1-hot-complement encoder (`0x18/0x24/0x42/0x81`), `protect` |
| `SysCtrl.lean` | 303 | 143 | `idleSleep` (`13` FF), `resetStatus` (`64` FF), `debugResetSync` (`2` FF), `csr_wtest` (`64` FF) |
| `CsrSubsys.lean` | 592 | 4,424 | Complete dual-clock CSR subsystem (`3,062 aclk↑ + 1,362 aon↑`) |
| `CramAxiSoc.lean` | 605 | **5,803** | Closed-loop 3-domain SoC (`4,313 aclk↑ + 1,362 aon↑ + 128 aclk↓`), exact async-reset overlay |

---

## 4. Verification & Specification Layer (`Verify/`, `21` files, `11,149` LOC, `407` theorems)

All `21` modules in `Verify/` (plus the generic `Quartz/Backend/TraceEquiv.lean` lifting kernel) compile strictly `<= std3` with `0` `sorry`, `0` `native_decide`, and `0` `bv_decide`:

| Module (under `LeanQbe/T/Examples/Quartz/Bao1x/Verify/`) | LOC | Theorems | Scope |
| :--- | ---: | ---: | :--- |
| `AuditCaveats.lean` | 57 | 1 | `AuditCaveats` structure & `4` confirmed taped-out silicon caveats |
| `QuartzSimp.lean` | 332 | 59 | Reusable `QExpr`/`QEExpr`/`QPath` denotational simplification library |
| `SramModel.lean` | 370 | 14 | Plain-Lean 1W1RS SRAM model (RDW nondeterminism), `CacheRams16`, `ChipRams18` |
| `Invariants/Rv32IsaSpec.lean` | 483 | 15 | Plain-Lean RV32IMAC + Zkn + Zicsr + Sv32 architectural ISA reference spec |
| `Invariants/CoreInv.lean` | 339 | 8 | `CoreWithRams`/`ChipWithRams`, `CoreInvBundle`, `coreMultiStep_refines_rv32`, `netlistTrace_refines_rv32_of_traceEquiv` |
| `Invariants/CoreBridge.lean` | 344 | 6 | `qVexRiscvCore_debugIdle_decouples_cpu`, 16-RAM composition, `Core` `TraceEquiv` |
| `Invariants/SocBridge.lean` | 417 | 11 | `CramAxiSoc` domain quiescence, async-reset preservation, SoC `TraceEquiv` |
| `Invariants/Baochip1xAudit.lean` | 246 | 6 | Whole-chip `11,548`-FF `TraceEquiv`, `1,248`-FF ATPG erasure, minimal-TCB root |
| `Specs/RtlBridgeSpecs.lean` | 412 | 18 | Live `qRam1w1rs_functional_transparent` & `qRam1w1rs_obs_irrelevant` (all 18 macros), `itlbFault`/`dtlbFault`, `dbusAxi` fence |
| `Specs/Rv32DecodeRef.lean` | 795 | 21 | Plain-Lean RV32IMAC+Zkn+Sv32 decode & RVC reference specification |
| `Specs/DecodeSpecs.lean` | 620 | 27 | Live `Decode.rv32Decode` & `Decode.rvcDecomp` ISA soundness proofs |
| `Specs/Rv32DatapathRef.lean` | 880 | 38 | Plain-Lean ALU, branch, shift, MulDiv, AMO, LSU & AES reference specs |
| `Specs/DatapathIsaSpecs.lean` | 730 | 17 | Live `AluBranchShift`, `MulDiv`, `Lsu.amoAlu` → `Rv32DatapathRef` proofs |
| `Specs/CoreUnitsSpecs.lean` | 933 | 41 | Live FIPS-197 `AesZkn`, `CsrTrap`/`Mmu`/`Cache`/`MulDiv` reset & `irqArb` specs |
| `Specs/PipeArbFetchRegSpecs.lean` | 416 | 14 | 4-stage stall monotonicity & flush dominance, jump priority, `RegFile` `x0 = 0` |
| `Specs/CsrMmuSpecs.lean` | 1,459 | 37 | Live privileged CSR trap/xret/event-patch merge & Sv32 `sv32Translate` / PTW proofs |
| `Specs/CacheSpecs.lean` | 378 | 8 | ICache/DCache post-reset 128-cycle flush, `oneHotSelect4`, `amoResultValid` invariants |
| `Specs/DebugSpecs.lean` | 480 | 12 | `stepDebugAclk_preserves_debugIdle`, JTAG TAP 5-tick reset, domain quiescence |
| `Specs/AxiFabricSpecs.lean` | 299 | 8 | Adapter `mRready` invariant, `AdapterWrFsm` `isArch`, crossbar async-reset partition |
| `Specs/SocDatasheetSpecs.lean` | 577 | 23 | SoC datasheet reference specs, inductive `syncFifo_inv_preserved` & `syncFifo_ramCmd_no_rdw` |
| `Specs/SocUnitsSpecs.lean` | 582 | 23 | Live SoC peripheral reset/quiescence, `coreUser` Hamming ≥ 2 & protect, `csrPulseReg`, `syncFifo_no_rdw` |

*(Additionally, `LeanQbe/T/Examples/Quartz/Backend/TraceEquiv.lean` provides the reusable `251`-LOC, `9`-theorem `SingleStepEquiv → TraceEquiv` lifting kernel shared across Quartz.)*

---

## 5. Exact One-Command Reproduction Instructions

Run all commands from the `LeanQbe` repository root using bounded `systemd-run` memory/thread limits:

### 5.1 Build the Lean Formal Proof & Audit Stack (`0` warnings, no external netlist needed)

```bash
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake build LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit \
             LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x \
             LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit \
             LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement
```

### 5.2 Audit Axiom Hygiene (`<= std3`, `0` unsafe, `0` `sorry`, `0` `native_decide`)

```bash
lake build audit_axioms
lake env .lake/build/bin/audit_axioms <(cat <<'EOF'
LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement
  LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement.canonicalArtifacts_matches_cellLibAudit
  LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement.canonicalAssumptions_and_caveats_valid
  LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement.verifiedNativeCecSuites_all_passed
  LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit.cell_inventory_accounting
  LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit.tsmcEntries_names_nodup
  LeanQbe.T.Examples.Quartz.Bao1x.Silicon.CellLibAudit.stdCells51_all_wf
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.baochip1x_exact_11548_flops
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.qBaochip1x_wf
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.qBaochip1xSiliconWrap_wf
  LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x.qBaochip1xSiliconWrap_functional_transparent
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit.qBaochip1xSiliconWrap_traceEquiv_of_singleStep
  LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit.qBaochip1x_functional_traceEquiv
EOF
)
```

### 5.3 Fetch Netlist & Re-Run Whole-Chip / Subsystem Native Silicon CEC Suites

```bash
# 0. Fetch or point to the external taped-out netlist (SHA-256 verified)
BAOCHIP_NETLIST_SRC="/path/to/vex-redacted-clean.v" \
  LeanQbe/T/Examples/Quartz/Bao1x/Silicon/fetch_netlist.sh /tmp/bao1x_netlist
export BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist

# 1. Whole-Chip Closed-Loop CEC (11,548 FF + 2,319 connected POs + 6 mutants -> 58/58 PASS)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake env lean --run LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Baochip1xWholeCec.lean

# 2. VexRiscvCore Closed-Loop CEC (4,625 FF + 1,077 POs + 6 mutants -> 32/32 PASS)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake env lean --run LeanQbe/T/Examples/Quartz/Bao1x/Silicon/VexCoreWholeCec.lean

# 3. CramAxiSoc Closed-Loop CEC (5,803 FF + 663 POs + 6 mutants -> 27/27 PASS)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake env lean --run LeanQbe/T/Examples/Quartz/Bao1x/Silicon/CramAxiSocCec.lean
```

### 5.4 Verify Pinned SHA-256 Digests Against Disk

```bash
sha256sum "${BAOCHIP_NETLIST_DIR}/vex-redacted-clean.v" \
          LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers.v \
          LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v \
          LeanQbe/T/Examples/Quartz/Bao1x/Silicon/StdCells51.lean
```
