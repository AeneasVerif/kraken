# Baochip-1x (`cram_axi`) Quartz Silicon-Equivalence Audit Guide

This document is the self-contained auditor guide for the **100%-Baochip-1x (`cram_axi` + `VexRiscvAxi4`) formal silicon-equivalence and ISA-proof-ready architecture** in `baochip_quartz/`.

---

## 1. Executive Summary

| Metric | Verified Result | Ground-Truth Artifact |
| :--- | :--- | :--- |
| **Whole-Chip Functional Flip-Flops** | **`11,548 / 11,548` FF (`100.0%`)** (`hasNoPadding = true`) | `BaochipArch/Baochip1x.lean`, `baochip1x_whole_cec_summary.json` |
| **Whole-Chip Closed-Loop CEC** | **`58 / 58` PASS** (`52 / 52` `rc=20 EQUIVALENT` + `6 / 6` `rc=10 COUNTEREXAMPLE`, `197.7 s`) | `BaochipArch/Cec/Baochip1xWholeCec.lean` |
| **Whole-Chip Connected POs (/ Full Baseline)** | **`2,319 / 2,319`** connected POs + **`3,166 / 3,166`** full-PO V1 baseline (`63 / 63` PASS) | `baochip1x_whole_cec_summary.json`, `baochip1x_whole_cec_summary.json` |
| **Core & SoC Subsystem CEC** | `VexCore`: **`32 / 32`** (`4,625` FF, `1,077` POs, `30.8 s`); `CramAxiSoc`: **`27 / 27`** (`5,803` FF, `663` POs) | `vex_core_whole_cec_summary.json`, `cram_axi_soc_cec_summary.json` |
| **Total Native CEC Ledger** | **`223 / 223` PASS** (`176 / 176` positive + `47 / 47` mutants across `11` suites) | `BaochipArch/AuditStatement.lean` |
| **Bijective State Mapping (`RMap`)** | **`checkBijectivePermRMap(11548) == true`** (zero dropped/aliased/duplicate flops) | `baochip1x_whole_cec_summary.json` |
| **Lean Kernel & Axiom Hygiene** | **`0` `sorry`, `0` `native_decide`, `0` custom axioms, `0` warnings, `!isUnsafe`, strictly `<= std3`** | `BaochipArch/AuditStatement.lean` (`51` gated theorems) |

**What is proved:** Under the explicit minimal-TCB assumptions in Section 2, the clean, modular Quartz specification `BaochipArch.Baochip1x.qBaochip1x` (and its 5-clock-domain wrapper `qBaochip1xSiliconWrap`) is bit-for-bit, cycle-for-cycle equivalent across all **`11,548` flip-flops** and **`2,319` connected primary outputs** to the taped-out `vex-redacted-clean.v` (`cram_axi`) post-layout gate-level netlist, and lifts from single-step bijective CEC to arbitrary-length multi-cycle `TraceEquiv` from every power-on state (including `.undef`).

---

## 2. Minimal TCB Checklist (What an Auditor Must Inspect — and Nothing Else)

An auditor only needs to inspect five concrete, pinned components (zero legacy V1 RTL files are in the TCB):

### 2.1 Pinned Netlist & TSMC 22ULP Cell-Library Root (`BaochipArch/CellLibAudit.lean`, 250 LOC)

All 6 lowest-layer silicon and cell-library artifacts are cryptographically pinned by disk-verified SHA-256 digests (`pinnedArtifactDigests_wellFormed`):

| Artifact | SHA-256 Digest |
| :--- | :--- |
| `vex-redacted-clean.v` | `b04ba39c68267ed62adac10115cab848eff5302e3b9e0e75ba7295a0416c801b` |
| `Cells/tsmc_seq_wrappers.v` | `7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157` |
| `Cells/tsmc_seq_wrappers_vendor_sync.v` | `3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f` |
| `StdCells51.lean` | `acfd9d80cf90bc392820e392b9f3f19c5e0ea0cbbd449bafa27b39c1b3888509` |
| `vex-sim/lib/netlist/stdcells_rtl.v` | `652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531` |
| `vex-sim/lib/netlist/mbdff.v` | `a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff` |

- **Cell inventory (`cell_inventory_accounting`, `tsmcEntries_names_nodup`, `stdCells51_all_wf`):**
  - **`114` `tsmcLib` entries** (`87` combinational `StdCells51` cells + `24` sequential/ICG/latch primitives across `12` archetypes + `3` SRAM blackbox macros), pairwise-distinct names.
  - **`12` out-of-lib composite Verilog wrappers** (`6` `SDFK*` sync clear/set + `6` `MB2*`/`MB4*` multi-bit flops), provably disjoint from `tsmcLib`.
  - **`13` kernel-checked `<= std3` theorems** verifying truth tables for key combinational gates, `CKLNQD` ICG, `SDFQD` scan DFF, `SDFKCSND` wrapper, `MB2` daisy-chain scan, `D-MB-CDN` async-clear vs vendor-sync delta, `SDFSNQOPPSBD` async-set, and `SDFND` negedge flops.

### 2.2 Explicit Physical & Boundary Assumptions (`TopLevelAssumptions` in `Baochip1xAudit.lean` & `AuditStatement.lean`)

| Parameter | Value | Description |
| :--- | :--- | :--- |
| `cutSramMacroCount` | `18` | `4×` ICache banks (`512×64`), `4×` ICache tags (`128×22`), `4×` DCache tags (`128×22`), `4×` DCache data (`1024×32` 4-byte-masked), `2×` Mailbox (`1024×32` unmasked); their `1,248` `aclk↓` wrapper flops are verified in-netlist, while the underlying `rdram*` macro arrays are cut as explicit PI/PO boundaries. |
| `allowBlackboxOracle` | `false` | Zero unverified blackbox oracles anywhere in the elaboration or CEC pipeline. |
| `alwaysOnCtsNets` | `3` | `ZCTSNET_22`, `ZCTSNET_24`, `ZCTSNET_26` clock-tree synthesis always-on ties. |
| `tiedLowCtsPins` | `2` | `cts0`, `cts1` tied-low CTS pins. |
| `clockDomainCount` | `5` | Independent tick enables (`ClockTicks5`): `8,853 aclk↑` + `1,362 always_on↑` + `1,248 aclk↓` + `84 tck↑` + `1 tck↓` = `11,548` FF. |
| `functionalTestSeVal` | `0#1` | Functional mode (`test_se = 0`), disabling DFT scan shift. |
| **Reset-domain partition** | `10,335 + 1,210 + 3` | `10,335` sync/no-reset + `1,210` `D-MB-CDN` async-clear (`713` crossbar + `2×248` adapters + `1` `fdreCosim`) + `3` `SDFSNQOPPSBD` async-set (`wSelectNew` on M0/M1/M2), preserving all `38` sync-only crossbar arbiter flops. |

### 2.3 Formal Multi-Cycle `TraceEquiv` Bridge (`TraceEquivCore.lean` → `Baochip1xAudit.lean` → `AuditStatement.lean`)

- `BaochipVerify.TraceEquivCore.traceEquiv_of_singleStepEquiv`: kernel-checked inductive theorem lifting any single-step bijective equivalence (`SingleStepEquiv`) to arbitrary-length multi-cycle `TraceEquiv`.
- `BaochipVerify.Invariants.Baochip1xAudit.qBaochip1xSiliconWrap_traceEquiv_of_singleStep` & `qBaochip1x_functional_traceEquiv`: instantiate `TraceEquiv` on the `11,548`-FF `Baochip1xState` (with `hasNoPadding = true`), proving that for **every** arbitrary netlist power-on state `a0` (including `.undef`), a matching Quartz initial state `q0` exists (`qBaochip1x_exists_related_quartzInit`) and all states and outputs match at every cycle `t`.
- `BaochipArch.Baochip1x.qBaochip1xSiliconWrap_functional_transparent`: proves that at `testSe = 0#1 ∧ ClockTicks5.allActive`, `qBaochip1xSiliconWrap.stepFn = qBaochip1x.stepFn` identically.

### 2.4 Native/JIT CEC Engine, Bijective `RMap` & Negative-Control Mutants

- **Full-chip AIG sizes (`baochip1x_whole_cec_summary.json`):** `91,956` silicon impl ANDs vs `210,927` Quartz gold ANDs; `bijective_rmap_11548 = true`.
- **Positive shards (`52 / 52` `rc=20 EQUIVALENT`):** `31` non-Mul1 FF shards + `5` Mul1 (`4× 16×16` partial-product lanes via `cec_hyb_cli --art-cut` + enable shell) + `16` PO shards covering all `2,319` connected POs (plus `63 / 63` V1 baseline covering all `3,166` POs including unconnected/DFT-tied pins).
- **Negative-control mutants (`6 / 6` `rc=10 COUNTEREXAMPLE` in `Baochip1xWholeCec`):**
  1. `mut1_vex_to_xbar_dbus` (VexCore → Crossbar DBus wiring)
  2. `mut2_soc_to_vex_irq` (SoC → VexCore `cpuIrq` wiring)
  3. `mut3_vex_to_cache_sram` (VexCore → 16× Cache SRAM command wiring)
  4. `mut4_wfi_to_sleep_req` (VexCore `inWfi` → `IdleSleep` → `sleep_req` PO)
  5. `mut5_dbg_rst_to_sync` (VexCore `dbgResetOut` → `DebugResetSync` → `vexReset`)
  6. `mut6_po_only_ibus` (PO-only `ibus_axi` mutation proving PO cones are genuinely checked)
- **Full Native CEC Ledger (`AuditStatement.verifiedNativeCecSuites_all_passed`):** `11` suites, `176 / 176` positive + `47 / 47` mutants = **`223 / 223` PASS**.

### 2.5 Explicit `AuditCaveats` (4 Confirmed Taped-Out Silicon Quirks)

Recorded verbatim in `BaochipVerify.TraceEquivCore.canonicalAuditCaveatList` and re-exported in `AuditStatement.lean`:
1. **`NoAesMemStall`**: No MEM-stage stall while an AES op occupies MEM (`aes.romOut` has unconditional reload `.en(1'h1)`).
2. **`NoIoAtomics`**: No AMO or unreserved `LR.W` targeting IO-PMA addresses.
3. **`TlbSingleHitDiscipline`**: `SFENCE.VMA` required before overlapping page-size remaps; valid L0 leaf PTEs.
4. **`SiliconCsrSemantics`**: Silicon-exact `MPRV`/`SUM`/RO-CSR/PTE-A/D/`xtval`/`xtvec`/`mepc[0]`/`sepc[0]`/`MSIP`/`MTIP`/`sie`-`sip`/`LRSC`/`b_resp` behavior.

---

## 3. Clean ISA-Proof-Ready Architecture (`BaochipArch/`)

`BaochipArch.Baochip1x` imports **zero legacy V1 RTL modules** and contains **zero mutants or stubs** (all negative controls live exclusively in `BaochipArch/Cec/*`). Every module uses `camelCase`, `quartz_struct!`, totalized `quartz_enum!`s (`Types.lean`), `.array` (`QVec`) collections, explicit top-level `rst : .bool`, and modular `FastWf.QFnsRel.bindClosed` `.Wf` proofs.

### 3.1 Core Infrastructure & Top-Level Composition

| File | LOC | Owned FF | Role |
| :--- | ---: | ---: | :--- |
| `BaochipArch/FastWf.lean` | 449 | — | Shared `bindQFns`, `QFnsRel.bindClosed`, unified `fast_quartz_wf`, 9 register/array combinators |
| `BaochipArch/Baochip1x.lean` | 591 | **11,548** | Closed-loop 4-phase whole-chip composition (`qBaochip1x`, `qBaochip1xSiliconWrap`, `ClockTicks5`, `16×` cache SRAM array stepper) |
| `BaochipArch/CellLibAudit.lean` | 250 | — | 6 pinned SHA-256 digests, `114 + 12` TSMC cell inventory, 13 truth-table theorems |
| `BaochipArch/AuditStatement.lean` | 267 | — | Minimal-TCB top-level auditor entrypoint & `51`-theorem compile-time `Lean.collectAxioms` gate |

### 3.2 `VexRiscvAxi4` Core (`BaochipArch/VexRiscv/*` — `4,625` FF)

| File | LOC | Owned FF | Role |
| :--- | ---: | ---: | :--- |
| `VexRiscv/Types.lean` | 267 | — | All `17` totalized bijective `quartz_enum!`s (`toQ_ofQ`, `hasNoPadding = true`) |
| `VexRiscv/Decode.lean` | 703 | 0 | Combinational RVC 16→32 decompressor & RV32IMAC+Zkn+Sv32+Zicsr decoder |
| `VexRiscv/PipeArb.lean` | 247 | 0 | 4-stage pipeline arbitration, WB commit evaluator, jump priority mux |
| `VexRiscv/Fetch.lean` | 443 | 120 | `FetchState` (`68`) + `DecompState` (`52`), RVC stitcher, `qNextPc` |
| `VexRiscv/StageRegs.lean` | 360 | 508 | `ExStage` (`169`) + `MemStage` (`221`) + `WbStage` (`116`) + `PtwDbusShare` (`2`) |
| `VexRiscv/RegFile.lean` | 317 | 1,063 | `bootX0Clr` (`1`) + `wbBuf` (`38`) + `regFile` (`1,024`), 4-tier operand forwarding |
| `VexRiscv/AluBranchShift.lean` | 239 | 0 | `SrcPlugin`, `IntAlu`, `BranchUnit`, 2-stage shifter, `MemResultMux` |
| `VexRiscv/MulDiv.lean` | 330 | 352 | `DivRegs` (`136`) + `MulStage1` (`132`, 4 explicit `16×16` lanes) + `MulWb` (`84`) |
| `VexRiscv/AesZkn.lean` | 290 | 64 | `romOut` (`32`, unconditional reload) + `m2wCalc` (`32`), GF($2^8$) SBox/InvSBox |
| `VexRiscv/CsrTrap.lean` | 932 | 709 | Privileged M/S/U CSR file, trap delegation, WFI, `mepc`/`sepc`, `satp` |
| `VexRiscv/Mmu.lean` | 581 | 831 | Sv32 2-level PTW & ITLB/DTLB (`4`-entry CAMs) + PMA `isIoRange` |
| `VexRiscv/CacheCommon.lean` | 305 | — | Shared 4-way cache tag/index/hit/PLRU helpers |
| `VexRiscv/ICache.lean` | 384 | 114 | 4-way ICache controller, line loader, 128-cycle post-reset flush |
| `VexRiscv/Lsu.lean` | 219 | 0 | Load sign/zero-extension & store byte-lane alignment |
| `VexRiscv/DataCache.lean` | 502 | 264 | 4-way write-through/allocate DCache, LR/SC reservation, AMO/IO path |
| `VexRiscv/DbusAxi.lean` | 281 | 188 | AXI4 master bridge, 2-way `StreamFork2`, W-before-R ordering fence |
| `VexRiscv/Debug.lean` | 808 | 412 | `DebugAclk` (`327`, incl. 36-FF `DebugInject`) + `JtagTckPos` (`84`) + `JtagTckNeg` (`1`) |
| `VexRiscv/Core.lean` | 847 | **4,625** | 4-wave acyclic `stepCpuAclk` (`4,213` FF) + 4 tick-free domain steppers + `qVexRiscvCore` |

### 3.3 `cram_axi` SoC (`BaochipArch/Soc/*` — `5,803` FF SoC + `1,120` FF Vex Cache SRAM Wrappers)

| File | LOC | Owned FF | Role |
| :--- | ---: | ---: | :--- |
| `Soc/AddrMap.lean` | 186 | 0 | Disjoint M0/M1/M2/DECERR apertures, PMA `isIoRange`, CSR bridge tag `0x3800` |
| `Soc/AxiTypes.lean` | 356 | 0 | Canonical AXI4 / AXI4-Lite channel structs & enums |
| `Soc/AxiFabric.lean` | 939 | 1,250 | `1→3` AXI4 crossbar (`754` FF) + `2×` AXI4→AXI4-Lite adapters (`2×248` FF) |
| `Soc/SramWrappers.lean` | 273 | 1,249 | Parametric `qRam1w1rsV2` (`18×` = `1,248` `aclk↓` FF: `1,120` cache + `128` mailbox) + `qFdreCosimV2` (`1` FF) |
| `Soc/CsrBus.lean` | 598 | 21 | Shared `21`-FF AXI4-Lite → CSR bridge, `CsrTxn`, `stepReadBankTable`, `EventMgr` |
| `Soc/Cdc.lean` | 297 | — | Dual-clock `MultiReg` (`14×1b` + `2×64b`) CDC synchronizers |
| `Soc/IrqMap.lean` | 86 | 0 | `20`-bank `irq_remap0..19` crossbar & `25`-line `{0..23, 30}` IRQ map |
| `Soc/IrqArray.lean` | 192 | 2,600 | `20×` dual-clock IRQ banks (`98 aclk↑ + 32 aon↑` = `130` FF each, co-owning `readBank`) |
| `Soc/Mailbox.lean` | 509 | 250 | Host `mailbox` + client `mbClient` endpoints, `SyncFifo`, `AbortFsm`, loopback |
| `Soc/TicktimerSusres.lean` | 344 | 926 | `ticktimer` + `susres` + `16×` CDC multiregs (`238 aclk↑ + 688 aon↑`) |
| `Soc/Timers.lean` | 252 | 265 | `cramsoc_timer` (`168` FF) + dual-clock `d11ctime` (`64 aclk↑ + 33 aon↑` = `97` FF) |
| `Soc/CoreUser.lean` | 215 | 219 | 8-entry `.array` ASID→user CAM, 1-hot-complement encoder (`0x18/0x24/0x42/0x81`), `protect` |
| `Soc/SysCtrl.lean` | 300 | 143 | `idleSleep` (`13` FF), `resetStatus` (`64` FF), `debugResetSync` (`2` FF), `csr_wtest` (`64` FF) |
| `Soc/CsrSubsys.lean` | 530 | 4,424 | Complete dual-clock CSR subsystem (`3,062 aclk↑ + 1,362 aon↑`) |
| `Soc/CramAxiSoc.lean` | 576 | **5,803** | Closed-loop 3-domain SoC (`4,313 aclk↑ + 1,362 aon↑ + 128 aclk↓`), exact async-reset overlay |

---

## 4. Verification & Specification Layer (`BaochipVerify/`)

All `23` modules in `BaochipVerify/` (`13,200+` LOC, **`515+` kernel-checked theorems**) compile strictly `<= std3` with `0` `sorry` and `0` `native_decide`:

| Module | LOC | Theorems | Scope |
| :--- | ---: | ---: | :--- |
| `BaochipVerify/QuartzSimp.lean` | 324 | 59 | Reusable `QExpr`/`QEExpr`/`QPath` denotational simplification library |
| `BaochipVerify/TraceEquivCore.lean` | 384 | 8 | Minimal-TCB `SingleStepEquiv → TraceEquiv` engine, power-on state bijections, `AuditCaveats` |
| `BaochipVerify/SramModel.lean` | 379 | 14 | Plain-Lean 1W1RS SRAM model (RDW nondeterminism), `CacheRams16`, `ChipRams18`, ATPG erasure |
| `BaochipVerify/Invariants/Rv32IsaSpec.lean` | 507 | 15 | Plain-Lean RV32IMAC + Zkn + Zicsr + Sv32 architectural ISA reference spec |
| `BaochipVerify/Invariants/CoreInv.lean` | 356 | 8 | `CoreWithRams`/`ChipWithRams`, `CoreInvBundle`, `coreMultiStep_refines_rv32`, `netlistTrace_refines_rv32_of_traceEquiv` |
| `BaochipVerify/Invariants/CoreBridge.lean` | 360 | 6 | `qVexRiscvCore_debugIdle_decouples_cpu`, 16-RAM composition, `Core` `TraceEquiv` |
| `BaochipVerify/Invariants/SocBridge.lean` | 424 | 11 | `CramAxiSoc` domain quiescence, async-reset preservation, SoC `TraceEquiv` |
| `BaochipVerify/Invariants/Baochip1xAudit.lean` | 319 | 6 | Whole-chip `11,548`-FF `TraceEquiv`, `1,248`-FF ATPG erasure, `48`-theorem axiom gate |
| `BaochipVerify/Specs/RtlBridgeSpecs.lean` | 456 | 19 | Live-`qRam1w1rsV2_functional_transparent` & `qRam1w1rsV2_obs_irrelevant` (all 18 macros) |
| `BaochipVerify/Specs/DatapathIsaSpecs.lean` | 648 | 13 | Live-`AluBranchShift`/`MulDiv`/`AesZkn` → `Rv32IsaSpec` proofs |
| `BaochipVerify/Specs/CoreUnitsSpecs.lean` | 940 | 41 | Live-`Decode`/`Fetch`/`PipeArb`/`StageRegs`/`RegFile`/`ICache`/`DataCache`/`DbusAxi` specs |
| `BaochipVerify/Specs/DecodeSpecs.lean` & `DecodeSpec.lean` | 1,478 | 55 | RVC decompressor & RV32 decoder exact ISA specification proofs |
| `BaochipVerify/Specs/DatapathSpecs.lean` | 1,439 | 79 | ALU, branch, shift, 4-lane Mul, restoring Div, GF($2^8$) AES-Zkn specs |
| `BaochipVerify/Specs/PipeArbFetchRegSpecs.lean` | 408 | 14 | 4-stage hazard/stall/flush, RVC stitcher, x0 protection & 4-tier forwarding |
| `BaochipVerify/Specs/CsrMmuSpecs.lean` & `CsrMmuSpecs.lean` | 2,548 | 82 | Live-privileged CSR, trap delegation, Sv32 PTW/TLB & PMA proofs |
| `BaochipVerify/Specs/CacheSpecs.lean` | 365 | 8 | ICache/DCache post-reset 128-cycle flush, hit/miss & RDW-discard invariants |
| `BaochipVerify/Specs/DebugSpecs.lean` & `DebugDbusSpecs.lean` | 869 | 24 | `DebugIdle` decoupling, JTAG TAP 16-state FSM, `DbusAxi` W-before-R fence |
| `BaochipVerify/Specs/AxiFabricSpecs.lean` | 306 | 8 | Disjoint M0/M1/M2 routing, adapter `HwInv`, crossbar async-reset preservation |
| `BaochipVerify/Specs/SocDatasheetSpecs.lean` & `SocUnitsSpecs.lean` | 1,196 | 46 | SoC datasheet specs, inductive **`SyncFifo` RDW-freedom (`syncFifo_ramCmd_no_rdw`)**, `CoreUser` Hamming-distance ≥ 2, timers/IRQ/SysCtrl |

---

## 5. Exact One-Command Reproduction Instructions

Run all commands from the `baochip_quartz` directory using bounded `systemd-run` memory/thread limits:

### 5.1 Verify the Entire Lean Formal Proof & Axiom-Audit Stack (`0` warnings, `<= std3`)

```bash
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=2 \
  lake build BaochipArch.CellLibAudit BaochipArch.Baochip1x \
             BaochipVerify.Invariants.Baochip1xAudit BaochipArch.AuditStatement
```

Expected output includes:
- `[AUDIT] All 48 Baochip1xAudit whole-stack theorems verified !isUnsafe & <= std3`
- `[AUDIT] All 51 AuditStatement whole-stack theorems verified !isUnsafe & <= std3`

### 5.2 Re-Run Whole-Chip & Subsystem Native Silicon CEC Suites

```bash
# 1. Whole-Chip Closed-Loop CEC (11,548 FF + 2,319 connected POs + 6 mutants -> 58/58 PASS, ~3.3 min)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=2 \
  lake env lean --run BaochipArch/Cec/Baochip1xWholeCec.lean

# 2. VexRiscvCore Closed-Loop CEC (4,625 FF + 1,077 POs + 6 mutants -> 32/32 PASS, ~31 s)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=2 \
  lake env lean --run BaochipArch/Cec/VexCoreWholeCec.lean

# 3. CramAxiSoc Closed-Loop CEC (5,803 FF + 663 POs + 6 mutants -> 27/27 PASS)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=2 \
  lake env lean --run BaochipArch/Cec/CramAxiSocCec.lean
```

### 5.3 Verify Pinned SHA-256 Digests Against Disk

```bash
sha256sum ../vex-redacted-clean.v Cells/tsmc_seq_wrappers.v \
          Cells/tsmc_seq_wrappers_vendor_sync.v StdCells51.lean \
          ../vex-sim/lib/netlist/stdcells_rtl.v ../vex-sim/lib/netlist/mbdff.v
```
