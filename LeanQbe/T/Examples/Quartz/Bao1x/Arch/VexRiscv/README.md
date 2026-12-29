# Baochip-1x `VexRiscvAxi4` Core Quartz Model (`LeanQbe/T/Examples/Quartz/Bao1x/Arch/VexRiscv`)

This directory (`18` Lean 4 modules, `7,770` LOC) is the hand-written Quartz RTL specification of
the Baochip-1x `VexRiscvAxi4` processor core (`RV32IMAC` + `Zicsr` + `Zifencei` + `Zknd`/`Zkne`
AES + `Sv32` MMU + IEEE 1149.1 JTAG/Debug). Every file in this directory is pure Tier-0 Lean
(`<= std3`, zero `sorry`) containing only executable PHOAS RTL definitions, well-formedness (`.Wf`)
proofs, and bit-width / zero-padding accounting lemmas.

---

## Silicon Flip-Flop Correspondence (`4,625` FF)

The top-level core state `Core.VexCoreState` is proved to have zero padding
(`VexCoreState.hasNoPadding = true`) and exactly `4,625` flip-flop bits
(`Core.vexCoreState_exact_4625`), matching the physical flip-flop inventory of `VexRiscvAxi4`
inside taped-out `cram_axi`
([`vex-labeled-redacted-clean.v`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v),
`9,602,800` bytes, SHA-256 `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`)
across three clock domains:

| Clock Domain | State Type | Sub-unit Breakdown | Flip-Flops |
| :--- | :--- | :--- | ---: |
| `aclk` (`posedge`) | `CpuAclkState` | `fetch` (`68`) + `decomp` (`52`) + `stages` (`508`) + `regFile` (`1,063`) + `mulDiv` (`352`) + `aesZkn` (`64`) + `csrTrap` (`709`) + `mmu` (`831`) + `icache` (`114`) + `dcache` (`264`) + `dbusAxi` (`188`) | `4,213` |
| `aclk` (`posedge`) | `Debug.DebugAclkState` | Debug bus / halt / step / inject (`36` FF `DebugInject`) | `327` |
| `tck` (`posedge`) | `Debug.JtagTckPosState` | JTAG TAP controller, IR/DR shift registers, CDC source | `84` |
| `tck` (`negedge`) | `Debug.JtagTckNegState` | JTAG `tdoReg` | `1` |
| **Total** | **`VexCoreState`** | `4,213 + 327 + 84 + 1` | **`4,625`** |

The `16` cache SRAM wrappers (`1,120` `aclk↓` wrapper flip-flops plus the cut `rdram*` arrays:
`4 × 512×64` ICache banks, `4 × 128×22` ICache tags, `4 × 128×22` DCache tags, `4 × 1024×32Mask4`
DCache data) sit outside `qVexRiscvCore` and are composed with it in
[`../Baochip1x.lean`](../Baochip1x.lean).

---

## Pipeline Structure (`Core.lean`)

`VexRiscvAxi4` is a 5-stage in-order pipeline (Fetch, Decode, Execute, Memory, WriteBack). To avoid
combinational cycles and support modular flattening without inlining child kernels,
[`Core.lean`](Core.lean) factors the `aclk↑` CPU core into a tick-free 4-wave acyclic step
`stepCpuAclk` (`4,213` FF), wrapped by `qVexRiscvCore` (`4,625` FF) with per-domain tick gating
(`qRegEn` on `tickAclkPos`, `tickTckPos`, `tickTckNeg`):

1. **Wave 1 (State-Only / Early Views):** `dbusAxiFullOut`, `debugAclkMooreOut`,
   `csrTrapEarlyMod`, `mmuLookup`.
2. **Wave 2 (Stage Combinational):** `icacheLookupFn`, `rvcDecomp` / `rvcStitcher`, `rv32Decode`,
   `dcacheWbCombMod`, `srcPluginFn`, `intAluFn`, `branchUnitFn`, `shiftStage1Fn`,
   `memResultMuxFn`, `lsuStoreAlignMod`, `wbStageCombFn`, `csrRmwMod`.
3. **Wave 3 (Arbitration & Commit):** `wbCommitEval`, `resolveOperand`, `fourStageArb`, `jumpArb`,
   `nextPcFn`.
4. **Wave 4 (Per-Unit Next-State & Outputs):** Next-state updates for all `11` `CpuAclkState`
   sub-records (with explicit top-level `rst`), plus external `VexCoreOut` and `DebugCoreTapIn`.

---

## Module Inventory (`18` Modules)

| Module | LOC | State FFs | Role |
| :--- | ---: | ---: | :--- |
| [`Types.lean`](Types.lean) | `226` | `0` | Shared architectural enums (`PrivMode`, `AluCtrl`, `BranchCtrl`, `EnvCtrl`, etc.) and cross-unit record types. |
| [`Decode.lean`](Decode.lean) | `611` | `0` | RV32C 16-bit decompressor (`rvcDecomp`), instruction legality (`rv32Legal`), and control decoder (`rv32Decode`). |
| [`Fetch.lean`](Fetch.lean) | `346` | `120` | Fetch PC logic (`FetchState`, `68` FF), IBus response classification, and RVC instruction stitcher (`DecompState`, `52` FF). |
| [`StageRegs.lean`](StageRegs.lean) | `333` | `508` | Pipeline stage registers across Decode/Execute/Memory/WriteBack (`PipeStagesState`). |
| [`PipeArb.lean`](PipeArb.lean) | `244` | `0` | 4-stage stall/flush arbitration (`fourStageArb`), WriteBack commit evaluation (`wbCommitEval`), and jump priority (`jumpArb`). |
| [`RegFile.lean`](RegFile.lean) | `281` | `1,063` | `x0`–`x31` architectural register file, hazard bypass (`resolveOperand`), and WriteBack mux (`wbStageCombFn`). |
| [`AluBranchShift.lean`](AluBranchShift.lean) | `259` | `0` | Source operand mux, integer ALU, branch comparator, 2-stage barrel shifter, and memory-stage result mux. |
| [`MulDiv.lean`](MulDiv.lean) | `319` | `352` | RV32M 3-stage `MulPlugin` (`132`-FF `MulStage1` partial products, `4 × 16×16` lanes) and iterative `DivPlugin`. |
| [`AesZkn.lean`](AesZkn.lean) | `283` | `64` | RV32 `Zknd`/`Zkne` AES-Zkn accelerator (`romAddrFn`, `qRomSeq`, `aesPostFn`). |
| [`CsrTrap.lean`](CsrTrap.lean) | `984` | `709` | Privileged CSR file (`590` FF `CsrFile` across `37` named `CsrId`s + `119` FF `CsrMicro`), interrupt priority, and trap/`MRET`/`SRET` state machine. |
| [`Mmu.lean`](Mmu.lean) | `559` | `831` | Sv32 MMU: ITLB, DTLB, page-table walker (PTW), and permission/fault logic. |
| [`CacheCommon.lean`](CacheCommon.lean) | `254` | `0` | Shared 4-way cache tag comparison, way selection, and replacement helpers. |
| [`ICache.lean`](ICache.lean) | `328` | `114` | 4-way instruction cache controller (`icacheLookupFn`, `icacheNextFn`) and refill loader. |
| [`Lsu.lean`](Lsu.lean) | `239` | `0` | Combinational load/store alignment, byte-mask generation, misalignment checks, and RV32A AMO ALU kernels. |
| [`DataCache.lean`](DataCache.lean) | `497` | `264` | 4-way 16 KiB write-through data cache controller, `cflush.d.l1`, and 1-bit `lrScReserved` tracking. |
| [`DbusAxi.lean`](DbusAxi.lean) | `263` | `188` | Data-bus AXI4 master bridge and write buffer (`dbusAxiMooreOut`, `dbusAxiFullOut`, `dbusAxiNext`). |
| [`Debug.lean`](Debug.lean) | `765` | `412` | 3-clock-domain Debug/JTAG subsystem (`327` `aclk↑` + `84` `tck↑` + `1` `tck↓`). |
| [`Core.lean`](Core.lean) | `979` | (`4,625`) | Top-level composition (`stepCpuAclk`, `qVexRiscvCore`), `vexCoreState_exact_4625`, `stepCpuAclk_wf`, `qVexRiscvCore_wf`. |

---

## Where Properties Are Proved

This directory itself proves only PHOAS well-formedness (`*_wf`) and exact state-bit accounting
(`vexCoreState_exact_4625`). Behavioral, security, and equivalence theorems live in downstream
directories:

- **Unit specifications (`../../Verify/Specs/`):** Local functional specs for decode
  (`DecodeSpecs`, `Rv32DecodeRef`), integer/M/A datapath (`DatapathIsaSpecs`, `Rv32DatapathRef`),
  pipeline stages and arbitration (`CoreStageSpecs`, `CoreUnitsSpecs`, `PipeArbFetchRegSpecs`),
  CSR/MMU (`CsrMmuSpecs`), caches (`CacheSpecs`), debug (`DebugSpecs`), and RTL bridges
  (`RtlBridgeSpecs`).
- **Core & chip invariants and local RV32 refinement (`../../Verify/Invariants/`):**
  `CoreBridge` decouples `qVexRiscvCore` from JTAG/Debug under `DebugIdle` and couples the `16`
  cache SRAMs (`CacheRams16`); `CoreInvConcrete` / `CoreInvPreservation` prove 10-unit invariant
  preservation; `CoreRefinesStep` and `CoreRefinesDispatch` prove 9-way single-step and multi-step
  refinement to `Rv32IsaSpec.Rv32Trace`; `Baochip1xRefinesRv32` lifts this to `11,548`-FF
  `qBaochip1xSiliconWrap`.
- **`Kraken.RISCV` refinement, constant-time, and compiled execution
  ([`../../Verify/KrakenRefines/README.md`](../../Verify/KrakenRefines/README.md)):**
  Milestone 3 (`CoreRefinesKraken`, `Baochip1xRefinesKraken`) refines `Kraken.RISCV.byteStep1
  .rv32im`; `CT-2`/`CT-3` prove constant-time lockstep refinement and compiled execution theorems
  depending only on Lean's standard three axioms (`<= std3`) and the hardware/SRAM model (with
  `Kraken.RISCV` and the RV32 compiler eliminated from exported theorem statements);
  `MMode/` extends this with M-mode CSR coupling and per-instruction `boot0` bridges
  ([`../../Verify/Boot0/README.md`](../../Verify/Boot0/README.md)).
- **Gate-level netlist equivalence ([`../../Netlist/README.md`](../../Netlist/README.md)):**
  `Netlist/QuartzWordCerts/Vex{Comb,Seq}.lean` lower all `VexRiscv` kernels into the `62`-module
  `W2AG` v1 package (`baochip1xModWordPkg_sound`, `<= std3`), which is checked against
  `vex-labeled-redacted-clean.v` in `tier1/Bao1xNetlist/LiveWholeChip.lean` (including algebraic
  verification of the `132`-FF `MulStage1` multiplier lanes via `AriscaWasmX64`).

---

## Assumptions, Cuts, and Limitations

1. **Cut cache SRAMs:** The `16` cache SRAM arrays (`rdram512x64`, `rdram128x22`, `rdram1kx32`)
   are external to `qVexRiscvCore`. Behavioral proofs couple them via the synchronous RAM model in
   [`../../Verify/SramModel.lean`](../../Verify/SramModel.lean) (`CacheRams16`).
2. **Confirmed silicon quirks modeled faithfully ([`../../Verify/AuditCaveats.lean`](../../Verify/AuditCaveats.lean)):**
   `Arch/VexRiscv/` models the taped-out silicon behavior rather than an idealized RISC-V spec:
   - `AesZkn.lean`: `aes.romOut` reloads unconditionally (`NoAesMemStall` caveat).
   - `DataCache.lean` / `Lsu.lean`: 1-bit addressless `lrScReserved` is not cleared on traps;
     write `b_resp` bus errors are unobservable (`NoIoAtomics`, `SiliconCsrSemantics`).
   - `Mmu.lean`: TLB refill does not evict pre-existing overlapping ways and PTE A/D bits are
     ignored (`TlbSingleHitDiscipline`, `SiliconCsrSemantics`).
   - `CsrTrap.lean`: `sstatus` exposes `MPRV`, ITLB applies `SUM`, RO-CSR read-modify-writes do not
     trap, `xtval` captures `inst` on exec exceptions and `pc[31:2]++00` on fetch faults, `xtvec`
     is direct-only, `mepc[0]`/`sepc[0]` are writable (cleared in `pcReg`), `mip.MSIP` is a 1-cycle
     pulse and `mip.MTIP = 0`, and `sie`/`sip` are not masked by `mideleg`.
3. **Debug/JTAG exclusion in ISA proofs:** Functional ISA refinement theorems (`CoreRefinesDispatch`,
   `CoreRefinesKraken`, `CoreMModeRefines`) assume `DebugIdle` / `DebugAclkIdle` (no active JTAG
   halt or instruction injection).
4. **Scope of `Kraken.RISCV` refinement vs. local specs:** While `Arch/VexRiscv/` models S-mode,
   U-mode, `Sv32` MMU, `Zknd`/`Zkne`, and interrupts (and `Verify/Specs/` + `Verify/Invariants/`
   cover them locally against `Rv32IsaSpec`), the multi-cycle `Kraken.RISCV` pipeline refinement in
   `KrakenRefines/` is restricted to bare M-mode RV32IM on the M2 aperture (`MMode/` adds
   standalone per-instruction unit bridges for `Zicsr`, M-mode traps, `MRET`, RVC, and M0/M1 MMIO).
5. **Clock domains:** `aclk↑`, `tck↑`, and `tck↓` are modeled as independent boolean tick enables;
   CDC metastability and electrical timing are outside the RTL model.

---

## Building

```bash
lake build LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
```
