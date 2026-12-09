# Baochip-1x Hardware Verification Architecture, Semantics & Correctness Statements

*Target audience: Lean 4 experts experienced in RTL / gate-level hardware design, with no prior context about this codebase.*

This document explains how `LeanQbe/T/Examples/Quartz/Bao1x/` models the taped-out **Baochip-1x** SoC (`cram_axi`, **11,548 physical flip-flops** across a 5-stage RV32IMAC+Zkn+Sv32 `VexRiscvAxi4` core, AXI4 fabric, 18 cut SRAM macro wrappers, and dual-clock CSR peripherals) in a deeply embedded Lean 4 hardware DSL (**Quartz**), connects that architectural model to the post-synthesis gate-level Verilog netlist (`vex-redacted-clean.v`) via a minimal-TCB equivalence chain, and layers behavioral SRAM models, microarchitectural invariants, and ISA/datasheet specifications on top.

---

## 1. End-to-End Architecture & Trust Boundary

The `LeanQbe/T/Examples/Quartz/Bao1x/` subtree is split cleanly into three layers with strictly one-way dependencies:

```mermaid
flowchart TD
  NL["Gate-Level Netlist: cram_axi (vex-redacted-clean.v)<br/>11,548 FFs, 5 clock domains, 18 cut rdram* SRAM macros"]
  CL["Silicon/CellLibAudit.lean<br/>6 pinned SHA-256 digests + 114 TSMC 22ULP cells + 12 wrappers"]
  ELAB["Multi-Clock Netlist Elaborator → AigerSeq<br/>(I=4,358, L=11,548, O=3,166, 0 uncut blackboxes)"]

  ARCH["Bao1x/Arch/* (37 files, 15,739 LOC)<br/>Pure Quartz RTL + PHOAS .Wf proofs only"]
  WRAP["qBaochip1xSiliconWrap (11,548 FF)<br/>5-domain ClockTicks5 + async-reset overlay + test_se=0"]
  FUNC["qBaochip1x (11,548 FF) & stepCpuAclk (4,213 FF)<br/>Functional tick-free RTL + 4-wave acyclic CPU DAG"]

  CEC["Bao1x/Silicon/* (18 Lean files + 2 .v wrappers + fetch_netlist.sh)<br/>Bijective RMap (11,548/11,548) + 16-way Native CEC<br/>(cec_pair_fd_cli / cec_hyb_cli --art-cut)"]

  VER["Bao1x/Verify/* (21 files, 11,149 LOC)<br/>Quartz/Backend/TraceEquiv, SramModel (18 behavioral RAMs),<br/>CoreBridge/SocBridge, RV32IMAC+Zkn+Sv32 & SoC Specs"]
  AUD["Silicon/AuditStatement.lean & Verify/Invariants/Baochip1xAudit.lean<br/>Minimal-TCB Entrypoint + audit_axioms Gate (<= std3)"]

  NL --> ELAB
  CL --> ELAB
  ARCH --> WRAP
  FUNC --> WRAP
  WRAP -- "Single-step miter<br/>(bijective RMap)" --> CEC
  ELAB -- "Single-step miter" --> CEC
  CEC -- "SingleStepEquiv certificate" --> VER
  WRAP -- "Functional transparency<br/>(test_se=0, allActive)" --> FUNC
  FUNC --> VER
  VER --> AUD
  CL --> AUD
```

**Separation of concerns:**
- **`Bao1x/Arch/`** (`37` Lean files, `15,739` LOC) contains **only** the executable Quartz hardware description, dimension/zero-padding proofs, and PHOAS well-formedness (`.Wf`) / compositional unfolding (`stepFn_eq`) / clock-quiescence lemmas. Zero proofs of ISA semantics, zero netlist parsers, zero mutants, and zero stubs live in the RTL modules.
- **`Bao1x/Verify/`** (`21` Lean files, `11,149` LOC, `407` theorems) contains all mathematical specifications, behavioral SRAM models (`SyncRam1w1rs` — strictly outside CEC), `AuditCaveats`, inductive invariants, single-step → multi-cycle trace-equivalence bridges (building on `LeanQbe.T.Examples.Quartz.Backend.TraceEquiv`), and `Baochip1xAudit.lean`.
- **`Bao1x/Silicon/`** (`18` Lean files, `17,050` LOC, plus `Cells/tsmc_seq_wrappers*.v` and `fetch_netlist.sh`) contains the TSMC 22ULP cell library & `CellLibAudit.lean`, direct-to-silicon Combinational Equivalence Checking (CEC) harnesses, mechanical path-based register-map (`RMap`) builders, negative-control wiring mutants, and `AuditStatement.lean`. All Lean code builds by default without `vex-redacted-clean.v` on disk; live CEC runners read the external netlist from `BAOCHIP_NETLIST_DIR`.
- **Kernel & axiom hygiene:** Every theorem across `Arch/`, `Verify/`, and `Silicon/` is checked via `LeanQbe`'s `audit_axioms` tool (`<= std3`: `propext`, `Classical.choice`, `Quot.sound` only; `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` custom axioms, `0` unsafe declarations, `0` warnings).

---

## 2. Quartz Semantics (Deep Embedding & Operational Model)

### 2.1 Types, Value Representation & Bit-Packing
Quartz is a strongly typed, bit-precise, deeply embedded PHOAS hardware language (`LeanQbe/T/Examples/Quartz/Syntax.lean`):

```lean
inductive QType where
  | bits   : Nat → QType                          -- BitVec n  (.bool := .bits 1)
  | pair   : QType → QType → QType                -- α × β
  | either : QType → QType → QType                -- α ⊕ β (1-bit tag + padded payload)
  | struct : String → List (String × QType) → QType  -- right-nested tuple ending in Unit
  | array  : QType → Nat → QType                  -- QVec α n (length-indexed cons vector)
```

- **`QType.interp : QType → Type`** maps each hardware type to its pure Lean semantic type (`BitVec n`, `Prod`, `Sum`, right-nested `Prod`/`Unit`, `QVec`).
- **`QType.size : QType → Nat`** computes the exact physical wire/flip-flop bit-width.
- **`QType.hasNoPadding : QType → Bool`** holds iff no `.either` sum introduces unused padding bits — guaranteeing that **`QType.pack : t.interp → BitVec t.size`** and **`QType.unpack : BitVec t.size → t.interp`** form an exact bijection:
  - `QType.unpack_pack : ∀ (t : QType) (v : t.interp), t.unpack (t.pack v) = v`
  - `QType.pack_unpack_of_noPadding : t.hasNoPadding = true → ∀ bv, t.pack (t.unpack bv) = bv`
- **Deterministic bit-packing convention (`Quartz/Transform.lean`):**
  - `.struct` / `.pair`: head / `fst` in **HIGH** bits, tail / `snd` in **LOW** bits.
  - `.array t n`: element `0` in **LOW** bits, element `n - 1` in **HIGH** bits.
- **`quartz_enum!` and `quartz_struct!` (`Quartz/Elab/{EnumElab,StructElab}.lean`):** Elaborators generate ordinary Lean `inductive` / `structure` types paired with `qtype`, `toQ`, `ofQ`, and zero-TCB kernel-proved `ofQ_toQ` / `toQ_ofQ` bijections (including non-identity `QVec` fields via `QVec.qvecMap` / `QVec.qvecMap_inv`). All partial-width hardware enums are **totalized** with explicit `reserved*` constructors plus an `.isArch : E → Prop` predicate so `toQ`/`ofQ` is bijective even on arbitrary power-on (`.undef`) bit patterns.

### 2.2 Expressions, Modules & PHOAS Well-Formedness
Quartz separates pure combinational expressions (`QExpr`), ANF let-bound / functional-update expressions (`QEExpr`), shared DAG function telescopes (`QFns`), and clocked sequential modules (`QSeqModule`):

- **Three-tier sharing discipline:**
  1. `QExpr`: linear 1-line leaf operators (`qRegEn`, `qRegRst`, `rvRd`, `rvImm*`).
  2. `QEExpr`: local ANF-shared helpers within a unit.
  3. `QFns` composed via `FastWf.bindQFns`: every architectural sub-unit (`rv32Decode`, `srcPlugin`, `csrTrapEarly`, `mmuLookup`, `fourStageArb`, …) is a closed `QFns` with an independently proved `QFns.Wf`. Parent compositions (`Core`, `CramAxiSoc`, `Baochip1x`) prove `.Wf` in **O(1)** via `QFnsRel.bindClosed` without unfolding sub-modules, while `bindQFns_interp` unfolds semantics cleanly for Lean proofs:
     ```lean
     theorem bindQFns_interp (sub : QFns QType.interp QType.interpFn fa fb)
         (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b) (x : a.interp) :
         (bindQFns sub cont).interp x = (cont sub.interp).interp x
     ```
- **`QSeqModule In State Out`** defines a deterministic next-state / output transition function:
  ```lean
  def QSeqModule.stepFn (m : QSeqModule In State Out) :
      State.interp → In.interp → State.interp × Out.interp
  ```
  with `initState := .undef State` (reflecting uninitialized silicon power-on registers; reset is modeled explicitly as an input `rst : .bool`) and trajectory evaluators `stateAt q0 inputs t` and `outAt q0 inputs t`.
- **Single-source semantics for both proofs and bitblasting:** The exact same PHOAS term `m.step` is both interpreted directly in Lean via `QSeqModule.stepFn` (`var := QType.interp`) and flattened into an AIG (`AigerSeq`) via `fastCompileQSeqToAigSeq` (`var := QSlot`), justified by parametricity (`m.Wf`).

---

## 3. Gate-Level Netlist & Multi-Clock Hardware Semantics

The as-manufactured silicon target is `cram_axi` inside `vex-redacted-clean.v` (pinned by SHA-256). Its physical structure dictates three essential semantic features:

### 3.1 Five Independent Clock-Edge Domains (`ClockTicks5`)
`cram_axi` has 3 physical clock input pins (`aclk`, `always_on`, `jtag_tck`) producing **5 independent `(pin, edge)` sequential domains** across all `11,548` physical flip-flops:

| Clock Domain | Flip-Flops | Hardware Owners |
|---|---:|---|
| `aclk↑` (`tickAclkPos`) | `8,853` | CPU core (`4,213`) + Debug `aclk` (`327`) + AXI4 fabric (`1,250`) + `fdre_cosim` (`1`) + CSR `aclk` logic (`3,062`) |
| `always_on↑` (`tickAonPos`) | `1,362` | Dual-clock peripherals (`irqarray0..19` edge/level logic, `ticktimer`/`susres` + 16 CDC `MultiReg`s, `d11ctime`, `idleSleep`) |
| `aclk↓` (`tickAclkNeg`) | `1,248` | ATPG observability flops (`undftQa`/`undftQb`) inside all `18` `Ram_1w_1rs_*` SRAM wrappers (`1,120` Vex caches + `128` Mailbox) |
| `jtag_tck↑` (`tickTckPos`) | `84` | JTAG TAP FSM + IR/DR shifters + CDC `ToggleSync` source |
| `jtag_tck↓` (`tickTckNeg`) | `1` | JTAG `tdoReg` |
| **Total** | **`11,548`** | Exact match (`baochip1x_exact_11548_flops`) |

Instead of collapsing clocks into a single synchronous clock (which would falsify WFI wakeup where `always_on` ticks while `aclk` is gated, and falsify asynchronous `jtag_tck`), both the netlist elaborator (`elaborateModuleMultiClock` + `ticksToEnables` in `Silicon/SeqBridge.lean`) and `qBaochip1xSiliconWrap` take an unconstrained 5-bit tick vector `ClockTicks5`. At each discrete step, every subset of the 5 clock domains may fire simultaneously or independently.

### 3.2 Three Physical Reset Classes (Including Async-Reset Overlays)
The 11,548 flip-flops partition into three reset classes:
- **`10,335` sync-reset or non-reset flops** (`VexRiscvCore` `4,625`, `CsrSubsys` `4,424`, `18×` `Ram_1w_1rs_*` `1,248`, and `38` arbiter flops inside `axi_crossbar`).
- **`1,210` active-high async-clear (`D-MB-CDN`) flops** in `aclk↑` (`axi_axil_adapter` `248`, `axi_axil_adapter_1` `248`, `axi_crossbar` `713`, `fdre_cosim` `1`).
- **`3` active-high async-set (`SDFSNQOPPSBD`) flops** in `aclk↑` (`axi_crossbar` `wr.masters[0..2].own.wSelectNew := 1`).

When `tickAclkPos = 0 ∧ rst = 1`, `qBaochip1xSiliconWrap` applies the exact `crossbarAsyncRst` + adapter/fdre async-clear overlay, leaving the `38` sync-only arbiter flops, `VexRiscvCore`, `CsrSubsys`, and `18×` SRAM wrappers untouched.

### 3.3 Cut Boundary: 18 SRAM Macros & `test_se = 0`
- **Strictly 18 cut `rdram*` SRAM macros (`allowBlackboxOracle = false`):** `4× rdram512x64` (ICache banks), `4× rdram128x22` (ICache tags), `4× rdram128x22` (DCache tags), `4× rdram1kx32` byte-masked (DCache data), and `2× rdram1kx32` unmasked (Mailbox TX/RX FIFOs). Zero other cells are blackboxed; every SRAM macro's `bb_in` command pins are primary outputs checked by CEC, and every `bb_out` read-data pin is a primary input.
- **Scan / DFT boundary:** Functional equivalence is stated explicitly at `test_se = 0`, `cmatpg = 0`, `cmbist = 0`, with the 3 clock-tree tie-offs (`ZCTSNET_{22,24,26} = always_on`) and 2 tied-low CTS pins (`cts0`, `cts1`).
- **Combinational ICG restoration:** The 36 `CKLNQD` integrated clock-gating cells driving the 18 SRAM macros' `clka`/`clkb` ports are re-materialized as `Q := CP && (E || TE)` in the netlist elaborator so all 18 macro clock pins match bit-for-bit.

---

## 4. Clean Modular Quartz RTL (`Bao1x/Arch/`)

`Bao1x/Arch/` (`37` files, `15,739` LOC) is structured 1:1 with the microarchitecture, with zero CEC/netlist imports:

### 4.1 `VexRiscvCore` (`Bao1x/Arch/VexRiscv/`, `18` files, `4,625` FF)
`Core.lean` separates the CPU into **four tick-free domain/role steppers** composed by the thin 3-domain wrapper `qVexRiscvCore`:
1. **`stepCpuAclk` (`4,213` FF)** — the single-clock ISA verification target, organized as an explicit **4-wave acyclic forward DAG**:
   - *Wave 1 (State-only / Moore views):* `DbusAxi.dbusAxiMooreOut` (`188` FF), `Debug.debugAclkMooreOut`, `CsrTrap.csrTrapEarlyFn` (`709` FF = `CsrFile 590 + CsrMicro 119`, owning `satp` & unified `mstatus`), `Mmu.mmuLookup` (`831` FF = `itlb 379 + dtlb 379 + ptw 73`).
   - *Wave 2 (Stage combinational):* `ICache.icacheLookup` (`114` FF, calling `Mmu.itlbFault`), `Fetch.rvcStitcher` (`120` FF = `FetchState 68 + DecompState 52`), `Decode.rv32Decode` (`if legal then ctrlOf (classify ins) else illegalFill ins`), `DataCache.dcacheWbCombFn` (`264` FF, calling `Mmu.dtlbFault` and `Lsu.*`), `AluBranchShift.{srcPlugin, intAlu, branchUnit, shiftStage1, memResultMux}`, `RegFile.wbStageComb` (`1,063` FF = `bootX0Clr 1 + wbBuf 38 + 32×32 regFile`), `CsrTrap.csrRmwFn`.
   - *Wave 3 (Central arbitration & commit):* `PipeArb.{fourStageArb, wbCommitEval, jumpArb}`, `Fetch.nextPc`, `RegFile.resolveOperand`.
   - *Wave 4 (Pure per-unit `next` with explicit top-level `rst`):* all 10 `CpuAclk` state units (`Fetch`, `StageRegs` `508` FF = `ExStage 169 + MemStage 221 + WbStage 116 + PtwDbusShare 2`, `RegFile`, `MulDiv` `352` FF with 4 explicit `16×16` partial-product lanes, `AesZkn` `64` FF, `CsrTrap`, `Mmu`, `ICache`, `DataCache`, `DbusAxi`).
2. **`stepDebugAclk` (`327` FF)** — `DebugPlugin` (`171`) + `SystemDebugger` (`80`) + `JtagBridge` `aclk` side (`40`) + `DebugInject` (`36`).
3. **`stepJtagTckPos` (`84` FF)** — IEEE 1149.1 TAP FSM + IR/DR shifters + CDC toggle source.
4. **`stepJtagTckNeg` (`1` FF)** — `tdoReg`.

### 4.2 `CramAxiSoc` (`Bao1x/Arch/Soc/`, `15` files, `5,803` FF) & `Baochip1x` (`11,548` FF)
- **`AddrMap.lean`, `AxiTypes.lean`, `IrqMap.lean`:** Single source of truth for crossbar apertures (`M0 = 0x4000..0x5FFF`, `M2 = 0x6000..0x7FFF`, `M1 = 0xE000..0xEFFF`, else `DECERR`), PMA IO region (`PA[31:28] ∈ {4,5} ∪ {A..F}`), CSR bank IDs (`0..28`), `cpuIrqPinMask = 0x40FFFFFF`, and the 20-entry `irqArrayTable`.
- **`AxiFabric.lean` (`1,250` FF):** `1→3` AXI4 crossbar (`754` FF = `259` Rd + `495` Wr, `.array`-indexed 3-master & 2-thread ports) + `2× qAxiAxilAdapter` (`248` FF each) + exact `crossbarAsyncRst`.
- **`SramWrappers.lean` (`1,249` FF):** Parametric `qRam1w1rs` covering all `18` `rdram*` wrappers (`1,120` Vex cache + `128` Mailbox) + `qFdreCosim` (`1` FF).
- **`CsrBus.lean`, `Cdc.lean`, `IrqArray.lean`, `Mailbox.lean`, `TicktimerSusres.lean`, `Timers.lean`, `CoreUser.lean`, `SysCtrl.lean`, `CsrSubsys.lean` (`4,424` FF):** Bridge-free peripheral cores co-owning their registered `readBank`s (paired `(offset, expr)` tables) and CDC `MultiReg`s (`PulseSync`, `BlindXfer`, `BusSync64`).
- **`CramAxiSoc.lean` (`5,803` FF)** & **`Baochip1x.lean` (`11,548` FF):** Closed-loop acyclic whole-chip composition (`4,625` `Core` + `1,120` `16× VexCacheSrams` + `5,803` `CramAxiSoc`) wrapped by `qBaochip1xSiliconWrap`.

---

## 5. Exact Formal Correctness Statements (`Bao1x/Verify/` & `Silicon/AuditStatement.lean`)

### 5.1 Single-Step to Multi-Cycle Silicon Trace Equivalence (`Quartz/Backend/TraceEquiv.lean`, `Verify/Invariants/Baochip1xAudit.lean`)
Given any `QSeqModule In State Out`, a netlist transition function `netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size`, a bijection `rmap : Fin State.size → Fin State.size` (`BijectiveRMap`), and optional per-flop polarity `invBit` (all `false` in Baochip-1x):

```lean
def StatesRelated (rmap : Fin State.size → Fin State.size) (invBit : Fin State.size → Bool)
    (q : State.interp) (a : BitVec State.size) : Prop :=
  applyRMap rmap invBit (State.pack q) = a

def SingleStepEquiv (m : QSeqModule In State Out) (netStep : ...) rmap invBit : Prop :=
  ∀ (q : State.interp) (a : BitVec State.size) (inp : In.interp),
    StatesRelated rmap invBit q a →
      let (q', qOut) := m.stepFn q inp
      let (a', aOut) := netStep a (In.pack inp)
      StatesRelated rmap invBit q' a' ∧ Out.pack qOut = aOut
```

The kernel-checked (`<= std3`) whole-chip lifting theorems instantiated directly on `Arch.Baochip1x` are:

1. **Multi-Cycle Silicon Trace Equivalence (`qBaochip1xSiliconWrap_traceEquiv_of_singleStep`):**
   From `BijectiveRMap 11548 rmap` and `SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit`:
   - For **every** arbitrary power-on netlist bitvector `a0 : BitVec 11548` (including arbitrary `.undef` states), there exists a matching Quartz state `q0 : Baochip1xState.interp` (by `hasNoPadding = true` + `BijectiveRMap`),
   - For **every** infinite input and 5-clock-tick stream `inputs : Nat → Baochip1xSiliconWrapIn.interp` and **every** cycle `t : Nat`, states remain `RMap`-related and all packed primary outputs (external pins + all 18 cut SRAM macro commands) are **bit-for-bit identical**.
2. **Functional Transparency & Transfer (`qBaochip1xSiliconWrap_functional_transparent` & `qBaochip1x_functional_traceEquiv`):**
   At `testSe = 0#1` and `ClockTicks5.allActive`, `qBaochip1xSiliconWrap.stepFn` reduces identically to the clean functional `qBaochip1x.stepFn`, transferring multi-cycle silicon trace equivalence directly onto `qBaochip1x`.
3. **1,248-FF ATPG Flop Erasure (`RtlBridgeSpecs.qRam1w1rs_obs_irrelevant` & `qRam1w1rs_functional_transparent`):**
   Universally over all 4 SRAM geometries (`geom512x64`, `geom128x22`, `geom1024x32m4`, `geom1024x32`), whenever `cmBist = 0#1 ∧ cmAtpg = 0#1`, all `RamOut` signals are completely independent of `RamObsState` (`undftQa`, `undftQb`) and pass functional read/write commands transparently to the macro pins. This soundly erases all `1,248` `aclk↓` ATPG flops when composing with the behavioral SRAM model `SyncRamStep` (which holds `rdReg` on `¬rd_en` and leaves simultaneous read-during-write nondeterministic).
4. **412-FF Debug/JTAG Decoupling (`CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu` & `DebugSpecs.stepDebugAclk_preserves_debugIdle`):**
   Under `DebugAclkIdle` (established from arbitrary power-on state by 3 cycles of `rst = 1 ∧ debugReset = 1`, explicitly requiring `resetIt = 0 ∧ resetItRegNext = 0` alongside all debug/breakpoint/inject idle flags), `stepDebugAclk` inductively preserves `DebugAclkIdle` and drives zero debug interference into `stepCpuAclk`, reducing single-clock RISC-V ISA verification strictly to `stepCpuAclk ⊗ CacheRams16` (`4,213` FF).
5. **End-to-End Netlist → Quartz → RV32 ISA Refinement Bridge (`CoreInv.netlistTrace_refines_rv32_of_traceEquiv`):**
   Composes `TraceEquiv` with any single-step `CoreRefinesRv32` refinement proof (`CoreInvBundle` + `DebugAclkIdle` + `BusEnvOk` + `AuditCaveats`) into a `k`-cycle refinement theorem directly from the as-manufactured netlist coupled with 16 behavioral SRAMs to `Rv32Trace`.

### 5.2 Discharging `SingleStepEquiv`: Direct-to-Silicon Native CEC
Because `SingleStepEquiv` is a **purely combinational** equivalence between two `11,548`-latch next-state/output circuits under a verified bijective `RMap`, it is discharged by our direct-to-silicon Native CEC suite (`Bao1x/Silicon/*Cec.lean`):
- **Mechanical Bijection:** `RMapBuilder.buildPermFromNetlistFlops` maps every elaborated netlist flop to its `QType` field path (matching `Transform.lean` packing) and enforces `checkBijectivePermRMap(11548) == true` (`0` inverted, `0` free, `0` unmapped).
- **Disjoint COI Sharding (`100%` FF + `100%` Connected PO Coverage):**
  - `Baochip1xWholeCec` (`58/58`): `31` unhinted non-Mul1 FF shards (`11,416` FF) + `5` `MulStage1` shards (`132` FF: unconstrained enable shell + 4 `16×16` lanes via `cec_hyb_cli --art-cut`) + `16` named PO shards (`2,319/2,319` connected POs, `0` uncovered) + `6` cross-subsystem/PO negative-control mutants (`rc = 10 COUNTEREXAMPLE`).
  - Independent subsystem checks: `VexCoreWholeCec` (`32/32`: `4,625/4,625` FF + `1,077/1,077` POs + `6` mutants), `CramAxiSocCec` (`27/27`: `5,803/5,803` FF + `663/663` POs + `6` mutants), `CsrSubsysCec` (`17/17`: `4,424` FF + `82` POs + `4` mutants), `MemMmuCec` (`32/32`: `2,646` FF + `5` mutants), `AxiFabricCec` (`7/7`: `1,250` FF + `3` mutants).
  - Every negative-control mutant flips a single cross-subsystem wire (DBus, IRQ, cache SRAM cmd, WFI→sleep, debug reset, PO-only IBus addr) and is proven refutable (`rc = 10`), validating that no check is vacuous.

### 5.3 Component Specifications Proved in Lean (`Bao1x/Verify/Specs/`, `<= std3`)
Every major microarchitectural unit has kernel-checked (`<= std3`, `0` `sorry`) functional, reset, and invariant proofs:
- **Decode & RVC (`Rv32DecodeRef.lean`, `DecodeSpecs.lean`):** `rv32Decode_legal_eq_ctrlOf`, `rv32Legal_eq_isa`, symbolic quadrant `rvcDecomp_eq_expandSpec` across all `2^16` halfwords, `rv32Decode_ctrl_invariants`, `isFenceI_spec`.
- **RV32I / RV32M / RV32A / Zkn Datapath (`DatapathIsaSpecs.lean`, `Rv32DatapathRef.lean`, `CoreUnitsSpecs.lean`, `RtlBridgeSpecs.lean`):** `srcPlugin_less_spec`, `intAlu_eq_rv32i`, `branchUnit_eq_rv32i`, full 64-bit algebraic `mul_3stage_eq_rv32m`, restoring-division loop invariant `div_step_invariant` / `div_32iter_spec` / `div_rv32m_spec` (incl. `a/0` and `INT_MIN / -1`), 9-op `amoAlu_eq_rv32a`, exhaustive 4,096-case NIST FIPS-197 `aesZkn_pipelineComb_eq_isa`, LSU load/store alignment & misalignment specs.
- **Pipeline, RegFile, Privileged CSR & Sv32 MMU (`PipeArbFetchRegSpecs.lean`, `CsrMmuSpecs.lean`, `CoreUnitsSpecs.lean`):** stall monotonicity & flush dominance, jump priority, `RegFile` `bootX0Clr` & `x0 = 0` preservation, RISC-V §3.1.9 `csrTrap_irqArb_priority`, `csrTrap_wbTrapXret_spec` + 5-way redirect mutual exclusion, `csrTrap_eventPatchMerge_spec` (`MRET`/`SRET`/M-trap/S-trap/`mcycle`/`minstret`), 4 KiB & 4 MiB superpage `sv32Translate_{itlb,dtlb}_spec`, `itlbFault_spec`/`dtlbFault_spec`, `mmu_tlbFlushAll_clears_valid`/`mmu_tlbDropFaults_clears_exc`, `mmu_ptwState_isArch_preserved`.
- **Caches, DBus, Debug & SoC (`CacheSpecs.lean`, `DebugSpecs.lean`, `AxiFabricSpecs.lean`, `SocUnitsSpecs.lean`, `SocDatasheetSpecs.lean`, `SocBridge.lean`):** 128-cycle post-reset cache flush bridge + SRAM RDW discard invariants, `dbusAxi_write_before_read_fence` & `dbusAxi_aw_ar_mutex`, `stepJtagTckPos_5tick_reset`, `stepDebugAclk_preserves_debugIdle`, inductive `adapter_rd_mRready_inv_preserved` (discharging `CsrBridge`'s read side-effect precondition), `crossbar_asyncRst_exact_partition` (`713+3+38`), inductive **`syncFifo_inv_preserved` + `syncFifo_ramCmd_no_rdw`** (proving Mailbox FIFOs never trigger an SRAM RDW hazard), `coreUser_encode_hamming_ge_2`, and `qCramAxiSoc_asyncRst_exact_1210_3`.

---

## 6. Explicit TCB Checklist & Confirmed Silicon Caveats

An independent auditor only needs to inspect **five small, bounded items**:
1. **Pinned Disk Artifacts (`Silicon/CellLibAudit.lean`):** verify `sha256sum` on the 6 pinned files (`vex-redacted-clean.v`, `Silicon/Cells/tsmc_seq_wrappers.v`, `Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v`, `Silicon/StdCells51.lean`, `stdcells_rtl.v`, `mbdff.v`) and inspect the `114` `tsmcLib` + `12` wrapper definitions (backed by `13` kernel-checked truth-table theorems).
2. **Netlist Elaborator & Quartz Flattener (`LeanQbe.T.Examples.{Cec.Netlist,Quartz.Backend}` & `Bao1x/Silicon/SeqBridge.lean`):** inspect `elaborateModuleMultiClock`, `ticksToEnables`, `fastCompileQSeqToAigSeq`, and `RMapBuilder` packing order.
3. **Native CEC Solvers (`cec_pair_fd_cli`, `cec_hyb_cli`):** verify `rc = 20 EQUIVALENT` on all `52` positive whole-chip shards (`11,548/11,548` FF + `2,319/2,319` POs) and `rc = 10` on all `6` cross-subsystem/PO mutants.
4. **Minimal-TCB Lean Theorems (`Silicon/AuditStatement.lean` & `Verify/Invariants/Baochip1xAudit.lean`):** build both modules with `0` warnings and run `audit_axioms` to confirm `!isUnsafe` and strictly `<= std3`.
5. **Four Confirmed Taped-Out Silicon Caveats (`Verify/AuditCaveats.lean`):** explicitly surfaced as software/system preconditions for ISA proofs rather than hidden:
   - `NoAesMemStall`: `AesZkn.romOut` has `.en(1'h1)` tied high in silicon; no non-redo WB stall may occur while an AES instruction occupies MEM.
   - `NoIoAtomics`: software does not execute AMO or unreserved `LR.W` to IO-PMA addresses.
   - `TlbSingleHitDiscipline`: software issues `SFENCE.VMA` before creating overlapping TLB page sizes/mappings and uses valid leaf PTEs at L0.
   - `SiliconCsrSemantics`: documented Baochip-1x VexRiscv CSR nuances (`sstatus` exposes `MPRV`, ITLB applies `SUM`, RO-CSR write with `rs1 ≠ x0` does not trap, PTE A/D ignored, direct `xtvec`, `mepc[0]`/`sepc[0]` writable, 1-cycle `mip.MSIP` & `mip.MTIP = 0`, 1-bit addressless LR/SC reservation preserved across traps, `b_resp` ignored by crossbar).

---

## 7. Quick Verification Commands

From the `LeanQbe` repository root:
```bash
# 1. Build the entire Bao1x RTL, Verification, and Minimal-TCB Audit stack (no netlist required)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake build LeanQbe.T.Examples.Quartz.Bao1x.Silicon.AuditStatement

# 2. Fetch / locate external netlist (SHA-256 verified)
BAOCHIP_NETLIST_SRC="/path/to/vex-redacted-clean.v" \
  LeanQbe/T/Examples/Quartz/Bao1x/Silicon/fetch_netlist.sh /tmp/bao1x_netlist
export BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist

# 3. Re-run direct-to-silicon whole-chip CEC (11,548 FF + 2,319 POs + 6 mutants)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake env lean --run LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Baochip1xWholeCec.lean

# 4. Fast core-only silicon CEC loop (4,625 FF + 1,077 POs + 6 mutants)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake env lean --run LeanQbe/T/Examples/Quartz/Bao1x/Silicon/VexCoreWholeCec.lean
```
