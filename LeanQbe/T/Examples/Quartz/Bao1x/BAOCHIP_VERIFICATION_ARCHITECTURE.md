# Baochip-1x Hardware Verification Architecture, Semantics & Correctness Statements

*Target audience: Lean 4 experts experienced in RTL / gate-level hardware design, with no prior context about this codebase.*

This document explains how `LeanQbe/T/Examples/Quartz/Bao1x/` models the taped-out **Baochip-1x** SoC (`cram_axi`, **`11,548` physical flip-flops** across a 5-stage RV32IMAC+Zkn+Sv32 `VexRiscvAxi4` core, AXI4 fabric, 18 cut SRAM macro wrappers, and dual-clock CSR peripherals) in the deeply embedded Lean 4 hardware DSL (**Quartz**), proves equivalence directly to the post-layout gate-level Verilog netlist (`vex-redacted-clean.v`) in-process via LeanQbe's verified x86-64 JIT (`LeanQbe.Attest.runExecBatch`, **zero external CLI binaries**), and lifts that equivalence to a concrete, zero-hypothesis **`11,548`-FF Netlist → `Rv32Trace` ISA refinement theorem** (`LiveWholeChip.Live.silicon_correctness` / `WholeAttest.baochip1x_silicon_correctness`).

---

## 1. End-to-End Architecture & Trust Boundary

The verification stack is consolidated into **strictly three directories** (`Arch/`, `Verify/`, `Netlist/`): pure Quartz RTL, pure mathematical verification, and an isolated nested Lake sub-package (`Netlist/`) holding the `~1,000`-LOC auditable TSMC cell-library TCB and invoking LeanQbe's six verified x86-64 JIT images (`NativeHmacHkdf`, `NativeElabAig`, `NativeShardCover`, `NativeMulCut`, `CecHost`, `NativeAriscaWasm`):

```mermaid
flowchart TD
  NL["Gate-Level Netlist: cram_axi (vex-redacted-clean.v)<br/>11,548 FFs, 5 clock domains, 18 cut rdram* SRAM macros"]
  CL["Bao1x/Netlist/{StdCells51,StdCellsSeq,CellLibAudit} + Cells/*.v<br/>6 pinned SHA-256 digests + 114 TSMC 22ULP cells + 12 wrappers (<= std3)"]
  ELAB["Cec/Netlist/{Lower,Hier,ReactiveSemantics,SeqBridge,RMapBijectivity,SiliconAlign}<br/>Reactive-Modules Semantics + Multi-Clock Elaborator -> AigerSeq"]

  ARCH["Bao1x/Arch/* (36 files, 13,863 LOC, <= std3)<br/>Pure Quartz RTL + PHOAS .Wf proofs only"]
  WRAP["qBaochip1xSiliconWrap (11,548 FF)<br/>5-domain ClockTicks5 + async-reset overlay + test_se=0"]
  FUNC["qBaochip1x (11,548 FF) & stepCpuAclk (4,213 FF)<br/>Functional tick-free RTL + 4-wave acyclic CPU DAG"]

  JIT["Bao1x/Netlist/* (Nested Lake Sub-Package, 0 external CLIs, 6 JIT images)<br/>sha256HashProc + kernel BijectiveRMap + elabAigCheckProc<br/>48 trimWitness + maskCover + 2 aigCutSubst + 48 cecProc + 4 arisca + 6 mut"]

  VER["Bao1x/Verify/* (28 files, 18,833 LOC, <= std3)<br/>TraceEquiv, 16-RAM SramModel, 1,248-FF ATPG erasure,<br/>CoreInvPreservation, CoreRefinesDispatch, Baochip1xRefinesRv32"]
  THM["Netlist/WholeAttest.lean & LiveWholeChip.lean<br/>Live.silicon_correctness -> Baochip1xSiliconCert<br/>(<= std3 + _native_obs only, incl. wholeChipNetlistRefinesRv32)"]

  NL -->|"verified x86-64 sha256HashProc"| ELAB
  CL --> ELAB
  ARCH --> WRAP
  FUNC --> WRAP
  WRAP -- "48 cecFd + 4 Arisca lanes<br/>(unconditional MulStage1 cut)" --> JIT
  ELAB -- "48 cecFd + 4 Arisca lanes" --> JIT
  JIT -- "SingleStepEquiv + kernel BijectiveRMap" --> THM
  WRAP -- "Functional transparency<br/>(test_se=0, allActive)" --> FUNC
  FUNC --> VER
  VER --> THM
  CL --> THM
```

### 1.1 Four-File Auditor Reading Guide
1. **`Verify/Baochip1xCorrectnessSpec.lean` (`<= std3`, zero AIG/CEC/SAT/QBE imports):** Defines `SiliconFunctionalPins`, exact `2,319`-bit `projSiliconOut`, non-vacuous `SiliconStepEquiv`, closed-loop `(siliconStep ⊗ ChipRams18)` execution (`SiliconWithRams18Run` + totality `exists_run`), whole-chip `1,248`-FF ATPG erasure / `412`-FF debug decoupling / `1,210`-`3`-`38` async-reset directly on `siliconStep`, SHA-256-pinned `SiliconArtifactRoot`, master certificate **`Baochip1xSiliconCorrectness`**, and universal **`transfer_hyperproperty`**.
2. **`Netlist/CellLibAudit.lean` (`<= std3`) & `Netlist/WrapperAudit.lean` (`<= std3` + `2` SHA-256 `_native_obs`):** `6` pinned SHA-256 digests, `114` `tsmcLib` entries + `12` composite Verilog wrappers (`Cells/tsmc_seq_wrappers.v`), `13` kernel-checked `CellLibAudit` proofs, and **`WrapperAudit.compositeWrappersRawReactive_verified`** (all `12/12` composite wrappers parsed and proved directly from SHA-256-pinned Verilog bytes against `RawNetlistReactiveRound`, plus `D-MB-CDN` async-vs-vendor-sync separation).
3. **`Netlist/WholeAttest.lean` (`~200` LOC, `<= std3`) & `Netlist/Layer4Bridge.lean`:** Zero-plumbing top-level certificate `Baochip1xSiliconCert := Baochip1xSiliconCorrectness Baochip1xTcbRoot`, non-vacuous `FrontEndLowering` (`SiliconStepEquiv`), `mkSiliconArtifactRoot`, and `Layer4Bridge.baochip1x_silicon_correctness_native_layer4` discharging both `CecFdShardCover` (`NativeShardCover`) and `MulStage1Decomposition` (`NativeMulCut`).
4. **`Netlist/LiveWholeChip.lean` (`<= std3` + `_native_obs`):** Verified x86-64 `sha256HashProc` digest attestation, kernel-checked `Live.bijective_rmap_11548` (`<= std3`), verified x86-64 `elabAigCheckProc` (`Live.elab_aig_11548_verified`), live parallel `LeanQbe.Attest.runExecBatch` over `NativeShardCover`, `NativeMulCut`, `CecHost`, and `NativeAriscaWasm`, declaration of **`LiveWholeChip.Live.baochip1x_silicon_verified`** (and alias `Live.silicon_correctness`) via `declareLiveWholeChipCertNativeLayer4`, and compile-time `auditStd3PlusNativeObs` gate (`imgs == 6`, `108` obs on `Live.baochip1x_silicon_verified`).

### 1.2 Explicit Trust Boundary

| Layer | Modules / Artifacts | Trust Assumption | Verification / Audit Mechanism |
| :--- | :--- | :--- | :--- |
| **1. Lean 4 Kernel** | `Arch/`, `Verify/` (incl. `Baochip1xCorrectnessSpec`), `Cec/{ElabAigNative,ShardCoverNative,MulCutNative}`, `Cec/Netlist/{ReactiveSemantics,SeqBridge,RMapBuilder,RMapBijectivity,SiliconAlign,NativeWitnessEmit}`, `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,JitCecCore,AriscaMulBridge,WholeAttest,Layer4Bridge}` | Standard Lean 4 kernel (`<= std3`) | `#guard_msgs`, `audit_axioms`, `scripts/headlines.d/bao1x.txt` (`0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` unsafe). |
| **2. Verified x86-64 JIT Images** | `NativeHmacHkdf` (`sha256HashProc`), `NativeElabAig` (`elabAigCheckProc`), `NativeShardCover` (`trimWitnessProc` + `maskCoverProc`), `NativeMulCut` (`aigCutSubstCheckProc`), `CecHost` (`cecProc`), & `NativeAriscaWasm` (`shippedAriscaRealX64`) | Machine-checked QBE→x86-64 proofs + narrow `_native_obs` execution axiom | Pinned image digests via `LeanQbe.Attest.runExec(Batch)`; `auditStd3PlusNativeObs` enforces `imgs == 6` and strictly `<= std3` + `_native_obs` (`108` obs on `Live.baochip1x_silicon_verified` + `1` elabAig + `6` mut obs). |
| **3. TSMC Cell Library & Disk Artifacts** | `Netlist/StdCells{51,Seq}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v`, `Netlist/{CellLibAudit,WrapperAudit}.lean` | Auditable TCB (`~1,000` LOC Lean + `203` LOC Verilog) | Verified x86-64 `sha256HashProc` fail-closed check wired directly into `SiliconArtifactRoot`; `13` `CellLibAudit` + `12/12` in-kernel `WrapperAudit` `RawNetlistReactiveRound` proofs. |
| **4. Front-End Lowering Boundary** | Non-vacuous `WholeAttest.FrontEndLowering` (`SiliconStepEquiv` guarded by `SiliconFunctionalPins` + `2,319`-bit `projSiliconOut`) / `Layer4Bridge.NativeLayer4Lowering` | Explicit theorem parameter (concrete non-vacuity regression in `Layer4ComposeTest.lean`) | Exposed verbatim on `Live.baochip1x_silicon_verified` — ALL shard COI-trimming (`48/48`), global cover (`13,867/13,867`), Gold/Impl `MulStage1` cut/substitution (`2/2`), `ELAG` v1 netlist lowering, and `BijectiveRMap 11548` are ALREADY discharged! Backed by `<= std3` `Cec/Netlist/{ReactiveSemantics,SeqBridge}.lean` and `Quartz/Backend/FastLower.lean`. |
| **5. Untrusted Alignment Glue** | `Netlist/WholeChipAlign.lean` | Untrusted | Checked fail-closed by kernel `Live.bijective_rmap_11548`, `elabAigCheckProc`, `48/48` `trimWitnessProc`, `13,867/13,867` `maskCoverProc`, `2/2` `aigCutSubstCheckProc`, `52/52` `rc=20`, and `6/6` negative-control mutants. |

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
- **`quartz_enum!` and `quartz_struct!` (`Quartz/Elab/{EnumElab,StructElab}.lean`):** Elaborators generate ordinary Lean `inductive` / `structure` types paired with `qtype`, `toQ`, `ofQ`, and zero-TCB kernel-proved `ofQ_toQ` / `toQ_ofQ` bijections. Partial-width hardware enums are totalized with explicit `reserved*` constructors plus an `.isArch : E → Prop` predicate so `toQ`/`ofQ` is bijective even on arbitrary power-on (`.undef`) bit patterns.

### 2.2 Expressions, Modules & PHOAS Well-Formedness
Quartz separates pure combinational expressions (`QExpr`), ANF let-bound / functional-update expressions (`QEExpr`), shared DAG function telescopes (`QFns`), and clocked sequential modules (`QSeqModule`):

- **Three-tier sharing discipline:**
  1. `QExpr`: linear 1-line leaf operators (`qRegEn`, `qRegRst`, `rvRd`, `rvImm*`).
  2. `QEExpr`: local ANF-shared helpers within a unit.
  3. `QFns` composed via `FastWf.bindQFns`: every architectural sub-unit (`rv32Decode`, `srcPlugin`, `csrTrapEarly`, `mmuLookup`, `fourStageArb`, …) is a closed `QFns` with an independently proved `QFns.Wf`. Parent compositions (`Core`, `CramAxiSoc`, `Baochip1x`) prove `.Wf` in **O(1)** via `QFnsRel.bindClosed`, while `bindQFns_interp` unfolds semantics cleanly for Lean proofs.
- **`QSeqModule In State Out`** defines a deterministic transition function `stepFn : State.interp → In.interp → State.interp × Out.interp` with `initState := .undef State` (reset is an explicit input `rst : .bool`) and trajectory evaluators `stateAt` and `outAt`.
- **Single-source semantics:** The exact same PHOAS term `m.step` is both interpreted in Lean (`var := QType.interp`) for `Verify/` proofs and bitblasted to an AIG (`AigerSeq`) via `fastCompileQSeqToAigSeq` (`var := QSlot`) for `Netlist/` JIT CEC, justified by parametricity (`m.Wf`).

---

## 3. Gate-Level Netlist & Multi-Clock Hardware Semantics

The as-manufactured silicon target is `cram_axi` inside `vex-redacted-clean.v` (pinned by SHA-256 and verified fail-closed via LeanQbe's verified x86-64 `sha256HashProc` in `LiveWholeChip.lean`; `Cec/Netlist/ReactiveSemantics.lean` formalizes order-independent Alur–Henzinger Reactive-Modules round semantics directly over `ElabNetlist` and proves exact uniqueness and AIG-lowering soundness):

### 3.1 Five Independent Clock-Edge Domains (`ClockTicks5`)
`cram_axi` has 3 physical clock input pins (`aclk`, `always_on`, `jtag_tck`) producing **5 independent `(pin, edge)` sequential domains** across all `11,548` physical flip-flops:

| Clock Domain | Flip-Flops | Hardware Owners |
|---|---:|---|
| `aclk↑` (`tickAclkPos`) | `8,853` | CPU core (`4,213`) + Debug `aclk` (`327`) + AXI4 fabric (`1,250`) + `fdre_cosim` (`1`) + CSR `aclk` logic (`3,062`) |
| `always_on↑` (`tickAonPos`) | `1,362` | Dual-clock peripherals (`irqarray0..19`, `ticktimer`/`susres` + `16` CDC `MultiReg`s, `d11ctime`, `idleSleep`) |
| `aclk↓` (`tickAclkNeg`) | `1,248` | ATPG observability flops (`undftQa`/`undftQb`) inside all `18` `Ram_1w_1rs_*` SRAM wrappers (`1,120` Vex caches + `128` Mailbox) |
| `jtag_tck↑` (`tickTckPos`) | `84` | JTAG TAP FSM + IR/DR shifters + CDC `ToggleSync` source |
| `jtag_tck↓` (`tickTckNeg`) | `1` | JTAG `tdoReg` |
| **Total** | **`11,548`** | Exact match (`baochip1x_exact_11548_flops`) |

Both the multi-clock netlist elaborator (`elaborateModuleMultiClock` + `ticksToEnables` in `Cec/Netlist/{Lower,SeqBridge}.lean`) and `qBaochip1xSiliconWrap` take an unconstrained 5-bit tick vector `ClockTicks5`, allowing arbitrary simultaneous or independent clock edges on every cycle.

### 3.2 Three Physical Reset Classes & Cut Boundary
- **Reset partition (`10,335 + 1,210 + 3 = 11,548`):** `10,335` sync/no-reset flops, `1,210` active-high async-clear (`D-MB-CDN`) flops (`713` crossbar + `2×248` adapters + `1` `fdre_cosim`), and `3` active-high async-set (`SDFSNQOPPSBD`) flops (`wSelectNew` on M0/M1/M2), preserving all `38` sync-only crossbar arbiter flops.
- **Strictly `18` cut `rdram*` SRAM macros (`allowBlackboxOracle = false`):** `4× rdram512x64`, `4× rdram128x22` ICache tags, `4× rdram128x22` DCache tags, `4× rdram1kx32` byte-masked DCache data, and `2× rdram1kx32` Mailbox FIFOs. Every macro's `bb_in` command pins are primary outputs checked by CEC and every `bb_out` read-data pin is a primary input.
- **Scan/DFT boundary & ICG restoration:** Functional mode sets `test_se = 0`, `cmatpg = 0`, `cmbist = 0`, with `3` always-on CTS ties (`ZCTSNET_{22,24,26}`) and `2` tied-low CTS pins (`cts0`, `cts1`). The `36` `CKLNQD` clock gates driving the `18` SRAM macros' `clka`/`clkb` ports are restored as `Q := CP && (E || TE)`.

---

## 4. Clean Modular Quartz RTL (`Bao1x/Arch/`, `36` files, `13,863` LOC)

`Bao1x/Arch/` is structured 1:1 with the microarchitecture with zero CEC/netlist imports:
- **`VexRiscvCore` (`Arch/VexRiscv/`, `18` files, `4,625` FF):** `Core.lean` separates the CPU into four tick-free domain steppers (`stepCpuAclk` `4,213` FF arranged as a 4-wave acyclic DAG, `stepDebugAclk` `327` FF, `stepJtagTckPos` `84` FF, `stepJtagTckNeg` `1` FF) composed by `qVexRiscvCore`.
- **`CramAxiSoc` (`Arch/Soc/`, `15` files, `5,803` FF) & `Baochip1x.lean` (`11,548` FF):** `AddrMap`, `AxiTypes`, `AxiFabric` (`1,250` FF), parametric `SramWrappers` (`1,249` FF across `18` macros + `fdreCosim`), dual-clock `CsrSubsys` (`4,424` FF: `CsrBus`, `Cdc`, `IrqMap`, `IrqArray`, `Mailbox`, `TicktimerSusres`, `Timers`, `CoreUser`, `SysCtrl`), `CramAxiSoc` (`5,803` FF), and closed-loop `qBaochip1x` / `qBaochip1xSiliconWrap` (`11,548` FF).

---

## 5. Zero-CLI In-Process JIT Equivalence & End-to-End Formal Correctness

### 5.1 Discharging `SingleStepEquiv` with Zero External CLI Binaries (`Bao1x/Netlist/`)
Single-step bijective equivalence across all `11,548` FFs and `2,319` connected POs is discharged completely in-process inside Lean via **`LeanQbe.Attest.runExecBatch`**:

1. **Kernel-Checked Bijective State Map:** `Cec/Netlist/RMapBuilder.buildPermFromNetlistFlops` + `Netlist/WholeChipAlign.buildFull11548RMap` map every elaborated netlist flop to its `QType` field path, and `Cec/Netlist/RMapBijectivity.PackedPerm16k.bijectiveRMap_of_checkedPerm` proves `Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap` directly inside Lean's kernel (`<= std3`, `0` `_native_obs`).
2. **`48` `cecFdProc` Shards (`CecFdHost`):**
   - `31` disjoint non-`MulStage1` FF shards (`11,416` FFs),
   - `16` disjoint named connected PO shards (`2,319 / 2,319` connected POs, `0` uncovered),
   - `1` **unconditional `132`-FF `MulStage1` shell** where the `4` `16×16` partial-product lane outputs are cut into `132` shared PIs on BOTH Gold (`buildGoldMul1ShellAndLanes`) and Silicon (`buildImplMul1ShellAndLanes`).
3. **`4` `shippedAriscaProc` `16×16` `MulStage1` Lanes (`shippedAriscaRealX64`):**
   - Each pure combinational partial-product lane (`ll_32`, `lh_34`, `hl_34`, `hh_32`) is encoded via `AriscaMulBridge.encodeAigPairToBvp1` into `BVP1` and proved equivalent (`rc = 20#64`) in-process via `runExecBatchArisca` (`Tier 1: 64 MiB / 16 MiB`, `~171.5 ms` serial / `~51 ms` parallel).
   - `AriscaMulBridge.aigPair_evalComb_eq_of_ariscaWasmPost` (`<= std3`) lifts `ariscaWasmPost` directly to `∀ iv, gA.evalComb iv = gB.evalComb iv`.
   - `AriscaMulBridge.mulStage1_uncond_equiv_of_lanes_and_shell` (**`0` axioms!**) composes the `4` lane equalities + the `1` unconditional `132`-FF shell into unconditional `132`-FF `MulStage1` next-state equality across ALL `(pi, st)`!
4. **In-Kernel Stitching & Negative-Control Mutants:**
   - `WholeAttest.baochip1x_silicon_correctness` stitches all `52` positive shards in-kernel via `mulStage1_uncond_equiv_of_lanes_and_shell` + `StepMiter.shard_equiv_of_eval_agree` into `SingleStepEquiv qBaochip1xSiliconWrap netStep rmap invBit`.
   - `LiveWholeChip.lean` simultaneously dispatches **`6` cross-subsystem & PO negative-control mutants** (`mut1_vex_to_xbar`, `mut2_soc_to_vex_irq`, `mut3_vex_to_sram`, `mut4_wfi_to_sleep`, `mut5_dbg_rst_sync`, `mut6_po_ibus`), asserting `rc = 10#64` (`COUNTEREXAMPLE`) on every mutant so no shard or PO cone is vacuous.

### 5.2 Multi-Cycle `TraceEquiv`, Erasure/Decoupling & Concrete `11,548`-FF `Rv32Trace` Refinement (`Bao1x/Verify/`)
Inside **`Baochip1xSiliconCert`**, `SingleStepEquiv` is lifted purely in Lean (`<= std3`) all the way to the RV32IMAC+Zkn+Zicsr+Sv32 ISA:

1. **Multi-Cycle Silicon `TraceEquiv` (`Baochip1xAudit.qBaochip1xSiliconWrap_traceEquiv_of_singleStep`):** For **every** arbitrary power-on netlist state `a0 : BitVec 11548` (including `.undef`), a matching Quartz initial state `q0` exists (by `hasNoPadding = true` + `BijectiveRMap 11548`), and states and all packed POs match on every cycle `t` across all `5` clock domains.
2. **Functional Transfer (`Baochip1xAudit.qBaochip1x_functional_traceEquiv`):** At `testSe = 0#1 ∧ ClockTicks5.allActive`, `qBaochip1xSiliconWrap` reduces identically to clean `qBaochip1x`.
3. **`1,248`-FF ATPG Erasure (`RtlBridgeSpecs.qRam1w1rs_obs_irrelevant`) & `412`-FF Debug Decoupling (`CoreBridge.qVexRiscvCore_debugIdle_decouples_cpu`):** Erases all `18` SRAM wrappers' `aclk↓` ATPG flops in functional mode (`cmBist = 0 ∧ cmAtpg = 0`) and isolates `stepCpuAclk` (`4,213` FF) under `DebugAclkIdle`.
4. **Concrete `11,548`-FF Netlist → `Rv32Trace` Refinement (`Baochip1xRefinesRv32.baochip1x_netlistTrace_refines_rv32_of_dispatch`):**
   - `CoreInvConcrete` + `CoreInvPreservation` prove reset establishment and inductive preservation of the 10-unit `CoreInvBundle`.
   - `CoreRefinesStep` + `CoreRefinesDispatch` prove the 9-way single-step ISA refinement `vexCore_refines_rv32_dispatch` across RV32I ALU/branch/shift, RV32M mul/div, RV32A AMO/LR/SC, Zkn AES, Zicsr, Sv32 MMU/TLB, trap/xret, and stutter steps.
   - `Baochip1xRefinesRv32.baochip1x_refines_rv32_dispatch` proves `16`-macro cache SRAM command transparency (`qStepVexCacheSrams_projCmds_transparent`) and whole-chip core extraction (`baochip1xSiliconWrap_step_vex_eq`), instantiating `CoreRefinesRv32` directly on live `11,548`-FF `qBaochip1xSiliconWrap.stepFn`.
   - `Baochip1xSiliconCert.wholeChipNetlistRefinesRv32` composes `siliconWrapTraceEquiv` with `baochip1x_refines_rv32_dispatch` via `CoreInv.netlistTrace_refines_rv32_of_traceEquiv` to deliver a **concrete, zero-hypothesis `k`-cycle theorem directly from the taped-out `11,548`-FF netlist coupled to `CacheRams16` to `Rv32Trace`**!

### 5.3 Component & Datasheet Specifications (`Bao1x/Verify/Specs/`, `<= std3`)
All microarchitectural units carry independent kernel-checked proofs (`<= std3`, `0` `sorry`):
- **Decode & RVC (`Rv32DecodeRef`, `DecodeSpecs`):** `rv32Decode_legal_eq_ctrlOf_full`, `rv32Legal_eq_isa`, symbolic quadrant `rvcDecomp_eq_expandSpec` across all `2^16` halfwords.
- **RV32I/M/A/Zkn Datapath (`Rv32DatapathRef`, `DatapathIsaSpecs`, `CoreUnitsSpecs`, `RtlBridgeSpecs`):** `intAlu_eq_rv32i`, `branchUnit_eq_rv32i`, 64-bit `mul_3stage_eq_rv32m`, restoring-division `div_rv32m_spec`, 9-op `amoAlu_eq_rv32a`, exhaustive 4,096-case FIPS-197 `aesZkn_pipelineComb_eq_isa`, LSU specs.
- **Pipeline, RegFile, CSR, MMU, Caches & Debug (`CoreStageSpecs`, `PipeArbFetchRegSpecs`, `CsrMmuSpecs`, `CacheSpecs`, `DebugSpecs`):** `x0 = 0` preservation, `dbusAxi` W-before-R fence & AW/AR mutex, `csrTrap_wbTrapXret_spec`, `sv32Translate_{itlb,dtlb}_spec`, `mmu_ptwState_isArch_preserved`, 128-cycle cache flush, JTAG 5-tick reset & `stepDebugAclk_preserves_debugIdle`.
- **SoC Fabric & Peripherals (`AxiFabricSpecs`, `SocDatasheetSpecs`, `SocLiveDatasheetSpecs`, `SocUnitsSpecs`, `SocBridge`):** `adapter_rd_mRready_inv_preserved`, `crossbar_asyncRst_exact_partition` (`713+3+38`), `syncFifo_hwInv_no_rdw`, `ticktimer_lockout_suppresses_alarm`, `csrBridge_aw_ar_mutex`, `eventMgr_irqOut_iff`, `coreUserEncode_hamming_ge_2`, `qCramAxiSoc_asyncRst_exact_1210_3`.

---

## 6. Quick Verification Commands

```bash
# 1. Build core Bao1x TraceEquiv + concrete 11,548-FF RV32 refinement stack (no netlist required)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake build LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit \
             LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32

# 2. Fetch / verify the taped-out netlist (pinned SHA-256)
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist

# 3. Build default CI targets (incl. live Sha256Attest) + LiveWholeChip
cd LeanQbe/T/Examples/Quartz/Bao1x/Netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist ./check.sh
```
