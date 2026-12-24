# Baochip-1x Main-Chip Verification Architecture (`cram_axi` + `VexRiscvAxi4`)

*Target audience: Lean 4 and RTL / gate-level hardware engineers.*

This document describes how [`LeanQbe/T/Examples/Quartz/Bao1x/`](README.md) and
[`tier1/Bao1xNetlist/`](../../../../../tier1/Bao1xNetlist/README.md) model the taped-out Baochip-1x
main SoC (`cram_axi`, `11,548` physical flip-flops across a 5-stage `RV32IMAC`+`Zkn`+`Sv32`
`VexRiscvAxi4` core, AXI4 fabric, `18` cut SRAM macro wrappers, and dual-clock CSR peripherals) in
Quartz, prove single-step equivalence between `qBaochip1xSiliconWrap` and the elaborated silicon
model `siliconStepOfElabWire` extracted from SHA-256-pinned
[`vex-labeled-redacted-clean.v`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v)
(`9,602,800` bytes, SHA-256 `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`,
paired with
`VSP1` `ByteSpanNetlistSat`) using `8` QBE-compiled, machine-checked x86-64 JIT images via
`LeanQbe.Attest.runExec(Batch)` (without external CLI tools or an abstract `FrontEndLowering`
hypothesis), and compose that equivalence into `LiveWholeChip.Live.baochip1x_silicon_verified` /
`Live.silicon_correctness`.

For the separate BIO (`bio_bdma`, `11,849` FF) coprocessor verification effort, see
[`Bio/README.md`](Bio/README.md).

---

## 1. Architecture and Trust Boundary

The stack separates **Tier-0 pure `<= std3` RTL, verification, and theorem cores**
(`LeanQbe/T/Examples/Quartz/Bao1x/{Arch,Verify,Netlist}/` + `Cec/` + `WordAigNative/`) from
**Tier-1 JIT-attested orchestration** (`tier1/Bao1xNetlist/`), connected via
`Cec/Netlist/SiliconMiterBridge.lean` (`baochip1xSiliconCorrectness_of_zero_gap_posts`) across `8`
verified x86-64 JIT images:

```mermaid
flowchart TD
  NL["Raw Verilog Bytes: vex-labeled-redacted-clean.v (9,602,800 B)<br/>SHA-256 pinned + 11,548 FFs, 5 clocks, 18 cut SRAMs"]
  CL["Bao1x/Netlist/{StdCells51,StdCellsSeq,CellLibAudit} + tier1 WrapperAudit<br/>6 SHA-256 digests + 114 TSMC cells + 12 in-kernel wrappers"]
  VSP["NativeVerilogSpan (VSP1)<br/>ByteSpanNetlistSat (byte-span partition + ELAG consistency)"]
  ELAG["NativeElabAig (ELAG + EMAP)<br/>siliconStepOfElabWire -> origProb.outs[*].2 (91,934 silicon gates)"]

  ARCH["Bao1x/Arch/* (36 files, <= std3)<br/>qBaochip1xSiliconWrap (11,548 FF, 5 clocks)"]
  QWC["Netlist/QuartzWordCerts (<= std3, 0 _native_obs)<br/>62-mod 98,160-op W2AG v1 baochip1xModWordPkg"]
  MWW["NativeWordAig (24-fn, MWW1 21.7 MB, 100 call frames)<br/>qBaochip1xSiliconWrap.stepFn -> origProb.outs[*].1 (135,203 Gold gates)"]

  MITER["Full Step Miter origCec2BA (1.93 MB, 227,137 gates, 13,867 outs)<br/>NativeShardCover (48 trim + cover) + NativeMulCut v2 (2 cut + MCL1)<br/>+ Tier1.Host.CecX64 (48 pos + 6 mut) + Tier1.Host.AriscaWasmX64 (4 BVP1 lanes)"]

  BRIDGE["Cec/Netlist/SiliconMiterBridge + Netlist/SiliconMiterBao1x (<= std3, 0 FrontEndLowering)<br/>baochip1xSiliconCorrectness_of_zero_gap_posts + kernel BijectiveRMap 11548"]
  VER["Bao1x/Verify/* (333/333 bao1x.txt <= std3)<br/>CorrectnessSpec + DatasheetTheorems + Bao1xEndToEnd + CT-2/CT-3 (Bao1xCtEndToEnd)"]
  THM["tier1/Bao1xNetlist/LiveWholeChip.lean<br/>Live.baochip1x_silicon_verified<br/>(<= std3 + 112 positive _native_obs across 8 verified x86-64 images)"]

  NL -->|"NativeHmacHkdf SHA-256"| VSP
  VSP --> ELAG
  CL --> THM
  ARCH --> QWC
  QWC --> MWW
  MWW -->|"origProb.outs[*].1"| MITER
  ELAG -->|"origProb.outs[*].2"| MITER
  MITER --> BRIDGE
  VER --> BRIDGE
  BRIDGE --> THM
```

### 1.1 Four-File Auditor Reading Guide

1. **[`Verify/Baochip1xCorrectnessSpec.lean`](Verify/Baochip1xCorrectnessSpec.lean) &
   [`Verify/SiliconDatasheetTheorems.lean`](Verify/SiliconDatasheetTheorems.lean) (`<= std3`, zero
   AIG/CEC/SAT/QBE imports):** Defines `SiliconFunctionalPins`, `2,319`-bit `projSiliconOut`,
   `SiliconStepEquiv`, closed-loop `(siliconStep ⊗ ChipRams18)` execution, whole-chip isolation on
   `siliconStep`, SHA-256-pinned `SiliconArtifactRoot`, `Baochip1xSiliconCorrectness`,
   `transfer_hyperproperty`, and `11` silicon-level 2-trace security and 1-trace SoC datasheet
   corollaries.
2. **[`Netlist/CellLibAudit.lean`](Netlist/CellLibAudit.lean) (`<= std3`) &
   [`tier1/Bao1xNetlist/WrapperAudit.lean`](../../../../../tier1/Bao1xNetlist/WrapperAudit.lean)
   (`<= std3` + `2` SHA-256 `_native_obs`):** `6` pinned SHA-256 digests, `114` `tsmcLib` entries +
   `12` composite Verilog wrappers (`Cells/tsmc_seq_wrappers.v`), `13` kernel-checked
   `CellLibAudit` theorems, and `WrapperAudit.compositeWrappersRawReactive_verified`.
3. **[`Cec/Netlist/SiliconMiterBridge.lean`](../../Cec/Netlist/SiliconMiterBridge.lean) (`<= std3`)
   & [`tier1/Bao1xNetlist/WholeAttest.lean`](../../../../../tier1/Bao1xNetlist/WholeAttest.lean)
   (`234` LOC, `<= std3`):** `baochip1xSiliconCorrectness_of_zero_gap_posts` and
   `WholeAttest.Baochip1xZeroGapSiliconCert`, combining left `MWW1`, right `VSP1`+`ELAG`+`EMAP`,
   full miter `ShardCover`+`MulCut` v2 (`MCL1`)+`CEC`+`ARiSCA`, and `BoundaryAlign` without a
   `FrontEndLowering` parameter.
4. **[`tier1/Bao1xNetlist/LiveWholeChip.lean`](../../../../../tier1/Bao1xNetlist/LiveWholeChip.lean)
   (`<= std3` + `_native_obs`):** Executes all `8` verified x86-64 JIT images, declares
   `Live.baochip1x_silicon_verified`, `Live.silicon_correctness`,
   `Live.atpg_two_trace_noninterference`, `Live.silicon_runs_addMul32`,
   `Live.silicon_runs_sumArray32`, `Live.bijective_rmap_11548` (`<= std3`), and `6` mutant checks,
   and runs compile-time `auditStd3PlusNativeObs` (`imgs == 8`, `>= 110` obs, `0` custom axioms).

### 1.2 Trust Boundary

| Layer | Modules / Artifacts | Trust Assumption | Verification / Audit Mechanism |
| :--- | :--- | :--- | :--- |
| **1. Lean 4 Kernel** | `Arch/`, `Verify/` (incl. `KrakenRefines` M3/`CT-2` & `EndToEnd` M4/`CT-3`), `Quartz/Backend/{ModularFlatten,WordAigNative}`, `Cec/{VerilogSpanNative,ElabAigNative,ShardCoverNative,MulCutNative}`, `Cec/Netlist/{ReactiveSemantics,RMapBijectivity,SiliconMiterBridge}`, `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,QuartzWordCerts,SiliconMiterBao1x}`, `tier1/Bao1xNetlist/WholeAttest` | Trusted (standard Lean 4 kernel, `<= std3`) | `#guard_msgs`, `audit_axioms`, `scripts/headlines.d/bao1x.txt` (`333/333`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` unsafe). |
| **2. `8` Verified x86-64 JIT Images** | `NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`, `NativeShardCover`, `NativeMulCut`, `Tier1.Host.CecX64`, `Tier1.Host.AriscaWasmX64` | Machine-checked QBE→x86-64 proofs + narrow `_native_obs` runtime execution axiom | Pinned image digests via `LeanQbe.Attest.runExec(Batch)`; `auditStd3PlusNativeObs` enforces `imgs == 8` and `<= std3` + pinned `_native_obs` (`112` positive obs, checked `>= 110`, plus `6` separate mutant obs). |
| **3. Standard-Cell Library & Pinned Artifacts** | `Netlist/StdCells{51,Seq}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v`, `Netlist/CellLibAudit.lean`, `tier1/Bao1xNetlist/WrapperAudit.lean` | Auditable TCB (`~1,000` LOC Lean + `203` LOC Verilog) | Verified x86-64 `sha256HashProc` checks `4` files at build time (`vex-labeled-redacted-clean.v`, both wrapper `.v` files, `StdCells51.lean`); `13` `CellLibAudit` + `12/12` in-kernel `WrapperAudit` `RawNetlistReactiveRound` proofs. |
| **4. Miter & `VSP1` Structural Checkers** | `QuartzWordCerts` + `WordAigNative`, `ElabAigNative`, `VerilogSpanNative`, `ShardCoverNative`, `MulCutNative` v2, `SiliconMiterBridge` | Verified via layers 1–2 (replaces abstract `FrontEndLowering` parameter) | Connects `qBaochip1xSiliconWrap.stepFn` to `siliconStepOfElabWire w` and verifies `VSP1` contiguous byte-span partitioning of `vex-labeled-redacted-clean.v` and `ELAG` structural consistency. |
| **5. Netlist Elaborator (`nlBs → ElabAigWire`)** | `Cec/Netlist/{Parser,Hier,ClockTrace,Lower}`, `D-MB-CDN` async-clear override (`MB{2,4}SRLSDFCNQD`), `tieUndrivenModOutputs`, CTS clock aliasing, `ElabAigNative/Emit.lean` (`emitElabAigWitness`) | **Trusted (in TCB)** | `VSP1` (`ByteSpanNetlistSat`) checks byte-span partitioning and `ELAG` consistency, not Verilog cell semantics or port-to-net semantic binding in raw bytes; the elaborator therefore remains in the TCB (cross-checked against `qBaochip1xSiliconWrap` by CEC and ARiSCA). |
| **6. Untrusted Alignment & Witness Emitters** | `Netlist/WholeChipAlign.lean`, `ModEmit.lean`, `SiliconEmit.lean`, `NativeWitnessEmit.lean` | Untrusted | Outputs checked fail-closed by kernel `Live.bijective_rmap_11548`, kernel `BoundaryAlign`, the `8` verified x86-64 JIT images, and `6/6` negative-control mutants (`rc = 10`). |

---

## 2. Quartz Semantics & Modular Flattening (`Quartz/` + `QuartzWordCerts`)

Quartz is a typed, deeply embedded PHOAS hardware language (`LeanQbe/T/Examples/Quartz/Syntax.lean`)
with `QType.pack`/`QType.unpack` bijections (`hasNoPadding = true`).

- **Modular flattening (`ModularFlatten` + `QuartzWordCerts`):** Rather than bitblasting the
  `11,548`-FF SoC inside Lean's kernel, `ModularFlatten.flattenModQSeq` flattens the `62`-module
  hierarchy (`98,160` `ModWordOp`s, `1.73 MiB` `W2AG` v1) without inlining child bodies, proving
  `QuartzWordCerts.baochip1xModWordPkg_sound` (`<= std3`, `0` `_native_obs`) compositionally in
  Lean's kernel.
- **Left-half lowering check (`WordAigNative` + `NativeWordAig`):**
  `ModEmit.buildBaochipModWordToMiterWitnessBA` folds the `7` `piConsts` and `36` `goldPiAlias` at
  `rootInLits`, strashes AND gates (`210,058 → 135,203` Gold gates), and emits a `21.7 MB` `MWW1`
  witness across all `100` dynamic call frames (`99` `.call`s + root), checked in x86-64 by
  `modWordToMiterCheckProc` (`NativeWordAig.wordAigReal`, `rc = 1#64`).

---

## 3. Gate-Level Netlist, Raw Verilog Spans & Multi-Clock Semantics

The silicon target is `cram_axi` inside
[`vex-labeled-redacted-clean.v`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v)
(`9,602,800` bytes, SHA-256 `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`):
- **5 Independent Clock Domains (`ClockTicks5`):** `8,853 aclk↑` + `1,362 always_on↑` +
  `1,248 aclk↓` + `84 tck↑` + `1 tck↓` = `11,548` FF.
- **3 Physical Reset Classes:** `10,335` sync/no-reset + `1,210` active-low async-clear
  (`D-MB-CDN`) + `3` active-low async-set (`SDFSNQOPPSBD`), preserving `38` sync-only crossbar
  arbiter flops.
- **`18` Cut `rdram*` SRAM Macros (`allowBlackboxOracle = false`):** Coupled closed-loop in
  `Baochip1xCorrectnessSpec` via `ChipRams18` across all `2,319` connected POs.
- **Right-half check (`NativeVerilogSpan` + `NativeElabAig`):** `verilogSpanCheckProc` verifies
  `VSP1` contiguous byte-span partitioning of the SHA-256-pinned `vex-labeled-redacted-clean.v`
  bytes and `ELAG` structural/dead-net self-consistency (`ByteSpanNetlistSat`), `elabAigCheckProc`
  verifies the `ELAG` gate-level lowering (`11,548` FF, `91,934` silicon gates), and
  `elabToMiterCheckProc` verifies the `EMAP` embedding into `origProb.outs[*].2`. Because `VSP1`
  does not parse Verilog cell semantics, the Lean netlist elaborator (`nlBs → w : ElabAigWire`)
  remains in the TCB.

---

## 4. Full-Miter Closure, Silicon Corollaries & RV32 Refinement

1. **Miter equivalence (`origCec2BA`: `1.93 MB`, `227,137` gates, `13,867` outputs):**
   - `NativeShardCover`: `48/48` `trimWitnessProc` COI-trimmed shards + `1/1` `maskCoverProc`
     (`13,867/13,867` outputs).
   - `NativeMulCut` v2: `2/2` `aigCutSubstCheckProc` (Gold + Impl `132`-FF `MulStage1`) + `1/1`
     `mulCutLinkCheckProc` (`MCL1`) linking `mul1Sub`, `mul1Shell`, and all `4` `BVP1` lanes.
   - `Tier1.Host.CecX64` (`48` positive `rc = 20` + `6` negative-control mutants `rc = 10`) +
     `Tier1.Host.AriscaWasmX64` (`4` `16×16` `BVP1` lanes `rc = 20`).
2. **Closed ground theorem (`LiveWholeChip.Live.baochip1x_silicon_verified`):**
   - Composed via `SiliconMiterBridge.baochip1xSiliconCorrectness_of_zero_gap_posts` (`<= std3`),
     inhabiting `Baochip1xSiliconCorrectness Baochip1xTcbRoot Live.siliconStep Live.rmap
     Live.invBit` and `ByteSpanNetlistSat` on `vex-labeled-redacted-clean.v`.
   - Instantiates `(Live.siliconStep ⊗ ChipRams18) → Rv32Trace` ISA refinement,
     `SiliconArtifactRoot`, `transfer_hyperproperty`, the `11` corollaries in
     `SiliconDatasheetTheorems.lean` (including `Live.atpg_two_trace_noninterference`, 2-trace
     `CoreUser` Hamming separation, Mailbox zero-RDW, CSR bridge AW/AR mutex, Ticktimer lockout,
     and 20-bank IrqArray), M4 (`Bao1xEndToEnd`, `9` `<= std3` theorems; `Live.silicon_runs_addMul32`
     and `Live.silicon_runs_sumArray32` instantiated directly), and `CT-2`/`CT-3`
     (`Bao1xCtRefinesKraken` & `Bao1xCtEndToEnd`, `6` `<= std3` constant-time theorems eliminating
     `Kraken.RISCV` and the RV32 compiler from exported statements).

---

## 5. Assumptions and Limitations

- **`VSP1` and netlist-elaborator TCB**: `VSP1` (`ByteSpanNetlistSat`) checks contiguous
  byte-span partitioning of `vex-labeled-redacted-clean.v` and `ELAG` structural consistency rather
  than
  parsing Verilog cell semantics; the Lean netlist elaborator (`Parser`, `Hier`, `ClockTrace`,
  `Elab`, `D-MB-CDN` async-clear override, `tieUndrivenModOutputs`, CTS clock aliasing,
  `emitElabAigWitness`) therefore remains in the TCB for `nlBs → w`.
- **External SRAM arrays (`ChipRams18`)**: The `18` `rdram*` macros are cut at their macro pins and
  modeled by `Verify/SramModel.lean`; internal SRAM transistor arrays are not modeled.
- **Functional pin ties (`SiliconFunctionalPins`)**: Equivalence assumes `testSe = 0`, `7` DFT/BIST
  zero ties, and `36` shared physical pin equalities.
- **Confirmed silicon caveats**: All top-level ISA refinement certificates expose the `4` caveats
  in [`Verify/AuditCaveats.lean`](Verify/AuditCaveats.lean) (`NoAesMemStall`, `NoIoAtomics`,
  `TlbSingleHitDiscipline`, `SiliconCsrSemantics`).
- **Out of scope**: Analog timing, setup/hold, CDC metastability, power/EM side channels, and
  physical fault injection. External vendor simulation files (`stdcells_rtl.v`, `mbdff.v`) are
  pinned by digest in `CellLibAudit.lean`, not re-parsed at build time in the main-chip flow.

---

## 6. Quick Verification Commands

```bash
# 1. Audit all 333 Tier-0 Bao1x headlines (<= std3, no netlist required)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt

# 2. Build netlist-free Tier-1 CI targets
(cd tier1 && lake build Bao1xNetlistCore Bao1xNetlist)

# 3. Fetch pinned public vex-labeled-redacted-clean.v and build LiveWholeChip (x86-64)
LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist
(cd tier1 && BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist lake build Bao1xLiveWholeChip)
```
