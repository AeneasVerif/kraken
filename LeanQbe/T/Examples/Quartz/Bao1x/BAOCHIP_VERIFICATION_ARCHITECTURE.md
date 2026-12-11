# Baochip-1x Hardware Verification Architecture, Semantics & Zero-Gap Correctness Statements

*Target audience: Lean 4 experts experienced in RTL / gate-level hardware design, with no prior context about this codebase.*

This document explains how `LeanQbe/T/Examples/Quartz/Bao1x/` and `tier1/Bao1xNetlist/` model the taped-out **Baochip-1x** SoC (`cram_axi`, **`11,548` physical flip-flops** across a 5-stage RV32IMAC+Zkn+Sv32 `VexRiscvAxi4` core, AXI4 fabric, 18 cut SRAM macro wrappers, and dual-clock CSR peripherals) in the deeply embedded Lean 4 hardware DSL (**Quartz**), prove **zero-gap equivalence** directly to the raw post-layout gate-level Verilog bytes of `vex-redacted-clean.v` in-process via LeanQbe's **`8` verified x86-64 JIT images** (`LeanQbe.Attest.runExec(Batch)`, **zero external CLI binaries, zero `FrontEndLowering` hypothesis**), and lift that equivalence to a concrete, closed, zero-hypothesis **`11,548`-FF Silicon → `Rv32Trace` + Turnkey Datasheet/Security Ground Theorem** (`LiveWholeChip.Live.baochip1x_silicon_verified` / `Live.silicon_correctness`).

---

## 1. End-to-End Zero-Gap Architecture & Trust Boundary

The verification stack separates **Tier-0 pure `<= std3` RTL, verification, and checkers** (`LeanQbe/T/Examples/Quartz/Bao1x/{Arch,Verify,Netlist}/` + `Cec/` + `WordAigNative/`) from **Tier-1 JIT-attested orchestration** (`tier1/Bao1xNetlist/`), connected via `Cec/Netlist/SiliconMiterBridge.lean` (`baochip1xSiliconCorrectness_of_zero_gap_posts`) across all **`8` verified x86-64 JIT images**:

```mermaid
flowchart TD
  NL["Raw Verilog Bytes: vex-redacted-clean.v (8.9 MB)<br/>SHA-256 pinned + 11,548 FFs, 5 clocks, 18 cut SRAMs"]
  CL["Bao1x/Netlist/{StdCells51,StdCellsSeq,CellLibAudit} + tier1 WrapperAudit<br/>6 SHA-256 digests + 114 TSMC cells + 12 in-kernel wrappers"]
  VSP["NativeVerilogSpan (VSP1 9.3 MB)<br/>ByteSpanNetlistSat directly on raw Verilog bytes"]
  ELAG["NativeElabAig (ELAG + EMAP)<br/>siliconStepOfElabWire -> origProb.outs[*].2 (91,934 silicon gates)"]

  ARCH["Bao1x/Arch/* (36 files, <= std3)<br/>qBaochip1xSiliconWrap (11,548 FF, 5 clocks)"]
  QWC["Netlist/QuartzWordCerts (<= std3, 0 _native_obs)<br/>62-mod 98,160-op W2AG v1 baochip1xModWordPkg"]
  MWW["NativeWordAig (24-fn, MWW1 21.7 MB, 100 call frames)<br/>qBaochip1xSiliconWrap.stepFn -> origProb.outs[*].1 (135,203 Gold gates)"]

  MITER["Full Step Miter origCec2BA (1.93 MB, 227,137 gates, 13,867 outs)<br/>NativeShardCover (48 trim + cover) + NativeMulCut v2 (2 cut + MCL1)<br/>+ Tier1.Host.CecX64 (48 pos + 6 mut) + Tier1.Host.AriscaWasmX64 (4 BVP1 lanes)"]

  BRIDGE["Cec/Netlist/SiliconMiterBridge + Netlist/SiliconMiterBao1x (<= std3, 0 FrontEndLowering)<br/>baochip1xSiliconCorrectness_of_zero_gap_posts + kernel BijectiveRMap 11548"]
  VER["Bao1x/Verify/* (339/339 bao1x.txt <= std3)<br/>CorrectnessSpec + DatasheetTheorems + Bao1xEndToEnd + CT-2/CT-3 (Bao1xCtEndToEnd)"]
  THM["tier1/Bao1xNetlist/LiveWholeChip.lean<br/>Live.baochip1x_silicon_verified (CLOSED ZERO-HYPOTHESIS GROUND THM)<br/>(<= std3 + 112 _native_obs across 8 verified x86-64 images)"]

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
1. **`Verify/Baochip1xCorrectnessSpec.lean` & `Verify/SiliconDatasheetTheorems.lean` (`<= std3`, zero AIG/CEC/SAT/QBE imports):** Defines `SiliconFunctionalPins`, exact `2,319`-bit `projSiliconOut`, non-vacuous `SiliconStepEquiv`, closed-loop `(siliconStep ⊗ ChipRams18)` execution, whole-chip isolation directly on `siliconStep`, SHA-256-pinned `SiliconArtifactRoot`, master certificate **`Baochip1xSiliconCorrectness`**, universal **`transfer_hyperproperty`**, and **`11` turnkey 2-trace security & 1-trace SoC datasheet theorems**.
2. **`Netlist/CellLibAudit.lean` (`<= std3`) & `tier1/Bao1xNetlist/WrapperAudit.lean` (`<= std3` + `2` SHA-256 `_native_obs`):** `6` pinned SHA-256 digests, `114` `tsmcLib` entries + `12` composite Verilog wrappers (`Cells/tsmc_seq_wrappers.v`), `13` kernel-checked `CellLibAudit` proofs, and **`WrapperAudit.compositeWrappersRawReactive_verified`**.
3. **`Cec/Netlist/SiliconMiterBridge.lean` (`<= std3`) & `tier1/Bao1xNetlist/WholeAttest.lean` (`~220` LOC, `<= std3`):** Zero-gap composition **`baochip1xSiliconCorrectness_of_zero_gap_posts`** and **`WholeAttest.Baochip1xZeroGapSiliconCert`** — uniting left `MWW1`, right `VSP1`+`ELAG`+`EMAP`, full miter `ShardCover`+`MulCut` v2 (`MCL1`)+`CEC`+`ARiSCA`, and `BoundaryAlign` with **zero `FrontEndLowering` parameter**.
4. **`tier1/Bao1xNetlist/LiveWholeChip.lean` (`<= std3` + `_native_obs`):** Executes all **`8` verified x86-64 JIT images**, declares the closed zero-hypothesis ground theorems **`Live.baochip1x_silicon_verified`**, **`Live.silicon_correctness`**, and **`Live.atpg_two_trace_noninterference`**, and enforces compile-time `auditStd3PlusNativeObs` (`imgs == 8`, `112` obs, `0` custom axioms).

### 1.2 Explicit Zero-Gap Trust Boundary

| Layer | Modules / Artifacts | Trust Assumption | Verification / Audit Mechanism |
| :--- | :--- | :--- | :--- |
| **1. Lean 4 Kernel** | `Arch/`, `Verify/` (incl. `KrakenRefines` M3/`CT-2` & `EndToEnd` M4/`CT-3`), `Quartz/Backend/{ModularFlatten,WordAigNative}`, `Cec/{VerilogSpanNative,ElabAigNative,ShardCoverNative,MulCutNative}`, `Cec/Netlist/{ReactiveSemantics,RMapBijectivity,SiliconMiterBridge}`, `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,QuartzWordCerts,SiliconMiterBao1x}`, `tier1/Bao1xNetlist/{WholeAttest,Layer4Bridge}` | Standard Lean 4 kernel (`<= std3`) | `#guard_msgs`, `audit_axioms`, `scripts/headlines.d/bao1x.txt` (`339/339`, `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` unsafe). |
| **2. `8` Verified x86-64 JIT Images** | `NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`, `NativeShardCover`, `NativeMulCut`, `Tier1.Host.CecX64`, `Tier1.Host.AriscaWasmX64` | Machine-checked QBE→x86-64 proofs + narrow `_native_obs` execution axiom | Pinned image digests via `LeanQbe.Attest.runExec(Batch)`; `auditStd3PlusNativeObs` enforces `imgs == 8` and strictly `<= std3` + `112` `_native_obs` on `Live.baochip1x_silicon_verified` (+ `6` mut obs). |
| **3. TSMC Cell Library & Disk Artifacts** | `Netlist/StdCells{51,Seq}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v`, `Netlist/CellLibAudit.lean`, `tier1/Bao1xNetlist/WrapperAudit.lean` | Auditable TCB (`~1,000` LOC Lean + `203` LOC Verilog) | Verified x86-64 `sha256HashProc` fail-closed check wired into `SiliconArtifactRoot`; `13` `CellLibAudit` + `12/12` in-kernel `WrapperAudit` `RawNetlistReactiveRound` proofs. |
| **4. Front-End Lowering Boundary** | **Eliminated (`0` unproved lowering hypotheses)** | **Fully Discharged** | Closed end-to-end by `QuartzWordCerts` + `WordAigNative` (left), `VerilogSpanNative` + `ElabAigNative` (right), `ShardCoverNative` + `MulCutNative` v2 (miter), and `SiliconMiterBridge` (composition). |
| **5. Untrusted Alignment & Emitters** | `Netlist/WholeChipAlign.lean`, `ModEmit.lean`, `SiliconEmit.lean`, `ElabAigNative/Emit.lean`, `NativeWitnessEmit.lean` | Untrusted | Checked 100% fail-closed by kernel `Live.bijective_rmap_11548`, kernel `BoundaryAlign`, all `8` verified x86-64 JIT images, and `6/6` negative-control mutants. |

---

## 2. Quartz Semantics & Modular Flattening (`Quartz/` + `QuartzWordCerts`)

Quartz is a strongly typed, bit-precise, deeply embedded PHOAS hardware language (`LeanQbe/T/Examples/Quartz/Syntax.lean`) with deterministic cast-free `QType.pack`/`QType.unpack` bijections (`hasNoPadding = true`).

- **Single-source semantics (`ModularFlatten` + `QuartzWordCerts`):** Rather than bitblasting the `11,548`-FF SoC inside Lean's kernel, `ModularFlatten.flattenModQSeq` flattens the `62`-module hierarchy (`98,160` `ModWordOp`s, `1.73 MiB` `W2AG` v1) **without inlining child bodies**, proving `QuartzWordCerts.baochip1xModWordPkg_sound` (`<= std3`, `0` `_native_obs`) compositionally in Lean's kernel.
- **Native Left-Half Lowering Closure (`WordAigNative` + `NativeWordAig`):** `ModEmit.buildBaochipModWordToMiterWitnessBA` folds the `7` `piConsts` + `36` `goldPiAlias` cleanly at `rootInLits`, strashes AND gates (`210,058 → 135,203` Gold gates, `-35.6%`), and emits a zero-copy `21.7 MB` `MWW1` witness across all `100` dynamic call frames (`99` `.call`s + root), verified live in x86-64 by `modWordToMiterCheckProc` (`NativeWordAig.wordAigReal`, `rc = 1#64`).

---

## 3. Gate-Level Netlist, Raw Verilog Spans & Multi-Clock Semantics

The as-manufactured silicon target is `cram_axi` inside `vex-redacted-clean.v` (`8.9 MB`, SHA-256 `b04ba39c...`):
- **5 Independent Clock Domains (`ClockTicks5`):** `8,853 aclk↑` + `1,362 always_on↑` + `1,248 aclk↓` + `84 tck↑` + `1 tck↓` = `11,548` FF.
- **3 Physical Reset Classes:** `10,335` sync/no-reset + `1,210` active-high async-clear (`D-MB-CDN`) + `3` active-high async-set (`SDFSNQOPPSBD`), preserving `38` sync-only crossbar arbiter flops.
- **Strictly `18` Cut `rdram*` SRAM Macros (`allowBlackboxOracle = false`):** Coupled closed-loop in `Baochip1xCorrectnessSpec` via `ChipRams18` across all `2,319` connected POs.
- **Right-Half Closure (`NativeVerilogSpan` + `NativeElabAig`):** `verilogSpanCheckProc` verifies `VSP1` (`9.3 MB`) directly over the raw `vex-redacted-clean.v` bytes (`ByteSpanNetlistSat`), `elabAigCheckProc` verifies the `ELAG` gate-level lowering (`11,548` FF, `91,934` silicon gates), and `elabToMiterCheckProc` verifies the `EMAP` embedding into `origProb.outs[*].2`.

---

## 4. Full-Miter Closure, Turnkey Silicon Corollaries & RV32 Refinement

1. **Zero-CLI Miter Equivalence (`origCec2BA`: `1.93 MB`, `227,137` gates, `13,867` outputs):**
   - `NativeShardCover`: `48/48` `trimWitnessProc` COI-trimmed shards + `1/1` `maskCoverProc` (`13,867/13,867` outputs).
   - `NativeMulCut` v2: `2/2` `aigCutSubstCheckProc` (Gold + Impl `132`-FF `MulStage1`) + `1/1` `mulCutLinkCheckProc` (`MCL1`) linking `mul1Sub`, `mul1Shell`, and all `4` `BVP1` lanes with zero unproved gaps.
   - `Tier1.Host.CecX64` (`48` positive `rc=20` + `6` negative-control mutants `rc=10`) + `Tier1.Host.AriscaWasmX64` (`4` `16×16` `BVP1` lanes `rc=20`).
2. **Master Zero-Gap Ground Theorem (`LiveWholeChip.Live.baochip1x_silicon_verified`):**
   - Composed via `SiliconMiterBridge.baochip1xSiliconCorrectness_of_zero_gap_posts` (`<= std3`), directly inhabiting `Baochip1xSiliconCorrectness Baochip1xTcbRoot Live.siliconStep Live.rmap Live.invBit` AND `ByteSpanNetlistSat` on `vex-redacted-clean.v` with **zero hypotheses**.
   - Immediately instantiates Use Cases 1A/1B/1C, Use Case 2 (`11,548`-FF `(Live.siliconStep ⊗ ChipRams18) → Rv32Trace` ISA refinement), Use Case 3 (`SiliconArtifactRoot`), universal `transfer_hyperproperty`, and all `11` turnkey corollaries in `SiliconDatasheetTheorems.lean` (including `Live.atpg_two_trace_noninterference`, 2-trace `CoreUser` Hamming separation, Mailbox zero-RDW, CSR bridge AW/AR mutex, Ticktimer lockout, and 20-bank IrqArray), plus M4 (`Bao1xEndToEnd`, `9` `<= std3` theorems) and `CT-2`/`CT-3` (`Bao1xCtRefinesKraken` & `Bao1xCtEndToEnd`, `6` TCB-free constant-time theorems).

---

## 5. Quick Verification Commands

```bash
# 1. Audit all 339 Tier-0 Bao1x headlines (<= std3, no netlist required)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt

# 2. Build all netlist-free Tier-1 CI targets
(cd tier1 && lake build Bao1xNetlistCore Bao1xNetlist)

# 3. Fetch pinned vex-redacted-clean.v and build the ZERO-GAP LiveWholeChip ground theorem
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist
(cd tier1 && BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist lake build Bao1xLiveWholeChip)
```
