# Baochip-1x (`cram_axi`) Quartz Zero-Gap Silicon-Equivalence & RV32 Refinement Audit Guide

This document is the self-contained auditor guide for the **Baochip-1x (`cram_axi` + `VexRiscvAxi4`) zero-gap formal silicon-equivalence, turnkey datasheet/security hyperproperty, and concrete `11,548`-FF RV32 ISA refinement stack** under `LeanQbe/T/Examples/Quartz/Bao1x/` and `tier1/Bao1xNetlist/`.

Everything culminates in **one 100%-closed, zero-hypothesis, zero-external-CLI ground theorem**:

- **Auditor Specification (`Verify/Baochip1xCorrectnessSpec.lean`, `Verify/SiliconDatasheetTheorems.lean`, `Verify/KrakenRefines/Bao1xCtRefinesKraken.lean`, `Verify/EndToEnd/Bao1x{,Ct}EndToEnd.lean`, `<= std3`):** Defines `SiliconFunctionalPins`, exact `2,319`-bit `projSiliconOut`, non-vacuous `SiliconStepEquiv`, closed-loop `(siliconStep ⊗ ChipRams18)` execution (`SiliconWithRams18Run` + totality `exists_run`), whole-chip isolation directly on `siliconStep` (`1,248`-FF ATPG erasure, `412`-FF debug decoupling, `1,210`/`3`/`38` async reset), SHA-256-pinned `SiliconArtifactRoot`, master certificate **`Baochip1xSiliconCorrectness`**, universal **`transfer_hyperproperty`**, **`11` turnkey 2-trace security & 1-trace SoC datasheet corollaries**, M3/M4 end-to-end execution (`9` `Bao1xEndToEnd` theorems), **`CT-2`** constant-time lockstep refinement (`Bao1xCtRefinesKraken`), and **`CT-3`** TCB-free end-to-end constant-time silicon proofs (`6` `Bao1xCtEndToEnd` theorems + `2` two-secret equal-cycle concrete witnesses) — **`339/339`** `scripts/headlines.d/bao1x.txt` headlines strictly `<= std3`.
- **Master Zero-Gap Tier-0 Bridge (`Cec/Netlist/SiliconMiterBridge.lean` + `Netlist/SiliconMiterBao1x.lean`, `<= std3`, zero ISA/solver/Attest imports):** **`baochip1xSiliconCorrectness_of_zero_gap_posts`** completely eliminates `FrontEndLowering` and `NativeLayer4Lowering`, uniting:
  - Left half (`WordAigNative.modWordToMiterCheckProc` + `QuartzWordCerts.baochip1xModWordPkg_sound`): `qBaochip1xSiliconWrap.stepFn → origProb.outs[*].1`,
  - Right half (`VerilogSpanNative.verilogSpanCheckProc` + `ElabAigNative.{elabAigCheckProc,elabToMiterCheckProc}`): SHA-256-pinned raw Verilog bytes `vex-redacted-clean.v` → `ByteSpanNetlistSat` → concrete `siliconStepOfElabWire` → `origProb.outs[*].2`,
  - Full miter equivalence (`ShardCoverNative.{trimWitnessProc,maskCoverProc}` + `MulCutNative.{aigCutSubstCheckProc,mulCutLinkCheckProc}` + `cecProc` × `48` + `shippedAriscaProc` × `4`).
- **Closed Zero-Hypothesis Live Ground Theorem (`tier1/Bao1xNetlist/LiveWholeChip.lean`):**
  - **`LiveWholeChip.Live.baochip1x_silicon_verified`** (with alias **`LiveWholeChip.Live.silicon_correctness`**):
    ```lean
    Baochip1xSiliconCorrectness Baochip1xTcbRoot Live.siliconStep Live.rmap Live.invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire Live.vspWitBytes.toList = some v ∧
      ∀ inp st, ByteSpanNetlistSat Live.vexRedactedClean_bytes.toList Live.siliconWire v ...)
    ```
    **ZERO `FrontEndLowering` parameter, ZERO unproved witnesses, ZERO custom axioms, ZERO external CLI binaries!** Strictly `<= std3` + `112` narrow `_native_obs` axioms across **`8` verified x86-64 JIT images** (`NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`, `NativeShardCover`, `NativeMulCut`, `Tier1.Host.CecX64`, `Tier1.Host.AriscaWasmX64`).

Core Lean modules (`Arch/`, `Verify/`, `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,WholeChipAlign,QuartzWordCerts}`) and CI Tier-1 targets (`tier1/Bao1xNetlist` — `Bao1xNetlistCore`, `Bao1xNetlist`) compile with **zero compile-time dependency** on `vex-redacted-clean.v`. Building the opt-in `Bao1xLiveWholeChip` target reads `vex-redacted-clean.v` via `BAOCHIP_NETLIST_DIR` (fallback `/tmp/bao1x_netlist`, fetched with `Netlist/fetch_netlist.sh`) and executes all `8` verified x86-64 JIT images in-process.

---

## 1. Executive Summary

| Metric | Verified Result | Ground-Truth Module / Theorem |
| :--- | :--- | :--- |
| **Auditor-Facing Correctness Spec** | **`Baochip1xSiliconCorrectness`** + **`transfer_hyperproperty`** + **`11` turnkey datasheet/security thms** + **M4/`CT-2`/`CT-3`** (`339/339` `bao1x.txt` `<= std3`) | `Verify/{Baochip1xCorrectnessSpec,SiliconDatasheetTheorems,KrakenRefines/Bao1xCtRefinesKraken,EndToEnd/Bao1x{,Ct}EndToEnd}.lean` |
| **Zero-Gap Tier-0 Master Bridge** | **`baochip1xSiliconCorrectness_of_zero_gap_posts`** (`0` `FrontEndLowering`, `<= std3`, `0` ISA/Attest imports) | `Cec/Netlist/SiliconMiterBridge.lean`, `Netlist/SiliconMiterBao1x.lean` |
| **Closed Ground Silicon Theorem** | **`Live.baochip1x_silicon_verified`** / `Live.silicon_correctness` (`0` hypotheses, `<= std3` + `112` `_native_obs`, `8` x86-64 images) | `Netlist/ZeroGapCore.lean, tier1/Bao1xNetlist/{WholeAttest,ZeroGapBridge,LiveWholeChip}.lean` |
| **Left Half (`Quartz → origCec2`)** | **`62`-module `98,160`-op `baochip1xModWordPkg`** (`1.73 MiB` `W2AG` v1, `100` call frames, `21.7 MB` `MWW1`, `135,203` folded Gold gates; `24`-fn `NativeWordAig`) | `Netlist/QuartzWordCerts.lean`, `WordAigNative/{ModSound,ModEmit}.lean`, `NativeWordAig` |
| **Right Half (`Verilog → origCec2`)** | **`VSP1` (`9.3 MB`)** `ByteSpanNetlistSat` on `vex-redacted-clean.v` + **`ELAG` (`11,548` FF)** + **`EMAP`** (`91,934` silicon gates) | `VerilogSpanNative/{Cert,SiliconEmit}`, `ElabAigNative/{Cert,Emit}`, `NativeVerilogSpan`, `NativeElabAig` |
| **Full Miter & `MulStage1` Closure** | **`48/48` `trimWitnessProc` + `13,867/13,867` `maskCoverProc` + `2/2` `aigCutSubstCheckProc` + `1/1` `mulCutLinkCheckProc` (`MCL1`) + `48` `cecProc` + `4` `shippedAriscaProc` + `6` mutants** | `NativeShardCover`, `NativeMulCut`, `Tier1.Host.{CecX64,AriscaWasmX64}` |
| **In-Kernel `12`-Wrapper Audit** | **`12 / 12` composite wrappers** parsed & proved against `RawNetlistReactiveRound` + SHA-256 pinned | `tier1/Bao1xNetlist/WrapperAudit.lean` (`compositeWrappersRawReactive_verified`) |
| **Kernel-Checked Bijective `RMap`** | **`Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap`** (`<= std3`, `0` `_native_obs`) | `Cec/Netlist/RMapBijectivity.lean` (`PackedPerm16k.bijectiveRMap_of_checkedPerm`) |
| **Verified x86-64 SHA-256 Root** | `vex-redacted-clean.v` + `tsmc_seq_wrappers.v` + `StdCells51.lean` wired directly into `SiliconArtifactRoot` | `tier1/Bao1xNetlist/{Sha256Attest,LiveWholeChip}.lean` (`NativeHmacHkdf`) |
| **Concrete `11,548`-FF RV32 ISA Refinement** | Zero-hypothesis `(siliconStep ⊗ ChipRams18) → Rv32Trace` + `11` turnkey 2-trace & datasheet theorems | `Verify/Invariants/Baochip1xRefinesRv32.lean`, `Verify/SiliconDatasheetTheorems.lean` |
| **Auditable Silicon TCB Surface** | **`~1,000` LOC Lean** + `203` LOC Verilog (`6` pinned SHA-256 digests, `13` `CellLibAudit` + `12` in-kernel `WrapperAudit` proofs) | `Netlist/{StdCells51,StdCellsSeq,CellLibAudit}.lean`, `tier1/Bao1xNetlist/WrapperAudit.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v` |

---

## 2. Four-File Auditor Reading Guide

An independent auditor does **not** need to read `30,000+` lines of RTL or proof scripts to check what is proved and what is trusted. Inspect **four files in order**:

1. **`Verify/Baochip1xCorrectnessSpec.lean` & `Verify/SiliconDatasheetTheorems.lean` (`<= std3`, zero AIG/CEC/SAT/QBE imports):**
   - Read `SiliconFunctionalPins` (the exact `7` zero DFT/BIST/user pin ties and `36` shared physical pin equalities), `SiliconOut` / `projSiliconOut : Baochip1xOut.interp → BitVec 2319` (`projChipRams18Cmd_of_projSiliconOut`), and non-vacuous `SiliconStepEquiv`.
   - Read the master certificate **`Baochip1xSiliconCorrectness`** (`SiliconArtifactRoot`, `multiClockChip18Equiv` across all `5` clock domains & `18` behavioral SRAMs from every arbitrary power-on state `a0 : BitVec 11548`, `synchronousEquiv`, `atpgErasure`/`debugDecoupling`/`asyncReset` directly on `siliconStep`, `rv32Refinement`, and universal `transfer_hyperproperty`), plus the `11` turnkey silicon corollaries in `SiliconDatasheetTheorems.lean` (2-trace ATPG noninterference, 2-trace `CoreUser` Hamming-distance `≥ 2`, sticky lock, JTAG debug idle isolation, AXI adapters, CSR bridge AW/AR mutex, Mailbox zero-RDW, Ticktimer lockout, IdleSleep `sleepReq`, CramsocTimer/D11cTime, and 20-bank IrqArray).
2. **`Netlist/CellLibAudit.lean` (`<= std3`) & `tier1/Bao1xNetlist/WrapperAudit.lean` (`<= std3` + `2` SHA-256 `_native_obs`):**
   - Inspect the `6` pinned SHA-256 artifact digests, the `114` `tsmcLib` entries + `12` composite Verilog wrappers (`Cells/tsmc_seq_wrappers.v`), `13` kernel-checked `CellLibAudit` theorems, and **`WrapperAudit.compositeWrappersRawReactive_verified`**.
3. **`Cec/Netlist/SiliconMiterBridge.lean` (`<= std3`) & `tier1/Bao1xNetlist/WholeAttest.lean` (`~220` LOC, `<= std3`):**
   - Inspect **`baochip1xSiliconCorrectness_of_zero_gap_posts`** and **`WholeAttest.Baochip1xZeroGapSiliconCert`** — zero `FrontEndLowering`, uniting left `ModWordLeftBundle`, right `ElabRightBundle`, full miter `FullMiterNativeBundle`, and constructive `BoundaryAlign` directly into `Baochip1xSiliconCert` + `ByteSpanNetlistSat`.
4. **`tier1/Bao1xNetlist/LiveWholeChip.lean` (`<= std3` + `_native_obs`):**
   - Inspect `attest_baochip1x_whole_chip`: verified x86-64 `sha256HashProc`, kernel `Live.bijective_rmap_11548`, `VSP1` (`verilogSpanCheckProc`), `ELAG` (`elabAigCheckProc`), `EMAP` (`elabToMiterCheckProc`), `MWW1` (`modWordToMiterCheckProc` on `baochip1xModWordPkg` + `135,203`-gate Gold AIG), `48` `trimWitnessProc` + `1` `maskCoverProc`, `2` `aigCutSubstCheckProc` + `1` `mulCutLinkCheckProc` (`MCL1`), `48` `cecProc` + `4` `shippedAriscaProc` + `6` mutants, declaring **`Live.baochip1x_silicon_verified`** (and `Live.silicon_correctness` + `Live.atpg_two_trace_noninterference`) with compile-time `auditStd3PlusNativeObs` (`imgs == 8`, `112` obs, `0` custom axioms).

---

## 3. Explicit Zero-Gap Trust Boundary Table

| Layer | Components | Trust Status | How Audited / Discharged |
| :--- | :--- | :--- | :--- |
| **1. Lean 4 Kernel** | `Arch/`, `Verify/` (`339/339` `bao1x.txt` headlines, incl. M3/M4 & `CT-2`/`CT-3`), `Quartz/Backend/{ModularFlatten,WordAigNative}`, `Cec/{VerilogSpanNative,ElabAigNative,ShardCoverNative,MulCutNative}`, `Cec/Netlist/{ReactiveSemantics,RMapBijectivity,SiliconMiterBridge}`, `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,QuartzWordCerts,SiliconMiterBao1x}`, `tier1/Bao1xNetlist/{WholeAttest,Layer4Bridge}` | **Trusted (standard Lean 4)** | `#guard_msgs`, `audit_axioms`, `scripts/headlines.d/bao1x.txt` enforce strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` unsafe). |
| **2. `8` Verified x86-64 JIT Images** | `NativeHmacHkdf` (`sha256HashProc`), `NativeVerilogSpan` (`verilogSpanCheckProc`), `NativeElabAig` (`elabAigCheckProc` + `elabToMiterCheckProc`), `NativeWordAig` (`modWordToMiterCheckProc`), `NativeShardCover` (`trimWitnessProc` + `maskCoverProc`), `NativeMulCut` (`aigCutSubstCheckProc` + `mulCutLinkCheckProc`), `Tier1.Host.CecX64` (`cecProc`), & `Tier1.Host.AriscaWasmX64` (`shippedAriscaProc`) | **Machine-checked QBE→x86-64 proofs; narrow `_native_obs` runtime execution axiom** | Compiled & verified inside `LeanQbe`; `LeanQbe.Attest.runExec(Batch)` pins image digests and emits only narrow `_native_obs` axioms, audited by `auditStd3PlusNativeObs` (`imgs == 8`, `112` obs on `Live.baochip1x_silicon_verified` + `6` mut obs). |
| **3. TSMC Cell Library & Pinned Artifacts** | `Netlist/StdCells{51,Seq}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v`, `Netlist/CellLibAudit.lean`, `tier1/Bao1xNetlist/WrapperAudit.lean` | **Auditable TCB (`~1,000` LOC Lean + `203` LOC Verilog)** | `6` pinned SHA-256 digests verified fail-closed via verified x86-64 `sha256HashProc` wired directly into `SiliconArtifactRoot`; `13` `CellLibAudit` + `12/12` in-kernel `WrapperAudit` proofs. |
| **4. Front-End Lowering Boundary** | **ELIMINATED (`0` unproved lowering hypotheses!)** | **Fully Discharged** | Left half (`Quartz → origCec2`) closed by `QuartzWordCerts` + `WordAigNative.modWordToMiterCheckProc`; right half (`vex-redacted-clean.v → origCec2`) closed by `VerilogSpanNative` + `ElabAigNative` (`ELAG` + `EMAP`); `MulStage1` closed by `MulCutNative` v2 (`MCL1`); composed in `SiliconMiterBridge.baochip1xSiliconCorrectness_of_zero_gap_posts`. |
| **5. Untrusted Elaboration & Witness Emitters** | `Netlist/WholeChipAlign.lean`, `WordAigNative/ModEmit.lean`, `VerilogSpanNative/SiliconEmit.lean`, `ElabAigNative/Emit.lean`, `Cec/Netlist/NativeWitnessEmit.lean` | **Untrusted** | Checked 100% fail-closed by kernel `Live.bijective_rmap_11548`, kernel `BoundaryAlign`, all `8` verified x86-64 JIT images (`112` positive obs), and `6/6` negative-control mutants (`rc = 10#64`). |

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

### 4.2 Explicit Physical & Boundary Assumptions (`Netlist/CellLibAudit.lean` & `Baochip1xCorrectnessSpec.lean`)

| Parameter | Value | Description |
| :--- | :--- | :--- |
| `cutSramMacroCount` | `18` | `4×` ICache banks (`512×64`), `4×` ICache tags (`128×22`), `4×` DCache tags (`128×22`), `4×` DCache data (`1024×32` 4-byte-masked), `2×` Mailbox (`1024×32` unmasked); their `1,248` `aclk↓` wrapper flops are verified in-netlist, while the underlying `rdram*` arrays are coupled via `ChipRams18`. |
| `allowBlackboxOracle` | `false` | Zero unverified blackbox oracles anywhere in the elaboration or CEC pipeline. |
| `clockDomainCount` | `5` | Independent tick enables (`ClockTicks5`): `8,853 aclk↑` + `1,362 always_on↑` + `1,248 aclk↓` + `84 tck↑` + `1 tck↓` = `11,548` FF. |
| `SiliconFunctionalPins` | `7` zero ties + `36` shared pins | Exact DFT/BIST/user zero tie-offs (`270, 271, 2108, 2109, 2482, 2521, 2641`) and shared physical pin equalities (`aclk`, `sramTrm[0..2]`, `16× ramclk/ramclkb`). |
| **Reset-domain partition** | `10,335 + 1,210 + 3` | `10,335` sync/no-reset + `1,210` `D-MB-CDN` async-clear + `3` `SDFSNQOPPSBD` async-set, preserving all `38` sync-only crossbar arbiter flops. |
| **Zero-CLI Shard Plan** | `48 + 4 = 52` | `31` non-`MulStage1` FF shards (`11,416` FF) + `16` connected PO shards (`2,319` POs) + `1` unconditional `132`-FF `MulStage1` shell + `4` `16×16` `MulStage1` lanes (`shippedAriscaProc`), plus `6` negative-control mutants (`rc=10`). |

### 4.3 Explicit `AuditCaveats` (4 Confirmed Taped-Out Silicon Quirks)

Recorded verbatim in `Verify/AuditCaveats.lean` (`canonicalAuditCaveatList`):
1. **`NoAesMemStall`**: No MEM-stage stall while an AES op occupies MEM (`aes.romOut` has unconditional reload `.en(1'h1)`).
2. **`NoIoAtomics`**: No AMO or unreserved `LR.W` targeting IO-PMA addresses.
3. **`TlbSingleHitDiscipline`**: `SFENCE.VMA` required before overlapping page-size remaps; valid L0 leaf PTEs.
4. **`SiliconCsrSemantics`**: Silicon-exact `MPRV`/`SUM`/RO-CSR/PTE-A/D/`xtval`/`xtvec`/`mepc[0]`/`sepc[0]`/`MSIP`/`MTIP`/`sie`-`sip`/`LRSC`/`b_resp` behavior.

---

## 5. Tier-0 vs Tier-1 Directory Layout

- **Tier-0 Pure `<= std3` (`LeanQbe/T/Examples/Quartz/Bao1x/`):**
  - `Arch/` (`36` files, `<= std3`): pure executable PHOAS RTL (`qBaochip1x`, `qBaochip1xSiliconWrap`, `11,548` FF).
  - `Verify/` (`89` `.lean` files, `<= std3`): `Baochip1xCorrectnessSpec`, `SiliconDatasheetTheorems`, `Baochip1xChipRams18`, `Baochip1xRefinesRv32`, `CoreInv*`, `Specs/*`, `KrakenRefines/*` (`26` modules: M3 + `CT-2` `Bao1xCtRefinesKraken`), `EndToEnd/*` (`33` modules: M4 `Bao1xEndToEnd` + `CT-3`/`CT-3B` `Bao1xCtEndToEnd` & `19` equal-cycle `Bao1xCtWitness*` shards; **`339/339`** `scripts/headlines.d/bao1x.txt` headlines).
  - `Netlist/` (`14` `.lean` files, `<= std3`, zero `LeanQbeAttest`): `StdCells51`, `StdCellsSeq`, `CellLibAudit`, `WholeChipAlign`, `SiliconMiterBao1x`, `QuartzWordCerts` (`62`-module `W2AG` v1 `baochip1xModWordPkg`), `Cells/tsmc_seq_wrappers*.v`, `fetch_netlist.sh`.
- **Tier-1 JIT-Attested (`tier1/Bao1xNetlist/`, unified `tier1/lakefile.toml`):**
  - Default CI libs (`Bao1xNetlistCore`, `Bao1xNetlist`): `JitCecCore`, `AriscaMulBridge`, `Sha256Attest`, `WrapperAudit`, `WholeAttest`, `Layer4Bridge`, `Layer4ComposeTest`, `SyntheticCec`.
  - Opt-in live silicon lib (`Bao1xLiveWholeChip`): `LiveWholeChip.lean` (`8` verified x86-64 JIT images → zero-hypothesis `Live.baochip1x_silicon_verified` + `Live.silicon_correctness`).

---

## 6. One-Command Reproduction & Axiom Audit

```bash
# 1. Verify all 339 curated Tier-0 Bao1x headlines are strictly <= std3 (0 sorry, 0 unsafe)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt

# 2. Build all netlist-free Tier-1 CI targets (Sha256Attest, WrapperAudit, WholeAttest, Layer4Bridge, Layer4ComposeTest, SyntheticCec)
(cd tier1 && lake build Bao1xNetlistCore Bao1xNetlist)

# 3. Fetch pinned vex-redacted-clean.v and build the ZERO-GAP LiveWholeChip ground theorem
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist
(cd tier1 && BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist lake build Bao1xLiveWholeChip)
```

A successful build of `Bao1xLiveWholeChip` guarantees:
1. Both `vex-redacted-clean.v` (`b04ba39c...`) and `Cells/tsmc_seq_wrappers.v` (`7c61b69a...`) matched their pinned SHA-256 digests via verified x86-64 `sha256HashProc`,
2. `Live.bijective_rmap_11548` passed directly in Lean's kernel (`<= std3`, `0` `_native_obs`),
3. Left half (`baochip1xModWordPkg` `62` modules, `100` frames, `21.7 MB` `MWW1`, `135,203`-gate Gold AIG), right half (`VSP1` `9.3 MB` + `ELAG` + `EMAP`), shard cover (`48/48` `trimWitnessProc` + `13,867/13,867` `maskCoverProc`), `MulStage1` cut & linkage (`2/2` `aigCutSubstCheckProc` + `1/1` `mulCutLinkCheckProc`), `52/52` positive CEC/ARiSCA shards (`rc = 20#64`), and `6/6` negative-control mutants (`rc = 10#64`) ALL passed in-process across `8` verified x86-64 JIT images (`imgs == 8`), and
4. **`LiveWholeChip.Live.baochip1x_silicon_verified`** (and `Live.silicon_correctness`, `Live.atpg_two_trace_noninterference`) is a **100% closed, zero-hypothesis ground theorem** passing `auditStd3PlusNativeObs` with strictly `<= std3` + `112` `_native_obs` axioms (`0` `FrontEndLowering`, `0` custom axioms, `0` `sorry`, `0` unsafe).
