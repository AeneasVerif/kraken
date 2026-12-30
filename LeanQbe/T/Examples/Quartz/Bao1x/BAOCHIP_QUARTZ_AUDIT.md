# Baochip-1x (`cram_axi`) Quartz Silicon-Equivalence & RV32 Refinement Audit Guide

This document is the auditor guide for the Baochip-1x main-chip (`cram_axi` + `VexRiscvAxi4`,
`11,548` physical flip-flops) silicon-equivalence, datasheet/security, and RV32 ISA refinement
stack under [`LeanQbe/T/Examples/Quartz/Bao1x/`](README.md) and
[`tier1/Bao1xNetlist/`](../../../../../tier1/Bao1xNetlist/README.md). For the BIO (`bio_bdma`,
`11,849` FF) coprocessor, see [`Bio/README.md`](Bio/README.md).

---

## Summary of Layers

- **Auditor Specification (`Verify/Baochip1xCorrectnessSpec.lean`,
  `Verify/SiliconDatasheetTheorems.lean`, `Verify/KrakenRefines/Bao1xCtRefinesKraken.lean`,
  `Verify/EndToEnd/Bao1x{,Ct}EndToEnd.lean`, `<= std3`):** Defines `SiliconFunctionalPins`,
  `2,319`-bit `projSiliconOut`, `SiliconStepEquiv`, closed-loop `(siliconStep ⊗ ChipRams18)`
  execution (`SiliconWithRams18Run` + `exists_run`), whole-chip isolation directly on `siliconStep`
  (`1,248`-FF ATPG erasure, `412`-FF debug decoupling, `1,210`/`3`/`38` async reset),
  SHA-256-pinned `SiliconArtifactRoot`, `Baochip1xSiliconCorrectness`, `transfer_hyperproperty`,
  `11` 2-trace security and 1-trace SoC datasheet corollaries, M3/M4 end-to-end execution (`9`
  `Bao1xEndToEnd` theorems), `CT-2` constant-time lockstep refinement (`Bao1xCtRefinesKraken`), and
  `CT-3` end-to-end constant-time silicon proofs depending only on `<= std3` and the hardware/SRAM
  model (`6` `Bao1xCtEndToEnd` theorems + `2` two-secret equal-cycle concrete witnesses, with
  `Kraken.RISCV` and the RV32 compiler eliminated from exported statements) — `333/333`
  `scripts/headlines.d/bao1x.txt` headlines `<= std3`.
- **Tier-0 Master Bridge (`Cec/Netlist/SiliconMiterBridge.lean` + `Netlist/SiliconMiterBao1x.lean`,
  `<= std3`, zero ISA/solver/Attest imports):** `baochip1xSiliconCorrectness_of_zero_gap_posts`
  removes the earlier abstract `FrontEndLowering` parameter, uniting:
  - Left half (`WordAigNative.modWordToMiterCheckProc` +
    `QuartzWordCerts.baochip1xModWordPkg_sound`): `qBaochip1xSiliconWrap.stepFn → origProb.outs[*].1`,
  - Right half (`VerilogSpanNative.verilogSpanCheckProc` +
    `ElabAigNative.{elabAigCheckProc,elabToMiterCheckProc}`): `VSP1` contiguous byte-span
    partitioning of SHA-256-pinned `vex-labeled-redacted-clean.v` and `ELAG` structural consistency
    (`ByteSpanNetlistSat`), plus `w : ElabAigWire` → concrete `siliconStepOfElabWire` →
    `origProb.outs[*].2` (because `VSP1` does not parse Verilog cell semantics, the Lean netlist
    elaborator remains in the TCB for `nlBs → w`),
  - Full miter equivalence (`ShardCoverNative.{trimWitnessProc,maskCoverProc}` +
    `MulCutNative.{aigCutSubstCheckProc,mulCutLinkCheckProc}` + `cecProc` × `48` +
    `shippedAriscaProc` × `4`).
- **Closed Live Ground Theorem (`tier1/Bao1xNetlist/LiveWholeChip.lean`):**
  - `LiveWholeChip.Live.baochip1x_silicon_verified` (with alias `LiveWholeChip.Live.silicon_correctness`):
    ```lean
    Baochip1xSiliconCorrectness Baochip1xTcbRoot Live.siliconStep Live.rmap Live.invBit ∧
    (∃ v : VerilogSpanWire,
      parseVerilogSpanWire Live.vspWitBytes.toList = some v ∧
      ∀ inp st, ByteSpanNetlistSat Live.vexRedactedClean_bytes.toList Live.siliconWire v ...)
    ```
    Depends only on `<= std3` + `112` positive pinned `_native_obs` axioms (checked `>= 110` by
    `auditStd3PlusNativeObs`) across `8` verified x86-64 JIT images (`NativeHmacHkdf`,
    `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`, `NativeShardCover`, `NativeMulCut`,
    `Tier1.Host.CecX64`, `Tier1.Host.AriscaWasmX64`), with no `FrontEndLowering` parameter, no
    custom axioms, and no external CLI binaries.

Core Tier-0 Lean modules (`Arch/`, `Verify/`, `Netlist/`) and default Tier-1 CI targets
(`Bao1xNetlistCore`, `Bao1xNetlist`) compile with no dependency on
`vex-labeled-redacted-clean.v`. The opt-in `Bao1xLiveWholeChip` target reads
`vex-labeled-redacted-clean.v` via `BAOCHIP_NETLIST_DIR` (fallback
`/tmp/bao1x_netlist`, fetched with `Netlist/fetch_netlist.sh`).

---

## 1. Summary Table

| Metric | Verified Result | Ground-Truth Module / Theorem |
| :--- | :--- | :--- |
| **Auditor-Facing Spec** | `Baochip1xSiliconCorrectness` + `transfer_hyperproperty` + `11` datasheet/security thms + M4/`CT-2`/`CT-3` (`333/333` `bao1x.txt` `<= std3`) | `Verify/{Baochip1xCorrectnessSpec,SiliconDatasheetTheorems,KrakenRefines/Bao1xCtRefinesKraken,EndToEnd/Bao1x{,Ct}EndToEnd}.lean` |
| **Tier-0 Master Bridge** | `baochip1xSiliconCorrectness_of_zero_gap_posts` (`0` `FrontEndLowering`, `<= std3`, `0` ISA/Attest imports) | `Cec/Netlist/SiliconMiterBridge.lean`, `Netlist/SiliconMiterBao1x.lean` |
| **Closed Ground Theorem** | `Live.baochip1x_silicon_verified` / `Live.silicon_correctness` (`<= std3` + `112` positive `_native_obs`, checked `>= 110`, `8` x86-64 images) | `Netlist/ZeroGapCore.lean`, `tier1/Bao1xNetlist/{WholeAttest,ZeroGapBridge,LiveWholeChip}.lean` |
| **Left Half (`Quartz → origCec2`)** | `62`-module `98,160`-op `baochip1xModWordPkg` (`1.73 MiB` `W2AG` v1, `100` call frames, `21.7 MB` `MWW1`, `135,203` folded Gold gates; `24`-fn `NativeWordAig`) | `Netlist/QuartzWordCerts.lean`, `WordAigNative/{ModSound,ModEmit}.lean`, `NativeWordAig` |
| **Right Half (`ElabAigWire → origCec2` + `VSP1`)** | `VSP1` byte-span partition + `ELAG` consistency (`ByteSpanNetlistSat` on `vex-labeled-redacted-clean.v`, `9,602,800` B) + `ELAG` (`11,548` FF) + `EMAP` (`91,934` silicon gates); Lean netlist elaborator remains in TCB | `VerilogSpanNative/{Cert,SiliconEmit}`, `ElabAigNative/{Cert,Emit}`, `NativeVerilogSpan`, `NativeElabAig` |
| **Full Miter & `MulStage1`** | `48/48` `trimWitnessProc` + `13,867/13,867` `maskCoverProc` + `2/2` `aigCutSubstCheckProc` + `1/1` `mulCutLinkCheckProc` (`MCL1`) + `48` `cecProc` + `4` `shippedAriscaProc` + `6` mutants (`rc = 10`) | `NativeShardCover`, `NativeMulCut`, `Tier1.Host.{CecX64,AriscaWasmX64}` |
| **In-Kernel `12`-Wrapper Audit** | `12 / 12` composite wrappers parsed & proved against `RawNetlistReactiveRound` + SHA-256 pinned | `tier1/Bao1xNetlist/WrapperAudit.lean` (`compositeWrappersRawReactive_verified`) |
| **Kernel-Checked Bijective `RMap`** | `Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap` (`<= std3`, `0` `_native_obs`) | `Cec/Netlist/RMapBijectivity.lean` (`PackedPerm16k.bijectiveRMap_of_checkedPerm`) |
| **Verified x86-64 SHA-256 Root** | `vex-labeled-redacted-clean.v` + `tsmc_seq_wrappers*.v` + `StdCells51.lean` wired into `SiliconArtifactRoot` | `tier1/Bao1xNetlist/{Sha256Attest,LiveWholeChip}.lean` (`NativeHmacHkdf`) |
| **`11,548`-FF RV32 ISA Refinement** | `(siliconStep ⊗ ChipRams18) → Rv32Trace` + `11` 2-trace & datasheet theorems + `Live.silicon_runs_{addMul32,sumArray32}` | `Verify/Invariants/Baochip1xRefinesRv32.lean`, `Verify/SiliconDatasheetTheorems.lean`, `tier1/Bao1xNetlist/LiveWholeChip.lean` |
| **Auditable Cell-Library TCB** | `~1,000` LOC Lean + `203` LOC Verilog (`6` pinned SHA-256 digests, `13` `CellLibAudit` + `12` in-kernel `WrapperAudit` proofs) | `Netlist/{StdCells51,StdCellsSeq,CellLibAudit}.lean`, `tier1/Bao1xNetlist/WrapperAudit.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v` |

---

## 2. Four-File Auditor Reading Guide

To inspect what is proved and what is trusted without reading the full RTL or proof scripts, read
four files in order:

1. **`Verify/Baochip1xCorrectnessSpec.lean` & `Verify/SiliconDatasheetTheorems.lean` (`<= std3`,
   zero AIG/CEC/SAT/QBE imports):**
   - Inspect `SiliconFunctionalPins` (`7` zero DFT/BIST/user pin ties and `36` shared physical pin
     equalities), `SiliconOut` / `projSiliconOut : Baochip1xOut.interp → BitVec 2319`
     (`projChipRams18Cmd_of_projSiliconOut`), and `SiliconStepEquiv`.
   - Inspect `Baochip1xSiliconCorrectness` (`SiliconArtifactRoot`, `multiClockChip18Equiv` across
     `5` clock domains & `18` behavioral SRAMs from arbitrary power-on state `a0 : BitVec 11548`,
     `synchronousEquiv`, `atpgErasure`/`debugDecoupling`/`asyncReset` on `siliconStep`,
     `rv32Refinement`, and `transfer_hyperproperty`), plus the `11` corollaries in
     `SiliconDatasheetTheorems.lean`.
2. **`Netlist/CellLibAudit.lean` (`<= std3`) & `tier1/Bao1xNetlist/WrapperAudit.lean` (`<= std3` +
   `2` SHA-256 `_native_obs`):**
   - Inspect the `6` pinned SHA-256 digests, the `114` `tsmcLib` entries + `12` composite Verilog
     wrappers (`Cells/tsmc_seq_wrappers.v`), `13` kernel-checked `CellLibAudit` theorems, and
     `WrapperAudit.compositeWrappersRawReactive_verified`.
3. **`Cec/Netlist/SiliconMiterBridge.lean` (`<= std3`) & `tier1/Bao1xNetlist/WholeAttest.lean`
   (`234` LOC, `<= std3`):**
   - Inspect `baochip1xSiliconCorrectness_of_zero_gap_posts` and
     `WholeAttest.Baochip1xZeroGapSiliconCert` — uniting `ModWordLeftBundle`, `ElabRightBundle`,
     `FullMiterNativeBundle`, and constructive `BoundaryAlign` into `Baochip1xSiliconCert` and
     `ByteSpanNetlistSat` without `FrontEndLowering`.
4. **`tier1/Bao1xNetlist/LiveWholeChip.lean` (`<= std3` + `_native_obs`):**
   - Inspect phases 1–5 (`sha256HashProc`, kernel `Live.bijective_rmap_11548`, `VSP1`, `ELAG`,
     `EMAP`, `MWW1`, `48` `trimWitnessProc` + `1` `maskCoverProc`, `2` `aigCutSubstCheckProc` + `1`
     `mulCutLinkCheckProc`, `48` `cecProc` + `4` `shippedAriscaProc` + `6` mutants) and the
     compile-time `auditStd3PlusNativeObs` block (`imgs == 8`, `>= 110` obs, `0` custom axioms).

---

## 3. Trust Boundary Table

| Layer | Components | Trust Status | How Audited / Discharged |
| :--- | :--- | :--- | :--- |
| **1. Lean 4 Kernel** | `Arch/`, `Verify/` (`333/333` `bao1x.txt` headlines), `Quartz/Backend/{ModularFlatten,WordAigNative}`, `Cec/{VerilogSpanNative,ElabAigNative,ShardCoverNative,MulCutNative}`, `Cec/Netlist/{ReactiveSemantics,RMapBijectivity,SiliconMiterBridge}`, `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,QuartzWordCerts,SiliconMiterBao1x}`, `tier1/Bao1xNetlist/WholeAttest` | **Trusted (standard Lean 4)** | `#guard_msgs`, `audit_axioms`, `scripts/headlines.d/bao1x.txt` (`<= std3`; `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` unsafe). |
| **2. `8` Verified x86-64 JIT Images** | `NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`, `NativeShardCover`, `NativeMulCut`, `Tier1.Host.CecX64`, `Tier1.Host.AriscaWasmX64` | **Machine-checked QBE→x86-64 proofs; narrow `_native_obs` execution axiom** | Compiled & verified inside `LeanQbe`; `LeanQbe.Attest.runExec(Batch)` pins image digests and emits only narrow `_native_obs` axioms, audited by `auditStd3PlusNativeObs` (`imgs == 8`, `>= 110` obs, `112` positive + `6` mut obs). |
| **3. Standard-Cell Library & Pinned Artifacts** | `Netlist/StdCells{51,Seq}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v`, `Netlist/CellLibAudit.lean`, `tier1/Bao1xNetlist/WrapperAudit.lean` | **Auditable TCB (`~1,000` LOC Lean + `203` LOC Verilog)** | `4` in-repo/netlist SHA-256 digests verified via x86-64 `sha256HashProc` (`2` external vendor refs pinned by digest in `CellLibAudit`); `13` `CellLibAudit` + `12/12` in-kernel `WrapperAudit` proofs. |
| **4. Miter & `VSP1` Structural Checkers** | `QuartzWordCerts` + `WordAigNative`, `ElabAigNative`, `VerilogSpanNative`, `ShardCoverNative`, `MulCutNative` v2 (`MCL1`), `SiliconMiterBridge` | **Verified via layers 1–2** (no abstract `FrontEndLowering` parameter) | Left half connects `qBaochip1xSiliconWrap.stepFn` to `origProb.outs[*].1`; right half connects `w : ElabAigWire` to `origProb.outs[*].2` and checks `VSP1` byte-span partitioning + `ELAG` consistency; `MulStage1` closed by `MulCutNative` v2 (`MCL1`) + `AriscaWasmX64`. |
| **5. Netlist Elaborator (`nlBs → ElabAigWire`)** | `Cec/Netlist/{Parser,Hier,ClockTrace,Lower}`, `D-MB-CDN` async-clear override (`MB{2,4}SRLSDFCNQD`), `tieUndrivenModOutputs`, CTS clock aliasing, `ElabAigNative/Emit.lean` (`emitElabAigWitness`) | **Trusted (in TCB)** | `VSP1` (`ByteSpanNetlistSat`) does not parse Verilog cell semantics or prove that the extracted `ElabNetlist` matches the raw Verilog gate semantics; the elaborator therefore remains in the TCB (cross-checked against `qBaochip1xSiliconWrap` by CEC and ARiSCA). |
| **6. Untrusted Alignment & Witness Emitters** | `Netlist/WholeChipAlign.lean`, `WordAigNative/ModEmit.lean`, `VerilogSpanNative/SiliconEmit.lean`, `Cec/Netlist/NativeWitnessEmit.lean` | **Untrusted** | Checked fail-closed by kernel `Live.bijective_rmap_11548`, kernel `BoundaryAlign`, all `8` verified x86-64 JIT images, and `6/6` negative-control mutants (`rc = 10#64`). |

---

## 4. Pinned Artifacts, Boundary Assumptions & Silicon Caveats

### 4.1 Pinned SHA-256 Artifact Digests (`Netlist/CellLibAudit.lean`)

| Artifact | Location | SHA-256 Digest |
| :--- | :--- | :--- |
| `vex-labeled-redacted-clean.v` | External ([`baochip/vex-sim` @ `5ade4340`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v), `9,602,800` bytes; fetched via `Netlist/fetch_netlist.sh`) | `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b` |
| `tsmc_seq_wrappers.v` | `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Cells/tsmc_seq_wrappers.v` | `7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157` |
| `tsmc_seq_wrappers_vendor_sync.v` | `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Cells/tsmc_seq_wrappers_vendor_sync.v` | `3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f` |
| `StdCells51.lean` | `LeanQbe/T/Examples/Quartz/Bao1x/Netlist/StdCells51.lean` | `2a1fc4237627827afe9dd08ad2448923d74e4355e2b4976b49ff6026116fd3b4` |
| `stdcells_rtl.v` | External vendor reference (`stdcells_rtl.v`, pinned by digest only) | `652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531` |
| `mbdff.v` | External vendor reference (`mbdff.v`, pinned by digest only) | `a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff` |

### 4.2 Explicit Physical & Boundary Assumptions (`Netlist/CellLibAudit.lean` & `Baochip1xCorrectnessSpec.lean`)

| Parameter | Value | Description |
| :--- | :--- | :--- |
| `cutSramMacroCount` | `18` | `4×` ICache banks (`512×64`), `4×` ICache tags (`128×22`), `4×` DCache tags (`128×22`), `4×` DCache data (`1024×32` 4-byte-masked), `2×` Mailbox (`1024×32` unmasked); their `1,248` `aclk↓` wrapper flops are verified in-netlist, while the underlying `rdram*` arrays are coupled via `ChipRams18`. |
| `allowBlackboxOracle` | `false` | No blackbox oracles in elaboration or CEC. |
| `clockDomainCount` | `5` | Independent tick enables (`ClockTicks5`): `8,853 aclk↑` + `1,362 always_on↑` + `1,248 aclk↓` + `84 tck↑` + `1 tck↓` = `11,548` FF. |
| `SiliconFunctionalPins` | `7` zero ties + `36` shared pins | DFT/BIST/user zero tie-offs (`270, 271, 2108, 2109, 2482, 2521, 2641`) and shared physical pin equalities (`aclk`, `sramTrm[0..2]`, `16× ramclk/ramclkb`). |
| **Reset-domain partition** | `10,335 + 1,210 + 3` | `10,335` sync/no-reset + `1,210` `D-MB-CDN` async-clear + `3` `SDFSNQOPPSBD` async-set, preserving `38` sync-only crossbar arbiter flops. |
| **Shard Plan** | `48 + 4 = 52` | `31` non-`MulStage1` FF shards (`11,416` FF) + `16` connected PO shards (`2,319` POs) + `1` `132`-FF `MulStage1` shell + `4` `16×16` `MulStage1` lanes (`shippedAriscaProc`), plus `6` negative-control mutants (`rc = 10`). |

### 4.3 Explicit `AuditCaveats` (4 Confirmed Taped-Out Silicon Quirks)

Recorded in [`Verify/AuditCaveats.lean`](Verify/AuditCaveats.lean) (`canonicalAuditCaveatList`):
1. **`NoAesMemStall`**: No MEM-stage stall while an AES op occupies MEM (`aes.romOut` has unconditional reload `.en(1'h1)`).
2. **`NoIoAtomics`**: No AMO or unreserved `LR.W` targeting IO-PMA addresses.
3. **`TlbSingleHitDiscipline`**: `SFENCE.VMA` required before overlapping page-size remaps; valid L0 leaf PTEs.
4. **`SiliconCsrSemantics`**: Silicon-exact `MPRV`/`SUM`/RO-CSR/PTE-A/D/`xtval`/`xtvec`/`mepc[0]`/`sepc[0]`/`MSIP`/`MTIP`/`sie`-`sip`/`LRSC`/`b_resp` behavior.

---

## 5. Tier-0 vs. Tier-1 Directory Layout

- **Tier-0 Pure `<= std3` (`LeanQbe/T/Examples/Quartz/Bao1x/`):**
  - `Arch/` (`36` `.lean` files, `14,221` LOC): executable PHOAS RTL (`qBaochip1x`,
    `qBaochip1xSiliconWrap`, `11,548` FF), including `VexRiscv/` (`18` files) and `Soc/` (`15` files).
  - `Verify/` (`186` `.lean` files total, `231,955` LOC): `Baochip1xCorrectnessSpec`,
    `SiliconDatasheetTheorems`, `SramModel`, `AuditCaveats`, `QuartzSimp`, `Specs/` (`14`),
    `Invariants/` (`12`), `KrakenRefines/` (`26` direct + `7` `MMode/`), `EndToEnd/` (`33`), and
    `Boot0/` (`89`).
  - `Netlist/` (`14` `.lean` files, `7,475` LOC): `StdCells51`, `StdCellsSeq`, `CellLibAudit`,
    `WholeChipAlign`, `CecCore`, `AriscaBridge`, `Layer4Core`, `ZeroGapCore`, `SiliconMiterBao1x`,
    `QuartzWordCerts` (`5` files), `Cells/tsmc_seq_wrappers*.v`, `fetch_netlist.sh`.
- **Tier-1 JIT-Attested (`tier1/Bao1xNetlist/`, `9` `.lean` files, `5,674` LOC, `tier1/lakefile.toml`):**
  - Default CI libs (`Bao1xNetlistCore`, `Bao1xNetlist`): `JitCecCore`, `AriscaMulBridge`,
    `Sha256Attest`, `WrapperAudit`, `WholeAttest`, `ZeroGapBridge`, `Layer4ComposeTest`.
  - Opt-in targets: `Bao1xSyntheticCec` (`SyntheticCec.lean`) and `Bao1xLiveWholeChip`
    (`LiveWholeChip.lean`, requires external `vex-labeled-redacted-clean.v`).

---

## 6. Reproduction & Axiom Audit

```bash
# 1. Verify all 333 Tier-0 Bao1x headlines are strictly <= std3 (0 sorry, 0 unsafe)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt

# 2. Build netlist-free Tier-1 CI targets
(cd tier1 && lake build Bao1xNetlistCore Bao1xNetlist)

# 3. Fetch pinned public vex-labeled-redacted-clean.v and build LiveWholeChip (x86-64)
LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist
(cd tier1 && BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist lake build Bao1xLiveWholeChip)
```

A successful build of `Bao1xLiveWholeChip` checks that:
1. `vex-labeled-redacted-clean.v` (`384a1f42...`), `Cells/tsmc_seq_wrappers*.v`, and
   `StdCells51.lean`
   match their pinned SHA-256 digests via verified x86-64 `sha256HashProc`,
2. `Live.bijective_rmap_11548` holds in Lean's kernel (`<= std3`, `0` `_native_obs`),
3. `MWW1`, `VSP1`, `ELAG`, `EMAP`, `48` `trimWitnessProc`, `1` `maskCoverProc`, `2`
   `aigCutSubstCheckProc`, `1` `mulCutLinkCheckProc`, `52` positive CEC/ARiSCA shards
   (`rc = 20#64`), and `6` negative-control mutants (`rc = 10#64`) pass across the `8` verified
   x86-64 JIT images (`imgs == 8`), and
4. `LiveWholeChip.Live.baochip1x_silicon_verified` (plus `Live.silicon_correctness`,
   `Live.atpg_two_trace_noninterference`, `Live.silicon_runs_addMul32`, and
   `Live.silicon_runs_sumArray32`) passes `auditStd3PlusNativeObs` with `<= std3` + pinned
   `_native_obs` only (`>= 110` obs, `0` custom axioms, `0` `sorry`, `0` unsafe).
