# Baochip-1x (`cram_axi`) Quartz Silicon-Equivalence & RV32 Refinement Audit Guide

This document is the self-contained auditor guide for the **Baochip-1x (`cram_axi` + `VexRiscvAxi4`) formal silicon-equivalence and concrete `11,548`-FF RV32 ISA refinement stack** under `LeanQbe/T/Examples/Quartz/Bao1x/`.

Everything culminates in **one crisp, non-vacuous, zero-external-CLI top-level certificate**:

- **Auditor Specification (`Verify/Baochip1xCorrectnessSpec.lean`, `<= std3`, zero AIG/CEC/SAT/QBE imports):** Defines `SiliconFunctionalPins`, exact `2,319`-bit `projSiliconOut`, non-vacuous `SiliconStepEquiv`, closed-loop `(siliconStep ⊗ ChipRams18)` execution (`SiliconWithRams18Run` + totality `exists_run`), whole-chip isolation directly on `siliconStep` (`1,248`-FF ATPG erasure, `412`-FF debug decoupling, `1,210`/`3`/`38` async reset), SHA-256-pinned `SiliconArtifactRoot`, master certificate **`Baochip1xSiliconCorrectness`**, and universal **`Baochip1xSiliconCorrectness.transfer_hyperproperty`**.
- **Layer-4 Composition Theorem (`Netlist/Layer4Bridge.lean` + `Netlist/WholeAttest.lean`, `<= std3`):** `Layer4Bridge.baochip1x_silicon_correctness_native_layer4` discharges both `CecFdShardCover` and `MulStage1Decomposition` via verified Layer-4 native procs, shrinking the hypothesis to non-vacuous **`FrontEndLowering` / `NativeLayer4Lowering`** ONLY, instantiated live against taped-out `vex-redacted-clean.v` as:
- **`LiveWholeChip.Live.baochip1x_silicon_verified`** (with alias **`LiveWholeChip.Live.silicon_correctness`**): `∀ lo, Baochip1xSiliconCorrectness Baochip1xTcbRoot lo.siliconStep Live.rmap lo.invBit`, strictly `<= std3` + narrow `_native_obs` execution-observation axioms only (`108` obs: `103` pos + `1` vexSha + `2` `Sha256Attest` + `2` `WrapperAudit`) — zero custom axioms, zero external CLI binaries, zero manual JSON ledgers.

`Bao1x/` is consolidated into **strictly three directories** (`Arch/`, `Verify/`, `Netlist/`). All core Lean modules (`Arch/`, `Verify/`) and the default CI targets of `Netlist/` (`StdCells51`, `StdCellsSeq`, `CellLibAudit`, `Sha256Attest`, `WrapperAudit`, `JitCecCore`, `AriscaMulBridge`, `SyntheticCec`, `Layer4ComposeTest`, `WholeChipAlign`, `WholeAttest`, `Layer4Bridge`) compile with **zero compile-time dependency** on `vex-redacted-clean.v`. Building the opt-in live whole-chip theorem (`LiveWholeChip`) reads `vex-redacted-clean.v` via `BAOCHIP_NETLIST_DIR` (fallback `/tmp/bao1x_netlist`, fetched with `Netlist/fetch_netlist.sh`), verifies pinned SHA-256 digests live via verified x86-64 `sha256HashProc` (wired directly into `SiliconArtifactRoot` alongside `Sha256Attest` and in-kernel `WrapperAudit`), proves `Live.bijective_rmap_11548` directly in Lean's kernel (`<= std3`, `0` `_native_obs`), certifies the `11,548`-FF `ElabNetlist → AigerSeq` lowering via verified x86-64 `elabAigCheckProc` (`Live.elab_aig_11548_verified`), and discharges all `48` COI-trim witnesses, `13,867`-output global cover, Gold/Impl `MulStage1` structural cut/substitution, `48` `cecProc` shards (sharing exact `CEC2` buffers with `trimWitnessProc`), and `4` `shippedAriscaProc` lanes in-process across `6` verified x86-64 JIT images.

---

## 1. Executive Summary

| Metric | Verified Result | Ground-Truth Module / Theorem |
| :--- | :--- | :--- |
| **Auditor-Facing Correctness Spec** | **`Baochip1xSiliconCorrectness`** + **`transfer_hyperproperty`** (`0` solver/AIG/QBE imports, `<= std3`) | `Verify/Baochip1xCorrectnessSpec.lean` |
| **Top-Level Silicon + ISA Certificate** | **`Baochip1xSiliconCert`** (`11,548` FF + `2,319` POs + `ChipRams18` + `Rv32Trace` + `SiliconArtifactRoot`) | `Netlist/WholeAttest.lean` (`baochip1xSiliconCert_of_siliconStep`) & `Netlist/LiveWholeChip.lean` (`Live.baochip1x_silicon_verified`) |
| **In-Kernel `12`-Wrapper Audit** | **`12 / 12` composite wrappers** parsed & proved against `RawNetlistReactiveRound` + SHA-256 pinned | `Netlist/WrapperAudit.lean` (`compositeWrappersRawReactive_verified`) |
| **Non-Vacuity Regression** | Proves `¬ SingleStepEquiv` for DFT-tied circuits & concretely inhabits `FrontEndLowering` (`SiliconStepEquiv`) | `Netlist/Layer4ComposeTest.lean` (`physicalRawStep_not_singleStepEquiv`, `nonvacuity_siliconCert`) |
| **Whole-Chip Functional Flip-Flops** | **`11,548 / 11,548` FF (`100.0%`)** (`hasNoPadding = true`) | `Arch/Baochip1x.lean` (`baochip1x_exact_11548_flops`) |
| **Zero-CLI Whole-Chip JIT Shards** | **`52 / 52` positive `rc=20`** (`48` `cecProc` + `4` `shippedAriscaProc`) + **`6 / 6` mutants** | `Netlist/WholeAttest.lean` (`canonicalWholeShardPlan_valid`), `Netlist/LiveWholeChip.lean` |
| **Verified Layer-4 Structural Checks** | **`48/48` `trimWitnessProc` + `13,867/13,867` `maskCoverProc` + `2/2` `aigCutSubstCheckProc` + `elabAigCheckProc`** | `NativeShardCover`, `NativeMulCut`, `NativeElabAig` (`Netlist/Layer4ComposeTest.lean`, `Netlist/LiveWholeChip.lean`) |
| **Unconditional `MulStage1` Equivalence** | **`132 / 132` FF** (`4× 16×16` lanes + cut shell + `NativeMulCut` composed with **`0` axioms**) | `Netlist/AriscaMulBridge.lean`, `Cec/MulCutNative/Spec.lean` (`miterEquiv_of_cutSubst_lanes_shell`) |
| **Kernel-Checked Bijective `RMap`** | **`Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap`** (`<= std3`, `0` `_native_obs`!) | `Cec/Netlist/RMapBijectivity.lean` (`PackedPerm16k.bijectiveRMap_of_checkedPerm`) |
| **Verified x86-64 SHA-256 Attestation** | `Sha256Attest` (`3` in-repo TCB files) + `WrapperAudit` (`2`) + `Live.vexRedactedClean_sha256_verified` wired into `SiliconArtifactRoot` | `Netlist/Sha256Attest.lean`, `Netlist/WrapperAudit.lean` (`sha256HashProc` / `NativeHmacHkdf.hmacHkdfReal`) |
| **Concrete `11,548`-FF RV32 ISA Refinement** | Zero-hypothesis Netlist → `qBaochip1xSiliconWrap` → `ChipRams18` → `Rv32Trace` | `Verify/Invariants/Baochip1xChipRams18.lean`, `Verify/Invariants/Baochip1xRefinesRv32.lean` |
| **Auditable Silicon TCB Surface** | **`~1,000` LOC Lean** + `203` LOC Verilog (`6` pinned SHA-256 digests, `13` `CellLibAudit` + `12` in-kernel `WrapperAudit` proofs) | `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,WrapperAudit}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v` |
| **Axiom Hygiene** | `Arch/`/`Verify/`/`CellLibAudit`/`WholeAttest`/`Live.bijective_rmap_11548`: **`<= std3`**; `Sha256Attest`/`WrapperAudit`/`Layer4ComposeTest`/`LiveWholeChip`: **`<= std3` + `_native_obs` only** | `#guard_msgs`, `audit_axioms`, `JitCecCore.auditStd3PlusNativeObs` |

---

## 2. Four-File Auditor Reading Guide

An independent auditor does **not** need to read `30,000+` lines of RTL or proof scripts to check what is proved and what is trusted. Inspect **four files in order**:

1. **`Verify/Baochip1xCorrectnessSpec.lean` (`<= std3`, zero AIG/CEC/SAT/QBE imports):**
   - Read `SiliconFunctionalPins` (the exact `7` zero DFT/BIST/user pin ties and shared physical pin equalities matching `WholeChipAlign.buildFullPiAlignment`), `SiliconOut` / `projSiliconOut : Baochip1xOut.interp → BitVec 2319` (`projChipRams18Cmd_of_projSiliconOut`), and non-vacuous `SiliconStepEquiv`.
   - Read the master certificate **`Baochip1xSiliconCorrectness`** uniting all `5` auditor guarantees:
     1. `artifacts` (`SiliconArtifactRoot`): SHA-256 proofs over `vex-redacted-clean.v`, `Cells/tsmc_seq_wrappers.v`, and `StdCells51.lean`, plus `tcbProp` (`Baochip1xTcbRoot`) and `4` `AuditCaveats`,
     2. `multiClockChip18Equiv`: closed-loop `(siliconStep ⊗ ChipRams18) ↔ (qBaochip1xSiliconWrap ⊗ ChipRams18)` equivalence across all `5` clock domains from **every** arbitrary power-on state `a0 : BitVec 11548` (with totality `SiliconWithRams18Run.exists_run`),
     3. `synchronousEquiv`: functional-mode transfer (`FunctionalPins` + `ClockTicks5.allActive`) to clean `qBaochip1x`,
     4. `atpgErasure`, `debugDecoupling`, `asyncReset`: whole-chip `1,248`-FF ATPG erasure, `412`-FF `DebugAclk` decoupling, and `1,210`/`3`/`38` async-reset partition directly on `siliconStep`,
     5. `rv32Refinement`: concrete, zero-hypothesis `11,548`-FF `(siliconStep ⊗ ChipRams18) → Rv32Trace` ISA refinement, plus **`Baochip1xSiliconCorrectness.transfer_hyperproperty`** for universal `I`-indexed `n`-trace safety/liveness/noninterference transfer!
2. **`Netlist/CellLibAudit.lean` (`<= std3`) & `Netlist/WrapperAudit.lean` (`<= std3` + `2` SHA-256 `_native_obs`):**
   - Inspect the `6` pinned SHA-256 artifact digests, the `114` `tsmcLib` entries + `12` composite Verilog wrappers (`Cells/tsmc_seq_wrappers.v`), `13` kernel-checked `CellLibAudit` theorems, and **`WrapperAudit.compositeWrappersRawReactive_verified`** (all `12/12` composite wrappers parsed and proved directly from SHA-256-pinned Verilog bytes against `RawNetlistReactiveRound`, plus `D-MB-CDN` async-vs-vendor-sync separation).
3. **`Netlist/WholeAttest.lean` (`~200` LOC, `<= std3`, zero solver plumbing):**
   - Inspect `Baochip1xTcbRoot`, non-vacuous `FrontEndLowering` (using `SiliconStepEquiv` + `projSiliconOut`), `mkSiliconArtifactRoot` (wiring `Sha256Attest` + `WrapperAudit` + `vex-redacted-clean.v` SHA-256), and `Baochip1xSiliconCert := Baochip1xSiliconCorrectness Baochip1xTcbRoot`. (All Layer-4 witness stitching lives in `Netlist/Layer4Bridge.lean`.)
4. **`Netlist/LiveWholeChip.lean` (`<= std3` + `_native_obs`):**
   - Inspect `attest_baochip1x_whole_chip`: verified native x86-64 `sha256HashProc` attestation of `vex-redacted-clean.v` and `Cells/tsmc_seq_wrappers.v`, kernel-checked `Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap` (`<= std3`, `0` `_native_obs`), verified x86-64 `elabAigCheckProc` (`Live.elab_aig_11548_verified`), concurrent `LeanQbe.Attest.runExecBatch` dispatch across `NativeShardCover`, `NativeMulCut`, `CecHost`, and `NativeAriscaWasm`, declaration of **`LiveWholeChip.Live.baochip1x_silicon_verified`** (and alias `Live.silicon_correctness`) via `declareLiveWholeChipCertNativeLayer4`, and compile-time `auditStd3PlusNativeObs` gate (`6` verified JIT images, `108` obs on `Live.baochip1x_silicon_verified`, `0` custom axioms).

---

## 3. Explicit Trust Boundary Table

| Layer | Components | Trust Status | How Audited / Discharged |
| :--- | :--- | :--- | :--- |
| **1. Lean 4 Kernel** | `Arch/`, `Verify/`, `Netlist/{StdCells51,StdCellsSeq,CellLibAudit,JitCecCore,AriscaMulBridge,WholeAttest}`, `Cec/{ElabAigNative,ShardCoverNative,MulCutNative}`, `Cec/Netlist/{SeqBridge,RMapBuilder,RMapBijectivity,SiliconAlign,ReactiveSemantics,NativeWitnessEmit}` | **Trusted (standard Lean 4)** | `#guard_msgs`, `audit_axioms`, `scripts/headlines.d/bao1x.txt` enforce strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` unsafe). |
| **2. Verified x86-64 JIT Images** | `NativeHmacHkdf` (`sha256HashProc`), `NativeElabAig` (`elabAigCheckProc`), `NativeShardCover` (`trimWitnessProc` + `maskCoverProc`), `NativeMulCut` (`aigCutSubstCheckProc`), `CecHost` (`cecProc`), & `NativeAriscaWasm` (`shippedAriscaRealX64`) | **Machine-checked QBE→x86-64 proofs; narrow `_native_obs` runtime execution axiom** | Compiled & verified inside `LeanQbe`; `LeanQbe.Attest.runExec(Batch)` pins image digests and emits only narrow `_native_obs` axioms, audited by `auditStd3PlusNativeObs` (`imgs == 6`, `103` pos + `2` sha256 + `1` elabAig + `6` mut obs). |
| **3. TSMC Cell Library & Pinned Artifacts** | `Netlist/StdCells{51,Seq}.lean`, `Netlist/Cells/tsmc_seq_wrappers*.v`, `Netlist/CellLibAudit.lean` | **Auditable TCB (`~1,000` LOC Lean + `203` LOC Verilog)** | `6` pinned SHA-256 digests verified fail-closed via verified x86-64 `sha256HashProc` in `Sha256Attest` & `LiveWholeChip`; `13` kernel-checked truth-table & inventory proofs in `CellLibAudit.lean`. |
| **4. Front-End Lowering Boundary** | Single-structure `WholeAttest.NativeLayer4Lowering` (extending `FrontEndLowering rmap`) | **Explicit, auditor-visible theorem hypothesis** | Surfaced verbatim on `Live.silicon_correctness` — ALL shard COI-trimming (`48/48`), global output coverage (`13,867/13,867`), Gold/Impl `MulStage1` cut/substitution (`2/2`), `ELAG` v1 netlist lowering, and `BijectiveRMap 11548` are ALREADY discharged! Backed by `<= std3` `Cec/Netlist/{SeqBridge,ReactiveSemantics}` & `Quartz/Backend/FastLower`. |
| **5. Untrusted Alignment Glue** | `Netlist/WholeChipAlign.lean` (`11,548`-FF `RMap` rules, PI/PO alignment, `6` mutants, `MulStage1` lane cutter) | **Untrusted** | Checked fail-closed by kernel `Live.bijective_rmap_11548`, `elabAigCheckProc`, `48/48` `trimWitnessProc`, `13,867/13,867` `maskCoverProc`, `2/2` `aigCutSubstCheckProc`, `52/52` `rc=20` CEC/ARiSCA shards, and `6/6` negative-control mutants. |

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

### 4.2 Explicit Physical & Boundary Assumptions (`Netlist/CellLibAudit.lean` & `WholeAttest.lean`)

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

Recorded verbatim in `Verify/AuditCaveats.lean` (`canonicalAuditCaveatList`) and re-exported in `Netlist/CellLibAudit.lean`:
1. **`NoAesMemStall`**: No MEM-stage stall while an AES op occupies MEM (`aes.romOut` has unconditional reload `.en(1'h1)`).
2. **`NoIoAtomics`**: No AMO or unreserved `LR.W` targeting IO-PMA addresses.
3. **`TlbSingleHitDiscipline`**: `SFENCE.VMA` required before overlapping page-size remaps; valid L0 leaf PTEs.
4. **`SiliconCsrSemantics`**: Silicon-exact `MPRV`/`SUM`/RO-CSR/PTE-A/D/`xtval`/`xtvec`/`mepc[0]`/`sepc[0]`/`MSIP`/`MTIP`/`sie`-`sip`/`LRSC`/`b_resp` behavior.

---

## 5. Consolidated Three-Directory Layout (`LeanQbe/T/Examples/Quartz/Bao1x/`)

### 5.1 Nested Silicon TCB & Zero-CLI Native-JIT Sub-Package (`Netlist/`, standalone `lakefile.lean`)

Exempted from root `LeanQbe`'s strict `<= std3`-only hub gate so it can invoke `LeanQbe.Attest.runExec(Batch)` while keeping core `LeanQbe/` completely free of `LeanQbeAttest`:

| Module / Asset (under `Bao1x/Netlist/`) | Default Target? | External Netlist? | Role |
| :--- | :---: | :---: | :--- |
| `Cells/tsmc_seq_wrappers*.v` (`203` LOC) & `fetch_netlist.sh` | — | — | `12` composite TSMC 22ULP wrappers + SHA-256 netlist fetcher |
| `StdCells51.lean` (`371`) & `StdCellsSeq.lean` (`322`) | Yes | No | `87` comb + `24` seq/ICG/latch + `3` SRAM blackboxes = `114` `tsmcLib` entries |
| `CellLibAudit.lean` (`~320`) | Yes | No | `<= std3` TCB root: `6` SHA-256 pins, `TopLevelAssumptions`, `4` caveats, `13` truth-table/inventory proofs (`#guard_msgs <= std3`) |
| `Sha256Attest.lean` (`~250`) | Yes | No | Live verified x86-64 `sha256HashProc` attestation of `Cells/tsmc_seq_wrappers*.v` & `StdCells51.lean` + fail-closed `attestSha256File` |
| `WrapperAudit.lean` (`~1,250`) | Yes | No | In-kernel parsing & `RawNetlistReactiveRound` truth-table proofs for all `12/12` composite wrappers directly from SHA-256-pinned `Cells/tsmc_seq_wrappers.v` + `D-MB-CDN` async-vs-vendor-sync separation |
| `JitCecCore.lean` | Yes | No | `<= std3` `SizedBytes` `FDP1` packing, `MiterEquiv` / `ShardCover` / `StepMiter` → `TraceEquiv` bridges, `jit_cecfd_*` tactics, `auditStd3PlusNativeObs` |
| `AriscaMulBridge.lean` | Yes | No | `<= std3` DAG-shared AIG-pair → `BVP1` encoder (`encodeAigPairToBvp1`), `aigPair_evalComb_eq_of_ariscaWasmPost`, `0`-axiom `mulStage1_uncond_equiv_of_lanes_and_shell`, `jit_arisca_aig_pair(s)` tactics |
| `SyntheticCec.lean` | Yes | No | Zero-netlist end-to-end JIT-attested Netlist-to-Quartz CI suite (`qDualPipe`, `qFdreCosim` + mutant, `AddrMap`, `Lsu`) |
| `Layer4ComposeTest.lean` | Yes | No | Live x86-64 end-to-end composition test executing `NativeShardCover` & `NativeMulCut` (`imgs == 2`, `5` `_native_obs`) + `<= std3` non-vacuity regression (`physicalRawStep_not_singleStepEquiv`, `nonvacuity_siliconCert`, `nonvacuity_transfer_hyperproperty`) |
| `WholeChipAlign.lean` | Yes | No | Untrusted declarative `11,548`-FF `RMap` rules, PI/PO alignment, `6` cross-subsystem/PO mutants, and `MulStage1` lane/shell cutter |
| `WholeAttest.lean` (`~200`) | Yes | No | Crisp `<= std3` auditor specification: `Baochip1xTcbRoot`, non-vacuous `FrontEndLowering` (`SiliconStepEquiv`), `mkSiliconArtifactRoot`, and `Baochip1xSiliconCert` |
| `Layer4Bridge.lean` | Yes | No | Internal Layer-4 witness stitching (`NativeLayer4Lowering`, `baochip1x_silicon_correctness_native_layer4`, `declareLiveWholeChipCertNativeLayer4`) |
| `LiveWholeChip.lean` | Opt-in | Yes | `6` verified x86-64 JIT images (`sha256HashProc`, `elabAigCheckProc`, `trimWitnessProc` × `48` + `maskCoverProc` × `1`, `aigCutSubstCheckProc` × `2`, `cecProc` × `48` + `6` mut, `shippedAriscaProc` × `4`) + kernel `Live.bijective_rmap_11548` → **`LiveWholeChip.Live.baochip1x_silicon_verified`** / `Live.silicon_correctness` (`<= std3` + `108` `_native_obs`) |

*(Chip-agnostic netlist semantics, kernel `BijectiveRMap`, `ELAG` v1 emitter, and Layer-4 witness emitters live in `LeanQbe/T/Examples/Cec/{ElabAigNative,ShardCoverNative,MulCutNative}/` and `Cec/Netlist/{ReactiveSemantics,SeqBridge,RMapBuilder,RMapBijectivity,SiliconAlign,NativeWitnessEmit}.lean`.)*

### 5.2 Clean Modular Quartz RTL (`Arch/`, `36` files, `13,863` LOC, `<= std3`)

`Arch/` contains **zero mutants, stubs, or netlist parsers** — only executable PHOAS RTL, zero-padding schema proofs, `.Wf`, `stepFn_eq`, and domain-quiescence lemmas:

- **Top-Level & Shared (`3` files, `995` LOC):** `Prelude.lean` (`170`), `FastWf.lean` (`266`), `Baochip1x.lean` (`559`, **`11,548` FF** closed-loop 4-phase composition `qBaochip1x` & `qBaochip1xSiliconWrap`).
- **`VexRiscvAxi4` Core (`Arch/VexRiscv/`, `18` files, `7,719` LOC, `4,625` FF):** `Types` (`226`), `Decode` (`611`), `PipeArb` (`250`), `Fetch` (`352`, `120` FF), `StageRegs` (`333`, `508` FF), `RegFile` (`280`, `1,063` FF), `AluBranchShift` (`248`), `MulDiv` (`323`, `352` FF incl. `132`-FF `MulStage1`), `AesZkn` (`291`, `64` FF), `CsrTrap` (`975`, `709` FF), `Mmu` (`559`, `831` FF), `CacheCommon` (`254`), `ICache` (`347`, `114` FF), `Lsu` (`225`), `DataCache` (`505`, `264` FF), `DbusAxi` (`276`, `188` FF), `Debug` (`746`, `412` FF), `Core` (`895`, **`4,625` FF**).
- **`cram_axi` SoC (`Arch/Soc/`, `15` files, `5,149` LOC, `5,803` FF SoC + `1,120` FF Vex Cache SRAM Wrappers):** `AddrMap` (`160`), `AxiTypes` (`360`), `AxiFabric` (`928`, `1,250` FF), `SramWrappers` (`269`, `1,249` FF across `18` macros + `fdreCosim`), `CsrBus` (`414`, `21` FF), `Cdc` (`225`), `IrqMap` (`107`), `IrqArray` (`144`, `2,600` FF), `Mailbox` (`449`, `250` FF), `TicktimerSusres` (`361`, `926` FF), `Timers` (`253`, `265` FF), `CoreUser` (`211`, `219` FF), `SysCtrl` (`295`, `143` FF), `CsrSubsys` (`412`, `4,424` FF), `CramAxiSoc` (`584`, **`5,803` FF**).

### 5.3 Verification, Invariants & Concrete RV32 Refinement (`Verify/`, `28` files, `18,833` LOC, `<= std3`)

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
# 1. Build whole-chip architecture, TraceEquiv audit, and concrete 11,548-FF RV32 refinement (<= std3)
systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
  -p MemoryMax=24G -p MemorySwapMax=4G env LEAN_NUM_THREADS=4 \
  lake build LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xAudit \
             LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xRefinesRv32

# 2. Verify all curated Bao1x headlines are strictly <= std3 (0 sorry, 0 unsafe)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt

# 3. Run the self-contained zero-netlist CI targets (StdCells51/Seq, CellLibAudit, live x86-64
#    Sha256Attest, JitCecCore, AriscaMulBridge, SyntheticCec, WholeChipAlign, WholeAttest)
(cd LeanQbe/T/Examples/Quartz/Bao1x/Netlist && ./check.sh)
```

### 6.2 Fetch Netlist & Build the Live Whole-Chip Theorem (`LiveWholeChip.Live.silicon_correctness`)

```bash
# 1. Fetch / copy vex-redacted-clean.v and verify its pinned SHA-256 digest
BAOCHIP_NETLIST_SRC=/path/to/vex-redacted-clean.v \
  LeanQbe/T/Examples/Quartz/Bao1x/Netlist/fetch_netlist.sh /tmp/bao1x_netlist

# 2. Build all default CI targets + LiveWholeChip (verified x86-64 sha256HashProc, kernel
#    BijectiveRMap 11548, 48 cecFdProc + 4 shippedAriscaProc + 6 mutants, auditStd3PlusNativeObs)
cd LeanQbe/T/Examples/Quartz/Bao1x/Netlist
BAOCHIP_NETLIST_DIR=/tmp/bao1x_netlist ./check.sh
```

A successful build of `LiveWholeChip` guarantees:
1. Both `vex-redacted-clean.v` (`b04ba39c...`) and `Cells/tsmc_seq_wrappers.v` (`7c61b69a...`) matched their pinned `CellLibAudit` SHA-256 digests via verified x86-64 `sha256HashProc`,
2. `Live.bijective_rmap_11548 : BijectiveRMap 11548 Live.rmap` was checked directly in Lean's kernel (`<= std3`, `0` `_native_obs`) and `Live.elab_aig_11548_verified` certified the `ElabNetlist → AigerSeq` lowering via verified x86-64 `elabAigCheckProc`,
3. All `48/48` COI-trimmed `CEC2` shards passed `trimWitnessProc`, all `13,867/13,867` outputs (`11,548` FF + `2,319` POs) passed `maskCoverProc`, both Gold & Impl `MulStage1` cuts passed `aigCutSubstCheckProc`, all `52/52` positive shards (`48` `cecProc` sharing exact `CEC2` buffers + `4` `shippedAriscaProc`) returned `rc = 20#64`, and all `6/6` negative-control mutants were refuted via verified in-process x86-64 JIT images (`imgs == 6`, zero external CLI binaries), and
4. `LiveWholeChip.Live.silicon_correctness` passed `auditStd3PlusNativeObs` with strictly `<= std3` + `_native_obs` axioms only (`103` pos + `2` sha256 + `1` elabAig + `6` mut obs, `0` custom axioms, `0` `sorry`, `0` unsafe).
