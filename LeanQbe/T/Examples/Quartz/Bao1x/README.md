# Baochip-1x Formal Verification (`LeanQbe/T/Examples/Quartz/Bao1x`)

This directory contains the Lean 4 formal models and proofs for two subsystems of the taped-out
Baochip-1x RISC-V SoC:

1. **Main SoC (`cram_axi` + `VexRiscvAxi4`, `11,548` physical flip-flops):** Quartz RTL model,
   functional/security specifications, ISA refinement (both local `Rv32IsaSpec` and `Kraken.RISCV`),
   compiled RV32IM end-to-end and constant-time proofs, `v0.10.0` `bao1x-boot0.img` bootloader
   verification, and Tier-0/Tier-1 gate-level netlist equivalence against `vex-redacted-clean.v`.
2. **BIO Coprocessor (`bio_bdma`, `11,849` physical flip-flops):** Quartz RTL model of the four-core
   PicoRV32-derived I/O and DMA subsystem, `BioMachine` ISA specification on `Kraken.RISCV`,
   single-core ISA refinement (with streaming bus waits and `CoreSliceBridge`), subsystem and
   top-level `qBioBdma` datasheet/security theorems, symbolic firmware proofs (including
   single-core `qPicoRv32` bridges), and Tier-0/Tier-1 gate-level netlist front-end, Batch 1 +
   Batch 2 per-module CEC, standalone multiplier closure, and opt-in whole-block equivalence
   (four-core `qBioBdma ⊑ BioSystem` refinement is not proved).

---

## Directory Map

| Path | Tier | Scope & Documentation |
| :--- | :--- | :--- |
| [`Arch/`](Arch/) | Tier-0 (`<= std3`) | Main-chip Quartz RTL (`38` `.lean` files, `14,258` LOC): top-level [`Baochip1x.lean`](Arch/Baochip1x.lean) (`qBaochip1x`, `qBaochip1xSiliconWrap`, `11,548` FF), [`VexRiscv/`](Arch/VexRiscv/README.md) (`18` files, `4,625` FF), and `Soc/` (`15` files, `5,803` FF + `1,120` FF cache SRAM wrappers). |
| [`Verify/Specs/`](Verify/Specs/) & [`Verify/Invariants/`](Verify/Invariants/) | Tier-0 (`<= std3`) | Main-chip unit specs (`14` files), core/chip invariants (`12` files), top-level correctness certificate [`Baochip1xCorrectnessSpec.lean`](Verify/Baochip1xCorrectnessSpec.lean), `11` silicon datasheet/security corollaries in [`SiliconDatasheetTheorems.lean`](Verify/SiliconDatasheetTheorems.lean), and [`AuditCaveats.lean`](Verify/AuditCaveats.lean). |
| [`Verify/KrakenRefines/`](Verify/KrakenRefines/README.md) & [`Verify/EndToEnd/`](Verify/EndToEnd/) | Tier-0 (`<= std3`) | `Kraken.RISCV` refinement (`26` direct modules + `7` `MMode/` modules, `54,691` LOC), constant-time lockstep refinement (`CT-2`), and compiled RV32IM / constant-time end-to-end execution theorems depending only on Lean's standard three axioms (`<= std3`) and the hardware/SRAM model (`32` `EndToEnd/` modules, `29,372` LOC; `Kraken.RISCV` and the RV32 compiler are eliminated from exported statements). |
| [`Verify/Boot0/`](Verify/Boot0/README.md) | Tier-0 (`<= std3`) | Verification of `v0.10.0` `bao1x-boot0.img` (`89` `Boot0/` modules, `124,353` LOC + `7` `KrakenRefines/MMode/` modules): SHA-512 partition/code certificates, early init, CFG non-escape, boot policy, `COMBOHASH` drivers, and RFC 8032 Ed25519 / Ed25519ph machine-code proofs. |
| [`Verify/FiveCore/`](Verify/FiveCore/README.md) | Tier-0 (`<= std3`) | 5-core Baochip-1x demo (`66` direct `FiveCore/` modules, `90,332` LOC + `11` `OssBus/` modules, `17,300` LOC; `77` files, `107,632` LOC): hardened conservative AMBA bus (`AmbaBus`, explicit `A1`–`A6` assumptions with `f_aclk >= 3 * f_pclk` and `cfgTainted`), zero-hypothesis continuous `22.3M+`-step POR `v0.10.0` `boot0` (`pc = 0x6000_0000`) with RFC 8032 Ed25519ph developer-key verification -> `1,056`-B `SignatureInFlash` Vex Stage-1 -> 4 BIO cores (`fiveCoreSpec`), `23,397`-FF dual-silicon transfer bridge, and universal open-source BIO-simulation bus refinement (`OssBus/`). |
| [`Netlist/`](Netlist/README.md) | Tier-0 (`<= std3`) | Main-chip standard-cell library (`114` `tsmcLib` entries + `12` composite wrappers in `Cells/`), `CellLibAudit`, `62`-module `QuartzWordCerts`, `WholeChipAlign`, miter/bridge cores (`14` `.lean` files, `7,441` LOC), and [`fetch_netlist.sh`](Netlist/fetch_netlist.sh) for public [`vex-labeled-redacted-clean.v`](https://github.com/baochip/vex-sim/blob/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v) (`9,602,800` B, SHA-256 `384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b`). |
| [`Bio/`](Bio/README.md) | Tier-0 (`<= std3`) | BIO (`bio_bdma`) verification (`118` `.lean` files, `115,971` LOC): `Bio/Arch/` (`52` files, `47,832` LOC, `11,849`-FF `qBioBdma`), [`Bio/Netlist/`](Bio/Netlist/README.md) (`9` `.lean` files, `9,134` LOC + [`fetch_bio_netlist.sh`](Bio/Netlist/fetch_bio_netlist.sh) for public [`bio-labeled-redacted.v`](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/bio-labeled-redacted.v), `10,399,630` B, SHA-256 `8c50c892313ad792b16270250478fd12828018a61ac608c5a70a52167a01c483`), and `Bio/Verify/` (`57` files, `59,005` LOC across `BioIsa/`, `CoreRefines/`, `Datasheet/`, `Programs/`, `Top/`). |
| [`tier1/Bao1xNetlist/`](../../../../../tier1/Bao1xNetlist/README.md) | Tier-1 (`<= std3` + `_native_obs`) | Main-chip Tier-1 drivers (`10` `.lean` files, `9,412` LOC): SHA-256 attestation, in-kernel `12`-wrapper audit, `WholeAttest`, `AuditObsNegativeTest`, synthetic CEC, and opt-in live whole-chip equivalence (`LiveWholeChip`). |
| [`tier1/Bao1xBioNetlist/`](../../../../../tier1/Bao1xBioNetlist/README.md) | Tier-1 (`<= std3` + `_native_obs` / QBE-IR interp / `IO`) | BIO Tier-1 drivers (`16` `.lean` files, `10,701` LOC): fail-closed netlist loader, front-end elaborator, census, Level-(a) companion cell auditor, Batch 1 + Batch 2 leaf CEC (`150` modules = `9,439` FF via QBE-IR), `BioMulArisca{Test,Live}`, `BioWholeBlockProbe`, `BioLiveWholeBlockCec` (`47/47`, `20.8 s`), and opt-in `47/47`-shard `BioLiveWholeBlock` (`<= std3` + `111` pinned `_native_obs` across `8` x86-64 images). |
| [`tier1/Bao1xOssBusNetlist/`](../../../../../tier1/Bao1xOssBusNetlist/README.md) | Tier-1 (`<= std3` + `_native_obs`) | Open-source BIO-simulation bus Tier-1 drivers (`24` `.lean` files, `7,273` LOC + `synth_oss_bus.sh`): CI-safe loader/test & pure `<= std3` linkage core, plus `6` opt-in live targets certifying `19/20` Yosys `0.65` netlists (`37,049` FFs across all `9/9` BIO ports), `8/8` linked mutants, Path 1 / Path 2 `AmbaBus` refinement, and live chained `ElabAigWire` non-vacuity (`5` x86-64 images, `118` pinned `_native_obs`). |

Additional reference documents in this directory:
- [`BAOCHIP_VERIFICATION_ARCHITECTURE.md`](BAOCHIP_VERIFICATION_ARCHITECTURE.md): technical overview
  of the main-chip Quartz-to-netlist equivalence pipeline and `SiliconMiterBridge` composition.
- [`BAOCHIP_QUARTZ_AUDIT.md`](BAOCHIP_QUARTZ_AUDIT.md): auditor reading guide and TCB ledger for
  the main-chip `cram_axi` verification stack.

---

## Registered Headline Manifests

Every Tier-0 theorem registered below is checked by `audit_axioms` to depend only on Lean's
standard axioms `[propext, Classical.choice, Quot.sound]` (`<= std3`), with no `sorry`,
`native_decide`, `bv_decide`, or `unsafe` declarations. Tier-1 manifests allow narrow pinned
execution-observation axioms (`_native_obs`) via `audit_axioms --allow-attest-obs`.

| Manifest | Tier | Headlines | Scope |
| :--- | :--- | ---: | :--- |
| [`scripts/headlines.d/bao1x.txt`](../../../../../scripts/headlines.d/bao1x.txt) | Tier-0 | `333` | Main-chip `Arch`, `Verify/{Specs,Invariants,AuditCaveats,Baochip1xCorrectnessSpec,SiliconDatasheetTheorems,SramModel}`, `KrakenRefines` + `EndToEnd` (`23`), `Bao1x.Netlist` (`40`), and `Cec.Netlist.{SeqBridge,SiliconMiterBridge}` (`7`). |
| [`scripts/headlines.d/bao1x_boot0.txt`](../../../../../scripts/headlines.d/bao1x_boot0.txt) | Tier-0 | `175` | `v0.10.0` `bao1x-boot0.img` verification (`Verify/Boot0/*`). |
| [`scripts/headlines.d/bao1x_mmode.txt`](../../../../../scripts/headlines.d/bao1x_mmode.txt) | Tier-0 | `50` | M-mode and `boot0` hardware/silicon refinement (`Verify/KrakenRefines/MMode/*`). |
| [`scripts/headlines.d/bao1x_fivecore.txt`](../../../../../scripts/headlines.d/bao1x_fivecore.txt) | Tier-0 | `85` | 5-core continuous POR `boot0` (`pc = 0x6000_0000`, RFC 8032 Ed25519ph) -> `SignatureInFlash` Vex Stage-1 -> `AmbaBus` -> 4 BIO cores & dual-silicon transfer (`Verify/FiveCore/*`). |
| [`scripts/headlines.d/bao1x_ossbus.txt`](../../../../../scripts/headlines.d/bao1x_ossbus.txt) | Tier-0 | `86` | Open-source BIO-simulation bus models, `M1`–`M9` witnesses, universal `AmbaBus` refinement & netlist transfer seams (`Verify/FiveCore/OssBus/*`). |
| [`scripts/headlines.d/riscv.txt`](../../../../../scripts/headlines.d/riscv.txt) | Tier-0 | `62` | Shared RISC-V stack: `19` `Verify/KrakenRefines/*` + `14` `Kraken.*` + `29` `LeanQbe.T.Rv32.*`. |
| `scripts/headlines.d/bio_*.txt` (`3` files) | Tier-0 | `1,010` | BIO subsystem (`bio_arch.txt` `565`, `bio_verify.txt` `294`, `bio_netlist.txt` `151`, incl. shared chip-agnostic `Cec.Netlist` `MulCutAigBridge` `29` + `SiliconMiterBridge`/`ZeroGap*` `20`). |
| [`scripts/headlines.d/tier1/bao1x.txt`](../../../../../scripts/headlines.d/tier1/bao1x.txt) | Tier-1 | `20` | CI-safe main-chip Tier-1 theorems (`Sha256Attest`, `WrapperAudit`, `WholeAttest`, `Layer4ComposeTest`). |
| [`scripts/headlines.d/tier1/bao1x_oracle_x64.txt`](../../../../../scripts/headlines.d/tier1/bao1x_oracle_x64.txt) | Tier-1 | `9` | Opt-in x86-64 `SyntheticCec` theorems (`--with-oracle`). |

---

## Trust Boundary and Two-Tier Separation

The repository enforces a hard boundary between Tier-0 and Tier-1 (`scripts/check_firewall.py`,
rule `[J1]`; see [`docs/two_tier_policy.md`](../../../../../docs/two_tier_policy.md)):

- **Tier-0 (`LeanQbe/T/Examples/Quartz/Bao1x/**`):** Pure Lean 4 definitions and proofs (`<= std3`).
  No external netlists, no `MetaM` JIT attestation, and no solver calls are needed to build or
  audit Tier-0.
- **Tier-1 (`tier1/Bao1xNetlist/`, `tier1/Bao1xBioNetlist/`, `tier1/Bao1xOssBusNetlist/`):**
  Separate Lake workspace (`tier1/lakefile.toml`). Main-chip live equivalence runs `8` QBE-compiled,
  machine-checked x86-64 images in-process via `LeanQbe.Attest.runExec` / `runExecBatch`,
  introducing narrow `_native_obs` axioms tied to pinned image digests. In `tier1/Bao1xBioNetlist/`,
  Batch 1 and Batch 2 leaf-module runners (`bio_live_leaf_cec`, `bio_live_batch2_cec`) execute
  LeanQbe's verified QBE-IR `FlatModule` interpreter in `IO`, while `BioMulArisca{Test,Live}`,
  `BioLivePioDividerThm` (for SHA-256), `bio_live_whole_block_cec`, and opt-in `BioLiveWholeBlock`
  invoke verified x86-64 images (introducing pinned `_native_obs` axioms in theorem modules). In
  `tier1/Bao1xOssBusNetlist/`, `Bao1xOssBusNetlist` and `Bao1xOssBusZeroGapCore` are CI-safe, while
  `6` opt-in live targets run `LeanQbe.Attest.runExec` across `5` verified x86-64 images (`18/19`
  netlists; `ahb2apb_bio_sfr_gl.v` uses direct in-kernel `ElabNetlist` + `2` images), introducing
  `118` pinned `_native_obs` axioms in `Live.oss_bus_refines_all_verified`.
- **Netlist elaborator and `VSP1` TCB:** For both main-chip and BIO whole-block certificates,
  `VSP1` (`VerilogSpanNative.ByteSpanNetlistSat`) verifies contiguous byte-span partitioning of
  the SHA-256-pinned netlist bytes and `ELAG` structural consistency; it does **not** parse
  Verilog cell semantics or prove that the extracted `ElabNetlist` matches the Verilog gate
  semantics of the raw bytes. The Lean netlist elaborator (`Parser`, `Hier`, `ClockTrace`, `Elab`,
  `D-MB-CDN` async-clear override on `MB{2,4}SRLSDFCNQD`, `tieUndrivenModOutputs`, CTS clock
  aliasing, `emitElabAigWitness`) therefore remains in the TCB alongside Lean's kernel, the narrow
  `_native_obs` runtime execution axiom for the `8` verified x86-64 images, the `tsmcLib` /
  `BioCells` primitive definitions, and the explicit behavioral cuts and pin ties.

---

## Assumptions, Cuts, and Limitations

### Main SoC (`cram_axi` + `VexRiscvAxi4`)
- **Four confirmed silicon caveats ([`Verify/AuditCaveats.lean`](Verify/AuditCaveats.lean)):**
  Top-level ISA refinement and audit certificates expose four explicit predicates rather than
  hiding them in proofs:
  1. `NoAesMemStall`: no MEM-stage stall while an AES instruction occupies MEM (`aes.romOut`
     reloads unconditionally).
  2. `NoIoAtomics`: software does not issue AMO or unreserved `LR.W` to IO-PMA addresses.
  3. `TlbSingleHitDiscipline`: software executes `SFENCE.VMA` before overlapping page-size remaps
     and uses valid leaf PTEs at L0.
  4. `SiliconCsrSemantics`: models the taped-out CSR/MMU/LRSC nuances (`sstatus.MPRV`, ITLB `SUM`,
     `MPRV` privilege for `U`/`SUM`, RO-CSR writes not trapping, PTE A/D bits ignored, `xtval`
     capture, direct `xtvec`, writable `mepc[0]`/`sepc[0]`, `mip.MSIP`/`mip.MTIP`, unmasked
     `sie`/`sip`, addressless 1-bit LR/SC reservation surviving traps, unobservable write `b_resp`).
- **Hardware cuts and functional ties:** `18` `rdram*` SRAM macros are cut at their macro pins and
  modeled behaviorally (`ChipRams18`); `5` clock domains are modeled as independent tick enables
  (`ClockTicks5`); gate-level equivalence holds under `SiliconFunctionalPins` (`7` zero DFT/BIST
  ties, `36` shared physical pins, `testSe = 0`). Analog timing, setup/hold, power, and fault
  injection are out of scope.
- **Standard-cell TCB:** The `114` `tsmcLib` entries in `Netlist/StdCells{51,Seq}.lean` are
  auditable Lean definitions (`12` composite wrappers in `Netlist/Cells/tsmc_seq_wrappers.v` are
  parsed and verified in-kernel by `WrapperAudit`). External vendor simulation models
  (`stdcells_rtl.v`, `mbdff.v`) are pinned by SHA-256 in `CellLibAudit`, not re-parsed during
  main-chip builds.
- **ISA refinement and `boot0` boundaries:** `KrakenRefines` M3/M4/CT-3 cover bare M-mode RV32IM
  on the M2 aperture with debug idle; `MMode/` proves multi-cycle RV32IM M2 plus standalone
  per-instruction unit bridges for `Zicsr`/traps/`MRET`/RVC/MMIO rather than a full multi-cycle
  pipeline proof from POR to `jump_to`. See [`Verify/KrakenRefines/README.md`](Verify/KrakenRefines/README.md)
  and [`Verify/Boot0/README.md`](Verify/Boot0/README.md) for exact hypotheses.

### BIO Subsystem (`bio_bdma`)
- **Current scope and open boundaries:** Quartz RTL (`11,849`-FF `qBioBdma`), `BioMachine` ISA
  spec, single-core refinement (`qPicoRv32 ⊑ stepCore` with streaming bus waits and
  `CoreSliceBridge`), subsystem and top-level `qBioBdma` datasheet/security theorems
  (`Verify/Datasheet/` and `Verify/Top/`), symbolic firmware proofs (`Verify/Programs/` and
  single-core `qPicoRv32` bridges), Batch 1 + Batch 2 per-module CEC (`150` modules = `9,439` FFs
  via QBE-IR), standalone 4× `33×33→64` multiplier closure (`BioMulAriscaLive`), and opt-in
  `47/47`-shard whole-block `BioLiveWholeBlock` (`11,849` FF + `1,297` PO = `13,146` outputs,
  `<= std3` + `111` pinned `_native_obs` across `8` x86-64 images, `0` `hMulCut`, `sramtrm[2:0]`
  unconstrained) are implemented and tested. **Four-core `qBioBdma ⊑ BioSystem` refinement is not proved**, `CM7AAB_DW_640`
  is an unmodeled redacted blackbox cut, `4 × bioram1kx32` are behavioral SRAM cuts, and analog
  timing, setup/hold, metastability, power, and fault injection are out of scope. See
  [`Bio/README.md`](Bio/README.md) and [`Bio/Verify/BioIsa/ERRATA.md`](Bio/Verify/BioIsa/ERRATA.md)
  for exact hypotheses, TCB boundaries, and confirmed RTL/silicon errata.

---

## Quick Verification Commands

```bash
# Audit Tier-0 headline manifests (no external netlists required)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bao1x\n'; cat scripts/headlines.d/bao1x.txt)
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bao1x_boot0\n'; cat scripts/headlines.d/bao1x_boot0.txt)
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bao1x_mmode\n'; cat scripts/headlines.d/bao1x_mmode.txt)
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bao1x_fivecore\n'; cat scripts/headlines.d/bao1x_fivecore.txt)
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bao1x_ossbus\n'; cat scripts/headlines.d/bao1x_ossbus.txt)
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bio\n'; cat scripts/headlines.d/bio_*.txt)

# Build CI-safe Tier-1 targets (main-chip and BIO, no external netlists required)
bash scripts/tier1_check.sh --suite bao1x
(cd tier1 && lake build --wfail Bao1xBioNetlist bio_netlist_locate_test bio_elab_test bio_module_cec_test bio_mul_arisca_test)
```
