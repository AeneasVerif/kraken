# Baochip-1x Formal Verification (`LeanQbe/T/Examples/Quartz/Bao1x`)

This directory contains the Lean 4 formal models and proofs for two subsystems of the taped-out
Baochip-1x RISC-V SoC:

1. **Main SoC (`cram_axi` + `VexRiscvAxi4`, `11,548` physical flip-flops):** Quartz RTL model,
   functional/security specifications, ISA refinement (both local `Rv32IsaSpec` and `Kraken.RISCV`),
   compiled RV32IM end-to-end and constant-time proofs, `v0.10.0` `bao1x-boot0.img` bootloader
   verification, and Tier-0/Tier-1 gate-level netlist equivalence against `vex-redacted-clean.v`.
2. **BIO Coprocessor (`bio_bdma`, `11,849` physical flip-flops):** Quartz RTL model of the four-core
   PicoRV32-derived I/O and DMA subsystem, `BioMachine` ISA specification on `Kraken.RISCV`,
   single-core ISA refinement, compositional datasheet/security theorems, symbolic firmware proofs,
   and Tier-0/Tier-1 gate-level netlist front-end and per-module CEC infrastructure (in progress).

---

## Directory Map

| Path | Tier | Scope & Documentation |
| :--- | :--- | :--- |
| [`Arch/`](Arch/) | Tier-0 (`<= std3`) | Main-chip Quartz RTL (`36` `.lean` files, `14,221` LOC): top-level [`Baochip1x.lean`](Arch/Baochip1x.lean) (`qBaochip1x`, `qBaochip1xSiliconWrap`, `11,548` FF), [`VexRiscv/`](Arch/VexRiscv/README.md) (`18` files, `4,625` FF), and `Soc/` (`15` files, `5,803` FF + `1,120` FF cache SRAM wrappers). |
| [`Verify/Specs/`](Verify/Specs/) & [`Verify/Invariants/`](Verify/Invariants/) | Tier-0 (`<= std3`) | Main-chip unit specs (`14` files), core/chip invariants (`12` files), top-level correctness certificate [`Baochip1xCorrectnessSpec.lean`](Verify/Baochip1xCorrectnessSpec.lean), `11` silicon datasheet/security corollaries in [`SiliconDatasheetTheorems.lean`](Verify/SiliconDatasheetTheorems.lean), and [`AuditCaveats.lean`](Verify/AuditCaveats.lean). |
| [`Verify/KrakenRefines/`](Verify/KrakenRefines/README.md) & [`Verify/EndToEnd/`](Verify/EndToEnd/) | Tier-0 (`<= std3`) | `Kraken.RISCV` refinement (`26` direct modules + `7` `MMode/` modules), constant-time lockstep refinement (`CT-2`), and TCB-free compiled RV32IM / constant-time end-to-end execution (`33` `EndToEnd/` modules). |
| [`Verify/Boot0/`](Verify/Boot0/README.md) | Tier-0 (`<= std3`) | Verification of `v0.10.0` `bao1x-boot0.img` (`89` `Boot0/` modules + `7` `KrakenRefines/MMode/` modules): SHA-512 partition/code certificates, early init, CFG non-escape, boot policy, `COMBOHASH` drivers, and RFC 8032 Ed25519 / Ed25519ph machine-code proofs. |
| [`Netlist/`](Netlist/README.md) | Tier-0 (`<= std3`) | Main-chip standard-cell library (`114` `tsmcLib` entries + `12` composite wrappers in `Cells/`), `CellLibAudit`, `62`-module `QuartzWordCerts`, `WholeChipAlign`, and miter/bridge cores (`14` `.lean` files). |
| [`Bio/`](Bio/README.md) | Tier-0 (`<= std3`) | BIO (`bio_bdma`) verification (`93` `.lean` files, `81,700` LOC): `Bio/Arch/` (`50` files, `11,849` FF `qBioBdma`), [`Bio/Netlist/`](Bio/Netlist/README.md) (`4` `.lean` files + one-line netlist placeholder), and `Bio/Verify/` (`39` files across `BioIsa/`, `CoreRefines/`, `Datasheet/`, `Programs/`). |
| [`tier1/Bao1xNetlist/`](../../../../../tier1/Bao1xNetlist/README.md) | Tier-1 (`<= std3` + `_native_obs`) | Main-chip Tier-1 drivers (`9` `.lean` files): SHA-256 attestation, in-kernel `12`-wrapper audit, `WholeAttest`, synthetic CEC, and opt-in live whole-chip equivalence (`LiveWholeChip`). |
| [`tier1/Bao1xBioNetlist/`](../../../../../tier1/Bao1xBioNetlist/README.md) | Tier-1 (`IO` / QBE-IR interp) | BIO Tier-1 drivers (`10` `.lean` files): fail-closed netlist loader, front-end elaborator, census, Level-(a) companion cell auditor, and per-module leaf CEC harness. |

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
| [`scripts/headlines.d/riscv.txt`](../../../../../scripts/headlines.d/riscv.txt) | Tier-0 | `62` | Shared RISC-V stack: `19` `Verify/KrakenRefines/*` + `14` `Kraken.*` + `29` `LeanQbe.T.Rv32.*`. |
| `scripts/headlines.d/bio_*.txt` (`15` files) | Tier-0 | `791` | BIO subsystem (`bio_s0` `8`, `bio_netlist_frontend` `25`, `bio_arch_*` `552` across `8` manifests, `bio_isa_spec` `56`, `bio_module_cec` `11`, `bio_verify_core_refines` `68`, `bio_verify_datasheet` `44`, `bio_verify_programs` `27`). |
| [`scripts/headlines.d/tier1/bao1x.txt`](../../../../../scripts/headlines.d/tier1/bao1x.txt) | Tier-1 | `20` | CI-safe main-chip Tier-1 theorems (`Sha256Attest`, `WrapperAudit`, `WholeAttest`, `Layer4ComposeTest`). |
| [`scripts/headlines.d/tier1/bao1x_oracle_x64.txt`](../../../../../scripts/headlines.d/tier1/bao1x_oracle_x64.txt) | Tier-1 | `9` | Opt-in x86-64 `SyntheticCec` theorems (`--with-oracle`). |

---

## Trust Boundary and Two-Tier Separation

The repository enforces a hard boundary between Tier-0 and Tier-1 (`scripts/check_firewall.py`,
rule `[J1]`; see [`docs/two_tier_policy.md`](../../../../../docs/two_tier_policy.md)):

- **Tier-0 (`LeanQbe/T/Examples/Quartz/Bao1x/**`):** Pure Lean 4 definitions and proofs (`<= std3`).
  No external netlists, no `MetaM` JIT attestation, and no solver calls are needed to build or
  audit Tier-0.
- **Tier-1 (`tier1/Bao1xNetlist/`, `tier1/Bao1xBioNetlist/`):** Separate Lake workspace
  (`tier1/lakefile.toml`). Main-chip live equivalence runs `8` QBE-compiled, machine-checked x86-64
  images in-process via `LeanQbe.Attest.runExec` / `runExecBatch`, introducing narrow `_native_obs`
  axioms tied to pinned image digests. BIO Tier-1 executables currently use pure `IO` and LeanQbe's
  verified QBE-IR `FlatModule` interpreter (`cecInterpRealization`) rather than native x86-64
  `CecX64` images.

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
- **Work in progress:** Quartz RTL (`11,849` FF `qBioBdma`), `BioMachine` ISA spec, single-core
  refinement (`qPicoRv32 ⊑ stepCore`), subsystem datasheet theorems, symbolic firmware proofs, and
  Batch 1 leaf-module CEC (`17` leaf modules = `3,613` FFs via QBE-IR `cecInterpRealization`) are
  merged. Remaining leaf CEC modules, whole-block `11,849`-FF CEC, multiplier gate-level closure
  for BIO, four-core `qBioBdma ⊑ BioSystem` refinement, and the live L6 ground theorem are not yet
  completed. See [`Bio/README.md`](Bio/README.md) and [`Bio/Verify/BioIsa/ERRATA.md`](Bio/Verify/BioIsa/ERRATA.md)
  for the full gap list and confirmed RTL/silicon errata.

---

## Quick Verification Commands

```bash
# Audit Tier-0 headline manifests (no external netlists required)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x.txt
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x_boot0.txt
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bao1x_mmode.txt
lake env .lake/build/bin/audit_axioms scripts/headlines.d/bio_*.txt

# Build CI-safe Tier-1 targets (main-chip and BIO, no external netlists required)
bash scripts/tier1_check.sh --suite bao1x
(cd tier1 && lake build --wfail Bao1xBioNetlist bio_netlist_locate_test bio_elab_test bio_module_cec_test)
```
