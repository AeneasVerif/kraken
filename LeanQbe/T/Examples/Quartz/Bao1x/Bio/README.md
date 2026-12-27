# Baochip-1x BIO (`bio_bdma`) Subsystem Verification

This directory (`118` Tier-0 `.lean` files, `115,891` LOC) together with `3`
`scripts/headlines.d/bio_*.txt` manifests (`bio_arch.txt`, `bio_verify.txt`, `bio_netlist.txt`;
`1,004` registered `<= std3` headline theorems, including `49` shared chip-agnostic
`Examples/Cec/Netlist/` theorems in `bio_netlist.txt`) and its companion Tier-1 package
[`tier1/Bao1xBioNetlist/`](../../../../../../tier1/Bao1xBioNetlist/README.md) (`16` `.lean` files,
`10,641` LOC) contain the formal verification effort for the **BIO** (Bao I/O) coprocessor
(`bio_bdma`, `11,849` physical flip-flops) of Baochip-1x.

**Current scope and open boundaries:** The RTL, cell-library, and ISA-spec layers (`11,849`-FF
`qBioBdma`, Batch 1 + Batch 2 per-module leaf CEC covering `150` modules = `9,439` FFs via QBE-IR,
single-core L3 refinement with streaming bus waits and `CoreSliceBridge`, L4 subsystem
datasheet/security, L5 symbolic firmware) and top-level Tier-0/Tier-1 bridges
(`BioWholeBlockAlign`, `BioWholeBlockShards`, `BioZeroGapCore`, `BioZeroGapTransfer`,
`MulCutAigBridge`, `ZeroGapGeneric`, `Verify/Top/` 11-property `BioSiliconAllTopProps` +
`TopImemLoadLift` + `TopCoreEventBridge`, `BioMulAriscaLive`, `BioLiveWholeBlockCec`, and opt-in
`47/47`-shard `BioLiveWholeBlock` passing live on `bio-labeled-redacted.v` with `<= std3` + `111`
pinned `_native_obs` across `8` x86-64 images) are merged. **Four-core `qBioBdma ⊑ BioSystem` refinement is not proved**, `CM7AAB_DW_640` is
an explicit blackbox cut, `4 × bioram1kx32` are behavioral SRAM cuts, and analog timing,
setup/hold, metastability, power, and fault injection are out of scope (see
[Section 6](#6-what-is-proved-vs-not-proved) and
[Section 7](#7-confirmed-silicon-errata-cuts-and-assumptions)).

---

## 1. Subsystem Overview

The BIO subsystem (`bio_bdma`) is a four-core programmable real-time I/O and DMA coprocessor
inside Baochip-1x (upstream overview: `baochip-1x/docs/src/ch02-00-bio-overview.md`). It contains:

- **Four PicoRV32-derived cores (`mach_0`..`mach_3`):** configured as RV32E + C + Zmmul (`x0`–`x15`
  architectural registers, 33×33 fast multiplier `picorv32_pcpi_fast_mul`), each backed by a
  private `1024×32` (`4 KiB`) instruction RAM macro (`bioram1kx32` wrapped in `Ram_1rw_s` +
  `rbspmux`) and an ICG-gated per-core clock derived from `aclk` (`1,202` FF per core).
- **Register-mapped I/O bank (`x16`–`x31`)** on every core:
  - `x16`–`x19` (r/w, blocking): four shared hardware FIFOs (`regfifo`, 9-word capacity in RTL:
    8-entry storage plus 1-word output register `storage_dat1`). Writes stall when full; reads stall
    when empty (simultaneous reads broadcast the head entry).
  - `x20` (-/w, blocking): halt-to-quantum until a pulse arrives from the core's fractional clock
    divider (`pio_divider`) or a host-selected external GPIO pin.
  - `x21`–`x26`: 32-bit masked GPIO access (`x26` mask; `x21` masked r/w; `x22` set-on-1; `x23`
    clear-on-0; `x24` set output direction; `x25` set input direction). Per-bit `set`/`clr` ORs
    across the four cores feed two 32-bit `scc_ff` aggregators (`gpio_aggregator`,
    `gpdir_aggregator`), where simultaneous `set[g] = 1` and `clr[g] = 1` holds `q[g]`.
  - `x27`–`x30`: shared 32-bit event register (`[31:24]` FIFO level triggers; `[23:0]` set/clear
    flags via `x28`/`x29`; `x27` sensitivity mask; `x30` blocking read when `event_mask != 0` and
    `(event_mask & events) == 0`).
  - `x31` (r/-): `[31:30]` core ID, `[29:0]` cycle counter (`aclk` ticks while enabled).
- **Host APB SFR bank (`pclk` domain):** control, configuration, FIFO TX/RX/level/clear, event
  triggers/status, quantum dividers, GPIO sync-bypass and polarity inversion, IRQ masks/edge
  config, debug PC/trap readback, BDMA whitelist configuration, four FIFO page-alias apertures,
  and host instruction-memory loading and readback.
- **BDMA (DMA) path (`aclk` / `hclk` domains):** connects the four cores' load/store units through
  fixed-priority arbitration (`picorv32_axi_adapter`, register slices `axil_register_{rd,wr}`,
  `arbiter`/`priority_encoder`), an address-filter whitelist (`axil_filter`, empty by default), a
  1×2 AXI4-Lite crossbar (`axil_crossbar*`), two dual-clock CDC bridges (`axil_cdc*`), and an
  AXI→AHB bridge (`CM7AAB_DW_640`, redacted to an empty black box in the external netlist).

### Silicon Configuration and Structural Inventory

The taped-out `bio_bdma` netlist was synthesized with:
- **Defined:** `REGISTER_RAM`, `PIPELINE_AXI_RD`, `ENABLE_MUL`.
- **Undefined:** `USE_OSS_BRIDGE`, `PIPELINE_AXI_WR`, `FPGA`, `SIM`.

Observed structural inventory of the public external gate-level netlist
([`bio-labeled-redacted.v`](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/bio-labeled-redacted.v),
`10,399,630` bytes, SHA-256 `8c50c892313ad792b16270250478fd12828018a61ac608c5a70a52167a01c483`,
fetched outside git via [`Netlist/fetch_bio_netlist.sh`](Netlist/fetch_bio_netlist.sh); see
[`Netlist/README.md`](Netlist/README.md) and [`Netlist/FRONTEND_NOTES.md`](Netlist/FRONTEND_NOTES.md)):
`971` modules in file (`69,665` leaf cell instances under `bio_bdma` across `130` distinct cell
types), `11,849` flip-flop bits (`8,900` `aclk↑`, `2,491` `pclk↑`, `330` `hclk↑`, `128` `aclk↓`;
`3,713` async-clear, `132` async-set, `8,004` sync/none), `22` scan lock-up latches (`LNQD`),
`535` clock gates (`CKLNQD`), `4 × bioram1kx32` hard macros, `1 × CM7AAB_DW_640` bridge blackbox
cut, and `579` top-level ports (`2,089` input bits / `896` output bits).

---

## 2. Directory Layout and Merged Components

| Path / Manifest | Files (LOC) | Headlines (`<= std3`) | Merged Scope |
| :--- | ---: | ---: | :--- |
| [`Netlist/`](Netlist/README.md) (`bio_netlist.txt`) | `9` (`9,041`) | `96` (`2 + 25 + 11 + 13 + 18 + 27`) | `BioArtifacts` SHA-256 pins + `fetch_bio_netlist.sh` for public `bio-labeled-redacted.v` and 4 companions, `130`-cell `BioCells` + `12` pure-Lean composite wrappers, kernel-checked `BioCellAudit`, Batch 1 & Batch 2 alignment + `cecPost → TraceEquiv` bridges, `BioWholeBlockAlign` (`47`-shard partition) & `BioWholeBlockShards` (`59`-fn `W2AG` package), `BioZeroGapCore` (`BioFunctionalPins` with `sramtrm[2:0]` unconstrained, `bvp1_unsat_of_ariscaSpec1_fast`, `bio_zero_gap_live`), and `BioZeroGapTransfer` (L2↔L6 `BioSiliconAllTopProps` seam). |
| [`Arch/`](Arch/) (`bio_arch.txt`) | `52` (`47,832`) | `565` | Hand-written Quartz RTL for all submodules (`RegFifo`, `PioDivider`, `CdcBlinded`, `ImemRam`, `PicoRegsBio`, `PicoFastMul`, `PicoRv32/*` `1,202` FF, `ApbSfr`/`SfrBank*`, `Axil/*` adapter/register/crossbar/CDC/filter, `Prims`, `Glue/*`) and top-level modular `qBioBdma` / `qBioBdmaSiliconWrap` (`11,849` FF, exact state-bit partition), closed-loop `stepBioBdmaClosedLoopOf` (`4 × bioram1kx32` + explicit `CM7AAB_DW_640` cut), and top-level structural/quirk proofs (`BioBdmaProps`, `BioBdmaQuirkProps`, `BioBdmaSfrProps`). |
| [`Verify/BioIsa/`](Verify/BioIsa/) (`bio_verify.txt`) | `11` (`8,122`) | `67` | `BioMachine` / `BioSystem` instruction-level specification on `Kraken.RISCV`, `KrakenBridge` (`stepCore_simulates_byteStep1`, `bioCore_runs_of_kraken_eventually`, `bioCore_runs_of_kraken_eventually_anyEnv`, `bioOffDmemPreserved`, `bio_mul_add_sw_witness`), Layer-B `Clean`, `9` kernel-checked `GoldenTraces`, and [`ERRATA.md`](Verify/BioIsa/ERRATA.md) (E1–E16). |
| [`Verify/CoreRefines/`](Verify/CoreRefines/) (`bio_verify.txt`) | `20` (`27,060`) | `113` | Layer L3 single-core multi-cycle refinement with explicit wait-state stuttering `qPicoRv32` (`1,202` FF) ⊑ `BioIsa.Step.stepCore` (`CoreRefinesBioMachine.lean`): 32-bit + 16-bit RV32C decode equivalence, all `12` instruction classes, arbitrary bus wait-state stuttering & per-cycle varying `BioCoreEnv` streams (`*_stream`, `StreamStepContract`), `coreBoundaryRel_frame_imem`, reset establishment, inductive multi-step trace refinement, and `CoreSliceBridge` (`routeAddr_agrees_evalFilter`, `coreSlice_imem_refines_*_stream` incl. 1-cycle `cpuStateLdmem` waits via `PicoStateEqModLdmemRegOut`, and streaming `kraken_eventually_refines_qPicoRv32_stream` + `_nonvacuous` with `BioWordDisjointFromDmem`). |
| [`Verify/Datasheet/`](Verify/Datasheet/) (`bio_verify.txt`) | `8` (`6,363`) | `48` | Layer L4 compositional datasheet and security proofs (`DatasheetSummary.lean`): BDMA address-filter isolation, crossbar window isolation & `DECERR` (`BdmaIsolation`, `BdmaCoupledDischarge`, `BdmaCrossbarNoEco13`, `BdmaDecerrWitness`, `BdmaMappedFilterWitness`), host/core IMEM exclusion & program load/readback (`ImemSecurity`), host SFR/FIFO/event/IRQ/quantum/GPIO composition (`SubsystemDatasheet`), and unified non-vacuity witness (`bio_datasheet_nonvacuous`). |
| [`Verify/Programs/`](Verify/Programs/) (`bio_verify.txt`) | `6` (`3,747`) | `27` | Layer L5 symbolic firmware proofs on `BioMachine` + `KrakenBridge` (`ProgramSummary.lean`): `GpioPulseProg`, `FifoPipelineProg`, `EventSyncProg`, `BdmaFilterProg`, static errata-freedom (`bio_l5_programs_all_wellFormed`), and concrete witnesses (`bio_l5_programs_nonvacuous`). |
| [`Verify/Top/`](Verify/Top/) (`bio_verify.txt`) | `12` (`13,713`) | `39` | Top-level composition (`TopSummary.lean`): Layer L4 security & datasheet properties lifted directly onto `11,849`-FF `qBioBdma` & closed-loop `stepBioBdmaClosedLoop` (`TopDatasheetLift`, `TopImemLoadLift` 9-cycle disabled-core IMEM load/readback, `TopIrqTrace` 18-cycle clocked from-reset `bio_bdma.sv:1067` bug witness, `TopImemNiProj`), multi-cycle streaming `qPicoRv32` execution with explicit wait-state stuttering for all four L5 suites including `Kraken.RISCV → BioMachine → qPicoRv32` and 2-core `EventSyncProg` (`TopCoreGpioBridge`, `TopCoreEventBridge`, `TopCoreProgramBridge`), and L2/L6 silicon step-equivalence transfer (`TopSiliconTransfer`, 11-property `BioSiliconAllTopProps`). |
| Shared `Examples/Cec/Netlist/` (`bio_netlist.txt`) | *(shared)* | `49` (`29 + 20`) | Chip-agnostic Tier-0 ARiSCA multiplier cut-substitution bridge (`MulCutAigBridge`) and multi-cut silicon-miter composition theorems (`SiliconMiterBridge`, `ZeroGapGeneric`) shared by Baochip-1x and BIO. |
| [`tier1/Bao1xBioNetlist/`](../../../../../../tier1/Bao1xBioNetlist/README.md) | `16` (`10,641`) | — (Tier-1) | `BioNetlistLocate`, `BioElab`, `bio_census`, `bio_cell_audit`, `BioModuleCec`, `bio_live_leaf_cec` (Batch 1: `17` modules = `3,613` FF), `bio_live_batch2_cec` (Batch 2: `133` modules = `5,826` FF; combined `150` modules = `9,439` FF), `BioLivePioDividerThm` (with `sha256HashProc`), `BioMulAriscaTest`, `BioMulAriscaLive` (`5/5` cores `rc = 20` + mutant, `69.7 s`), `BioWholeBlockProbe`, `BioLiveWholeBlockCec` (`47/47`, `20.8 s`, `926 MiB` RSS), opt-in `BioLiveWholeBlock` (`47/47` unconditional, `<= std3` + `111` pinned `_native_obs` across `8` x86-64 images, `282.5 s` across Phases 1–4), and `4` CI-safe tests. |

Exact Tier-0 headline breakdown across all `3` `scripts/headlines.d/bio_*.txt` manifests (`1,004`
total):
- `bio_arch.txt` (`565`): S2 leaves (`51`), PicoRV32 regs/mul (`106`), PicoRV32 core (`69`),
  APB SFR (`70`), AXI-Lite crossbar (`101`), AXI-Lite CDC/filter (`54`), S8 glue (`74`),
  top-level `qBioBdma` (`40`)
- `bio_verify.txt` (`294`): BioISA spec (`67`), L3 core refinement (`113`), L4 datasheet (`48`),
  L5 firmware programs (`27`), top-level composition (`39`)
- `bio_netlist.txt` (`145`): S0 pins (`2`), S1 cell audit (`25`), Batch-1 alignment (`11`),
  Batch-2 alignment (`13`), whole-block align/W2AG (`18`), zero-gap core/transfer (`27`),
  plus shared chip-agnostic `MulCutAigBridge` (`29`) and `ZeroGapGeneric` (`20`)

---

## 3. Verification Layers (L0–L6) and Current Status

| Layer | Target Statement | Current Status on `lqbewip` | Trust Boundary |
| :--- | :--- | :--- | :--- |
| **L0 Artifacts** | SHA-256 pins for public external netlist and 4 companions; RTL provenance; external fetch script | **Merged** (`BioArtifacts`, `fetch_bio_netlist.sh`, `BioNetlistLocate`, plus x86-64 `sha256HashProc` in Tier-1 theorem targets) | Pure-Lean SHA-256 in `BioNetlistLocate` (`IO`), verified x86-64 `sha256HashProc` (`_native_obs`), and pinned constants (`<= std3`) |
| **L1 Quartz model** | `qBioBdma` / `qBioBdmaSiliconWrap` well-formed with exact `11,849`-FF state partition and closed-loop `4 × bioram1kx32` | **Merged** (`Bio/Arch/*`, `565` headlines) | Lean 4 kernel (`<= std3`) |
| **L2 Netlist ≡ Quartz** | Lockstep step equivalence (`StatesRelated` + `projBioOut`) between `qBioBdmaSiliconWrap` (`11,849` FF) and elaborated `bio-labeled-redacted.v` under `BioFunctionalPins` and explicit cuts | **Verified in opt-in live builds:** Level-(a) companion cell audit (`130` cell types), Batch 1 + Batch 2 leaf CEC (`150` modules = `9,439` FF via QBE-IR `IO`), standalone 4× `33×33→64` multiplier closure (`BioMulAriscaLive`, `69.7 s`), Tier-0 `BioWholeBlockShards`/`BioZeroGapCore`/`BioZeroGapTransfer` (`<= std3`), and opt-in `47/47`-shard `bio_live_whole_block_cec` (`20.8 s`, `926 MiB` RSS) & `BioLiveWholeBlock` (`13,146/13,146` outputs + `135` tie-offs + mutant, `<= std3` + `111` pinned `_native_obs`, `8` x86-64 images) | `BioCellAudit` / `BioWholeBlockShards` / `BioZeroGapCore` (`<= std3`); `BioLiveWholeBlock` (`<= std3` + `111` `_native_obs` across `8` x86-64 images). **`VSP1` checks byte-span partitioning and `ELAG` consistency, not Verilog cell semantics; `BioElab` (`D-MB-CDN`, `tieUndrivenBioModOutputs`, CTS aliasing) and `BioCells` remain in the TCB.** |
| **L3 Quartz ⊑ ISA** | Multi-cycle refinement with explicit wait-state stuttering (`qPicoRv32` ⊑ `BioMachine`) | **Single-core merged; 4-core not proved:** Single-core `qPicoRv32` (`1,202` FF) ⊑ `stepCore` with streaming bus waits, `StreamStepContract`, and `CoreSliceBridge` (`routeAddr_agrees_evalFilter`, `cpuStateLdmem` wait cycles, `kraken_eventually_refines_qPicoRv32_stream`) **merged** (`113` headlines); **4-core `qBioBdma` ⊑ `BioSystem` refinement is not proved** | Lean 4 kernel (`<= std3`) under `CoreRefinesRel.StepPrecond` / `StepPrecondStream` |
| **L4 Datasheet** | Host SFR map, FIFO/event/IRQ/quantum/GPIO, BDMA filter isolation, IMEM security | **Merged on `qBioBdma` & `stepBioBdmaClosedLoop` (`48` subsystem + `39` top-level headlines):** all `11` properties (`BioSiliconAllTopProps`, incl. `TopImemLoadLift` 9-cycle IMEM load/readback) lifted onto `qBioBdma` / `stepBioBdmaClosedLoop` and transferred across `BioZeroGapCert` via `BioZeroGapTransfer` (`<= std3`); instantiated live in opt-in `BioLiveWholeBlock` (`Live.bio_silicon_inherits_all_top_props`, `<= std3` + `111` `_native_obs`) | Lean 4 kernel (`<= std3`) for Tier-0 transfer; `<= std3` + `111` `_native_obs` in opt-in `BioLiveWholeBlock` |
| **L5 Firmware programs** | Symbolic BIO programs produce specified pin, FIFO, event, and BDMA behavior | **Single-core/2-core harness merged; 4-core `qBioBdma` not proved:** All `4` symbolic suites proved on `BioMachine` (`27` headlines) and composed down to streaming `1,202`-FF `qPicoRv32` inside `stepPicoCore` (including `Kraken.RISCV → BioMachine → qPicoRv32` and 2-core `EventSyncProg` in `TopCoreEventBridge`, with existential cycle counts `∃ K`); coupling `stepPicoCore` to the 4 cores inside `11,849`-FF `qBioBdma` is not proved | Lean 4 kernel (`<= std3`) |
| **L6 Live ground theorem** | Closed ground theorem over SHA-256-pinned `bio-labeled-redacted.v` bytes | **Verified in opt-in Tier-1 (`BioLiveWholeBlock`):** unconditional `47/47`-shard `Live.bio_silicon_verified` + `Live.bio_silicon_inherits_all_top_props` (`BioSiliconAllTopProps`, `0` `hMulCut`, `sramtrm[2:0]` free, `0` `Classical.choose` in theorem types) via `8` verified x86-64 images (`imgs=8, flat=0`, `282.5 s` across Phases 1–4); does not include 4-core `qBioBdma ⊑ BioSystem` ISA refinement | `<= std3` + `111` `_native_obs` (`8` x86-64 images) + Lean netlist elaborator (`BioElab`/`BioCells`) TCB |

---

## 4. Upstream RTL Provenance

### Repositories and Commits

| Repository | Ref | Commit | Relation |
| :--- | :--- | :--- | :--- |
| `github.com/baochip/baochip-1x` | `tapeout-a1` (branch & tag) | `86d5293ff4ba82b0900229eb323904eba8140b12` (`86d5293`) | Canonical silicon RTL (`rtl/modules/bio_bdma/{rtl,lib}/` and shared `rtl/modules/...`, `rtl/ips/axi-master/`, `rtl/asic_top/`, `verilate/sim_support/`) |
| `github.com/baochip/baochip-1x` | `main` | `750f0e844bfd0a1bb238aa40c99ee1949e3f7ed5` (`750f0e8`) | Zero diff vs `86d5293` across all BIO RTL and support files |
| `github.com/baochip/baochip-1x` | `tapeout-a0` | `c7cfe8d1d2f513fe0da0019197249431abc21378` (`c7cfe8d`) | Earlier revision; differs by `` `define USE_OSS_BRIDGE `` (absent in A1) and RAM BIST placeholders |
| `github.com/baochip/bio-sim` | `netlist` | `32150da23303706d1ef943f08e6ef62a278ff9c2` (`32150da`) | Public Apache-2.0 BIO gate-level netlist (`rtl/bio-labeled-redacted.v`) and 4 companion files (`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`, `bio_bdma_netlist_wrapper.v`) |
| `github.com/baochip/bio-sim` | `main` | `7e9c9615e1c900c7ddae1c4645a87078b217abc3` (`7e9c961`) | Public simulation harness, `rtl/` mirror, and `sw/` example BIO programs |

### Public RTL Files Used by the Silicon `bio_bdma` Build

Measured against the external reference RTL directory (`bio-sim/rtl/`, identical to
`github.com/baochip/bio-sim` @ `7e9c961` for all public files) and cross-checked against
`github.com/baochip/baochip-1x` @ `86d5293` / `750f0e8`:

| File (`bio-sim/rtl/...`) | Bytes | Git blob (SHA-1) | SHA-256 | `baochip-1x` path (`86d5293`) | Header licence |
| :--- | ---: | :--- | :--- | :--- | :--- |
| `bio_bdma.sv` | `102,299` | `a41403025fbd35cefc06441c615eb6553b93a144` | `40c0e91f5d55050c6f029da52b155959560bb1b4268b9bd7f7a63bb85b8d2ecd` | `rtl/modules/bio_bdma/rtl/bio_bdma.sv` | CERN-OHL-W-2.0 |
| `picorv32.v` | `98,373` | `ed7740e4dbc2efe4e0ecc94dfa35afdf450c26cd` | `e6429e05c7e4e0914d6c577d38c67cdc04b393f5bc6fddb535ab651234f80b6a` | `rtl/modules/bio_bdma/rtl/picorv32.v` | CERN-OHL-W-2.0 + ISC |
| `pio_divider.v` | `1,847` | `17233e93a3735141c359b9f4ee274feacab4f845` | `bb288cf6722db89f686318d0cfc73e88bc1eeb8931d73b04f9826931cfcd1dc3` | `rtl/modules/bio_bdma/rtl/pio_divider.v` | BSD-2-Clause |
| `regfifo.v` | `5,694` | `bf490dafca8c43bec3764288d5644688cb727fdd` | `3bf2945abf30fdc51d943827ad47f438fbf3dbfe1f0905d8c817cf3bda883a4d` | `rtl/modules/bio_bdma/rtl/regfifo.v` | CERN-OHL-W-2.0 |
| `ram_1rw_s.sv` | `8,617` | `3e03c660323cc692b04cba10d1f1418d890e6aec` | `683121f78742d4777babd44a2f2ef5418bdaef4e0e29eb379e513cf774b56ba9` | `rtl/modules/bio_bdma/rtl/ram_1rw_s.sv` | CERN-OHL-W-2.0 |
| `lib/template.sv` | `3,736` | `887ddf09b82faa499323b6e77eb2c9978cbd9609` | `1f19fd8d2ac098d7ced4166f166693d06d974ad01dbac0fa0869be1633ecab02` | `rtl/modules/common/rtl/template.sv` | CERN-OHL-W-2.0 |
| `lib/apb_sfr.sv` | `13,590` | `d67054f2178a30960613ce6d98bea6101cc05664` | `bad4330c3d0f62c2f35b7d829e8d350b5fe7fb9cff2902c900fa26542299fd56` | `rtl/modules/amba/rtl/apb_sfr.sv` | CERN-OHL-W-2.0 |
| `lib/amba_interface_def.sv` | `10,210` | `bce8e6a789da94747153350bcf2d4843e52d9033` | `b90b771d1cf35d8949987f6d7cca3aea12d052ce988547fe2c24bfffd5119c8b` | `rtl/modules/common/rtl/amba_interface_def.sv` | CERN-OHL-W-2.0 |
| `lib/io_interface_def.sv` | `5,675` | `b8004dba1184cea6c2a49c0a791b487ee4fef3d6` | `209c5946aa40fbe33db5ca93256ca499898fbb42e63fa3f1d37bc05f60b07fbb` | `rtl/modules/common/rtl/io_interface_def.sv` | CERN-OHL-W-2.0 |
| `lib/daric_cfg_pkg.sv` | `6,230` | `49b37b5916659538551609f1717fd6154b572d48` | `2006f1f31220388473ad1a2a906a1ae010217282068eed9e646f9ad3c973016e` | `rtl/asic_top/rtl/daric_cfg_pkg.sv` | CERN-OHL-W-2.0 |
| `lib/gnrl_sramc_pkg.sv` | `1,473` | `544044949a0e95cd005652f832e8491b10228203` | `bff55ed25e47eac7c4c0051e123bc66c5eb8f4a348bc5bf10c163ccbb56b2205` | `rtl/modules/common/rtl/gnrl_sramc_pkg.sv` | CERN-OHL-W-2.0 |
| `lib/axi_pkg.sv` | `20,128` | `68a6a7bdb1960f37c02e0448b77ce8d41b3b1331` | `41e9f24fb82b07d8a7151e0ffe8c651f0f50664e510be1900413ea4f84b6d624` | `rtl/ips/axi-master/src/axi_pkg.sv` | SHL-0.51 |
| `lib/icg.v` | `4,716` | `8653d66c9ce7c13b49ad889e8e0b952a71516635` | `0b5b99c34f691969ae12fff4ea3c59d7fc0b965fa98fc83067eb35a64e7686a1` | `rtl/modules/model/rtl/icg.v` | CERN-OHL-W-2.0 |
| `lib/bioram1kx32.v` | `1,200` | `fc0e9fa8053d8ae70c47c6ab1fb86bb24f268115` | `6e23dd8cd92181e630e653454a41305e41bb239590a0cc58483d698673380a65` | `verilate/sim_support/bioram1kx32.v` | *(no header; repo licence)* |
| `lib/axil_register_rd.v` | `14,818` | `90c1a6e893f99b2802f281878f5314d827234ebe` | `4edee7db599c7c7c365a152d108d810d18f6b4cbd238f8304e423c07e595a204` | `rtl/modules/bio_bdma/lib/axil_register_rd.v` | MIT |
| `lib/axil_register_wr.v` | `17,269` | `8693c4d1ec580c8c079862b9322d139de6224e2c` | `612c739fe14394bbd8b9a65bf79de55f8a41f489e72e1c647d5a9366c42ee3bf` | `rtl/modules/bio_bdma/lib/axil_register_wr.v` | MIT |
| `lib/axil_crossbar.v` | `9,969` | `cf9fb50621d40f9398afd89e180e39354bbd57b4` | `0ce9a164ced33d498b4cd832461f5453416b3165d808e16cc7f1e75f62a1bb51` | `rtl/modules/bio_bdma/lib/axil_crossbar.v` | MIT |
| `lib/axil_crossbar_addr.v` | `12,249` | `868e59c2146711b800a5dd932e3a8d289a16d978` | `3509f91015ebc17ed83ca6bb860850d9c9958987a7dcf5de3242ea9f627b483c` | `rtl/modules/bio_bdma/lib/axil_crossbar_addr.v` | MIT |
| `lib/axil_crossbar_rd.v` | `17,430` | `397663dfc1c086743f0dfd0b1329250df5cbd70f` | `cf443ed16f1a4907d520a70f8f9c93f06c3435493024d2f36985b867c2bb5c00` | `rtl/modules/bio_bdma/lib/axil_crossbar_rd.v` | MIT |
| `lib/axil_crossbar_wr.v` | `22,157` | `f66b3066474c610348fad78410358d9561bb3860` | `b071c139f0f2d92793f2e4ab523a1d30ee2ec8b4447482d02411613a7a1c2896` | `rtl/modules/bio_bdma/lib/axil_crossbar_wr.v` | MIT |
| `lib/axil_cdc.v` | `6,387` | `a79a9706f097a68e9b43ac51c3135b9d772b40f2` | `9e1310fdc3c5bc1b28db697340799a43588e59c8aa8027ee4793f538c267651d` | `rtl/modules/bio_bdma/lib/axil_cdc.v` | MIT |
| `lib/axil_cdc_rd.v` | `8,290` | `5e30c6ad99958a05d36c08b8132fd809532c1852` | `822a7e7a428905b5441513ad3027cb967cf70fa1aa9f71480cd80c75e7efc772` | `rtl/modules/bio_bdma/lib/axil_cdc_rd.v` | MIT |
| `lib/axil_cdc_wr.v` | `9,459` | `9842adc23c3f579aa2a1de111839f9e6caba0c4c` | `21467c5250706fb2a475a7fe369b174859f4dc51ba65f77c5e9e50041efedae5` | `rtl/modules/bio_bdma/lib/axil_cdc_wr.v` | MIT |
| `lib/arbiter.v` | `5,151` | `bbcc809754f6e1091dfd41df8a5b9712c694e186` | `86c2281053a3fd1f5063da83a03e71f13e397725aa3fa2754350eb24593a295a` | `rtl/modules/vexriscv/lib/arbiter.v` *(see note)* | MIT |
| `lib/priority_encoder.v` | `3,288` | `1dee8ec9f08325c68804b27541bfd03eb5344144` | `9bff5e7adadf4fd4d6a0ac93e82b615473cb3e43b85ce230050864b1a41bc9be` | `rtl/modules/vexriscv/lib/priority_encoder.v` *(see note)* | MIT |
| `lib/cdc_blinded.v` | `3,656` | `e4ead81b1398e2df6c1bf33bef2369fdc1e5b071` | `0a94526951d44d460d1338f6de53b06420df17b6bdd1093f39f1a1460784cc2f` | `verilate/sim_support/cdc_blinded.v` *(see note)* | CERN-OHL-W-2.0 *(in `bio_bdma/lib/`)* |
| `lib/cdc_level_to_pulse.sv` | `527` | `4f8bf589692c77cfb3ca320d571d11ccaf12d304` | `2c702307d94625c1cfe30b395c2a6bd19987f0831e51f61a2d198dee0bf473f4` | `verilate/sim_support/cdc_level_to_pulse.sv` *(see note)* | CERN-OHL-W-2.0 *(in `bio_bdma/lib/`)* |

**Cross-check notes against `baochip-1x` @ `86d5293`:**
- All files in `rtl/modules/bio_bdma/rtl/` (`bio_bdma.sv`, `picorv32.v`, `pio_divider.v`,
  `regfifo.v`, `ram_1rw_s.sv`) and all `lib/axil_*.v` files are byte-identical between
  `bio-sim/rtl/` and `baochip-1x` @ `86d5293` / `750f0e8`.
- Four support files (`cdc_blinded.v`, `cdc_level_to_pulse.sv`, `arbiter.v`, `priority_encoder.v`)
  differ from `baochip-1x:rtl/modules/...` only by a 15-line CrossBar header comment (and CRLF line
  endings on the two CDC files).
- Public files in `bio-sim/rtl/` that are not instantiated in silicon `bio_bdma` (`bio_bdma_wrapper.sv`,
  `bio.sv`, `bio_wrapper.sv`, `axi2ahb/*.v`, unused `lib/` helpers) are excluded from the silicon
  model.

---

## 5. Licences

Actual per-file headers across the upstream BIO sources:
- **CERN-OHL-W-2.0** (CrossBar, Inc., and `baochip-1x/LICENSE`): `bio_bdma.sv`, `regfifo.v`,
  `ram_1rw_s.sv`, `lib/template.sv`, `lib/apb_sfr.sv`, `lib/amba_interface_def.sv`,
  `lib/io_interface_def.sv`, `lib/daric_cfg_pkg.sv`, `lib/gnrl_sramc_pkg.sv`, `lib/icg.v`, and
  `baochip-1x:rtl/modules/bio_bdma/lib/cdc_*.{v,sv}`.
- **CERN-OHL-W-2.0 + ISC**: `picorv32.v` (CrossBar CERN-OHL-W-2.0 + Claire Xenia Wolf 2015 ISC).
- **BSD-2-Clause**: `pio_divider.v` (and `bio_bdma_wrapper.sv`).
- **MIT**: `lib/axil_*.v`, `lib/arbiter.v`, `lib/priority_encoder.v` (Alex Forencich, 2014–2021).
- **SHL-0.51**: `lib/axi_pkg.sv`.
- **Apache-2.0**: `github.com/baochip/bio-sim` harness, scripts, and software examples
  (`bio-sim/LICENSE`). `lib/bioram1kx32.v` carries no per-file header.

The Quartz models in `Bio/Arch/` are hand-written Lean 4 translations of that upstream RTL,
following the convention of `../Arch/`.

---

## 6. What Is Proved vs. Not Proved

### Implemented and Verified (`1,004` Tier-0 `<= std3` headlines across `3` manifests + Tier-1 targets)
- **L0 / S0:** Public external artifact pins (`BioArtifacts`), external fetch script
  (`Netlist/fetch_bio_netlist.sh`), fail-closed `BioNetlistLocate`, and verified x86-64
  `sha256HashProc` attestation in Tier-1 theorem targets.
- **L1 / S1 + S2–S8 + W2-A:** `130`-cell `BioCells`, kernel `BioCellAudit` (`25` theorems),
  live Level-(a) companion comparison (`bio_cell_audit`), and `11,849`-FF modular `qBioBdma` /
  `qBioBdmaSiliconWrap` + closed-loop `stepBioBdmaClosedLoopOf` (`4 × bioram1kx32` + explicit
  `CM7AAB_DW_640` cut).
- **L2 Per-Module CEC (Batch 1 + Batch 2, `150` modules = `9,439 / 11,849` unique FFs in `IO`):**
  - Batch 1 (`BioAlign` + `BioModuleCec` + `bio_live_leaf_cec`): `17` leaf modules (`3,613` FF:
    `4× pio_divider`, `cdc_blinded`, `4× regfifo`, `4× Ram_1rw_s`, `4× picorv32_regs_bio`) plus
    `1` negative-control mutant (`rc = 10`) via verified QBE-IR `cecInterpRealization`.
  - Batch 2 (`BioAlignBatch2` + `bio_live_batch2_cec`): `133` modules (`5,826` unique FFs: `31` S8
    primitives, `8` S6b AXI-Lite host filters/CDCs, `16` S6a AXI-Lite core adapter/crossbar/regs
    with ECO 13 negative control, `74` S5 `apb_sfr2_*` instances, `4` S4 `picorv32` core shells)
    via QBE-IR `cecPlanLinkedMod`.
  - `BioLivePioDividerThm`: attests `bio-labeled-redacted.v` (`10,399,630` B) in-process via x86-64
    `NativeHmacHkdf.sha256HashProc` (`Live.bioNetlist_sha256_verified`, `1` `_native_obs`) and
    declares `<= std3` conditional `_of_cecPost` theorems for `cdc_blinded` and `pio_divider0`
    (verified live in `Bao1xBioLiveLeafThm`).
- **L2 Multiplier Closure & Whole-Block Composition (`47/47` shards):**
  - Standalone multiplier closure (`BioMulAriscaTest` CI-safe 4×4 smoke passing `256/256` signed
    inputs + opt-in `BioMulAriscaLive`): verifies all four `33×33→64` silicon cones against Quartz
    `qPicoFastMul` via verified x86-64 `NativeAriscaCheck.ariscaReal` + `sha256HashProc` (`5/5`
    cores `rc = 20` + 1-bit mutant `rc = 0 != 20`, `imgs=2, flat=0`, `69.7 s`, `<= std3` +
    `_native_obs`).
  - Tier-0 whole-block infrastructure (`BioWholeBlockAlign`, `BioWholeBlockShards` `59`-fn `W2AG`
    package, `BioZeroGapCore` + `BioZeroGapTransfer` `27/27` and `MulCutAigBridge` `29/29`
    headlines in `bio_netlist.txt` checked `--strict-std3`, `<= std3`).
  - Opt-in Tier-1 whole-block drivers: `bio_whole_block_probe` (`IO`), `bio_live_whole_block_cec`
    (`47/47` shards = `13,146` outputs + `135/135` bridge tie-offs `rc = 20` + `47/47` ShardCover
    `rc = 1` + mutant `mut_po_irq0` `rc = 10` in `20.8 s`, `926 MiB` peak RSS), and
    `BioLiveWholeBlock` (kernel `Live.bijective_rmap_11849` `<= std3`, unconditional `47/47`-shard
    `Live.bio_silicon_verified`, `Live.bio_silicon_inherits_all_top_props`, and
    `Live.bio_silicon_inherits_top_props` `<= std3` + `111` pinned `_native_obs` across `8` x86-64
    images [`imgs=8, flat=0`], plus `1`-`_native_obs` theorems for SHA-256, `ELAG`, `135` bridge
    tie-offs, and `mut_po_irq0`; `282.5 s` across Phases 1–4, Phase 5 unlogged).
- **L3 single-core (`Verify/CoreRefines/`, `113` headlines):** Multi-cycle refinement with explicit
  wait-state stuttering `qPicoRv32` (`1,202` FF) ⊑ `BioIsa.Step.stepCore` across all `12`
  instruction classes, 32-bit and 16-bit RV32C decoding, `StreamStepContract`, reset establishment,
  inductive traces, and `CoreSliceBridge` (`routeAddr_agrees_evalFilter`, `coreSlice_imem_refines_*`
  with 1-cycle `cpuStateLdmem` waits via `PicoStateEqModLdmemRegOut`, and streaming
  `kraken_eventually_refines_qPicoRv32_stream` + non-vacuity witness with `BioWordDisjointFromDmem`).
- **L4 subsystem & top-level datasheet (`Verify/Datasheet/` `48` + `Verify/Top/` `39` headlines):**
  BDMA address-filter isolation (`BdmaIsolation`, `BdmaCoupledDischarge`), crossbar window
  isolation and `DECERR`, host/core IMEM exclusion and load/readback (`ImemSecurity`,
  `TopImemLoadLift` 9-cycle closed-loop load/readback), host SFR / FIFO / event / IRQ / quantum /
  GPIO composition (`SubsystemDatasheet`), `TopDatasheetLift`, `TopIrqTrace` (18-cycle clocked
  from-reset `bio_bdma.sv:1067` bug witness), `TopImemNiProj`, and `TopSiliconTransfer`
  (11-property `BioSiliconAllTopProps`, `bioSilicon_transfer_hyperproperty`, reflexive active-clock
  satisfiability witness).
- **L5 symbolic programs (`Verify/Programs/` `27` headlines + `Verify/Top/TopCore*Bridge`):**
  `GpioPulseProg`, `FifoPipelineProg`, `EventSyncProg`, and `BdmaFilterProg` on `BioMachine` and
  composed onto streaming `1,202`-FF `qPicoRv32` inside `stepPicoCore` (including `Kraken.RISCV →
  BioMachine → qPicoRv32` and 2-core `EventSyncProg` handshake via `TopCoreEventBridge`, with
  existential cycle counts `∃ K`).

### Not Proved / Outside Current Scope
- **Four-core top-level ISA refinement (`qBioBdma` ⊑ `BioSystem`):** Layer L3 and the L5 hardware
  bridges run `qPicoRv32` inside the single-core `CoreRefinesRel.stepPicoCore` harness (and two
  instances connected via `coreBoundaryRel_frame_imem` for `EventSyncProg`). Coupling `stepPicoCore`
  to the four cores embedded in `11,849`-FF `qBioBdma` (and proving four-core `qBioBdma ⊑ BioSystem`
  refinement) is **not proved**.
- **Verilog-to-`ELAG` semantic parsing (`VSP1` TCB boundary):** `VSP1` (`ByteSpanNetlistSat`) checks
  contiguous byte-span partitioning of SHA-256-pinned `bio-labeled-redacted.v` and `ELAG`
  structural consistency; it does not parse Verilog cell semantics, so `BioElab` and `BioCells`
  remain in the TCB.
- **`BioLivePioDividerThm` conditional leaf theorems:** `BioLivePioDividerThm` imports
  `Tier1.Host.None`, so `cdcBlinded_bv_traceEquiv_of_cecPost` and
  `pioDivider0_bv_traceEquiv_of_cecPost` remain conditional on a `cecPost` hypothesis (whole-block
  unconditional coverage lives in `BioLiveWholeBlock`).
- **Redacted bridge internals, SRAM arrays, and physical effects:** `CM7AAB_DW_640` is an unmodeled
  redacted blackbox cut; `4 × bioram1kx32` are behavioral synchronous RAM cuts; analog timing,
  setup/hold, CDC metastability, power/EM side channels, and fault injection are not modeled.

---

## 7. Confirmed Silicon Errata, Cuts, and Assumptions

### Confirmed RTL / Silicon Errata (cataloged in [`Verify/BioIsa/ERRATA.md`](Verify/BioIsa/ERRATA.md))
The Quartz models and `BioMachine` model the fabricated behavior (and document/witness these
discrepancies rather than assuming idealized hardware):
1. **`bio_bdma.sv:1067` (`irq_agg_q[0]` truncation):** `irq[i] <= irq_agg[i] & ~irq_agg_q;` omits
   `[i]`, so edge-triggered `irq[1..3]` gate against `~irq_agg_q[0]` (`irq_agg_q[3:1]` pruned in
   silicon; witnessed in `SubsystemDatasheet.lean`).
2. **`bio_bdma.sv:1478` (`peri_filter.disable_filter` miswire, E11):** `peri_filter` connects to
   `disable_filter_mem` (`SFR_CONFIG[7]`), leaving `SFR_CONFIG[6]` (`DISABLE_FILTER_PERI`)
   disconnected (`BioBdmaQuirkProps.lean` proves `sfr_config[6]` has zero observable effect on
   `qBioBdma`).
3. **`pio_divider0..3` RTL-vs-silicon mismatch (E14):** Public `pio_divider.v` has `51` FFs
   (registered `div_int_r`/`div_frac_r`/`penable`), whereas fabricated silicon `pio_divider0..3`
   has `26` FFs (`div_counter[23:0]`, `pen`, `old_pen`) with unregistered inputs and combinational
   `penable` (matched by `Bio/Arch/PioDivider.lean` and verified by Batch 1 leaf CEC).
4. **`axil_register_rd` ECO 13 (`lib/axil_register_rd.v:312-338`, E12):** Read-channel backpressure
   (`m_axil_rready = 1`, `s_axil_rvalid = 1`, `s_axil_rready = 0`) zeroes `s_axil_rdata_reg` and
   overwrites `s_axil_rvalid_reg` (avoided while the owning core remains enabled during single-
   outstanding `picorv32_axi_adapter` reads; formalized in `BdmaCrossbarNoEco13.lean`).
5. **`axil_crossbar_{rd,wr}` pipelined `DECERR`/`wready` errata (E12):** Missing `!{r,b}_decerr`
   and `w_select_valid_reg` gating under pipelined mapped+unmapped transactions; unreachable under
   single-outstanding `picorv32_axi_adapter` traffic (`Crossbar{Rd,Wr}Conservation.lean`).
6. **`axil_filter` gutter redirection & unmatchable top page `0xFFFFF` (E11):** Out-of-whitelist
   transactions redirect to `mem_gutter` / `peri_gutter` without `DECERR`/`SLVERR`; strict `<` on
   20-bit upper bounds makes page `0xFFFFF` unmatchable while filtering is enabled.
7. **`picorv32` / `picorv32_regs_bio` errata (E1–E10, E13):** Phantom `rs1` on `LUI`/`AUIPC`/`JAL`,
   ungated `quanta_rd` on `raddr1/2 == 20` (including 16-bit compressed shifts), `raddr2` clobbering
   `regfifo_rd` when `rs2 == rs1 ∈ 16..19` and `ren2 == 0`, `FENCE` read-port side effects and
   `FENCE.I` trapping, 4-cycle `MUL*` and 17-cycle illegal-instruction `ren1`/`ren2` drain windows,
   `CATCH_MISALIGN = 0`, 9-word FIFO depth and `RESTART[k]` clearing FIFO `k`, silent drop of
   lower-priority contested FIFO writes and concurrent 24-bit `event_set`/`event_clr` writes,
   `scc_ff` hold-on-tie on simultaneous set/clear, and `STACKADDR = 0x0000_0FFF` reset.
8. **`SFR_CTRL.restart[j]` / `reset_n` vs. ICG clock-gated `core_clk[j]` (E15):** `picorv32` and
   `picorv32_pcpi_fast_mul` flops reset synchronously on `posedge core_clk[j]` (only `gpio_mask`
   and `event_mask` use async `negedge reset_n`), while `ICG.EN = ~stall[j]` is not overridden by
   `a_restart[j]` or `~reset_n`. Consequently, `reset_n = 0` alone or restarting a disabled,
   `x20`-stalled, or FIFO-stalled core leaves `picorv32` synchronous state unchanged.
9. **Non-`ECALL`/`EBREAK` illegal instructions with phantom `x16..x20`/`x30` operands (E16):**
   Non-`ECALL`/`EBREAK` illegal instructions hold `ren1 = ren2 = 1` across the 16-cycle
   `pcpi_timeout` window, draining up to 9 FIFO words or permanently deadlocking (`trap = 0`) if
   raw bits `[19:15]` or `[24:20]` hit an empty FIFO, `x20`, or `x30` (`CoreRefinesRel.StepPrecond`
   scopes illegal encodings to `DeviceSafeIllegal`).

### Explicit Cuts, Trust Boundaries, and Modeling Assumptions
1. **`VSP1` and netlist-elaborator TCB:** `VSP1` (`VerilogSpanNative.ByteSpanNetlistSat`) checks
   contiguous byte-span partitioning of SHA-256-pinned `bio-labeled-redacted.v` and `ELAG`
   structural/dead-net self-consistency; it does **not** parse Verilog cell semantics or prove that
   the extracted `ElabNetlist` matches the Verilog gate semantics of the raw bytes. Therefore,
   `BioElab` (`Parser`, `Hier`, `ClockTrace`, `Elab`, `D-MB-CDN` async-clear override on `3,348`
   multi-bit FFs, `tieUndrivenBioModOutputs`, CTS clock aliasing, `emitElabAigWitness`) and
   `BioCells` remain in the TCB alongside Lean's kernel and `_native_obs` for the `8` verified
   x86-64 images.
2. **`CM7AAB_DW_640` bridge:** Redacted third-party AXI→AHB bridge is an empty black box in the
   external netlist; its `108` ports (`310` input bits, `221` output bits) are explicit cut
   pseudo-POs/PIs in `qBioBdma` and `BioElab` (`144` dynamic cut POs inside `BioBdmaOut`, `135`
   constant tie-off cut POs checked standalone outside `BioZeroGapCert`, `31` allowlisted
   clock/scan/CTS cut inputs).
3. **Four `bioram1kx32` macros:** Modeled as synchronous `1024×32` RAMs composed closed-loop in
   `BioBdmaClosedLoop.lean` (internal SRAM arrays are not modeled at transistor/gate level).
4. **DFT/BIST ties:** `BioFunctionalPins` constrains `test_se = cmatpg = cmbist = 0` (`sramtrm[2:0]`
   is left unconstrained because it has `0` internal connections in both RTL and silicon); `385`
   additional non-Quartz DFT/BIST inputs (`ScanCompression_mode_in`, `Internal_scan_in`, `77`
   `test_si*`, `306` `rbif_bioram1kx32_*` BIST pins) are held `0` by the elaboration harness and
   `encodePhysPiOfEmap`, and `67` scan-outs (`test_so*`) are excluded from functional POs.
5. **Clocks:** `aclk↑`, `pclk↑`, `hclk↑` (merging post-CTS `hclk` branches
   `clock_opt_cts_func1_{ZCTSNET_7,ctosc_gls_5}`), and `aclk↓` are independent boolean tick
   enables. Any clock-ratio requirement appears only as an explicit theorem hypothesis. Analog
   timing, setup/hold, CDC metastability, power/EM side channels, and fault injection are out of
   scope.
6. **Single-core L3 preconditions (`CoreRefinesRel.StepPrecond` / `StepPrecondStream`):**
   `qPicoRv32_refines_stepCore*` assumes `bioRefinableInstr` (Tier-1 static errata exclusion),
   `NoQuantaRdAt` on the next PC, no self-modifying store overwriting the next fetched instruction
   word, and `DeviceSafeIllegal` on illegal/reserved encodings.

---

## 8. Quick Build and Audit Commands

```bash
# Audit all 1,004 Tier-0 BIO headlines across 3 manifests (<= std3, no external netlist required)
lake build audit_axioms
lake env .lake/build/bin/audit_axioms --strict-std3 <(printf 'GROUP bio\n'; cat scripts/headlines.d/bio_*.txt)

# Fetch the public external BIO netlist and companions (optional; only needed for opt-in live targets)
./LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/fetch_bio_netlist.sh /tmp/bao1x_bio_netlist

# Build and run CI-safe Tier-1 synthetic tests (no external netlist required)
(cd tier1 && lake build --wfail Bao1xBioNetlist bio_netlist_locate_test bio_elab_test bio_module_cec_test bio_mul_arisca_test)
(cd tier1 && env -u BAOCHIP_BIO_NETLIST_DIR .lake/build/bin/bio_netlist_locate_test)
(cd tier1 && .lake/build/bin/bio_elab_test)
(cd tier1 && .lake/build/bin/bio_module_cec_test)
(cd tier1 && .lake/build/bin/bio_mul_arisca_test)
```

For opt-in live commands using `BAOCHIP_BIO_NETLIST_DIR`, see [`Netlist/README.md`](Netlist/README.md)
and [`tier1/Bao1xBioNetlist/README.md`](../../../../../../tier1/Bao1xBioNetlist/README.md).
For the coupled 5-core `VexRiscv` + 4 BIO `PicoRV32` demo (zero-hypothesis continuous `22.3M+`-step
POR `v0.10.0` `boot0` at `pc = 0x6000_0000` with RFC 8032 Ed25519ph verification over conservative
`AmbaBus`, `11,849`-FF closed-loop IMEM loading, 4× `qPicoRv32` / `CoreSlice` execution, and
`OssBus/` two-clock / Path 1 across all `9/9` BIO ports and Path 2 APB bus refinement), see
[`../Verify/FiveCore/README.md`](../Verify/FiveCore/README.md).
