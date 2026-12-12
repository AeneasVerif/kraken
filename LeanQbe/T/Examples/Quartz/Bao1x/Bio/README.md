# Baochip-1x BIO (`bio_bdma`) Subsystem Verification

**Status: in progress.** Wave 1 workstreams **S0** (netlist placeholder, `BioArtifacts`, Tier-1
`BioNetlistLocate`, confidentiality guard `scripts/check_bio_netlist_placeholder.sh`), **S1**
(`BioCells` 130-cell library, `BioCellAudit`, Tier-1 `BioElab`/`BioCensus`/`BioCellLiveAudit`),
**S2** (`RegFifo`, `PioDivider`, `CdcBlinded`, `ImemRam`), **S3** (`PicoRegsBio`, `PicoFastMul`),
**S4** (`PicoRv32/*` 1,202-FF core), **S5** (`ApbSfr`, `SfrBank*`), **S6a** (core-side AXI-Lite
adapter, register slices, and 1×2 crossbar), **S6b** (`Axil/Cdc*`, `Axil/Filter`), **S7**
(`BioMachine` ISA specification on `Kraken.RISCV`), **S8** (`Prims` and the 8 `Glue/*` blocks),
and Wave 2 **W2-D** (Layer-L4 compositional datasheet & security theorems) have merged on
`andreser/experimental/lqbewip`. Remaining Wave 2–3 workstreams (top-level `qBioBdma` composition,
module/whole-block CEC, core-to-ISA refinement, end-to-end BIO programs, and live silicon
theorems) are in progress.

## 1. Subsystem overview

The **BIO** (Bao I/O) subsystem (`bio_bdma`) is a programmable real-time I/O and smart-DMA
coprocessor inside Baochip-1x (upstream overview: `baochip-1x/docs/src/ch02-00-bio-overview.md`).
It consists of:

- **Four PicoRV32-derived cores (`mach_0`..`mach_3`):** configured as RV32E + C + Zmmul (`x0`–`x15`
  architectural general-purpose registers, 33×33 fast multiplier `picorv32_pcpi_fast_mul`), each
  backed by a private `1024×32` (`4 KiB`) instruction RAM macro (`bioram1kx32` wrapped in
  `Ram_1rw_s` + `rbspmux`) and an ICG-gated per-core clock derived from `aclk`.
- **Register-mapped I/O bank (`x16`–`x31`)** on every core:
  - `x16`–`x19` (r/w, blocking): head/tail access to four shared 8-deep 32-bit hardware FIFOs
    (`regfifo`). Writes stall when full or losing fixed priority (host > core 0 > core 1 > core 2
    > core 3); reads stall when empty (simultaneous reads broadcast the head entry).
  - `x20` (-/w, blocking): halt-to-quantum until a pulse arrives from the core's fractional clock
    divider (`pio_divider`) or a host-selected external GPIO pin.
  - `x21`–`x26`: 32-bit masked GPIO access (`x26` mask; `x21` masked r/w; `x22` set-on-1; `x23`
    **clear-on-0** for single-instruction bit-bang loops; `x24` set output direction; `x25` set
    input direction). In silicon (`bio_bdma.sv` / `Arch/Glue/GpioGlue.lean`), the per-bit
    self-strobed 4-way `priority_demux` stages collapse to a 4-core OR per channel (`set`/`clr`)
    feeding two 32-bit `scc_ff` aggregators (`gpio_aggregator`, `gpdir_aggregator`), where
    simultaneous `set[g] = 1` and `clr[g] = 1` in the same cycle **holds** `q[g]`.
  - `x27`–`x30`: shared 32-bit event register (`[31:24]` hard-wired to host-configured FIFO level
    triggers; `[23:0]` free-form set/clear flags via `x28`/`x29`; `x27` sensitivity mask; `x30`
    blocking read that stalls until `(x27 & events) != 0`).
  - `x31` (r/-): `[31:30]` core ID, `[29:0]` cycle counter (`aclk` ticks since reset).
- **Host APB SFR bank (`pclk` domain):** control, configuration, FIFO TX/RX/level/clear, event
  triggers/status, quantum dividers, GPIO sync-bypass and polarity inversion, IRQ masks/edge
  config, debug PC/trap readback, BDMA whitelist configuration, and four FIFO page-alias apertures
  (`apb_sfr2`, `apb_cr`, `apb_sr`, `apb_acr`, `apb_ac2r`, `apb_asr`), plus host instruction-memory
  loading and readback.
- **BDMA (DMA) path (`aclk` / `hclk` domains):** connects the four cores' load/store units through
  a fixed-priority arbiter (`picorv32_axi_adapter`, register slices `axil_register_{rd,wr}`,
  `arbiter`/`priority_encoder`), an address-filter whitelist (`axil_filter`, empty by default), a
  1×2 AXI-Lite crossbar (`axil_crossbar*`), two dual-clock CDC bridges (`axil_cdc*`), and an
  AXI→AHB bridge (`CM7AAB_DW_640`, third-party IP redacted to an empty black box in the netlist).

### Silicon configuration

The taped-out `bio_bdma` netlist was synthesized with:

- **Defined:** `REGISTER_RAM`, `PIPELINE_AXI_RD`, `ENABLE_MUL`.
- **Undefined:** `USE_OSS_BRIDGE`, `PIPELINE_AXI_WR`, `FPGA`, `SIM`.

Observed structural inventory of the external redacted gate-level netlist (`bio_netlist_redacted.v`,
never committed; see [`Netlist/README.md`](Netlist/README.md)): `968` hierarchical modules, `69,665`
leaf cell instances across `130` distinct cell types, `11,849` flip-flop bits (`1,202` per core,
including 2-bit and 4-bit multi-bit scan flops), `22` scan lock-up latches, `535` clock gates,
`4 × bioram1kx32` hard macros, and `579` top-level ports (`2,089` input bits / `896` output bits).

## 2. Upstream RTL provenance

### Repositories and commits

| Repository | Ref | Commit | Relation |
| :--- | :--- | :--- | :--- |
| `github.com/baochip/baochip-1x` | `tapeout-a1` (branch & tag) | `86d5293ff4ba82b0900229eb323904eba8140b12` (`86d5293`) | Canonical silicon RTL (`rtl/modules/bio_bdma/{rtl,lib}/` and shared `rtl/modules/...`, `rtl/ips/axi-master/`, `rtl/asic_top/`, `verilate/sim_support/`) |
| `github.com/baochip/baochip-1x` | `main` | `750f0e844bfd0a1bb238aa40c99ee1949e3f7ed5` (`750f0e8`) | Zero diff vs `86d5293` across all BIO RTL and support files |
| `github.com/baochip/baochip-1x` | `tapeout-a0` | `c7cfe8d1d2f513fe0da0019197249431abc21378` (`c7cfe8d`) | Earlier revision; differs by `` `define USE_OSS_BRIDGE `` (absent in A1) and RAM BIST placeholders |
| `github.com/baochip/bio-sim` | `main` | `7e9c9615e1c900c7ddae1c4645a87078b217abc3` (`7e9c961`) | Public simulation harness, `rtl/` mirror (without netlist or cell models), and `sw/` example BIO programs |

### Public RTL files used by the silicon `bio_bdma` build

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
| `lib/arbiter.v` | `5,151` | `bbcc809754f6e1091dfd41df8a5b9712c694e186` | `86c2281053a3fd1f5063da83a03e71f13e397725aa3fa2754350eb24593a295a` | `rtl/modules/vexriscv/lib/arbiter.v` *(see note below)* | MIT |
| `lib/priority_encoder.v` | `3,288` | `1dee8ec9f08325c68804b27541bfd03eb5344144` | `9bff5e7adadf4fd4d6a0ac93e82b615473cb3e43b85ce230050864b1a41bc9be` | `rtl/modules/vexriscv/lib/priority_encoder.v` *(see note below)* | MIT |
| `lib/cdc_blinded.v` | `3,656` | `e4ead81b1398e2df6c1bf33bef2369fdc1e5b071` | `0a94526951d44d460d1338f6de53b06420df17b6bdd1093f39f1a1460784cc2f` | `verilate/sim_support/cdc_blinded.v` *(see note below)* | CERN-OHL-W-2.0 *(in `bio_bdma/lib/`)* |
| `lib/cdc_level_to_pulse.sv` | `527` | `4f8bf589692c77cfb3ca320d571d11ccaf12d304` | `2c702307d94625c1cfe30b395c2a6bd19987f0831e51f61a2d198dee0bf473f4` | `verilate/sim_support/cdc_level_to_pulse.sv` *(see note below)* | CERN-OHL-W-2.0 *(in `bio_bdma/lib/`)* |

**Cross-check notes against `baochip-1x` @ `86d5293`:**

- All files in `rtl/modules/bio_bdma/rtl/` (`bio_bdma.sv`, `picorv32.v`, `pio_divider.v`,
  `regfifo.v`, `ram_1rw_s.sv`) and all `lib/axil_*.v` files are **byte-identical** between the
  external `bio-sim/rtl/` directory and `baochip-1x` @ `86d5293` (and `750f0e8`).
- Four support files in `bio-sim/rtl/lib/` are functionally identical to `baochip-1x`'s
  `rtl/modules/...` copies, differing only by a 15-line CrossBar header comment (and CRLF line
  endings on the two CDC files):
  - `baochip-1x:rtl/modules/bio_bdma/lib/cdc_blinded.v` (`4,278` B, blob
    `13dbf2bc4e4b94b649b626a4b2f795f69694656b`, SHA-256
    `21c5b190f6a43f851bb4f1de3a4ea816f7afa01bc47d9401f17c6a66f4385110`) adds the CrossBar
    CERN-OHL-W-2.0 header and LF endings; `bio-sim/rtl/lib/cdc_blinded.v` is byte-identical to
    `baochip-1x:verilate/sim_support/cdc_blinded.v`.
  - `baochip-1x:rtl/modules/bio_bdma/lib/cdc_level_to_pulse.sv` (`1,246` B, blob
    `9807ec1c57a2303846a0d2da24e496e5db472b71`, SHA-256
    `c2ce8e7d2beb3d27e7da3a19436cd842e79985f12109835bb998f81c97188ff6`) adds the CrossBar
    CERN-OHL-W-2.0 header and LF endings; `bio-sim/rtl/lib/cdc_level_to_pulse.sv` is byte-identical
    to `baochip-1x:verilate/sim_support/cdc_level_to_pulse.sv`.
  - `baochip-1x:rtl/modules/vexriscv/lib/arbiter.v` (blob
    `6d3b4faa915b34117e2cf234f162ccb775d1e679`) and
    `rtl/modules/vexriscv/lib/priority_encoder.v` (blob
    `0385d6614994e8d66f731ac1392fb74543afdfa6`) add a 15-line CrossBar MIT wrapper header above the
    same Alex Forencich MIT source present in `bio-sim/rtl/lib/`.
- Other public files present in `bio-sim/rtl/` are **not** instantiated in the taped-out silicon
  `bio_bdma` build and are excluded from the silicon model: `bio_bdma_wrapper.sv` (SoC integration
  wrapper, BSD-2-Clause), `bio.sv` / `bio_wrapper.sv` (non-DMA BIO variant), `axi2ahb/*.v`
  (RobustVerilog 1.2 bridge, compiled only when `USE_OSS_BRIDGE` is defined), and unused support
  files (`lib/axil_reg_if*.v`, `lib/amba_components.sv`, `lib/axi_intf.sv`,
  `lib/axi/{assign,typedef}.svh`).

## 3. Licences

Actual per-file headers across the upstream BIO sources:

- **CERN-OHL-W-2.0** (CrossBar, Inc., and repository root `baochip-1x/LICENSE`): `bio_bdma.sv`,
  `regfifo.v`, `ram_1rw_s.sv`, `lib/template.sv`, `lib/apb_sfr.sv`, `lib/amba_interface_def.sv`,
  `lib/io_interface_def.sv`, `lib/daric_cfg_pkg.sv`, `lib/gnrl_sramc_pkg.sv`, `lib/icg.v`, and the
  `baochip-1x:rtl/modules/bio_bdma/lib/` copies of `cdc_blinded.v` and `cdc_level_to_pulse.sv`.
- **CERN-OHL-W-2.0 + ISC**: `picorv32.v` carries both CrossBar's CERN-OHL-W-2.0 header and Claire
  Xenia Wolf's original 2015 ISC PicoRV32 licence notice.
- **BSD-2-Clause**: `pio_divider.v` (and `bio_bdma_wrapper.sv`) carry CrossBar / Lawrie Griffiths
  `SPDX-License-Identifier: BSD-2-Clause` headers.
- **MIT**: `lib/axil_*.v`, `lib/arbiter.v`, and `lib/priority_encoder.v` carry Alex Forencich's
  MIT licence (2014–2021; `lib/axil_*.v` additionally carry CrossBar `SPDX-License-Identifier: MIT`
  headers).
- **SHL-0.51** (Solderpad Hardware License v0.51, ETH Zurich / University of Bologna):
  `lib/axi_pkg.sv` (plus unused `lib/axi_intf.sv` and `lib/axi/*.svh`).
- **Apache-2.0**: `github.com/baochip/bio-sim` simulation harness, scripts, and software examples
  (`bio-sim/LICENSE`). `lib/bioram1kx32.v` carries no per-file header (behavioural simulation model
  from `baochip-1x:verilate/sim_support/`).

The Lean Quartz models under `Bio/Arch/` are **hand-written translations** of that upstream RTL,
following the precedent of the existing Baochip-1x Quartz model under `../Arch/`.

## 4. Directory layout

| Path | Tier | Purpose |
| :--- | :--- | :--- |
| `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Arch/` | Tier-0 (`<= std3`) | Hand-written Quartz models of `bio_bdma` submodules and top-level `qBioBdma` |
| `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/` | Tier-0 (`<= std3`) | Artifact pins ([`BioArtifacts.lean`](Netlist/BioArtifacts.lean)), one-line placeholder ([`bio_netlist_redacted.v`](Netlist/bio_netlist_redacted.v)), BIO cell library, and alignment glue (see [`Netlist/README.md`](Netlist/README.md)) |
| `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/` | Tier-0 (`<= std3`) | `BioMachine` ISA specification on `Kraken.RISCV`, core refinement proofs, datasheet/security theorems, and end-to-end BIO program proofs |
| [`tier1/Bao1xBioNetlist/`](../../../../../../tier1/Bao1xBioNetlist/) | Tier-1 (`tier1/lakefile.toml`) | Fail-closed netlist loader ([`BioNetlistLocate.lean`](../../../../../../tier1/Bao1xBioNetlist/BioNetlistLocate.lean)), CI-safe test executable ([`BioNetlistLocateTest.lean`](../../../../../../tier1/Bao1xBioNetlist/BioNetlistLocateTest.lean)), and opt-in live JIT-attested equivalence targets |

## 5. Planned verification layers (L0–L6)

| Layer | Planned statement | Trust boundary |
| :--- | :--- | :--- |
| **L0 Artifacts** | SHA-256 pins for external netlist and non-public companion cell models; RTL provenance by repository, commit, and blob hash | Verified SHA-256 image (`sha256HashProc`) / `BioArtifacts` pins |
| **L1 Quartz model** | `qBioBdma` is well-formed; its state type is in bijection with the netlist's `11,849` flip-flop bits | Lean kernel (`<= std3`) |
| **L2 Netlist ≡ Quartz** | Under tied DFT pins, the netlist step equals the Quartz step on all functional outputs, closed-loop with the four `bioram1kx32` RAMs, with `CM7AAB_DW_640` as an explicit cut | Lean kernel + verified x86-64 CEC / ARiSCA JIT images |
| **L3 Quartz ⊑ ISA** | Each core's cycle-level behaviour refines `BioMachine` instruction semantics (`Kraken.RISCV` for `x0`–`x15`, device semantics for `x16`–`x31`), including blocking stalls | Lean kernel (`<= std3`) |
| **L4 Datasheet** | Host-visible SFR map, FIFO/event semantics, quantum timing, GPIO, IRQ, BDMA address-filter isolation, and host/core instruction-memory exclusion | Lean kernel (`<= std3`) |
| **L5 End-to-end** | Concrete BIO programs produce their specified pin and FIFO traces on the silicon step | Lean kernel + L2 |
| **L6 Live theorem** | Closed ground theorem over the real external `bio_netlist_redacted.v` bytes | All of the above |

### Explicit cut points and assumptions

1. **`CM7AAB_DW_640` bridge:** redacted third-party AXI→AHB bridge is an empty black box in the
   netlist; its interface pins are explicit pseudo-inputs/outputs on both sides.
2. **Four `bioram1kx32` macros:** modelled as synchronous `1024×32` RAMs composed closed-loop.
3. **DFT ties:** `cmatpg = cmbist = test_se = ScanCompression_mode_in = 0`; scan-ins unconstrained;
   scan-outs excluded from functional outputs.
4. **Clocks:** `aclk`, `pclk`, and `hclk` are independent tick inputs; any clock-ratio requirement
   (such as `aclk ≥ 2×pclk` for host instruction-memory readback) appears only as an explicit
   hypothesis of the relevant datasheet theorem.
5. **Cell semantics:** Lean cell library audited against the external behavioural models
   (`stdcells_rtl.v`, `mbdff.v`) where runnable.
