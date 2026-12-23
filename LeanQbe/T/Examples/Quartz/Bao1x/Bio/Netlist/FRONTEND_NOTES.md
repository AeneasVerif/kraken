# Baochip-1x BIO (`bio_bdma`) Gate-Level Netlist Front-End Notes

Authoritative reference for the BIO gate-level netlist front-end (workstream S1), derived directly
from running the pure-Lean Tier-1 front-end (`Bao1xBioNetlist.BioElab`, `bio_census`,
`bio_cell_audit`) on the public external SHA-256-pinned netlist (`bio-labeled-redacted.v`,
`10,399,630` bytes, SHA-256 `8c50c892313ad792b16270250478fd12828018a61ac608c5a70a52167a01c483`,
[GitHub blob](https://github.com/baochip/bio-sim/blob/32150da23303706d1ef943f08e6ef62a278ff9c2/rtl/bio-labeled-redacted.v))
and its SHA-256-pinned public companion cell libraries (`stdcells_rtl.v`, `mbdff.v`,
`oss_replacements.v`). Note on TCB: `VSP1` (`VerilogSpanNative.ByteSpanNetlistSat`) checks contiguous
byte-span partitioning and `ELAG` structural consistency rather than parsing Verilog cell semantics,
so the Lean netlist elaborator (`Parser`, `Hier`, `ClockTrace`, `BioElab`, `D-MB-CDN` async-clear
override, `tieUndrivenBioModOutputs`, CTS clock aliasing, `emitElabAigWitness`) and `BioCells`
remain in the front-end TCB.

---

## 1. Ingestion, Hierarchy & Syntax Census (M1)

| Metric | Value | Notes |
| :--- | ---: | :--- |
| File size / lines | `10,399,630` B / `510,652` | Yosys `0.69+71` structural writer output (`baochip/bio-sim` @ `32150da23303706d1ef943f08e6ef62a278ff9c2`) |
| Defined modules | `971` | `1` top (`bio_bdma_...`), `931` instantiated submodules, `36` `SNPS_CLOCK_GATE_HIGH_cm7aab_*` modules, plus `3` bridge modules (`CM7AAB_DW_640`, `cm7aab_ahb_DW320`, `cm7aab_axi_DW320`) |
| Top ports | `579` | `2,089` input bits / `896` output bits |
| Raw leaf cell instances | `69,665` | `130` distinct cell types (`0` unknown, `0` unused library cells) |
| Physical flip-flop bits | `11,849` | `85` `MB2*` + `1,837` `MB4*` + 1-bit DFFs (`11,849` 1-bit `ElabFlop`s after wrapper expansion) |
| Scan lock-up latches | `22` | All `22` are `LNQD` (`LOCKUP*`); all `22` are pruned dead by `SiliconAlign.pruneDeadScanLockups` under functional mode |
| Integrated clock gates | `535` | All `535` are `CKLNQD` (inside `ICG*` and `SNPS_CLOCK_GATE_HIGH_*` wrappers) |
| Instruction RAM macros | `4` | `bioram1kx32` (`mach_{0..3}__imem/gen_RAM_SP_1024_32_m`), `15` ports each |
| Bridge blackbox cut | `1` | `CM7AAB_DW_640` (`peri_axi2ahb`), kept as an explicit blackbox cut in `BioCells`/`BioElab`; `108` ports |
| Flattened primitive insts | `76,064` | `63,653` comb + `11,849` 1-bit DFF + `535` ICG + `22` latch + `4` RAM + `1` bridge |
| Whole-block `AigerSeq` | `I=2049, L=11849, O=1499, A=164638` | `4` clock ticks + `2,045` functional/cut PIs; `829` non-scan POs + `670` cut blackbox inputs |

### Front-End Observations
- **Parser (`Cec.Netlist.Parser.parseDesign`):** Parses all `488,952` lines in `~0.75–1.4 s` with
  zero generic-parser changes. Syntax profile: `0` `assign` statements, `0` escaped identifiers,
  `0` empty port parens `()`, `0` `(* blackbox *)` attributes, `1,204` sized constant port
  connections (`1'h0`, `1'h1`, `12'h...`, `32'd...`, `192'h0...`).
- **Undriven submodule output bits:** `2,463` output bits across all `968` modules have no
  internal driver (e.g. unused `apb_cr_*.prdata32` where `apb_sfr.sfrprdata` goes to
  `SYNOPSYS_UNCONNECTED_*`), including `55` top-level output bits across `44` ports (see §6).
  `BioElab.tieUndrivenBioModOutputs` ties undriven module outputs to `1'b0` prior to
  `Hier.flattenDesign` (matching `LiveWholeChip.tieUndrivenModOutputs`).
- **Banked flop naming:** `1,274` multi-bit instances use `__` separators (e.g.
  `sfrdatarr_reg_0__5_2_`, decoded cleanly by existing `SiliconAlign.trailingNums` +
  `decompBits`), and `24` use `___` merged-register names (e.g.
  `m_ifaces_0__fifo_rd_ptr_reg_reg_5___..._2_`, formatted as `inst#lane` by
  `SiliconAlign.regKey`, kept unchanged for main-chip compatibility).
- **Performance (`bio_census --trace`):** `5.37 s` total wall time (incl. pure-Lean SHA-256,
  parse, raw census, classify, flatten, cut, and clock trace), `315 MiB` peak RSS (`VmHWM`).

---

## 2. Cell Semantics & Audit Summary (M2)

All `130` BIO leaf cell types (plus `1` internal wrapper leaf `SDFSNQD`) are defined in Tier-0
`Bio/Netlist/BioCells.lean` (`113` reused from `StdCells51`/`StdCellsSeq`/`tsmc_seq_wrappers`,
`17` BIO-new), kernel-audited (`<= std3`) in `Bio/Netlist/BioCellAudit.lean`, and exhaustively
audited live at **Level (a)** by `tier1/Bao1xBioNetlist/BioCellLiveAudit.lean` (`bio_cell_audit`)
against SHA-256-pinned `$BAOCHIP_BIO_NETLIST_DIR/{stdcells_rtl.v, mbdff.v, oss_replacements.v}`:

| Category | Count | BIO-New | Audit Level | Live Checks |
| :--- | ---: | ---: | :--- | :--- |
| Combinational cells (`55` equations) | `92` | `6` (`INR4D`, `MUX2ND`, `MUX3D`, `MUX4D`, `ND3OPTD`, `XNR3D`) | **(a)** | `896` exhaustive rows vs `stdcells_rtl.v`, `0` mismatches |
| 1-bit DFF / ICG / latch primitives | `24` (+1 `SDFSNQD`) | `7` (`SDFCND`, `SDFCNOPTBD`, `SDFCNQNOPTBAD`, `SDFQNOPTBAD`, `SDFQNOPTQD`, `SDFSND`, `SDFSYNQND`) | **(a)** | `1,040` exhaustive rows vs `stdcells_rtl.v`, `0` mismatches |
| `SDFK*` sync-clear/set wrappers | `4` | `0` (`SDFKCNQD`, `SDFKCND`, `SDFKSNQD`, `SDFKSND`) | **(a)** | `256` exhaustive rows vs `stdcells_rtl.v`, `0` mismatches |
| `MB2*`/`MB4*` multi-bit banks | `8` | `2` (`MB2SRLSDFSNQD`, `MB4SRLSDFSNQD`) | **(a)** | `6/6` exact structural+leaf match vs `mbdff.v`; `2/2` `D-MB-CDN` verified |
| Hard macro & redacted blackbox | `2` | `2` (`bioram1kx32`, `CM7AAB_DW_640`) | **(a)** interface | `108` ports vs `oss_replacements.v` + `15×4` RAM ports vs netlist, `0` mismatches |

### `D-MB-CDN` Confirmation in BIO
Just as on `cram_axi`, the vendor simulation companion `mbdff.v` defines `MB2SRLSDFCNQD` and
`MB4SRLSDFCNQD` using synchronous-clear `SDFKCNQD`, whereas in `bio-labeled-redacted.v` those
cells (`48` `MB2` + `813` `MB4` = `3,348` FF bits) implement **asynchronous active-low clear**
registers (`apb_sfr2.sfrdatarr`, `axil_cdc_{rd,wr}`, `axil_crossbar`, `axil_register`). The
silicon-canonical pure-Lean wrappers `wrap_MB2SRLSDFCNQD` / `wrap_MB4SRLSDFCNQD` therefore
instantiate async-clear `SDFCNQD` (matching `Cells/tsmc_seq_wrappers.v`); `bio_cell_audit`
verifies `wrap_MB{2,4}SRLSDFCNQD_vendorSync` structurally against `mbdff.v`, and
`BioCellAudit.bio_d_mb_cdn_async_vs_sync_separation` proves the async-vs-sync distinction in
Lean's kernel. All `12` composite wrappers are pure-Lean `NetlistModule` ASTs (zero `.v` files
checked into `Bio/`).

---

## 3. Clock Domains, ICG Hierarchy & RAM Clock Mux (M3)

### 3.1 Post-CTS Top-Level `hclk` Branches
In public RTL (`bio_bdma.sv`), `mem_cdc.m_clk` uses `hclk` while `peri_cdc.m_clk` and
`peri_axi2ahb.CLK` use `dmaclk`. During chip-level CTS on Baochip-1x, `dmaclk` was merged into
`hclk` and the `hclk` clock tree entered `bio_bdma` through **three** top-level ports:

| Pre-CTS-Alias Root Port | Edge | Flop Count | Driven Subtrees |
| :--- | :--- | ---: | :--- |
| `aclk` | `posedge` | `8,900` | Cores, FIFOs, dividers, crossbar, slave sides of `mem_cdc`/`peri_cdc`, glue |
| `pclk` | `posedge` | `2,491` | APB SFR bank, `irq_reg`, `pclk` sides of `cdc_level_to_pulse` & `cdc_blinded` |
| `aclk` | `negedge` | `128` | `4 × 32` `mach_{0..3}__imem/rbmux/undft_q` (inverted via `DCCKND` after `imem/icg`) |
| `hclk` | `posedge` | `31` | `mem_cdc`/`peri_cdc` `m_clk` control/sync flops |
| `clock_opt_cts_func1_ZCTSNET_7` | `posedge` | `259` | `mem_cdc` & `peri_cdc` `m_clk` datapath flops + `peri_axi2ahb.CLK` |
| `clock_opt_cts_func1_ctosc_gls_5` | `posedge` | `40` | `mem_cdc` `m_clk` datapath ICG branches + `peri_axi2ahb` CTS pins |
| **Total** | | **`11,849`** | |

Note: `bio_bdma_netlist_wrapper.v` (external sim wrapper) erroneously tied
`clock_opt_cts_func1_ZCTSNET_7` and `clock_opt_cts_func1_ctosc_gls_5` to `0`, which would freeze
`299` of the `330` `hclk`-domain flops and `peri_axi2ahb`. Aliasing both CTS ports to `hclk`
yields the **exact 4 canonical clock domains** (zero discrepancy vs Quartz `BioBdmaTypes`):

| Canonical Clock Domain | Flop Count | Ungated | Depth-1 ICG | Depth-2+ / Core ICG |
| :--- | ---: | ---: | ---: | ---: |
| `aclk` (`posedge`) | `8,900` | `1,657` | `1,428` (`652` core + `776` other) | `5,815` (`4,156` core+nested + `483` d2 + `1,176` d3) |
| `pclk` (`posedge`) | `2,491` | `241` | `1,866` | `384` (d2) |
| `hclk` (`posedge`) | `330` | `34` | `72` | `224` (d2) |
| `aclk` (`negedge`) | `128` | `0` | `128` (`4 × 32` `imem/icg`) | `0` |
| **Total** | **`11,849`** | **`1,932`** | **`3,494`** | **`6,423`** |

### 3.2 Per-Core Gated Clocks
Each core `j ∈ {0, 1, 2, 3}` sits behind `mach_{j}__icg` (`ICG220..217` → `CKLNQD`,
`CLK = aclk`, `EN = ~stall[j]`, `TE = cmatpg`), gating exactly **`1,202` flops per core**
(`163` at depth 1 + `1,039` behind nested `SNPS_CLOCK_GATE_HIGH_*` gates = `4,808` total core
flops across all 4 cores).

### 3.3 RAM Clock Mux (`rbspmux/c1` + `U36`)
Inside each `mach_{0..3}__imem/rbmux` (`rbspmux_*`), `CLKCELL_MUX2166..2169` (`CKMUX2D`) selects
between `clk_gate = ICG(aclk, ~ce_n, cmatpg)` and BIST `rbs_ramclk` under `cmbist`, followed by
`AN2D U36` (`rb_clk = rb_clk_undft & ~cmatpg`). Zero flip-flops sit downstream of this mux/AND:
`rb_clk` drives solely the `bioram1kx32.clk` blackbox input pin (`bb_in__u_mach_{0..3}__imem_gen_RAM_SP_1024_32_m__clk`), while the `32` `undft_q` flops per RAM are clocked directly by
`DCCKND(DCCKBD(clk_gate))` (`aclk` `negedge`). Consequently, `ClockTrace` traces all `11,849`
flops cleanly with zero clock-mux rejections.

---

## 4. Reset & Preset Classification (M3)

| Reset / Preset Class | Flop Count | Root Signal Breakdown |
| :--- | ---: | :--- |
| Async clear (`CDN`, active-low) | `3,713` | `3,585` on `reset_n` (active-low) + `128` (`4 × 32` `cpuregs.event_mask`) on per-core reset nets `(a_restart[j] \| ~reset_n) & ~cmatpg` (`n3885`, `n_764_net_`, `n_775_net_`, `n3886`) |
| Async set (`SDN`, active-low) | `132` | `4` on `reset_n` (active-low: `mem_cdc` & `peri_cdc` `m_axil_rvalid_reg_reg` + `axil_demux` `m_ifaces_{0,1}__w_select_new_reg_reg`) + `128` (`4 × 32` `cpuregs.gpio_mask`) on the `4` per-core reset nets |
| Sync clear wrapper (`SDFKCN*` / `MB*SRLSDFKCNQD`) | `687` | Data-path `D & CN` before `SDFQD`/`SDFD` (`picorv32`, `picorv32_pcpi_fast_mul`, `regfifo`, `pio_divider`) |
| Sync set wrapper (`SDFKSN*`) | `58` | Data-path `D \| ~SN` before `SDFQD`/`SDFD` |
| No reset or data-path sync reset | `7,259` | `DFQD`, `SDFQ*`, `MB*SRLSDFQD` |
| **Total** | **`11,849`** | Exact match with Quartz `BioBdmaTypes` (`3,713` async-clear + `132` async-set + `8,004` sync/none) |

---

## 5. Functional-Mode DFT / BIST / CTS Tie List (M3)

Derived directly from the `579` top-level ports of `bio_bdma_*`:

| Port Group | Ports | Bits | Functional Action | Exact Role in Netlist |
| :--- | ---: | ---: | :--- | :--- |
| `test_se` | `1` | `1` | Tie `0` | Scan-mux select on all scan flops and `SNPS_CLOCK_GATE_HIGH_*` `.TE` pins |
| `test_si*` (`test_si1,4,5,7,8,12,13,17,18,21..88`) | `77` | `77` | Tie `0` (unconstrained in theorem) | Scan-chain inputs; gated off when `test_se = 0` |
| `ScanCompression_mode_in` | `1` | `1` | Tie `0` | DFTMAX scan-compression mux select (`AO22D` pairs in top + `13` submodules) |
| `Internal_scan_in` | `1` | `1` | Tie `0` | DFTMAX internal-scan mux select (paired with `ScanCompression_mode_in`) |
| `cmatpg` | `1` | `1` | Tie `0` | ATPG bypass: drives `.SE`/`.TE` of `4` `mach_*__icg` + `4` `imem/icg`, gates `rb_clk` (`AN2D U36`), muxes `rbspmux` outputs to `undft_q`, and masks `do_fifo_clr_aclk`/`clkdiv_restart` reset pulses (`U129`, `U2271`, `U4407/4427/4440/4453`) |
| `cmbist` | `1` | `1` | Tie `0` | RAM BIST mux select in all `4` `mach_{0..3}__imem/rbmux` (`CKMUX2D` + addr/data/cen/wen/gwen) |
| `sramtrm[2:0]` | `1` | `3` | Tie `0` in harness (unconstrained in `BioFunctionalPins`) | Unused dummy port (`0` internal connections in both RTL and silicon) |
| `rbif_bioram1kx32_{0..3}__{ramclk,ramcen,ramaddr,ramwen,ramgwen,ramwdata}` | `22` | `306` | Tie `0` | RAM BIST command/clock/data inputs (note: instances `2` and `3` have no top `ramclk` port; CTS shared `rbif_bioram1kx32_0__ramclk` to `mach_{0,2,3}` and `_1__ramclk` to `mach_1`). Muxed out completely when `cmbist = 0`. |
| `rbif_bioram1kx32_{0..3}__ramtrm[15:0]` | `4` | `64` | Pass through (or tie `0` if RAM trims fixed) | Bits `[15:13, 9:8, 7, 6, 4:3, 2, 1:0]` pass directly to `bioram1kx32` trim pins even when `cmbist = 0` |
| `clock_opt_cts_func1_ZCTSNET_7`, `clock_opt_cts_func1_ctosc_gls_5` | `2` | `2` | Alias to `hclk` | Post-CTS `hclk` branches (`259` + `40` = `299` `hclk` flops + `peri_axi2ahb.CLK`) |
| `test_so*` (`test_so1..4,6,8,13,15,16,18,26..82`) | `67` | `67` | Open (excluded from functional POs) | Scan-chain outputs |

---

## 6. Explicit Cut List (M3)

`SiliconAlign.cutBlackboxes` cuts all `5` non-cell instances (`168` cut ports, `1,019` cut bits)
with `allowBlackboxOracle = false`:

1. **Redacted AXI→AHB bridge `peri_axi2ahb` (`CM7AAB_DW_640`):** `108` cut ports (`310` input bits
   exposed as `bb_in__u_peri_axi2ahb__*` pseudo POs; `221` output bits exposed as
   `bb_out__u_peri_axi2ahb__*` pseudo PIs):
   - Functional AXI4-slave + AHB-master + clock/reset pins: `58` ports (`280` input bits, `201`
     output bits).
   - Scan/CTS pins on the blackbox boundary: `25` scan inputs (`test_se`, `24` `test_si*`), `20`
     scan outputs (`test_so*`), and `5` `clock_opt_cts_func1_*` clock inputs.
2. **Four `bioram1kx32` instruction-RAM hard macros (`mach_{0..3}__imem/gen_RAM_SP_1024_32_m`):**
   `4 × 15 = 60` cut ports (`4 × 90 = 360` input bits exposed as `bb_in__*` pseudo POs;
   `4 × 32 = 128` `q[31:0]` output bits exposed as `bb_out__*` pseudo PIs), composed closed-loop
   with synchronous `1024 × 32` RAM components in whole-block verification.

---

## 7. Primary-Output Driving & Clock-Domain Census (M3)

Across all **`896`** top-level output bits (`243` output ports = `67` `test_so*` + `176` non-scan):

- **Excluded scan outputs (`test_so*`):** `67` ports / `67` bits.
- **Dynamic functional outputs (`667` bits across `95` ports, constant-aware COI under functional ties):**

| Output Group | Ports | Dynamic Bits | Driving Domain(s) / Source(s) |
| :--- | ---: | ---: | :--- |
| `rbif_bioram1kx32_{0..3}__ramrdata[31:0]` | `4` | `128` | `bioram1kx32.q` (RAM cut output; `0` `aclk↓` `undft_q` leakage when `cmatpg = 0`) |
| `bio_gpio_{0..31}__{po,oe}` | `64` | `64` | `aclk↑` + `pclk↑` (core/GPIO regs XORed with `pclk` inversion SFRs) |
| `irq[3:0]` | `1` | `4` | `pclk↑` |
| `apbx_prdata[31:0]` | `1` | `32` | `aclk↑` + `pclk↑` + APB PIs |
| `apbx_imem_{0..3}__prdata[31:0]` | `4` | `128` | `aclk↑` |
| `apbx_fifo_{0..3}__prdata[31:0]` | `4` | `128` | `pclk↑` + APB PIs |
| `axim_{araddr,awaddr}[31:0]` | `2` | `64` | `hclk↑` + `pclk↑` (BDMA address filter combines `hclk` CDC addr with `pclk` filter SFRs) |
| `axim_{arvalid,arprot,awvalid,awprot,rready,wvalid,wstrb,wdata,bready}` | `9` | `47` | `hclk↑` |
| `ahbm_{haddr,htrans,hwrite,hsize[1:0],hburst,hwdata}` | `6` | `72` | `peri_axi2ahb` (`CM7AAB_DW_640` bridge cut output, `hclk` domain) |
| **Subtotal (dynamic)** | **`95`** | **`667`** | |

- **Constant-tied functional outputs (`107` bits across `39` ports):**
  - `18` bits `apbx*_{pready,pslverr}` (`9` APB slave interfaces × 2: `pready = 1`, `pslverr = 0`).
  - `71` bits `axim_*` constants (`arid[4:0]` 5, `arburst` 2, `arlen` 8, `arsize` 3, `arlock` 1,
    `arcache` 4, `aruser` 8, `awid[4:0]` 5, `awburst` 2, `awlen` 8, `awsize` 3, `awlock` 1,
    `awcache` 4, `awuser` 8, `wlast` 1, `wuser` 8).
  - `18` bits `ahbm_*` constants (`hsel` 1, `hprot` 4, `hmaster` 4, `hmasterlock` 1, `hauser` 4,
    `hwuser` 4).
- **Undriven top-level output bits in raw netlist (`55` bits across `44` ports — important for Wave 2/3 PO alignment):**
  - `32` bits: `bio_gpio_{0..31}__pu` (never assigned in `bio_bdma.sv`).
  - `1` bit: `ahbm_hreadym` (combinational feedthrough from `ahbm_hready` pruned by synthesis).
  - `1` bit: `ahbm_hsize[2]` (`peri_axi2ahb.HSIZE[2]` connected to `SYNOPSYS_UNCONNECTED_1188`).
  - `2` bits: `axim_arid[5]` and `axim_awid[5]` (undriven; `[4:0]` are driven to `5'd7` = `AHBMID4`
    via `[4:3] = INVD(TIEH) = 0` and `[2:0] = INVD(TIEL) = 1`, giving `7#6` under 0-default
    lowering, matching `HclkGlue.lean`).
  - `19` bits: `axim_armaster` (1), `axim_arinner[3:0]` (4), `axim_arshare` (1), `axim_awmaster` (1),
    `axim_awinner[3:0]` (4), `axim_awshare` (1), `axim_awsparse` (1), `axim_wid[5:0]` (6).

Totals: `667 (dynamic) + 107 (const) + 55 (undriven) = 829` non-scan + `67` `test_so*` = **`896`**.

---

## 8. Per-Module Lowering Entry Point & Worked Example (M4)

### API (`tier1/Bao1xBioNetlist/BioElab.lean`)
Wave 2 module-level equivalence checking consumes the exact `ElabNetlist` + `AigerSeq` +
`LoweredCircuit` representation of the main-chip CEC pipeline via:

- `SubmoduleHarnessCfg`: configures DFT zero-ties (`tieDftZero`), scan-out omission
  (`dropScanOuts`), extra ties (`extraZeroTies`), explicit port aliases (`portAliases`),
  automatic post-CTS clock aliasing (`autoAliasCtsTo? := some "<clk>"`), single- vs multi-clock
  elaboration (`multiClock`), and optional ICG driver rebuild (`rebuildIcg`).
- `lowerBioSubmoduleFromDesign (rawDesign : VerilogDesign) (classified : Array NetModule) (modName : String) (cfg : SubmoduleHarnessCfg := {}) : Except String LoweredBioModule`
- `lowerBioSubmodule (modName : String) (cfg : SubmoduleHarnessCfg := {}) (checkSha : Bool := true) : IO LoweredBioModule`
- `LoweredBioModule` exposes:
  - `elabBase`, `elabNet : ElabNetlist` (`fastCheckElabWf`-verified; `ticksToEnables` applied when `multiClock = true`)
  - `report : ClockTraceReport`, `domains : Array ClockDomain`
  - `aig : Aig`, `nextLits`, `outLits`, `aigerSeq : AigerSeq`
  - `piBitKeysMsb`, `poBitKeysMsb : Array (String × Nat)`, `flopRegKeys : Array String`
  - `toLoweredCircuit : LoweredCircuit`, `toSeqCircuit : SeqCircuit`

### Cross-Boundary CTS & ICG Note for Wave 2
`71` non-ICG submodules in `bio-labeled-redacted.v` carry extra post-CTS clock input ports
(`clock_opt_cts_func1_*`) or parent-owned ICG clock inputs. For single-clock submodules whose
extra CTS ports belong to the module's sole clock (such as `regfifo0..3`,
`picorv32_pcpi_fast_mul0..3`, `scc_ff_*`), passing `autoAliasCtsTo? := some "<clk>"` collapses
all CTS branches back to `<clk>` automatically. For dual-clock modules (`cdc_blinded`,
`axil_cdc_*`), pass `multiClock := true` together with explicit `portAliases` mapping each CTS
port to its owning clock (`clk_a`/`clk_b` or `s_clk`/`m_clk`).

### Live Worked Examples (`bio_census --m4`)

| Module | `cfg` | Flops (`L`) | `I` (ticks + PI) | `O` | AIG Gates (`A`) | Domains |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| **`pio_divider0`** (worked example) | `multiClock := false` | **`26`** | `26` (`clk`, `reset`, `div_int[15:0]`, `div_frac[7:0]`) | `1` (`penable`) | `778` | `1` (`clk↑`) |
| `regfifo0` | `autoAliasCtsTo? := some "aclk"` | `299` | `36` | `38` | `1,976` | `1` (`aclk↑`) |
| `picorv32_pcpi_fast_mul0` | `autoAliasCtsTo? := some "clk"` | `133` | `99` | `35` | `9,823` | `1` (`clk↑`) |
| `cdc_blinded` | `autoAliasCtsTo? := some "clk_b"`, `multiClock := true` | `9` | `6` (`2` ticks + `4` PIs) | `1` | `46` | `2` (`clk_a↑`, `clk_b↑`) |

For `pio_divider0`, `flopRegKeys` recovers all **`26`** physical flip-flops in 1-to-1
correspondence with public RTL (`div_counter_reg_[0..23]`, `pen_reg`, `old_pen_reg`), all on
single clock domain `clk[0]/posedge`.
