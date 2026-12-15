# TT27a Fast ADC (`tt_um_tt27a_fast_adc`) — IHP SG13CMOS5L Rev4 4×2 Mixed-Signal Tile

A reconfigurable **4× time-interleaved 10-bit / 8-bit asynchronous MOM-CDAC SAR ADC**, **on-die picosecond equivalent-time sampling (ETS) edge digitizer**, and **synthesized 1.20 V digital calibration/capture backend with real `256×16` SRAM** targeting the Tiny Tapeout `ttihp27a` (`ihp-sg13cmos5l`, 5-metal pure CMOS: **zero HBTs, zero MIM capacitors, zero `TopMetal1`**) `4×2` tile (`854.40 × 313.74 µm = 0.26806 mm²`).

> **Pre-Silicon Status:** Pre-silicon design and verification package (**Rev4**). All circuit, Magic full-RC PEX (`sim/sg13cmos5l_pex.py`, `0` Magic errors), LibreLane 3-corner `±5%` OCV OpenSTA, KLayout `sg13cmos5l_maximal.drc` / `antenna.drc` / strict flat LVS / 3D `LayoutToNetlist`, TT27a `precheck_pin_check.py`, Icarus SDF GLS, and live host-SPI RTL co-simulation results reported below come from open-source EDA simulations and foundry verification decks. No silicon has been fabricated yet. See [Verification Scope, Caveats & Remaining Tape-Out Items](#4-verification-scope-caveats--remaining-tape-out-items) for full disclosure of open reliability, PEX, density, and ETS items.
>
> **Text-Only Repository Policy:** Per repository hygiene (`scripts/preflight.sh` `<= 100 KiB` file cap, no symlinks, binary-blob guard), binary GDSII streams, `.lyrdb`/`.lvsdb` reports, `.osdi` libraries, and rendered `.png` figures are omitted from git and regenerated deterministically on demand via `./scripts/reproduce_all.sh --pnr --layout --figures`.

---

## 1. Repository Directory Layout

```text
tools/tt27a_fast_adc/
├── README.md                                  # Architecture, verified Rev4 metrics, caveats, and reproduction guide
├── docs/
│   ├── tt27a_fast_adc_signoff_report.md       # Full Rev4 pre-silicon signoff report & SHA-256 provenance
│   └── tt27a_eval_pcb_design.md               # Companion 4-layer eval PCB spec, PCB-SIM & 132-item azonenberg checklist audit
├── eval_pcb/
│   ├── gen_tt27a_eval_kicad.py                # Procedural KiCad 8 multi-sheet schematic, BOM, stackup & flat S-expr ERC (+5/5 muts)
│   ├── gen_tt27a_eval_pcb.py                  # Procedural 4-layer 100x70 mm KiCad 8 PCB layout & 19-gate DRC (+6/6 muts)
│   ├── verify_tt27a_pcb_sim.py                # 6-block live ngspice-47 board-level verification (inlet, VDPWR, PDN, VREF, balun, ATEST)
│   ├── audit_azonenberg_checklist.py          # Automated 132/132-item azonenberg/pcb-checklist auditor
│   ├── generate_pcb_fig.py                    # Regenerate-on-demand 4-panel PCB layout & SPICE audit figure
│   └── tt27a_eval_carrier/                    # Openable KiCad 8 project/schematics/4L PCB (<=100 KiB each), BOM, stackup, ERC/DRC/audit JSONs
├── scripts/
│   ├── reproduce_all.sh                       # Portable end-to-end runner (--quick/--spice/--pnr/--layout/--rcpex/--rtl/--pcb/--figures/--all)
│   ├── verify_reproducibility.py              # 9-gate hygiene, JSON integrity, & isolated STAGING_FILES clone smoke auditor
│   └── tt27a_adc_bringup.py                   # Turnkey FT232H & live Icarus RTL co-sim (IverilogPipeTransport) SPI bring-up CLI
├── spice/
│   ├── tt27a_sar_slice.sp                     # Abo-Gray HV/LV boot switch, Miyahara PMOS comparator, M2-M4 split-CDAC SAR slice
│   └── tt27a_analog_macro.sp                  # 9.4 pF HV-MOSCAP + Xmp_damp VREF decap, 7-stg RO, 4ph clk, segmented vernier, ETS, hooks
├── rtl/
│   ├── tt_um_tt27a_fast_adc_dig.v             # Synthesizable 1.20 V digital backend (clockless SPI, radix-12 DSP, 4x cal, 256x16 SRAM)
│   └── tb_dig_backend.v                       # 8.33 MHz SPI RTL & 3-corner SDF GLS testbench
├── pnr/
│   ├── pdk_overlay/sg13cmos5l_stdcell_config.tcl # LibreLane 3.0.x LIB alias (copied to transient TMPDIR overlay at runtime)
│   ├── dig_backend/                           # LibreLane config, multi-clock OCV macro.sdc, pin_order.cfg, SRAM blackbox
│   ├── sar_logic_slice/                       # LibreLane config, pin_order.cfg, cross-interlocked glitch-free async SAR logic RTL
│   ├── analog_support_dig/                    # LibreLane config, 500 MHz ro_fast macro.sdc, pin_order.cfg, ph_armed 4ph/ETS RTL
│   └── tt_templates/                          # Official TT27a 4x2 DEF template, tile_sizes_ihp.yaml & precheck_pin_check.py
├── layout/
│   ├── cmos5l_layout_utils.py                 # Shared KLayout PyCell/routing utilities
│   ├── build_sar_slice_hybrid.py              # Procedural MY-symmetric Rev4 SAR slice builder + flat CDL generator
│   ├── build_analog_support_hybrid.py         # Procedural Rev4 center analog support builder + flat CDL generator
│   ├── build_tt27a_top.py                     # Official TT27a 4x2 top GDS + LEF (incl. 59 Metal4 OBS rects) builder
│   ├── verify_tt27a_top_connectivity.py       # KLayout LayoutToNetlist 126-net / 284-probe 0-open / 0-short verifier
│   ├── render_layouts.py                      # Headless KLayout PNG layout renderer
│   ├── tt_um_tt27a_fast_adc.lef               # Official TT27a 4x2 abstract LEF (43 N dig pins, 10 M4 PG stripes, M1-M4 OBS)
│   ├── tt27a_analog_support_hybrid.cdl        # Exact flat CDL for strict flat KLayout LVS
│   └── *_summary.json / *_connectivity.json   # Layout & physical connectivity signoff summaries
└── sim/
    ├── sg13cmos5l_pex.py                      # Portable Magic RC-PEX engine (0 Magic errors, exact (d,s) orientation, slow/fast scaling)
    ├── m1_char_blocks.py, m1_verify_sar_slice.py # Pre-layout transistor PVT, 3-corner Pelgrom MC (N=105), MOM cal MC (N=100)
    ├── m2_rev2_signoff.py                     # Rev4 SAR RC-PEX 6-pair SOA, 4-corner PVT & 4x 32-pt FFTs (incl. SS 1.08 V)
    ├── m2_rcpex_highfin_sweep.py              # Rev4 SAR RC-PEX track-mode -3 dB BW & high-fin sub-sampling FFTs
    ├── m3_verify_ti_and_edge.py, m3b_verify_vref_damp_and_idle.py # Pre-layout 4x TI bank, VREF damping, ETS, & idle checks
    ├── m3_verify_analog_support_rcpex.py      # Rev4 analog support RC-PEX idle, integer-cycle 4ph duty, RO, hooks & ETS
    ├── m3_ets_rcpex_32code.py                 # Rev4 32-code RC-PEX ETS & segmented vernier monotonicity/DNL/INL/BW sweep
    ├── m3_verify_4x_rcpex_bank.py             # Rev4 5-macro simultaneous RC-PEX 4x bank (with top-level bus R + TT/FF125C idle)
    ├── run_rtl_and_gls_signoff.py             # Verilator lint, Icarus RTL, 3-corner OCV OpenSTA & -Tmax/-Ttyp/-Tmin SDF GLS
    ├── verify_doc_rtl_cdl_consistency.py      # Automated Doc <-> RTL <-> Layout consistency + 7/7 mutation self-test
    ├── generate_report_figures.py             # Regenerates all 7 analytical figures (fig1..fig7) strictly from sim/results/*.json
    └── results/                               # Authoritative JSON signoff artifacts + reproducibility_audit.json
```

---

## 2. Summary of Verified Pre-Silicon Metrics (Rev4)

Every metric below is taken verbatim from its primary JSON artifact under `sim/results/` or `layout/`.

| Block / Metric | Verification Source | Rev4 Verified Result |
| :--- | :--- | :--- |
| **Die / Tile & Precheck** | `ihp_tt_block_4x2_pgvdd.def` + `precheck_pin_check.py` | `854.40 × 313.74 µm` (`0.26806 mm²`), `43` N digital pins, `6` S `ua[0..5]` (pure `Metal4` in `Y=0..1.0 µm`, `V3` shifted north to `Y=1.35 µm`), `10` M4 `VDPWR`/`VGND` stripes, **`59` `OBS LAYER Metal4` rects**, `30/30` whitelisted layers, **`0` `TopMetal1`**, **`0` precheck errors** |
| **Physical Signoff** | `sg13cmos5l_maximal.drc`, `antenna.drc`, flat LVS, `LayoutToNetlist` | **`0` maximal DRC**, **`0` antenna violations**, **strict flat LVS Match** (`sar_async_slice_1v2` & `tt27a_analog_support`), **`126/126` nets / `284/284` probes `0` opens / `0` shorts** (`7` pre-fill global `density.drc` items; see Section 4) |
| **Bootstrap Full 6-Pair SOA** | ngspice-47 5-corner (`1.08–1.32 V`, `-40..125 °C`) Abo-Gray HV/LV | In-channel `sg13_lv` `|V_GS, V_DS, V_GD|`: **`1.165 V`** TT (`1.20 V`), **`1.278 V`** FF (`1.32 V`) **`<= 1.32 V`**; strong-inversion `|V_GB|`: **`1.694 V`** TT / **`1.787 V`** FF (`1.32 V`) (requires foundry reliability waiver or HV switch; see Section 4); `|V_SB, V_DB| = 0.740 V`; HV `<= 1.79 V << 3.30 V` |
| **1× SAR Speed & Energy (RC-PEX)** | Magic RC-PEX (`nominal`, `slow_hot ×1.58R/×1.20C`, `fast_cold ×0.64R/×0.80C`) | TT `1.20 V`: **`33.2 MS/s` (10b) / `39.3 MS/s` (8b)** (`41.6 / 35.1 pJ/conv`); SS `1.14 V 125 °C ×1.58R`: **`21.8 / 25.9 MS/s`** (`39.8 / 33.6 pJ`); SS `1.08 V 125 °C ×1.58R`: **`19.2 / 22.6 MS/s`** (`35.8 / 30.3 pJ`); FF `1.26 V -40 °C ×0.64R`: **`51.1 / 60.3 MS/s`** (`43.1 / 36.3 pJ`) |
| **1× SAR Linearity (RC-PEX)** | 4× 32-pt coherent FFTs (`method=trap`, `reltol=1e-4`, `1.00 Vppd`, `32/32` EOC) | TT `1.20 V` 10b @ `28 MS/s`: **`8.44 b` raw / `8.63 b` 1-param bridge cal** (`α=0.931`, `53.73 dB` SNDR, `60.76 dB` SFDR, `-74.61 dBc` HD2); TT 8b @ `32 MS/s`: **`7.59 b` raw / `7.89 b` 1-param cal**; SS `1.14 V ×1.58R` 10b @ `16 MS/s`: **`8.32 b` raw / `8.46 b` 1-param cal**; SS `1.08 V ×1.58R` 10b @ `14 MS/s`: **`8.23 b` raw / `8.32 b` 1-param cal** |
| **On-Die Fast-Signal SAR** | Rev4 Magic RC-PEX track-mode BW & sub-sampling FFTs (`28 MS/s`, `1.00 Vppd`) | **`2.061 GHz` (`2,060.8 MHz`)** `-3 dB` track-mode analog BW; sub-sampling raw ENOB (`32/32` EOC): `8.44 b` (`6.1 MHz`) → `6.76 b` (`62.1 MHz`) → `6.45 b` (`146.1 MHz`) → `5.46 b` (`286.1 MHz`) → `4.59 b` (`510.1 MHz`) |
| **On-Die ETS & 5b Vernier** | Rev4 Magic RC-PEX 32-code sweep (`tt27a_analog_support_rc`) | Rebalanced thermometer-MSB vernier (`v4,v3 → vth[2:0]`): **`100%` monotonic** (`310.69 ps`, `10.02 ps/LSB`, **`max|DNL| = 0.678 LSB`**, `max|INL| = 1.562 LSB`); step overshoot `0.09 mV` (`694.34 vs 694.25 mV`, `156–442 ps` code-dependent loading); **`100%` monotonic `v_hold`** (`125.9 → 363.9 mV`, `238.0 mV` swing, `boot_vg_max = 1.104 V`, captured BW **`0.94 GHz`** / **`0.62 GHz`** slope-equiv) |
| **4× Simultaneous RC-PEX Bank** | 5-macro (`4× SAR + support`) RC-PEX + explicit Rev4 top-level M3/M4 bus R | `100 MS/s` 10b low-Z (`25 Ω`): `3.68 mW`, `40.83 mV` `VREF` droop (`34.44 mV` at decap), `4/4` EOC, ALL 4 slices warmed-up via `ph_armed` (`max |err| = 12.16 mV`); `100 MS/s` 10b TT `ua[]` (`400 Ω`): `3.67 mW`, `100.0 mV` droop (`77.7 mVpp` ripple via `Xmp_damp` PMOS triode), `4/4` EOC; `112 MS/s` 8b low-Z: `3.53 mW`, `4/4` EOC (`max |err| = 18.27 mV`) |
| **Digital Backend + SRAM** | LibreLane (`v15_rev4`, `307.2×295.2 µm`) + 3-corner `±5%` OCV OpenSTA + SDF GLS | Real **`RM_IHPSG13_1P_256x16_c2_bm_bist`** SRAM (`256×10b` or `512×8b` packed) + per-slice `s_eoc[0..3]`-clocked 12b shadow capture & toggle CDC; **`0` KLayout DRC / TrDRC / antenna / `TopMetal1`**; **`0` setup / hold / recovery / removal / cap / slew viols** at `12.0 ns` (`clk` Fmax `86.22 / 134.55 / 201.52 MHz`, `ext_clk` pass-through `1.209 / 0.759 / 0.488 ns <= 2.50 ns`, `eoc_clk_0..3` `-max 34.0 / -min 1.0` setup `+0.740..+0.857 ns` / hold `+0.242..+0.591 ns`, CDC datapath `5.60 / 3.55 / 2.32 ns <= 10.0 ns`; `20` CTS `max_fanout` warnings); **3/3 `-Tmax`/`-Ttyp`/`-Tmin` Icarus SDF GLS PASS (`2,795` stdcells, `5,881` `IOPATH`s, `6,001` scalar interconnects, `0` SDF errors, verifying 5 ns short-pulse EOC + track wipe)**; `analog_support_dig` (`v4_rev4`) closes `500 MHz` `ro_fast` (`+1.307/+1.511/+1.628 ns`), generated `250 MHz ro_d2` (`+3.257/+3.478/+3.610 ns`), `125 MHz ro_clk` (`+6.814/+7.209/+7.435 ns`) & `125 MHz` `ext_clk` (`+6.082/+6.432/+6.643 ns`) with `0` viols |
| **Standby Leakage (`ena = 0`)** | Rev4 Magic RC-PEX (`sg13_hv_nmos` MOSCAP + `Xmp_damp`) | Analog support settled idle: **`0.04518 µA`** (`I_DD = 44.79 nA`, `I_ref = 0.39 nA`, `TT 27 °C`); full 5-macro (`4× SAR + support`) settled idle: **`0.478 µA < 1.0 µA`** (`TT 27 °C`) / **`41.40 µA`** (`FF 125 °C`) |
| **Companion 4-Layer Eval PCB** | KiCad 8 ERC/DRC + live `ngspice-47` PCB-SIM + `azonenberg/pcb-checklist` | `100 × 70 mm` 4L RO4350B / Isola 370HR ENIG Rev 1.1 (`102,395 B <= 100 KiB`, `89` populated BOM parts `$71.17` + `1` DNP bare-pad `TP1`, `0` opens/shorts incl. NC/FID/pad-pad, `0.1534 mm` min Cu clr, `0.0408 mm` Dijkstra `UA0/UA1` diff skew, `11` L2/L3 keepouts incl. full-length SMA antipads, `T1` core cutout & `MH1–MH4` inner keepouts, `0` chirality/silkscreen collisions, `21/21` DRC, `7/7` ERC + `8/8` DRC mutations); `7/7` PCB-SIM blocks (`-12 V` blocked `34 pA`, local-`SNS` `VDPWR=1.1974 V` / `1.0775 V`, `JP2`-open `1.5 s` startup `0` overshoot / `4.782 mV` sleep shunt, `VD_PG`-gated `0.0 mV` back-powering, `|Z_PDN|<=0.105 Ω`, `0.9000 V` `VREF` `PM=88.1° / min=37.4°` at real `R_O=90 Ω`, `50 Ω` `TC1-1T+` balun+AAF `20.8 MHz` & `BAT54SDW` clamp `<=1.22 V` / `0 mV` `VDPWR` pump, `ATEST` `30.5 MHz`, `J6` `100 MHz +10 dBm` AC-coupled clock); **`132/132` `azonenberg/pcb-checklist`** (`108 PASS`, `17 N/A`, `7 PRE_FAB_SIGNOFF`, **`0 FAIL`**) — see [`docs/tt27a_eval_pcb_design.md`](docs/tt27a_eval_pcb_design.md) |

---

## 3. Pinout & 24-Bit SPI CSR Contract

### Analog Pins (`ua[0..5]`, South Edge, Metal4 `X = 189.54 − 24.48·i`)

| Pin | Net | Function & Electrical Notes |
| :--- | :--- | :--- |
| `ua[0]` | `vin_p` | Positive differential ADC input (`V_cm = 0.40 V`, `0.075–0.725 V` input window; widened `0.90 µm` M3 bus; external TT mux `-3 dB` pole `~15–35 MHz`, on-die front-end `-3 dB` BW `2.061 GHz`) |
| `ua[1]` | `vin_n` | Negative differential ADC input (paired with `ua[0]`, `0.90 µm` M3 bus) |
| `ua[2]` | `vref` | External `0.90 V` CDAC reference (widened `1.60 µm` South M3 + `3.20 µm` inter-row M4/M3 super-trunk to `9.4 pF` `sg13_hv_nmos` MOSCAP + `Xmp_damp` PMOS triode damping; `< 0.5 nA` support DC leakage) |
| `ua[3]` | `rc_in` | Direct input to `ua[3] -> ua[5]` TT analog-mux RC-pole characterization hook (M2 South route) |
| `ua[4]` | `atest` | 4:1 analog test mux (`00` Hi-Z — strictly forced Hi-Z in both RTL and `analog_support_dig` when `ena = 0`; `01` `vref` sense; `10` `VDPWR` Kelvin tap; `11` ETS `v_hold`) |
| `ua[5]` | `rc_out` | Output of matched pass-gate + `116 fF` MOM RC-pole test hook (`1.337 ns` intrinsic `10–90%` step) |

### Digital Pins (`ui_in`, `uo_out`, `uio`)

- `ui_in[0]` = `spi_cs_n`, `ui_in[1]` = `spi_sclk` (Mode-0, `<= 10 MHz` on TT mux; clockless SPI reads work with `clk = 0`; SPI writes blocked when `ena = 0`), `ui_in[2]` = `spi_mosi`
- `ui_in[3]` = `ext_clk` (external SAR bank clock when `sel_ro = 0`, bounded `<= 2.50 ns` pass-through), `ui_in[4]` = `ext_trig` (3-FF synchronized external ETS trigger), `ui_in[5]` = `ext_burst_arm` (independent 3-FF edge-detected burst arm), `ui_in[6]` = `mode_8b` override, `ui_in[7]` = `mode_1x` override
- `uo_out[0]` = `spi_miso`, `uo_out[1]` = `burst_done`, `uo_out[2]` = `|s_eoc`, `uo_out[3]` = `clk_div16` monitor, `uo_out[7:4]` = live `st2_code[9:6]`
- `uio_out[7:0]` = live `st2_code[7:0]` (`uio_oe = 8'hFF` when `ena = 1`, `8'h00` when `ena = 0`; all `ana_*` control outputs forced `0` when `ena = 0`)

### 24-Bit SPI Mode-0 CSR Map (`{WR[23], ADDR[22:16], DATA[15:0]}`)

| Addr | Name | Access | Reset / Description |
| :--- | :--- | :---: | :--- |
| `0x00` | `CHIP_ID` | R | **`0x27AD`** (clockless; readable with `clk = 0`) |
| `0x01` | `ALIVE_MAGIC` | R | **`0xA55A`** (clockless; readable with `clk = 0`) |
| `0x02` | `CTRL` | R/W | `0x0080`: `[0]=adc_run`, `[1]=mode_8b`, `[2]=mode_1x`, `[3]=sel_ro`, `[6:4]=ro_trim`, `[7]=cal_en`, `[8]=ets_en`, `[13:9]=vernier[4:0]`, `[15:14]=atest_sel` |
| `0x03` | `CMD` | R/W | `0x0000`: `[0]=burst_arm`, `[1]=pack_8b` (`0`: `256×10b`, `1`: `512×8b`), `[2]=snap_freeze`, `[3]=ets_fire_tog`, `[4]=acc_en`, `[6]=eoc_clr`, `[9:8]=acc_slice` |
| `0x04`–`0x07` | `OFF_S0`..`OFF_S3` | R/W | 8-bit signed per-slice offset trim (sign-extended on readback) |
| `0x08`–`0x0B` | `GERR_S0`..`GERR_S3` | R/W | 5-bit sign-magnitude (`[4]=sign`, `[3:0]=mag`) shift-add per-slice gain trim (`1.0 ± mag/256`, `±5.86%` in `0.39%` steps) |
| `0x0C` | `SNAP_STATUS` | R | Atomic snapshot: `{2'b00, burst_wr_addr[7:0], eoc_s2[3:0], burst_busy, burst_done}` |
| `0x0D` | `SNAP_EOC_TELEM` | R | Atomic snapshot: `{eoc_dur_max[3:0], eoc_dur_min[3:0], eoc_miss_cnt[7:0]}` |
| `0x0E` | `SNAP_RO_FREQ` | R | Gated ring-oscillator `ro_fast / 64` (`clk_m / 16`) pulse count per `256` `clk` cycles (`15–22` counts at `83.33 MHz` `clk`) |
| `0x0F` | `SNAP_CAL_ACC` | R | Overflow-free 17-bit signed 64-sample DC offset accumulator (latches `sum[16:1]` on sample 64 for slice `CMD[9:8]`) |
| `0x10` | `SRAM_RD_ADDR` | R/W | `256×16` SRAM read pointer (write prefetches word into `SRAM_RD_DATA` when `!burst_busy`) |
| `0x11` | `SRAM_RD_DATA` | R | Anti-tearing SRAM read data (read auto-increments `SRAM_RD_ADDR` when `!burst_busy` and prefetches next word) |

---

## 4. Verification Scope, Caveats & Remaining Tape-Out Items

1. **Thin-Oxide `|V_GB|` in Strong Inversion & HV Cascode Turn-Off (`boot_sw_1v2`):** Because `ihp-sg13cmos5l` has no deep N-well, `Xmn_sw` and `Xmn_vin` (`sg13_lv_nmos`) tie their bulk to `VSS = 0 V`. While in-channel oxide voltages stay strictly within `1.32 V` across all 5 corners (`|V_GS, V_DS, V_GD| <= 1.165 V` TT / `1.278 V` FF `1.32 V`), gate-to-substrate `|V_GB|` reaches `1.694 V` (TT) and `1.787 V` (FF `1.32 V`) during strong-inversion track at `Vin = 0.725 V` (where the inverted channel shields the thin gate oxide). In addition, `Xmp_p1` is gated by `clk` (`V_SG = 0.48 V` subthreshold at `Vin = 0.725 V`, harmless for `<= 9 ns` track pulses but droops `C_boot` at `< 1 MHz` clock rates), and thick-oxide `Xmn_cas` (`0.38–0.50 V` overdrive) limits high-`fin` dynamic SAR ENOB (`6.76 b` @ `62.1 MHz` → `4.59 b` @ `510.1 MHz`). Foundry reliability waiver (or HV switch migration) and wider `Xmn_cas`/`Xmn_dis` are planned for Rev5 tape-out.
2. **Digital Capture Rate & Per-Slice `s_eoc` Shadow Capture:** `dig_backend` (`v15_rev4`, `307.2 × 295.2 µm`) closes 3-corner `±5%` OCV timing at `83.33 MHz` (`12.0 ns`; SS `86.22 MHz`, TT `134.55 MHz`, FF `201.52 MHz`). Per-slice `posedge s_eoc[0..3]`-clocked 12-bit shadow capture registers (`eoc_cap_d0..3`) + toggle-CDC handoff (`eoc_cap_tog0..3`) + rotating `rr_ptr` 4-bit sticky `eoc_pend[3:0]` queue hold each completed SAR word static across the entire next `T_slice` (`35–71 ns`) even when `s_eoc` pulses are `< T_clk` (`5 ns` verified across all 3 SDF GLS corners with immediate `12'h000` track wipe). Sustainable continuous capture is `F_s,agg <= F_clk` (`83.33 MS/s` SS, up to `112 MS/s` in TT silicon at `clk >= 115 MHz`).
3. **ETS Unbuffered `35 fF` `v_hold` Off-Chip Readout & Code-Dependent Loading (`tt27a_analog_support`):**
   - `v_hold` (`Xc_hold ≈ 35 fF`) currently connects to `ua[4]` (`atest`) through a passive transmission gate (`Xtg_hold`) with no unity-gain source follower; internal `atest` wire capacitance alone attenuates `v_hold` by `-30%` (`125.9–363.9 mV` isolated vs `84.4–259.9 mV` with `atest_sel = 2'b11`), and an external `3–10 pF` `ua[4]` load would cause `> 100×` capacitive division. Adding an on-chip PMOS source follower (or internal mux into Slice 0's CDAC) is required before bench ETS readout on Rev5 silicon.
   - `v_step_mon` exhibits code-dependent `10–90%` risetime (`156.0 ps` at code 0 to `442.0 ps` at code 31) due to `C_boot` (`245 fF`) loading while tracking, `boot_vg_max = 1.104 V` captures `238.0 mV` of the `694.3 mV` step (`0.94 GHz` on `t_vg_fall`, `0.62 GHz` slope-equiv, or `236.5 ps` `tr` / `0.57 GHz` slope-equiv on the `t_strobe` axis due to a `+121.3 ps` step-kick crossing shift between codes 7 and 8), and ETS was verified in TT RC-PEX only (add a smaller isolated ETS sampler + coarse PVT delay tap for Rev5).
4. **4× Interleaved Aperture Skew & Top-Row `vin_n` Riser Asymmetry:** The digital backend calibrates per-slice offset and gain, not timing/aperture skew. Synthesized `ph0..ph3` decode logic in `analog_support_dig` shows `[12.39, 10.75, 10.86, 11.09]%` duty spread (`~260 ps` width delta at `250 MHz`), top-level `ph0..3` wire lengths vary (`243–685 µm`, modeled ideal in `m3_verify_4x_rcpex_bank.py`), and top-row Slices 2/3 route `vin_n` across a `0.30 µm` M3 bridge (`~112 Ω` vs `~57 Ω` on `vin_p`). Replacing behavioral `ph0..3` with matched structural gates and widening the top-row `vin_n` bridge is planned for Rev5.
5. **Magic `cap_cmomi` Blackboxing, PDK Model Status & Substrate Extraction (`sim/sg13cmos5l_pex.py`):**
   - IHP's `ihp-sg13cmos5l` `cap_cmomi.lib` notes `"APPROXIMATE MODEL -- NOT YET VALIDATED ON ihp-sg13cmos5l SILICON"` (`0` modeled MC/corner cap variation; `sg13cmos5l_pex.py` scales wire `Cpex` by `×1.20/×0.80` while `cap_cmomi` stays `1.00×`).
   - Magic extracts full M1–M4 wire R/C around blackboxed 2-terminal `cap_cmomi` cells (`0` Magic errors) with `pwell/digisub` flattened to `1 mΩ/sq`, omitting MOM-to-substrate capacitance under `2×2 µm` fingers and substrate bounce; 3D EM extraction of a CDAC sub-array is recommended prior to tape-out.
6. **Pre-Fill Density Audit, Top-Level LVS, Analog Shuttle LEF & SRAM Corner Mapping:**
   - Standalone `density.drc` on the unfilled tile reports `7` global min-density flags (`AFil.g, GFil.g, M1.j, M2.j, M3.j, M4.j, TM1.c`), expected prior to shuttle-level CMP dummy fill (`TM1.c` is `0%` by TT27a rule; add `NO_MET_FILL` keepouts over `cap_cmomi` before shuttle fill).
   - Strict flat KLayout LVS passes on `sar_async_slice_1v2` and `tt27a_analog_support` (note: `sar_logic_slice.v` has 1-inverter EOC halt margin under unconstrained async PnR; adding 2 inverters is recommended for Rev5); `dig_backend` passes `0` KLayout DRC and 3-corner SDF GLS, and full-chip connectivity (`126/126` nets, `284/284` probes, `0` opens/shorts) passes `LayoutToNetlist`, while full-chip hierarchical transistor LVS (incl. SRAM CDL) and dynamic SRAM IR-drop analysis remain pre-shuttle items.
   - `tt_um_tt27a_fast_adc.lef` includes `59` `OBS LAYER Metal4` rectangles and the 43 digital + 10 PG pins required by `ihp_tt_block_4x2_pgvdd.def` (`precheck_pin_check.py`: `0` errors); `ua[0..5]` are pure `Metal4` in `Y = 0..1.0 µm` (with `V3`/`V2` shifted north to `Y = 1.35 µm`), carved out of `OBS LAYER Metal4` by `0.25 µm`, and `EMIT_ANALOG_LEF_PINS=1` in `build_tt27a_top.py` emits `PIN ua[0..5]` for the TT27a analog DEF template.
   - `pnr/dig_backend/config.json` maps the foundry's `-55 °C` fast SRAM Liberty view (`RM_IHPSG13_1P_256x16_c2_bm_bist_fast_1p32V_m55C.lib`) onto the `-40 °C` fast corner (only fast SRAM view shipped in `ihp-sg13cmos5l`).
7. **OpenSTA `max_fanout` & Icarus SDF GLS Scope:** `sg13cmos5l_stdcell` sets Liberty `default_max_fanout = 8` while OpenROAD CTS clusters up to `16` sinks per leaf clock buffer (`20` flagged clock-buffer pins across all 3 corners; all `20` have `0` slew and `0` capacitance violations). Icarus Verilog `13.0` annotates `2,795` stdcells, `5,881` unconditional `IOPATH`s, and `6,001` scalar `INTERCONNECT` delays (`-Tmax` slow / `-Ttyp` typ / `-Tmin` fast, `0` SDF errors), skips `2,901` conditional `IOPATH`s, `474` bus/escaped interconnects, and `1` SRAM `CELL` block, and treats `$setuphold`/`$recrem` as no-ops; full setup/hold/recovery/removal and SRAM timing are signed off by OpenSTA 3-corner `±5%` OCV.
8. **Standby Leakage vs. Temperature & External `ua[]` Mux:** Full 5-macro `ena = 0` leakage is `0.478 µA < 1.0 µA` at `27 °C` TT (`0.045 µA` support alone; `0.292 µA` pre-layout 4× bank) and rises to `41.40 µA` at `125 °C` FF (`0.13 µm` thin-oxide `I_off`). External `ua[0..5]` pins traverse TT `~300–400 Ω` analog switches (`~15–35 MHz` external pole; `100 mV` shared `VREF` droop at `4× 100 MS/s` vs `40.8 mV` with low-Z `25 Ω` `VREF`).

---

## 5. Toolchain Versions, Environment & Reproduction

| Tool / PDK | Verified Version | Purpose |
| :--- | :--- | :--- |
| **IHP SG13CMOS5L PDK** | `ihp-sg13cmos5l` (`sg13cmos5l_stdcell`, `sg13cmos5l_sram`, `cap_cmomi`, `PSP 103.6`) | MOSFET/resistor/MOM models, PyCells, maximal/antenna/density DRC, flat LVS, Liberty |
| **`ngspice` & `openvaf`** | `ngspice-47` (`psp103.osdi`, `r3_cmc.osdi`, `cap_cmomi.osdi`, KLU; compiled via `openvaf-r` / `openvaf-compile-va.sh` on fresh checkouts) | Pre-layout PVT/MC and post-layout Magic RC-PEX PVT, FFT, high-`fin`, ETS, & 5-macro 4× bank |
| **LibreLane DevShell** | `LibreLane 3.0.17`, `KLayout 0.30.7`, `Magic 8.3.623`, `Yosys 0.62`, `OpenROAD`, `OpenSTA 2.7.0`, `Verilator 5.044`, `Icarus Verilog 13.0` | Digital PnR, 3-corner OCV STA, SDF GLS, procedural GDS/LEF build, DRC/LVS, & Magic RC-PEX |
| **Python Environments** | `PYTHON_AMS` (`numpy`, `matplotlib`) and `PYTHON_EM` (`gdstk` for `precheck_pin_check.py`) | Simulation orchestration, analysis, plotting, precheck, & reproducibility audit |

### Environment Variables

```bash
export PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"                                  # Contains ihp-sg13cmos5l/ (or PDK root itself)
export NGSPICE="${NGSPICE:-$HOME/.local/eda/ngspice/bin/ngspice}"                    # ngspice-47 binary
export OSDI_DIR="${OSDI_DIR:-$PDK_ROOT/ihp-sg13cmos5l/libs.tech/ngspice/osdi}"       # Directory containing *.osdi libraries
export EDA_SHELL="${EDA_SHELL:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}" # DevShell wrapper (or empty if on PATH)
export PYTHON_AMS="${PYTHON_AMS:-$HOME/.mamba/envs/ams/bin/python}"                  # Python with numpy/matplotlib
export PYTHON_EM="${PYTHON_EM:-$HOME/.mamba/envs/em/bin/python}"                     # Python with gdstk
```

### Unified Runner (`scripts/reproduce_all.sh`) & Bring-Up CLI

```bash
# Fast portability, Doc<->RTL<->Layout consistency (+7/7 mutation gate), Verilator lint, JSON audit & live RTL co-sim (~10 s):
./scripts/reproduce_all.sh --quick

# Automated 9-gate repository hygiene & isolated STAGING_FILES-only clone smoke audit:
python3 scripts/verify_reproducibility.py

# Host SPI bring-up CLI (live Icarus RTL co-sim self-test or real FT232H hardware, <= 10 MHz cap enforced):
python3 scripts/tt27a_adc_bringup.py --self-test
python3 scripts/tt27a_adc_bringup.py --backend ftdi --spi-hz 4000000

# Companion 4-layer KiCad 8 evaluation PCB generation, ERC/DRC, live ngspice-47 PCB-SIM & 132-item checklist audit (~25 s):
./scripts/reproduce_all.sh --pcb

# Stage-by-stage or full end-to-end rebuild (note: --rtl and --layout require --pnr outputs first):
./scripts/reproduce_all.sh --pnr --layout --rcpex --rtl --pcb --figures --quick
./scripts/reproduce_all.sh --all
```

### Primary Result JSON → Generator Script Mapping

| Authoritative JSON / Deliverable | Generator Command |
| :--- | :--- |
| `sim/results/m1a_block_char.json` | `$PYTHON_AMS sim/m1_char_blocks.py` |
| `sim/results/m1_sar_slice_signoff.json` | `$PYTHON_AMS sim/m1_verify_sar_slice.py` |
| `sim/results/m2_slice_rcpex_signoff.json` | `$PYTHON_AMS sim/m2_rev2_signoff.py` |
| `sim/results/m2_rcpex_highfin_signoff.json` | `$PYTHON_AMS sim/m2_rcpex_highfin_sweep.py` |
| `sim/results/m3_ti_bank_edge_signoff.json` | `$PYTHON_AMS sim/m3_verify_ti_and_edge.py && $PYTHON_AMS sim/m3b_verify_vref_damp_and_idle.py` |
| `sim/results/m3_analog_support_rcpex_signoff.json` | `$PYTHON_AMS sim/m3_verify_analog_support_rcpex.py` |
| `sim/results/m3_ets_rcpex_32code.json` | `$PYTHON_AMS sim/m3_ets_rcpex_32code.py` |
| `sim/results/m3_4x_rcpex_bank_signoff.json` | `$PYTHON_AMS sim/m3_verify_4x_rcpex_bank.py` |
| `sim/results/m4_rtl_pnr_gls_signoff.json` | `$PYTHON_AMS sim/run_rtl_and_gls_signoff.py` |
| `sim/results/m5_bringup_cosim_signoff.json` | `$PYTHON_AMS scripts/tt27a_adc_bringup.py --self-test` |
| `sim/results/doc_rtl_cdl_consistency.json` | `$PYTHON_AMS sim/verify_doc_rtl_cdl_consistency.py --run-mutation-tests` |
| `sim/results/reproducibility_audit.json` | `$PYTHON_AMS scripts/verify_reproducibility.py` |
| `layout/sar_slice_build_summary.json` | `$EDA_SHELL klayout -zz -r layout/build_sar_slice_hybrid.py` |
| `layout/analog_support_build_summary.json` | `$EDA_SHELL klayout -zz -r layout/build_analog_support_hybrid.py` |
| `layout/tt27a_top_summary.json` + `layout/tt_um_tt27a_fast_adc.lef` | `$EDA_SHELL klayout -zz -r layout/build_tt27a_top.py` |
| `layout/tt27a_top_connectivity.json` | `$EDA_SHELL klayout -zz -r layout/verify_tt27a_top_connectivity.py` |
| `eval_pcb/tt27a_eval_carrier/tt27a_eval_erc_report.json` + `tt27a_eval_stackup.json` + `tt27a_eval_bom.csv` + `*.kicad_sch` | `$PYTHON_AMS eval_pcb/gen_tt27a_eval_kicad.py` |
| `eval_pcb/tt27a_eval_carrier/tt27a_eval_carrier.kicad_pcb` + `tt27a_eval_drc_report.json` | `$PYTHON_AMS eval_pcb/gen_tt27a_eval_pcb.py` |
| `sim/results/tt27a_eval_pcb_sim.json` | `$PYTHON_AMS eval_pcb/verify_tt27a_pcb_sim.py` |
| `eval_pcb/tt27a_eval_carrier/azonenberg_checklist_audit.json` | `$PYTHON_AMS eval_pcb/audit_azonenberg_checklist.py` |

Detailed engineering signoff analysis and SHA-256 provenance are in [`docs/tt27a_fast_adc_signoff_report.md`](docs/tt27a_fast_adc_signoff_report.md) and [`docs/tt27a_eval_pcb_design.md`](docs/tt27a_eval_pcb_design.md).

---

## 6. AI-Assistance Disclosure (`CONTRIBUTING.md`)

Portions of the Verilog RTL (`rtl/`, `pnr/{sar_logic_slice,analog_support_dig}/`), SPICE netlists (`spice/`), KLayout procedural layout builders (`layout/`), procedural KiCad 8 evaluation PCB generators and verifiers (`eval_pcb/`), verification and plotting scripts (`sim/`, `scripts/`), and this documentation (`README.md`, `docs/tt27a_fast_adc_signoff_report.md`, `docs/tt27a_eval_pcb_design.md`) were drafted and iterated with AI assistance (Jetski with Google Gemini models, including independent adversarial review passes) under human direction. All electrical, physical, timing, and software claims in this package were mechanically verified by executing local open-source EDA tools (`ngspice-47`, `Verilator 5.044`, `Icarus Verilog 13.0`, `LibreLane 3.0.17` / `OpenROAD` / `OpenSTA 2.7.0`, `Magic 8.3.623` RC-PEX, `KLayout 0.30.7` maximal DRC / antenna / density / flat LVS / `LayoutToNetlist`, and `precheck_pin_check.py`) against the `ihp-sg13cmos5l` foundry PDK.
