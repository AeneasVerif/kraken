# TT27a Fast ADC (`tt_um_tt27a_fast_adc`) — Rev4 Pre-Silicon Engineering Signoff Report

**Target Process & Tile:** IHP `ihp-sg13cmos5l` (5-metal pure CMOS: **0 HBTs, 0 MIM capacitors, 0 `TopMetal1`**), Official Tiny Tapeout `4×2` tile (`854.40 × 313.74 µm = 0.26806 mm²`)
**Revision:** **Rev4B** (Cross-interlocked NAND3 mutual-exclusion + 4-inv glitch-free EOC SAR logic `v6_rev4`, `Xmp_damp` PMOS triode `VREF` damping + `ph_armed` precharge guard + `ena`-gated `atest_en` + rebalanced thermometer-MSB vernier + `500 MHz ro_fast` OCV-closed `analog_support_dig` `v4_rev4`, Rev4B `v15_rev4` digital backend with per-slice `s_eoc`-clocked shadow capture & toggle-CDC / `9/8` split-CDAC decoder / `raw_u10` saturation / rotating 4-bit sticky `eoc_pend` queue / strict `ena=0` gating / `-Tmax`/`-Ttyp`/`-Tmin` SDF GLS, widened South buses + `3.20 µm` inter-row `VREF` super-trunk + pure-`Metal4` `ua[0..5]` pads + `59` `OBS LAYER Metal4` rectangles in LEF)
**Verification Tools:** `ngspice-47` (`psp103`, `r3_cmc`, `cap_cmomi` OSDI, KLU, `method=trap`, `reltol=1e-4`), KLayout (`sg13cmos5l_maximal.drc`, `antenna.drc`, `density.drc`, flat LVS, 3D `LayoutToNetlist`), Magic RC-PEX (`×1.58R/×1.20C` slow-hot & `×0.64R/×0.80C` fast-cold), Official TT27a `precheck_pin_check.py`, LibreLane 3.0.17 + OpenSTA (`±5%` OCV), Verilator 5.044, Icarus Verilog 13.0.

> **Pre-Silicon & AI Disclosure (`CONTRIBUTING.md`):** This report summarizes pre-silicon open-source EDA simulation and physical verification results; no silicon has been fabricated yet. Prose and verification scripts were drafted with AI assistance (Jetski / Google Gemini models, refined via adversarial review) under human direction and verified mechanically against local `ihp-sg13cmos5l` PDK simulations and checks.
>
> **Figure Regeneration:** Analytical figures (`docs/img/fig1..fig7_*.png`) regenerate directly from committed `sim/results/*.json` via `$PYTHON_AMS sim/generate_report_figures.py`; all 7 analytical figures plus the 4 KLayout layout renders (`docs/img/layout_*.png`) regenerate via `./scripts/reproduce_all.sh --pnr --layout --figures`.

---

## 1. Executive Signoff Summary (Rev3F → Rev4 Progression)

| Signoff Gate | Rev3F Baseline | **Rev4 Final Verified Result** | Evidence File |
| :--- | :--- | :--- | :--- |
| **TT27a `precheck_pin_check.py`** | PASSED (`0` err, no M4 OBS) | **PASSED (`0` err)**: `43` N dig, `6` S `ua[0..5]` (pure `Metal4` in `Y=0..1.0 µm`, `V3` at `1.35 µm`), `10` M4 `VDPWR`/`VGND` stripes, **`59` `OBS LAYER Metal4` rects**, `30/30` whitelisted layers, **`0` `TopMetal1`** | `layout/tt27a_top_summary.json` |
| **Full-Chip 3D Connectivity** | `126/126` (`0` open/short) | **`126/126` nets, `284/284` probes, `0` missing, `0` opens, `0` shorts** (incl. `3.20 µm` inter-row `vref` super-trunk & widened `vin`/`VDPWR`/`VGND`) | `layout/tt27a_top_connectivity.json` |
| **Deep DRC, Antenna & Density** | `0` DRC / `0` ant (density unrun) | **`0` `sg13cmos5l_maximal.drc` errors**, **`0` `antenna.drc` violations**; standalone `density.drc`: `7` pre-foundry-fill global min-density items (`AFil.g, GFil.g, M1..4.j, TM1.c`) | `scripts/reproduce_all.sh --layout` |
| **Strict Flat LVS (`top_lvl_pins`)** | Match (2/2) | **Match (`sar_async_slice_1v2` incl. `57` decap cells & `tt27a_analog_support` incl. `Xmp_damp` PMOS)** | `layout/*_hybrid.cdl` |
| **Bootstrap Full 6-Pair SOA** | `|V_GS,V_DS,V_GD|` only (`V_GB` omitted) | In-channel `|V_GS, V_DS, V_GD|`: **`1.165 V` TT / `1.278 V` FF `<= 1.32 V`**; strong-inversion **`|V_GB| = 1.694 V` TT / `1.787 V` FF** (foundry waiver/HV-switch required); `|V_SB, V_DB| = 0.740 V` | `sim/results/m2_slice_rcpex_signoff.json` |
| **CDAC Top-Plate Symmetry (RC-PEX)** | `28.58 vs 29.12 fF` (`0.54 fF` Δ) | **`28.58 vs 29.12 fF` (`0.54 fF` Δ)**; `vlsb`: **`15.16 vs 16.17 fF` (`1.01 fF` Δ)** *(wire R/C around blackboxed `cap_cmomi`)* | `layout/pex/sar_async_slice_1v2_rc_nominal.spice` |
| **1× SAR Speed & Energy (RC-PEX)** | `36.9 / 43.2 MS/s` TT (`41.4 pJ`) | **`33.2 / 39.3 MS/s` TT (`41.6 / 35.1 pJ`)**; SS `1.14V ×1.58R`: **`21.8 / 25.9 MS/s`**; SS `1.08V ×1.58R`: **`19.2 / 22.6 MS/s`**; FF `1.26V ×0.64R`: **`51.1 / 60.3 MS/s`** *(with 4-inv glitch-free EOC + NAND3 mutual exclusion)* | `sim/results/m2_slice_rcpex_signoff.json` |
| **1× SAR 10b FFT (TT & SS `1.08 V`)** | TT `8.27 b`, SS `1.14 V` `6.77 b` (`1.08 V` unrun) | **TT `1.20 V`: `8.44 b` raw / `8.63 b` 1-param cal** (`53.73 dB` SNDR, `60.76 dB` SFDR); **SS `1.14 V`: `8.32 b` raw / `8.46 b` cal (`+1.55 b`!)**; **SS `1.08 V`: `8.23 b` raw / `8.32 b` cal** | `sim/results/m2_slice_rcpex_signoff.json` |
| **1× SAR 8b FFT Linearity (RC-PEX)** | `7.73 b` raw / `7.88 b` cal | **`7.59 b` raw / `7.89 b` 1-param bridge cal** (`α=0.858`, `49.25 dB` SNDR, `55.45 dB` SFDR) | `sim/results/m2_slice_rcpex_signoff.json` |
| **On-Die SAR Track-Mode `-3 dB` BW** | `2.055 GHz` | **`2.061 GHz` (`2,060.8 MHz`)**; sub-sampling raw ENOB: `8.44 b` (`6.1 MHz`) → `6.76 b` (`62.1 MHz`) → `6.45 b` (`146.1 MHz`) → `5.46 b` (`286.1 MHz`) → `4.59 b` (`510.1 MHz`) | `sim/results/m2_rcpex_highfin_signoff.json` |
| **On-Die ETS & 5b Vernier (RC-PEX)** | `max|DNL| = 0.908 LSB`, `1.743` INL | **`100%` monotonic vernier** (`310.69 ps`, `10.02 ps/LSB`, **`max|DNL| = 0.678 LSB`**, `max|INL| = 1.562 LSB`), `0.09 mV` step overshoot (`156–442 ps` loading), **`100%` monotonic `v_hold`** (`125.9 → 363.9 mV`, captured BW `0.94 / 0.62 GHz`) | `sim/results/m3_ets_rcpex_32code.json` |
| **4× Simultaneous RC-PEX Bank** | Ideal zero-ohm buses; Slice 0 cold-start err; `Xmn_damp` cutoff | **5-macro RC-PEX + top-level M3/M4 bus R + `Xmp_damp` PMOS + `ph_armed`**: `3.53–3.68 mW`, `4/4` EOC, **Slice 0 cold-start fixed (`max |err| = 12.16 mV` low-Z 10b)**, TT `ua[]` `VREF` ripple `-27%` (`77.7 mVpp`), `0.478 µA` TT / `41.40 µA` FF125C idle | `sim/results/m3_4x_rcpex_bank_signoff.json` |
| **Digital Backend + `256×16` SRAM** | `v14_rev3` (`-Ttyp` min-in-slow SDF; unlatched `s*_d` CDC) | **`v15_rev4` (`307.2×295.2 µm` + per-slice `s_eoc` shadow capture)**: **`0` KLayout DRC/TrDRC/ant/TM1**, **`0` setup/hold/rec/rem/cap/slew viols** (`clk` Fmax `86.22 / 134.55 / 201.52 MHz`, `ext_clk` `1.209 / 0.759 / 0.488 ns`), **3/3 `-Tmax`/`-Ttyp`/`-Tmin` SDF GLS PASS (`2,795` stdcells, `5,881` `IOPATH`s, `6,001` scalar ICs, `0` SDF err, 5 ns short-pulse EOC + track wipe)** | `sim/results/m4_rtl_pnr_gls_signoff.json` |
| **Host SPI Bring-Up CLI Co-Sim** | `ana_vernier=27` at `ena=0` | **Live `IverilogPipeTransport` PASS**: `0x27AD`/`0xA55A`, `10 MHz` cap enforced, RO `/64` `22 > 15`, `+24.98 dB` SFDR boost (`7.83 b` ENOB), strict `ena=0` (`ana_vernier=0`, `ana_atest_sel=0`, `uio_oe=0`) | `sim/results/m5_bringup_cosim_signoff.json` |

---

## 2. Full-Chip Floorplan & Physical Architecture (Rev4)

The official Tiny Tapeout `4×2` tile (`854.40 × 313.74 µm = 0.26806 mm²`) integrates three physical blocks strictly on `Metal1`–`Metal4` (**`0` `TopMetal1`**, `0` forbidden layers):

- **West (`X = 0.00..307.20`, `Y = 9.30..304.50`, MY):** `tt_um_tt27a_fast_adc_dig` (`v15_rev4`, `307.2 × 295.2 µm = 0.09069 mm²`) housing the real `RM_IHPSG13_1P_256x16_c2_bm_bist` SRAM (`236.8 × 118.78 µm`) with `16` `VDD!↔VDDARRAY!` M4 bridges and `20` `VDPWR` + `20` `VGND` drops stitched directly to dual-sided M3 power trunks (`Y_VGND_W = 7.35`, `Y_VDPWR_W = 8.55`).
- **Center (`X = 313.60..426.70`, `Y = 10.20..301.31`):** Rev4 `tt27a_analog_support` (`113.10 × 291.11 µm = 0.03292 mm²`) housing the `9.4 pF` thick-oxide `sg13_hv_nmos` MOSCAP `VREF` decoupling bank (`70× 16u/2u/ng8`) with Rev4 `Xmp_damp` PMOS triode damping (`sg13_lv_pmos w=96u l=0.13u ng=32`, gate=`VSS`, bulk=`VDD` → `V_SG = 0.90 V >> |V_thp|`, ~10 Ω linear triode across PVT), gated 7-stage varactor ring oscillator (`313.4–474.1 MHz` raw), `ph_armed` 4-phase zero-overlap clock generator (`analog_support_dig` `v4_rev4`, closing `500 MHz ro_fast` + `250 MHz ro_d2` + `125 MHz ro_clk`/`ext_clk` OCV STA), rebalanced thermometer-MSB 5-bit vernier + pre-boot ETS sampler, and `ena`-gated `ua[4]` ATEST / `ua[3]→ua[5]` RC-pole hooks.
- **East (`X = 428.80..854.32`, `Y = 7.00..311.80`):** 2×2 array of `4×` Rev4 `sar_async_slice_1v2` slices (`212.52 × 146.48 µm = 0.03113 mm²` each; `0.12452 mm²` total) lifted to `Y = 7.00 µm` to accommodate widened South low-R M3 buses (`VDPWR`/`VGND` `0.80 µm`, `vin_p`/`vin_n` `0.90 µm`, `vref` `1.60 µm`, `ua[3..5]` on M2) PLUS a **`3.20 µm`-wide inter-row M4/M3 `vref` super-trunk at `Y = 157.80 µm`** cutting decap-to-slice `VREF` resistance `19×` (`~120 Ω → ~3.2 Ω/column`).

> **Figure — Full TT27a 4×2 Rev4 Top-Level Layout:** `docs/img/layout_tt_um_tt27a_fast_adc_top.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

> **Figure — Rev4 SAR Slice Layout:** `docs/img/layout_sar_async_slice_1v2.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

> **Figure — Rev4 Analog Support Layout:** `docs/img/layout_tt27a_analog_support.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

> **Figure — Digital Backend v15_rev4 Layout with 256×16 SRAM:** `docs/img/layout_tt_um_tt27a_fast_adc_dig.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

---

## 3. Milestone 1 & 2 — Rev4 SAR Slice Physics, Speed, Linearity & Full 6-Pair SOA

### 3.1 Rev4 SAR Logic Closure (`+1.55 b` SS Slow-Hot Linearity Boost)

Rev4 upgraded `sar_logic_slice` (`v6_rev4`, `330` cells incl. `57` `sg13cmos5l_decap_4/8` MOSCAPs) with two critical circuit fixes that eliminated slow-hot metastability and post-EOC comparator re-triggering:
1. **Cross-interlocked `sg13cmos5l_nand3_1` mutual exclusion (`u_nand_sp`/`u_nand_sn`):** Gating each bit latch's set pulse by the complementary `q_n_b`/`q_p_b` prevents simultaneous `q_p = q_n = 1` capture when `comp_dt_1v2` common-mode dips during small-signal metastability.
2. **4-inverter matched delay (`sr_d1..sr_d4`) before `u_nand_cc`:** Ensures `eoc_b` (5 gates from `rdy_b`) strictly beats `sr_d4` (6 gates from `rdy_b`), eliminating the phantom 3-gate `comp_clk` glitch at EOC.

Combined with Rev3's direct zero-spine `vtop_p/vtop_n` M3→M4 risers (`28.58 vs 29.12 fF`, `0.54 fF` P/N delta), 11 local `BOOT_COMP` M3 bridges, and MY-mirrored `Xdacn` (`vlsb` `15.16 vs 16.17 fF`), Rev4 boosts slow-hot `SS 1.14 V ×1.58R` raw ENOB by **`+1.55 bits`** (`6.77 b → 8.32 b`) and achieves **`8.23 b` raw ENOB** even at worst-case **`SS 1.08 V / 125 °C / ×1.58R / ×1.20C`**!

### 3.2 Full 6-Terminal-Pair Bootstrap Switch SOA Audit (`boot_sw_1v2`)

| Corner (`Vin = 0.075 / 0.725 V`) | In-Channel `|V_GS, V_DS, V_GD|` | Strong-Inversion `|V_GB|` *(Waiver Req.)* | `|V_SB, V_DB|` | HV `sg13_hv` Max (`<= 3.30 V`) |
| :--- | :---: | :---: | :---: | :---: |
| `SS 125 °C / 1.08 V` | `1.0513 V` (`<= 1.32 V`) | `1.5543 V` | `0.7401 V` | `1.5775 V` |
| `SS 125 °C / 1.14 V` | `1.1093 V` (`<= 1.32 V`) | `1.6348 V` | `0.7405 V` | `1.6387 V` |
| `TT 27 °C / 1.20 V` | `1.1653 V` (`<= 1.32 V`) | `1.6940 V` | `0.7403 V` | `1.6940 V` |
| `FF -40 °C / 1.26 V` | `1.2206 V` (`<= 1.32 V`) | `1.7369 V` | `0.7403 V` | `1.7369 V` |
| `FF -40 °C / 1.32 V` | `1.2783 V` (`<= 1.32 V`) | `1.7871 V` | `0.7407 V` | `1.7872 V` |

> **Figure — Rev4 PVT Speed, Energy, VREF Droop, and Full 6-Pair Bootstrap SOA:** `docs/img/fig1_pvt_fmax_energy_soa.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

### 3.3 Real Full-RC PEX 32-Point Coherent FFT Results (`method=trap`, `reltol=1e-4`)

| Corner & Mode (`1.00 Vppd`, `Vcm = 0.40 V`, `32/32` EOC) | Raw `w_nom` SNDR / SFDR / HD2 / HD3 / ENOB | 1-Param Bridge Cal (`α_lsb`) SNDR / SFDR / ENOB | 12-Weight Ridge (In-Sample / 16-pt CV ENOB) |
| :--- | :--- | :--- | :--- |
| **TT `27 °C`, `1.20 V`, 10b @ `28 MS/s` (`fin = 6.125 MHz`)** | **`52.58 dB` / `59.22 dB` / `-68.46 dBc` / `-62.20 dBc` / `8.44 b`** | `α=0.9310`: **`53.73 dB` / `60.76 dB` / `8.63 b`** | `8.88 b` / `7.47 b` |
| **TT `27 °C`, `1.20 V`, 8b @ `32 MS/s` (`fin = 7.000 MHz`)** | **`47.42 dB` / `51.61 dB` / `-58.91 dBc` / `-73.01 dBc` / `7.59 b`** | `α=0.8575`: **`49.25 dB` / `55.45 dB` / `7.89 b`** | `8.36 b` / `6.11 b` |
| **SS `125 °C`, `1.14 V ×1.58R`, 10b @ `16 MS/s` (`fin = 3.500 MHz`)** | **`51.86 dB` / `56.47 dB` / `-56.47 dBc` / `-60.07 dBc` / `8.32 b`** | `α=0.9273`: **`52.69 dB` / `59.13 dB` / `8.46 b`** | `9.11 b` / `7.86 b` |
| **SS `125 °C`, `1.08 V ×1.58R`, 10b @ `14 MS/s` (`fin = 3.063 MHz`)** | **`51.32 dB` / `55.69 dB` / `-55.69 dBc` / `-64.37 dBc` / `8.23 b`** | `α=0.9400`: **`51.84 dB` / `56.00 dB` / `8.32 b`** | `8.88 b` / `7.81 b` |

*Note:* 16-pt even/odd half-split CV fits 15 parameters (12 bit weights + DC/sin/cos) on 16 points and consequently underperforms raw `w_nom` due to over-parameterization; the 1-parameter bridge scale (`α_lsb`) matches the physical split-CDAC bridge ratio (`9/8` in Rev4 RTL `decode_radix12`) without overfitting.

> **Figure — Rev4 Real Full-RC PEX Coherent FFT Spectra Across All 4 Corners:** `docs/img/fig2_rcpex_fft_spectra.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

---

## 4. On-Die Fast-Signal Measurement Capability (Sub-Sampling SAR + Rev4 ETS)

### 4.1 Direct On-Die Sub-Sampling Front-End (`2.061 GHz` Track-Mode BW)

Directly probing extracted CDAC top plates while `boot_sw_1v2` tracks `25 MHz → 4.0 GHz` yields **`f_-3dB = 2,060.8 MHz` (`2.061 GHz`)** (`-0.30 dB` at `500 MHz`, `-1.05 dB` at `1 GHz`, `-2.89 dB` at `2 GHz`). Coherent `28 MS/s` `1.00 Vppd` sub-sampling FFTs (`32/32` EOC at every tone, raw uncalibrated `w_nom`) yield:

- `  6.125 MHz`: **ENOB `8.44 b`**, SNDR `52.58 dB`, SFDR `59.22 dB`
- ` 62.125 MHz`: **ENOB `6.76 b`**, SNDR `42.44 dB`, SFDR `48.33 dB` (`HD2 = -51.4 dBc`, `HD3 = -50.0 dBc`)
- `146.125 MHz`: **ENOB `6.45 b`**, SNDR `40.61 dB`, SFDR `47.18 dB`
- `286.125 MHz`: **ENOB `5.46 b`**, SNDR `34.63 dB`, SFDR `36.78 dB`
- `510.125 MHz`: **ENOB `4.59 b`**, SNDR `29.39 dB`, SFDR `29.92 dB`

> **Figure — Rev4 On-Die Track-Mode Bandwidth and High-fin Sub-Sampling Linearity:** `docs/img/fig3_ondie_fast_signal_sar.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

### 4.2 Rev4 On-Die ETS Edge Sampler & Rebalanced Thermometer-MSB Vernier

Rebalancing the binary LSB vernier MOSCAPs (`Xsw0=0.80u`, `Xmc0=0.60u`, `Xmc1=3.60u`, `Xmc2=5.80u`, `Xmc3..5=14.40u`) alongside the thermometer-decoded MSBs (`v4,v3 → vth[2:0]`) on `tt27a_analog_support_rc_nominal.spice` achieved:
- **`100%` strict vernier monotonicity** across all 32 codes (`3,966.1 → 4,276.8 ps`, **`310.69 ps` range**, **`10.02 ps/LSB`**, **`max|DNL| = 0.678 LSB`** down from `0.908 LSB`, **`max|INL| = 1.562 LSB`**).
- **Zero-overshoot step clamp (`0.09 mV`):** `694.34 mV` peak vs `694.25 mV` steady-state (`t_50 = 4,382.7 ps`). Code-0 `v_step_mon` risetime is `156.02 ps` (`161.98 → 441.96 ps` across codes `0..31` due to `C_boot` loading while tracking).
- **`100%` monotonic `v_hold` capture (`125.92 → 363.92 mV`, `238.0 mV` swing):** With `boot_vg_max = 1.104 V` and `4,258–4,701 ps` bootstrap hold window, the captured ETS edge yields **`tr_10_90 = 372.92 ps` (`0.94 GHz`)** and **`0.62 GHz` slope-equiv BW** (`566.4 ps`).

> **Figure — Rev4 Real RC-PEX ETS Capture and Thermometer-MSB Vernier DNL/INL:** `docs/img/fig4_ets_vernier_rcpex.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

---

## 5. Milestone 3 — 4× Interleaved Bank, Monte Carlo, and 5-Macro Simultaneous RC-PEX

### 5.1 Pelgrom MC, Critically-Damped `VREF` & Interleaving Spur Suppression

Three-corner SPICE Pelgrom Monte Carlo (`N = 105`) gives comparator `σ_OS = 3.31 mV` (SS), `4.43 mV` (TT), `6.03 mV` (FF); `N = 100` MOM+Comp+kT/C calibration MC achieves `9.71 b` mean ENOB (`9.60 b` min) and `1.01 LSB` 95th-percentile INL (`95%-ile |DNL| = 1.157 LSB`; note `zero_missing_codes_100pct = false` in uncalibrated MC, relying on 1-bit `b8`/`b4` redundancy + foreground calibration). The on-chip 5-bit sign-magnitude shift-add gain + 8-bit offset DSP boosts 256-sample interleaved SFDR by **`+24.98 dB`** (`25.65 → 50.63 dB`, ENOB `3.89 → 7.83 b`) in live host-SPI RTL co-simulation (`sim/results/m5_bringup_cosim_signoff.json`).

> **Figure — 4× VREF Kickback Damping, Pelgrom MC, and Spur Suppression:** `docs/img/fig5_ti_bank_vref_mc_cal.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

### 5.2 Full 5-Macro Simultaneous Real Magic RC-PEX Bank (`4× SAR + Support` + Top-Level Bus R)

All 4 extracted Rev4 SAR slices and extracted Rev4 `tt27a_analog_support` were simulated simultaneously in `ngspice-47` KLU **with explicit Rev4 top-level M3/M4 bus parasitics** (`R_vref_pad_sup = 14.1 Ω`, `R_vref_sup_c0 = 3.2 Ω`, `R_vref_c0_c1 = 3.2 Ω`, `R_vin_bus = 42.0 Ω`, top-row `R_vin_riser = 35.0 Ω` + `11 fF`) (`sim/results/m3_4x_rcpex_bank_signoff.json`):

| Scenario (5-Macro Simultaneous RC-PEX + Top Bus R) | Rate | Active Power | Shared `VREF` Droop (Farthest Slice / Decap) | `VDPWR` Droop | Tracking / Status |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **4× 10b, Low-Z `25 Ω` `VREF`, `50 Ω` `Vin`** | `100 MS/s` (`25/slice`) | **`3.68 mW`** | `40.83 mV` / `34.44 mV` (`42.8 mVpp`) | `15.41 mV` | **`4/4` EOC, ALL 4 warmed-up (`max |err| = 12.16 mV`)** |
| **4× 10b, TT `ua[]` `400 Ω` `VREF` + `400 Ω / 3 pF` `Vin`** | `100 MS/s` (`25/slice`) | **`3.67 mW`** | `100.00 mV` / `95.28 mV` (`77.7 mVpp`, `-27%` vs Rev3) | `14.16 mV` | **`4/4` EOC PASS** (`+11%` droop-induced FS gain shift) |
| **4× 8b, Low-Z `25 Ω` `VREF`, `50 Ω` `Vin`** | `112 MS/s` (`28/slice`) | **`3.53 mW`** | `38.80 mV` / `31.37 mV` (`40.4 mVpp`) | `10.40 mV` | **`4/4` EOC, ALL 4 warmed-up (`max |err| = 18.27 mV`)** |
| **Full 5-Macro `ena = 0` Settled Standby (`TT 27 °C`)** | Idle | `0.0006 mW` | `0.005 mV` | `0.001 mV` | **`0.478 µA < 1.0 µA` PASS** (`I_DD = 0.467`, `I_ref = 0.011 µA`) |
| **Full 5-Macro `ena = 0` Settled Standby (`FF 125 °C`)** | Idle | `0.0494 mW` | `0.374 mV` | `0.061 mV` | **`41.40 µA`** (`I_DD = 40.51`, `I_ref = 0.893 µA`, worst-case hot) |

> **Figure — 5-Macro Simultaneous Real RC-PEX Bank Verification:** `docs/img/fig7_4x_rcpex_bank.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

---

## 6. Milestone 4 & 5 — Digital Backend (`v15_rev4`), 3-Corner SDF GLS, Leakage & Provenance

### 6.1 Digital Backend (`v15_rev4`) 3-Corner `±5%` OCV OpenSTA & `-Tmax`/`-Tmin` SDF GLS

| Corner (`12.0 ns / 83.33 MHz`, `±5%` OCV, `250/150 ps` unc.) | `clk` Setup WNS (`Fmax`) | `ext_clk` Delay (`<= 2.50 ns`) | Hold WNS | Recovery / Removal WNS | Cap / Slew / Fanout Viols | Icarus SDF GLS (`2,795` cells, `6,001` scalar ICs) |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`nom_slow_1p08V_125C`** | **`+0.4024 ns` (`86.22 MHz`)** | `1.2092 ns` | **`+0.2590 ns`** | `+7.3170 / +1.9896 ns` | `0` / `0` / `20` *(CTS)* | **PASS (`-Tmax`, `0` SDF errors)** |
| **`nom_typ_1p20V_25C`** | **`+4.5677 ns` (`134.55 MHz`)** | `0.7588 ns` | **`+0.1062 ns`** | `+8.4184 / +1.7287 ns` | `0` / `0` / `20` *(CTS)* | **PASS (`-Ttyp`, `0` SDF errors)** |
| **`nom_fast_1p32V_m40C`** | **`+7.0377 ns` (`201.52 MHz`)** | `0.4881 ns` | **`+0.0216 ns`** | `+9.0934 / +1.5724 ns` | `0` / `0` / `20` *(CTS)* | **PASS (`-Tmin`, `0` SDF errors)** |

- **Rev4B RTL Upgrades Verified Across All 3 SDF GLS Corners:** Per-slice `posedge s_eoc[0..3]`-clocked 12-bit shadow capture registers (`eoc_cap_d0..3`) + toggle-CDC handoff (`eoc_cap_tog0..3`) verified under 5 ns short-pulse EOCs with immediate `12'h000` track wipe, rotating `rr_ptr` 4-bit sticky `eoc_pend[3:0]` queue, `decode_radix12` (`9/8` MSB bridge + exact `2:1` LSB sub-DAC + zero-bias `2'b10` in `mode_8b`), symmetric `[-512, +511]` saturation on BOTH `raw_u10` and `cal_u10`, saturated pipelined `st1_dur → st2_dur` + real `~ovf` SRAM tag, overflow-free 17-bit latched `SNAP_CAL_ACC`, 3-FF `ext_trig_sync` + independent `cdc_ext_arm`, `spi_busy_sync` guard on `0x10`/`0x11`, non-zero 5-bit sign-magnitude `GERR`, `512×8b` byte readout, `8.33 MHz` SPI (`<= 10 MHz` TT cap), `eoc_clr` (`0x0050`, `0` EOC misses), and non-vacuous strict `ena = 0` gating on ALL analog control pins and SPI writes.
- **`eoc_clk_0..3` Shadow-Capture & CDC Bounds (`v15_rev4`):** Under real 1.0 ns pre-EOC setup (`-max 34.0 ns`) and tight near-Fmax hold (`-min 1.0 ns`) on `s{0..3}_d[*]`, all 4 slices close across SS/TT/FF with setup slack `+0.740..+0.857 ns` and hold slack `+0.242..+0.591 ns`; forward `eoc_clk_0..3 -> clk` CDC datapath closes at `5.60 / 3.55 / 2.32 ns <= 10.0 ns`.
- **`analog_support_dig` (`v4_rev4`) 3-Corner OCV STA (persisted in `sim/results/m4_rtl_pnr_gls_signoff.json`):** Closes `500 MHz` `ro_fast` (`+1.3072 / +1.5114 / +1.6275 ns`), generated `250 MHz ro_d2` (`+3.2570 / +3.4780 / +3.6100 ns`), generated `125 MHz ro_clk` (`+6.8135 / +7.2090 / +7.4351 ns`), `125 MHz` `ext_clk` (`+6.0815 / +6.4317 / +6.6426 ns`), `ph0..3` launch (`+1.6198 / +1.9339 / +2.1292 ns`), and hold (`+0.1691 / +0.1328 / +0.0357 ns`) with `0` setup/hold/slew/cap/fanout/KLayout DRC violations.
- **Clockless SPI & Pinout Consistency:** `0x00 = 0x27AD`, `0x01 = 0xA55A`, `0x02 = CTRL`, `0x03 = CMD`, `0x04..0x0B = OFF/GERR`, `0x0C..0x0F = SNAP_*`, `0x10 = SRAM_RD_ADDR`, `0x11 = SRAM_RD_DATA`; South analog pins `ua[0]` (`vin_p`), `ua[1]` (`vin_n`), `ua[2]` (`vref`), `ua[3]` (`rc_in`), `ua[4]` (`atest`), `ua[5]` (`rc_out`) pass `sim/verify_doc_rtl_cdl_consistency.py --run-mutation-tests` (`7/7` mutations caught, incl. `OBS LAYER Metal4`).

> **Figure — Digital v15_rev4 3-Corner OCV STA, Standby Leakage Closure (TT & FF 125 °C), and Area Breakdown:** `docs/img/fig6_dig_sta_leakage_area.png` *(regenerate locally via `./scripts/reproduce_all.sh --figures`)*

### 6.2 Fresh Rev4 Physical & PEX SHA-256 Provenance

| Deliverable (Regenerated Locally via `./scripts/reproduce_all.sh`) | Size (B) | SHA-256 |
| :--- | ---: | :--- |
| `layout/tt_um_tt27a_fast_adc.gds` | `6,021,790` | `a4088ffaca010d2dc8d800fcdfefe2ecaeb2cd5bb074cfb9f7fd21ebad962cbb` |
| `layout/tt_um_tt27a_fast_adc.lef` | `10,296` | `ee1060a7c0af34ad952ecd50872418f45179647ff8772388ed1412a8b883a9aa` |
| `layout/sar_async_slice_1v2.gds` | `1,221,970` | `d98dc307468ad4efa9e08a997032194c89be434f06bf09d0a6f389196ebb7867` |
| `layout/tt27a_analog_support.gds` | `1,207,034` | `b7c7a4fd85d227c5bed946716c6820eeab8dc4f1a1d8393b05177d5880f4c651` |
| `pnr/dig_backend/runs/v15_rev4/.../tt_um_tt27a_fast_adc_dig.klayout.gds` | `3,356,140` | `fd6cbd4ccab5779720539447165c7e5176e79233fe5c9c3e4fb316c167598c7c` |
| `layout/pex/sar_async_slice_1v2_rc_nominal.spice` | `784,589` | `04758dc0ea9f36a3049b8548bfd941a5207578e6d4c3dca18b7f9e3691a10b6d` |
| `layout/pex/sar_async_slice_1v2_rc_slow_hot.spice` | `793,983` | `a7d8721fd962b0ca78b3aa47a4c8ec0a459027b53b4b3e3a928904d10536039c` |
| `layout/pex/sar_async_slice_1v2_rc_fast_cold.spice` | `747,075` | `b2eb44b442f250d85034c8bec426c643c8de042f862af8cb88801692c2920326` |
| `layout/pex/tt27a_analog_support_rc_nominal.spice` | `393,007` | `5f5718ea84d1928f6609a9151988ebfa1fe8e75c14618a6fa1093d9e3e48cede` |
