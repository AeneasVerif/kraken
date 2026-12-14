# `SiGeLink-Ultra` (IHP SG13G2) 4-Site OpenMPW Combo Die, Silicon Canary Carrier Board & Archived MPW Probe Reference

*Hardware architecture, verified pinouts, mechanically synced SPI CSR maps, 4-Site `2.0 × 2.0 mm` (`4.00 mm²`) IHP OpenMPW Combo Die (`sigelink_openmpw_combo_2x2mm`, `35` ports) integration, hardened KiCad 8 evaluation motherboard (`129` BOM items, `0/77` single-pin nets) + Combo Die COB/40 GHz K-connector mezzanine (`59` BOM items, `0/56` single-pin nets, `4/4` ERC mutations), multi-site Python-drives-RTL bring-up CLI (`IverilogPipeTransport`, `1,010` live SPI transfers across `0x22C4`/`0x22C2`/`0x22C8`), calibrated bench test methods, and archived full-die MPW probe reference for `SiGeLink-Ultra` on IHP SG13G2 BiCMOS (IHP OpenMPW-only scope). Every pin, `ATEST` code, divider ratio, counter equation, CSR row, bounded supply resistor/voltage ceiling, PSRR/phase-noise method, and simulation number in this document is verified against the committed RTL, top-level CDLs, `optA_strip.py`, `kicad_erc_report.json`, and signoff JSONs by `sim/verify_doc_rtl_cdl_consistency.py --run-mutation-tests` (`17/17` checks + `7/7` mutations caught, `sim/results/doc_rtl_cdl_consistency.json`).*

---

## 0. Platform Reality, Phase-1 Tapeout Deliverables & Verification Scope

### 0.1 Tiny Tapeout IHP SG13G2 Platform Constraints

Before selecting a fabrication vehicle or assembling a carrier board, four verified Tiny Tapeout IHP (`TTIHP`) platform facts govern both Phase-1 silicon canary options:

1. **No `3.3 V` `VAPWR` Analog Supply on Stock `TTIHP` SG13G2:** In official `tt-support-tools` (`precheck/tech_data.py`), enabling `uses_vapwr` on `ihp-sg13g2` raises `NotImplementedError`. The chip-level wrapper (`tt-multiplexer` `tt_ihp_wrapper.v`) implements no dedicated `3.3 V` analog supply pad (`TT_PAD_PWR_ANALOG = TT_PAD_PWR_IO`), and the official QFN breakout (`breakout-ihp-qfn`) ties `VAA_ANALOG` to `GND`.
2. **Shuttle Calendar & PDK Split:** `tinytapeout-ihp-26b` (SG13G2 BiCMOS) closed `2026-09-21`. The subsequent run `tinytapeout-ihp-27a` targets CMOS-only `ihp-sg13cmos5l` (which omits HBT layers `EmWind`/`TRANS`/`HeatTrans`, `MIM`, and `Metal5`, and reserves `TopMetal1` for chip-level power distribution).
3. **HBT Layer Whitelist & Completed 4-Site `2.0 × 2.0 mm` OpenMPW Combo Die:** Stock `tt-support-tools` `valid_layers_ihp_sg13g2` does not yet whitelist SG13G2 HBT layers (`TRANS 26/0`, `EmWind 33/0`, `HeatTrans 51/0`). Rather than relying on a TT whitelist or Europractice fallback, both verbatim hardened canary tiles (Sites 1 & 2) are now integrated with Site 3 Unchained (`0x22C8`, `TM2` VCO + `100 µm` Bridged-T GSSG + `tx_slew_cap2_1v2` + `dcc_hr_1v2`) and Site 4's 7 passive/TLP coupons onto the completed **`2.0 × 2.0 mm` (`4.00 mm²`) IHP OpenMPW Combo Die (`sigelink_openmpw_combo_2x2mm`)** (IHP OpenMPW-only scope).
4. **No Shared-Rail Overdrive, Strict `<= 3.30 V` HV-MOS Derating & Overhead `TM2` PDN Reality:** All projects on a TT die share `VDPWR` behind `tt_pg_1v5_hp_2` power gates (`~0.46 Ω`). **Option B operates strictly on stock `1.20 V ± 5%` (`1.14–1.26 V`) `VDPWR` with zero shared-rail overdrive**, and **Option A is derated strictly to `VAPWR <= 3.30 V` (`3.15 / 3.25 / 3.30 V`)** to stay within IHP `sg13_hv_*` `V_GS <= 3.3 V` oxide limits. Both canary VCOs are verified in `0.75 µm` 3D `openEMS PML_8` both clean (`Q = 9.33 @ 16 GHz`, `L = 207.52 pH/side`, `R_p = 394.0 Ω`) and beneath worst-case overhead chip-level `TopMetal2` PDN straps (`w = 10 µm`, `pitch = 40 µm`, `2.8 µm` above `TM1`: `-15.11% L`, `-20.47% Q`, `Q = 7.42`, `R_p = 267.7 Ω`).

### 0.2 Primary 4-Site IHP OpenMPW Combo Die, Constituent Tiles & Archived Exploratory MPW Reference

**Primary Integrated IHP OpenMPW Tapeout Vehicle:** `sigelink_openmpw_combo_2x2mm` (`2000.0 × 2000.0 µm = 4.00 mm²`, `35` ports, IHP OpenMPW-only scope), combining verbatim hardened Site 1 (`0x22C4`), verbatim hardened Site 2 (`0x22C2`), Site 3 Unchained (`0x22C8`), and Site 4's 7 passive/TLP calibration coupons, paired with `eval_pcb/sigelink_eval_carrier/`, `eval_pcb/sigelink_combo_adapter/`, and `scripts/sigelink_bringup.py`. The `14.08 mm²` full-die MPW (`sigelink_ultra_mpw_top`, `0x5A3C`) is retained honestly as an **archived exploratory/schematic study not pursued for tapeout right now**.

| Test Vehicle (Top Cell) | Target Fabrication Vehicle | Die / Tile Outline & Ports | Supplies & Special Layers | Verified Physical, Real BiCMOS RC-PEX & AMS Signoff Status |
| :--- | :--- | :--- | :--- | :--- |
| **4-Site OpenMPW Combo Die** *(Primary Integrated Tapeout)*<br>`sigelink_openmpw_combo_2x2mm`<br>*(Sites 1/2/3 IDs: **`0x22C4` / `0x22C2` / `0x22C8`** + Site 4 7 Coupons)* | **IHP OpenMPW** *(IHP OpenMPW-only scope; no Europractice fallback needed)* | **`2000.0 × 2000.0 µm`** (`4.00 mm²`, `5×5` density tiles)<br>`SG13_dev::sealring(1950u)`<br>**`35` top-level electrical ports** (`0` rogue) | Isolated West power pads (`VDPWR_S1`, `VDPWR_S2`, `VAPWR_S2 <= 3.30 V`, `VDD_S3`, `VCC_S3 = 1.20 V`, `6× VSS`); North `16× sg13g2_io`; NE `PAD_UA0..5`; South TX / East RX `100 µm` GSSG | Filled GDS (`84.8 MB`): **`0` `sg13g2_maximal` DRC**, **`0` `density.drc` (all 9 layers)**, **`0` sealring/fill overlaps across `876,029` fill polys** · Pre-fill `-rd no_simplify=true` LVS: **MATCH** (`35/35` ports, `0` floating) · **3-site Icarus AMS PASS** (`0` MISO contention) · **Site 3 (`0x22C8`)** Dig OCV SS **`282.9 MHz` (`+0.465 ns`, `3/3` SDF GLS `9/9`)**, Ana `493.29×322.54 µm` (`0.0 µm²` halo, `0` DRC, Flat LVS MATCH), Real RC-PEX `TT 13.77–17.26 GHz`, **`397.1 mVppd`** `32G` TX, **`3.98×`** slew, **`10.1×`** DCC, `SS125 ×1.58R 13.07–16.58 GHz`, `FF -40°C +25%Q 0.5ps` **`V_CE = 1.325 V`** · **Site 4 (`7/7`)**: `0` DRC, LVS MATCH · **IHP OpenMPW GO** |
| **Phase-1 Option B Canary** *(Combo Site 1 — Verbatim)*<br>`tt_um_sigelink_digital_4x2_top`<br>*(SPI ID: **`0x22C4`**)* | Integrated verbatim as **Site 1** on `sigelink_openmpw_combo_2x2mm` (or confirmed SG13G2 BiCMOS TT shuttle) | **`854.40 × 313.74 µm`** (`0.268 mm²`)<br>Template: `ihp_tt_block_4x2_pgvdd.def`<br>**`45` official ports** (`0` rogue, `0` `ua[]`) | **Stock `1.20 V ± 5%` `VDPWR` ONLY**<br>`0 VAPWR`, `0 ua[]`, `0 TopMetal2`, `0 TopVia2`, `0 ThickGateOx`<br>4-stage CML `/16` + CMOS `/8` = `/128`, `0.0 µm²` halo intrusion | `precheck_pin_check`: PASS · **`0` `sg13g2_maximal --no_density --antenna` DRC** · Real `-rd no_simplify=true` Flat LVS: **MATCH** · Strict `250 ps / ±5%` OCV Dig SS **`256.33 MHz` (`+0.099 ns`, FF hold `+0.045 ns`, `1.82 mV` VPWR IR)** · `3/3` full-`INTERCONNECT` SDF GLS (`T1..T8` atomic `ber_latch`): PASS · **`6/6` `SS 125 °C / 1.14 V + mos_ss/hbt_wcs + Rpex×1.58/Cpex×1.10` exact `/128.0`** · **`FF -40 °C / 1.26 V + +25% Q` @ `0.5 ps`: `max V_CE = 1.298 V < 1.35 V`** · Off leakage: **`0.218 µA`** CDL / `0.265 µA` PEX · **Combo Site 1 GO** |
| **Phase-1 Option A Canary** *(Combo Site 2 — Verbatim)*<br>`tt_um_sigelink_analog_2x2_top`<br>*(SPI ID: **`0x22C2`**)* | Integrated verbatim (R180) as **Site 2** on `sigelink_openmpw_combo_2x2mm` *(NOT a stock TT-IHP submission)* | **`419.52 × 313.74 µm`** (`0.132 mm²`)<br>Template: `ihp_tt_analog_2x2.def`<br>**`54` ports** (`43` dig + `8 ua[0..7]` + 3 rails, `0` rogue) | **Derated `<= 3.30 V` `VAPWR` + `1.20 V` `VDPWR`**<br>`0` `npn13G2v` catchers, cascoded bandgap `Q_bg_2`, `0 TopMetal2`, `0 TopVia2`, **`0.0 µm²` halo intrusion** | `precheck_pin_check`: PASS · **`0` `sg13g2_maximal --no_density --antenna` DRC** · Real `-rd no_simplify=true` Flat LVS: **MATCH** · Strict `250 ps / ±5%` OCV Dig SS **`250.78 MHz` (`+0.012 ns`, FF hold `+0.026 ns`, `1.39 mV` VPWR IR)** · `3/3` full-`INTERCONNECT` SDF GLS: PASS · **`12/12` as-built LDO Middlebrook `PM >= 83.5°`**, `18–22 µs` `2 nH` trap bondwire step `-1.38%/+0.49%`, direct PSRR **`38.3 dB @ 10 kHz`**, `N=50` real-BG global-MOS MC **`2.409 V ± 84.7 mV`** · `SS 125 °C / 3.15 V + ×1.58 R` PASS, `FF -40 °C / 3.30 V + +25% Q` @ `0.5 ps`: **`max V_CE = 1.301 V`** (`Δf = 0.078%`) · Off leakage: **`0.023 µA`** · **Combo Site 2 GO** |
| **Dedicated MPW Full-PHY** *(Archived Exploratory Study)*<br>`sigelink_ultra_mpw_top`<br>*(SPI ID: **`0x5A3C`**)* | Archived exploratory/schematic study *(NOT pursued for tapeout right now)* | **`3200.0 × 4400.0 µm`** (`14.08 mm²`)<br>4-edge orthogonal pad frame<br>**`28` electrical ports** (`0` rogue) | `1.20 V` `VDD_DIG`, `2.00 V` `VCC_IO`, `2.40 V` `VCC_CML`, `2.40/3.30 V` `VCC_TX`, `3.30 V` `IOVDD`, `TM2` RF + 6 test structures | Archived study (`mpw_top_signoff.json` filled `0` DRC/Ant/Density, pre-fill Deep LVS `87,983/87,983` MATCH, Verilator RTL `10/10` PASS); uncompacted MPW RC-PEX baseline (`R_term_eff = 56.29 Ω`, VCO `9.00–10.09 GHz`, `32G` eye `0.0 mV`) is NOT pursued for tapeout right now. |

> **Figure (reproducible via `./scripts/reproduce_all.sh --figures-fast` / `--figures`):** 4-Site 2.0 x 2.0 mm IHP OpenMPW Combo Die Floorplan & Site 3 Real RC-PEX (`figures/fig7_openmpw_combo_2x2mm.png`)

> **Figure (reproducible via `./scripts/reproduce_all.sh --figures-fast` / `--figures`):** Official-Template Tiny Tapeout Option A and Option B Top GDSII Floorplan (`figures/fig5_tt_2x2_canary_floorplan.png`)

> [!NOTE]
> **Honest Canary Scope vs. Archived MPW Study:** Both Phase-1 canary strips (`tt_canary_optA_2x2_analog` and `tt_canary_optB_4x2_analog`) implement a real 7-stage PRBS-7 engine (`6T` CML MS-DFFs clocked at `f_VCO / 8` in Option A; `1.20 V` CMOS clocked at `f_VCO / 16` after the hardened 4-stage CML `/16` divider in Option B), a low-speed digital BIST inject path `TX_DIG_DIN` (`tx_ser_word[0]`, `<= 250 Mb/s`), a real DC-coupled 3:1 HBT CML loopback matrix (**`CH0 / CH1 / CH2`** — no `CH3` and no series LV-NMOS switches), a single `2.40 V` PMOS-pass LDO (`0` `npn13G2v` catchers) in Option A (no second `2.0 V` LDO), a 2-bit capacitive EOM delay trim (`EOM_PI[1:0]`), and no on-die DFE. Full 3-tank VCO, `128-code` unary quadrature PI, speculative DFE, `lin_hi = 1.2` CTLE, `dcc_hr_v5`, `tx_slew_cap2_v5`, `53.125 Gb/s` PAM-4, and `24.0 Gb/s` `3.3 V` HDMI exist only in the archived exploratory schematic/SPICE study (`spice/sg13g2_serdes_v5_ultra.sp`) and are not part of Phase-1 canary silicon.

---

## 1. Mechanically Synced Pinouts, Inter-Macro Bridges & `ATEST` Map (Option A vs. Option B)

All tables in this section match the exact as-built top-level CDLs (`layout/top_assemblies/tt_um_sigelink_analog_2x2_top.cdl`, `layout/top_assemblies/tt_um_sigelink_digital_4x2_top.cdl`), RTL modules (`rtl/tt_um_sigelink_canary_2x2_compact.v`, `rtl/tt_um_sigelink_2x2_canary.v`), and analog strip generators (`layout/tt_canary_analog/optA_strip.py`, `optB_strip.py`). Both digital macros sit in `R0` orientation (**no MY-flip**) with `prBoundary.boundary (189/4)` matching the official template DEFs (`pnr/tt_templates/ihp_tt_analog_2x2.def` and `ihp_tt_block_4x2_pgvdd.def`) to `0 nm`.

### 1.1 Shared 43-Pin Official Tiny Tapeout Digital Interface (North `Metal4` Edge, Both Options)

| Pin Group | Direction | Signal Name | Exact RTL / Hardware Function & Board Connection |
| :--- | :---: | :--- | :--- |
| **`clk`** | In | `clk` / `ref_clk` | Dedicated `10–50 MHz` reference clock (**SMA1**). Wired internally to both the digital BIST clock and the VCO frequency-counter reference (`ref_clk`); never relies on an external `ua[]` pin. |
| **`ena`, `rst_n`** | In | Tile enable, async active-low reset | `ena` gates SPI writes, shift-register updates, `spi_miso`, `uio_oe`, and `safe_on = rst_n && ena && !ui_in[7]` **synchronously** (no combinational clock gating on `spi_sclk`). |
| **`ui_in[2:0]`** | In | `spi_sclk`, `spi_cs_n`, `spi_mosi` | 4-pin SPI Mode 0 from host MCU (`RP2040` / `FT232H`). **Run at `<= 10 MHz`** (`100 kHz` initial bring-up, `1–10 MHz` nominal) through the TT digital mux. |
| **`ui_in[3]`** | In | `ext_pat_trig` | Edge-triggered external single-bit TX error injection pulse (2-FF synced into `clk` domain). |
| **`ui_in[4]`** | In | `pdn_agg_ext_en` | External enable for on-die `pdn_agg_drv[3:0]` switching aggressor (OR'd with `0x02[7]`). |
| **`ui_in[6:5]`** | In | Spare GPIO readback | Readable via `CSR 0x0E[15:14]` (`0` disconnected pins in PnR). |
| **`ui_in[7]`** | In | **`safe_kill`** | **Clockless hardware kill:** forcing `ui_in[7] = 1` immediately drives `blk_en_mask[6:0] = 7'd0`, `can_ro_en = 0`, and `th_clk_en = 0` (OptA). Tied to board E-stop switch and open-drain `INA228 ALERT`. |
| **`uo_out[0]`** | Out | `spi_miso` | SPI Mode 0 read data (updates on `negedge spi_sclk`; forced `0` when `ena = 0` or `spi_cs_n = 1`). |
| **`uo_out[1]`** | Out | `ber_err_pulse` | 16-cycle stretched PRBS error indicator (`ber_str_cnt != 0`) → **SMA3** / logic header. |
| **`uo_out[2]`** | Out | `pat_sync_trig` | Pattern frame sync trigger (`clk / 32` in OptA 5-bit `pat_seq_cnt`; `clk / 16` in OptB 4-bit `pat_seq_cnt`, `<= 15.6 MHz`) → **SMA3** / scope trigger. |
| **`uo_out[3]`** | Out | **`vco_div512_dig`** | `vco_pre4[1]` = **`f_VCO / 512`** (`~31.25 MHz @ 16 GHz`, cleanly within TT `<= 50 MHz` digital IO BW). Derived from analog `VCO_DIV128_OUT` (`f_VCO / 128 <= 141 MHz`) ÷ digital `4`. |
| **`uo_out[7:4]`** | Out | `{rx_los, eom_done, os_cal_done, prbs_lock}` | Real-time status flags to LEDs / logic-analyzer header. |
| **`uio[7:0]`** | Out (`uio_oe=0xFF` when `rst_n & ena`) | `{ch_sel[1:0], rx_os_dac_cfg[5:0]}` | Passive 2.54 mm logic-analyzer header **ONLY** (zero DIP switches to prevent bus contention). `uio_in[7:0]` is readable via `CSR 0x0E[7:0]` when `ena = 0` or `rst_n = 0`. |

### 1.2 Option A (`0x22C2`) Exact `ua[0..7]` Analog Pin Map (South `TopMetal1` Edge — Option A ONLY)

> [!IMPORTANT]
> **Option B (`tt_um_sigelink_digital_4x2_top`, `45` ports) has ZERO `ua[]` pins and ZERO `VAPWR` rail.** The table below applies **exclusively** to Option A (`tt_um_sigelink_analog_2x2_top`, `54` ports: `43` digital + `8 ua[0..7]` + `VDPWR` + `VGND` + `VAPWR`), directly extracted from `optA_strip.py` (`OPTA_UA_PINS`) and `tt_um_sigelink_analog_2x2_top.cdl`.

| Top Port | Analog Strip Net | Direction | On-Die Source / Load (`optA_strip.py`) | Hardened Companion Carrier Connection |
| :---: | :--- | :---: | :--- | :--- |
| **`ua[0]`** | `UA0_ATEST_OUT` | Out | Unity-gain HV PMOS-input `ATEST` 8:1 buffer (`M_at_p1/p2/no/po`, `C_at_amp`) | Mezzanine **`LTC6268`** (`+5.0 V`, `C_in = 0.45 pF`, `<= 1 cm` from breakout pin) → **`ADS127L11`** (`AINN = 1.250 V`) + Scope Tap (`SMA_ATEST`). |
| **`ua[1]`** | `UA1_VCO_DIV_ANA` | Out | Double-inverter CMOS buffer from **`VCO_DIV128_OUT` (`f_VCO / 128`, `~125 MHz @ 16 GHz`)** | Mezzanine **`LTC6268` → `LMH6702` / `OPA695` `50 Ω` cable driver** → `49.9 Ω` back-term → **SMA2** (FSWP / E5052B). *Note: `uo_out[3]` carries `f_VCO / 512` (`31.25 MHz`).* |
| **`ua[2]`** | `UA2_TH_OUT_P` | Out | HBT SEF Track-and-Hold positive hold node (`C_th_hp = 10 × 10 µm cap_cmim`) | High-Z instrumentation / diff scope tap (also readable internally on `ATEST = 101`). |
| **`ua[3]`** | `UA3_TH_OUT_N` | Out | HBT SEF Track-and-Hold negative hold node (`C_th_hn = 10 × 10 µm cap_cmim`) | High-Z instrumentation / diff scope tap (also readable internally on `ATEST = 110`). |
| **`ua[4]`** | `UA4_VREF_EXT` | In | External LDO reference input behind HV transmission gate (`vref_ext_sel = 0x07[13]`) | **`DAC80504` Ch B** (`+3.3 V`, `REF-DIV ÷2 / GAIN ×2 / RSTSEL = GND`) → **precision `2:1` divider (`10.0 kΩ / 10.0 kΩ`, `<= 1.250 V` hard ceiling)** → unity buffer → `1 kΩ` + **`BAV199`** clamps. |
| **`ua[5]`** | `UA5_KELVIN_VSENSE` | Out | Passive Kelvin tap on on-die `VCC_CML` via series `R_kelvin_s` (`rppd 4u × 8u`, `~520 Ω`) | High-Z DC voltmeter / `ADS127L11` (`AINN = 1.250 V`) for exact on-die IR-drop measurement AND unbuffered active-probe PSRR check (Test 9a). |
| **`ua[6]`** | `UA6_CAN_RO_OUT` | Out | 7-stage CMOS Ring Oscillator Process Canary (`can_ro_en = 0x06[2]`, `1.03–2.27 GHz` divided/monitored) | High-Z RF probe / spectrum monitor (enabled ONLY when `can_ro_en = 1` & `safe_on = 1`). |
| **`ua[7]`** | `UA7_CAN_RC_OUT` | Out | 3-stage `rppd + cap_cmim` RC Oscillator Process Canary (`can_ro_en = 0x06[2]`, `68–167 MHz`) | Mezzanine high-Z buffer / frequency counter (extracts `R_rppd × C_cmim` corner). |

### 1.3 Option A (`0x22C2`) Exact `atest_sel[2:0]` (`CSR 0x00[7:5]`) 8:1 Analog Test Mux Truth Table

Directly verified from `optA_strip.py` line 265 (`at_in = ["VTEMP_NODE", "V_LDO_HALF", "VREF_BG", "VCM_RX", "VBIAS_N", "UA2_TH_OUT_P", "UA3_TH_OUT_N", "VCO_VTUNE"]`), `M_at1/2/3` decode polarity (`ATEST_SEL2` MSB, `ATEST_SEL0` LSB), and live unmodified CDL/SPICE verification (`tt_asbuilt_cdl_pex_ams_signoff.json`, `rev4_canary_fixes.json`):

| `atest_sel[2:0]` (`0x00[7:5]`) | Internal Node (`optA_strip.py`) | Expected Nominal Voltage (`TT 27 °C`) | Verified Bench / Diagnostic Function |
| :---: | :--- | :---: | :--- |
| **`000`** | **`VTEMP_NODE`** | `0.683 V` (`1×`) / `0.744 V` (`10×`) | Cascoded `Nx = 4` `1:10` `ΔV_BE` junction temperature sensor (`temp_10x_sel = 0x07[14]`, `ΔV_BE = 61.2–61.5 mV @ 27 °C`). |
| **`001`** | **`V_LDO_HALF`** | **`1.209 V`** *(as-built CDL)* / `1.198 V` *(schem)* | Divided `VCC_CML / 2` via matched `1:1` `rhigh` divider (`R_at_div1/R_at_div2`), staying cleanly inside the PMOS-input `ATEST` buffer CM range (`<= 1.8 V`). |
| **`010`** | **`VREF_BG`** | **`1.062 V`** *(as-built CDL)* / `1.078 V` *(schem)* | Shared cascoded (`Q_bg_2`) on-die PTAT bandgap reference (DC reference check ONLY; **do NOT subtract `2*S21_REF` from `V_LDO_HALF` for PSRR** — see Test 10). |
| **`011`** | **`VCM_RX`** | `~1.12 V` | RX CTLE input common-mode reference divider (`R_vcm1/R_vcm2`, decoupled by `C_vcm_rx`). |
| **`100`** | **`VBIAS_N`** | `~0.80 V` | On-die PTAT current-mirror bias gate voltage (monitors bias startup and corner shift). |
| **`101`** | **`UA2_TH_OUT_P`** | `~1.15 V` | Buffered readout of HBT SEF Track-and-Hold positive hold capacitor (`C_th_hp`). |
| **`110`** | **`UA3_TH_OUT_N`** | `~1.05 V` | Buffered readout of HBT SEF Track-and-Hold negative hold capacitor (`C_th_hn`). |
| **`111`** | **`VCO_VTUNE`** | `~0.85 V` (mid-rail) | Internal LC-VCO varactor tuning node (`R_vco_vt1/R_vco_vt2` divider). |

### 1.4 As-Built Digital-to-Analog Inter-Macro Bridge Audit (`build_tt_top_assemblies.py`)

Both tiles replace all legacy hijacked `pdn_agg_drv` wires with dedicated static CSR control ports (`0` floating gates, `0` floating HBT bases):

| Function | Option A (`0x22C2`, `58` Bridges) | Option B (`0x22C4`, `66` Bridges) |
| :--- | :--- | :--- |
| **Per-Block Enables (`0x07[6:0]`)** | `[0]=EN_LDO, [1]=EN_VCO, [2]=EN_DIV, [3]=EN_TX, [4]=EN_LB, [5]=EN_RX, [6]=EN_EOM` | `[0]=EN_BIAS, [1]=EN_VCO, [2]=EN_DIV, [3]=EN_TX, [4]=EN_LB, [5]=EN_RX, [6]=EN_EOM` |
| **VCO Switched-Cap Bank** | **5-bit binary** `VCO_SW[4:0]` = `{clk_src_sel[0] (0x07[7]), vco_band[3:0] (0x02[11:8])}` | **4-bit binary** `VCO_SW[3:0]` = `vco_band[3:0]` (`0x02[11:8]`) |
| **VCO $g_m$ Boost (`0x06[4:3]`)** | `vco_gm_boost[1:0]` → `VCO_GM0..1` (tail DAC for threshold-$I_{\text{osc}}$ tank-$Q$ extraction) | Fixed stock-`1.20 V` non-stacked VCO core (no tail boost pins needed; `|gm*Rp| = 2.24` under `TM2`) |
| **VCO Divider Chain** | Analog 7-stage `6T` CML `/128` → `VCO_DIV128_OUT` → `vco_div_clk` → digital `/4` → **`uo_out[3] = f_VCO/512`** (`ua[1]` = `f_VCO/128`) | Analog `1.20 V` **4-stage HBT CML `/16` + 3-stage CMOS `/8` = `/128`** (`6/6` `SS 125 °C / 1.14 V + ×1.58 R` exact `/128.0`) → `VCO_DIV128_OUT` → `vco_div_clk` → digital `/4` → **`uo_out[3] = f_VCO/512`** |
| **Loopback Matrix (`0x00[9:8]`)** | DC-coupled 3:1 HBT CML mux (`CH0` direct, `CH1` 3-stage RC, `CH2` 4-stage RC; gated by `EN_LB`) | DC-coupled 3:1 HBT mux (`CH0` direct, `CH1` `-10 dB` ladder, `CH2` `-18 dB` ladder; gated by `EN_LB`) |
| **On-Die PRBS / TX Source** | `prbs_pat_sel` (`0x06[0]`): `0→1` pulse presets & runs 7-stage CML PRBS-7 (`f_VCO/8`); `0` enables `TX_DIG_DIN` (`tx_ser_word[0]`) | `pat_mode[1]` (`0x00[11]`): `1→0` pulse presets 7-stage CMOS PRBS-7 (`f_VCO/16`); `pat_mode[0]` (`0x00[10]`): `0`=PRBS-7, `1`=`TX_DIG_DIN` |
| **Sign-Magnitude Offset DAC** | `rx_os_dac_cfg[4:0]` → `OS_B0..4`, `rx_os_sign` (`cfg[5]`) → `OS_SIGN`, `rx_cal_squelch` → `RX_CAL_SQUELCH` | Identical 6-bit sign-magnitude `{OS_SIGN, OS_B4..0}` + `RX_CAL_SQUELCH` (reset `6'd0` = `0 mV`) |
| **EOM & RX Datapath** | `eom_vref_dac[5:0]` → `EOM_V0..5`, `eom_pi_code[1:0]` → `EOM_PI0..1`, `RX_DES_0..7` & `RX_MON_0..7`, `RX_LOS_OUT`, `th_clk_en` (`0x06[1]`), `can_ro_en` (`0x06[2]`) | `eom_vref_dac[5:0]` → `EOM_V0..5`, `eom_pi_code[1:0]` → `EOM_PI0..1`, `RX_DES_0..15` & `RX_MON_0..15`, `RX_LOS_OUT`, `can_ro_en` (`0x06[2]`) |

---

## 2. Separate Mechanically Verified SPI CSR Maps (Option A `0x22C2` vs. Option B `0x22C4`)

Both tiles use 4-pin SPI Mode 0 (`CPOL=0, CPHA=0`, `<= 10 MHz` SCLK) with 24-bit frames `{wr[23], addr[22:16], data[15:0]}` (overshift-saturated at 24 clocks; `ena` synchronously qualifies writes, shifting, and `spi_miso`). **All edge-triggered strobes (`err_inj`, `ber_clr`, `eom_start`, `os_cal_start`, `fcnt_start`, `snap_arm`) are NON-self-clearing** and must be written `0 → 1 → 0`. **Hold `ber_latch` (`0x09[4] = 1`) continuously across `0x0A`, `0x0B`, `0x18`, and `0x19` reads** so error and bit counts remain atomically frozen, then clear `0x09[4] = 0`.

### 2.1 Option A Compact Core CSR Map (`rtl/tt_um_sigelink_canary_2x2_compact.v`, `ID = 0x22C2`, 8-Bit Core)

| Addr | Access | Reset | Exact Verified Bitfield Definition (`tt_um_sigelink_canary_2x2_compact.v`) |
| :---: | :---: | :---: | :--- |
| **`0x00`** | R/W | `0x0100` | `{pam4_en[15], prec_en[14], lb_dig[13], pat_mode[12:10], ch_sel[9:8], atest_sel[7:5], reserved[4:1], err_inj[0]}` (`pat_mode`: `0`=PRBS-7, `1/2`=PRBS-15, `3`=16b arb `0x04`, `4`=72-CID, `5`=PAM-4 ramp; no PRBS-31) |
| **`0x01`** | R/W | `0x2B56` | `{ffe_pre_cfg[15:12], ffe_main_cfg[11:8], ffe_post_cfg[7:4], ctle_boost_cfg[3:0]}` *(digital outputs; not wired to fixed OptA strip)* |
| **`0x02`** | R/W | `0x4700` | `{dfe_h1_cfg[15:12], vco_band[11:8], pdn_agg_en[7], pdn_agg_div[6:5], pdn_agg_str[4:1], ber_clr[0]}` (`vco_band[3:0]` = `VCO_SW[3:0]`; `pdn_agg_div` = `÷2/÷4/÷8/÷16`) |
| **`0x03`** | R/W | `0x0020` | `{eom_start[15], eom_dwell[14:13], dig_quiet_bist[12], eom_pi_code[11:6], eom_vref_dac[5:0]}` (`eom_dwell`: `16/256/4096/32768` words + 8-cyc settle; `eom_pi_code[1:0]` wired to `EOM_PI[1:0]`) |
| **`0x04`** | R/W | `0x0001` | `csr_pat[15:0]` — Mode 3 16-bit arbitrary pattern (default lone-`1`; **`0x05` is unmapped → returns `0x22C2`**) |
| **`0x06`** | R/W | `0x0000` | `{os_cal_start[15], fcnt_start[14], os_ovrd_en[13], os_ovrd_val[12:7], snap_arm[6], div128_sel[5], vco_gm_boost[4:3], can_ro_en[2], th_clk_en[1], prbs_pat_sel[0]}` *(dedicated static analog controls!)* |
| **`0x07`** | R/W | **`0x0000`** | `{rx_ext_en[15], temp_10x_sel[14], vref_ext_sel[13], eom_tap_sel[12], ldo_trim_cfg[11:9], clk_src_sel[8:7], blk_en_mask[6:0]}` (**`clk_src_sel[0]` (`[7]`) drives `VCO_SW4`!** `blk_en_mask` = `{EN_EOM, EN_RX, EN_LB, EN_TX, EN_DIV, EN_VCO, EN_LDO}`, all `0` safe-off at boot) |
| **`0x08`** | RO | — | `{os_cal_done[15], fcnt_done[14], eom_done[13], prbs_lock[12], rx_los_s1[11], snap_done[10], 4'd0, rx_os_dac_cfg[5:0]}` *(sign-magnitude `{sign[5], mag[4:0]}`, reset `0`)* |
| **`0x09`** | R/W+RO | `0x0000` | `{eom_raw_ones[15], eom_gate_en[14], eom_word_sel[3:0]([13:10]), eom_word_sel[4]([9]), eom_bit_sel[2:0]([8:6]), err_trig_snap[5], ber_latch[4], spare_rw[3], eom_err_cnt[18:16](RO)}` *(5-bit `eom_word_sel = {csr9[9], csr9[13:10]}` eliminates 72-CID aliasing!)* |
| **`0x0A`** | RO | `0x0000` | `ber_live_w[15:0]` — Lower 16 bits of sticky-saturating 20-bit BER error counter (frozen while `0x09[4] = 1`) |
| **`0x0B`** | RO | `0x0000` | `{12'd0, ber_live_w[19:16]}` — Upper 4 bits of sticky-saturating 20-bit BER error counter (saturates at `0xFFFFF`) |
| **`0x0C`** | RO | `0x0000` | `eom_err_cnt[15:0]` — Lower 16 bits of 19-bit EOM accumulator (`{0x09[2:0], 0x0C[15:0]}`, `0..524,287`) |
| **`0x0D`** | RO | `0x0000` | **`vco_cnt_q[15:0]`** — 16-bit saturating VCO frequency count over **`256`** `clk` cycles on `f_VCO / 128`: **`f_VCO = f_ref * fcnt / 2`** (`f_ref >= 0.671 MHz` prevents saturation up to `22 GHz`) |
| **`0x0E`** | RO | — | `{ui_in[6:5], 6'd0, uio_in[7:0]}` — Live GPIO input readback |
| **`0x10`** | RO | `0x0000` | `snap_main[15:0]` — 2-word (`2 × 8b`) error-triggered snapshot (`[7:0]` = exact failing word `T`, `[15:8]` = burst word `T+1` via `rx_d_s2`; `0x11..0x17` unmapped) |
| **`0x18/19`** | RO | `0x0000` | **`rx_bit_live_w[15:0]` (`0x18`) & `rx_bit_live_w[31:16]` (`0x19`)** — 32-bit saturating locked RX bit counter (`word_cnt × 8`, frozen while `0x09[4] = 1`) |
| **`0x7F`** | RO | **`0xA55A`** | Hardwired SPI Alive Echo (`0xA55A`); all unmapped addresses (`0x05`, `0x0F`, `0x11..0x17`, etc.) return **`0x22C2`** |

### 2.2 Option B Full Core CSR Map (`rtl/tt_um_sigelink_2x2_canary.v`, `ID = 0x22C4`, 16-Bit Core)

| Addr | Access | Reset | Exact Verified Bitfield Definition (`tt_um_sigelink_2x2_canary.v`) |
| :---: | :---: | :---: | :--- |
| **`0x00`** | R/W | `0x0100` | `{pam4_en[15], prec_en[14], lb_dig[13], pat_mode_i[12:10], ch_sel[9:8], atest_sel[7:5], err_burst[4:1], err_inj[0]}` (`pat_mode_i`: `0`=PRBS-7, `1`=PRBS-15, `2`=PRBS-31, `3`=32b arb `0x04/05`, `4`=72-CID, `5`=Gray PAM-4 `0x1BE4`; `[11:10]` wired to analog `PAT_MODE[1:0]`) |
| **`0x01`** | R/W | `0x2B56` | `{ffe_pre_cfg[15:12], ffe_main_cfg[11:8], ffe_post_cfg[7:4], ctle_boost_cfg[3:0]}` |
| **`0x02`** | R/W | `0x4700` | `{dfe_h1_cfg[15:12], vco_band[11:8], pdn_agg_en[7], pdn_agg_div[6:5], pdn_agg_str[4:1], ber_clr[0]}` (`vco_band[3:0]` = `VCO_SW[3:0]`) |
| **`0x03`** | R/W | `0x0020` | `{eom_start[15], eom_dwell[14:13], dig_quiet_bist[12], eom_pi_code[11:6], eom_vref_dac[5:0]}` (`eom_dwell`: `16/256/2048/16384` words + 8-cyc settle; `eom_pi_code[1:0]` wired to `EOM_PI[1:0]`) |
| **`0x04/05`** | R/W | `0x0001/0000` | `csr_pat_lo[15:0]` (`0x04`) & `csr_pat_hi[15:0]` (`0x05`) — Mode 3 32-bit arbitrary pattern (default lone-`1`) |
| **`0x06`** | R/W | `0x0000` | `{os_cal_start[15], fcnt_start[14], os_ovrd_en[13], os_ovrd_val[12:7], snap_arm[6], div128_sel[5], vco_gm_boost[4:3], can_ro_en[2], 2'd0}` |
| **`0x07`** | R/W | **`0x0000`** | `{rx_ext_en[15], temp_10x_sel[14], vref_ext_sel[13], eom_tap_sel[12], ldo_trim_cfg[11:9], clk_src_sel[8:7], blk_en_mask[6:0]}` (`blk_en_mask` = `{EN_EOM, EN_RX, EN_LB, EN_TX, EN_DIV, EN_VCO, EN_BIAS}`, all `0` safe-off at boot) |
| **`0x08`** | RO | — | `{os_cal_done[15], fcnt_done[14], eom_done[13], prbs_lock[12], rx_los_s1[11], snap_done[10], 4'd0, rx_os_dac_cfg[5:0]}` *(sign-magnitude `{sign[5], mag[4:0]}`, reset `0`)* |
| **`0x09`** | R/W+RO | `0x0000` | `{eom_raw_ones[15], eom_gate_en[14], eom_word_sel[13:10], eom_bit_sel[9:6], err_trig_snap[5], ber_latch[4], spare_rw[3], eom_err_cnt[18:16](RO)}` *(4-bit `eom_word_sel` covers all 16 words of 72-CID cleanly)* |
| **`0x0A/0B`** | RO | `0x0000` | Atomic `ber_snap_q[15:0]` (`0x0A`) & `ber_snap_q[31:16]` (`0x0B`) — Sticky-saturating 32-bit BER error counter (`0xFFFF_FFFF` cap, unconditional carry flush on `ber_latch = 1`) |
| **`0x0C`** | RO | `0x0000` | `eom_err_cnt[15:0]` — Lower 16 bits of 19-bit EOM accumulator (`{0x09[2:0], 0x0C[15:0]}`, `0..524,287`) |
| **`0x0D`** | RO | `0x0000` | **`vco_fcnt_val[15:0]`** — 16-bit saturating VCO frequency count over **`512`** `clk` cycles on `f_VCO / 128`: **`f_VCO = f_ref * fcnt / 4`** (`f_ref >= 1.343 MHz` prevents saturation up to `22 GHz`) |
| **`0x0E`** | RO | — | `{ui_in[6:5], 6'd0, uio_in[7:0]}` — Live GPIO input readback |
| **`0x10..17`** | RO | `0x0000` | Cycle-aligned 32-bit snapshots (`rx_d_s3` / `rx_mon_s3`): `snap_main[0..1]` (`0x10..0x11`, aliased `0x12..0x13`) & `snap_mon[0..1]` (`0x14..0x15`, aliased `0x16..0x17`) |
| **`0x18/19`** | RO | `0x0000` | **`rx_bit_snap_w[15:0]` (`0x18`) & `rx_bit_snap_w[31:16]` (`0x19`)** — 32-bit saturating locked RX bit counter (`word_cnt × 16`, latched atomically with `ber_snap_q`) |
| **`0x7F`** | RO | **`0xA55A`** | Hardwired SPI Alive Echo (`0xA55A`); all unmapped addresses (`0x0F`, etc.) return **`0x22C4`** |

### 2.3 Verified Cross-Tile Equations (Mechanically Checked Against RTL)

| Quantity | Option A (`0x22C2`) | Option B (`0x22C4`) | Notes & Caveats |
| :--- | :--- | :--- | :--- |
| **VCO Frequency from `0x0D`** | $f_{\text{VCO}} = f_{\text{ref}} \cdot \text{fcnt} / 2$ | $f_{\text{VCO}} = f_{\text{ref}} \cdot \text{fcnt} / 4$ | Both count `f_VCO / 128` (`<= 141 MHz`); OptA gates `256` `clk` cycles (`256/128 = 2`), OptB gates `512` cycles (`512/128 = 4`). At `16 GHz` & `f_ref = 10 MHz`: OptA `fcnt = 3,200`, OptB `fcnt = 6,400`. |
| **Divided Output Pin `uo_out[3]`** | $f_{\text{VCO}} / 512$ (`31.25 MHz @ 16G`) | $f_{\text{VCO}} / 512$ (`31.25 MHz @ 16G`) | Analog `/128` → digital `vco_pre4` (`/4`) → `uo_out[3]`. In OptA, `ua[1]` also exports `f_VCO / 128` (`125 MHz`). |
| **Line BER (Self-Sync PRBS)** | $\text{BER}_{\text{line}} = \dfrac{\text{ber\_err\_cnt}}{3 \cdot \text{rx\_bit\_cnt}}$ | $\text{BER}_{\text{line}} = \dfrac{\text{ber\_err\_cnt}}{3 \cdot \text{rx\_bit\_cnt}}$ | Self-synchronizing PRBS-7/15/31 checkers (`x^7+x^6+1`, `x^15+x^14+1`, `x^31+x^28+1`) emit **`3` error bits per isolated 1-bit line error**. Read `0x0A/0B` + `0x18/19` while holding `0x09[4] = 1`. |
| **Sign-Magnitude Offset DAC** | $V_{\text{os}} = (-1)^{\text{sign}} \cdot \text{mag} \cdot \text{LSB}$ | $V_{\text{os}} = (-1)^{\text{sign}} \cdot \text{mag} \cdot \text{LSB}$ | `sign = cfg[5]`, `mag = cfg[4:0]`, reset = `6'd0` (`0 mV` offset). `sign = 0` cancels `+Vos`; `sign = 1` cancels `-Vos`. |

### 2.4 Combo Die Site 3 Unchained (`0x22C8`) CSR Delta & Exact 35-Port Map (`openmpw_combo_signoff.json`)

**Site 3 (`tt_um_sigelink_unchained_dig`, SPI ID `0x22C8`, Alive `0xA55A`)** inherits the exact 16-bit CSR map, atomic `ber_latch` (`0x09[4]`), `512`-cycle VCO counter (`f_VCO = f_ref * fcnt / 4`), and 6-bit sign-magnitude SAR of Site 1 (`0x22C4`), replacing `CSR 0x02[15:12]` (reset `0x0700`) with three alias-free static controls gated clocklessly by `PAD_SAFE_KILL_N`:
- `0x02[13:12]` → **`tx_slew_cfg[1:0]`** (reset `2'b00` fastest edge; real RC-PEX rise times `31.34 / 48.94 / 96.56 / 124.67 ps` = **`3.98×`** slowdown, `594.2–608.4 mVppd` steady)
- `0x02[14]` → **`dcc_en`** (reset `1'b0`; enables `dcc_hr_1v2`, cutting `15.59 GHz` DCD `3.237 → 0.320 ps` = **`10.1×`** in real RC-PEX)
- `0x02[15]` → **`rf_ext_en`** (reset `1'b0`; routes South TX `32 Gb/s` `397.1 mVppd` & East RX `100 µm` Bridged-T GSSG launches)

| Edge / Group | Count | Exact `sigelink_openmpw_combo_2x2mm` Port Names (`35` Total, `0` Rogue) | Verified Placement, Length & Isolation (`openmpw_combo_signoff.json`) |
| :--- | :---: | :--- | :--- |
| **North Digital IO** | `16` | `PAD_IOVSS`, `PAD_IOVDD`, `PAD_VSS`, `PAD_VDD_IO`, `PAD_REF_CLK`, `PAD_RST_N`, `PAD_SAFE_KILL_N`, `PAD_SPI_SCK`, `PAD_SPI_CS_N`, `PAD_SPI_MOSI`, `PAD_SPI_MISO`, `PAD_UO_DIV_MON`, `PAD_UO_SYNC_ERR`, `PAD_ENA_S1_OPTB`, `PAD_ENA_S2_OPTA`, `PAD_ENA_S3_UNCH` | `16× sg13g2_io` (`X = 115..1390`, `Y = 1898`) driving `14`-gate `combo_site_io_mux` (`0` MISO contention; active-low `PAD_SAFE_KILL_N`). |
| **North-East Site 2 Analog** | `6` | `PAD_UA0_ATEST`, `PAD_UA1_VCO_DIV`, `PAD_UA2_TH_P`, `PAD_UA3_TH_N`, `PAD_UA4_VREF_EXT`, `PAD_UA5_KELVIN` | Wide-`TM1` routes to Site 2 (`0x22C2`, R180): `247.7 / 196.2 / 144.7 / 105.3 / 156.9 / 208.4 µm` (all `<= 250 µm`). |
| **West Isolated Power** | `5` | `PAD_VDPWR_S1`, `PAD_VDPWR_S2`, `PAD_VAPWR_S2`, `PAD_VDD_S3`, `PAD_VCC_S3` *(dual bondwires each + `5× PAD_VSS` star-GND @ `X = 100`, `Y = 500..1620`)* | Fully isolated supplies per site (`VCC_S3` dedicated low-noise `1.20 V` analog rail for Site 3; `6×` total `PAD_VSS` pads). |
| **South TX & East RX GSSG** | `4` | `PAD_TXN`, `PAD_TXP` (South `X = 1420`, `Y = 65`); `PAD_RXN`, `PAD_RXP` (East `X = 1935`, `Y = 738` R90) | `100 µm` Bridged-T GSSG (`136.3 µm` TX / `125.2 µm` RX launch to tile edge); `548.7 µm` TX↔VCO, `605.8 µm` TX↔RX coil, `794.2 µm` TX↔RX pad. |
| **Site 4 Active Coupons** | `4` | `PAD_CAL_VCO_A`, `PAD_CAL_VCO_B` (`cal_tm2_ind_vco`); `PAD_TLP_PAD`, `PAD_TLP_VDD` (`cal_esd_tlp_pad`) | `7/7` coupons (`cal_gsg_{open,short,thru}`, `cal_tm1_ind_{clean,ovtm2}`, `cal_tm2_ind_vco`, `cal_esd_tlp_pad`) placed `674.2–1112.6 µm` from Site 3 VCO (`0` DRC, LVS MATCH). |

---

## 3. Hardened Companion Evaluation Carrier PCB Architecture & BOM

### 3.1 Dual-Carrier Mechanical Architecture (TT QFN Breakout Motherboard + OpenMPW Bare-Die Option)

Tiny Tapeout delivers packaged chips soldered onto the official **`breakout-ihp-qfn`** daughterboard (which integrates the RP2040/mux headers and an on-board `AP2112K-1.2` core LDO), NOT as loose QFN packages. Accordingly, the `100 × 80 mm` 4-layer carrier PCB (FR4 / Rogers RO4350B, `L1` `50 Ω` RF & guard-ringed analog / `L2` unbroken solid `GND` / `L3` split `VDPWR` & `VAPWR` + SPI/I2C / `L4` USB-C host, jumpers, thermal-chuck landing pad) supports two build configurations:

1. **Configuration 1 — TT QFN Breakout Motherboard (`Option B` primary, `Option A` if custom `VAPWR` breakout):**
   - Low-profile female pin-header dock accepting the official **`breakout-ihp-qfn`** directly, with a jumper bypassing the breakout's on-board `AP2112K-1.2` so the motherboard's `LT3045` + `INA228` power/measurement tree supplies `VDPWR` cleanly (or monitors `AP2112K-1.2` in series).
   - **Mezzanine Active Buffer Card (`<= 1 cm` from breakout pin):** A compact vertical/straddle mezzanine PCB plugging directly onto the breakout's `ua[0..1]` / `uo_out[3]` pin headers keeps the `LTC6268` input within **`<= 1 cm`** of the breakout pin (eliminating long harness stubs). Because breakout trace + header capacitance adds `~5–10 pF` on top of the `~5 pF` on-chip/QFN load (`10–15 pF` total behind a `~400 Ω` `tt_asw` switch), the analog RC pole shifts from `79.6 MHz` (`5 pF`) to **`39.8 MHz` (`10 pF`, `-2.09 dB @ 31.25 MHz`)** or **`26.5 MHz` (`15 pF`, `-3.78 dB @ 31.25 MHz`)** — explicitly accounted for in the playbook.
   - **TT Project-Select Mux Sequence:** Firmware on the carrier `RP2040` (or docked TT demo controller) explicitly drives the Tiny Tapeout project-select shift/address mux to select our tile address before asserting `ena = 1`.
2. **Configuration 2 — OpenMPW Bare-Die / Open-Cavity Carrier Option (`Option A` `3.3 V` primary + Hook 7 H-Probe):**
   - Replaces the breakout dock with a direct **Chip-on-Board (COB) / open-cavity QFN** landing pad bonded directly to `VAPWR` (`3.30 V`), `VDPWR` (`1.20 V`), `VGND`, `ua[0..7]`, and the 43 digital signals (`<= 5 mm` to the `LTC6268` buffer, `~5 pF` total load → `79.6 MHz` pole).
   - **Mandatory for Hook 7 Near-Field H-Probe:** Exposes bare silicon above the `TM1` LC-VCO spiral so a `16 GHz` micro-loop near-field H-probe can capture `1–100 MHz` offset phase noise without plastic mold attenuation.

### 3.2 Hardened Analog/Power Schematic Block Diagram (All M1–M5 PCB Bugs Closed)

> **Figure (reproducible via `./scripts/reproduce_all.sh --figures-fast` / `--figures`):** Hardened Rev 6.4 Companion Evaluation Carrier PCB Architecture (`figures/fig6_eval_board_architecture.png`)

```text
  +5.0V USB/Bench ──┬──► AD5270-50k VDD (+5.0V! VLOGIC=+3.3V -> VA<=3.30V safe)
                    │
                    ├──► LT3045 #1 (VDPWR, EN w/ 100k PD, R_ILIM = 1.50k -> 100 mA spec!)
                    │      SET ◄─ JP_VDPWR_SAFE (SPDT, default pins 1-2 = fixed 12.0k -> 1.200V POR!)
                    │               pins 2-3 = 10.8k + (AD5270-50k || 2.37k) -> 1.080–1.306 V (1.317 V open-pot ceil <= 1.320 V)
                    │      OUT ──► [100 mOhm Kelvin || JP_SLEEP 10.0k (0.1%)] ──► INA228 #1 ──► DUT VDPWR
                    │
                    └──► LT3045 #2 (VAPWR, OptA ONLY, EN w/ 100k PD, R_ILIM = 1.50k -> 100 mA spec!)
                           SET ◄─ JP_VAPWR_SAFE (SPDT, default pins 1-2 = fixed 33.0k -> 3.300V POR!)
                                    pins 2-3 = 29.4k + (AD5270-50k || 3.57k) -> 2.940–3.273 V (3.297 V open-pot ceil <= 3.300 V)
                           OUT ──► [100 mOhm || JP_SLEEP 10.0k] ──► INA228 #2
                                     ├── (Normal: JP_PSRR_DECAP CLOSED) ──► 10uF+100nF+3.6V TVS ──► DUT VAPWR
                                     └── (Test 9a: JP_PSRR_DECAP OPEN)  ──► ZFBT-4R2GW+ ──► [10R+100nF snubber]
                                                                               └──► SMA_PSRR_REF (Kelvin) ──► DUT VAPWR

  DAC80504 (+3.3V, REF-DIV /2, GAIN x2, RSTSEL=GND -> 0..2.500V, 38.15 uV/LSB):
    Ch B ──► Precision 2:1 Divider (10.0k/10.0k 0.1% -> <= 1.250 V hard ceil, 19.07 uV/LSB)
         ──► Unity Buffer (+3.3V) ──► 1k + BAV199 (<5 nA) ──► ua[4] (UA4_VREF_EXT)

  Mezzanine High-Z & ADC Chain (<= 1 cm from breakout pin):
    ua[0] (ATEST) ──► LTC6268 (+5V, 0.45 pF) ──┬──► [Opt 2:1 Div] ──► ADS127L11 (REF6225=2.5V, AINN=+1.250V)
    ua[5] (Kelvin)──► SMA_KELVIN_UA5 (Direct PSRR) & ADC (AINP linear range -1.25V .. +3.75V: zero saturation!)
    ua[1] (/128) or uo_out[3] (/512) ──► LTC6268 ──► LMH6702 / OPA695 (50 Ohm driver, ±5.0V, >100 mA, >3100 V/us)
                                                  ──► 49.9 Ohm back-term ──► SMA2 (FSWP / E5052B)
```

### 3.3 Engineering Closure of Every Carrier PCB & BOM Hazard

1. **`AD5270` Supply Headroom, Strict `<= 1.320 V` / `<= 3.300 V` Bounded Margining & POR Fail-Safe (`JP_VDPWR_SAFE` / `JP_VAPWR_SAFE`):**
   - Both `AD5270-50k` digital potentiometers are powered from **`VDD = +5.0 V`** (`VLOGIC = +3.3 V`), maintaining `> 1.70 V` headroom above the `2.940–3.297 V` `VAPWR` `SET` pin (preventing ESD diode conduction into `VDD` that corrupts `LT3045`'s `100 µA` `I_SET`).
   - A **hardware SPDT default-safe jumper (`JP_VDPWR_SAFE`)** defaults (pins 1–2) to a **fixed `12.0 kΩ (0.1%)` (`1.200 V` exact) resistor** on `VDPWR` `LT3045` `SET` at POR. Moving `JP_VDPWR_SAFE` to pins 2–3 enables hardware-bounded corner-proxy margining (`10.8 kΩ + (AD5270-50k || 2.37 kΩ)` → **`1.080–1.306 V`** across codes `0..1023`, **`1.317 V` hard open-pot ceiling `<= 1.320 V`** — strictly within IHP SG13G2 `1.20 V ± 10%` thin-oxide rating with zero shared-rail overdrive).
   - Likewise, **`JP_VAPWR_SAFE`** defaults (pins 1–2) to **fixed `33.0 kΩ (0.1%)` (`3.300 V` exact)**; moving to pins 2–3 selects **`29.4 kΩ + (AD5270-50k || 3.57 kΩ)`** → **`2.940–3.273 V`** across codes `0..1023`, **`3.297 V` hard open-pot ceiling `<= 3.300 V`**, enforcing strict IHP `sg13_hv_*` `V_GS <= 3.30 V` oxide derating even if the digipot opens.
   - **`INA228 ALERT` POR Caveat:** Because `INA228 ALERT` defaults **disabled at POR** until programmed over I2C, zero-firmware fail-safe protection is guaranteed strictly in hardware by: (a) `100 kΩ` pull-downs holding `LT3045 EN = LOW` until MCU boot, (b) `JP_VDPWR_SAFE` (`12.0 kΩ` = `1.200 V`) and `JP_VAPWR_SAFE` (`33.0 kΩ` = `3.300 V`), and (c) hardware `LT3045 ILIM` (`100 mA`). Once armed, `INA228 ALERT` drives `SAFE_KILL_N` and gates both `LT3045 EN` pins.
   - **Option A Power Sequencing:** Firmware raises `VDPWR` (`1.20 V`) **first**, verifies `PGOOD`, and only then raises `VAPWR` (`<= 3.30 V`) — avoiding the indeterminate `lvl_1v2_to_3v3` shifter state when `VDD_1V2 = 0` and `VAPWR = 3.3 V`.
2. **`LT3045` Guaranteed `100 mA` `ILIM` & Switched `10 kΩ` Sleep-Current Shunt:**
   - Both `LT3045` regulators use **`R_ILIM = 1.50 kΩ (1%)`**, setting **`I_LIM = 150 mA·kΩ / 1.50 kΩ = 100.0 mA`** — strictly within the `LT3045` datasheet guaranteed `ILIM` minimum (`>= 100 mA`).
   - Across the active `100 mΩ` Kelvin shunt (`10.0 mV` drop @ `100 mA`), `INA228`'s `±1 µV` input offset creates a **`±10 µA` current floor**, which cannot directly verify `< 1 µA` (`0.218 µA` OptB CDL / `0.265 µA` PEX; `0.023 µA` OptA CDL) sleep leakage. A **jumper-switched precision `10.0 kΩ (0.1%)` sleep-sense shunt (`JP_SLEEP`, shorted in active mode)** develops `10 mV / µA` (`0.1 nA` offset floor), OR a **bench SMU (`Keithley 2450`, `10 µA` `I_OFF` range)** connects directly via the `VDPWR`/`VAPWR` banana-sense header for sleep audits.
3. **`DAC80504` Configuration, `BAV199` Ultra-Low-Leakage Clamps & Hardware `2:1` Limiter on `ua[4]`:**
   - `TI DAC80504` runs on single **`+3.3 V` `VDD`** configured with **`REF-DIV = ÷2`, `GAIN = ×2`, and `RSTSEL = GND`** (meeting internal `2.5 V` ref headroom `V_REF/2 = 1.25 V <= VDD - 1.2 V`, producing `0–2.500 V` at `38.15 µV/LSB`, booting to `0.000 V`).
   - All analog clamp diodes are ultra-low-leakage **`BAV199`** dual series silicon diodes (**`< 5 nA` typ @ `25 °C`** → `< 5 µV` error across `1 kΩ`, eliminating the `2–100 mV` Schottky leakage error).
   - **`ua[4]` (`UA4_VREF_EXT`) Hardware Ceiling:** `DAC80504` Ch B passes through a **precision `2:1` resistive divider (`10.0 kΩ / 10.0 kΩ`, `0.1%`, `15 ppm/°C`)** + unity-gain `+3.3 V` buffer (`OPA320`) + `1 kΩ` + `BAV199` clamp, enforcing a **hardware `<= 1.250 V` hard ceiling (`19.07 µV/LSB`)** so software faults can never overdrive `VREF_EXT` above `1.250 V` (layered atop the on-die absolute bandgap OVP clamp that caps `VCC_CML` at `2.360–2.409 V <= 2.60 V` even under a `2.50 V` fault).
4. **PSRR Injection Safety (`ZFBT-4R2GW+`, `JP_PSRR_DECAP`, Snubber, `SMA_PSRR_REF` & Direct Kelvin `SMA_KELVIN_UA5`):**
   - During normal operation, **`JP_PSRR_DECAP` is CLOSED**, keeping the `LT3045` `10 µF` output capacitor + local `100 nF` + `3.6 V` TVS directly at the DUT `VAPWR` pin (bypassing the bias-tee choke completely).
   - During Test 9a ONLY, `JP_PSRR_DECAP` is opened to insert **`Mini-Circuits ZFBT-4R2GW+`** (`~100 µH` choke, **`4.5 Ω` DCR** = `216 mV` drop @ `48 mA` / `450 mV` @ `100 mA` — compensate via `LT3045` setpoint while keeping DUT `VAPWR <= 3.30 V` monitored at `SMA_PSRR_REF`). A **`10 Ω + 100 nF` RC snubber** damps inductive kick on load steps, `SMA_PSRR_REF` measures exact injected `V_ac(f)` at the DUT `VAPWR` pin, and **`SMA_KELVIN_UA5`** taps passive `ua[5]` directly for uncorrupted LDO PSRR measurement with VNA ground-loop isolation.
5. **High-Speed Buffer (`LTC6268` → `LMH6702` / `OPA695`) & Non-Saturating `ADS127L11` ADC Chain:**
   - `ADI LTC6268` (`+5.0 V`, `C_in = 0.45 pF`, `400 V/µs`, `±25 mA` output limit) acts strictly as a high-Z mezzanine input follower, cascading into a **`50 Ω` wideband current-feedback cable driver (`TI LMH6702` or `OPA695`, split `±5.0 V` via charge-pump inverter, `> 100 mA` output drive, `3,100–4,300 V/µs` slew rate)** driving `49.9 Ω` back-term → `SMA2` (`100 Ω` total load without current clipping).
   - **Slew-Rate Audit:** A `3.3 Vpp` sine at `31.25 MHz` (`uo_out[3]`) requires $\pi f V_{pp} = 324.0\text{ V/}\mu\text{s}$ (`LTC6268` `400 V/µs` passes with margin; a `1.2 Vpp` core-level signal requires `117.8 V/µs`), whereas `1.2 Vpp` at `125 MHz` (`ua[1] = f_VCO/128`) requires `471.2 V/µs` (`> 400 V/µs`), so `ua[1]` uses a capacitive-compensated `2:1` resistive input tap (`0.6 Vpp` → `235.6 V/µs` inside `LTC6268`) before the `LMH6702`/`OPA695` `50 Ω` stage.
   - **`ADS127L11` (`AVDD1 = +5.0 V`, `REF6225 = 2.500 V`)** operates with **`AINN = +1.250 V`** (buffered `REF6225 / 2` bipolar-offset reference), yielding a linear differential input span of **`-1.250 V .. +3.750 V` on `AINP`** so `2.40 V` (`ua[5]`) and `3.30 V` (`VAPWR`) never saturate `V_REF = 2.50 V` while preserving full `24`-bit resolution on `61 mV` `ΔV_BE` measurements. A jumper-selectable **`2:1` precision divider** covers rails `> 3.75 V`.
6. **Thermal Metrology:** `TI TMP117` (`±0.1 °C`) sits in a via-stitched pocket `1.5 mm` adjacent to the thermal-chuck landing pad, paired with a **chuck / exposed-paddle RTD thermocouple (Pt1000 / Type-K)** directly contacting the QFN exposed paddle to calibrate out board-to-die thermal gradient $\Delta T_{\text{board-die}} = P_{\text{die}} \cdot \theta_{JB}$.

### 3.4 Hardened Companion Carrier Key-Component BOM (`$196.35` Key BOM, `129` Line Items, `0/77` Single-Pin Nets)

*Companion CAD & Live Co-Sim Bring-Up Automation:* The full ERC-clean 4-layer RO4350B/FR-4 KiCad 8 schematic hierarchy (`sigelink_eval_carrier.kicad_pro`, root + 3 sub-sheets, all `<= 100 KiB`, max `96,695 B`), **`129`-component / `408`-pin / `77`-net (`0/77` single-pin nets, `0` unconnected pins, `0` shorted nets)** BOM CSV (`sigelink_eval_bom.csv`), stackup/DRC JSON, and pin-to-wire netlist ERC report (`kicad_erc_report.json`) live under `eval_pcb/sigelink_eval_carrier/` (generated by `eval_pcb/gen_eval_kicad.py`, audited in `sim/results/eval_pcb_and_bringup_signoff.json`). Bench SPI bring-up, CSR sweeps, BER/EOM scans, and **true Python-drives-RTL live co-simulation (`IverilogPipeTransport`, `289` live SPI transfers on Option B `0x22C4` and `417` live SPI transfers on Option A `0x22C2`, hard `<= 10 MHz` SPI clock cap rejecting `12 MHz`)** are automated by `scripts/sigelink_bringup.py`.

| RefDes | Part Number | Supply Rail | Verified Function & Key Spec |
| :--- | :--- | :---: | :--- |
| `U1, U2` | **`ADI LT3045`** (×2) | `+5.0 V` in | Ultra-low-noise LDOs (`0.8 µV_rms`, `76 dB` PSRR) for `VDPWR` & `VAPWR`; **`R_ILIM = 1.50 kΩ` (`100 mA`)** on both; `100 kΩ` `EN` pull-down. |
| `U3, U4` | **`ADI AD5270-50k`** (×2) | **`+5.0 V` `VDD`**, `+3.3 V` `VLOGIC` | 10-bit SPI digipots behind `JP_VDPWR_SAFE` (`12.0 kΩ` POR; `10.8 kΩ` + `2.37 kΩ` → `<= 1.317 V`) & `JP_VAPWR_SAFE` (`33.0 kΩ` POR; `29.4 kΩ` + `3.57 kΩ` → `<= 3.297 V`) SPDT jumpers. |
| `U5, U6` | **`TI INA228`** (×2) | `+3.3 V` | 20-bit I2C power monitors across `100 mΩ` Kelvin shunts (`±10 µA` floor) + jumper-switched `10.0 kΩ (0.1%)` sleep-sense shunts (`0.1 nA` floor) + `ALERT` → `SAFE_KILL_N`. |
| `U7` | **`TI DAC80504`** | `+3.3 V` single | Quad 16-bit DAC (`REF-DIV ÷2 / GAIN ×2 / RSTSEL = GND`, `0–2.500 V`); Ch B feeds precision `2:1` divider (`<= 1.250 V`) + `OPA320` + `1 kΩ` + **`BAV199`** to `ua[4]`. |
| `D1..D4` | **`BAV199`** | `VAPWR / GND` | Ultra-low-leakage dual silicon clamp diodes (`< 5 nA` typ @ `25 °C` → `< 5 µV` across `1 kΩ`). |
| `U8, U9` | **`ADI LTC6268`** (×2) | `+5.0 V` single | Mezzanine (`<= 1 cm` from breakout pin) ultra-low-`C_in` (`0.45 pF`) high-Z input followers for `ua[0]` & `ua[1]`/`uo_out[3]`. |
| `U10` | **`TI LMH6702`** (or `OPA695`) | `±5.0 V` split | Wideband `50 Ω` high-current CFB cable driver (`> 100 mA`, `> 3,100 V/µs`, dedicated `-5.0 V` rail) cascading after `LTC6268` into `49.9 Ω` → `SMA2`. |
| `U11, U12` | **`TI ADS127L11` + `REF6225`** | `+5.0 V` `AVDD1` | 24-bit ADC (`V_REF = 2.500 V`) biased at **`AINN = +1.250 V`** (`-1.25..+3.75 V` range) + jumper-selectable `2:1` divider. |
| `U13` | **`Mini-Circuits ZFBT-4R2GW+`** | Series `VAPWR` (jumpered) | `0.1 MHz` (`100 kHz`) `– 4.2 GHz` bias-T (`~100 µH` choke, `4.5 Ω` DCR) isolated by `JP_PSRR_DECAP`, damped by `10 Ω + 100 nF` snubber, sensed at `SMA_PSRR_REF` (pair with direct passive `SMA_KELVIN_UA5` + VNA ground-loop isolation for Test 9a). |
| `U14, T1` | **`TI TMP117` + Chuck Pt1000 RTD** | `+3.3 V` | Adjacent `±0.1 °C` PCB sensor (`1.5 mm` pocket) + direct exposed-paddle / thermal-chuck RTD for board-to-die thermal gradient calibration. |
| `U15` | **`RP2040` / `FT232H`** | `+3.3 V` | USB-C SPI (**`<= 10 MHz` hard CLI cap**) + I2C + TT project-select mux controller; manages `VDPWR`-before-`VAPWR` sequencing & `INA228` alert programming. |

### 3.5 4-Site Combo Die KiCad 8 COB/RF Adapter Mezzanine (`eval_pcb/sigelink_combo_adapter/`) & Multi-Site Bring-Up CLI

To mount the bare **`2.0 × 2.0 mm` 4-Site OpenMPW Combo Die (`sigelink_openmpw_combo_2x2mm`)** onto the hardened eval carrier above without duplicating carrier instrumentation, `eval_pcb/gen_combo_adapter_kicad.py` generates a dedicated ERC-clean **`75 × 65 mm` 4-layer COB/RF adapter mezzanine** (`eval_pcb/sigelink_combo_adapter/`, `combo_adapter_erc_report.json` & `combo_adapter_stackup.json`):
- **RF Stackup & COB Assembly:** `L1` ENEPIG gold-bondable RF CPWG / `254 µm` **Rogers RO4350B** (`ε_r = 3.66`, `tan δ = 0.0037`) / `L2` solid RF `GND` + thermal via array / `1000 µm` Isola 370HR FR-4 / `L3` isolated per-site power islands (`VDPWR_S1`, `VDPWR_S2`, `VAPWR_S2`, `VDPWR_S3`, `VCC_S3`) / `L4` carrier dock (`J20` mates 1-to-1 with `J_TT_QFN_DOCK`). South TX & East RX use dual-parallel `25 µm` Au wedge bonds (`<= 450 µm` → `~150 pH / 30 fF`, `15.66 dB` ERL @ `32G`) into `ATC 550L` `40 GHz` DC blocks and `4×` `40 GHz` `2.92 mm` end-launch K-connectors (`J21..J24`) plus an on-board `20 mm` `50 Ω` CPWG Thru calibration pair (`J25/J26`). Dam-only encapsulation around North/West low-speed bonds leaves South/East GSSG and all 7 Site 4 probe coupons exposed for direct wafer probing.
- **Dedicated Bounded Site 3 `VCC_S3` Supply & Isolation Jumpers:** `U20` (`LT3045`, `R_ILIM = 1.50 kΩ` `100 mA`, `100 kΩ` EN pull-down) + `JP_VCC_S3_SAFE` (`12.0 kΩ` fixed `1.200 V` POR; trim `10.8 kΩ + (AD5270-50k || 2.37 kΩ)` → `1.080–1.306 V`, open-pot `1.317 V <= 1.320 V` hard ceiling) + `U21` (`INA228`, `100 mΩ || JP_SLEEP_S3 10.0 kΩ`, `ALERT` → `SAFE_KILL_N`), plus per-site power isolation (`JP23..JP27`) and exclusive enable jumpers (`JP28..JP30` w/ `10 kΩ` pull-downs).
- **Strict Cross-Sheet ERC & Mutation Gate:** `59` BOM line items (`$232.68`, incorporating exact `PCB-SIM-2` 4-decade MLCC `10 µF 0805 + 1 µF 0402 + 100 nF 0402 + 10 nF 0201` + `1.0 Ω 0402 / 100 nF 0402` damping snubber banks `C31..C42`, `R31..R33` on `PAD_VDPWR_S1`, `PAD_VAPWR_S2`, and `PAD_VCC_S3`), `196` pins, `196` wires, `0` unconnected pins, **`0/56` single-pin nets**, `0` duplicate UUIDs, max sheet `82,930 B <= 100 KiB`, exact `31/31` wirebonded pad parity (`+4` Site 4 probe-only = `35/35` CDL), and **`4/4` ERC mutation tests caught** (dangling net, duplicate UUID, unbounded LDO, unbalanced S-expression).
- **Multi-Site Bring-Up CLI (`scripts/sigelink_bringup.py`):** Supports `set-site3` (`CSR 0x02[15:12]` `{rf_ext_en, dcc_en, tx_slew_cfg[1:0]}`), `combo-ab-compare`, and full live `IverilogPipeTransport` RTL co-simulation across all three digital sites (**`1,010` total live SPI transfers**: `289` Site 1 `0x22C4` + `417` Site 2 `0x22C2` + `304` Site 3 `0x22C8`, all PASS, enforcing the hard `<= 10 MHz` SPI cap).
- **Board-Level Electrical, 3D EM, PDN & Physical `.kicad_pcb` Verification (`PCB-SIM-1..4`):**
  - `PCB-SIM-1/2` (`eval_pcb/sim/verify_pcb_power_afe_pdn.py` -> `sim/results/eval_pcb_sim_power_pdn.json`, `18/18` live `ngspice-47` PASS): bounded `LT3045` open-pot ceilings (`VDPWR/VCC_S3 = 1.3169 V <= 1.320 V`, `VAPWR = 3.2969 V <= 3.300 V`, `T_j <= 67.3 °C @ 50 °C` amb), `INA228 ALERT -> SAFE_KILL_N` `1.44 µs` fault trip (`0.00 mV` overshoot), `JP_SLEEP 10.0 kΩ` (`180×–3,726×` above `INA228` `±1 µV` offset), `DAC80504 + BAV199` (`1.250000 V` ceiling, `4.91 µV` leakage), `LTC6268 + LMH6702` `337.3 MHz` BW (`399.9 V/µs` slew), `ZFBT-4R2GW+` + `10 Ω / 100 nF` snubber (`8.5×` load-dump kick reduction `38.12 -> 4.46 V`, direct `SMA_KELVIN_UA5` PSRR `<= 0.40 dB` error vs `+13.24 dB` `ATEST` bias), and board `|Z_PDN| <= 0.302 Ω` (`10 kHz – 200 MHz`, `-10 dB` `80–400 MHz` anti-resonance damping).
  - `PCB-SIM-3` (`eval_pcb/sim/run_openems_pcb_launch.py` -> `sim/results/eval_pcb_openems_launch.json`, `12/12` live 3D `openEMS PML_8` `2–40 GHz` PASS on `254 µm` RO4350B): `50 Ω` CPWG `48.4–51.8 Ω` (`|S11| <= -34.5 dB`, `0.155 / 0.242 dB/cm @ 16/28G`), `0402` ATC `550L` `0.75 × 0.65 mm` L2 antipad **`|S11| = -26.13 / -28.50 / -25.78 dB @ 16/28/40G`** (`+5.92 / +10.82 / +5.71 dB` vs solid GND), `2.92 mm` K-launch `|S11| <= -22.58 dB` (`2–36 GHz`), and dual-parallel `25 µm` Au COB wedge bond (`250 µm` span) `|Sdd11| = -24.15 / -21.55 / -13.91 dB @ 8/16/28G`, `|Sdd21| = -0.095 / -0.154 dB @ 16/28G`, `L_bond_eff = 109.3–121.0 pH/leg`.
  - `PCB-SIM-4` (`eval_pcb/gen_combo_pcb_layout.py` -> `eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter.kicad_pcb`, `93.4 KiB` / `95,598 B` & `combo_pcb_drc_report.json`, `14/14` geometric DRC + `4/4` mutation tests PASS): `59/59` BOM footprints (incl. all 3 West 4-decade + `1.0 Ω / 100 nF` snubber banks beside `U23`), `56/56` nets, `415` traces, `254` vias, `10` explicit L2 RF antipad cutouts, `0` opens, `0` copper shorts (`min clearance 0.150 mm`), `|ΔL| = 0.000 mm` TX/RX length match, and `0` Site 4 probe keepout intrusions (`24.74 mm >= 12.0 mm`; `kicad-cli` not installed on host, verified via built-in geometric copper DRC).

> **Figure (reproducible via `./scripts/reproduce_all.sh --figures-fast` / `--figures`):** Eval PCB 3D openEMS RF Launches, Board-to-Die PDN, AFE/Protection & KiCad 8 Copper Layout (`figures/fig8_eval_pcb_em_pdn_layout.png`)

---

## 4. Calibrated Canary Bench Measurement Playbook & Honest Bench Limits

### 4.1 Instrument-by-Instrument Bench Measurement Matrix

| # | Target Silicon Parameter | Applies To | Exact Chip Mode & SPI CSR Sequence | Equipment & Active Pins | Exact Calibrated Equation & Honest Bench Limit |
| :---: | :--- | :---: | :--- | :--- | :--- |
| **1** | **Off-State Safe Leakage** | OptA & OptB | `ena = 0` or `ui_in[7] = 1` (`blk_en_mask = 0x00`) | **Switched `10 kΩ` sleep shunt** (open `JP_SLEEP`) or **SMU `I_OFF` range** (NOT raw `100 mΩ` `INA228` `±10 µA` floor!) | As-built targets (`opta_asbuilt_ldo_and_corners.json`, `optb_hardened_corners.json`): **`0.218 µA`** CDL / `0.265 µA` PEX (OptB @ `1.20 V`) and **`0.023 µA`** (`0.002 µA` `VAPWR` + `0.021 µA` `VDD_1V2`, OptA @ `3.25 V / 1.20 V`, `0` `npn13G2v` catchers). |
| **2** | **Process Corner Canaries (RO & RC)** | OptA (`ua[6..7]`) | Set `can_ro_en = 1` (`0x06[2] = 1`, `safe_on = 1`) | High-Z RF probe on `ua[6]` (`UA6_CAN_RO_OUT`), counter on `ua[7]` (`UA7_CAN_RC_OUT`) | `1.20 V` targets (`sim/results/tt2x2_process_canaries.json`): CMOS RO **`1.027 / 1.580 / 2.273 GHz`** (SS/TT/FF); RC Osc **`68.0 / 107.7 / 166.8 MHz`** (SS/TT/FF). |
| **3** | **As-Built `2.40 V` LDO, Cascoded Bandgap & OVP** | OptA only | `0x07 = 0x0001` (`EN_LDO = 1`); read `atest_sel = 001` (`V_LDO_HALF`) & `010` (`VREF_BG`); enable `vref_ext_sel = 1` (`0x07[13]`), sweep `ua[4]` up to hardware ceiling `<= 1.250 V` | `ua[0]` (`ADS127L11`), `ua[5]` (`UA5_KELVIN_VSENSE` / `SMA_KELVIN_UA5`), `ua[4]` (`DAC80504` ÷2) | As-built `opta_asbuilt_ldo_and_corners.json` (`VAPWR <= 3.30 V`, `0` `npn13G2v` catchers): `V_LDO ≈ 2.418 V` (`V_LDO_HALF ≈ 1.209 V`), `VREF_BG ≈ 1.062 V`, `Iq_LDO = 3.70 mA` (`17.85 mA` chip idle), `12/12` Middlebrook `PM >= 83.5°` (on-die `91.4°–95.5°`, w/ `ua[5]` `100 nF + 2 nH` `83.5°–90.5°`), `18–22 µs` `2 nH` bondwire trap step `-1.38%/+0.49%` (RC-PEX). Real-bandgap + global-MOS-corner (`mos_ss/tt/ff_mismatch`) `N=50` MC: **`2.409 V ± 84.7 mV`** (`V_BG = 1.068 V ± 35.5 mV`). Hardware `2:1` divider caps `ua[4] <= 1.250 V`; on-die OVP caps `V_LDO <= 2.60 V`. |
| **4** | **`ΔV_BE` Junction Temp Sensor** | OptA only | `atest_sel = 000` (`VTEMP_NODE`), toggle `temp_10x_sel` (`0x07[14] = 0 → 1`) | `ua[0]` (`ADS127L11`, `AINN = 1.25 V`), **`TMP117` + Chuck Pt1000 RTD** | `N = 100` MC (`statistical_pda_mc.json`): **`ΔV_BE(27 °C) = 61.467 ± 0.164 mV`**, slope **`0.219 mV/°C`** (`+6.9%` excess over ideal `0.205 mV/K` from `61.5 mV / 300 K` due to parasitic $R_E$/Early/bias-ratio effects). **Honest model & bench disclosures:** untrimmed **`1σ = 0.75 °C` (`3σ = 2.25 °C @ 27 °C`, `2.54 °C @ 125 °C`)**; **multiplicative gain-scale 1-pt trim** (`T = T_cal · ΔV_BE(T) / ΔV_BE(T_cal)` vs chuck RTD) achieves **`1σ = 0.22 °C` (`3σ = 0.65 °C @ 125 °C`)**. Guard PCB/header paths against **`2–40 µV/°C` off-chip Seebeck thermocouple EMF** (note `ΔV_BE` differential toggling rejects static DC offset); note IHP `sg13g2_hbt_mod_mismatch.lib` uses a flat `10%` HBT area mismatch (`3.66 mV` `1σ` diff pair) and global MOS corners (`mos_ss/tt/ff_mismatch`) are sampled explicitly. |
| **5** | **`TM1` LC-VCO Band Map & `K_VCO` / Tank `Q`** | OptA & OptB | `blk_en_mask = 0x07` (`EN_LDO/BIAS + EN_VCO + EN_DIV`); sweep **OptA 5-bit `{0x07[7], 0x02[11:8]}` (`0..31`)** or **OptB 4-bit `0x02[11:8]` (`0..15`)**; pulse `fcnt_start` (`0x06[14]`), read `0x0D`; OptA also sweeps `vco_gm_boost` (`0x06[4:3]`) | `SMA1` (`clk = 10 MHz`), SPI (`0x0D`), `uo_out[3]` (`÷512`), `ua[1]` (`÷128`, OptA) | **OptA:** $f_{\text{VCO}} = f_{\text{ref}}\cdot\text{fcnt}/2$ (`256`-cycle gate; real RC-PEX `TT 3.25 V`: `13.98–16.74 GHz` clean / `15.21–17.94 GHz` ovtm2; `SS 125 °C / 3.15 V + ×1.58 R` PASS; `FF -40 °C / 3.30 V + +25% Q` @ `0.5 ps`: `max V_CE = 1.301 V`, `Δf = 0.078%`). **OptB:** $f_{\text{VCO}} = f_{\text{ref}}\cdot\text{fcnt}/4$ (`512`-cycle gate; real RC-PEX `TT`: `12.94–16.72 GHz` clean / `13.89–17.61 GHz` ovtm2; `6/6` `SS 125 °C / 1.14 V + mos_ss/hbt_wcs + Rpex×1.58` exact `/128.0`; `FF -40 °C / 1.26 V + +25% Q` @ `0.5 ps`: `max V_CE = 1.298 V`). Sweeping `vco_gm_boost` threshold $I_{\text{osc}}$ extracts silicon $R_p$ & tank $Q$. |
| **6** | **VCO Phase Noise (Honest Aliasing & Thermal Floor Limits)** | OptA & OptB | Enable `dig_quiet_bist = 1` (`0x03[12] = 1`) during PN sweeps to silence digital switching spurs | `uo_out[3]` (`÷512` → `SMA2` via `LTC6268 + LMH6702`), OptA `ua[1]` (`÷128`); **FSWP / E5052B** | **Close-in vs. wideband divider scaling:** Close-in `1/f³` and `1/f²` phase noise scales by **`-20 log10 N`** (`-54.19 dB` for `÷512`, `-42.14 dB` for `÷128`), whereas wideband white phase-noise aliasing scales only by **`-10 log10 N`** (`-27.09 dB` for `÷512`, `-21.07 dB` for `÷128`). **TT mux thermal PM ceiling:** A `450 Ω` TT mux output (`0.5 V_rms` square/sine) sets an **ideal `0 dB`-NF thermal PM ceiling of `~-164.5 dBc/Hz`** (`kT` into `450 Ω` / carrier power), which degrades directly by the external buffer NF (e.g. `~-155..-158 dBc/Hz` practical with `LTC6268`, referring to `~-101..-104 dBc/Hz` at `16 GHz` on `÷512`, valid up to `~0.3–1 MHz` offset; `÷128` on `ua[1]` extends to `~1–3 MHz`). **For `1–100 MHz` offsets (Hook 7 near-field H-probe): bare-die / open-cavity samples are strictly required — molded plastic QFN is NOT viable** (`~-94 dBm` pickup → `-56..-71 dBc/Hz` floor). |
| **7** | **Sign-Magnitude 6-Bit SAR Offset Cal** | OptA & OptB | `ch_sel = 00` (`CH0`), pulse `os_cal_start` (`0x06[15]`: `0→1→0`), poll `os_cal_done` (`0x08[15]`), read `0x08[5:0]` / `uio[5:0]` | SPI (`0x08`) / `uio[5:0]` | Sign-magnitude `{sign[5], mag[4:0]}`, reset `6'd0` = `0 mV`. Verify `os_ovrd_en` (`0x06[13]`) manual sweep across all 64 codes. |
| **8** | **DC-Coupled Loopback (`CH0/1/2`), Exact BER & Error-Word Snapshot** | OptA & OptB | Step `blk_en_mask` to `0x7F`; select `CH0/CH1/CH2` (`0x00[9:8]`); preset on-die PRBS-7 (`0x06[0]: 0→1` OptA; `0x00[11]: 1→0` OptB) or `TX_DIG_DIN` (`lb_dig=0`); pulse `ber_clr` (`0x02[0]`); arm `err_trig_snap` (`0x09[5]=1`) + `snap_arm` (`0x06[6]`); **hold `ber_latch` (`0x09[4]=1`) across `0x0A/0B/18/19` reads** | SPI (`0x08, 0x0A, 0x0B, 0x10..17, 0x18, 0x19`) | Exact line BER: **`BER_line = ber_err_cnt / (3 * rx_bit_cnt)`** (accounts for self-sync PRBS `3×` isolated-error multiplier; counts only while `prbs_lock = 1`). **Common-VCO RJ Cancellation Caveat:** Shared TX/RX VCO cancels correlated low-frequency RJ in self-loopback, making loopback bathtubs optimistic vs. independent-clock links. |
| **9** | **Raw-1s / Word-Gated EOM & SEF T&H** | OptA & OptB | `eom_raw_ones = 1` (`0x09[15]`), `eom_gate_en = 1` (`0x09[14]`); OptA uses 5-bit **`eom_word_sel = {0x09[9], 0x09[13:10]}`** (zero 72-CID aliasing!); sweep `eom_vref_dac` (`0x03[5:0]`) & `eom_pi_code[1:0]`; OptA also enables `th_clk_en` (`0x06[1]`) to read `ua[2]/ua[3]` | SPI (`0x03, 0x09, 0x0C`), OptA `ua[2]/ua[3]` diff probe | Read 19-bit accumulator `{0x09[2:0], 0x0C[15:0]}` (zero saturation up to `262,144` bits). Note TT strips provide 2-bit capacitive EOM delay (`EOM_PI[1:0]`). |
| **10** | **True Direct-Kelvin LDO PSRR (Test 9a)** | OptA only | Open `JP_PSRR_DECAP`, insert `ZFBT-4R2GW+` (`0.1 MHz–4.2 GHz`) + `10 Ω + 100 nF` snubber, compensate `4.5 Ω` DCR drop via `SMA_PSRR_REF` (keeping DUT `VAPWR <= 3.30 V`); inject `10 kHz – 100 MHz` tone into `VAPWR` *(below `100 kHz`, normalize via `SMA_PSRR_REF` or use a low-frequency op-amp/transformer injector)* | **VNA (`S21`) + ground-loop isolation transformer / differential probe**, `SMA_PSRR_REF`, and **direct passive Kelvin tap `ua[5]` (`SMA_KELVIN_UA5`)** | **Direct Passive Kelvin `ua[5]` Method (MANDATORY):** Measure $\text{PSRR}(f) = -20\log_{10}\!\bigl|V_{\text{ac,ua[5]}}(f) / V_{\text{ac,VAPWR}}(f)\bigr|$ directly from `SMA_KELVIN_UA5` (`520 Ω` passive Kelvin tap into high-Z active/differential probe with VNA ground-loop isolation) referenced to `SMA_PSRR_REF`. **Do NOT use `ATEST = 001` (`V_LDO_HALF`) minus `ATEST = 010` (`VREF_BG`) subtraction:** because the LDO amplifies bandgap supply ripple by `+2×`, subtracting `VREF_BG` cancels the real bandgap feedthrough path and gives an artificially optimistic PSRR! As-built Option A direct PSRR (`opta_asbuilt_ldo_and_corners.json`): **`38.3 / 35.3 / 19.1 / 7.8 / 5.4 / 10.1 dB`** on-die (`38.3 / 35.3 / 24.3 / 19.5 / 29.7 / 8.8 dB` at `ua[5]` w/ `100 nF + 2 nH`) at `10k / 100k / 1M / 10M / 100M / 1G`. |
| **11** | **Lot Statistics & Corner Proxies** | OptA & OptB | Repeat Tests 1–9 across **`N >= 30` dice** | Thermal chuck (`0..100 °C` or `-40..+125 °C`) + `VDPWR` (`1.080–1.306 V` via `JP_VDPWR_SAFE` pins 2–3, `<= 1.317 V` open-pot) | TT supplies a single nominal wafer lot with no skew splits; `N >= 30` bounds $\sigma$ sampling uncertainty to `±13%`, using bounded `VDPWR` (`<= 1.320 V`) / `VAPWR` (`<= 3.300 V`) and chuck temperature sweeps as SS/TT/FF corner proxies. |

### 4.2 Staged Fail-Safe First-Silicon Bring-Up Sequences

#### Sequence A — Option B (`tt_um_sigelink_digital_4x2_top`, `ID = 0x22C4`) on TT QFN Breakout Motherboard
1. **Hardware Safe State:** Verify `JP_VDPWR_SAFE` installed on pins 1–2 (**fixed `12.0 kΩ` = `1.200 V` stock**; margining pins 2–3 bounded `1.080–1.306 V`, `1.317 V` open-pot `<= 1.320 V`), `R_ILIM = 1.50 kΩ` (`100 mA`), `ui_in[7] = 1` (`safe_kill`), and `LT3045 EN = LOW`.
2. **Power & Sleep Leakage:** Raise `VDPWR` (`1.200 V`), execute the **TT QFN breakout project-select mux sequence** to address the Option B tile, keep `ena = 0` (or `ui_in[7] = 1`), and verify `I_VDPWR < 1 µA` (`0.218 µA` CDL / `0.265 µA` PEX sim) using `JP_SLEEP` (`10 kΩ`) or SMU. Close `JP_SLEEP` and program `INA228` alert threshold (`75 mA`).
3. **SPI Alive & Digital Loopback:** Set `ena = 1`, `rst_n = 1`, SCLK = `100 kHz` (ramp to **`<= 10 MHz`** hard CLI cap once verified). Read `0x7F` → confirm **`0xA55A`**; read `0x0F` → confirm **`0x22C4`**; read `0x0E` → verify GPIO inputs. Test digital loopback (`lb_dig = 1`, `0x00[13] = 1`) with `PRBS-31`, `Mode 3` lone-`1`, and `72-CID` before enabling any analog block.
4. **One-by-One `blk_en_mask[6:0]` Bring-Up (`0x07`):** Release `ui_in[7] = 0`, set `lb_dig = 0`, and step `0x07[6:0]` one bit at a time while logging `INA228` current:
   - `0x01` (`EN_BIAS`) → `0x03` (`+EN_VCO`, `~10 mA`) → `0x07` (`+EN_DIV`, verify `uo_out[3] = f_VCO / 512 ≈ 31.25 MHz` and `0x0D` `f_VCO = f_ref * fcnt / 4`) → `0x0F` (`+EN_TX`) → `0x1F` (`+EN_LB`) → `0x3F` (`+EN_RX`, run sign-mag SAR `0x06[15]`) → `0x7F` (`+EN_EOM`, total active `~48–69 mA` across corners, within `100 mA` `ILIM`).
5. **Link & EOM Characterization:** Sweep `vco_band` (`0..15`), preset CMOS PRBS-7 (`0x00[11] = 1 → 0`), step `CH0 → CH1 → CH2`, record `BER_line = ber_err_cnt / (3 * rx_bit_cnt)`, and sweep `eom_vref_dac` with `eom_raw_ones = 1`.

#### Sequence B — Option A (`tt_um_sigelink_analog_2x2_top`, `ID = 0x22C2`) on OpenMPW / Custom-3.3V Carrier
1. **Hardware Safe State & Sequencing:** Verify `JP_VDPWR_SAFE` on pins 1–2 (`12.0 kΩ` = `1.200 V`), `JP_VAPWR_SAFE` on pins 1–2 (`33.0 kΩ` = `3.300 V`; margining pins 2–3 bounded `2.940–3.273 V`, `3.297 V` open-pot `<= 3.300 V`), `JP_PSRR_DECAP` **CLOSED**, `DAC80504` `RSTSEL = GND` (`0.000 V`), `ui_in[7] = 1`. **Raise `VDPWR` (`1.200 V`) FIRST, verify PGOOD, then raise `VAPWR` (`<= 3.300 V`, nominal `3.25 V`)** so `lvl_1v2_to_3v3` level shifters initialize cleanly within HV-MOS oxide limits.
2. **Sleep Audit & SPI Alive:** Measure off-state leakage via `JP_SLEEP` / SMU (`0.002 µA` `VAPWR` + `0.021 µA` `VDPWR` = `0.023 µA` CDL sim, `0` `npn13G2v` catchers). Close `JP_SLEEP`, set `ena = 1`, `rst_n = 1`, SCLK `<= 10 MHz`. Read `0x7F` → **`0xA55A`** and `0x0F` → **`0x22C2`** (note `0x05` is unmapped in Option A and also returns `0x22C2`!).
3. **Process Canaries & LDO Soft-Start:** Lower `ui_in[7] = 0`. Pulse `can_ro_en = 1` (`0x06[2]`) to read `ua[6]` (RO) and `ua[7]` (RC), then clear `can_ro_en = 0`. Enable **`0x07 = 0x0001` (`EN_LDO = 1`)**: confirm smooth soft-start, `I_VAPWR ≈ 17.85 mA` chip idle (`Iq_LDO = 3.70 mA`), `ATEST = 010` (`VREF_BG ≈ 1.062 V`), `ATEST = 001` (`V_LDO_HALF ≈ 1.209 V`), `ua[5]` (`VCC_CML ≈ 2.418 V`), and `ATEST = 000` `ΔV_BE` (`0x07[14] = 0 → 1`) with multiplicative 1-pt gain calibration against chuck Pt1000 RTD + `TMP117`.
4. **One-by-One `blk_en_mask[6:0]` Bring-Up (`0x07`):** Step `0x01 (EN_LDO)` → `0x03 (+EN_VCO)` → `0x07 (+EN_DIV`, verify `uo_out[3] = f_VCO / 512`, `ua[1] = f_VCO / 128`, and `0x0D` `f_VCO = f_ref * fcnt / 2` across all 32 5-bit codes `{0x07[7], 0x02[11:8]}`) → `0x0F (+EN_TX)` → `0x1F (+EN_LB)` → `0x3F (+EN_RX`, run sign-mag SAR) → `0x7F (+EN_EOM)`.
5. **Loopback, SEF T&H & Direct-Kelvin PSRR:** Pulse `prbs_pat_sel` (`0x06[0]: 0 → 1`) to launch the 7-stage CML PRBS-7, measure `CH0/CH1/CH2` `BER_line = ber_err_cnt / (3 * rx_bit_cnt)`, enable `th_clk_en` (`0x06[1]`) to probe `ua[2]/ua[3]`, and finally execute Test 9a PSRR with `JP_PSRR_DECAP` opened using the **direct passive Kelvin tap `ua[5]` (`SMA_KELVIN_UA5`)** + VNA ground-loop isolation referenced to `SMA_PSRR_REF`.

### 4.3 Quick Root-Cause Diagnostic Tree

| Bench Symptom | Immediate Diagnostic Action | Isolated Root Cause |
| :--- | :--- | :--- |
| **SPI does not return `0xA55A`** | Verify `JP_VDPWR_SAFE` = `1.200 V`, `LT3045 EN = HIGH`, TT project-select mux active, `ena = 1`, `rst_n = 1`; drop SCLK to `100 kHz` | Tile deselected on TT mux, `LT3045 EN` held low, or SCLK `> 10 MHz` mux roll-off |
| **ID read returns `0x22C2` vs `0x22C4` mismatch** | Read `0x0F` and `0x05`; `0x22C2` = Option A 8-bit compact core, `0x22C4` = Option B 16-bit core | Wrong host script / CSR table selected for mounted tile |
| **`vco_cnt_q` (`0x0D`) reads `0` (`uo_out[3]` silent)** | Confirm `clk` (`SMA1`) `>= 10 MHz` and `EN_VCO = EN_DIV = 1`; on OptA increase `vco_gm_boost` (`0x06[4:3] = 01 → 11`) and read `ATEST = 001` (`V_LDO_HALF`) & `100` (`VBIAS_N`) | LDO off, `TM1` tank `Q` degraded below startup threshold, or missing `SMA1` reference clock |
| **SAR offset hits rail or `rx_des_data` stuck** | Enable `os_ovrd_en = 1` (`0x06[13]`) and sweep `os_ovrd_val[5:0]` (`{sign, mag}`); confirm `CH0` (`0x00[9:8]=00`) & `EN_LB = EN_RX = 1` | Residual offset beyond SAR range or unpowered loopback/RX stage |
| **High `VAPWR` idle current on OptA (`> 90 mA`)** | Force `ui_in[7] = 1` (`safe_kill`); re-enable `0x07 = 0x0001` alone; verify `ua[5]` (`VCC_CML`) and `ATEST = 001/010` | `VAPWR` raised before `VDPWR` (latching HV shifter), or `ua[4]` driven without `2:1` divider |

---

## 5. Archived Exploratory MPW Full-PHY Reference (`sigelink_ultra_mpw_top`, Not Phase-1 Tapeout Scope)

> [!NOTE]
> **Scope Disclosure:** The `14.08 mm²` full-PHY MPW die (`sigelink_ultra_mpw_top`, SPI ID `0x5A3C`) documented below is an **archived exploratory/schematic study** and is **not pursued for tapeout right now**. Our primary integrated tapeout vehicle is the completed **4-Site `2.0 × 2.0 mm` (`4.00 mm²`) IHP OpenMPW Combo Die (`sigelink_openmpw_combo_2x2mm`)** combining verbatim Site 1 (`0x22C4`), verbatim Site 2 (`0x22C2`), Site 3 Unchained (`0x22C8`), and Site 4's 7 coupons (IHP OpenMPW-only scope; no Europractice fallback needed), paired with `eval_pcb/sigelink_eval_carrier/`, `eval_pcb/sigelink_combo_adapter/`, and `scripts/sigelink_bringup.py`.

### 5.1 Compact Orthogonal 4-Edge Pad Frame & On-Die RF/ESD Test Structures

The rebuilt flagship MPW die (`layout/top_assemblies/sigelink_ultra_mpw_top.{gds,cdl}`, `mpw_top_signoff.json`) shrinks die area `3.75×` from `52.8 mm²` to **`3200.0 × 4400.0 µm = 14.08 mm²`** (exact `400 µm` density multiple) with strictly **`28` real electrical pad ports** (`0` rogue promoted ports, `0` floating CMOS gates/HBT bases) arranged on **four orthogonal edges** to eliminate probe-vs-wirebond mechanical collisions:

```text
                       NORTH EDGE (Wirebond DC / Power / SPI ONLY — 34 physical pads)
        [20x sg13g2_io: IOVSS, IOVDD, 4x VSS, 4x VDD_DIG, 5x In (REF_CLK, RST_N, SPI), 5x Out (MISO, LOCKs, AFC)]
        [14x Analog Power Pads: 4x VCC_CML, 2x VCC_IO, 2x VCC_TX, 6x VSS_ANA  ->  <= 30 mA/bondwire!]
     ┌────────────────────────────────────────────────────────────────────────────────────────┐
     │                                 24 um TM2 North Power Rings                            │
     │  ┌──────────────────────────────┐                     ┌───────────────────────┐        │
   W │  │ sg13g2_serdes_digital_v3_1   │   (128b PCS+MASH)   │ mpw_pcs_pma_gearbox   │        │ E
   E │  │ (530, 2820)  SS 264.0 MHz    │◄───────────────────►│ shim (378 stdcells)   │        │ A
   S │  └──────────────────────────────┘                     └───────────────────────┘        │ S
   T │                                                                               [Thru    │ T
     │ [EXT_CLK GSSG]                                                                 GSG]    │
   R │ (Y = 3000 um)                                                              (Y = 2150)  │ R
   2 │  2972.4 um                                                                             │ 9
   7 │  from TX!         ┌───────────────────────────────────────────────┐           [RX      │ 0
   0 │                   │       sg13g2_serdes_analog_core               │           GSSG]    │
     │                   │ (TX/RX PMA, mid-band VCO, 4-quad PI, pma_lb_en)│       (Y = 1250)  │
     │                   └───────────────────────────────────────────────┘         1972.3 um  │
     │                                       │ <= 110 um straight TM2              from TX!   │
     │  [Open]  [Short]                 [TX GSSG]               [T-Coil]  [VCO-Coil]  [TLP]   │
     │ (X=225)  (X=520)                (X = 1285)               (X=2060)   (X=2480)  (X=2910) │
     └────────────────────────────────────────────────────────────────────────────────────────┘
                       SOUTH EDGE (RF TX GSSG + 5 On-Die Cal/Coil/TLP Structures, >= 765 um clear)
```

| Pad Group / Test Structure | Die Edge & Coordinate | Pitch & Isolation | Electrical / Verification Role |
| :--- | :--- | :--- | :--- |
| **North Digital + SPI + Status** (`20` `sg13g2_io` pads) | North (`X = 120..1735`, `Y = 4278`) | `85 µm` pitch; North-only wirebond | `PAD_IOVSS/IOVDD`, `4× PAD_VSS`, `4× PAD_VDD_DIG` (`5.4 mV` est. IR), `PAD_REF_CLK`, `PAD_RST_N`, `PAD_SPI_{SCLK,CS_N,MOSI,MISO}`, `PAD_{BLOCK,CDR,PRBS}_LOCK`, `PAD_AFC_DONE`. |
| **North Analog Power Array** (`14` `66 µm` pads) | North (`X = 2130..3092`, `Y = 4278`) | `74 µm` pitch; `<= 30 mA/wire` (`<= 50 mA/pad` cap) | `4× PAD_VCC_CML` (`8.9 mV` IR), `2× PAD_VCC_IO` (`3.1 mV` IR), `2× PAD_VCC_TX` (`4.2 mV` IR), `6× PAD_VSS` (`7.6 mV` IR) on `24 µm` `TM2` rings. |
| **Passive Bridged-T TX GSSG** (`PAD_TXP/N`) | South (`X = 1285`, `Y = 70`) | `100 µm` GSSG; **`1086.5 µm`** to VCO, **`1972.3 µm`** to RX, **`765.0 µm`** to nearest test pad | Straight `<= 110 µm` shielded `TM2` launch, `0 µm` `IND` crossing; `99.88 Ω` centered TDR (`15.38 dB` `32G` / `15.43 dB` `53G` C4 ERL). |
| **Passive Bridged-T RX GSSG** (`PAD_RXP/N`) | East (`X = 3130`, `Y = 1250`, R90) | `100 µm` GSSG; **`900 µm`** to East Thru | Orthogonal to South TX (`1972.3 µm`) so two standard 4-tip `67 GHz` GSSG probes land simultaneously. |
| **Passive Bridged-T EXT_CLK GSSG** (`PAD_EXT_CLKP/N`) | West (`X = 70`, `Y = 3000`, R270) | `100 µm` GSSG; **`2972.4 µm`** to TX | Dead-VCO bypass clock input selected directly in SPI domain via `ext_clk_mux_en` (`CSR 0x05[14]`). |
| **`cal_open_gsg` & `cal_short_gsg`** | South (`X = 225`, `X = 520`) | `100 µm` GSG (`>= 765 µm` clear of TX) | 2-step Open (`Y`-matrix) + Short (`Z`-matrix) VNA pad-parasitic de-embedding. |
| **`cal_thru_gsg`** *(metal-only CPW)* | East (`X = 3130`, `Y = 2150`, R90) | `100 µm` GSSG (`900 µm` north of RX) | `100 µm` `50 Ω` `8 µm` `TM2` CPW Thru standard for 2-port VNA calibration verification. |
| **`test_tcoil_gsg`** (`PAD_TEST_TCOIL_A/B`) | South (`X = 2060`, `Y = 75`) | `100 µm` GSSG (`775 µm` east of TX) | Standalone `inductor3` (`w=4u, s=2.1u, d=42.36u, nr_r=2`) + `3.2×3.2 µm` bridge `cap_cmim` + `rsil` (`openEMS PML_8` silicon correlation). |
| **`test_vcocoil_gsg`** (`PAD_TEST_VCO_A/B`) | South (`X = 2480`, `Y = 75`) | `100 µm` GSSG (`420 µm` east of T-coil) | Standalone `inductor3` (`w=5u, s=2.1u, d=71.0u, nr_r=2`) for direct VCO tank `L(f)` & `Q(f)` extraction. |
| **`test_tlp_esd_pad`** (`PAD_TEST_TLP_ESD`) | South (`X = 2910`, `Y = 75`) | `100 µm` GSG (`430 µm` east of VCO coil) | Standalone `2× diodevdd_2kv + 2× diodevss_2kv` (`VCC_CML`/`VSS`) for `100 ns` TLP ESD `I–V` & `I_t2` wafer qualification. |

> [!NOTE]
> **Verified MPW Physical & AMS Signoff (`layout/top_assemblies/mpw_top_signoff.json`, `all_gates_pass: true`) & Next-Pass MPW Layout Scope:** Final filled GDS (`sigelink_ultra_mpw_top.gds`) passes **`0` Main DRC**, **`0` Antenna DRC**, **`0` Density DRC**, **`0` fill-to-drawing / fill-to-`NoMetFiller` overlaps** across all 9 fill layers, and **`0` sealring-to-circuit overlaps**; pre-fill GDS (`sigelink_ultra_mpw_top_unfilled.gds`, excluding the isolated mechanical sealring per IHP PDK `cap_derivations.lvs:45`) passes **`87,983 / 87,983` Strict Deep LVS MATCH** (`allow_unmatched_ports=false, no_series_res=true, 0 mismatched, 0 skipped`, `28` real electrical pad ports, `0` rogue ports, `0` floating gates/bases), alongside passing `5/5` subcell CDLs and `7`-step Verilator AMS smoke (`mpw_asbuilt_cdl_pex_ams_signoff.json`). Real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors) on the current uncompacted MPW subcells establishes the honest pre-compaction baseline (`R_term_eff = 56.29 Ω`, VCO `9.00–10.09 GHz`, CTLE `+1.86 dB`, `32G` eye `0.0 mV` worst-case). **MPW Full-Die Status:** MPW core & gearbox rework in progress (compacting M3/M4 interconnects, integrating 3-tank VCO, 128-code unary PI, fixed `tx_pma_8to1_v5` FFE alignment, corrected gearbox/clocking, short RX/`EXT_CLK` RF launches, and SPICE-verified SI blocks prior to commercial MPW fabrication).

### 5.2 Complete Flagship MPW SPI CSR Map (`rtl/sg13g2_serdes_digital_v3_1.v`, `ID = 0x5A3C`)

| Addr | Access | Reset | Exact Verified Bitfield Definition (`sg13g2_serdes_digital_v3_1.v` + `sg13g2_fracn_mash_pll.v`) |
| :---: | :---: | :---: | :--- |
| **`0x00`** | R/W | **`0x0004`** | `{tx_pol[15], rx_pol[14], prec_en[13], lb_mode[12:11], rx_prbs_sel[10:9], rx_mode[8:6], tx_mode[5:3], cdr_gain_sel[2:1], cdr_en[0]}` (**`cdr_en = 0` at reset!** `cdr_gain_sel` resets `2'b10`; `lb_mode`: `00`=normal, `01`=near-end digital async FIFO, `10`=on-die PMA loopback `pma_lb_en`, `11`=far-end) |
| **`0x01`** | R/W | `0x2B56` | `{ffe_pre_cfg[15:12], ffe_main_cfg[11:8], ffe_post_cfg[7:4], ctle_boost_cfg[3:0]}` *(active when `0x02[15] = 1`; **Rev 6.4 MPW caution:** `ctle_boost_cfg[3]` is wired to `EN_HDMI` — see §5.3 warning; dedicated `EN_HDMI` CSR bit planned in next-pass MPW rework)* |
| **`0x02`** | R/W | `0x0120` | `{eq_man_ovr[15], os_cal_start[14], afc_start[13], ber_cnt_clr[12], tx_err_inj[11], eq_preset_sel[10:7], dfe_h1_cfg[6:3], ber_latch[2], 2'd0}` (**`ber_latch` at bit 2** — de-aliased from `eq_preset_sel[3]`!) |
| **`0x03`** | R/W | `0x0000` | `{eom_start[15], eom_dwell[14:13], eom_pi_code[12:6], eom_vref_dac[5:0]}` |
| **`0x04`** | R/W | `0x0058` | `{5'd0, afc_target_cnt[10:0]}` (default `88`; `64`-cycle `ref_clk` gate on `vco_div_clk`) |
| **`0x05`** | R/W | **`0x00A0`** | `{frac_en[15], ext_clk_mux_en[14], out_div_cfg[13:11], vco_tank_cfg[10:9], 1'b0, n_int[7:0]}` (**`ext_clk_mux_en`, `out_div_cfg`, `vco_tank_cfg` are direct SPI-domain outputs — immune to dead VCO!** `n_int` resets to `160`, shadow-buffered until `0x07` write) |
| **`0x06`** | R/W | `0x0000` | `k_frac[15:0]` — Shadow-buffered Frac-N lower 16 bits (write BEFORE `0x07`) |
| **`0x07`** | R/W | `0x0000` | `{8'd0, k_frac[23:16]}` — Writing `0x07` triggers atomic 2-FF toggle commit of `{frac_en, n_int, k_frac}` into MASH 1-1-1 (poll `0x09[15]` `pll_cfg_busy == 0`) |
| **`0x08`** | RO | — | `{os_cal_done[15], afc_done[14], prbs_lock[13], block_lock[12], cdr_lock[11], rx_los_s2[10], vco_band[3:0]([9:6]), rx_os_dac_cfg[5:0]}` |
| **`0x09`** | RO | — | `{pll_cfg_busy[15], vco_band[4]([14]), pcs_wide128_en[13], dig_quiet_bist[12], pma_lb_en[11], afc_fail[10], 1'b0, fifo_ovf[8], fifo_udf[7], pi_code_spi[6:0]}` *(Gray-coded 2-FF CDC `pi_code`!)* |
| **`0x0A/0B`** | RO | `0x0000` | Atomic sticky-saturating 32-bit `ber_snap_q[15:0]` (`0x0A`) & `ber_snap_q[31:16]` (`0x0B`) |
| **`0x0C/0D`** | RO | `0x0000` | `{eom_done_q[15], 15'd0}` (`0x0C`) & `eom_err_cnt_q[15:0]` (`0x0D`) |
| **`0x0E`** | R/W | **`0x0019`** | `{5'd0, ffe_post_sign[10], ffe_pre_sign[9], eom_raw_ones[8], pma_lb_ovr[7], dig_quiet_bist[6], ctle_peak_cfg[5:3], vco_gm_boost[2:1], pcs_wide128_en[0]}` (`pcs_wide128_en = 1` default → `32G` NRZ @ `250 MHz` word clk!) |
| **`0x0F`** | R/W | `0x0000` | `{vco_ovr_en[15], vco_ovr_val[14:10], os_ovr_en[9], os_ovr_val[8:3], 3'd0}` *(clockless SPI override for `vco_band[4:0]` & `rx_os_dac_cfg[5:0]`)* |
| **`0x10`** | R/W | `0x0000` | `{8'd0, pi_ovr_en[7], pi_ovr_val[6:0]}` *(SPI override for `pi_code[6:0]`)* |
| **Default** | RO | **`0x5A3C`** | All unmapped addresses return **`0x5A3C`** |

### 5.3 DC+SPI-Only Bring-Up Sequence via `pma_lb_en` (`CSR 0x0E[7]`) & Dead-VCO Fallback

The full `32 Gb/s` MPW PHY can be validated completely in a low-cost wirebond-only QFN/COB package (North edge bonded only, **zero RF probes**) using the on-die `-12 dB` CML loopback path (`pma_lb_en`), directly mirroring the 7-checkpoint Verilator AMS smoke flow (`mpw_asbuilt_cdl_pex_ams_signoff.json`):

1. **Power & Reset Check:** Power `IOVDD = 3.30 V`, `VDD_DIG = 1.20 V`, `VCC_IO = 2.00 V`, `VCC_CML = 2.40 V`, `VCC_TX = 2.40 V` (`3.30 V` for HDMI mode only) with current limits set (`<= 30 mA/wire`, `~370–550 mW` total lane). Apply `PAD_REF_CLK = 100 MHz`, assert/release `PAD_RST_N`. Verify `PAD_CDR_LOCK = 0` and `PAD_PRBS_LOCK = 0` (`cdr_en = 0` at reset prevents `pi_code` random-walk).
2. **SPI Alive & Default Audit:** Read unmapped `0x7F` → confirm **`0x5A3C`**; read `0x05` → confirm `0x00A0` (`n_int = 160` aligned with MASH reset); read `0x0E` → confirm `0x0019` (`pcs_wide128_en = 1`, `ctle_peak_cfg = 3`).
3. **5-Bit VCO AFC & Dead-VCO `ext_clk_mux_en` Fallback:**
   - Write target count to `0x04` and pulse `afc_start` (`0x02[13]: 0 → 1 → 0`). Poll `0x08[14]` (`afc_done`) and `0x09[10]` (`afc_fail`).
   - **Dead-VCO Recovery Procedure:** If `afc_fail == 1` (`vco_div_clk` returned all zeros), first retry with `vco_gm_boost = 2'b11` (`0x0E[2:1]`) or clockless `vco_ovr_en = 1` (`0x0F[15]`). If the on-die VCO still fails to start, write **`CSR 0x05[14] = 1` (`ext_clk_mux_en = 1`)** — because `ext_clk_mux_en`, `vco_tank_cfg`, and `out_div_cfg` are direct SPI-domain combinational outputs of `sg13g2_fracn_mash_pll`, this switches the clock tree immediately to West **`PAD_EXT_CLKP/N`** with **zero `f_fb_clk` deadlock**!
   - **Atomic Frac-N Retune:** Always write `0x05` (`frac_en, n_int`) and `0x06` (`k_frac[15:0]`) first, then commit atomically by writing `0x07` (`k_frac[23:16]`), waiting until `0x09[15]` (`pll_cfg_busy`) returns `0`.
4. **6-Bit Sign-Magnitude SAR Offset Calibration:** Pulse `os_cal_start` (`0x02[14]: 0 → 1 → 0`), poll `0x08[15]` (`os_cal_done = 1`), and verify `rx_os_dac_cfg` (`0x08[5:0]`) settled within `±35 mV` (`±50 mV` volume-yield SAR target).
5. **On-Die `-12 dB` Loopback (`pma_lb_en`) & Soft TX FFE Stepping:**
   - Enable on-die CML loopback by setting **`pma_lb_ovr = 1` (`CSR 0x0E[7] = 1`)** (or `lb_mode = 2'b10` in `0x00[12:11]`), verify `0x09[11] == 1`.
   - Select `tx_mode = 5` (PRBS-31) in `0x00[5:3]`, enable manual FFE (`0x02[15] = 1`), and step `ffe_main_cfg[3:0]` (`0x01[11:8]`) using **`1-LSB/word` (`>= 4 ns/step`) soft stepping** up to the target preset (`3/A/6` for `-6 dB` DE; `ffe_pre_sign`/`ffe_post_sign` in `0x0E[10:9]`).
6. **PRBS-31 Lock, Error Injection & Atomic BER Check:**
   - Enable CDR (`0x00[0] = 1`) with **`cdr_gain_sel = 2'b10`** (`0x00[2:1]`) for IEEE/PCIe SSC tracking (`2'b00` only for narrow `±100 ppm` Ethernet).
   - Verify `PAD_PRBS_LOCK = 1`, pulse `ber_cnt_clr` (`0x02[12]`), latch BER via de-aliased **`ber_latch = 0x02[2]`** (`ctle_boost_cfg` unaffected!), verify `0x0A/0x0B == 0`, then pulse `tx_err_inj` (`0x02[11]`) once and confirm `ber_snap_q == 3` (exact `3×` self-sync PRBS-31 signature).

> [!WARNING]
> **Rev 6.4 MPW Bring-Up Caution — `ctle_boost_cfg[3]` → `EN_HDMI` Interlock:** In Rev 6.4 `build_mpw_top_assembly.py`, `ctle_boost_cfg[3]` (`CSR 0x01[3]`) is wired directly to `EN_HDMI` on `sg13g2_serdes_analog_core`. Consequently, selecting NRZ **EQ Preset 3 (`-6 dB` SR, `ctle_boost_cfg = 4'd8`)** or **Preset 4 (`-9.5 dB` LR, `ctle_boost_cfg = 4'd12`)** asserts `EN_HDMI = 1`, which switches `tx_pmux_dualmode_v5` into HDMI mode and collapses `2.40 V` CML `I(VCC_TX)` by `53.8%` (`22.59 → 10.44 mA`). During `2.40 V` NRZ CML bring-up on the current MPW layout, keep `eq_man_ovr = 1` (`0x02[15] = 1`) and hold `ctle_boost_cfg[3] = 0`; a dedicated `EN_HDMI` CSR bit (default `0`) is planned for next-pass MPW layout rework.

### 5.4 High-Speed On-Wafer RF Probing, Packaging & Operating Guidelines

1. **VNA De-Embedding & TLP Pre-Qualification:** Before landing on active TX/RX GSSG pads, run 2-step Open/Short/Thru calibration on `cal_open_gsg`, `cal_short_gsg`, and `cal_thru_gsg`, measure standalone `test_tcoil_gsg` and `test_vcocoil_gsg` (`1–40 GHz`) against `openems_3d_em_signoff.json`, and run `100 ns` TLP sweeps (`±0.33 A .. ±1.33 A`) on `test_tlp_esd_pad`.
2. **TX Open-Cable SOA Protection:** Always bolt **`3 dB` `40 GHz` `2.92 mm` matched coaxial attenuators** directly onto TX probe/SMA ports during initial power-up so accidental cable disconnects bound `|Γ| <= 0.5` (`-6 dB`) and prevent HBT `BV_CEO` collector voltage excursions.
3. **`1-LSB/Word` Soft TX FFE Preset Stepping:** Stepping `ffe_main_cfg[3:0]` by `1 LSB` per `4 ns` word clock (instead of an instantaneous `0x0 → 0xF` slam) lowers worst-case `FF / -40 °C` dynamic `V_CE(npn13G2)` by **`-102 mV`** (`1.386 → 1.284 V < 1.30 V`).
4. **Next-Pass MPW Feature — 2-Bit Pre-Driver Slew-Rate Control (`slew_cfg[1:0]`):** SPICE-verified in `rev63_si_polish.json` (`tx_slew_cap2_v5` is SPICE-verified only, pending MPW layout integration; `0.0 fF` pad capacitance at `00`):
   - `00` (`9.73 ps` `t_20-80` C4): `25–56 Gb/s` C4 / dual-COB;
   - `01` (`39.78 ps`): `10.3125 Gb/s` QFN-64 / `12G` HDMI (`0.0%` QFN overshoot, `-46.4%` mutual-L xtalk);
   - `10` (`100.62 ps`): `3.125–6.25 Gb/s` QFN-64 (`-69.9%` xtalk);
   - `11` (`129.51 ps`): `1.25 Gb/s` 1000BASE-X QFN-64 (`-75.8%` xtalk: `25.85 → 6.25 mV_pk`).
5. **Next-Pass MPW Feature — `~500 mVppd` Short-Cable PAM-4 & `lin_hi = 1.2` Guideline:** SPICE-verified in `spice/sg13g2_serdes_v5_ultra.sp` and `rev63_si_polish.json` (**pending MPW layout integration — neither `lin_hi` nor analog PAM-4 TX/RX blocks exist in current Rev 6.4 MPW RTL or CDL**): on `0 dB` VSR short cables in `53.125 Gb/s` PAM-4 mode, target TX swing **`~500 mVppd`** (`ffe_main_cfg = 0x6`) paired with RX high-linearity mode (`lin_hi = 1.2`, `IP1dB = 965–993 mVppd`), maintaining **`+5.7 dB` backoff (`RLM > 0.99`, `THD < 0.7%`)**.
6. **Package Rate Ceilings & Dual-Parallel COB Wedge Bonding:** Use `100 µm` GSSG wafer probes, `130 µm` C4 flip-chip (`15.38 dB` `32G` / `15.43 dB` `53G` ERL), or **dual-parallel `~150 pH` COB wedge bonds (`30 fF` pad trim → `15.66 dB` `32G` / `15.78 dB` `53G` ERL)** for `25–53 Gb/s`. QFN-64 (`1.8 nH / 300 fF`) is honestly bounded to `<= 10–16 Gb/s` multi-lane operation.

---

## 6. Automated Documentation ↔ RTL ↔ CDL ↔ Eval-PCB Consistency & Mutation Gate

To prevent documentation drift from ever re-entering the bench playbook, `sim/verify_doc_rtl_cdl_consistency.py --run-mutation-tests` mechanically parses:
- `rtl/tt_um_sigelink_canary_2x2_compact.v` (Option A `0x22C2`)
- `rtl/tt_um_sigelink_2x2_canary.v` (Option B `0x22C4`)
- `rtl/sg13g2_serdes_digital_v3_1.v` (archived MPW `0x5A3C`) and `rtl/sg13g2_fracn_mash_pll.v`
- `layout/top_assemblies/tt_um_sigelink_analog_2x2_top.{cdl,lef}` (`54` ports)
- `layout/top_assemblies/tt_um_sigelink_digital_4x2_top.{cdl,lef}` (`45` ports)
- `layout/top_assemblies/sigelink_ultra_mpw_top.cdl` (`28` ports) & committed `<= 100 KiB` signoff manifests (`tt_top_assemblies_signoff.json`, `mpw_top_signoff.json`, `tt_canary_opt{A,B}_*_analog.cdl`, `build_tt_top_assemblies.py`) when the 3 generated `> 100 KiB` flattened top CDLs have not yet been built via `--layout`
- `layout/tt_canary_analog/optA_strip.py` (`OPTA_UA_PINS` & `at_in` 8:1 `ATEST` mux)
- `eval_pcb/sigelink_eval_carrier/kicad_erc_report.json` & `sim/results/eval_pcb_and_bringup_signoff.json` (`129` BOM items, `408` pins, `0/77` single-pin nets, hardware-bounded `VDPWR <= 1.317 V` / `VAPWR <= 3.297 V`, `IverilogPipeTransport`, `<= 10 MHz` SPI cap)
- `docs/tt_2x2_eval_board_design.md` (this specification)

The checker enforces 100% agreement on SPI IDs, exact row-by-row Option A & Option B CSR tables (`0x00..0x19`, `0x7F`, `0x05` absent in OptA, `0x09[4]` `ber_latch`, `0x0A/0B` BER, `0x18/19` `rx_bit_cnt`), top CDL/LEF/manifest port counts across every mention, `ua[0..7]` pin names, all 8 `ATEST` decode codes, `/128 → /4 → /512` divider chains, frequency-counter bit widths & formulas (`f_ref * fcnt / 2` OptA `256` cycles vs `/ 4` OptB `512` cycles), `3×` BER formula, sign-magnitude offset DAC reset `0`, hardware-bounded `VDPWR` (`10.8k/2.37k`, `<= 1.317 V`) & `VAPWR` (`29.4k/3.57k`, `<= 3.297 V`), `ua[4] <= 1.250 V` ceiling, direct passive Kelvin `ua[5]` PSRR method (banning flawed `S21_LDO - S21_REF` subtraction), wideband `-10 log10 N` phase-noise aliasing & `450 Ω` `~-164.5 dBc/Hz` ideal ceiling, zero banned legacy claims, zero non-portable paths/UUIDs, `<= 100 KiB` file size, and executes an in-memory **7-mutation self-test (`7/7` caught)**, writing `sim/results/doc_rtl_cdl_consistency.json` (`all_checks_pass: true`, `0 NaN`).
