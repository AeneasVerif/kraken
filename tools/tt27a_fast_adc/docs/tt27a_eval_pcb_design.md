# TT27a Fast ADC Companion Evaluation Carrier (Rev 1.1)

Standalone 4-layer KiCad 8 companion evaluation PCB (`100.0 × 70.0 mm`, `1.6 mm` Rogers RO4350B / Isola 370HR ENIG) for the `tt_um_tt27a_fast_adc` (`ihp-sg13cmos5l`, 4×2 tile) silicon package, audited line-by-line against the full [azonenberg/pcb-checklist](https://github.com/azonenberg/pcb-checklist) (`60/60` schematic items + `72/72` layout items = `132/132` total).

> **Verification & Pre-Fabrication Status:** All schematics, BOM, 4-layer KiCad 8 PCB geometry, flat S-expr + native KiCad 8 power-pin ERC (`7/7` mutation tests), independent S-expr re-parse 21-gate geometric copper/mask/paste/silk/chirality/thermal DRC (`8/8` mutation tests), and 6-block live `ngspice-47` PCB-SIM verification are reproducible offline without any IC PDK dependency via `./scripts/reproduce_all.sh --pcb`. Because `kicad-cli` is not installed on the build host and no physical boards have been manufactured yet, the 7 fab/workstation/CAM items (`L-DFM-05` fab stackup confirmation, `L-HS-04` fab edge-Cu confirmation, `L-FP-06` 1:1 paper footprint check, `L-FP-07` 3D STEP envelope check, `L-CAM-01..03` KiCad GUI ERC/DRC/zone rebuild, synchronized Gerber/Excellon plot, and GerbView inspection) are tracked explicitly as `PRE_FAB_SIGNOFF` in [azonenberg_checklist_audit.json](../eval_pcb/tt27a_eval_carrier/azonenberg_checklist_audit.json).

---

## 1. Architecture & Electrical Partitioning

The carrier matches the exact `tt_um_tt27a_fast_adc` electrical domains (`rtl/tt_um_tt27a_fast_adc_dig.v`, `layout/tt27a_top_summary.json`):

- **Power Domain Boundary & Thin-Oxide Protection:** On Tiny Tapeout IHP (`ihp-sg13cmos5l`), the digital pad ring (`IOVDD`, `J8.3`) runs at **`3.30 V` LVCMOS** with internal level shifting to the **`1.200 V` `VDPWR` core (`J8.1`)**, whereas the 6 analog pins **`ua[0..5]`** connect directly to `1.20 V` thin-oxide core switches (`V_max = 1.32 V`, zero `3.3 V` `VAPWR`). Accordingly:
  - All host/clock/SPI/I2C logic operates natively at `3.30 V`.
  - `VDPWR` is hardware-bounded at `<= 1.200 V` (`JP1` fixed thin-film setpoints, no potentiometer).
  - `VD_PG` gates BOTH `U5` (`REF6225` `EN`) and `Y1` (`SG-210STF` `OE`), holding `ua[2]` (`VREF`), `VCM04`, and `clk` off (`0.0 mV` back-powering) whenever `VDPWR` is disabled or tripped.
  - `D3` and `D4` (`Diodes Inc BAT54SDW-7-F`, `SOT-363`, `V_f <= 0.38 V` dual Schottky) clamp `ua[0]`, `ua[1]`, `ua[3]`, and `ua[5]` to `[GND, UA2 = 0.900 V]` — actively sunk by the bidirectional `OPA2320` ChA output stage (`I_SC = ±65 mA`) rather than the source-only `VDPWR` LDO — clamping `+3.0 V` overdrive on `J2`, `J3` (via `RN10` `100 Ω`), and `J4` (via `RN10` `100 Ω`) to `<= 1.22 V` (`< 1.32 V` core oxide limit) with `0.0 mV` `VDPWR` rail lift.
- **Single-Supply +5.0 V Inlet Protection (`sheet_power_vref.kicad_sch`):** `J1` (`GCT USB4125-GF-A` 6-pin power-only USB-C with `RN3` `2×5.10 kΩ` `CC1/CC2` UFP pull-downs and 4 oblong PTH shield legs) -> `F1` (`Bourns MF-MSMF075/24` `750 mA` hold / `1.5 A` trip PTC) -> `D1` (`Littelfuse SMBJ5.0A` `600 W` TVS) -> `Q1` (`Diodes Inc DMP2035U-7` `30 mΩ` reverse-polarity PMOS with `D2` `BZT52C5V1` `5.1 V` Zener + `R3` `100 kΩ` gate pull-down) -> `C1` (`47 µF 16 V` polarized polymer electrolytic bulk cap). Downstream rails: `U2` (`TI TPS7A2033PDBVR` `300 mA`, `6.5 µVrms`, `+3.30 V` un-gated digital/host/telemetry rail) and damped Pi-filter `FB1 + R6 (1.0 Ω) + C4 (10 µF) || C21 (100 nF)` feeding quiet `+5V_ANA` (`V5A`).
- **Hardware-Bounded `1.200 V / 1.080 V` `VDPWR` + `INA228` Dual-Range Power Monitor (`sheet_vdpwr_vref.kicad_sch`):** `U3` (`TI TPS7A9401DSCR`, `0.46 µVrms`, `100 dB` PSRR, `I_NR/SS = 150 µA`, `WSON-10-1EP` with `2×2` segmented stencil paste & 3 solid thermal vias) uses SPDT jumper `JP1` selecting fixed `0.1%` thin-film resistors `R11 = 8.00 kΩ` (`1.2000 V` POR) or `R12 = 7.20 kΩ` (`1.0800 V` SS corner proxy). `U3.8` (`SNS`) ties locally to `VD_LDO` **before** `R13` (`0.100 Ω` active shunt, `2.0 mV` drop @ `20 mA`) and `R14` (`10.0 kΩ` sleep shunt when `JP2` is open), keeping `R14` completely outside the LDO feedback loop (eliminating sleep-startup overvoltage and low-frequency loop oscillation). `U4.8` (`INA228` `VBUS`) also taps upstream `VD_LDO` so `VBUS` bias current bypasses `R14`. `FB_PG` divider (`R7 = 365 kΩ 1%`, `RN6 = 100 kΩ 1%`, `R_par = 78.49 kΩ`) sets `~58%` current limit (`~580 mA`) and worst-case rising PG `0.992 V < 1.080 V` SS corner. `RN11` (`2×10.0 kΩ`) pulls up open-drain `VD_PG` (driving outward amber LED `D8` via `Q2` `2N7002LT1G` + `R4 = 1.00 kΩ` without loading PG) and wired-OR `KILL_N` (`U4.3` + `U12.3` + outward momentary push-to-kill switch `SW1` + `J7.14`), which gates `U11` (`SN74LVC1G08`) into `U3.3` (`EN_UV`, `100 kΩ` fail-safe pull-down). Four-decade DUT PDN (`C9=10 µF 0805`, `C10=1 µF 0402`, `C11=100 nF 0402`, `C12=10 nF 0201 C0G`, plus `R16=1.0 Ω / C13=100 nF` snubber) sits directly beside `J8.1`.
- **Precision `0.9000 V` CDAC `VREF` & `0.4017 V` Balun `VCM` (`sheet_vdpwr_vref.kicad_sch`):** `U5` (`TI REF6225IDGKR`, `2.500 V`, `3 ppm/°C`, `EN = VD_PG`, Pin 3 `SS` left open per `SBOS748` §6/7.3, `C14 = 10 µF` mandatory `FILT` cap, `C15 = 47 µF 10 V` `KEMET T520B476M010ATE040` conductive polymer with built-in `40 mΩ` max ESR inside the `5–100 mΩ` stability window and zero DC-bias capacitance collapse) drives `R17/R18` (`16.0 kΩ / 9.00 kΩ 0.1%`, `C16 = 1 µF`) -> `0.9000 V` buffered by `U6` ChA (`TI OPA2320AIDGKR`, `20 MHz`, `0.2 pA`, real `R_O = 90 Ω` modeled) with dual feedback (`R19 = 10.0 Ω`, `R20 = 100 kΩ`, `C17 = 10 nF C0G` into `C18 = 10 µF`), and `R21/R22` (`21.0 kΩ / 4.02 kΩ 0.1%`, `C19 = 1 µF`) -> `0.4017 V` `VCM04`.
- **Wideband `50 Ω` `0.4–500 MHz` Passive RF Balun Diff AFE, RC Hook & Guard-Ringed `ATEST` (`sheet_analog_afe.kicad_sch`):** Edge-launch `J2` (`SMA_VIN`) -> `T1` (`Mini-Circuits TC1-1T+` `50 Ω` 1:1 RF balun in exact `AT224-1A` 5-pin Top-View land pattern verified visually against `TC1-1T+.pdf` p. 2 Pick & Place top-face drawing: CW `1=TL/BAL_P, 2=TM/VCM04, 3=TR/BAL_N, 4=BR/GND, 6=BL/VIN`; `4.4 × 5.2 mm` L2 GND core cutout) -> `R45 = 49.9 Ω` secondary load + matched `R23/R24 = 24.9 Ω 0.1%` + `C20 = 100 pF C0G` differential AAF -> `100%`-coupled `100 Ω` differential pair `UA0/UA1` (`J8.21/22`, shortest-path Dijkstra skew `0.0408 mm <= 0.050 mm`) clamped by `D3` (`BAT54SDW-7-F`). `J3` (`SMA_RC_IN`, `R25 = 49.9 Ω` + `RN10` `100 Ω` + `D4` clamp) drives `ua[3]`; `J4` (`SMA_RC_OUT`, `RN10` `100 Ω` + `D4` clamp) taps `ua[5]`. High-Z `ua[4]` (`ATEST`/ETS `v_hold`) routes inside dual via-stitched `F.Cu` GND guard rails directly to `U6` ChB (`OPA2320`, `0.2 pA` bias) -> `R26 = 49.9 Ω` -> `J5` (`SMA_ATEST`).
- **Clocks, Full Off-Board ESD, Thermal & Host/DUT Interfaces (`sheet_clocks_host_dut.kicad_sch`):** `Y1` (`Epson SG-210STF` `83.3333 MHz` non-MEMS quartz XO, `< 0.5 ps` rms jitter, `OE = VD_PG`) -> `RN8` (`33 Ω`) -> `J8.5` (`clk`); `J6` (`SMA_EXT_CLK`) -> `R28 = 49.9 Ω` -> `C25 = 100 nF` AC-coupling + `RN9 = 2×10.0 kΩ` (`V3V3/2 = 1.65 V` DC bias for standard `0 V`-centered RF clock generators) -> `U8` (`SN74LVC1G17` Schmitt) -> `RN8` (`33 Ω`) -> `J8.11` (`ui_in[3]`). Three `ST USBLC6-4SC6` 4-channel ESD arrays (`U9` SPI, `U10` GPIO, `U13` I2C/`H_VEN`/`KILL_N`, `15 kV` air) plus `D5` (`TI TPD1E10B06DPYR`, `30 kV` air on `J7.13 VD_PG`) protect **100% of all 13/13 off-board signal pins on keyed `2×8` host header `J7` (standard `F.Cu` `2×8` chirality `+6.45 mm²`, rotated `180°` with notch North and Pin-1 silkscreen marker NE) plus tactile `SW1`**, with `RN1` (`4×33 Ω`) SPI damping and `RN2`/`RN7` boot-state straps. `U12` (`TMP117AIDRVR`, `±0.1 °C`, I2C `0x48`, thermal pad unsoldered per `SNOSD82D` p. 35) monitors PCB temperature near `J8`. `TP1` (`DNP_BARE_PAD`, `in_bom no`, `$0.00`, `1×3` 0-paste `2.54 mm` bare copper SMD strip: `1=VDPWR, 2=GND, 3=UA2`) enables `2.54 mm` scope ground-spring probing of `VDPWR` and `VREF`; digital telemetry `uo_out[1..3]` (`burst_done`, `|s_eoc`, `clk_div16`) are exposed directly on `J8.17..19` `2.54 mm` PTH pins beside `J8.20` (`GND`) with zero stub capacitance and zero unshielded off-board header pins.
- **Host Interface Power-Sequencing Note (`J7.1` `V3V3`):** `J7.1` is a `3.30 V` `VIO` reference output sourced by `U2` (`TPS7A2033PDBVR`, `300 mA` current-limited) for sensing/level-matching the host adapter. Do **not** back-feed an external `3.3 V` regulator into `J7.1`, and do not drive `3.3 V` host signals into `J7` while `J1` USB-C power is unplugged (which would forward-bias `USBLC6-4SC6` steering diodes into the unpowered `V3V3` rail).

### Mating TT27a DUT Breakout Socket Contract (`J8`, `Samtec SSW-114-02-G-D`, `2×14` `2.54 mm`)

| Pin | Net | Signal | Pin | Net | Signal |
| :---: | :--- | :--- | :---: | :--- | :--- |
| `1` | `VDPWR` | `1.200 V` Core Supply | `2` | `GND` | Ground |
| `3` | `V3V3` | `3.30 V` Pad-Ring `IOVDD` | `4` | `GND` | Ground |
| `5` | `D_CLK` | `clk` (`83.333 MHz` XO, `33 Ω`) | `6` | `ENA` | `ena` (`10 kΩ` PD) |
| `7` | `RST_N` | `rst_n` (`10 kΩ` PD) | `8` | `UI0` | `ui_in[0]` `spi_cs_n` (`33 Ω`) |
| `9` | `UI1` | `ui_in[1]` `spi_sclk` (`33 Ω`) | `10` | `UI2` | `ui_in[2]` `spi_mosi` (`33 Ω`) |
| `11` | `UI3` | `ui_in[3]` `ext_clk` (`33 Ω`) | `12` | `UI4` | `ui_in[4]` `ext_trig` |
| `13` | `UI5` | `ui_in[5]` `ext_burst_arm` | `14` | `UI6` | `ui_in[6]` `mode_8b` (`100 kΩ` PD) |
| `15` | `UI7` | `ui_in[7]` `mode_1x` (`100 kΩ` PD) | `16` | `UO0` | `uo_out[0]` `spi_miso` (`33 Ω`) |
| `17` | `NC_UO1` | `uo_out[1]` `burst_done` (PTH probe) | `18` | `NC_UO2` | `uo_out[2]` `\|s_eoc` (PTH probe) |
| `19` | `NC_UO3` | `uo_out[3]` `clk_div16` (PTH probe) | `20` | `GND` | Ground (beside `J8.17..19`) |
| `21` | `UA0` | `ua[0]` `vin_p` (`100 Ω` diff + `D3`) | `22` | `UA1` | `ua[1]` `vin_n` (`100 Ω` diff + `D3`) |
| `23` | `UA2` | `ua[2]` `vref` (`0.9000 V` `OPA2320`) | `24` | `GND` | Ground |
| `25` | `UA3` | `ua[3]` `rc_in` (`49.9 Ω` + `100 Ω` + `D4`) | `26` | `UA4` | `ua[4]` `atest` (guard-ringed `U6` ChB) |
| `27` | `UA5` | `ua[5]` `rc_out` (`100 Ω` + `D4`) | `28` | `GND` | Ground |

*(Parallel debug bus `uo_out[7:4]` and `uio[7:0]` are omitted on `J8` because all burst capture, calibration, and EOC telemetry are read out over Mode-0 SPI on `J8.8..10/16`.)*

---

## 2. 4-Layer Stackup, Controlled Impedance & Thermal Budget

Defined in [tt27a_eval_stackup.json](../eval_pcb/tt27a_eval_carrier/tt27a_eval_stackup.json) and embedded directly inside `(setup (stackup ...))` of [tt27a_eval_carrier.kicad_pcb](../eval_pcb/tt27a_eval_carrier/tt27a_eval_carrier.kicad_pcb):

| Layer | Copper / Dielectric | Material | Thickness | Role |
| :--- | :--- | :--- | ---: | :--- |
| `F.Cu` (L1) | 1 oz Cu (ENIG) | Copper | `35 µm` | `50 Ω` CPWG (`0.483 mm W / 0.200 mm gap`), `100 Ω` diff (`0.365 mm W / 0.250 mm S`), `ua[4]` guard ring |
| Core 1 | Dielectric | Rogers RO4350B (`ε_r=3.66`, `tan δ=0.0037`) | `254 µm` | Controlled impedance w/ soldermask (`ε_r≈3.5`, `20 µm`) |
| `In1.Cu` (L2) | 1 oz Cu | Copper | `35 µm` | Solid unbroken GND plane + 5× full-length SMA antipads (`2.60×1.20 mm`) + `T1` magnetic cutout (`4.4×5.2 mm`) + 4× M3 keepouts (`6.6×6.6 mm`) + `L1–L4` marker window |
| Core 2 | Dielectric | Isola 370HR FR-4 (`ε_r=4.04`) | `1000 µm` | Mechanical rigidity (`1.6 mm` total nominal) |
| `In2.Cu` (L3) | 1 oz Cu | Copper | `35 µm` | 4 strictly disjoint (`>= 1.0 mm` gap) power planes (`V5P`, `V3V3`, `VDPWR`, `V5A`) + 4× M3 keepouts + `L1–L4` marker window |
| Prepreg | Dielectric | Isola 370HR FR-4 | `200 µm` | Bottom core |
| `B.Cu` (L4) | 1 oz Cu (ENIG) | Copper | `35 µm` | Low-speed digital escape, SMA straddle GND legs, 3× bottom asymmetric fiducials, mirrored `B.SilkS` |

**50 °C Ambient IC Thermal Budget (Zero External Heatsinks Required):**

| RefDes | Part | Max Power (W) | `R_θJA` (°C/W) | Est. `T_j,max` @ 50 °C | Rating | Margin |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `U2` | `TPS7A2033PDBVR` | `0.204` | `190.0` | `88.8 °C` | `125 °C` | `36.2 °C` |
| `U3` | `TPS7A9401DSCR` (3× solid thermal vias) | `0.190` | `46.1` | `58.8 °C` | `125 °C` | `66.2 °C` |
| `U6` | `OPA2320AIDGKR` | `0.045` | `158.5` | `57.1 °C` | `125 °C` | `67.9 °C` |
| `U5` | `REF6225IDGKR` | `0.030` | `158.5` | `54.8 °C` | `125 °C` | `70.2 °C` |

---

## 3. Verification Results (ERC, DRC, Live `ngspice-47` PCB-SIM & `azonenberg/pcb-checklist`)

### 3.1 CAD ERC & Independent S-Expr Re-Parse Geometric DRC (`eval_pcb/tt27a_eval_carrier/`)

| Gate | Primary Artifact | Key Measured Results | Mutation Non-Vacuity | Status |
| :--- | :--- | :--- | :--- | :--- |
| Multi-Sheet Schematic ERC | `tt27a_eval_erc_report.json` | `90` components (`89` populated `$71.17` + `1` DNP bare-pad `TP1`), `4` `PWR_FLAG`s, `325` pins, `65` nets, `0` opens/single-pin/dup-UUID, `0` `power_out` shorts, `0` undriven `power_in`, max sheet `78,717 B <= 100 KiB`, RTL `J8` pin parity PASS | `7/7` caught (dangling net, dup UUID, missing OD pull-up, swapped op-amp FB, unbalanced S-expr, `power_out` short, undriven `power_in`) | **PASS** |
| 4-Layer Independent S-Expr DRC | `tt27a_eval_drc_report.json` | `102,395 B <= 102,400 B`, `90+10` fps, `510` segs, `153` vias, `11` keepout zones, `0` opens, `0` shorts (incl. NC/FID/pad-pad), min Cu clr `0.1534 mm` (`>= 0.127 mm`), min edge clr `1.775 mm`, Dijkstra diff skew `0.0408 mm` (`UA0=12.4800 mm`, `UA1=12.5208 mm`), `4` `U3` segmented paste pads, `0` missing rotated pad angles, `0` chirality errors (`J7`/`J8` standard `F.Cu` `+6.45 mm²`), `0` silkscreen (incl. `fp_text`)/MH/courtyard/MLCC/ViP errors | `8/8` caught (Cu short, under-width trace, shorted diff meander, missing MH keepout, symmetric fiducials, TP paste, missing rotated pad angle, illegal setup teardrops) | **PASS** (`21/21`) |

### 3.2 Live `ngspice-47` Board-Level Verification (`sim/results/tt27a_eval_pcb_sim.json`)

All 7/7 blocks (90-part BOM-to-SPICE parity + 6 live `ngspice-47` simulations, `0 NaN/Inf`) PASS:

| Block | Circuit Verified | Key Live `ngspice-47` Measurements | Status |
| :--- | :--- | :--- | :--- |
| **SIM 1** | USB-C `+5V` Inlet Protection & Damped `+5V_ANA` (`C4 \|\| C21`) | `+5V @ 100 mA` drop `18.72 mV` (`4.981 V`); `-12 V` reverse blocked to `34 pA` (`2 nV`); `+18 V/2 Ω` surge clamped to `7.75 V` (`Q1 V_GS = 4.97 V`); `+5V_ANA` Pi-filter peaking `-0.003 dB` (vs `+6.78 dB` undamped), `-40.45 dB @ 10 MHz`, `-52.38 dB @ 100 MHz` | **PASS** |
| **SIM 2** | Bounded `VDPWR` (Local `SNS`), `JP2`-Open Startup, `FB_PG`, `VD_PG` Gating, `KILL_N` | `1.1994 V` `VD_LDO` / `1.1974 V` `VDPWR` POR (`2.0 mV` active shunt @ `20 mA`), `1.0775 V` SS proxy; `JP2`-open `1.5 s` startup max `1.1994 V` `VD_LDO` / `1.1946 V` `VDPWR` (`0` overvoltage, settled `4.782 mV` sleep shunt = `4,782×` `INA228` `±1 µV` offset); `R7=365 kΩ/RN6=100 kΩ` `R_par=78.49 kΩ`, worst-case rising PG `0.992 V < 1.080 V` SS; `VD_PG`-off back-powering `0.0 mV`; `Q2` `VD_PG = 3.30 V` (`1.233 mA` `D8`); `11.0 ns` `KILL_N` trip (`0.0 mV` overshoot); max `T_j = 88.8 °C` | **PASS** |
| **SIM 3** | 4-Decade MLCC + `1.0 Ω / 100 nF` PDN | `\|Z_PDN\| <= 0.1051 Ω` across `100 kHz – 200 MHz` (`14.9 mΩ @ 10 MHz`, `45.0 mΩ @ 100 MHz`); `20 mA / 2 ns` burst-start droop `1.41 mV` | **PASS** |
| **SIM 4** | `0.9000 V` `VREF` (`T520B` `40 mΩ` + `OPA2320` Real `R_O=90 Ω`) | `V_DC = 0.899999 V` (`0.9 µV` err); `C15` ESR `40.0 mΩ` inside `5–100 mΩ`; `R19=10 Ω, R20=100 kΩ, C17=10 nF` achieves **`UGF = 2.001 MHz`, `PM = 88.10°`, `min_PM_inband = 37.37°`**; `\|Z_out\| = 0.64 mΩ` DC, `15.26 mΩ @ 1 MHz`, `43.52 mΩ @ 10 MHz`; `1.43 mV` board-node droop under M3 RC-PEX `4×` SAR kickback | **PASS** |
| **SIM 5** | `50 Ω` `TC1-1T+` Balun + `24.9 Ω / 100 pF` AAF + `BAT54SDW` | `VCM = 0.40168 V` (`0.0 µV` diff offset); realistic lossy `TC1-1T+` `\|S21\| = -0.214 dB @ 1 MHz`, `f_-3dB = 20.79 MHz`, `\|S11\| <= -15.5 dB` (`1–15 MHz`, `-22.77 dB @ 10 MHz`); `10-bit` settling `36.77 ns`; `+3.0 V` overdrive clamped via `D3`/`D4` into bidirectional `UA2` (`0.9000 V`) to **`1.2179 V` (`ua[0]`), `1.1615 V` (`ua[3]`), `1.2129 V` (`ua[5]`) <= `1.32 V`**, with **`0.0 mV` source-only `VDPWR` rail pumping** | **PASS** |
| **SIM 6** | Guard-Ringed `ua[4]` `OPA2320` (`R_O=90 Ω, V_OS=150 µV`), `ua[3]` RC Hook & `J6` AC-Coupled Ext Clock | Max DC error `211.1 µV` (`0.05–1.20 V`, incl. `150 µV` typ `V_OS`); `f_-3dB = 30.52 MHz` into `15 pF` probe; `ua[3]` `\|S11\| = -26.74 dB @ 100 MHz`; `J6` `100 MHz +10 dBm` (`±1.0 V`) `0 V`-centered sine biased by `C25/RN9` to `[0.658 V, 2.642 V]` (`> -0.5 V` abs-max) -> `[0.0, 3.30 V]` CMOS out | **PASS** |

### 3.3 Full `azonenberg/pcb-checklist` Audit (`132 / 132` Items)

Automated audit script `eval_pcb/audit_azonenberg_checklist.py` writes the complete 132-item itemized JSON report to [azonenberg_checklist_audit.json](../eval_pcb/tt27a_eval_carrier/azonenberg_checklist_audit.json):

| Checklist File | Total Items | `PASS` | `N/A` (Non-FPGA/Rigid) | `PRE_FAB_SIGNOFF` | `FAIL` |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `schematic-checklist.md` | `60` | `49` | `11` | `0` | **`0`** |
| `layout-checklist.md` | `72` | `59` | `6` | `7` | **`0`** |
| **Combined Total** | **`132`** | **`108`** | **`17`** | **`7`** | **`0`** |

**Pre-Fabrication Fab & Workstation Signoff Steps (`7` items tracked as `PRE_FAB_SIGNOFF`):**
1. **`L-DFM-05`:** Obtain written stackup and controlled-impedance confirmation from the chosen PCB fab for the `254 µm` RO4350B / `1.0 mm` 370HR / `200 µm` prepreg ENIG build.
2. **`L-HS-04`:** Confirm with the chosen PCB fab that copper-to-edge (`0.00 mm`) edge-launch SMA pads (`J2–J6`) are supported on the panel/rout edge.
3. **`L-FP-06`:** Print `tt27a_eval_carrier.kicad_pcb` at `1:1` scale on paper and seat physical samples (`J1`, `J2–J6`, `J7`, `J8`, `T1`, `U3`, `U4`, `U5`, `U6`, `C15`) before ordering PCBs.
4. **`L-FP-07`:** Inspect 3D STEP envelope in KiCad 8 3D Viewer (SMA straddle launches, USB-C overhang, shrouded `J7`, DUT dock `J8`).
5. **`L-CAM-01`:** Open `tt27a_eval_carrier.kicad_pro` in KiCad 8, run native schematic ERC, press `B` in PCB Editor to build L2/L3 copper zone fills, and run native KiCad 8 DRC before plotting CAM files.
6. **`L-CAM-02`:** Plot all Gerber layers (`F.Cu`, `In1.Cu`, `In2.Cu`, `B.Cu`, `SilkS`, `Mask`, `Paste`, `Edge.Cuts`) and Excellon PTH/NPTH drills in one synchronized KiCad Jobset.
7. **`L-CAM-03`:** Visually verify exported Gerbers and drill files in GerbView (confirming full-length L2 SMA antipads, `T1` core cutout, `MH1–MH4` L2/L3 keepouts, `U3` `2×2` segmented paste apertures, mirrored `B.SilkS`, zero paste on SMAs/`TP1`, and NPTH/oblong drill hits).

---

## 4. Reproducing All PCB Artifacts

```bash
# Regenerate KiCad 8 schematics, BOM, stackup, 4-layer PCB, ERC/DRC, live ngspice-47 PCB-SIM, and 132-item checklist audit (zero IC PDK required):
./scripts/reproduce_all.sh --pcb

# Regenerate the 4-panel visual layout & SPICE figure on demand (output outside git):
python3 eval_pcb/generate_pcb_fig.py --out /tmp/fig8_tt27a_eval_pcb_sim_layout.png
```

---

## 5. AI-Assistance Disclosure

Per `CONTRIBUTING.md`, portions of the procedural KiCad 8 schematic/PCB Python generators, independent S-expr ERC/DRC verifiers, `ngspice-47` simulation scripts, checklist auditor, and documentation in `eval_pcb/` and `docs/tt27a_eval_pcb_design.md` were developed with AI assistance and validated mechanically against official component manufacturer PDF datasheets, RTL pinout parity, live `ngspice-47` simulations, and independent multi-model technical reviews.
