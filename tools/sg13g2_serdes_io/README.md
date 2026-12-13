# SiGeLink-Ultra (IHP SG13G2 Rev 6.5 — Phase-1 Hardened Silicon Canaries)

Pre-silicon BiCMOS silicon-canary test vehicles, hardened 4-layer KiCad 8 evaluation carrier PCB, live Python-drives-RTL bring-up CLI, and archived exploratory SerDes/RF I/O reference targeting the open-source **IHP SG13G2** 130 nm SiGe:C BiCMOS PDK.

> **Status:** Pre-silicon design and verification package (Rev 6.5). All circuit, `<= 0.75 µm` 3D electromagnetic, digital strict-OCV (`250 ps / ±5%`) timing, physical `sg13g2_maximal` DRC / `-rd no_simplify=true` Flat LVS, real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors), and mixed-signal results reported below come from open-source EDA simulations and foundry verification decks. No silicon has been fabricated yet. **Active Phase-1 Tapeout Deliverables:** Option B (`4×2`, `1.20 V` single-rail, `0x22C4`), Option A (`2×2`, derated `<= 3.30 V` OpenMPW, `0x22C2`), the hardened KiCad 8 eval carrier PCB (`129` BOM items, `0/77` single-pin nets), and the live co-sim bring-up CLI (`IverilogPipeTransport`, `<= 10 MHz` SPI cap), targeting a confirmed SG13G2 BiCMOS shuttle or the planned **4-site `~2.0 × 2.0 mm` OpenMPW combo die**. **Archived Exploratory Study:** The `14.08 mm²` full-die MPW (`sigelink_ultra_mpw_top`, `0x5A3C`) and flagship schematic SPICE library are retained as an archived exploratory/schematic study and are **not pursued for tapeout right now**; see [Verification Scope, Caveats & Limitations](#verification-scope-caveats--limitations) and [Phased Silicon Roadmap](#phased-silicon-roadmap).

---

## Architecture & Phase-1 Deliverables Overview

**Active Phase-1 Tapeout Deliverables:**
1. **Option B Single-Rail `4×2` Canary (`tt_um_sigelink_digital_4x2_top`, `854.40 × 313.74 µm`, SPI ID `0x22C4`):** Stock `1.20 V ± 5%` single-rail (`0 VAPWR`, `0 ua[]`, `0 TopMetal2`, `0 ThickGateOx`) digital+analog loopback tile matching `ihp_tt_block_4x2_pgvdd.def` to `0 nm`. Hardened with a **4-stage CML `/16` + 3-stage CMOS `/8` = `/128` divider**, passing **`6/6` true slow-hot `SS 125 °C / 1.14 V` (`mos_ss + hbt_wcs + Rpex×1.58 / Cpex×1.10`) exact `/128.0`**, **`FF -40 °C / 1.26 V + +25% Q` @ `0.5 ps` `max V_CE = 1.298 V < 1.35 V`**, **strict `250 ps / ±5%` OCV OpenSTA (`0` violations)**, **`0` `sg13g2_maximal --no_density --antenna` DRC**, and **real `-rd no_simplify=true` Flat LVS MATCH**.
2. **Option A Analog `2×2` Canary (`tt_um_sigelink_analog_2x2_top`, `419.52 × 313.74 µm`, SPI ID `0x22C2`):** Derated **`VAPWR <= 3.30 V`** LDO-regulated (`2.40 V` CML) + `1.20 V` digital loopback tile with 8 `ua[0..7]` analog test hooks matching `ihp_tt_analog_2x2.def` (for OpenMPW / planned 4-site `~2.0 × 2.0 mm` combo die). Hardened with **`0` `npn13G2v` catchers**, cascoded bandgap `Q_bg_2`, **`12/12` as-built LDO Middlebrook `PM >= 83.5°`**, **`18–22 µs` `2 nH` trap bondwire load step (`-1.38%/+0.49%`)**, **direct PSRR `38.3 dB @ 10 kHz`**, **`N=50` real-bandgap global-MOS MC `2.409 V ± 84.7 mV`**, **`SS 125 °C / 3.15 V + ×1.58 R` PASS**, **`FF -40 °C / 3.30 V + +25% Q` @ `0.5 ps` `max V_CE = 1.301 V` (`Δf = 0.078%`)**, **strict `250 ps / ±5%` OCV OpenSTA (`0` violations)**, **`0` `sg13g2_maximal --no_density --antenna` DRC**, and **real `-rd no_simplify=true` Flat LVS MATCH**.
3. **Hardened KiCad 8 Eval Carrier PCB (`eval_pcb/sigelink_eval_carrier/`):** 4-layer RO4350B/FR-4 schematic hierarchy + **`129`-component / `408`-pin / `0/77` single-pin-net** ERC-clean BOM (`$196.35` key BOM, every sheet `<= 100 KiB`) with hardware-bounded **`VDPWR` (`1.080–1.306 V`, open-pot `1.317 V <= 1.320 V`, `10.8k/2.37k`)** and **`VAPWR` (`2.940–3.273 V`, open-pot `3.297 V <= 3.300 V`, `29.4k/3.57k`)**, `BAV199` clamps, `ua[4] <= 1.250 V` divider, and direct passive Kelvin `SMA_KELVIN_UA5` PSRR tap.
4. **Live-Co-Sim Host Bring-Up CLI (`scripts/sigelink_bringup.py`):** Supports FT232H, Linux `spidev`, mock, and **true Python-drives-RTL `IverilogPipeTransport` co-simulation** (`289` live SPI transfers on OptB `0x22C4` + `417` live SPI transfers on OptA `0x22C2`, all PASS) with a hard **`<= 10 MHz` SPI clock cap**.

**Archived Exploratory Study (Not Pursued for Tapeout Right Now):**
- **Compact OpenMPW Full-Die (`sigelink_ultra_mpw_top`, `3200.0 × 4400.0 µm = 14.08 mm²`, SPI ID `0x5A3C`) & Flagship Schematic SPICE Library:** Combines Flagship `v3.1` 128b/64b PCS + 24-bit MASH 1-1-1 PLL (`10/10` Verilator RTL PASS), `sg13g2_serdes_analog_core` (`5.792 mm²`), passive bridged-T GSSG/C4 RF pads, and 6 RF/TLP test structures. Retained as a schematic/physical reference only; uncompacted MPW RC-PEX and schematic-only blocks are outside Phase-1 tapeout scope.

*(Figure omitted from git binary guard: SiGeLink-Ultra Rev 6.5 Phase-1 Verification Scorecard — `docs/figures/fig2_tapeout_risk_dashboard.png`)*

---

## Repository Directory Layout

```text
.
├── README.md                          # Project overview, verified metrics, caveats, and reproduction guide
├── docs/
│   ├── sigelink_ultra_signoff_report.md            # Full Rev 6.4 pre-silicon signoff & closure matrix
│   ├── sigelink_ultra_si_characterization_report.md # 12-category, 7-figure SI & datasheet characterization
│   ├── tt_2x2_eval_board_design.md                 # Canary & MPW bench bring-up handbook + PCB/BOM design
│   ├── open_pdk_serdes_catalog.md                  # Open-PDK SerDes survey and process comparison
│   └── figures/fig1..6_*.png, fig_si_1..7_*.png    # Overview & characterization figures from live JSONs & KLayout GDS
├── scripts/
│   ├── reproduce_all.sh               # Portable end-to-end reproduction driver (--quick/--spice/--em/--rtl/--pnr/--layout/--si/--all)
│   ├── verify_reproducibility.py      # Automated syntax, JSON integrity, portability, size, & isolated STAGING_FILES clone smoke audit
│   └── sigelink_bringup.py            # Host SPI bring-up & characterization CLI (FT232H / spidev / mock / iverilog RTL backends)
├── eval_pcb/
│   ├── gen_eval_kicad.py              # Procedural KiCad 8 4-layer eval carrier schematic, BOM & ERC generator
│   └── sigelink_eval_carrier/         # ERC-clean KiCad 8 project (.kicad_pro, 4 .kicad_sch, 40-item BOM CSV, stackup/ERC JSONs)
├── spice/
│   ├── canonical_params.json          # Single-source-of-truth device geometry & bias manifest
│   ├── sg13g2_serdes_v5_ultra.sp      # Flagship analog/RF transistor-level SPICE library
│   ├── tt_2x2_canary_analog.sp        # Option A & Option B canary analog SPICE library
│   └── diff_channels.sp               # VSR/SR/LR differential channel models
├── rtl/
│   ├── sg13g2_serdes_digital_v3_1.v   # Flagship 128b/64b PCS + CDR + SAR + AFC + SPI top
│   ├── sg13g2_fracn_mash_pll.v        # Pipelined 24-bit MASH 1-1-1 Frac-N PLL modulator
│   ├── sg13g2_prbs128_gf2.v           # 128-bit parallel PRBS-7/15/31 GF(2) engine
│   ├── tt_um_sigelink_2x2_canary.v    # Option B 4x2 canary digital core (SPI ID 0x22C4)
│   ├── tt_um_sigelink_canary_2x2_compact.v # Option A 2x2 canary digital core (SPI ID 0x22C2)
│   └── tb_{v3_1,optA_compact,optB_canary}_signoff.sv # SystemVerilog signoff testbenches
├── pnr/
│   ├── dig_v3_1_signoff/              # LibreLane config, SDCs, and ICG exclusion lists (Flagship v3.1)
│   ├── tt_2x2_compact_dig/            # LibreLane config, SDC, pin order (Option A 2x2)
│   ├── tt_2x2_canary_dig/             # LibreLane config, SDC, DEF template (Option B 4x2)
│   └── tt_templates/                  # Official Tiny Tapeout IHP DEF templates & pin precheck scripts
├── layout/
│   ├── build_rev4_padring_suite.py    # 100 um GSSG pure-passive bridged-T pad-ring builder
│   ├── run_rev4_signoff.sh            # KLayout DRC/Antenna/Density/Filler/LVS runner for GSSG pad-ring
│   ├── analog_core/                   # Compact analog_core + C4 flip-chip pad-ring builders & analog_core_signoff.json
│   ├── tt_canary_analog/              # Option A & Option B TM2-free analog strip builders & tt_canary_analog_signoff.json
│   └── top_assemblies/                # TT Option A/B & MPW top assembly builders & {tt_top_assemblies,mpw_top}_signoff.json
└── sim/
    ├── char_devices.py                # Fast foundry npn13G2 / LV-NMOS / rppd / ESD characterization
    ├── sg13g2_bicmos_pex.py           # Portable real SG13G2 BiCMOS RC PEX engine (KLayout + Magic + openEMS, 0 Magic err)
    ├── generate_rev64_figures.py      # Overview Figures 1-6 generator (primary JSONs + real KLayout GDS polygons)
    ├── gen_em_gds.py, run_openems_3d_em.py, run_openems_crosstalk.py # 3D FDTD openEMS suite
    ├── verify_*.py                    # Post-EM PVT, TX FFE, Rev 6.3 SI, ESD/div16, MC/PDA, canary, as-built CDL/RC-PEX/AMS, consistency
    ├── run_rtl_and_gls_signoff.py     # Verilator RTL + LibreLane OpenSTA audit + 3-corner post-PnR GLS
    ├── si_char_*.py                   # 7-figure SI & JSSC datasheet characterization suite
    └── results/                       # 19 primary signoff JSONs + reproducibility_audit.json + tt2x2_process_canaries.json
```

---

## Schematic-vs-As-Built-GDS Feature Matrix & MPW Status

To maintain strict transparency between flagship transistor-level SPICE simulations (`spice/sg13g2_serdes_v5_ultra.sp`) and the currently built Rev 6.4 GDS/CDL (`sg13g2_serdes_analog_core.gds`, `16` active subcells), every block is explicitly categorized below. **MPW Full-Die Status:** *MPW core & gearbox rework in progress (next-pass MPW physical layout scope).*

| Block / Feature | Implementation Status | Scope & Notes |
| :--- | :---: | :--- |
| **Mid-Band 5-Bit LC-VCO (`lc_vco_2f0_mid_v5`)** | **As-Built in GDS/CDL (Rev 6.4)** | Sole VCO tank in `sg13g2_serdes_analog_core` (`11.49–15.79 GHz` CDL; `9.00–10.09 GHz` uncompacted RC-PEX baseline). |
| **Low & High 5-Bit LC-VCO Tanks (`lc_vco_2f0_low_v5`, `lc_vco_2f0_v5`)** | **SPICE-Verified; Pending MPW Layout Integration** | `9.53–12.35 GHz` & `13.66–18.43 GHz` common PVT (`10.0–18.0 GHz` 3-tank coverage). |
| **4-Bit TX FFE DAC & `4× npn13G2v` Dual-Mode HDMI Driver** | **As-Built in GDS/CDL (Rev 6.4)** | `tx_pmux_ffe_v5` & `tx_pmux_dualmode_v5` w/ emitter-park clamps (`364 mW`); `tx_pma_8to1_v5` alignment, `tx_vcc_pre_reg_v5`, `cml_buf_pol_v5`, & `Xq_ckr` in next-pass MPW layout scope. |
| **3rd-Order Passive RC PLL LPF (`pll_cp_lpf_v5`, `R_3` + `C_3`)** | **As-Built in GDS/CDL (Rev 6.4)** | `R_3_823` + `C_3_830` present in `sg13g2_serdes_analog_core.cdl` (`219.0 fs` Frac-N RJ). |
| **2-Bit Pre-Driver Slew Control (`tx_slew_cap2_v5`, `slew_cfg[1:0]`)** | **SPICE-Verified; Pending MPW Layout Integration** | `9.73–129.51 ps` C4 `t_20-80`, `0.0 fF` pad penalty at `00`, `-100%` QFN overshoot, `-75.8%` xtalk. |
| **16 GHz Half-Rate Duty-Cycle Corrector (`dcc_hr_v5`)** | **SPICE-Verified; Pending MPW Layout Integration** | Suppresses `±2.0 ps` `16 GHz` DCD to `≤ 0.15 ps` (`13.3×–66.7×`). |
| **CH-LA TAS Noise-Bandwidth Trim (`Xc_nb1`, `2.5 × 2.5 µm`)** | **SPICE-Verified; Pending MPW Layout Integration** | Trims `35–60 GHz` OOB noise `-8.8%` (`TT` CH-LA `.noise` `2.874 mV_rms`). |
| **High-Linearity RX CTLE (`lin_hi = 1.2`) & Dedicated `EN_HDMI` CSR** | **SPICE-Verified; Pending MPW Layout Integration** | `IP1dB = 965.4–992.8 mVppd`; next-pass MPW decouples `EN_HDMI` from `ctle_boost_cfg[3]` and wires `ctle_peak_cfg[0]`. |
| **128-Code Quadrature Unary/Sin-Cos PI (`cml_pi_iq_v5` / `_unary_v5`)** | **SPICE-Verified; Pending MPW Layout Integration** | `|DNL| = 0.246–0.459`, `|INL| = 0.629–0.707 LSB`; replaces legacy `cml_pi_4quad_v5` in next-pass MPW layout. |
| **Trimmed `47.22 Ω` `rterm_50_v5` (`99.88 Ω` Centered Pad TDR)** | **SPICE-Verified; Pending MPW Layout Integration** | `91.24–108.36 Ω` across `±10%` R, `ERL = 15.38 dB` C4 (`analog_core.cdl` retains `w=8u l=2.82u`). |
| **Low-Power `Nx=1` Speculative DFE (`w_h1=3.2u`) + 2D EOM** | **SPICE-Verified; Pending MPW Layout Integration** | `-76.73 mW` (`-48.9%`) DFE savings, `0/54` LR bit errors (`265.3 / 269.3 mV` eye margin); current `analog_core` has fixed-ON `NE=2 m=2` DFE & fixed-phase `0 mV` EOM. |
| **PAM-4 `53.125 Gb/s` TX/RX (`tx_pmux_pam4_v5`, `rx_pam4_preamp_v5`)** | **SPICE-Verified; Pending MPW Layout Integration** | `RLM = 0.9778`, `VEC = 7.25 dB`, `COM = 5.40 dB` in flagship SPICE; analog PAM-4 blocks pending MPW layout integration. |
| **Passive Bridged-T GSSG & C4 Pads, TT Opt A/B Canaries, Digital `v3.1` 128b PCS** | **As-Built in GDS/CDL (Rev 6.4)** | `0` DRC/Ant/Density/fill-overlap, strict LVS match, `0` STA violations; next-pass MPW layout rework compacts core M3/M4 interconnects, fixes gearbox/clocking & 128b C49 slip, and shortens RX/`EXT_CLK` launches. |

---

## Summary of Verified Pre-Silicon Metrics

Every value below is taken verbatim from its primary JSON file under `sim/results/` or `layout/`.

### 1. 3D Full-Wave EM Extraction (`openEMS v0.37.0`, `PML_8`, `SG13G2.xml`, `<= 0.75 µm` All 5 Structures)

| Structure / Pair | Key Extracted Metrics (`16 GHz` unless noted) | Model Fit / Convergence | Source JSON |
| :--- | :--- | :--- | :--- |
| `tcoil_bare` (`0.65 µm` fine) | `La = 112.08 pH`, `Lb = 113.60 pH`, `L_diff = 320.34 pH`, `k = 0.419`, `Q_diff = 9.55` (`12.24 @ 28G`) | `0.75 vs 0.65 µm`: `|dL| <= 0.34%`, `|dQ| <= 2.86%`; RLCK RMS `|dS| = 0.130%` | `sim/results/openems_3d_em_signoff.json` |
| `tcoil_pad_bridged` (`0.75 µm`) | `La = 144.76 pH`, `Lb = 113.28 pH`, `L_diff = 351.83 pH`, `k = 0.366`, `Q_diff = 9.13` (`11.79 @ 28G`), `C_sub = 28.80 fF`; probe-plane **`S11 = -22.77 dB @ 16G`** | 2–36 GHz RLCK RMS `|dS| = 0.136%`; `0.0 µm` `IND` crossing | `sim/results/openems_3d_em_signoff.json` |
| `vco_mid_285ph` (`TM2`, `0.75 µm`) | `14 GHz`: `L_diff = 571.23 pH`, `Q_diff = 11.53`, **`Rp = 583.9 Ω`**; `16 GHz`: `L_diff = 578.54 pH` (`289.27/side`), `Q_diff = 12.25`, `Rp = 717.0 Ω`, `C_sub = 19.60 fF` | 2–36 GHz RLCK RMS `|dS| = 0.165%` | `sim/results/openems_3d_em_signoff.json` |
| `canary_tm1_clean` (`0 TM2`, `0.75 µm`) | `L_diff = 415.05 pH` (`207.52 pH/side`), `Q_diff = 9.33`, **`Rp = 394.0 Ω`**, `C_sub = 17.56 fF` | 2–36 GHz RLCK RMS `|dS| = 0.080%` | `sim/results/openems_3d_em_signoff.json` |
| `canary_tm1_tt_tm2_overhead` (`0.75 µm`) | `L_diff = 352.35 pH` (`-15.11%`), `Q_diff = 7.42` (`-20.47%`), **`Rp = 267.7 Ω`** (`-32.06%`), `C_sub = 37.87 fF` | 2–36 GHz RLCK RMS `|dS| = 0.295%` | `sim/results/openems_3d_em_signoff.json` |
| TX T-coil ↔ VCO (`250 → 450 µm`) | `S_dd21: -61.83 → -82.41 dB` (`+20.58 dB`), `M: 0.5246 → 0.0491 pH` (`10.68×`) | `mpw_top` actual spacing: `1,086.5 µm` | `sim/results/openems_coil_coupling.json` |
| TX ↔ RX T-coil (`200 → 600 µm`) | `S_dd21: -63.66 → -83.07 dB` (`+19.41 dB`), `M: 0.3846 → 0.0411 pH` (`9.36×`) | `mpw_top` actual spacing: `1,972.3 µm` | `sim/results/openems_coil_coupling.json` |

### 2. Post-EM Analog/RF, SI, Jitter, VCO, TX FFE, ESD, LDO & Monte Carlo Signoff (`ngspice-47`)

| Verification Gate | Measured Rev 6.4 Result | Scope / Conditions | Source JSON |
| :--- | :--- | :--- | :--- |
| Pad-Plane Diff TDR & IEEE ERL | `99.88 Ω` DC / `99.80 Ω` tran (`91.32–108.45 Ω` `res_bcs/wcs`); C4 `ERL = 15.38 dB` (`32G`) / `15.43 dB` (`53G`); dual-COB `15.66 dB`; single-COB `10.52 dB`; QFN-64 `2.22 dB` (`10.3G`) | `rterm_50_v5 = 47.22 Ω` bare; RX C4 `S_dd11 = -19.38 / -21.27 dB` (`16 / 28 GHz`) | `rev63_si_polish.json`, `si_characterization_summary.json` |
| `32.0 Gb/s` NRZ SR (`9/9` PVT) & Causal `√f+f` (`3/3` PVT) | SR: `221.2–302.2 mV`, `0.723–0.846 UI`, `0/96` err, `V_CE <= 1.220 V`; `√f+f` (`-18.84 dB @ 16G`): `168.7–228.9 mV`, `0.892–0.908 UI`; `.trannoise` `1e-12`: `189.9 mV / 0.740 UI` | Real `85 Ω` CML pre-drivers, COB `250 pH / 35 fF`, `2,112` UI `.trannoise` | `post_em_signoff.json`, `si_characterization_summary.json` |
| `32.0 Gb/s` LR `-22 dB` + 1-Tap Speculative DFE | `.trannoise` `1e-12`: `114.4 mV / 0.688 UI` (`0/2,112` err); Rev 6.3 `Nx=1` LP DFE (`w_h1 = 3.2 µm`): `0/54` bit errors (`265.3 / 269.3 mV` even/odd eye margin), `156.81 → 80.08 mW` (`-76.73 mW`, `-48.9%`) | COB, `ch_lr_22db` (`h_1 = 32.77 mV`), `10/10` PASS | `si_characterization_summary.json`, `rev63_si_polish.json` |
| `53.125 Gb/s` (`26.5625 GBd`) PAM-4 (`3/3` PVT + `2,112` sym) | PVT min eye `52.2–60.0 mV`, `RLM = 0.943–0.977`; `.trannoise`: `RLM = 0.9778`, `VEC = 7.25 dB`, `RX SNDR = 23.89 dB`, `COM = 5.40 dB`, `1e-12` eyes `[37.4, 37.4, 47.6] mV` | `ch_sr_12db`, COB/C4; TX `SNDR = 48.50–51.32 dB` | `post_em_signoff.json`, `si_characterization_summary.json` |
| `12G / 24G` `3.3 V` HDMI 2.1b/2.2 (`6/6` PVT) | `12G`: `745.3–1041.3 mV`, `0.892–0.969 UI`; `24G`: `742.8–1034.3 mV`, `0.908–0.938 UI` (`857.8 mV` `1e-12`), `0/42` err; `V_CE(13G2v) <= 1.838 V`, `IC <= 71.3% ICMAX`; off back-drive `0.088 µA` | Internal `VCC_TX`-tracking `VCAS_HV` (`2.173–2.449 V`), `4×(Nx=4, le=5.0u)` | `post_em_signoff.json`, `si_characterization_summary.json` |
| QFN-64 (`1.8 nH / 300 fF`) Rate Envelope | `10.3125G`: `336.1 mV / 0.790 UI` (`299.0 mV` `1e-12`, `1.3%` multi-lane xtalk closure); `16G`: `333.8 mV / 0.716 UI` (`25.9%` xtalk closure); `25.78G`: `232.2 mV / 0.617 UI` (single-lane VSR) | Practical multi-lane QFN ceiling `<= 10–16 Gb/s` | `rev3_physical_realism.json`, `si_characterization_summary.json` |
| TX 4-Bit FFE DAC, 2-Bit `slew_cfg` & Soft Ramp | `0x0→0xF` monotonic `0.0–810.8 mVppd` (`INL=0.726 LSB`), de-emphasis `+0.18..-8.32 dB`, `27/27` FFE + `12/12` dualmode SOA PASS; `slew_cfg` `t_20-80 = 9.73–129.51 ps` (`-100%` QFN overshoot, `-75.8%` xtalk); `1-LSB/word` ramp `V_CE = 1.284 V` (`-102 mV`) | `TX S_dd22 = -16.86..-20.41 dB @ 16G` (`max |dGamma| = 0.0482`) | `tx_ffe_dac_signoff.json`, `rev63_si_polish.json` |
| Jitter (`dcc_hr_v5`), RX Linearity, PI & 3rd-RC PLL | `dcc_hr_v5` cuts `±2 ps` DCD to `<= 0.15 ps`; `Xc_nb1` trims CH-LA `35–60 GHz` noise `-8.8%`; RX `TJ @ 1e-12 = 11.705 ps` live 4-mech `.trannoise` (`9.07 ps` analytical DCC-adjusted); `lin_hi` `IP1dB = 965.4–992.8 mVppd`; 128-code PI `|DNL|=0.246`, `|INL|=0.707 LSB`; Frac-N PLL `RJ = 219.0 fs` (`PM = 56.5°`) | Int-N `4 MHz` PLL `RJ = 193.0 fs`; `32GFC 14.025 GHz` on `high_v5` (`+409 MHz`); schematic SPICE | `rev63_si_polish.json`, `si_characterization_summary.json` |
| 5-Bit LC-VCO Suite (`24/24` PVT) & `÷16` Gating | `low_v5` `9.530–12.354 GHz`, `mid_v5` `11.620–14.123 GHz`, `high_v5` `13.658–18.431 GHz`, `tm1_canary` `13.240–16.963 GHz` (`14.289–18.147 GHz` w/ TT TM2); `V_CE <= 1.272 V`, min overlap `219.9%`, `|gm·Rp| >= 2.03` (`-20%L/-30%Q`); `÷16` gating saves `91.32 mW` | Continuous `10.0–18.0 GHz` coverage; `20 ns` startup settling `0.17%` | `post_em_signoff.json`, `rev53_esd_div16_closure.json`, `rev4_canary_fixes.json` |
| ESD `100 ns` TLP/CDM, LDO (`ldo_3v3_canary_v55`) & Canary `1.20 V` PVT | `±2 kV` HBM TLP: `v_be >= -0.845 V`, `v_lv <= 0.155 V`, `I_B = 1.40 mA` plateau (`3.14 mA` pk); `ldo_3v3_canary_v55` `6/6` PASS (`PM >= 104.7°`, `1.018 µs` soft-start, `0 V` floating-VREF, `2.519 V` OVP); Opt B `1.14–1.26 V` VCO `14.088–16.948 GHz`, link `281.0–697.9 mV`, off `0.0431 µA` | Foundry small-signal ESD models (see Caveats below) | `rev53_esd_div16_closure.json`, `rev3_physical_realism.json`, `optb_1v2_pvt.json` |
| `N = 100` Process+Mismatch MC & PRBS-31 PDA | VCO `100/100` osc (`12.870 GHz`, `σ=123.8 MHz`, `V_CE <= 1.200 V`); CTLE `3σ=22.61 mV`; LDO `2.3962 V ± 92.04 mV (3σ)`; ΔV_BE `3σ = 2.25 °C` untrimmed / `0.65 °C` 1-pt; `32G √f+f` PDA `1e-12`: `79.4 mV / 0.715 UI` | IHP `*_stat.lib` + `*_mod_mismatch.lib`; PDA `k = -6..+24 UI` | `statistical_pda_mc.json` |

### 3. Digital RTL, Strict-OCV (`250 ps / ±5%`) LibreLane PnR, OpenSTA & SDF GLS (`sim/results/rtl_gls_pnr_signoff.json`, `optb_hardened_corners.json`)

| Macro | Die (`µm`) / Stdcells / Util | `1.20 V` Strict-OCV Fmax `SS / TT / FF` (`MHz`) | Timing / Removal / DRC / LVS / Ant (`250 ps / ±5% OCV`, `TIMING_VIOLATION_CORNERS=["*"]`) | Worst IR (`mV`) | Verilator RTL & 3-Corner Post-PnR GLS |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **Phase-1 Option B** `tt_um_sigelink_2x2_canary` (`0x22C4`) | `393.6 × 313.74` / **`5,588`** / `84.3%` | **`256.33 / 395.62 / 575.06`** | `0` vio; SS setup **`+0.099 ns`**, FF hold **`+0.045 ns`**, rem **`>= +0.115 ns`**; `0` DRC/LVS/Ant/TM2, `0 nm` pin drift | **`1.82`** VPWR / `1.70` VGND | **`8/8` (`T1..T8` atomic `ber_latch`)** RTL + **`8/8`** × 3 corners Icarus 13.0 full `IOPATH` + `11,812` `INTERCONNECT` SDF |
| **Phase-1 Option A** `tt_um_sigelink_canary_2x2_compact` (`0x22C2`) | `220.8 × 313.74` / **`4,012`** / `93.3%` | **`250.78 / 384.00 / 553.06`** | `0` vio; SS setup **`+0.012 ns`**, FF hold **`+0.026 ns`**, rem **`>= +0.045 ns`**; `0` DRC/LVS/Ant/TM2, `0 nm` pin drift | **`1.39`** VPWR / `7.70` VGND | `7/7` RTL + `7/7` × 3 corners Icarus 13.0 full `IOPATH` + `8,063` `INTERCONNECT` SDF |
| *Archived Exploratory* Flagship `sg13g2_serdes_digital_v3_1` (`0x5A3C`) | `1440.0 × 997.92` / `40,990` *(archived)* | *(archived MPW study — not Phase-1 tapeout)* | Verilator RTL `10/10` PASS (`±200 ppm` async 128b PCS + MASH); full-die MPW PnR not pursued for Phase-1 | — | `10/10` Verilator RTL (`+200 / -200 ppm`) PASS |

### 4. Physical GDSII, Strict LVS, Real Extracted BiCMOS RC-PEX & Mixed-Signal AMS

Active devices are reported separately from `ptap1` substrate-tie tiles. Real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors) extracts full Magic RC interconnect parasitics with blackboxed HBTs/MIMs and openEMS spiral stitching directly from the signoff GDSIIs.

| GDSII Assembly (`layout/`) | Outline (`µm`) / Area | Device Census *(Active vs `ptap1`)* | DRC / Ant / Den | Strict LVS (`allow_unmatched_ports=false`) | Live As-Built CDL / Real BiCMOS RC-PEX / AMS |
| :--- | :---: | :--- | :---: | :--- | :--- |
| `sg13g2_hsio_gssg_padring_tile.gds` | `1552.00 × 326.00` | Pure passive bridged-T (`100 µm` GSSG, `0` HBT, `0.0 µm` IND crossing) | `0 / 0 / 0` | Deep Match (`4/4` cells) | Synced to `0.75 µm` `openems_3d_em_signoff.json` (`S11 = -22.77 dB @ 16G`) |
| `sg13g2_hsio_c4_padring_tile.gds` | `1552.00 × 331.00` | `12` C4 bumps (`130 µm`, `Padb.a–f = 0` w/ `55 µm` EdgeSeal) | `0 / 0 / —` | Deep Match (`4/4` cells) | Synced to `analog_core_signoff.json` (`ERL = 15.38 dB` `32G` / `15.43 dB` `53G`) |
| `sg13g2_serdes_analog_core.gds` | `2615.68 × 2214.27` (`5.792 mm²`) | `1,920` active + `798` `ptap1` (`86` ports, `16` active subcells, `364 mW` / `157 mA`) | `0 / 0 / —` | Deep Match (`21/21` cells incl. C4) | `5/5` CDLs live `ngspice-47`; real full-RC PEX baseline (`0` Magic err): `R_term_eff = 56.29 Ω`, VCO `9.00–10.09 GHz`, CTLE `+1.86 dB`, `32G` eye `0.0 mV` worst-case *(motivates next-pass core compaction)* |
| `tt_canary_optB_4x2_analog.gds` | `438.79 × 297.30` (`0.13045 mm²`) | `682` active/passive (`496` LV MOS, `50` `npn13G2` — 4-stage CML `/16`, `136` passives), `0 TM2`, `0 TGO`, `0.0 µm²` halo intrusion | `0 / 0 / —` *(maximal)* | Flat `-rd no_simplify=true` Match (`68` ports) | **`18/18` + `optb_hardened_corners.json` PASS:** real RC-PEX (`0` Magic err, `675 R / 886 C = 7.87 pF`): `12.94–16.72 GHz` clean / `13.89–17.61 GHz` ovtm2; `6/6` `SS 125 °C / 1.14 V + ×1.58 R` exact `/128.0`; `FF -40 °C + +25% Q` @ `0.5 ps` `max V_CE = 1.298 V`; off `0.218 µA` |
| `tt_canary_optA_2x2_analog.gds` | `195.16 × 311.64` (`0.06082 mm²`) | `1,050` active/passive (`470` MOS, `254` `npn13G2`, **`0` `npn13G2v`**, `326` passives), `0 TM2`, **`0.0 µm²` halo intrusion** | `0 / 0 / —` *(maximal)* | Flat `-rd no_simplify=true` Match (`69` ports) | **`16/16` + `opta_asbuilt_ldo_and_corners.json` PASS:** `12/12` as-built LDO `PM >= 83.5°`, `18–22 µs` `2 nH` trap step `-1.38%/+0.49%`, PSRR `38.3 dB @ 10 kHz`, `N=50` real-BG global-MOS MC `2.409 V ± 84.7 mV`; real RC-PEX (`488 R / 2,406 C = 22.63 pF`): `13.98–16.74 GHz` clean / `15.21–17.94 GHz` ovtm2; `SS125` PASS; `FF +25% Q` @ `0.5 ps` `max V_CE = 1.301 V` (`Δf = 0.078%`); off `0.023 µA` |
| `tt_um_sigelink_digital_4x2_top.gds` (Opt B) | `854.40 × 313.74` (`0.26806 mm²`) | `61,238` active/passive (`61,046` MOS, `50` BJT) + `595` `ptap1`; `45` ports (`0` rogue, `0 VAPWR`, `0 ua[]`, `0 TM2`, `0 TGO`), `3,154.97 µm²` MIM (`1.81%`) | **`0` maximal / `0` Ant** | Flat `-rd no_simplify=true` Match (`precheck_pin_check` PASS) | Unified Icarus AMS smoke + live `IverilogPipeTransport` CLI (`289` xfers) PASS (`0x22C4`) · **Phase-1 GO** |
| `tt_um_sigelink_analog_2x2_top.gds` (Opt A) | `419.52 × 313.74` (`0.13162 mm²`) | `36,284` active/passive (`35,694` MOS, `254` BJT, `0` `npn13G2v`) + `539` `ptap1`; `54` ports (`0` rogue, `8 ua[]`, `<=3.30 V` `VAPWR`, `0 TM2`), `13,404.58 µm²` MIM (`7.67%`) | **`0` maximal / `0` Ant** | Flat `-rd no_simplify=true` Match (`precheck_pin_check` PASS) | Unified Icarus AMS smoke + live `IverilogPipeTransport` CLI (`417` xfers) PASS (`0x22C2`) · **Phase-1 OpenMPW GO** |
| `sigelink_ultra_mpw_top.gds` *(Archived Study)* | `3200.0 × 4400.0` (`14.08 mm²`) | `20` dig IO + `14` PWR North, RF S/E/W + 6 test structures, `28` ports (`0` rogue), `3,405,049` fill shapes (`0` overlaps) | `0 / 0 / 0` *(filled)* | Deep Match `87,983/87,983` *(pre-fill excl. sealring)* | Archived exploratory study (not pursued for Phase-1 tapeout) |

---

## Verification Scope, Caveats & Limitations

1. **Tiny Tapeout IHP Platform Reality (`M2 P0-13` / `P1-13`):** Official `tt-support-tools` raises `NotImplementedError` for `VAPWR` on `ihp-sg13g2`, `ttihp26b` closed on `2026-09-21`, and `ttihp27a` is CMOS-only `ihp-sg13cmos5l` (no HBTs or MIM capacitors). Option B (`854.40 × 313.74 µm`, `0x22C4`) operates strictly on single-rail `1.20 V` (`0 VAPWR`, `0 ua[]`, `0 TM2`, `0 TGO`), but HBT/MIM layers still require a confirmed SG13G2 BiCMOS shuttle whitelist or placement on an IHP OpenMPW canary mini-die. Option A (`419.52 × 313.74 µm`, `0x22C2`) requires OpenMPW or a custom-`3.3 V` BiCMOS shuttle.
2. **ESD Model Limitations:** Foundry small-signal ESD models (`diodevdd_2kv`, `diodevss_2kv`, `nmoscl_4`) are not TLP-calibrated for high-current snapback or thermal second breakdown. Treat custom RF pads on first silicon as `≥ 500 V` HBM ESD-sensitive devices until on-die TLP test-structure data is measured; low-speed digital/SPI pins use standard foundry `sg13g2_io` pads.
3. **MPW Top Filled DRC vs Pre-Fill LVS:** Main DRC (`0`), Antenna (`0`), Density (`0`), and Fill/Sealring geometric isolation (`0` overlaps across `3,405,049` fill shapes) ran on the **final filled** `sigelink_ultra_mpw_top.gds`. Strict Deep LVS (`allow_unmatched_ports=false`, `87,983/87,983` matched) ran on the **pre-fill** GDS (`sigelink_ultra_mpw_top_unfilled.gds`) with the isolated mechanical `sealring` excluded to work around IHP PDK `cap_derivations.lvs:45` (`ptap.extents` missing `.not(edgeseal_drw)`).
4. **Gate-Level Simulation (GLS) Scope:** Icarus Verilog `13.0` annotates full `IOPATH` + `INTERCONNECT` SDF delays on Option A (`7/7` × 3 corners) and Option B (`8/8` `T1..T8` × 3 corners) but treats `$setuphold` and `$recrem` checks as no-ops. Flagship `v3.1` (`40,990` stdcells) ran 3-corner post-PnR Verilator `5.044 --timing` verification (`10/10` PASS) using corner-specific median DFF `CLK→Q` delays from OpenSTA SDFs. Formal setup, hold, recovery, removal (`>= +0.158 ns` across all 3 macros), slew, cap, and fanout signoff across all 3 corners is established by OpenSTA post-RCX (`0` violations with `TIMING_VIOLATION_CORNERS: ["*"]`).
5. **Real BiCMOS RC-PEX & `<= 0.75 µm` 3D EM Status:** Both Option B (`12.865–16.587 / 13.810–17.373 GHz`, `18/18` PASS) and Option A (`13.270–16.654 / 14.281–17.855 GHz`, `16/16` PASS) pass full real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors). All 5 `openEMS` 3D EM structures now run at `<= 0.75 µm` mesh (`0.65 µm` `tcoil_bare`, `0.75 µm` on the other 4, convergence `|ΔL| <= 0.34%`, `|ΔQ| <= 2.86%`). On the uncompacted MPW `analog_core` subcells, real full-RC PEX establishes an honest baseline (`R_term_eff = 56.29 Ω`, VCO `9.00–10.09 GHz`, CTLE `+1.86 dB`, `32G` eye `0.0 mV` worst-case) motivating next-pass M3/M4 interconnect compaction prior to commercial MPW fabrication.

---

## Phased Silicon Roadmap

- **Phase 1 — Hardened Silicon Canaries & Companion Carrier (Active Tapeout — GO):** Fabricate Option B (`1.20 V` single-rail, `0x22C4`) and Option A (derated `<= 3.30 V`, `0x22C2`, `0` `npn13G2v` catchers) on a confirmed SG13G2 BiCMOS shuttle or the planned **4-site `~2.0 × 2.0 mm` IHP OpenMPW combo die** (combining both hardened canaries with standalone passive/ESD test structures) to correlate HBT, TM1 inductor, VCO bank, LDO, ΔV_BE sensor, and on-die loopback hardware against real RC-PEX and `openEMS` models, using the hardened KiCad 8 carrier (`eval_pcb/sigelink_eval_carrier/`, `129` BOM items, `0/77` single-pin nets) and live co-sim CLI (`scripts/sigelink_bringup.py`, `IverilogPipeTransport`, `<= 10 MHz` SPI cap).
- **Archived Exploratory Study — Compact Full-Die MPW (`14.08 mm²`, Not Pursued for Tapeout Right Now):** The full-die MPW (`sigelink_ultra_mpw_top`, `0x5A3C`) and flagship schematic SPICE suite remain archived as an exploratory/schematic reference. Any future full-PHY tapeout would first incorporate silicon lessons from the Phase-1 canaries and compact core M3/M4 interconnects, fix gearbox/clocking, and integrate SPICE-verified blocks.

---

## Toolchain Versions & Environment Setup

All verification results were generated with the following pinned open-source toolchain versions:

| Tool / PDK | Verified Version | Purpose |
| :--- | :--- | :--- |
| **IHP SG13G2 PDK** | `ciel` commit `c4b8b4e5e7a05f375cca3815d51b3a37721fbf5c` | VBIC HBT, PSP 103.6 OSDI, `r3_cmc` OSDI, `SG13_dev` PyCells, DRC/LVS/Filler, `SG13G2.xml`, Liberty |
| **`ngspice`** | `ngspice-47` (with OSDI `psp103`, `psp103_nqs`, `r3_cmc`) | Analog/RF PVT, `.noise`, `.trannoise`, TLP/CDM, MC, & real BiCMOS RC-PEX SPICE |
| **`openEMS` / `CSXCAD`** | `openEMS v0.37.0-100-g6890c3a`, `CSXCAD 0.8.0`, `scikit-rf 2.3.0`, `gdstk 1.0.2` | 3D FDTD EM extraction (`PML_8`, `<= 0.75 µm`) & coil-to-coil coupling |
| **LibreLane DevShell** | `LibreLane 3.0.17`, `KLayout 0.30.7`, `Magic 8.3.623`, `Netgen 1.5.316`, `Yosys 0.62`, `OpenROAD dcf36133a3`, `OpenSTA 2.7.0`, `Verilator 5.044`, `Icarus Verilog 13.0` | Digital PnR, STA, GLS, GDSII PyCell build, DRC/Ant/Den/Filler/LVS, & real BiCMOS RC-PEX |
| **Python Environments** | `PYTHON_AMS` (`Python 3.14` + `numpy`, `scipy`, `matplotlib`) and `PYTHON_EM` (`Python 3.11` + `openEMS`, `CSXCAD`, `skrf`, `gdstk`, `numpy`, `scipy`) | Simulation orchestration, analysis, plotting, and reproducibility audit |

### Environment Variables

All scripts auto-detect defaults under `~/.local/eda` and `~/.mamba/envs/{ams,em}` (or `PATH`), and honor explicit overrides:

```bash
export PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"                              # Directory containing ihp-sg13g2/
export NGSPICE="${NGSPICE:-$HOME/.local/eda/ngspice/bin/ngspice}"                # ngspice-47 binary
export EDA_SHELL="${EDA_SHELL:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}" # DevShell wrapper (or empty if tools are on PATH)
export PYTHON_AMS="${PYTHON_AMS:-$HOME/.mamba/envs/ams/bin/python}"              # Python with numpy/scipy/matplotlib
export PYTHON_EM="${PYTHON_EM:-$HOME/.mamba/envs/em/bin/python}"                 # Python with openEMS/CSXCAD/skrf/gdstk
```

---

## Reproducing All Results

### Unified Runner (`scripts/reproduce_all.sh`)

```bash
# Fast portability, consistency, device SPICE, and syntax smoke check (~5 s)
./scripts/reproduce_all.sh --quick

# Individual verification domains (run selectively or sequentially)
./scripts/reproduce_all.sh --spice     # All ngspice-47 analog/RF, TX FFE, SI polish, ESD, canary, MC/PDA signoff JSONs
./scripts/reproduce_all.sh --em        # 3D openEMS geometry generation, single-structure PML_8 extraction & coil coupling
./scripts/reproduce_all.sh --rtl       # Verilator RTL + OpenSTA audit + 3-corner post-PnR GLS
./scripts/reproduce_all.sh --pnr       # Full LibreLane 3.0.17 PnR flows for Flagship v3.1, Option A, and Option B
./scripts/reproduce_all.sh --layout    # GSSG & C4 pad-rings, analog_core, TT analog strips, TT & MPW top assemblies + CDL/RC-PEX/AMS
./scripts/reproduce_all.sh --si        # 12-category, 7-figure SI & JSSC datasheet suite (figs 1–7 + summary JSON)
$PYTHON_AMS sim/generate_rev64_figures.py # Regenerate Rev 6.4 overview & real KLayout GDS figures (fig1..fig6)

# Full end-to-end regeneration (multi-hour due to 3D FDTD openEMS + LibreLane PnR + 12k-UI .trannoise)
./scripts/reproduce_all.sh --all

# Automated repository & reproducibility audit (incl. isolated STAGING_FILES-only clone `--quick` smoke gate)
python3 scripts/verify_reproducibility.py

# Host bench bring-up CLI self-test (iverilog RTL + mock backends) & KiCad 8 carrier generator
python3 scripts/sigelink_bringup.py --help
python3 eval_pcb/gen_eval_kicad.py
```

### Primary Result JSON → Generator Script Mapping

Every authoritative JSON result file in the repository maps directly to a committed generator script (plus staged reference datasets `sim/results/tt2x2_process_canaries.json`, `eval_pcb/sigelink_eval_carrier/pcb_stackup_and_drc.json`, and `eval_pcb/sigelink_eval_carrier/kicad_erc_report.json`):

| Authoritative JSON / Deliverable | Generator Command |
| :--- | :--- |
| `sim/results/post_em_signoff.json` | `$PYTHON_AMS sim/verify_post_em_signoff.py` |
| `sim/results/statistical_pda_mc.json` | `$PYTHON_AMS sim/verify_post_em_signoff.py --mc-pda` |
| `sim/results/tx_ffe_dac_signoff.json` | `$PYTHON_AMS sim/verify_tx_ffe_dac_signoff.py` |
| `sim/results/rev63_si_polish.json` | `$PYTHON_AMS sim/verify_rev63_si_polish.py` |
| `sim/results/rev53_esd_div16_closure.json` | `$PYTHON_AMS sim/verify_esd_and_div16.py` |
| `sim/results/rev4_canary_fixes.json` | `$PYTHON_AMS sim/verify_rev4_canary_fixes.py` |
| `sim/results/optb_1v2_pvt.json` | `$PYTHON_AMS sim/verify_optb_1v2_pvt.py` |
| `sim/results/rev3_physical_realism.json` | `$PYTHON_AMS sim/verify_rev3_physical_realism.py` |
| `sim/results/openems_3d_em_signoff.json` | `$PYTHON_EM sim/gen_em_gds.py && $PYTHON_EM sim/run_openems_3d_em.py` |
| `sim/results/openems_coil_coupling.json` | `$PYTHON_EM sim/run_openems_crosstalk.py` |
| `sim/results/rtl_gls_pnr_signoff.json` | `$PYTHON_AMS sim/run_rtl_and_gls_signoff.py` |
| `sim/results/si_characterization_summary.json` + `docs/figures/fig_si_1..7_*.png` | `$PYTHON_AMS sim/si_char_fig1_tdr_sparam.py` ... `sim/si_char_fig7_acq_psrr_mc_fec_esd.py` + `sim/si_char_assemble.py` |
| `sim/results/tt_asbuilt_cdl_pex_ams_signoff.json` | `$PYTHON_AMS sim/verify_tt_asbuilt_cdl_and_pex.py` |
| `sim/results/optb_hardened_corners.json` | `$PYTHON_AMS sim/verify_optb_hardened_corners.py` |
| `sim/results/opta_asbuilt_ldo_and_corners.json` | `$PYTHON_AMS sim/verify_opta_asbuilt_ldo_and_corners.py` |
| `sim/results/eval_pcb_and_bringup_signoff.json` | `$PYTHON_AMS eval_pcb/gen_eval_kicad.py && $PYTHON_AMS scripts/sigelink_bringup.py --self-test` |
| `sim/results/mpw_asbuilt_cdl_pex_ams_signoff.json` | `$PYTHON_AMS sim/verify_mpw_asbuilt_cdl_and_pex.py` |
| `sim/results/doc_rtl_cdl_consistency.json` | `python3 sim/verify_doc_rtl_cdl_consistency.py --run-mutation-tests` |
| `layout/sg13g2_hsio_gssg_padring_tile.gds` (`4/4` GSSG tiles) | `bash layout/run_rev4_signoff.sh` |
| `layout/analog_core/analog_core_signoff.json` + `sg13g2_serdes_analog_core.gds` + C4 tiles | `$PYTHON_AMS layout/analog_core/build_analog_core_gds.py` |
| `layout/tt_canary_analog/tt_canary_analog_signoff.json` + Option A/B analog GDS | `KLAYOUT_PATH=$PDK_ROOT/ihp-sg13g2/libs.tech/klayout $EDA_SHELL klayout -zz -r layout/tt_canary_analog/build_tt_canary_analog_strips.py` |
| `layout/top_assemblies/tt_top_assemblies_signoff.json` + TT Option A/B top GDS/LEF/CDL | `KLAYOUT_PATH=$PDK_ROOT/ihp-sg13g2/libs.tech/klayout $EDA_SHELL klayout -zz -r layout/top_assemblies/build_tt_top_assemblies.py` |
| `layout/top_assemblies/mpw_top_signoff.json` + `sigelink_ultra_mpw_top.gds` | `$PYTHON_AMS layout/top_assemblies/build_mpw_top_assembly.py` |
| `sim/results/reproducibility_audit.json` | `python3 scripts/verify_reproducibility.py` |
| `docs/figures/fig1..6_*.png` (Rev 6.4 Overview & GDS Figures) | `$PYTHON_AMS sim/generate_rev64_figures.py` |
