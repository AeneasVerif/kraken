# SiGeLink-Ultra (IHP SG13G2 — 4-Site 2.0 × 2.0 mm IHP OpenMPW Combo Die)

Pre-silicon 4-site `2.0 × 2.0 mm` (`4.00 mm²`) BiCMOS test-chip package (`sigelink_openmpw_combo_2x2mm`), hardened 4-layer KiCad 8 evaluation carrier PCB + COB/40 GHz RF adapter mezzanine, multi-site Python-drives-RTL bring-up CLI, and archived exploratory SerDes/RF I/O reference targeting the open-source **IHP SG13G2** 130 nm SiGe:C BiCMOS PDK (IHP OpenMPW-only tapeout scope).

> **Status:** Pre-silicon design and verification package. All circuit, `<= 0.75 µm` 3D electromagnetic, digital strict-OCV (`250 ps / ±5%`) timing, physical `sg13g2_maximal` DRC / `density.drc` / `-rd no_simplify=true` LVS, real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors), and mixed-signal results reported below come from open-source EDA simulations and foundry verification decks. No silicon has been fabricated yet. **Primary Integrated IHP OpenMPW Tapeout Vehicle:** The **4-Site `2.0 × 2.0 mm` (`4.00 mm²`) IHP OpenMPW Combo Die (`sigelink_openmpw_combo_2x2mm`)** combining verbatim hardened **Site 1 Option B (`0x22C4`)**, verbatim hardened **Site 2 Option A (`0x22C2`)**, **Site 3 Unchained (`0x22C8`)** (`TM2` VCO + `100 µm` Bridged-T GSSG + `tx_slew_cap2_1v2` + `dcc_hr_1v2`), and **Site 4's 7 passive/TLP calibration coupons**, paired with the hardened KiCad 8 Eval Carrier Rev 7.1 (`255` BOM, `$177.57`, `802` pins, `0/141` single-pin nets, `25/25` DRC + `4/4` muts), Combo Die COB/RF Mezzanine Rev 2.1 (`97` BOM, `$235.14`, `278` pins, `0/63` single-pin nets, `6/6` ERC muts, `33/33` DRC + `7/7` muts), **`132/132` `azonenberg/pcb-checklist` audit (`PASS=112, NA=15, PRE_FAB=5, FAIL=0, OPEN=0, 8/8` muts)**, **`23/23` live `ngspice-47` PCB co-sim**, and multi-site bring-up CLI (`1,010` live SPI transfers across `0x22C4`/`0x22C2`/`0x22C8`). **IHP OpenMPW-only scope** (no Europractice fallback needed). **Archived Exploratory Study:** The `14.08 mm²` full-die MPW (`sigelink_ultra_mpw_top`, `0x5A3C`) and flagship schematic SPICE library are retained honestly as an archived exploratory/schematic study and are **not pursued for tapeout right now**; see [Verification Scope, Caveats & Limitations](#verification-scope-caveats--limitations) and [Phased Silicon Roadmap](#phased-silicon-roadmap).

---

## Architecture & 4-Site OpenMPW Combo Die Overview

**Primary Integrated IHP OpenMPW Tapeout Vehicle (`layout/openmpw_combo/sigelink_openmpw_combo_2x2mm.gds`):**
- **Top-Level Die (`sigelink_openmpw_combo_2x2mm`, `2000.0 × 2000.0 µm = 4.00 mm²`, `35` ports):** Exact `5×5` (`400 µm`) density-tile die framed with official `SG13_dev::sealring(w=1950u, l=1950u)`, `16` North `sg13g2_io` pads, `6` North-East Option A analog pads (`PAD_UA0..5`, `105.3–247.7 µm` TM1), `15` West isolated dual-bondwire power & star-ground pads, South TX / East RX `100 µm` Bridged-T GSSG launches (`136.3 / 125.2 µm` to tile edge; `548.7 µm` TX↔VCO, `605.8 µm` TX↔RX coil, `794.2 µm` TX↔RX pad), and a `14`-gate `combo_site_io_mux`. Passes **`0` full `sg13g2_maximal` DRC**, **`0` `density.drc` across all 9 layers**, **`0` sealring/fill overlaps across `876,029` filler polygons**, **strict pre-fill `-rd no_simplify=true` LVS MATCH (`35/35` ports, `0` rogue, `0` floating gates/bases)**, and **unified 3-site Icarus Verilog AMS smoke (`0` MISO contention)** (`layout/openmpw_combo/openmpw_combo_signoff.json`).
- **Site 1 — Option B Single-Rail `4×2` Canary (`tt_um_sigelink_digital_4x2_top`, `854.40 × 313.74 µm`, SPI ID `0x22C4`, placed verbatim @ `(245, 1295)`):** Stock `1.20 V ± 5%` single-rail (`0 VAPWR`, `0 ua[]`, `0 TopMetal2`, `0 ThickGateOx`) tile with **4-stage CML `/16` + 3-stage CMOS `/8` = `/128` divider**, passing **`6/6` true slow-hot `SS 125 °C / 1.14 V` (`mos_ss + hbt_wcs + Rpex×1.58 / Cpex×1.10`) exact `/128.0`**, **`FF -40 °C / 1.26 V + +25% Q` @ `0.5 ps` `max V_CE = 1.298 V < 1.35 V`**, **strict `250 ps / ±5%` OCV OpenSTA (`SS 256.33 MHz`, `0` violations)**, **`0` `sg13g2_maximal` DRC**, and **`-rd no_simplify=true` Flat LVS MATCH**.
- **Site 2 — Option A Analog `2×2` Canary (`tt_um_sigelink_analog_2x2_top`, `419.52 × 313.74 µm`, SPI ID `0x22C2`, placed verbatim @ `(1445, 1455)` R180):** Derated **`VAPWR <= 3.30 V`** LDO-regulated (`2.40 V` CML) + `1.20 V` digital tile with **`0` `npn13G2v` catchers**, cascoded bandgap `Q_bg_2`, `PAD_UA0..5` wired `105.3–247.7 µm` on TM1, **`12/12` as-built LDO Middlebrook `PM >= 83.5°`**, **`18–22 µs` `2 nH` trap bondwire load step (`-1.38%/+0.49%`)**, **direct PSRR `38.3 dB @ 10 kHz`**, **`N=50` real-bandgap global-MOS MC `2.409 V ± 84.7 mV`**, **`SS 125 °C / 3.15 V + ×1.58 R` PASS**, **`FF -40 °C / 3.30 V + +25% Q` @ `0.5 ps` `max V_CE = 1.301 V` (`Δf = 0.078%`)**, **strict `250 ps / ±5%` OCV OpenSTA (`SS 250.78 MHz`, `0` violations)**, **`0` `sg13g2_maximal` DRC**, and **`-rd no_simplify=true` Flat LVS MATCH**.
- **Site 3 — Unchained Performance (`tt_um_sigelink_unchained_dig` + `combo_site3_unchained_analog`, SPI ID `0x22C8`):** Native `1.20 V` (`0 ThickGateOx`, isolated `VDD_S3` + `VCC_S3`) high-speed site (`422.4 × 325.08 µm` dig + `493.29 × 322.54 µm` analog, `80` ports, `796` devices, `0.0 µm²` VCO halo intrusion) integrating **`SG13_dev::inductor3` `TM2` VCO**, **4-stage CML `/16`**, **`tx_slew_cap2_1v2`**, **`dcc_hr_1v2`**, and **external `32 Gb/s` South TX / East RX `100 µm` Bridged-T GSSG launches**. Digital closes **strict `250 ps / ±5%` OCV `SS +0.465 ns / 282.9 MHz`** (`0` violations, `3/3` full-`INTERCONNECT` SDF GLS **`9/9` PASS**). Physical passes **`0` `sg13g2_maximal` DRC** & **`-rd no_simplify=true` Flat LVS MATCH** (`combo_site3_signoff.json`). Real BiCMOS RC-PEX (`0` Magic err, `684 R / 1,108 C = 11.58 pF`, `site3_unchained_signoff.json`) verifies: **`TT` `13.77–17.26 GHz`**, **`397.1 mVppd`** external `32 Gb/s` TX, **`3.98×`** `tx_slew_cap2_1v2` rise-time slowdown (`31.34–124.67 ps`), **`10.1×`** `dcc_hr_1v2` DCD reduction (`3.237 → 0.320 ps`), **`SS 125 °C / 1.14 V / ×1.58 R` `13.07–16.58 GHz`** (exact `/128.0`), **`FF -40 °C / 1.26 V / +25% Q` @ `0.5 ps` `max V_CE = 1.325 V < 1.35 V`** (`Δ 0.24–0.36%`), and `0.373 µA` off leakage.
- **Site 4 — 7 Passive & TLP Calibration Coupons (`combo_site4_coupons`, `site4_coupons_signoff.json`):** `cal_gsg_open`, `cal_gsg_short`, `cal_gsg_thru`, `cal_tm1_ind_clean`, `cal_tm1_ind_ovtm2`, `cal_tm2_ind_vco` (`PAD_CAL_VCO_A/B`), and `cal_esd_tlp_pad` (`PAD_TLP_PAD/VDD`), placed `674.2–1112.6 µm` from the Site 3 VCO. All `7/7` coupons and combined top pass **`0` `sg13g2_maximal` DRC** and **strict `-rd no_simplify=true` LVS MATCH**.
- **Companion KiCad 8 Eval Carrier (Rev 7.1) + Combo Mezzanine (Rev 2.1), `132/132` Checklist & Multi-Site CLI:**
  - **Eval Carrier Rev 7.1 (`eval_pcb/sigelink_eval_carrier/`):** `120 × 90 × 1.6 mm` 4-layer Rogers RO4350B (`254 µm`) + Isola 370HR ENIG (`255` BOM items, `$177.57`, `802` pins, **`0/141` single-pin nets**, `13` explicit NC, `0` pin-type conflicts, `5` hierarchical sub-sheets all `<= 88 KiB`, `4/4` ERC mutations). Includes protected inlet (`J8/J10 -> JP7 -> F1 1.1 A PTC -> Q2 AO3401A 10 ms soft-start -> D5 SMBJ5.0A`), ceramic-stable `U22 LDL1117S33R`, hardware-bounded `VDPWR <= 1.317 V` (`10.8k/2.37k`) & `VAPWR <= 3.297 V` (`29.4k/3.57k`) with `PGFB` dividers (`0.963 / 2.661 V`) & `4.70 kΩ` POR pull-downs (`0.195 V`), upstream-`VBUS` `INA228` (`0x40/0x41`), `U25` (`SN74LVC1G125`) tri-state MISO isolator + `7×` `CS_N` PUs, `U26` (`SN74LVC1G17`) `SMA1` `REF_CLK` Schmitt conditioning, `J3` `Samtec TST-120-01-G-D` right-handed `40/40` dock (`det = +6.45 > 0`, mates `J20` 1:1 via `IDSD-20-D-04.00-G` cable), `J4` 12-pin Pmod + `JP9`, off-board coaxial `ZFBT-4R2GW+` via `J17/J18` SMAs + `D2 SMF3.3A` + passive Kelvin `SMA_KELVIN_UA5`, `C79 = 100 nF` AC-coupled `SMA2`, `REF6225` (`58 mΩ` ESR) + matched `U23/R72/C38` `AINN`, `U14 TMP117` (`0x48`, `0.90 mm` to `J3` shroud, EP float) + `U18 MAX31865` Pt1000 RTD, and `100% F.Cu` 0-via `90 Ω` USB-C diff pair (`6.7/6.7 mm`, `ΔL = 0.00 mm`). Full textbook `sigelink_eval_carrier.kicad_pcb` (`655,275 B`, regenerated via `--pcb`) passes **`25/25` geometric CCW DRC + `4/4` DRC mutations** (`1,952` segs, `708` vias, `6` `In2.Cu` zones, `14` L2 voids, `6` asym fiducials, `0` opens/shorts/silk/non-thermal VIP, `max decap = 8.27 mm`).
  - **Combo Die COB/RF Mezzanine Rev 2.1 (`eval_pcb/sigelink_combo_adapter/`):** `75 × 65 × 1.6 mm` 4-layer RO4350B/Isola 370HR ENEPIG adapter (`97` BOM items, `$235.14`, `278` pins, **`0/63` single-pin nets**, `10` `PWR_FLAG`s, `3` sub-sheets all `<= 77 KiB`, **`6/6` ERC mutations**) docking 1:1 to Carrier `J3` via `J20` `TST-120-01-G-D` (`40/40` parity, `det = +6.45 > 0`), adding hardware-bounded Site 3 `1.20 V` `VCC_S3` `LT3045` (`<= 1.317 V`, `PGFB = 0.963 V`), `U24` (`SN74LVC1G08`) hardware kill gate + `R21 = 4.70 kΩ` POR PD, `U21` `INA228` (`0x44`, upstream `VBUS`), `PCB-SIM-2` 4-decade MLCC + `1.0 Ω / 100 nF` damping snubber banks (`C31..C42`, `R31..R33`) on `PAD_VDPWR_S1`, `PAD_VAPWR_S2`, `PAD_VCC_S3`, `4×` `40 GHz` `2.92 mm` K-connectors + `20 mm` Thru coupon, and `24.74 mm >= 12 mm` Site 4 probe keepout. Full textbook `sigelink_combo_adapter.kicad_pcb` (`129,752 B`, regenerated via `--pcb`) passes **`33/33` geometric CCW DRC + `7/7` DRC mutations** (`97/97` BOM + `6` asym fiducials, `63/63` nets, `366` segs, `220` vias, `10` L2 antipads, `21` RF mask strips, `0` opens/shorts/silk, `|ΔL| = 0.000 mm` TX/RX).
  - **Board-Level `PCB-SIM-1..4` & `132/132` `azonenberg/pcb-checklist` Signoff:** Live `ngspice-47` (`23/23` PASS, `eval_pcb_sim_power_pdn.json`: bounded `LT3045` + `PGFB` startup, inlet `F1+Q2+D5` surge/reverse/soft-start, `1.44 µs` Carrier / `1.19 µs` Site 3 kill, `U25` MISO isolator, `U26` `SMA1` Schmitt, `338.5 MHz` `LTC6268+LMH6702+C79` AFE, `REF6225` `58 mΩ` ESR + `U23` `0.0 dB` peaking, `<= 0.40 dB` direct `SMA_KELVIN_UA5` PSRR, `SMF3.3A` + `8.5×` snubber, board `|Z_PDN| <= 0.302 Ω` to `200 MHz`), 3D `openEMS PML_8` `2–40 GHz` launches (`12/12` PASS, `eval_pcb_openems_launch.json`), and **`132/132` verbatim `azonenberg/pcb-checklist`** (`PASS=112, NA=15, PRE_FAB=5, FAIL=0, OPEN=0, 8/8` mutations caught; `sim/results/azonenberg_pcb_checklist_signoff.json`, `docs/pcb_checklist_audit.md`).
  - **Multi-Site Host Bring-Up CLI (`scripts/sigelink_bringup.py`):** FT232H, Linux `spidev`, mock, and **true Python-drives-RTL `IverilogPipeTransport` co-simulation** (`set-site3`, `combo-ab-compare`, **`1,010` live SPI transfers**: `289` OptB `0x22C4` + `417` OptA `0x22C2` + `304` Site 3 `0x22C8`, all PASS, hard `<= 10 MHz` SPI cap; `sim/results/eval_pcb_and_bringup_signoff.json`).

> **Figure (reproducible via `./scripts/reproduce_all.sh --pcb` → `docs/figures/fig8_eval_pcb_em_pdn_layout.png`):** *Combo Mezzanine Rev 2.1 3D openEMS RF Launches (`12/12`), `ngspice-47` PDN/Safety/AFE (`23/23`), and Exact KiCad 8 CCW 4L Copper Layout (`33/33` DRC + `7/7` muts).*
>
> **Figure (reproducible via `./scripts/reproduce_all.sh --pcb` → `docs/figures/fig9_eval_carrier_pcb_layout.png`):** *Eval Carrier Rev 7.1 Exact KiCad 8 CCW 4L Layout (`120 × 90 mm`, `255` BOM, `6` `In2.Cu` zones, `14` L2 voids, `0`-via `90 Ω` USB pair, `25/25` DRC + `4/4` muts).*

**Archived Exploratory Study (Not Pursued for Tapeout Right Now):**
- **Compact Full-Die MPW (`sigelink_ultra_mpw_top`, `3200.0 × 4400.0 µm = 14.08 mm²`, SPI ID `0x5A3C`) & Flagship Schematic SPICE Library:** Combines Flagship `v3.1` 128b/64b PCS + 24-bit MASH 1-1-1 PLL (`10/10` Verilator RTL PASS), `sg13g2_serdes_analog_core` (`5.792 mm²`), passive bridged-T GSSG/C4 RF pads, and 6 RF/TLP test structures. Retained honestly as an archived exploratory/schematic study only; uncompacted MPW RC-PEX and schematic-only blocks are not pursued for tapeout right now.

> **Figure (reproducible via `./scripts/reproduce_all.sh --combo` → `docs/figures/fig7_openmpw_combo_2x2mm.png`):** *SiGeLink-Ultra 4-Site `2.0 × 2.0 mm` IHP OpenMPW Combo Die Floorplan & Site 3 Real RC-PEX.*
>
> **Figure (reproducible via `./scripts/reproduce_all.sh --figures-fast` → `docs/figures/fig2_tapeout_risk_dashboard.png`):** *SiGeLink-Ultra 4-Site OpenMPW Combo Die & `132/132` PCB Checklist Verification Scorecard (`32` primary JSONs).*

---

## Repository Directory Layout

```text
.
├── README.md                          # Project overview, verified metrics, caveats, and reproduction guide
├── docs/
│   ├── sigelink_ultra_signoff_report.md            # Complete pre-silicon signoff, 4-Site Combo Die & closure matrix
│   ├── sigelink_ultra_si_characterization_report.md # 12-category, 7-figure SI & datasheet characterization (archived study)
│   ├── tt_2x2_eval_board_design.md                 # 4-Site Combo Die & Canary bench bring-up handbook + PCB/BOM design
│   ├── pcb_checklist_audit.md                      # 132/132 azonenberg/pcb-checklist audit across Carrier Rev 7.1 & Combo Rev 2.1
│   ├── open_pdk_serdes_catalog.md                  # Open-PDK SerDes survey and process comparison
│   └── figures/fig1..9_*.png, fig_si_1..7_*.png    # Regenerable PNGs (excluded from <=100 KiB text repo; built via --figures/--pcb/--si)
├── scripts/
│   ├── reproduce_all.sh               # Portable end-to-end reproduction driver (--quick/--combo/--pcb/--spice/--em/--rtl/--pnr/--layout/--si/--all)
│   ├── verify_reproducibility.py      # Automated syntax, 32-JSON integrity, portability, size, & isolated STAGING_FILES clone smoke audit
│   └── sigelink_bringup.py            # Multi-site host SPI bring-up CLI (set-site3, combo-ab-compare, 1,010 live RTL pipe xfers)
├── eval_pcb/
│   ├── pcb_dock_spec.py, eval_carrier_bom_spec.py, gen_eval_kicad.py, gen_eval_pcb_layout.py, eval_carrier_pcb_drc.py, gen_eval_bringup_signoff.py
│   ├── gen_combo_adapter_kicad.py, gen_combo_pcb_layout.py, combo_pcb_drc.py, azonenberg_pcb_parser.py, verify_azonenberg_checklist.py
│   ├── sim/                           # verify_pcb_power_afe_pdn.py + pcb_checklist_spice.py (23/23 ngspice), run_openems_pcb_launch.py (12/12), fig8 & fig9
│   ├── sigelink_eval_carrier/         # Rev 7.1 KiCad 8 carrier (5 sub-sheets, 255 BOM, 802 pins, 0/141 1-pin, 25/25 DRC + 4/4 muts)
│   └── sigelink_combo_adapter/        # Rev 2.1 KiCad 8 Combo COB/40G mezzanine (3 sub-sheets, 97 BOM, 278 pins, 0/63 1-pin, 6/6 ERC + 33/33 DRC)
├── spice/
│   ├── canonical_params.json          # Single-source-of-truth device geometry & bias manifest
│   ├── sg13g2_serdes_v5_ultra.sp      # Flagship analog/RF transistor-level SPICE library (archived exploratory study)
│   ├── tt_2x2_canary_analog.sp        # Option A & Option B canary analog SPICE library
│   └── diff_channels.sp               # VSR/SR/LR differential channel models
├── rtl/
│   ├── tt_um_sigelink_2x2_canary.v    # Site 1 Option B 4x2 canary digital core (SPI ID 0x22C4)
│   ├── tt_um_sigelink_canary_2x2_compact.v # Site 2 Option A 2x2 canary digital core (SPI ID 0x22C2)
│   ├── tt_um_sigelink_unchained_dig.v # Site 3 Unchained Performance digital core (SPI ID 0x22C8, CSR 0x02[15:12])
│   ├── sg13g2_serdes_digital_v3_1.v, sg13g2_fracn_mash_pll.v, sg13g2_prbs128_gf2.v # Archived Flagship MPW RTL (0x5A3C)
│   └── tb_{optA_compact,optB_canary,site3_unchained,v3_1}_signoff.sv # SystemVerilog signoff testbenches
├── pnr/
│   ├── tt_2x2_canary_dig/, tt_2x2_compact_dig/, combo_site3_dig/ # LibreLane strict-OCV configs, SDCs & pin orders (Sites 1, 2, 3)
│   ├── dig_v3_1_signoff/              # Archived Flagship v3.1 LibreLane config & SDC
│   └── tt_templates/                  # Official Tiny Tapeout IHP DEF templates & pin precheck scripts
├── layout/
│   ├── openmpw_combo/                 # 4-Site 2.0x2.0 mm OpenMPW Combo Die (Site 3 analog, Site 4 coupons, combo assembler, signoff JSONs/CDLs)
│   ├── build_rev4_padring_suite.py, run_rev4_signoff.sh # 100 um GSSG pure-passive bridged-T pad-ring builder & signoff
│   ├── analog_core/                   # Archived compact analog_core + C4 flip-chip pad-ring builders & analog_core_signoff.json
│   ├── tt_canary_analog/              # Site 1 OptB & Site 2 OptA TM2-free analog strip builders & tt_canary_analog_signoff.json
│   └── top_assemblies/                # Site 1/2 top assemblies & archived MPW top assembly + signoff JSONs
└── sim/
    ├── char_devices.py                # Fast foundry npn13G2 / LV-NMOS / rppd / ESD characterization
    ├── sg13g2_bicmos_pex.py           # Portable real SG13G2 BiCMOS RC PEX engine (KLayout + Magic + openEMS, 0 Magic err)
    ├── verify_site3_unchained_rcpex.py # Site 3 (0x22C8) digital OCV/GLS + full real BiCMOS RC-PEX corner/slew/DCC/SOA verifier
    ├── generate_combo_figure.py, generate_rev64_figures.py # Figure 7 (4-Site Combo) & Figures 1-6 generators from live JSONs & KLayout GDS
    ├── gen_em_gds.py, run_openems_3d_em.py, run_openems_crosstalk.py # 3D FDTD openEMS suite
    ├── verify_*.py                    # PVT, TX FFE, SI polish, ESD/div16, MC/PDA, canary, as-built CDL/RC-PEX/AMS, consistency
    ├── run_rtl_and_gls_signoff.py     # Verilator RTL + LibreLane OpenSTA audit + 3-corner post-PnR GLS
    ├── si_char_*.py                   # 7-figure SI & JSSC datasheet characterization suite (archived study)
    └── results/                       # Primary signoff JSONs (incl. site3_unchained_signoff.json) + reproducibility_audit.json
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

### 3. Digital RTL, Strict-OCV (`250 ps / ±5%`) LibreLane PnR, OpenSTA & SDF GLS (`sim/results/rtl_gls_pnr_signoff.json`, `site3_unchained_signoff.json`)

| Macro | Die (`µm`) / Stdcells / Util | `1.20 V` Strict-OCV Fmax `SS / TT / FF` (`MHz`) | Timing / Removal / DRC / LVS / Ant (`250 ps / ±5% OCV`, `TIMING_VIOLATION_CORNERS=["*"]`) | Worst IR (`mV`) | Verilator RTL & 3-Corner Post-PnR GLS |
| :--- | :---: | :---: | :--- | :---: | :--- |
| **Site 1 Option B** `tt_um_sigelink_2x2_canary` (`0x22C4`) | `393.6 × 313.74` / **`5,588`** / `84.3%` | **`256.33 / 395.62 / 575.06`** | `0` vio; SS setup **`+0.099 ns`**, FF hold **`+0.045 ns`**, rem **`>= +0.115 ns`**; `0` DRC/LVS/Ant/TM2, `0 nm` pin drift | **`1.82`** VPWR / `1.70` VGND | **`8/8` (`T1..T8` atomic `ber_latch`)** RTL + **`8/8`** × 3 corners Icarus 13.0 full `IOPATH` + `11,812` `INTERCONNECT` SDF |
| **Site 2 Option A** `tt_um_sigelink_canary_2x2_compact` (`0x22C2`) | `220.8 × 313.74` / **`4,012`** / `93.3%` | **`250.78 / 384.00 / 553.06`** | `0` vio; SS setup **`+0.012 ns`**, FF hold **`+0.026 ns`**, rem **`>= +0.045 ns`**; `0` DRC/LVS/Ant/TM2, `0 nm` pin drift | **`1.39`** VPWR / `7.70` VGND | `7/7` RTL + `7/7` × 3 corners Icarus 13.0 full `IOPATH` + `8,063` `INTERCONNECT` SDF |
| **Site 3 Unchained** `tt_um_sigelink_unchained_dig` (`0x22C8`) | `422.4 × 325.08` / **`5,893`** / `82.2%` | **`282.88 / 437.02 / 622.71`** | `0` vio; SS setup **`+0.465 ns`**, FF hold **`+0.011 ns`**, rem **`>= +0.029 ns`**; `0` Magic/KL DRC, `0` LVS/XOR/Ant | **`4.24`** VPWR / `1.39` VGND | **`9/9` (`T1..T9`, `0` `-Wall` warn)** RTL + **`9/9`** × 3 corners Icarus 13.0 full `IOPATH` + `12,266` `INTERCONNECT` SDF |
| *Archived Exploratory* Flagship `sg13g2_serdes_digital_v3_1` (`0x5A3C`) | `1440.0 × 997.92` / `40,990` *(archived)* | *(archived MPW study — not pursued for tapeout)* | Verilator RTL `10/10` PASS (`±200 ppm` async 128b PCS + MASH); full-die MPW PnR not pursued right now | — | `10/10` Verilator RTL (`+200 / -200 ppm`) PASS |

### 4. Physical GDSII, Strict LVS, Real Extracted BiCMOS RC-PEX & Mixed-Signal AMS

Active devices are reported separately from `ptap1` substrate-tie tiles. Real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors) extracts full Magic RC interconnect parasitics with blackboxed HBTs/MIMs and openEMS spiral stitching directly from the signoff GDSIIs.

| GDSII Assembly (`layout/`) | Outline (`µm`) / Area | Device Census *(Active vs `ptap1`)* | DRC / Ant / Den | Strict LVS (`allow_unmatched_ports=false`) | Live As-Built CDL / Real BiCMOS RC-PEX / AMS |
| :--- | :---: | :--- | :---: | :--- | :--- |
| **`openmpw_combo/sigelink_openmpw_combo_2x2mm.gds`** *(Primary 4-Site Tapeout)* | **`2000.0 × 2000.0`** (`4.00 mm²`) | `35` ports (`0` rogue), `68` unique subckts, `2,681` leaf MOS + `366` leaf BJT defs, `14`-gate IO mux, **`876,029` fill shapes (`0` overlaps)**, `SG13_dev::sealring` | **`0` maximal / `0` Ant / `0` Den** *(9 layers)* | Pre-fill `-rd no_simplify=true` Deep Match (`35/35` ports, `0` floating) | **Unified 3-Site Icarus AMS Smoke PASS** (`0x22C4` + `0x22C2` + `0x22C8`, `0` MISO contention, `PAD_SAFE_KILL_N` verified) · **IHP OpenMPW GO** |
| **`openmpw_combo/combo_site3_unchained_analog.gds`** *(Site 3 `0x22C8`)* | **`493.29 × 322.54`** (`0.15911 mm²`) | `796` devices, `80` ports, `TM2` `inductor3`, `0` TGO, `33` MIM (`4,689.77 µm²`), **`0.0 µm²` halo intrusion** | **`0` maximal / `0` Ant** | Flat `-rd no_simplify=true` Match (`80` ports, `0` floating) | **Real RC-PEX (`684 R / 1,108 C = 11.58 pF`, `0` Magic err):** `TT` `13.77–17.26 GHz`, `397.1 mVppd` ext `32G` TX, **`3.98×`** slew (`31.3–124.7 ps`), **`10.1×`** DCC (`3.237→0.320 ps`), `SS125 ×1.58R` `13.07–16.58 GHz`, `FF -40°C +25%Q 0.5ps` **`V_CE = 1.325 V`**, off `0.373 µA` |
| **`openmpw_combo/combo_site4_coupons.gds`** *(Site 4 — 7 Coupons)* | `7` coupons (`>= 674.2 µm` to VCO) | `cal_gsg_{open,short,thru}`, `cal_tm1_ind_{clean,ovtm2}`, `cal_tm2_ind_vco`, `cal_esd_tlp_pad` | **`0` maximal / `0` Ant** (`7/7` + top) | Strict `-rd no_simplify=true` Deep Match (`cal_tm2_ind_vco`, `cal_esd_tlp_pad`, top) | All `7/7` passive/TLP calibration coupons pass DRC & LVS (`site4_coupons_signoff.json`) |
| `tt_um_sigelink_digital_4x2_top.gds` *(Site 1 OptB `0x22C4` verbatim)* | `854.40 × 313.74` (`0.26806 mm²`) | `61,238` active/passive (`61,046` MOS, `50` BJT) + `595` `ptap1`; `45` ports (`0` rogue, `0 VAPWR`, `0 ua[]`, `0 TM2`, `0 TGO`), `3,154.97 µm²` MIM (`1.81%`) | **`0` maximal / `0` Ant** | Flat `-rd no_simplify=true` Match (`precheck_pin_check` PASS) | Real RC-PEX (`675 R / 886 C = 7.87 pF`): `12.94–16.72 GHz` clean / `13.89–17.61 GHz` ovtm2; `6/6` `SS125 ×1.58R` `/128.0`; `FF +25%Q 0.5ps` `V_CE = 1.298 V`; `289` live CLI xfers |
| `tt_um_sigelink_analog_2x2_top.gds` *(Site 2 OptA `0x22C2` verbatim)* | `419.52 × 313.74` (`0.13162 mm²`) | `36,284` active/passive (`35,694` MOS, `254` BJT, `0` `npn13G2v`) + `539` `ptap1`; `54` ports (`0` rogue, `8 ua[]`, `<=3.30 V` `VAPWR`, `0 TM2`), `13,404.58 µm²` MIM (`7.67%`) | **`0` maximal / `0` Ant** | Flat `-rd no_simplify=true` Match (`precheck_pin_check` PASS) | `12/12` LDO `PM >= 83.5°`, `2 nH` step `-1.38%/+0.49%`, PSRR `38.3 dB`, `N=50` MC `2.409 ± 0.085 V`; real RC-PEX `13.98–16.74 / 15.21–17.94 GHz`; `FF +25%Q 0.5ps` `V_CE = 1.301 V`; `417` live CLI xfers |
| `sg13g2_hsio_{gssg,c4}_padring_tile.gds` | `1552 × 326` / `1552 × 331` | Pure passive bridged-T (`100 µm` GSSG / `130 µm` C4, `0` HBT, `0.0 µm` IND crossing) | `0 / 0 / 0` | Deep Match (`4/4` cells each) | Synced to `0.75 µm` `openems_3d_em_signoff.json` (`S11 = -22.77 dB @ 16G`, C4 ERL `15.38 dB`) |
| `sigelink_ultra_mpw_top.gds` & `analog_core.gds` *(Archived Study)* | `3200 × 4400` (`14.08 mm²`) / `5.792 mm²` | `28` ports (`0` rogue), `1,920` active + `798` `ptap1`, `3,405,049` fill shapes (`0` overlaps) | `0 / 0 / 0` *(filled)* | Deep Match `87,983/87,983` *(pre-fill excl. sealring)* | Archived exploratory study (uncompacted MPW RC-PEX baseline `R_term_eff = 56.29 Ω`, VCO `9.00–10.09 GHz`, `32G` eye `0.0 mV`; not pursued for tapeout right now) |

---

## Verification Scope, Caveats & Limitations

1. **IHP OpenMPW-Only Scope & Tiny Tapeout Platform Reality (`M2 P0-13` / `P1-13`):** Official `tt-support-tools` raises `NotImplementedError` for `VAPWR` on `ihp-sg13g2`, `ttihp26b` closed on `2026-09-21`, and `ttihp27a` is CMOS-only `ihp-sg13cmos5l` (no HBTs or MIM capacitors). Packaging Sites 1–4 together on the **`4.00 mm²` IHP OpenMPW Combo Die (`sigelink_openmpw_combo_2x2mm`)** resolves all TT shuttle constraints directly on IHP OpenMPW (no Europractice fallback needed) while preserving Site 1 Option B (`0x22C4`) and Site 2 Option A (`0x22C2`) verbatim.
2. **ESD Model Limitations:** Foundry small-signal ESD models (`diodevdd_2kv`, `diodevss_2kv`, `nmoscl_4`) are not TLP-calibrated for high-current snapback or thermal second breakdown. Treat custom RF pads on first silicon as `≥ 500 V` HBM ESD-sensitive devices until on-die TLP data from **Site 4's `cal_esd_tlp_pad`** (`PAD_TLP_PAD/VDD`) is measured; low-speed digital/SPI pins use standard foundry `sg13g2_io` pads.
3. **Filled DRC/Density vs Pre-Fill Strict LVS:** Main `sg13g2_maximal` DRC (`0`), Antenna (`0`), `density.drc` (`0` across all 9 layers), and geometric Fill/Sealring isolation (`0` overlaps across `876,029` fill polygons on `sigelink_openmpw_combo_2x2mm.gds`, and `3,405,049` on archived `mpw_top`) ran on the **final filled** GDS. Strict `-rd no_simplify=true` LVS (`allow_unmatched_ports=false`) ran on the **pre-fill** GDS (`*_unfilled.gds`) with the isolated mechanical `sealring` excluded to work around IHP PDK `cap_derivations.lvs:45` (`ptap.extents` missing `.not(edgeseal_drw)`).
4. **Gate-Level Simulation (GLS) Scope:** Icarus Verilog `13.0` annotates full `IOPATH` + `INTERCONNECT` SDF delays across 3 corners on Site 1 Option B (`8/8` `T1..T8`, `11,812` interconnects), Site 2 Option A (`7/7`, `8,063` interconnects), and Site 3 Unchained (`9/9` `T1..T9`, `12,266` interconnects), while treating `$setuphold`/`$recrem` checks as no-ops. Formal setup, hold, recovery, removal, slew, cap, and fanout signoff under strict `250 ps / ±5%` OCV across all 3 corners is established by OpenSTA post-RCX (`0` violations with `TIMING_VIOLATION_CORNERS: ["*"]`).
5. **Real BiCMOS RC-PEX & `<= 0.75 µm` 3D EM Status:** Sites 1 (`12.94–16.72 / 13.89–17.61 GHz`), 2 (`13.98–16.74 / 15.21–17.94 GHz`), and 3 (`13.77–17.26 GHz` TT, `13.07–16.58 GHz` `SS 125 °C ×1.58 R`, `397.1 mVppd` `32G` ext TX, `3.98×` slew, `10.1×` DCC, `FF -40 °C +25% Q @ 0.5 ps` `V_CE = 1.325 V`) all close full real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors). All 5 `openEMS` 3D EM structures run at `<= 0.75 µm` mesh (`|ΔL| <= 0.34%`, `|ΔQ| <= 2.86%`). The uncompacted archived MPW `analog_core` real RC-PEX baseline (`R_term_eff = 56.29 Ω`, VCO `9.00–10.09 GHz`, `32G` eye `0.0 mV`) remains outside active tapeout scope.

---

## Phased Silicon Roadmap

- **Primary Tapeout Vehicle — 4-Site `2.0 × 2.0 mm` (`4.00 mm²`) IHP OpenMPW Combo Die (GO):** Submit `sigelink_openmpw_combo_2x2mm.gds` to **IHP OpenMPW** (IHP OpenMPW-only scope; no Europractice fallback needed) integrating verbatim Site 1 Option B (`0x22C4`), verbatim Site 2 Option A (`0x22C2`), Site 3 Unchained (`0x22C8` with `TM2` VCO, `100 µm` Bridged-T GSSG `32G` TX/RX, `tx_slew_cap2_1v2`, `dcc_hr_1v2`), and Site 4's 7 passive/TLP calibration coupons. Bring up on the hardened KiCad 8 eval carrier (`eval_pcb/sigelink_eval_carrier/`) + Combo Die COB/40 GHz RF mezzanine (`eval_pcb/sigelink_combo_adapter/`) using `scripts/sigelink_bringup.py` (`set-site3`, `combo-ab-compare`, `1,010` live RTL co-sim SPI transfers, `<= 10 MHz` SPI cap).
- **Archived Exploratory Study — Compact Full-Die MPW (`14.08 mm²`, Not Pursued for Tapeout Right Now):** The full-die MPW (`sigelink_ultra_mpw_top`, `0x5A3C`) and flagship schematic SPICE suite remain archived honestly as an exploratory/schematic reference; any future full-PHY tapeout would follow Combo Die silicon correlation.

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
# Fast portability, consistency, 132-item PCB checklist, device SPICE, and syntax smoke check (~10 s)
./scripts/reproduce_all.sh --quick

# Fast (<10 s) JSON-only PNG figure regeneration on a text-only git clone (fig1, fig2, fig6; skips unbuilt fig8/fig9 gracefully)
./scripts/reproduce_all.sh --figures-fast

# Individual verification domains (run selectively or sequentially)
./scripts/reproduce_all.sh --combo        # 4-Site 2.0x2.0 mm OpenMPW Combo Die: Site 3 PnR/analog/RC-PEX, Site 4 coupons, combo top, adapter ERC & fig7
./scripts/reproduce_all.sh --pcb          # KiCad 8 Carrier + Combo schematics & full .kicad_pcb layouts, 23/23 ngspice, 12/12 openEMS, 1,010 SPI xfers, 132/132 checklist, fig8 & fig9
./scripts/reproduce_all.sh --figures      # Regenerate fig1..fig9 + 3x3 Combo Die layer audit PNGs (skips GDS/.kicad_pcb panels if not built yet)
./scripts/reproduce_all.sh --spice        # All ngspice-47 analog/RF, TX FFE, SI polish, ESD, canary, MC/PDA signoff JSONs
./scripts/reproduce_all.sh --em           # 3D openEMS geometry generation, single-structure PML_8 extraction & coil coupling
./scripts/reproduce_all.sh --rtl          # Verilator RTL + OpenSTA audit + 3-corner post-PnR GLS
./scripts/reproduce_all.sh --pnr          # Full LibreLane 3.0.17 PnR flows for Flagship v3.1, Option A, Option B, and Site 3
./scripts/reproduce_all.sh --layout       # GSSG & C4 pad-rings, analog_core, TT strips/tops, MPW top + CDL/RC-PEX/AMS + Option A/B hardened corners
./scripts/reproduce_all.sh --si           # 12-category, 7-figure SI & JSSC datasheet suite (fig_si_1..7 + summary JSON)

# Full end-to-end regeneration (regenerates 100% of excluded GDS, >100 KiB CDL, >100 KiB .kicad_pcb & 17 PNG binaries)
./scripts/reproduce_all.sh --all

# Automated repository & reproducibility audit (9/9 PASS incl. isolated STAGING_FILES-only clone `--quick` smoke gate)
python3 scripts/verify_reproducibility.py

# Standalone PCB CAD, 132-item checklist & multi-site bring-up signoff commands
python3 eval_pcb/gen_eval_kicad.py
python3 eval_pcb/gen_eval_pcb_layout.py
python3 eval_pcb/gen_combo_adapter_kicad.py eval_pcb/sigelink_combo_adapter
python3 eval_pcb/gen_combo_pcb_layout.py
python3 eval_pcb/gen_eval_bringup_signoff.py
python3 eval_pcb/verify_azonenberg_checklist.py --run-mutation-tests
```

### Regenerating Excluded Binary & >100 KiB Artifacts (GDS, Top CDL, Full `.kicad_pcb` & PNG Figures)

Because the git repository enforces a strict `<= 100 KiB` text-only policy (excluding `.gds`, `> 100 KiB` flattened top `.cdl`, full textbook `> 100 KiB` `.kicad_pcb` layouts, and `.png` images), **100% of excluded artifacts can be deterministically regenerated** from a clean text-only checkout in exact dependency order:

| Excluded Artifact Class | Exact Files Regenerated | Prerequisite Stage(s) | Exact Command |
| :--- | :--- | :--- | :--- |
| **JSON-backed Overview PNGs (3; +fig8/fig9 if `.kicad_pcb` present)** | `docs/figures/fig1_multistandard_eyes.png`, `fig2_tapeout_risk_dashboard.png`, `fig6_eval_board_architecture.png` (`fig8`/`fig9` skipped cleanly via `--skip-if-missing` until `--pcb` builds `.kicad_pcb`) | None (uses committed JSONs; `< 10 s`) | `./scripts/reproduce_all.sh --figures-fast` |
| **Full Textbook KiCad 8 `.kicad_pcb` Layouts (2) + PCB PNGs (`fig8`, `fig9`)** | `eval_pcb/sigelink_eval_carrier/sigelink_eval_carrier.kicad_pcb` (`655,275 B`, SHA-256 in `carrier_pcb_drc_report.json`), `eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter.kicad_pcb` (`129,752 B`, SHA-256 in `combo_pcb_drc_report.json`), `docs/figures/fig8_eval_pcb_em_pdn_layout.png`, `docs/figures/fig9_eval_carrier_pcb_layout.png`, plus `23/23` `ngspice-47`, `12/12` `openEMS`, `1,010` CLI SPI xfers & `132/132` `azonenberg/pcb-checklist` | None (`ngspice-47` + `openEMS` + `iverilog`) | `./scripts/reproduce_all.sh --pcb` |
| **Datasheet SI Characterization PNGs (7)** | `docs/figures/fig_si_1_tdr_sparam_erl.png` … `fig_si_7_acq_psrr_mc_fec_esd.png` | None (`ngspice-47` + committed EM Touchstone/RLCK) | `./scripts/reproduce_all.sh --si` |
| **LibreLane Digital Macro GDS/LEF/SDF/SPEF** | `pnr/{dig_v3_1_signoff,tt_2x2_compact_dig,tt_2x2_canary_dig,combo_site3_dig}/runs/*/final/*` | None (`LibreLane 3.0.17` + IHP `sg13g2`) | `./scripts/reproduce_all.sh --pnr` |
| **Phase-1 Canary, Pad-Ring & Archived MPW GDS + `>100 KiB` Top CDLs** | `layout/sg13g2_hsio_*.gds`, `layout/tt_canary_analog/*.gds`, `layout/top_assemblies/tt_um_sigelink_*_top.{gds,cdl}`, `layout/analog_core/*.{gds,cdl}`, `layout/top_assemblies/sigelink_ultra_mpw_top*.{gds,cdl}` | `--pnr` | `./scripts/reproduce_all.sh --layout` |
| **4-Site `2.0 × 2.0 mm` OpenMPW Combo Die GDS + `>100 KiB` CDL + `fig7`** | `layout/openmpw_combo/{combo_site3_unchained_analog,combo_site4_coupons,sigelink_openmpw_combo_2x2mm*}.{gds,cdl}`, `docs/figures/fig7_openmpw_combo_2x2mm.png` | `--pnr` + `--layout` (Sites 1 & 2 hard macros) | `./scripts/reproduce_all.sh --combo` |
| **GDS-Backed Layout PNGs & `3×3` Layer Audit Poster (5)** | `docs/figures/fig3_analog_rf_gds_layout.png`, `fig4_gssg_100um_padring.png`, `fig5_tt_2x2_canary_floorplan.png`, `fig7_openmpw_combo_2x2mm.png`, `combo_die_2x2mm_layer_by_layer.png` | `--layout` + `--combo` | `./scripts/reproduce_all.sh --figures` |
| **Complete Clean-Room Regeneration (All `17` PNGs + `2` `.kicad_pcb` + All GDS/CDLs + All `32` JSONs)** | Every excluded binary & signoff file in the project | IHP `sg13g2` PDK + open-source EDA stack | `./scripts/reproduce_all.sh --all` |

### Primary Result JSON → Generator Script Mapping

Every authoritative JSON result file (`32` primary JSONs + `4` staged reference datasets: `sim/results/tt2x2_process_canaries.json`, `eval_pcb/sigelink_eval_carrier/pcb_stackup_and_drc.json`, `eval_pcb/sigelink_eval_carrier/kicad_erc_report.json`, and `eval_pcb/sigelink_combo_adapter/combo_adapter_stackup.json`) maps directly to a committed generator script:

| Authoritative JSON / Deliverable | Generator Command |
| :--- | :--- |
| `layout/openmpw_combo/openmpw_combo_signoff.json` + `sigelink_openmpw_combo_2x2mm.gds` | `$PYTHON_AMS layout/openmpw_combo/build_openmpw_combo_2x2mm.py` |
| `layout/openmpw_combo/combo_site3_signoff.json` + `combo_site3_unchained_analog.{gds,cdl}` | `KLAYOUT_PATH=$PDK_ROOT/ihp-sg13g2/libs.tech/klayout $EDA_SHELL klayout -zz -r layout/openmpw_combo/site3_unchained_analog.py` |
| `layout/openmpw_combo/site4_coupons_signoff.json` + `combo_site4_coupons.{gds,cdl}` | `KLAYOUT_PATH=$PDK_ROOT/ihp-sg13g2/libs.tech/klayout $EDA_SHELL klayout -zz -r layout/openmpw_combo/site4_cal_coupons.py` |
| `sim/results/site3_unchained_signoff.json` | `$PYTHON_AMS sim/verify_site3_unchained_rcpex.py` |
| `eval_pcb/sigelink_eval_carrier/carrier_pcb_drc_report.json` + `sigelink_eval_carrier.kicad_pcb` (`25/25` DRC) | `$PYTHON_AMS eval_pcb/gen_eval_pcb_layout.py` |
| `eval_pcb/sigelink_combo_adapter/combo_adapter_erc_report.json` + KiCad 8 mezzanine (`6/6` ERC muts) | `$PYTHON_AMS eval_pcb/gen_combo_adapter_kicad.py eval_pcb/sigelink_combo_adapter` |
| `eval_pcb/sigelink_combo_adapter/combo_pcb_drc_report.json` + `sigelink_combo_adapter.kicad_pcb` (`33/33` DRC) | `$PYTHON_AMS eval_pcb/gen_combo_pcb_layout.py` |
| `sim/results/eval_pcb_sim_power_pdn.json` (`PCB-SIM-1/2` `23/23` live `ngspice-47`) | `$PYTHON_AMS eval_pcb/sim/verify_pcb_power_afe_pdn.py` |
| `sim/results/eval_pcb_openems_launch.json` (`PCB-SIM-3` `12/12` 3D `openEMS` `2–40 GHz`) | `$PYTHON_EM eval_pcb/sim/run_openems_pcb_launch.py` |
| `sim/results/azonenberg_pcb_checklist_signoff.json` + `docs/pcb_checklist_audit.md` (`132/132`, `8/8` muts) | `$PYTHON_AMS eval_pcb/verify_azonenberg_checklist.py --run-mutation-tests` |
| `docs/figures/fig8_eval_pcb_em_pdn_layout.png` | `$PYTHON_AMS eval_pcb/sim/generate_pcb_fig8.py` |
| `docs/figures/fig9_eval_carrier_pcb_layout.png` | `$PYTHON_AMS eval_pcb/sim/generate_carrier_pcb_fig9.py` |
| `docs/figures/fig7_openmpw_combo_2x2mm.png` | `$PYTHON_AMS sim/generate_combo_figure.py` |
| `docs/figures/combo_die_2x2mm_layer_by_layer.png` (`3×3` GDS Layer Audit) | `$PYTHON_AMS sim/render_combo_die_layers.py` |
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
| `sim/results/eval_pcb_and_bringup_signoff.json` | `$PYTHON_AMS eval_pcb/gen_eval_bringup_signoff.py` (`--regen-kicad` runs `gen_eval_kicad.py` + `1,010`-xfer RTL pipe co-sim) |
| `sim/results/mpw_asbuilt_cdl_pex_ams_signoff.json` | `$PYTHON_AMS sim/verify_mpw_asbuilt_cdl_and_pex.py` |
| `sim/results/doc_rtl_cdl_consistency.json` | `python3 sim/verify_doc_rtl_cdl_consistency.py --run-mutation-tests` |
| `layout/sg13g2_hsio_gssg_padring_tile.gds` (`4/4` GSSG tiles) | `bash layout/run_rev4_signoff.sh` |
| `layout/analog_core/analog_core_signoff.json` + `sg13g2_serdes_analog_core.gds` + C4 tiles | `$PYTHON_AMS layout/analog_core/build_analog_core_gds.py` |
| `layout/tt_canary_analog/tt_canary_analog_signoff.json` + Option A/B analog GDS | `KLAYOUT_PATH=$PDK_ROOT/ihp-sg13g2/libs.tech/klayout $EDA_SHELL klayout -zz -r layout/tt_canary_analog/build_tt_canary_analog_strips.py` |
| `layout/top_assemblies/tt_top_assemblies_signoff.json` + TT Option A/B top GDS/LEF/CDL | `KLAYOUT_PATH=$PDK_ROOT/ihp-sg13g2/libs.tech/klayout $EDA_SHELL klayout -zz -r layout/top_assemblies/build_tt_top_assemblies.py` |
| `layout/top_assemblies/mpw_top_signoff.json` + `sigelink_ultra_mpw_top.gds` | `$PYTHON_AMS layout/top_assemblies/build_mpw_top_assembly.py` |
| `sim/results/reproducibility_audit.json` | `python3 scripts/verify_reproducibility.py` |
| `docs/figures/fig1..6_*.png` (Overview & GDS Figures) | `$PYTHON_AMS sim/generate_rev64_figures.py` |
