# `SiGeLink-Ultra` (IHP SG13G2 Rev 6.5): Phase-1 Hardened Canary Signoff & Archived MPW Technical Report

*Pre-silicon circuit, `<= 0.75 µm` 3D electromagnetic, strict `250 ps / ±5%` OCV digital PnR/STA/GLS, full `sg13g2_maximal --no_density --antenna` DRC and real `-rd no_simplify=true` Flat LVS, real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors), KiCad 8 eval carrier ERC (`0/77` single-pin nets), and live Python-drives-RTL co-sim verification record for `SiGeLink-Ultra` Rev 6.5 on IHP SG13G2 (130 nm SiGe:C BiCMOS). All quantitative entries in this report are taken verbatim from the 23 authoritative primary JSON signoff files in `sim/results/` and `layout/`.*

*Companion deliverables:*
- Signal-Integrity & Datasheet Characterization Report (Archived Exploratory Schematic Study): [sigelink_ultra_si_characterization_report.md](sigelink_ultra_si_characterization_report.md)
- Phase-1 Silicon Canary & Hardened Bench Evaluation Board Design: [tt_2x2_eval_board_design.md](tt_2x2_eval_board_design.md)
- Open-PDK High-Speed I/O & SerDes Survey: [open_pdk_serdes_catalog.md](open_pdk_serdes_catalog.md)

---

## 1. Executive Summary & Phase-1 Verification Scope

`SiGeLink-Ultra` Rev 6.5 delivers two hardened **Phase-1 Silicon Canary** test vehicles plus a hardened KiCad 8 evaluation carrier PCB and live-co-sim host bring-up CLI targeting the open-source **IHP SG13G2** PDK (`ciel` commit `c4b8b4e5e7a0`), alongside an archived exploratory full-die SerDes schematic/layout study.

All reported results are **pre-silicon simulation and physical verification results** generated using IHP SG13G2 foundry OSDI/VBIC models (`ngspice-47`), 3D FDTD full-wave EM (`openEMS v0.37.0` with `SG13G2.xml`, `PML_8`, and `<= 0.75 µm` mesh across all 5 structures), LibreLane `3.0.17` / OpenROAD / OpenSTA `2.7.0`, KLayout `0.30.7` (`run_drc.py --no_density --antenna` `sg13g2_maximal`, `sg13g2.lvs -rd no_simplify=true`), Magic `8.3.623` real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors), Verilator `5.044`, and Icarus Verilog `13.0`. No silicon has been fabricated yet.
- **Active Phase-1 Tapeout Deliverables (GO):**
  1. **Option B `4×2` Canary (`0x22C4`, `1.20 V` single-rail, `0 TM2 / 0 TGO / 0 VAPWR`):** Hardened 4-stage CML `/16` + CMOS `/8` = `/128`, `6/6` true slow-hot `SS 125 °C / 1.14 V + mos_ss/hbt_wcs + Rpex×1.58/Cpex×1.10` exact `/128.0`, `FF -40 °C / 1.26 V + +25% Q` @ `0.5 ps` `max V_CE = 1.298 V < 1.35 V`, strict `250 ps / ±5%` OCV `0` violations (`SS 256.33 MHz`), `0` `sg13g2_maximal` DRC, real `-rd no_simplify=true` Flat LVS MATCH (`sim/results/optb_hardened_corners.json`).
  2. **Option A `2×2` OpenMPW Canary (`0x22C2`, derated `VAPWR <= 3.30 V`, `0` `npn13G2v` catchers, cascoded bandgap `Q_bg_2`):** `12/12` as-built LDO Middlebrook `PM >= 83.5°`, `18–22 µs` `2 nH` trap bondwire step `-1.38%/+0.49%`, direct PSRR `38.3 dB @ 10 kHz`, `N=50` real-bandgap global-MOS MC `2.409 V ± 84.7 mV`, `SS 125 °C / 3.15 V + ×1.58 R` PASS, `FF -40 °C / 3.30 V + +25% Q` @ `0.5 ps` `max V_CE = 1.301 V` (`Δf = 0.078%`), strict `250 ps / ±5%` OCV `0` violations (`SS 250.78 MHz`), `0` `sg13g2_maximal` DRC, real `-rd no_simplify=true` Flat LVS MATCH (`sim/results/opta_asbuilt_ldo_and_corners.json`).
  3. **Hardened KiCad 8 Eval Carrier PCB & Bring-Up CLI (`sim/results/eval_pcb_and_bringup_signoff.json`):** `129` BOM items (`$196.35`), `408` pins, `0/77` single-pin nets, hardware-bounded `VDPWR <= 1.317 V` (`10.8k/2.37k`) & `VAPWR <= 3.297 V` (`29.4k/3.57k`), direct passive Kelvin `SMA_KELVIN_UA5` PSRR tap, true Python-drives-RTL `IverilogPipeTransport` co-sim (`289` OptB + `417` OptA SPI transfers), and hard `<= 10 MHz` SPI clock cap.
  4. **Target Shuttle:** Confirmed SG13G2 BiCMOS shuttle (for Option B) or the planned **4-site `~2.0 × 2.0 mm` IHP OpenMPW combo die** (combining Option B, Option A, and standalone passive/ESD test structures).
- **Archived Exploratory Study (Not Pursued for Tapeout Right Now):** The `14.08 mm²` full-die MPW (`sigelink_ultra_mpw_top`, `0x5A3C`) and flagship schematic SPICE library (`spice/sg13g2_serdes_v5_ultra.sp`) are retained as an archived exploratory/schematic study only.

*(Figure omitted from git binary guard: SiGeLink-Ultra Rev 6.5 Verification Scorecard — `figures/fig2_tapeout_risk_dashboard.png`)*

### Key Measured Pre-Silicon Metrics (Rev 6.4 Verbatim)

| Domain | Deliverable / Gate | Measured Rev 6.4 Result | Primary Authoritative JSON |
| :--- | :--- | :--- | :--- |
| **3D Full-Wave EM (`PML_8`, `<= 0.75 µm`)** | Bridged T-Coil (`tcoil_pad_bridged`), Flagship VCO (`vco_mid_285ph`), Canary TM1 VCO (`canary_tm1_clean` / `tt_tm2_overhead`) | All 5 structures `<= 0.75 µm` (`0.65 µm` `tcoil_bare`, `0.75 µm` on other 4; convergence `|dL|<=0.34%`, `|dQ|<=2.86%`). T-coil (`16G`): `La=144.76 pH`, `Lb=113.28 pH`, `Q_diff=9.13`, probe-plane `S11=-22.77 dB`; VCO mid: `Rp=583.9 Ω @ 14G` / `717.0 Ω @ 16G` (`Q_diff=12.25`); Canary TM1: `Rp=394.0 Ω` clean / `267.7 Ω` ovtm2 | `sim/results/openems_3d_em_signoff.json` |
| **3D Coil Coupling** | TX T-coil ↔ VCO (`250 / 450 µm`), TX ↔ RX T-coil (`200 / 600 µm`) | `16 GHz S_dd21`: `-61.83 → -82.41 dB` (`250 → 450 µm`, `M=0.0491 pH`) for TX↔VCO; `-63.66 → -83.07 dB` (`200 → 600 µm`, `M=0.0411 pH`) for TX↔RX | `sim/results/openems_coil_coupling.json` |
| **Post-EM Link Signoff** | `32.0 Gb/s` NRZ (`9/9` PVT SR + `3/3` causal `√f+f`), `53.125 Gb/s` PAM-4 (`3/3` PVT), `12G/24G` HDMI (`6/6` PVT) | `32G` SR: `221.2–302.2 mV`, `0.723–0.846 UI`, `0/96` err, `V_CE <= 1.220 V`; `32G √f+f`: `168.7–228.9 mV`, `0.892–0.908 UI`; `53.125G` PAM-4: `min eye 52.2–60.0 mV`, `RLM 0.943–0.977`; `24G` HDMI: `742.8–1034.3 mV`, `0.908–0.938 UI`, `V_CE(13G2v) <= 1.826 V`, `IC <= 70.7% ICMAX` | `sim/results/post_em_signoff.json` |
| **Rev 6.3/6.4 SI & Datasheet** | TDR / ERL, `12,672`-UI `.trannoise` eyes, jitter, 4-bit TX FFE, 128-code PI, 3rd-RC PLL, `Nx=1 w_h1=3.2u` LP DFE *(schematic SPICE)* | TDR `99.88 Ω` typ (`91.32–108.45 Ω` PVT); C4 `ERL = 15.38 dB` (`32G`) / `15.43 dB` (`53G`); `32G √f+f` `1e-12` eye `189.9 mV / 0.740 UI`; `53.125G` PAM-4 `COM=5.40 dB`, `VEC=7.25 dB`, `RLM=0.9778`; RX `TJ @ 1e-12 = 11.705 ps` live 4-mech `.trannoise` (`9.07 ps` analytical DCC-adjusted); PI `|DNL|=0.246`, `|INL|=0.707 LSB`; Frac-N PLL `RJ=219.0 fs`; LP DFE (`w_h1=3.2u`): `0/54` LR err (`265.3/269.3 mV` margin), saves `76.73 mW` (`48.9%`), `10/10` PASS | `sim/results/rev63_si_polish.json`, `sim/results/tx_ffe_dac_signoff.json`, `sim/results/si_characterization_summary.json` |
| **Monte Carlo & PDA** | `N = 100` process+mismatch MC + PRBS-31 PDA (`k = -6..+24 UI`) | VCO mid `c15`: `100/100` osc (`12.870 GHz`, `σ=123.8 MHz`, `V_CE <= 1.200 V`); CTLE offset `σ=7.536 mV` (`3σ=22.61 mV` vs `±35 mV` / `±50 mV` DAC); LDO `2.3962 V` (`3σ=92.04 mV`); ΔV_BE `3σ=2.25 °C` untrimmed / `0.65 °C` 1-pt trimmed; `32G √f+f` PDA `1e-12` eye `79.4 mV / 0.715 UI` | `sim/results/statistical_pda_mc.json` |
| **Digital RTL, PnR, STA & GLS** | Flagship `v3.1` (`128b/64b` PCS + MASH), Option A `2×2`, Option B `4×2` | All 3 macros `0` setup/hold/rec/rem/fanout/slew/cap & `0` DRC/LVS/Ant at `1.20 V` (`TIMING_VIOLATION_CORNERS=["*"]`, removal `>= +0.158 ns`): OptB SS `+0.417 ns` / `279.12 MHz` / `1.41 mV` VPWR IR (`T1..T8` atomic `ber_latch`); `3/3` corners post-PnR GLS PASS | `sim/results/rtl_gls_pnr_signoff.json` |
| **TT Canary Analog & Top Assemblies** | Option B (`4×2`, `0x22C4`, `1.20 V` single-rail) & Option A (`2×2`, `0x22C2`, `3.3 V` VAPWR) | Exact official TT DEF outlines (`854.40 × 313.74 µm` Opt B, `419.52 × 313.74 µm` Opt A), `0` rogue ports, `precheck_pin_check` PASS, `0` DRC, `0` Ant, `0` TM2, **`0.0 µm²` VCO halo intrusion**, strict flat LVS Match (`allow_unmatched_ports=false`), **real extracted BiCMOS RC-PEX (`0` Magic err):** OptB `18/18` PASS (`12.865–16.587 / 13.810–17.373 GHz`), OptA `16/16` PASS (`13.270–16.654 / 14.281–17.855 GHz`) + AMS smoke PASS | `layout/tt_canary_analog/tt_canary_analog_signoff.json`, `layout/top_assemblies/tt_top_assemblies_signoff.json`, `sim/results/tt_asbuilt_cdl_pex_ams_signoff.json` |
| **Compact Analog Core & MPW Top** | `sg13g2_serdes_analog_core` (`5.792 mm²`) & `sigelink_ultra_mpw_top` (`3200 × 4400 µm = 14.08 mm²`) | `analog_core`: `21/21` cells (`16` active subcells + C4 + top) `0` DRC/Ant & strict LVS Match, `1,920` active + `798` `ptap1`, `364 mW` (`157 mA`); `mpw_top`: `0` Main/Ant/Density DRC & `0` fill/sealring overlaps across `3,405,049` fill shapes on filled GDS, `87,983/87,983` deep LVS Match on pre-fill GDS, `5/5` CDLs + `7/7` Verilator AMS PASS; **real full-RC PEX baseline (`0` Magic err):** `R_term_eff = 56.29 Ω`, VCO `9.00–10.09 GHz`, CTLE `+1.86 dB`, `32G` eye `0.0 mV` worst-case *(motivates next-pass MPW core compaction)* | `layout/analog_core/analog_core_signoff.json`, `layout/top_assemblies/mpw_top_signoff.json`, `sim/results/mpw_asbuilt_cdl_pex_ams_signoff.json` |
| **Doc ↔ RTL ↔ CDL & Reproducibility** | Automated consistency parser + 9-gate reproducibility & isolated clone audit | `13/13` Doc-RTL-CDL checks PASS + `9/9` reproducibility audit PASS (incl. isolated `STAGING_FILES`-only clone `--quick` `rc=0`, `0 NaN`, `0` hardcoded home paths/UUIDs, all staged files `<= 100 KiB`) | `sim/results/doc_rtl_cdl_consistency.json`, `sim/results/reproducibility_audit.json` |

### 1.1 Schematic-vs-As-Built-GDS Feature Matrix & MPW Status

To ensure complete transparency between flagship transistor-level SPICE simulations (`spice/sg13g2_serdes_v5_ultra.sp`) and the currently built Rev 6.4 MPW GDSII/CDL (`sg13g2_serdes_analog_core.gds`, `16` active subcells), every major block is classified below. **MPW Full-Die Status:** *MPW core & gearbox rework in progress (next-pass MPW physical layout scope).*

| Block / Feature | Implementation Status | Scope & Notes |
| :--- | :---: | :--- |
| **Mid-Band 5-Bit LC-VCO (`lc_vco_2f0_mid_v5`)** | **As-Built in GDS/CDL (Rev 6.4)** | Sole VCO tank instantiated in `sg13g2_serdes_analog_core` (`11.49–15.79 GHz` CDL; `9.00–10.09 GHz` uncompacted real RC-PEX baseline). |
| **Low & High 5-Bit LC-VCO Tanks (`lc_vco_2f0_low_v5`, `lc_vco_2f0_v5`)** | **SPICE-Verified; Pending MPW Layout Integration** | `9.53–12.35 GHz` & `13.66–18.43 GHz` common PVT (`10.0–18.0 GHz` 3-tank coverage incl. `10GbE`, `32GFC`, `PCIe6/32G`). |
| **4-Bit TX FFE DAC & `4× npn13G2v` Dual-Mode HDMI Driver** | **As-Built in GDS/CDL (Rev 6.4)** | `tx_pmux_ffe_v5` & `tx_pmux_dualmode_v5` w/ emitter-park clamps (`364 mW` `analog_core`); `tx_pma_8to1_v5` main-tap alignment, `tx_vcc_pre_reg_v5`, `cml_buf_pol_v5`, & `Xq_ckr` clock limiter in next-pass MPW layout scope. |
| **3rd-Order Passive RC PLL LPF (`pll_cp_lpf_v5`, `R_3` + `C_3`)** | **As-Built in GDS/CDL (Rev 6.4)** | `R_3_823` + `C_3_830` present in `sg13g2_serdes_analog_core.cdl` (`219.0 fs` Frac-N RJ, `PM = 56.5°`). |
| **2-Bit Pre-Driver Slew Control (`tx_slew_cap2_v5`, `slew_cfg[1:0]`)** | **SPICE-Verified; Pending MPW Layout Integration** | `9.73–129.51 ps` C4 `t_20-80`, `0.0 fF` pad penalty at `00`, `-100%` QFN overshoot, `-75.8%` mutual-L xtalk. |
| **16 GHz Half-Rate Duty-Cycle Corrector (`dcc_hr_v5`)** | **SPICE-Verified; Pending MPW Layout Integration** | Suppresses `±2.0 ps` injected `16 GHz` DCD to `≤ 0.15 ps` (`13.3×–66.7×`). |
| **CH-LA TAS Noise-Bandwidth Trim (`Xc_nb1`, `2.5 × 2.5 µm`)** | **SPICE-Verified; Pending MPW Layout Integration** | Trims `35–60 GHz` OOB noise by `-8.8%` (`TT` CH-LA `.noise` `2.874 mV_rms`). |
| **High-Linearity RX CTLE (`lin_hi = 1.2`) & Dedicated `EN_HDMI` CSR** | **SPICE-Verified; Pending MPW Layout Integration** | `IP1dB = 965.4–992.8 mVppd`, `RLM = 0.968–0.982 @ 800 mVppd`; next-pass MPW layout decouples `EN_HDMI` from `ctle_boost_cfg[3]` and wires `ctle_peak_cfg[0]`. |
| **128-Code Quadrature Unary/Sin-Cos PI (`cml_pi_iq_v5` / `_unary_v5`)** | **SPICE-Verified; Pending MPW Layout Integration** | `|DNL| = 0.246–0.459`, `|INL| = 0.629–0.707 LSB`; replaces legacy `cml_pi_4quad_v5` in next-pass MPW layout. |
| **Trimmed `47.22 Ω` `rterm_50_v5` (`99.88 Ω` Centered Pad TDR)** | **SPICE-Verified; Pending MPW Layout Integration** | `91.24–108.36 Ω` across `±10%` `res_bcs/wcs`, `ERL = 15.38 dB` C4 (`analog_core.cdl` retains prior `rppd w=8u l=2.82u`). |
| **Low-Power `Nx=1` Speculative DFE (`w_h1=3.2u`) + 2D EOM** | **SPICE-Verified; Pending MPW Layout Integration** | `-76.73 mW` (`-48.9%`) DFE savings (`w_h1=3.2u`: `0/54` LR bit errors, `265.3 / 269.3 mV` eye margin); current `analog_core` has fixed-ON `NE=2 m=2` DFE & fixed-phase `0 mV` EOM. |
| **PAM-4 `53.125 Gb/s` TX/RX (`tx_pmux_pam4_v5`, `rx_pam4_preamp_v5`)** | **SPICE-Verified; Pending MPW Layout Integration** | `RLM = 0.9778`, `VEC = 7.25 dB`, `COM = 5.40 dB` in flagship SPICE; analog PAM-4 blocks pending MPW layout integration. |
| **Passive Bridged-T GSSG & C4 Pads, TT Opt A/B Canaries, Digital `v3.1` 128b PCS** | **As-Built in GDS/CDL (Rev 6.4)** | `0` DRC/Ant/Density/fill-overlap, strict LVS match, `0` STA violations; next-pass MPW layout rework compacts core M3/M4 interconnects, fixes gearbox/clocking & 128b C49 slip, and shortens RX/`EXT_CLK` RF launches. |

---

## 2. Foundry Device Characterization & Enforced SOA Limits

Device metrics verified directly via `sim/char_devices.py` (`ngspice-47` + OSDI) against `SG13G2_os_process_spec.pdf` Rev 1.2:

| Foundry Primitive (`ihp-sg13g2`) | Model / Library | Measured Characteristics & Wafer-Min SOA Limits | Enforced Rev 6.3 Margin |
| :--- | :--- | :--- | :--- |
| **`npn13G2` (`Nx=1..10`)** | VBIC L9 (`cornerHBT.lib`) | Peak $f_T = 346.8\text{ GHz}$ (`hbt_typ` @ `2.74 mA/f`), `288.6 GHz` (`wcs`), `422.3 GHz` (`bcs`); `335.9 GHz` @ `1.71 mA/f` ($\beta=505$); wafer-min `BV_CEO = 1.40 V`, `BV_EBO = 1.00 V` | Link/VCO steady-state `max V_CE <= 1.272 V`; `1-LSB/word` TX FFE soft-ramp `FF/-40 °C` `max V_CE = 1.284 V`; ESD `-2 kV` HBM `min V_BE = -0.845 V` |
| **`npn13G2v` (`Nx=1..4`, `le=5.0 µm`)** | VBIC L9 HV HBT | Legal `Nx <= 4`, wafer-min `BV_CEO = 2.20 V` (`2.50 V` typ), `ICMAX = 10.0 mA/unit` (`le=5.0 µm`, `4×` parallel = `40 mA`) | HDMI `12G/24G` `6`-corner PVT: `max V_CE = 1.838 V` (`362 mV` below `2.20 V`), `max IC = 7.13 mA/unit` (`71.3%` of `ICMAX`) |
| **`sg13_lv_nmos` / `sg13_hv_nmos`** | PSP 103.6 OSDI | LV peak $f_T = 86.4\text{ GHz}$ (`W=10u, L=0.13u, Vds=0.8V`); HV requires `L_G >= 0.60 µm` for `3.3 V` SOA | All HV-MOS switches, LDO pass/clamp devices, level shifters, and ESD big-FETs use `L_G >= 0.60 µm`; LV-MOS `V_DS <= 1.20 V` |
| **`cap_rfcmim` / `cap_cmim`** | Foundry MIM (`1.50 fF/µm²`) | `cap_rfcmim` requires `w, l >= 7.0 µm`; `Mim.g <= 5,625 µm²`, `Mim.gR <= 174,720 µm²`/chip | All VCO banks use legal `cap_rfcmim >= 7 µm`; Opt A MIM `13,414.58 µm²` (`7.68%` top), Opt B MIM `3,228.97 µm²` (`1.85%`), `0.0 µm²` VCO halo intrusion |
| **`rppd` / `rsil` / `rhigh`** | `r3_cmc` OSDI | Verified via `.op`: `rterm_50_v5 = 47.22 Ω` bare (`99.88 Ω` diff pad TDR), `rterm_50_hm_v5 = 50.00 Ω`, `rx_tlp_rppd_24u = 34.93 Ω`, `rbase_damp = 47.97 Ω`, `rem_damp = 17.78 Ω` | All `rppd` values `.op`-audited (`post_em_signoff.json`); DC EM utilization `<= 41.3%` at `125 °C` |
| **`diodevdd_2kv` / `diodevss_2kv` / `nmoscl_4`** | `sg13g2_esd.lib` | Combined diode pair capacitance `46.82–48.35 fF` (`Vdd=2.2 V`, `Vpad=0.9–1.8 V`); paired with `esd_rc_rail_clamp_v5` (`4800 µm` HV-NMOS big-FET + `nmoscl_4`) | `100 ns` TLP simulated at `±0.33 / ±0.67 / ±1.33 A`; see Section 8 for honest ESD modeling limits |

---

## 3. 3D Full-Wave `openEMS` EM Extraction & Coil-to-Coil Coupling

All inductors, bridged T-coils, and mutual coupling pairs were extracted with `openEMS v0.37.0` (`SG13G2.xml`, 6-face `PML_8`, `-45 dB` stop criteria, `15 µm` `NoMetFiller` halo plus surrounding M1–TM2 dummy fill, 2-step open/short port de-embedding) via `sim/gen_em_gds.py`, `sim/run_openems_3d_em.py`, and `sim/run_openems_crosstalk.py`.

### 3.1 Single-Structure EM Parameters & Broadband 2–36 GHz RLCK Fit (`openems_3d_em_signoff.json`, `<= 0.75 µm` All 5 Structures)

| Structure (De-Embedded) | Geometry / Layer / Mesh | `L_diff @ 16 GHz` (`pH`) | `Q_diff @ 16 GHz` | `Rp_diff` (`Ω`) | `C_sub` (`fF`) | `SRF` (`GHz`) | 2–36 GHz RLCK RMS `|ΔS|` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`tcoil_bare`** | `inductor3 w=4u, s=2.1u, d=42.36u, nr=2` (TM2, `0.65 µm`) | `320.34` (`La=112.08`, `Lb=113.60`, `k=0.419`) | `9.55` (`12.24 @ 28G`) | — | `12.23` | `122.4` *(extrap.)* | `0.130%` |
| **`tcoil_pad_bridged`** | Above + `55.8 µm` oct `bondpad` on `LA` + straight `8 µm` TM2 feed (`0.0 µm` IND crossing, `0.75 µm`) | `351.83` (`La=144.76`, `Lb=113.28`, `k=0.366`) | `9.13` (`11.79 @ 28G`); probe `S11=-22.77 dB` | — | `28.80` | `106.0` *(extrap.)* | `0.136%` |
| **`vco_mid_285ph`** | `inductor3 w=5u, s=2.1u, d=71.0u, nr=2` (TM2, `0.75 µm`) | `578.54` (`289.27/side`; `571.23 @ 14G`) | `12.25` (`11.53 @ 14G`, `9.71 @ 10G`) | **`583.9`** (`14G`) / `717.0` (`16G`) | `19.60` | `64.2` *(extrap.)* | `0.165%` |
| **`canary_tm1_clean`** | 2-turn diff TM1 spiral (`OD=69.4u`, `ID=49.0u`, `w=4u`, `s=2.2u`, `0` TM2, `0.75 µm`) | `415.05` (`207.52/side`) | `9.33` (`7.05 @ 10G`) | **`394.0`** (`16G`) | `17.56` | `103.4` *(extrap.)* | `0.080%` |
| **`canary_tm1_tt_tm2_overhead`** | Identical + grounded TT `TM2` straps (`w=10u`, `pitch=40u`, `2.8 µm` above TM1, `0.75 µm`) | `352.35` (`176.18/side`, `-15.11%`) | `7.42` (`-20.47%`) | **`267.7`** (`16G`, `-32.06%`) | `37.87` | `113.4` *(extrap.)* | `0.295%` |

- **3-Level Mesh Convergence (`tcoil_bare`, `0.90 / 0.75 / 0.65 µm`):** All 5 archived EM structures now run at `<= 0.75 µm` mesh (`0.65 µm` on `tcoil_bare`, `0.75 µm` on `tcoil_pad_bridged`, `vco_mid_285ph`, `canary_tm1_clean`, and `canary_tm1_tt_tm2_overhead`). Refining `0.75 → 0.65 µm` changes `L_diff` by `≤ 0.34%` (gate `< 3.0%`) and `Q_diff` by `≤ 2.86%` (gate `< 5.0%`) across `10 / 16 / 28 GHz`.
- **Port De-Embedding Fixtures (`50 µm` spacing):** `TopMetal1` `L_port = 1.998 pH`, `C_port = 1.201 fF`; `TopMetal2` `L_port = 3.410 pH`, `C_port = 1.170 fF` (fixture isolation `-84.6 dB` open / `-110.8 dB` short).

*(Figure omitted from git binary guard: Pure Passive Bridged-T GSSG & C4 Pad Tiles and 0.75 um openEMS Return Loss — `figures/fig4_gssg_100um_padring.png`)*

### 3.2 3D Coil-to-Coil Magnetic Coupling & MPW Floorplan Spacing (`openems_coil_coupling.json`, `mpw_top_signoff.json`)

| Coupled Pair | Simulated Spacing | `16 GHz S_dd21` (`dB`) | `16 GHz M` (`pH`) | `28 GHz S_dd21` (`dB`) | Actual `mpw_top` Separation |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **TX T-coil ↔ VCO Tank** | `250 µm` → **`450 µm`** | `-61.83` → **`-82.41 dB`** (`+20.58 dB`) | `0.5246` → **`0.0491 pH`** (`10.68×`) | `-61.83` → **`-76.19 dB`** | **`1,086.5 µm`** (`2.4×` beyond `450 µm`) |
| **TX T-coil ↔ RX T-coil** | `200 µm` → **`600 µm`** | `-63.66` → **`-83.07 dB`** (`+19.41 dB`) | `0.3846` → **`0.0411 pH`** (`9.36×`) | `-61.95` → **`-80.10 dB`** | **`1,972.3 µm`** (`3.3×` beyond `600 µm`) |

---

## 4. Analog/RF Link, VCO, TX FFE, ESD, LDO & Statistical Signoff

All circuit simulations below run in `ngspice-47` using broadband `openEMS` RLCK subcircuits and real `85 Ω` CML pre-drivers (no ideal voltage bias overrides or polarity-flip workarounds).

*(Figure omitted from git binary guard: Figure 1: Differential TDR, Broadband S-Parameters, Transfer/Group Delay, S_cd21 MC, and IEEE 802.3cd ERL — `figures/fig_si_1_tdr_sparam_erl.png`)*

### 4.1 3-Plane S-Parameters, Centered TDR & IEEE 802.3cd ERL (`post_em_signoff.json`, `rev63_si_polish.json`, `si_characterization_summary.json`)

- **Differential Pad-Plane TDR:** Trimmed `rterm_50_v5 = 47.22 Ω` bare produces `99.88 Ω` DC / `99.80 Ω` transient settled differential impedance (`91.32–108.45 Ω` DC and `91.24–108.36 Ω` transient across `res_bcs/typ/wcs`, strictly inside `100 Ω ± 10%`).
- **3-Plane Return Loss (`post_em_signoff.json`):**
  - **GSSG Probe Pad:** RX `S11 = -18.55 dB @ 16G / -19.42 dB @ 28G`; TX CML `S22 = -15.77 / -16.49 dB`; TX HDMI `S22 = -11.16 dB @ 12G / -10.04 dB @ 16G`.
  - **C4 Flip-Chip (`40 pH / 20 fF`):** RX `S11 = -18.58 dB @ 16G / -21.35 dB @ 28G` (`-19.38 / -21.27 dB` in Rev 6.3 `rterm` sweep); TX CML `S22 = -15.85 / -17.77 dB` (`-16.86 .. -20.41 dB @ 16G` across FFE codes, `max |ΔΓ| = 0.0482`); **ERL = `15.38 dB` (`32G` NRZ) / `15.43 dB` (`53G` PAM-4)** (`14.81–16.09 dB` across `±10%` R; uncompensated C4 pad is `4.58 dB`).
  - **COB / Wirebond (`250 pH / 35 fF` single wire vs `150 pH / 30 fF` dual parallel wedge):** Single-wire `S11 = -15.26 dB @ 16G / -8.29 dB @ 28G`, `ERL = 10.52 dB` (`32G` NRZ); dual-parallel wedge achieves `ERL = 15.66 dB` (`32G` NRZ).
  - **QFN-64 (`1.8 nH / 300 fF`):** `ERL = 2.22 dB` at `10.3G`; practical multi-lane QFN rate is `≤ 10–16 Gb/s` (`25.78 Gb/s` single-lane VSR only).

### 4.2 Multi-Standard Post-EM PVT & Multi-Thousand-UI `.trannoise` Link Signoff

*(Figure omitted from git binary guard: Multi-Standard Link Signoff, PVT SOA, QFN Envelope & IEEE ERL — `figures/fig1_multistandard_eyes.png`)*

*(Figure omitted from git binary guard: Figure 2: Six-Mode Multi-Thousand-UI .trannoise Persistence Eyes and BER Contours — `figures/fig_si_2_persistence_eyes_ber.png`)*

| Mode / Test Gate | Channel & Package | PVT / UI Scope | Measured Eye Height (`mVppd`) | Measured Eye Width (`UI` / `ps`) | SOA / Linearity / Key Metrics | Source JSON |
| :--- | :--- | :--- | :---: | :---: | :--- | :--- |
| **`32.0 Gb/s` NRZ SR (`9/9` PVT)** | `ch_sr_12db` (`-12.9 dB @ 16G`), COB | 9 PVT (`SS/TT/FF × -40/27/125°C`), `96 UI` | `221.2 – 302.2` (`279.9` TT) | `0.723 – 0.846 UI` (`22.6–26.4 ps`) | `0/96` err all 9; `max V_CE(TX) <= 1.220 V`, `V_CE(RX) <= 1.174 V`; CTLE S1 `V_CE >= 0.863 V`, `V_BC <= -0.038 V` | `post_em_signoff.json` |
| **`32.0 Gb/s` NRZ Causal `√f+f` (`3/3` PVT)** | `ch_sr_12db_skinf` (`-18.84 dB @ 16G`), COB | 3 PVT (`SS/TT/FF`), `96 UI` | `168.7 – 228.9` (`228.9` TT) | `0.892 – 0.908 UI` (`27.9–28.4 ps`) | `0/96` err all 3; `max V_CE <= 1.209 V`; `2,112`-UI `.trannoise` `1e-12` eye `189.9 mV / 0.740 UI` (`23.1 ps`) | `post_em_signoff.json`, `si_characterization_summary.json` |
| **`32.0 Gb/s` NRZ LR + 1-Tap DFE** | `ch_lr_22db` (`-22 dB @ 16G`), COB | `2,112` UI `.trannoise` + Rev 6.3 `Nx=1 w_h1=3.2u` DFE | `114.4` (`1e-12`) / `132.4` emp | `0.688 UI` (`21.5 ps`, `1e-12`) | `0/2,112` err; Rev 6.3 `Nx=1` LP DFE (`w_h1=3.2u`): `0/54` LR err (`265.3/269.3 mV` margin), cuts DFE power `156.81 → 80.08 mW` (`-76.73 mW`, `-48.9%`) | `si_characterization_summary.json`, `rev63_si_polish.json` |
| **`53.125 Gb/s` PAM-4 (`3/3` PVT & `2,112` sym)** | `ch_sr_12db` (`26.5625 GBd`), COB/C4 | 3 PVT (`SS/TT/FF`) + `2,112` sym `.trannoise` | PVT min eye `52.2–60.0`; `1e-12`: `[37.4, 37.4, 47.6]` | `0.188 UI` (`1e-12`) / `0.250 UI` (`1e-5`) | PVT `RLM = 0.943–0.977`; `.trannoise`: `RLM = 0.9778`, `VEC = 7.25 dB`, `RX SNDR = 23.89 dB`, `COM = 5.40 dB` | `post_em_signoff.json`, `si_characterization_summary.json` |
| **`12G / 24G` `3.3 V` HDMI 2.1b/2.2 (`6/6` PVT)** | DC-coupled `50 Ω` to `3.3 V`, `tx_pmux_dualmode_v5` | 6 PVT (`SS/TT/FF × 12G/24G`), `42 UI` + `2,112` UI | `12G`: `745.3–1041.3`; `24G`: `742.8–1034.3` (`857.8` `1e-12`) | `12G`: `0.892–0.969 UI`; `24G`: `0.908–0.938 UI` (`0.854` `1e-12`) | Internal `VCC_TX`-tracking `VCAS_HV` (`2.173–2.449 V`); `V_CE(13G2v) <= 1.838 V`, `V_CE(13G2) <= 1.144 V`, `IC <= 71.3% ICMAX`; off-state back-drive `0.088 µA` | `post_em_signoff.json`, `si_characterization_summary.json` |
| **`10.3125G / 16G / 25.78G` QFN-64** | `ch_vsr_6db`, `L_pkg = 1.8 nH`, `C_pkg = 300 fF` | TT `72 UI` (`+ 2,112` UI at `10.3G`) | `336.1 / 333.8 / 232.2` (`299.0` `1e-12` @ `10.3G`) | `0.790 / 0.716 / 0.617 UI` (`0.885` `1e-12` @ `10.3G`) | `0/72` err; multi-lane QFN crosstalk causes `1.3%` eye closure at `10.3G` vs `25.9%` at `16G` | `rev3_physical_realism.json`, `si_characterization_summary.json` |
| **Hook 4 HBT SEF Track-and-Hold** | `32.0 Gb/s` dynamic phase sweep | TT `31.25 ps` UI | `+151.1 / -143.6 mV` (`294.7 mVppd`) | Aperture (`10–90%`): `3.55 ps` | DC `200 mV` held `279.1 mV`; pass | `post_em_signoff.json` |

### 4.3 4-Bit TX FFE DAC, 2-Bit Slew Control, Jitter, PI, VCO & PLL (`tx_ffe_dac_signoff.json`, `rev63_si_polish.json`, `post_em_signoff.json`)

- **4-Bit Binary TX FFE & Variable Swing:** `tx_pmux_ffe_v5` sweeps `0x0 → 0xF` strictly monotonically (`0.0 → 810.8 mVppd`, `54.05 mV/LSB`, `max |INL| = 0.726 LSB`); de-emphasis spans `+0.18 dB` (`0/8/0`) to `-8.32 dB` (`4/8/7`) plus sign-reversal `+6.07 dB` (`3/A/6 sign=11`); all `27/27` FFE SOA corners (`V_CE <= 1.278 V`) and `12/12` dual-mode SOA corners (`V_CE(13G2v) <= 1.784 V`) PASS. PAM-4 multi-preset dynamic `RLM = 0.9380–0.9918` (`TX SNDR = 48.50–51.32 dB`).
- **Rev 6.3 Surgical SI Improvements (`rev63_si_polish.json`):**
  - Clock-crossing squaring limiter reduces the `5 GHz` flat-`1` PMUX notch by `42.7%` (`182.6 → 104.7 mV`, `32G` `1010` swing `669.9 mVppd`).
  - Internal 2-bit pre-driver `slew_cfg[1:0] = 00/01/10/11` adjusts C4 `t_20-80` across `9.73 / 39.78 / 100.62 / 129.51 ps` (`0.0 fF` added pad capacitance at `00`), reducing QFN-64 `1.8 nH` overshoot `2.76% → 0.0%` (`-100%`) and `0.25 nH` mutual-L crosstalk `25.85 → 6.25 mV_pk` (`-75.8%`).
  - `1-LSB/word` (`4 ns/step`) soft preset stepping lowers worst-case `FF / -40 °C / 2.52 V` dynamic `V_CE` by `102 mV` (`1.386 → 1.284 V`).
  - Half-rate duty-cycle corrector `dcc_hr_v5` suppresses `±2.0 ps` `16 GHz` DCD to `≤ 0.15 ps` (`13.3×–66.7×`), and `Xc_nb1` trims CH-LA `35–60 GHz` OOB noise by `8.8%` (`TT` CH-LA `.noise` `2.874 mV_rms`, `FF` `2.950 mV_rms`, `SS` `2.427 mV_rms`). Primary live 4-mechanism `.trannoise` RX-slicer `TJ @ 1e-12` is **`11.705 ps`** (`DJ_pp = 0.578 ps`, `si_characterization_summary.json`), while the separate analytical DCC-adjusted estimate projects **`9.07 ps`** from the Rev 6.2 `12.85 ps` baseline (`rev63_si_polish.json`).
  - High-linearity RX CTLE `lin_hi = 1.2` (SPICE-verified; pending MPW layout integration) achieves `IP1dB = 965.4 mVppd` bare / `992.8 mVppd` with C4 pad, `RLM = 0.9815` bare / `0.9679` pad at `800 mVppd`, and `19.54 ps` `1–20 GHz` group delay.
  - Quadrature 128-code PI (`cml_pi_iq_v5` @ `16 GHz`, SPICE-verified with Python-computed sin/cos weights; pending MPW layout integration): `max |DNL| = 0.246 LSB`, `max |INL| = 0.707 LSB`, monotonic `357.72°` span (`436.2–577.4 mVppd`); integer 32-cell Q0 unary reference (`cml_pi_iq_unary_v5`, `32` Q0 codes, `89.93°` span): `0.459 / 0.629 LSB`.
  - 3rd-order passive RC `pll_cp_lpf_v5` (`I_cp = 95 µA`, `BW = 0.89 MHz`, `PM = 56.5°`) lowers closed-loop Frac-N integrated RJ from `301.0 → 219.0 fs` (Int-N `4 MHz`: `193.0 fs`).
- **5-Bit Binary LC-VCO Suite (`post_em_signoff.json`):** `24/24` PVT corners oscillate with `max V_CE <= 1.272 V` (`>= 128 mV` margin below `1.40 V`):
  - `lc_vco_2f0_low_v5`: `9.530 – 12.354 GHz` common PVT (`V_CE <= 1.270 V`).
  - `lc_vco_2f0_mid_v5`: `11.620 – 14.123 GHz` common PVT (`V_CE <= 1.272 V`), `|gm·Rp| = 3.36` (TT) / `2.59` (SS) / `2.03` (SS with `-20% L / -30% Q`), `20 ns` startup settling `0.17%`, Leeson PN `-105.3 dBc/Hz @ 1 MHz` (`Q_loaded = 4.89`), supply pushing `305.7 MHz/V`.
  - `lc_vco_2f0_v5` (`high_v5`): `13.658 – 18.431 GHz` common PVT (`V_CE <= 1.226 V`; covers `32GFC 14.025 GHz` with `+409 MHz` margin).
  - `lc_vco_tm1_canary`: `13.240 – 16.963 GHz` common PVT (`V_CE <= 1.186 V`); under TT overhead TM2 straps (`rev4_canary_fixes.json`): `14.289 – 18.147 GHz` (`|gm·Rp| = 2.16` at SS `125 °C` c31).
  - Continuous `10.0–18.0 GHz` inter-tank coverage verified with minimum adjacent/carry band overlap `219.9%` (`10GbE 10.3125G`, `25GbE 12.890625G`, `50GbE 13.28125G`, `32GFC 14.025G`, `PCIe6/32G 16.0G` all covered).
- **Power-Gated `÷1..÷16` CML Divider (`rev53_esd_div16_closure.json`):** `10.0 GHz → 0.625 GHz` (`586.5 mVppd`); gating idle dividers in `÷1` mode cuts divider power `131.33 → 40.01 mW` (`-91.32 mW`).

### 4.4 ESD TLP/CDM, LDO, Canary `1.20 V` PVT & `N = 100` Monte Carlo

- **`100 ns` Transient TLP & CDM (`rev53_esd_div16_closure.json`):** Using `esd_rc_rail_clamp_v5` (`7.84 µA` DC leakage at `3.465 V`) + `24 µm` `rppd` (`34.93 Ω`) + HV-protected `v_em1` node: across `±500 V / ±1 kV / ±2 kV` HBM (`±0.33 / ±0.67 / ±1.33 A`), `v_be_min = -0.845 V > -1.00 V`, `v_lv_thin_oxide_max = 0.155 V`, `+1.33 A` base ammeter `I_B(Xq_ct1) = 1.40 mA` plateau / `3.14 mA` peak (`< 20 mA`), `rppd` pulsed density `5.04 mA/µm`, `3 A` CDM `v_lv_thin_oxide_pk = 0.01 V`, and `32G` SR ESD regression `337.9 mV / 0.842 UI` (`0/72` err). *(See Section 8.3 for mandatory TLP model caveats.)*
- **On-Die `2.4 V` LDO (`ldo_3v3_canary_v55`, `rev3_physical_realism.json` `6/6` PASS, `rev4_canary_fixes.json`, `rev63_si_polish.json`):** `5,456 µm²` MIM per LDO (`10,912 µm²` for 2 LDOs = `6.2%` of `Mim.gR`), `355 pF` effective MOS+MIM decap, `PM = 104.7°–109.1°` (`0–100 mA`, `SS/TT/FF`), `1.018 µs` soft-start (`2.403 V` peak schematic; `2.426 V` as-built Option A CDL), `0.5→45 mA` `2 ns` load step `-5.43% / +5.31%`, `1→80 mA` `-6.84% / +7.91%`, `safe_kill` discharge `-0.001 V` in `200 ns`, floating `VREF` failsafe `0.000 V`, absolute OVP clamp `2.519 V` schematic / `2.408 V` as-built Rev 6.4 CDL at `VREF = 2.5 V`, PSRR `42.3 / 29.0 / 19.9 / 10.6 / 10.0 / 33.9 dB` at `10 kHz / 100 kHz / 1 MHz / 10 MHz / 100 MHz / 1 GHz` (Rev 6.3 guard confirmed keeping Rev 6.2 LDO unchanged).
- **Option B Stock `1.20 V ± 5%` Single-Rail PVT (`optb_1v2_pvt.json`):** Works natively on `1.14–1.26 V` with zero `1.5 V` overdrive and zero `VAPWR`: clean TM1 VCO `14.088–16.948 GHz` common PVT (`V_CE <= 1.261 V`, `c7→c8` overlap `286 MHz`), overhead-TM2 VCO `15.535–18.376 GHz` (`|gm·Rp| = 2.24` at SS `1.14 V / 125 °C`), `CH1` loopback link `281.0–697.9 mV / 0.778–0.864 UI` (`0/72` err across `25.8G` & `32G` SS/TT/FF, `V_CE <= 1.125 V`, full strip `28.30–44.48 mW`), off-state leakage `0.0431 µA`.
- **Statistical `N = 100` Process + Mismatch Monte Carlo, Real-Bandgap Option A LDO MC & Honest Model Disclosures (`statistical_pda_mc.json`, `opta_asbuilt_ldo_and_corners.json`):**
  - VCO mid `c15`: `100/100` oscillating (`mean 12.870 GHz`, `σ = 123.8 MHz`, `min 12.597`, `max 13.151 GHz`, `max V_CE = 1.200 V`, `min swing = 408.0 mVppd`).
  - RX CTLE DC offset: `mean -0.617 mV`, `σ = 7.536 mV`, `3σ = 22.609 mV`, `max |Vos| = 20.558 mV` (covered by `±35 mV` / `±50 mV` 6-bit sign-magnitude SAR DAC).
  - **As-Built Option A Real-Bandgap LDO `N = 50` MC (`opta_asbuilt_ldo_and_corners.json`):** With the real on-die cascoded bandgap (`VREF_EXT_SEL = 0`, NOT an ideal `1.20 V` reference) and explicit global MOS/HBT/RES corner sampling (`mos_ss/tt/ff_mismatch` across `SS 125 °C / 3.15 V`, `TT 27 °C / 3.25 V`, `FF -40 °C / 3.30 V`), **`V_LDO = 2.4093 V ± 84.73 mV (1σ)`** (`V_BG = 1.0677 V ± 35.50 mV`; ideal-reference schematic baseline was `2.3962 V ± 30.68 mV`). Note IHP `sg13g2_hbt_mod_mismatch.lib` uses a flat `10%` HBT area mismatch (`3.66 mV` `1σ` diff pair).
  - ΔV_BE temp sensor (`sg13_hv_pmos w=8u l=2.5u`): `mean 61.467 mV`, `σ = 0.164 mV`, slope `0.219 mV/°C` (`+6.9%` excess over ideal `0.205 mV/K` from `61.5 mV @ 27 °C`), untrimmed `3σ = 2.25 °C` (`27 °C`) / `2.54 °C` (`125 °C`), multiplicative gain-scale 1-point trimmed `3σ = 0.65 °C` (`125 °C`); off-chip PCB/header junctions carry `2–40 µV/°C` Seebeck thermocouple EMF risk (mitigated by differential `1×`/`10×` toggling).
  - PRBS-31 worst-case PDA (`k = -6..+24 UI`, `250 fs` RJ, `30 mVpp` supply noise): `ch_sr_12db` `1e-12` eye `199.8 mV / 0.665 UI` (`1e-15`: `195.3 mV / 0.651 UI`); `ch_sr_12db_skinf` `1e-12` eye `79.4 mV / 0.715 UI` (`1e-15`: `74.8 mV / 0.700 UI`).

---

## 5. Full-Lane Power & EM/IR Accounting

Measured block power (`27 °C` TT) and `125 °C` DC EM/IR budgets from `si_characterization_summary.json` and `analog_core_signoff.json`:

| Mode (`si_characterization_summary.json` / `analog_core_signoff.json`) | AFE (`mW`) | Clocking (`mW`) | PMA / DFE / Digital (`mW`) | Total Full-Lane PHY (`mW`) | Efficiency (`pJ/bit`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`10.3125 Gb/s` NRZ (`10GbE` QFN)** | `187.3` | `93.3` | `118.0` | `398.6` | `38.65` |
| **`24.0 Gb/s` HDMI 2.2 FRL (`3.3 V` TX)** | `94.5` | `65.3` | `122.0` | `281.8` | `11.74` |
| **`25.78125 Gb/s` NRZ (`25GbE` COB)** | `220.4` | `65.3` | `152.0` | `437.7` | `16.98` |
| **`32.0 Gb/s` NRZ SR (`PCIe5 / JESD204C`)** | `220.4` | `65.3` | `163.0` | `448.7` | `14.02` |
| **`32.0 Gb/s` NRZ LR + 1-Tap Spec DFE (Rev 6.3 `Nx=1`)** | `220.4` | `65.3` | `243.1` | `528.8` | `16.52` |
| **`53.125 Gb/s` PAM-4 SR (`50GbE`)** | `228.4` | `65.3` | `258.0` | `551.7` | `10.38` |

- **Physical `analog_core` Power Grid (`analog_core_signoff.json`):** Total nominal analog core bias = `157.0 mA` / `364.0 mW` (`12.8×` reduction vs Rev 5's `4.67 W` all-CML `64:2` tree); `20 µm` TM2/TM1 grid static IR drop across branches is `0.38–10.21 mV` (`<= 15 mV` gate) and EM utilization is `1.5%–52.3%` (`<= 80%` gate). Top-level `mpw_top` PDN IR drop estimates: `VDD_DIG 5.4 mV`, `VCC_CML 8.9 mV`, `VCC_IO 3.1 mV`, `VCC_TX 4.2 mV`, `VSS 7.6 mV`.

---

## 6. Digital RTL, Strict-OCV (`250 ps / ±5%`) LibreLane PnR, Post-RCX OpenSTA & Gate-Level Simulation (`rtl_gls_pnr_signoff.json`, `optb_hardened_corners.json`)

Both active Phase-1 canary digital cores close `0`-violation timing signoff under **strict `250 ps` clock uncertainty and `±5%` OCV timing derate (`-early 0.95 / -late 1.05`, propagated clocks)** at nominal `1.20 V` corners (`nom_slow_1p08V_125C`, `nom_typ_1p20V_25C`, `nom_fast_1p32V_m40C`) with `TIMING_VIOLATION_CORNERS: ["*"]` (no `1.50 V` overdrive required) and `0 nm` pin drift.

| Metric | Phase-1 Option B `tt_um_sigelink_2x2_canary` (`0x22C4`) | Phase-1 Option A `tt_um_sigelink_canary_2x2_compact` (`0x22C2`) | Archived Exploratory Flagship `sg13g2_serdes_digital_v3_1` (`0x5A3C`) |
| :--- | :---: | :---: | :---: |
| **Die Size (`µm`) / Stdcells / Util.** | `393.6 × 313.74` / **`5,588`** / `84.3%` *(OCV hold-buffered)* | `220.8 × 313.74` / **`4,012`** / `93.3%` *(OCV hold-buffered)* | `1440.0 × 997.92` / `40,990` *(archived MPW study)* |
| **OCV Constraints (`macro.sdc`)** | **`250 ps` unc. / `0.95–1.05` derate (`±5%`)** | **`250 ps` unc. / `0.95–1.05` derate (`±5%`)** | *(archived exploratory — not Phase-1 tapeout)* |
| **Target Period / `1.20 V` Fmax (`SS / TT / FF`, `MHz`)** | `4.00 ns` (`250 MHz`) / **`256.33 / 395.62 / 575.06`** | `4.00 ns` (`250 MHz`) / **`250.78 / 384.00 / 553.06`** | — |
| **SS Setup / FF Hold / SS Recovery Slack (`ns`)** | **`+0.099 / +0.045 / +0.381`** (`0` vio) | **`+0.012 / +0.026 / +0.441`** (`0` vio) | — |
| **Worst Removal Slack `SS / TT / FF` (`ns`)** | **`+0.651 / +0.315 / +0.115`** (`0` vio) | **`+0.502 / +0.212 / +0.045`** (`0` vio) | — |
| **Max Fanout / Slew / Cap / Disconnected** | `0 / 0 / 0 / 0` | `0 / 0 / 0 / 0` | — |
| **Power (`1.20 V`) / Worst IR (`VPWR / VGND`)** | **`16.61 mW`** / **`1.82 / 1.70 mV`** | **`9.17 mW`** / **`1.39 / 7.70 mV`** | — |
| **Magic DRC / KL DRC / LVS / Post-Repair Ant / `TM2`** | `0 / 0 / 0 / 0` / **`0 TM2`** | `0 / 0 / 0 / 0` / **`0 TM2`** | — |
| **Verilator RTL Suite** | **`8/8` (`T1..T8` atomic `ber_latch`)** PASS | `7/7` PASS | `10/10` PASS (`+200 ppm` & `-200 ppm` async) |
| **3-Corner Post-PnR GLS** | **`8/8` (`T1..T8`)** PASS × 3 corners (Icarus 13.0 full `IOPATH` + `11,812` `INTERCONNECT` SDF) | `7/7` PASS × 3 corners (Icarus 13.0 full `IOPATH` + `8,063` `INTERCONNECT` SDF) | *(archived exploratory — not Phase-1 tapeout)* |

---

## 7. Complete Physical GDSII, Strict LVS, Real Extracted BiCMOS RC-PEX & AMS Signoff Matrix

Active devices are listed strictly separately from `ptap1` substrate-tie tiles. Real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors) simulates full Magic RC interconnect networks with blackboxed HBTs/MIMs and openEMS spiral subcircuits directly in `ngspice-47`.

*(Figure omitted from git binary guard: Rebuilt Analog Core and Compact Orthogonal MPW Die GDSII Polygons — `figures/fig3_analog_rf_gds_layout.png`)*

*(Figure omitted from git binary guard: Official-Template Tiny Tapeout Option A and Option B Top GDSII Polygons — `figures/fig5_tt_2x2_canary_floorplan.png`)*

| Physical Deliverable (`layout/`) | Dimensions (`µm`) / Area | Device Census *(Active vs `ptap1`)* | Main DRC | `antenna.drc` | `density.drc` | Strict LVS (`allow_unmatched_ports=false`) | As-Built CDL / Real Extracted BiCMOS RC-PEX / AMS |
| :--- | :---: | :--- | :---: | :---: | :---: | :--- | :--- |
| **`sg13g2_hsio_gssg_padring_tile.gds`** (`100 µm` GSSG, 3 tiles) | `1552.00 × 326.00` (`512 × 326`/tile) | Pure passive bridged-T (`6× ind3`, `3× 4800 µm` RC clamp + `nmoscl_4`, `0` HBT, `0.0 µm` IND crossing) | `0` | `0` | `0` (`filler.py` test frame) | Deep Match (`4/4` cells) | Synced to `0.75 µm` `openems_3d_em_signoff.json` (`S11 = -22.77 dB @ 16G`) |
| **`sg13g2_hsio_c4_padring_tile.gds`** (`130 µm` C4 Flip-Chip) | `1552.00 × 331.00` (`512 × 331`/tile) | `12` C4 bumps (`Padb.a–f = 0` w/ `55 µm` EdgeSeal), pure passive bridged-T + RC clamp | `0` | `0` | — | Deep Match (`4/4` cells) | Synced to `analog_core_signoff.json` (`C4 ERL = 15.38 dB` `32G` / `15.43 dB` `53G`) |
| **`sg13g2_serdes_analog_core.gds`** | `2615.68 × 2214.27` (`5.792 mm²`) | `1,920` active devices + `798` `ptap1` (`86` ports, **`16` active subcells**) | `0` | `0` | — | Deep Match (`21/21` cells incl. C4) | `5/5` subcell CDLs live `ngspice-47` (`319.6 mV` `32G` CDL eye); **real full-RC PEX baseline (`0` Magic err):** `R_term_eff = 56.29 Ω`, VCO `8.997–10.086 GHz`, CTLE `+1.86 dB`, `32G` eye `0.0 mV` worst-case *(motivates next-pass core compaction)* |
| **`tt_canary_optB_4x2_analog.gds`** | `438.79 × 297.30` (`0.13045 mm²`) | `682` active/passive (`496` LV MOS, `50` `npn13G2` — 4-stage CML `/16`, `136` passives), `0 TM2`, `0 TGO`, `3,154.97 µm²` MIM (`1.81%`), **`0.0 µm²` halo intrusion** | **`0`** *(maximal)* | `0` | — | Flat `-rd no_simplify=true` Match (`68` ports, `0` floating) | **`18/18` + `optb_hardened_corners.json` PASS:** real RC-PEX (`0` Magic err, `675 R / 886 C = 7.87 pF`): `12.94–16.72 GHz` clean / `13.89–17.61 GHz` ovtm2; `6/6` `SS 125 °C / 1.14 V + ×1.58 R` exact `/128.0`; `FF -40 °C + +25% Q` @ `0.5 ps` `max V_CE = 1.298 V`; off `0.218 µA` |
| **`tt_canary_optA_2x2_analog.gds`** | `195.16 × 311.64` (`0.06082 mm²`) | `1,050` active/passive (`470` MOS, `254` `npn13G2`, **`0` `npn13G2v`**, `326` passives), `0 TM2`, `13,404.58 µm²` MIM (`7.67%`), **`0.0 µm²` halo intrusion** | **`0`** *(maximal)* | `0` | — | Flat `-rd no_simplify=true` Match (`69` ports, `0` floating) | **`16/16` + `opta_asbuilt_ldo_and_corners.json` PASS:** `12/12` LDO Middlebrook `PM >= 83.5°`, `18–22 µs` `2 nH` step `-1.38%/+0.49%`, direct PSRR `38.3 dB @ 10 kHz`, `N=50` real-BG global-MOS MC `2.409 V ± 84.7 mV`; real RC-PEX (`488 R / 2,406 C = 22.63 pF`): `13.98–16.74 GHz` clean / `15.21–17.94 GHz` ovtm2; `SS125` PASS; `FF +25% Q` @ `0.5 ps` `max V_CE = 1.301 V` (`Δf = 0.078%`); off `0.023 µA` |
| **`tt_um_sigelink_digital_4x2_top.gds`** *(Phase-1 Option B, `0x22C4`)* | `854.40 × 313.74` (`0.26806 mm²`) | `61,238` active/passive (`61,046` MOS, `50` BJT, `142` passives) + `595` `ptap1`; `45` ports (`0` rogue, `0 VAPWR`, `0 ua[]`, `0 TM2`, `0 TGO`) | **`0`** *(maximal)* | `0` | — | Flat `-rd no_simplify=true` Match (`precheck_pin_check` PASS) | Unified Icarus AMS smoke + live `IverilogPipeTransport` (`289` xfers) PASS (`0x22C4`) · **Phase-1 GO** |
| **`tt_um_sigelink_analog_2x2_top.gds`** *(Phase-1 Option A, `0x22C2`)* | `419.52 × 313.74` (`0.13162 mm²`) | `36,284` active/passive (`35,694` MOS, `254` BJT, `0` `npn13G2v`) + `539` `ptap1`; `54` ports (`0` rogue, `8 ua[]`, `<=3.30 V` `VAPWR`, `0 TM2`) | **`0`** *(maximal)* | `0` | — | Flat `-rd no_simplify=true` Match (`precheck_pin_check` PASS) | Unified Icarus AMS smoke + live `IverilogPipeTransport` (`417` xfers) PASS (`0x22C2`) · **Phase-1 OpenMPW GO** |
| **`sigelink_ultra_mpw_top.gds`** *(Archived Exploratory Die, `0x5A3C`)* | `3200.0 × 4400.0` (`14.08 mm²`) | Orthogonal padring (`20` dig IO + `14` analog PWR North, RF S/E/W + 6 test structures), `28` top ports (`0` rogue), `3,405,049` fill shapes (`0` overlaps) | `0` *(filled)* | `0` *(filled)* | `0` *(filled)* | Deep Match `87,983/87,983` *(pre-fill excl. sealring; see §8.4)* | Archived exploratory study (not pursued for Phase-1 tapeout) |

---

## 8. Explicit Engineering Caveats, Verification Limits & Silicon Roadmap

### 8.1 Tiny Tapeout IHP Platform Reality (`M2 P0-13` / `P1-13`)
- Official `tt-support-tools` (`precheck/tech_data.py`) raises `NotImplementedError` for `uses_vapwr` on `ihp-sg13g2` (`tt_ihp_wrapper.v` does not expose a dedicated `3.3 V` analog supply pad, and the standard QFN breakout ties `VAA_ANALOG` to ground).
- `ttihp26b` closed on `2026-09-21`, and `ttihp27a` uses the CMOS-only `ihp-sg13cmos5l` process (no SiGe HBTs, no MIM capacitors, no `TopMetal2`).
- Consequently, **Option B (`854.40 × 313.74 µm`, SPI ID `0x22C4`)** is engineered strictly for single-rail `1.20 V` `VDPWR` (`0 VAPWR`, `0 ua[]`, `0 TopMetal2`, `0 ThickGateOx`) and still requires either a confirmed SG13G2 BiCMOS shuttle with HBT/MIM layer whitelisting or placement onto an IHP OpenMPW canary mini-die. **Option A (`419.52 × 313.74 µm`, SPI ID `0x22C2`)** requires an IHP OpenMPW die or a custom-`3.3 V` BiCMOS shuttle.

### 8.2 Real Extracted BiCMOS RC-PEX Closure & Next-Pass MPW Physical Layout Scope
- **Phase-1 Silicon Canaries — Real BiCMOS RC-PEX Closed (`tt_asbuilt_cdl_pex_ams_signoff.json`):** Using the portable real BiCMOS RC PEX engine (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors, blackboxing `npn13G2`/`cap_cmim`/`cap_rfcmim` and stitching `openEMS` spirals while preserving Magic's full extracted R/C interconnect network), both **Option B** (`18/18` gates PASS, `12.865–16.587 GHz` clean / `13.810–17.373 GHz` ovtm2, `681 R / 894 C = 7.65 pF`) and **Option A** (`16/16` gates PASS, `13.270–16.654 GHz` clean / `14.281–17.855 GHz` ovtm2, `451 R / 2,515 C = 23.52 pF`, `0.0 µm²` halo intrusion) close full-RC post-layout signoff cleanly.
- **MPW Full-Die — Honest Uncompacted Real RC-PEX Baseline (`mpw_asbuilt_cdl_pex_ams_signoff.json`):** Running the same real extracted BiCMOS RC-PEX engine (`0` Magic errors) on the current uncompacted `sg13g2_serdes_analog_core` (`5.792 mm²`, procedural M3/M4 macro routing) establishes a transparent pre-compaction baseline: `tx_pmux_dualmode_v5` converges across all 5 states with procedural M3 routing raising `R_term_eff` to `56.29 Ω` (`+6.29 Ω` above `50 Ω`, max `Rpex = 48.87 Ω`), `lc_vco_2f0_mid_v5` shifts to `8.997–10.086 GHz` (`-36.13%` vs CDL), `rx_ctle_ch_v5` retains `8.01 dB` DC gain with `+1.86 dB` peaking (vs `+6.84 dB` CDL), and the `32G` full-RC PEX worst-case eye collapses to `0.0 mV` (`192.6 mV` mean differential separation).
- **Next-Pass MPW Physical Layout Rework (In Progress):** Prior to commercial MPW fabrication, the next layout pass will: (1) compact `analog_core` M3/M4 RF interconnects into hand-compacted `MY`-symmetric `M5`/`TM1` routing to close full-RC MPW eye/VCO/termination signoff, (2) integrate fixed `tx_pma_8to1_v5` FFE main-tap alignment and 128-code unary PI replacing `cml_pi_4quad_v5`, (3) integrate the SPICE-verified `low`/`high` VCO tanks, SI blocks (`tx_slew_cap2_v5`, `dcc_hr_v5`, `Xc_nb1`, `lin_hi`, `47.22 Ω` `rterm_50_v5`, `Nx=1 w_h1=3.2u` DFE, 2D EOM, PAM-4), and dedicated `EN_HDMI` CSR, (4) fix the PCS/PMA gearbox & RX word-clock architecture + unified 128b Clause 49 bit-slipper, and (5) shorten RX/`EXT_CLK` RF launches to `<= 150 µm` with closed real BiCMOS RC-PEX across all **`16` active subcells**.

### 8.3 ESD Modeling Scope & First-Silicon Handling
- Foundry small-signal ESD models (`diodevdd_2kv`, `diodevss_2kv`, `nmoscl_4`) in `sg13g2_esd.lib` are **not TLP-calibrated for high-current snapback or thermal second breakdown**.
- While `100 ns` transient TLP simulations (`±0.33 A` to `±1.33 A`) and `3 A` CDM simulations pass voltage/current SOA limits, all custom RF pads on first silicon should be handled as **`≥ 500 V` HBM ESD-sensitive devices** until on-die TLP test-structure measurements (included on the MPW South edge) validate high-current clamping characteristics. Standard foundry `sg13g2_io` cells protect all low-speed digital/SPI pins.

### 8.4 MPW Top-Level Filled GDS vs Pre-Fill LVS Scope
- Main DRC (`0`), Antenna DRC (`0`), Density DRC (`0`), and automated geometric Fill/Sealring isolation (`0` overlaps to drawing or `NoMetFiller` across `3,405,049` fill polygons; `0` sealring-to-circuit overlaps) were verified on the **final filled** `sigelink_ultra_mpw_top.gds`.
- Strict Deep LVS (`allow_unmatched_ports=false`, `87,983/87,983` subcircuits matched, `0` mismatched, `0` skipped) was executed on the **pre-fill** GDS (`sigelink_ultra_mpw_top_unfilled.gds`) with the isolated mechanical `sealring` excluded. This works around a known IHP PDK LVS deck bug (`cap_derivations.lvs:45` where `ptap.extents` omits `.not(edgeseal_drw)`).

### 8.5 Gate-Level Simulation (GLS) Scope
- Icarus Verilog `13.0` runs full `IOPATH` + `INTERCONNECT` SDF back-annotated gate-level simulations on Option A (`6,663` interconnects, `7/7` PASS across 3 corners) and Option B (`10,790` interconnects, `8/8` `T1..T8` PASS across 3 corners), but Icarus Verilog `13.0` treats `$setuphold` and `$recrem` timing checks as no-ops.
- For Flagship `v3.1` (`40,990` stdcells, `84,028` SDF interconnects), post-PnR gate-level equivalence (`10/10` PASS across all 3 corners) was verified on the exact routed netlist (`final/nl/*.nl.v`) in Verilator `5.044 --timing` using corner-specific median DFF `CLK→Q` delays extracted from OpenSTA SDFs (`0.299 / 0.190 / 0.125 ns`).
- Formal setup, hold, recovery, removal (`>= +0.158 ns` across all 3 macros and 3 corners), `max_fanout`, `max_slew`, and `max_cap` signoff across all 3 corners is established by **OpenSTA post-RCX** (`0` violations across every check with `TIMING_VIOLATION_CORNERS: ["*"]`).

### 8.6 Phased Silicon Roadmap
1. **Phase 1 — Hardened Silicon Canaries & Carrier PCB (Active Tapeout — GO):** Fabricate Option B (`1.20 V` single-rail, `0x22C4`) and Option A (derated `<= 3.30 V`, `0x22C2`, `0` `npn13G2v` catchers) on a confirmed SG13G2 BiCMOS shuttle or the planned **4-site `~2.0 × 2.0 mm` IHP OpenMPW combo die** (placing both hardened canaries alongside standalone passive/ESD test structures) to correlate HBT `npn13G2`, TM1 spiral `L`/`Q`, overhead-TM2 impact, VCO bank, LDO, ΔV_BE sensor, and on-die loopback against real RC-PEX (`ngspice-47`) and `<= 0.75 µm` `openEMS`, using the hardened KiCad 8 carrier (`129` BOM items, `0/77` single-pin nets) and live co-sim bring-up CLI (`IverilogPipeTransport`, `<= 10 MHz` SPI cap).
2. **Archived Exploratory Study — Compact Full-Die MPW (`14.08 mm²`, Not Pursued for Tapeout Right Now):** The full-die MPW (`sigelink_ultra_mpw_top`, `0x5A3C`) and flagship schematic SPICE suite remain archived as an exploratory/schematic study only; any future full-PHY tapeout would follow Phase-1 canary silicon correlation.

---

## 9. 5-Model Remediation & Structural De-Risking Closure Matrix

Summary of all P0 defects and structural de-risking items identified across the 5 independent reviews (`reviews/master_5model_triage.md`) and their Rev 6.3 closure status:

| ID | Issue Summary | Rev 6.3 Resolution & Quantitative Closure Evidence | Verification Source |
| :--- | :--- | :--- | :--- |
| **P0-A1** | SPICE ≠ Layout CDL divergence & `allow_unmatched_ports=true` LVS | Single-source `spice/canonical_params.json`; `allow_unmatched_ports=false` enforced on every cell/assembly; `5` MPW subcell CDLs & both full TT analog CDLs simulated unmodified in `ngspice-47` | `tt_asbuilt_cdl_pex_ams_signoff.json`, `mpw_asbuilt_cdl_pex_ams_signoff.json` |
| **P0-A2** | HDMI `npn13G2v` `ICMAX` & `BV_CEO` violations + ideal `VCAS_HV` | Scaled to `4×(Nx=4, le=5.0u)` (`40 mA` `ICMAX`), internal `VCC_TX`-tracking `VCAS_HV`; `6/6` HDMI PVT `V_CE(13G2v) <= 1.838 V`, `IC <= 71.3% ICMAX`, off-state back-drive `0.088 µA` | `post_em_signoff.json`, `tx_ffe_dac_signoff.json` |
| **P0-A3** | RX CTLE Stage-1 saturation (`V_CE=0.29 V`, `V_BC=+0.61 V`) | Re-biased DC-coupled CB-CTLE; `9/9` PVT quiescent `V_CE = 0.863–0.955 V`, `V_BC = -0.088 .. -0.038 V`; as-built CDL `V_CE=0.9085 V`, `V_BC=-0.0482 V` | `post_em_signoff.json`, `mpw_asbuilt_cdl_pex_ams_signoff.json` |
| **P0-A4** | VCO band holes, `3 mV` `BV_CEO` margin, weak SS tail | 5-bit true binary `cap_rfcmim` bank (`min overlap 219.9%`), continuous `10.0–18.0 GHz` coverage (`0` holes), `24/24` PVT `V_CE <= 1.272 V`, `|gm·Rp| >= 2.03` even at `-20% L / -30% Q`, `100/100` MC PASS | `post_em_signoff.json`, `statistical_pda_mc.json` |
| **P0-A5** | Misstated `rppd` values, non-constant-R T-coil, `115 µm` `IND` crossing | All `rppd` `.op`-verified (`47.22 Ω` bare → `99.88 Ω` diff pad TDR); true constant-R bridged-T with straight `8 µm` TM2 feed (`0.00 µm` IND crossing); 3-plane `S11/S22` & `ERL = 15.38 dB` reported | `post_em_signoff.json`, `rev63_si_polish.json`, `si_characterization_summary.json` |
| **P0-A6 / P0-14** | Ideal ESD clamp, thin-oxide rupture, failing LDO & floating `VREF_INT` | Foundry `esd_rc_rail_clamp_v5` (`4800 µm` HV-NMOS + `nmoscl_4`) + `24 µm` `rppd` in `100 ns` TLP (`v_lv_max = 0.155 V`, `v_be >= -0.845 V`, `I_B = 1.40 mA`); LDO `PM >= 104.7°`, `1.02 µs` soft-start, `0 V` floating-VREF failsafe, `2.519 V` absolute OVP clamp | `rev53_esd_div16_closure.json`, `rev3_physical_realism.json`, `rev4_canary_fixes.json` |
| **P0-A7** | Non-functional TT analog strips, `1.5 V` overdrive, `35 mA` off drain | Rebuilt 1:1 with `tt_2x2_canary_analog.sp`, legal `>= 7 µm` `rfcmim`, `0.0 µm²`-clean `NoMetFiller` halo, wide `M5/TM1` power buses; Opt B works natively at `1.20 V ± 5%` (`0.196 µA` off); Opt A `8.88 µA` off; real BiCMOS RC-PEX (`0` Magic err) PASS (`18/18` OptB + `16/16` OptA) | `optb_1v2_pvt.json`, `tt_canary_analog_signoff.json`, `tt_asbuilt_cdl_pex_ams_signoff.json` |
| **P0-D1 / P1-15** | RTL CDC/MASH/BER/SAR/Mode-3/clock-glitch/CSR-alias bugs | Fixed all RTL bugs across all 3 cores, removed duplicate `pnr/` Verilog, added `128b` 2×-interleaved PCS (`32G @ 250 MHz`), direct SPI-domain `ext_clk_mux_en`, CSR overrides, de-aliased `ber_latch` (`T1..T8` atomic rollover on OptB) | `rtl_gls_pnr_signoff.json`, `doc_rtl_cdl_consistency.json` |
| **P0-D2** | PnR SS setup/recovery failures, `66.9 mV` IR drop, `max_fanout`, typ-only waiver | All 3 cores closed at nominal `1.20 V` with `TIMING_VIOLATION_CORNERS=["*"]`: `0` setup/hold/recovery/removal (`rem >= +0.158 ns`)/fanout/slew/cap, `1.41–3.68 mV` VPWR/VGND IR, `<= 77.4%` util, `0` DRC/LVS/Ant | `rtl_gls_pnr_signoff.json` |
| **P0-P1 / P0-13** | Wrong TT outlines, `0` DEF pins, MY-flip, rogue ports, `VAPWR` platform reality | Built against official TT DEFs (`854.40 × 313.74` Opt B, `419.52 × 313.74` Opt A), `R0`, `0` rogue ports, `precheck_pin_check` PASS, `0` DRC/Ant/TM2, strict flat LVS Match; platform reality explicitly documented (§8.1) | `tt_top_assemblies_signoff.json`, `doc_rtl_cdl_consistency.json` |
| **P0-P2** | Failed MPW LVS, `723` dangling ports, `4.67 W` EM failure, `52.8 mm²` die | Re-architected `analog_core` (`5.792 mm²`, `364 mW`, `<= 10.2 mV` IR, `<= 52.3%` EM) & orthogonal `14.08 mm²` MPW die (`28` top ports, `0` rogue, `>= 1,086 µm` TX↔VCO); `0` DRC/Ant/Density/fill-overlap on filled GDS, `87,983/87,983` LVS Match | `analog_core_signoff.json`, `mpw_top_signoff.json` |
| **P0-E1 / P1-18** | Eval handbook RTL/CDL mismatches & PCB/BOM bugs | Automated `verify_doc_rtl_cdl_consistency.py` (`13/13` PASS); KiCad 8 4-layer carrier + PCB/BOM defects (`+5 V` `AD5270`, `BAV199`, `LMH6702`, `ADS127L11` `2:1` divider, `100 mA` `LT3045`, chuck RTD, MPW probe/loopback plan) closed | `doc_rtl_cdl_consistency.json`, `docs/tt_2x2_eval_board_design.md` |
| **S1–S5 / S12** | Structural de-risking (PEX, EM `PML_8` + TM2 overhead, substrate/PDN, `N=100` MC, unified AMS) | Real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic err) closed on OptB (`18/18`) & OptA (`16/16`) + honest uncompacted MPW baseline logged; `<= 0.75 µm` `openEMS PML_8` across all 5 structures + TT TM2 overhead + 3D coil coupling; `pma_lb_en` loopback + `N=100` MC; unified AMS smoke PASS on Opt A, Opt B, and MPW | `openems_3d_em_signoff.json`, `openems_coil_coupling.json`, `statistical_pda_mc.json`, `tt/mpw_asbuilt_cdl_pex_ams_signoff.json` |
