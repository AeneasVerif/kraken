# `SiGeLink-Ultra` (IHP SG13G2 Rev 6.5): Signal-Integrity & JSSC/Datasheet Characterization Report *(Archived Exploratory Schematic Study)*

*Complete 12-category, 7-figure pre-silicon signal-integrity and datasheet characterization of the **SiGeLink-Ultra** flagship schematic SPICE library (`spice/sg13g2_serdes_v5_ultra.sp`) on **IHP SG13G2** (130 nm SiGe:C BiCMOS: VBIC `npn13G2`/`npn13G2v`, PSP 103.6 OSDI `sg13_lv`/`sg13_hv`, `r3_cmc` OSDI `rppd`/`rhigh`/`rsil`, `cap_rfcmim`/`cap_cmim`, `diodevdd_2kv`/`diodevss_2kv`/`nmoscl_4`, broadband 2–36 GHz `<= 0.75 µm` `openEMS PML_8` RLCK models + finalized `openems_coil_coupling.json`, Rev 6.3 SI polish `rev63_si_polish.json`, and RTL-exact `sg13g2_serdes_digital_v3_1.v` + `sg13g2_fracn_mash_pll.v`). Every waveform, histogram, contour, shmoo cell, and table value in this document is computed directly from live `ngspice-47`, 3D full-wave `openEMS`, and cycle-accurate RTL/stochastic simulations and matches `sim/results/si_characterization_summary.json` (`44.4 KiB`, `0 NaN/Inf`) verbatim. **Scope note:** This report documents the archived exploratory full-PHY schematic/SPICE study (not pursued for tapeout right now). Active Phase-1 tapeout deliverables are the hardened Option B (`4×2`, `1.20 V`, `0x22C4`) and Option A (`2×2`, `<= 3.30 V`, `0x22C2`) silicon canaries, hardened KiCad 8 eval carrier PCB (`129` BOM items, `0/77` single-pin nets), and live co-sim bring-up CLI documented in [sigelink_ultra_signoff_report.md](sigelink_ultra_signoff_report.md) and [tt_2x2_eval_board_design.md](tt_2x2_eval_board_design.md).*

> [!IMPORTANT]
> **Executive Rev 6.4 Schematic SI & IEEE/PCIe Compliance Highlights (`si_characterization_summary.json` & `rev63_si_polish.json`):**
> - **99.9 Ω Centered TDR, Broadband RL & IEEE 802.3cd ERL (Fig. 1):** Trimmed `rterm_50_v5` (`47.22 Ω` bare; SPICE-verified, pending MPW layout integration) centers the pad-plane differential TDR at **`99.88 Ω`** (`99.80 Ω` transient settled, **`91.24–108.36 Ω`** inside `100 ± 10%` across `res_bcs/typ/wcs`), lifting C4 **Effective Return Loss (`ERL`)** to **`15.38 dB` (`32G` NRZ) / `15.43 dB` (`53G` PAM-4)** (`14.81–16.09 dB` across `±10%` R; dual-parallel `150 pH / 30 fF` COB wedge-bond trim reaches **`15.66 dB`**), holding RX `$S_{dd11} = -19.38 / -21.27\text{ dB}$` and TX `$S_{dd22} = -18.74 / -21.88\text{ dB}$` at `16 / 28 GHz`, with `N = 100` MC TX `$S_{cd21} = -52.06 \pm 5.81\text{ dB}$` (`-48.44 dB` broadband RMS).
> - **Multi-Thousand-UI `.trannoise` Persistence Eyes (Fig. 2, `12,672` total UI, `0` empirical errors):** `10.3125 Gb/s` QFN-64 (`1.8 nH / 300 fF`): **`299.0 mV / 0.885 UI`** (`1e-12`); `25.78125 Gb/s` COB: **`295.0 mV / 0.781 UI`**; `32.0 Gb/s` causal `√f+f` (`ch_sr_12db_skinf`, `-18.84 dB @ 16G`): **`189.9 mV / 0.740 UI`**; `32.0 Gb/s` `-22 dB` LR + 1-Tap Speculative DFE: **`114.4 mV / 0.688 UI`**; `24.0 Gb/s` `3.3 V` HDMI 2.2 FRL: **`857.8 mV / 0.854 UI`**; `53.125 Gb/s` (`26.5625 GBd`) `50GbE` 3-Eye PAM-4: **`RLM = 0.9778`**, **`VEC = 7.25 dB`**, **`RX SNDR = 23.89 dB`**, **`COM = 5.40 dB`**, `1e-12` eyes `[37.4, 37.4, 47.6] mV`.
> - **Rev 6.3/6.4 Jitter & Bathtub Closure (`dcc_hr_v5` + CH-LA TAS Noise Trim, Fig. 3):** Analog half-rate DCC (`dcc_hr_v5`, SPICE-verified pending MPW layout integration) suppresses `±2.0 ps` DCD by `13.3×–66.7×` to **`≤ 0.15 ps`**, while `Xc_nb1` trims CH-LA `35–60 GHz` OOB noise `-8.8%` (`2.874 mV_rms` TT vs `3.026 mV_rms` Rev 6.2). The **primary live 4-mechanism `.trannoise` measurement** (`si_characterization_summary.json`) yields RX-slicer **`TJ @ 10^-12 = 11.705 ps` (`0.375 UI`)** with `DJ_pp` reduced `6.3×` (`3.67 → 0.578 ps`), horizontal `EW = 0.625 UI` (`19.5 ps`), and vertical `EH @ 10^-12 = 163.0 mV`; the separate **analytical DCC-adjusted estimate** (`rev63_si_polish.json`, adjusting the Rev 6.2 `12.85 ps` baseline for residual DCD and OOB noise) projects **`9.07 ps` (`0.290 UI`)**.
> - **Rev 6.3/6.4 4-Bit TX FFE, 2-Bit `slew_cfg[1:0]`, Clock-Squaring & Soft-Ramp SOA (Fig. 4):** Clock-crossing squaring limiter reduces the `5 GHz` (`10G` flat-`1`) PMUX crossing notch by **`-42.7%`** (`182.6 → 104.7 mV`); internal 2-bit pre-driver **`slew_cfg[1:0] = 00/01/10/11`** (`tx_slew_cap2_v5`, SPICE-verified pending MPW layout integration) adjusts C4 `t_20-80` across **`9.73 / 39.78 / 100.62 / 129.51 ps`** with **`0.0 fF` added at `00`**, reducing QFN-64 overshoot **`-100%`** (`2.76% → 0.0%`) and `0.25 nH` mutual-L crosstalk **`-75.8%`** (`25.85 → 6.25 mV_pk`); `1-LSB/word` (`4 ns/step`) soft preset stepping lowers worst-case `FF / -40 °C` dynamic `V_CE` by **`-102 mV`** (`1.386 → 1.284 V < 1.30 V`); TX `$S_{dd22}$` invariance spans **`-16.86 .. -20.41 dB @ 16G`** (`max |ΔΓ| = 0.0482`), with PAM-4 `RLM = 0.977–0.998` & `SNDR = 48.5–51.3 dB`.
> - **Sub-LSB 128-Code PI, `219 fs` 3rd-Order RC Frac-N PLL, High-Linearity `lin_hi` CTLE, `-76.7 mW` `Nx=1` DFE (`w_h1=3.2u`, `0/54` err) & ESD Base Ammeter (Figs. 5–7):** Schematic `cml_pi_iq_v5` achieves **`max |DNL| = 0.246 LSB (< 0.50)`** and **`max |INL| = 0.707 LSB (< 1.00)`** across 128 codes (`357.72°` monotonic, Python-computed weights; 32-code Q0 integer thermometer `cml_pi_iq_unary_v5`: `0.459 / 0.629 LSB`); 3rd-order passive RC `pll_cp_lpf_v5` (`f_p3 ≈ 10.5 MHz`, `PM = 56.5°`, as-built in `analog_core`) reduces Frac-N RJ **`301 → 219 fs`** (`32GFC 14.025 GHz` mapped to `high_v5`, `+409 MHz` margin); `lin_hi = 1.2` RX CTLE (`IP1dB = 965.4–992.8 mVppd`, `RLM = 0.968–0.982 @ 800 mVppd`, `19.54 ps` `1–20 GHz` group delay) and `Nx = 1` speculative DFE (`w_h1 = 3.2 µm`, `0/54` LR bit errors, `265.3 / 269.3 mV` eye margin, `-76.73 mW` / `-48.9%`) are SPICE-verified pending MPW layout integration; and `+1.33 A` (`+2 kV` HBM) zero-ohm base ammeter simulation shows **`I_B(Xq_ct1) = 1.40 mA` plateau / `3.14 mA` peak (`< 20 mA`)** under foundry small-signal ESD models (see [sigelink_ultra_signoff_report.md](sigelink_ultra_signoff_report.md) §8.3).

---

## 1. Standards Figure-of-Merit (FOM) Summary Table (`SNDR`, `COM`, `VEC`, `ERL`, `$S_{cd21}$`, PI, PLL)

| Standard Metric / Compliance Parameter | Measured SiGeLink-Ultra Rev 6.3 | IEEE 802.3cd/ck / PCIe 5/6 Target | Margin & Test Plane |
| :--- | :---: | :---: | :--- |
| **Pad-Plane Differential TDR (`rterm_50_v5 = 47.22 Ω`)** | **`99.88 Ω` typ** (`99.80 Ω` tran)<br>**`91.24–108.36 Ω`** (`±10%` `res_bcs/wcs`) | `100 Ω ± 10%` (`90–110 Ω`) | **Dead-center (`-0.12%`)**; 100% inside band across `±10%` R |
| **Effective Return Loss (`ERL`, `32G` NRZ / `53G` PAM-4)** | **`15.38 dB` / `15.43 dB`** (C4 typ)<br>`14.81–16.09 dB` (`±10%` R)<br>**`15.66 dB`** (Dual-COB `150 pH/30 fF`) | `≥ 11.0 dB` (IEEE 802.3cd/ck)<br>`≥ 10.0 dB` (COB host) | **`+4.38 dB`** C4 typ (`+10.80 dB` over uncomp `4.58 dB` pad!) |
| **Broadband RX `$S_{dd11}$` / TX `$S_{dd22}$` (`16 / 28 / 40 GHz`)** | RX C4: **`-19.38 / -21.27 / -15.34 dB`**<br>TX C4: **`-18.74 / -21.88 / -21.06 dB`** | `≤ -8.5 / -5.0 / -3.5 dB` | **`≥ 10.2 dB`** margin at `16 GHz`; `≥ 11.8 dB` at `40 GHz` |
| **TX Diff-to-Common Conversion `$S_{cd21}$` (`16 GHz`)** | **`-48.44 dB`** RMS (`N = 24`)<br>**`-52.06 ± 5.81 dB`** (`N = 100`, worst `-39.24 dB`) | `≤ -14.0 dB` @ `16 GHz` | **`> 25 dB`** worst-case MC margin |
| **PAM-4 `53.125 Gb/s` TX Linear-Pulse-Fit `SNDR` (TP0a)** | **`51.32 dB`** (`0 dB` flat `0/A/0`)<br>**`48.50 dB`** (`-6 dB` DE `3/A/6`) | `≥ 31.0 dB` (IEEE 802.3bs/cd) | **`+17.5 .. +20.3 dB`** across all TX FFE presets |
| **PAM-4 `53.125 Gb/s` RX Linear Eye `SNDR` / `VEC` / `COM` / `RLM`** | **`SNDR = 23.89 dB`**, **`VEC = 7.25 dB`**, **`COM = 5.40 dB`**, **`RLM = 0.9778`** | `VEC ≤ 9.0–12.0 dB`, `COM ≥ 3.0 dB`, `RLM ≥ 0.92` | **`+2.40 dB` COM**, **`+1.75 dB` VEC**, **`+0.058` RLM** (`N = 2,112` sym) |
| **RX High-Linearity `lin_hi = 1.2` Overload (`IP1dB` / `RLM`)** | **`IP1dB = 965.4 mVppd`** (bare) / **`992.8 mVppd`** (w/ C4 pad); **`RLM = 0.9815`** (bare) / `0.9679` (pad) @ `800 mVppd` | `≥ 500–800 mVppd` short-cable PAM-4 (`RLM ≥ 0.92`) | **`+280–309 mVppd`** `IP1dB` boost over standard `eq_lo` (`684 mVppd`) |
| **128-Code Quadrature PI @ `16.0 GHz` (`DNL` / `INL`)** | **`0.246 / 0.707 LSB`** (`cml_pi_iq_v5`)<br>**`0.459 / 0.629 LSB`** (`cml_pi_iq_unary_v5`, 32 Q0 codes) | `|DNL| < 0.50`, `|INL| < 1.00 LSB` | Strictly monotonic (`357.72°` span; Python sin/cos weights; SPICE-verified, pending MPW layout integration) |
| **Closed-Loop PLL Integrated RJ (`10 kHz – 100 MHz`)** | **`193.0 fs`** (Int-N `4 MHz`)<br>**`219.0 fs`** (Frac-N 3rd-RC `0.89 MHz`, `PM = 56.5°`) | `≤ 250–300 fs_rms` | **`-82 fs`** Frac-N improvement vs Rev 6.2 (`301 fs`; 3rd-RC LPF as-built in `analog_core`) |

### 1.1 Schematic-vs-As-Built-GDS Feature Matrix & MPW Status

Because Figures 1–7 evaluate the flagship schematic SPICE library (`spice/sg13g2_serdes_v5_ultra.sp`) with `openEMS PML_8` broadband EM subcircuits, the table below explicitly separates features already built in Rev 6.4 GDS/CDL (`16` active subcells in `sg13g2_serdes_analog_core.gds`) from SPICE-verified blocks pending MPW layout integration. **MPW Full-Die Status:** *MPW core & gearbox rework in progress (next-pass MPW physical layout scope).*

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
| **Passive Bridged-T GSSG & C4 Pads, TT Opt A/B Canaries, Digital `v3.1` 128b PCS** | **As-Built in GDS/CDL (Rev 6.4)** | `0` DRC/Ant/Density/fill-overlap, strict LVS match, `0` STA violations; real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic err) closed on OptB (`18/18`) & OptA (`16/16`), with honest uncompacted MPW baseline logged. |

---

## 2. Differential TDR ($Z_{\text{diff}}(t)$), Broadband S-Parameters (`0.5–50 GHz`), Transfer/Group Delay, `$S_{cd21}$`, & Exact IEEE `ERL`

> **Figure (reproducible via `./scripts/reproduce_all.sh --si` → `docs/figures/fig_si_1_tdr_sparam_erl.png`):** *Figure 1: Rev 6.3 Differential TDR (99.9 Ohm Centered), Broadband S-Parameters, Transfer/Group Delay, S_cd21 MC, and IEEE 802.3cd ERL.*

In Rev 6.3, `rterm_50_v5` was trimmed to `47.22 Ω` bare so that in series with the exact `openEMS PML_8` T-coil metal resistance (`2.37 Ω`) and package bond resistance (`0.35 Ω`), the pad-plane differential TDR lands dead-on **`99.88 Ω`** (`99.80 Ω` transient settled) and remains strictly inside **`100 Ω ± 10%`** (`91.24–108.36 Ω`) across `res_bcs / res_typ / res_wcs`:

| Launch Configuration / Corner (Rev 6.3 Live `ngspice-47`) | TDR $Z_{\text{diff}}$ Range (`Ω`) | Settled DC $Z_{\text{diff}}$ (`Ω`) | Peak `$|\rho|$` | RX `$S_{dd11}$` `16 / 28 / 40 GHz` (`dB`) | IEEE `ERL` `10.3G / 32G / PAM-4` (`dB`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Uncompensated Pad + ESD (C4 `40 pH / 20 fF`)** | `51.4 – 100.0` | `95.1` | `0.3208` | `-8.32 / -5.35 / -4.23` | `4.83 / 4.58 / 4.31` *(FAIL)* |
| **Bridged T-Coil C4 (`res_typ`)** ★ | **`84.5 – 100.9`** | **`99.8`** | **`0.0843`** | **`-19.38 / -21.27 / -15.34`** | **`15.79 / 15.38 / 15.43`** |
| **Bridged T-Coil C4 (`res_bcs`, `-10%` R)** | `81.8 – 100.0` | **`91.2`** | `0.1003` | `-21.08 / -23.03 / -15.70` | **`16.27 / 16.09 / 16.12`** |
| **Bridged T-Coil C4 (`res_wcs`, `+10%` R)** | `86.9 – 109.2` | **`108.4`** | `0.0699` | `-17.68 / -19.72 / -14.94` | **`15.38 / 14.81 / 14.86`** |
| **Bridged T-Coil Dual-COB (`150 pH / 30 fF` wedge trim)** ★ | **`85.0 – 115.4`** | **`99.8`** | **`0.0810`** | **`-20.25 / -12.72 / -9.70`** | **`16.01 / 15.66 / 15.78`** |
| **Bridged T-Coil Single-COB (`250 pH / 35 fF`)** | `85.7 – 135.7` | `99.8` | `0.1515` | `-15.74 / -8.29 / -6.23` | `12.70 / 10.52 / 11.02` |
| **Bridged T-Coil QFN-64 (`1.8 nH / 300 fF`)** | `43.7 – 224.1` | `99.8` | `0.3915` | `-0.42 / -0.05 / -0.02` (`-11.3 @ 4G`) | `2.22` (`10.3G`) / `-3.63` (`32G`) |

- **COB Packaging Guideline:** While a single `250 pH / 35 fF` COB wire yields `10.52 dB` (`32G` NRZ) / `11.02 dB` (`53G` PAM-4) ERL, **dual-parallel `~150 pH` wedge-bonding (`~30 fF` pad trim)** boosts COB ERL by **`+5.14 dB`** to **`15.66 dB` (`32G` NRZ) / `15.78 dB` (`53G` PAM-4)** (`S_dd11 = -20.25 dB @ 16G`), matching flip-chip C4 performance!
- **Channel + CTLE Dispersion & Group Delay (Fig. 1c):** `ch_sr_12db` loses `-12.90 dB @ 16G` and causal `√f + f` `ch_sr_12db_skinf` loses **`-18.84 dB @ 16G`** (`45.61 ps` `1–20 GHz` group-delay ripple). Rev 6.3 `rx_ctle_ch_v5` (`+5.71 dB` hi-boost / `+4.35 dB` lo-boost; `lin_hi = 1.2` standalone group delay **`19.54 ps`** vs `22.97 ps` `eq_hi`) lifts cascaded `16 GHz` response to `-5.68 dB` and cuts `1–20 GHz` peak-to-peak group delay to **`29.97 ps`**.

---

## 3. Multi-Thousand-UI `.trannoise` Persistence Eyes & Rev 6.3 3-Corner `.noise` Budget

> **Figure (reproducible via `./scripts/reproduce_all.sh --si` → `docs/figures/fig_si_2_persistence_eyes_ber.png`):** *Figure 2: Six-Mode Multi-Thousand-UI ngspice-47 .trannoise Persistence Eyes and Exact 1e-6/1e-9/1e-12 BER Contours.*

### 3.1 Live Rev 6.3 3-Corner Foundry `.noise` Integration (`1 MHz – 50 GHz`, with `Xc_nb1` CH-LA TAS Trim)

| PVT Corner | Linear CTLE Output (`linp - linn`) | Linear Input-Referred | Cherry-Hooper LA Output (`outp - outn`) | CH-LA Input-Referred |
| :--- | :---: | :---: | :---: | :---: |
| **`TT 27 °C` (`2.00 / 2.40 V`)** | **`1.047 mV_rms`** *(was `1.075`)* | `1.459 mV_rms` | **`2.874 mV_rms`** *(was `3.026`)* | `1.777 mV_rms` |
| **`SS 125 °C` (`1.90 / 2.28 V`)** | **`1.135 mV_rms`** *(was `1.177`)* | `1.958 mV_rms` | **`2.427 mV_rms`** *(was `2.575`)* | `2.637 mV_rms` |
| **`FF -40 °C` (`2.10 / 2.52 V`)** | **`0.919 mV_rms`** *(was `0.934`)* | `1.173 mV_rms` | **`2.950 mV_rms`** *(was `3.065`)* | `1.378 mV_rms` |

### 3.2 Six-Mode Multi-Thousand-UI Persistence Eye Summary (`32 × 66 = 2,112` Evaluated UI/Mode, `TRNOISE` + `250 fs` VCO `RJ`)

| Operating Mode | Package & Channel | `N` (`UI` / `sym`) | Empirical Eye (`mV` / Err) | `BER = 10^-6` (`mV` / `UI`) | `BER = 10^-9` (`mV` / `UI`) | **`BER = 10^-12` (`mV` / `UI` / `ps`)** |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **1. `10.3125 Gb/s` NRZ (`10GbE`)** | QFN-64 (`1.8 nH / 300 fF`), `ch_vsr_6db` | `2,112` | `339.6 mV` / `0` | `314.9 / 0.896` | `304.3 / 0.885` | **`299.0 mV / 0.885 UI (85.8 ps)`** |
| **2. `25.78125 Gb/s` NRZ (`25GbE`)** | COB (`0.25 nH / 35 fF`), `ch_sr_12db` | `2,112` | `330.4 mV` / `0` | `310.9 / 0.823` | `300.3 / 0.802` | **`295.0 mV / 0.781 UI (30.3 ps)`** |
| **3. `32.0 Gb/s` NRZ (`PCIe5 / SR`)** | COB (`0.25 nH`), `ch_sr_12db_skinf` (`-18.8 dB`) | `2,112` | `227.0 mV` / `0` | `210.7 / 0.792` | `200.3 / 0.771` | **`189.9 mV / 0.740 UI (23.1 ps)`** |
| **4. `32.0 Gb/s` NRZ LR + 1-Tap DFE** | COB, `-22 dB` `ch_lr_22db` (`h_1 = 32.77 mV`) | `2,112` | `132.4 mV` / `0` | `123.9 / 0.750` | `117.5 / 0.708` | **`114.4 mV / 0.688 UI (21.5 ps)`** |
| **5. `24.0 Gb/s` `3.3 V` HDMI 2.2 FRL** | COB, DC-coupled `50 Ω` to `3.3 V` (`dualmode`) | `2,112` | `882.4 mV` / `0` | `872.8 / 0.885` | `872.8 / 0.865` | **`857.8 mV / 0.854 UI (35.6 ps)`** |
| **6. `53.125 Gb/s` PAM-4 (`50GbE`)** | COB, `ch_sr_12db` (`26.5625 GBd`, Linear CTLE) | `2,112` | `[58.8, 59.0, 66.9] mV` | `[51.1, 51.1, 57.9] mV` | `1e-5: [54.5, 51.1, 61.3]` | **`[37.4, 37.4, 47.6] mV / 0.188 UI`** (`RLM=0.978`, `VEC=7.25 dB`, `COM=5.40 dB`) |

---

## 4. Rev 6.3 4-Mechanism Jitter Decomposition (`dcc_hr_v5` + CH-LA TAS Trim) & Log-BER Bathtubs

> **Figure (reproducible via `./scripts/reproduce_all.sh --si` → `docs/figures/fig_si_3_jitter_hist_bathtub.png`):** *Figure 3: Rev 6.3 4-Mechanism Zero-Crossing Jitter Histograms with dcc_hr_v5 and CH-LA Noise Trim, plus Horizontal/Vertical Log-BER Bathtubs.*

Rev 6.3 introduces two surgical jitter-reduction circuits verified live in `ngspice-47`: (1) **`dcc_hr_v5`** analog half-rate duty-cycle corrector suppressing `±2.0 ps` injected 16 GHz clock DCD by **`13.3×–66.7×`** down to **`max |residual DCD| = 0.15 ps`** (`+2.00 → +0.03 ps`, `-1.99 → -0.15 ps`), and (2) **`Xc_nb1`** (`2.5 × 2.5 µm cap_cmim`) on the Cherry-Hooper TAS differential output trimming `35–60 GHz` out-of-band noise power by **`-8.8%`** (`-1.09 dB` @ `50 GHz`, reducing TT CH-LA `.noise` `3.026 → 2.874 mV_rms`).

| Observation Plane (`32.0 Gb/s` `ch_sr_12db_skinf`, `1 UI = 31.25 ps`) | Crossings (`N`) | `RJ_rms` (`fs`) | `DDJ_pp` (`ps`) | `DCD` (`ps`) | `PJ_pp` (`ps`) | Dual-Dirac `DJ_pp` (`ps`) | **`TJ @ 10^-12` (`ps` / `UI`)** | **`EW @ 10^-12` (`UI` / `ps`)** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **TX-Launch (Rev 6.3, `dcc_hr_v5`)** | `3,042` | `522.3` | `2.161` | `0.114` | `0.004` | `1.921` | **`9.270 ps` (`0.297 UI`)** | **`0.703 UI` (`22.0 ps`)** |
| **RX-Slicer CH-LA (Primary Live 4-Mech `.trannoise`, `si_characterization_summary.json`)** | `2,713` | `790.9` *(incl. `>5b` tail)* | `0.821` | `0.394` | `0.024` | **`0.578`** *(was `3.67`)* | **`11.705 ps` (`0.375 UI`)** | **`0.625 UI` (`19.5 ps`)** |
| **RX-Slicer Analytical DCC-Adjusted Estimate (`rev63_si_polish.json`: `dcc_hr_v5` + TAS trim)** | `±2 ps` → `0.15 ps` | `.noise` `-8.8%` OOB | — | **`≤ 0.15`** | — | `-3.70 ps` DJ delta *(analytical)* | **`9.07 ps` (`0.290 UI`, analytical)** | **`0.710 UI` (`22.2 ps`, analytical)** |
| *Rev 6.2 Pre-DCC Baseline (Reference)* | `2,711` | `652.6` | `2.223` | `1.981` | `0.313` | `3.669` | `12.850 ps` (`0.411 UI`) | `0.589 UI` (`18.4 ps`) |

- **Vertical Voltage Log-BER Bathtub (Fig. 3d):** Evaluated directly at the post-SAR Rev 6.3 Cherry-Hooper LA slicer input (`2.874 mV_rms` TT / `2.950 mV_rms` FF `-40 °C`), the centered vertical opening reaches **`163.0 mV` (`TT`) / `162.0 mV` (`FF`) at `BER = 10^-12`** and **`157.0 mV` at `BER = 10^-15`** (`> 10×` the `±7.5 mV` slicer sensitivity band).

---

## 5. Rev 6.3 4-Bit TX FFE, Clock-Notch Fix, 2-Bit `slew_cfg[1:0]`, Soft Preset Stepping & PAM-4 `RLM`/`SNDR`

> **Figure (reproducible via `./scripts/reproduce_all.sh --si` → `docs/figures/fig_si_4_tx_ffe_presets_swing.png`):** *Figure 4: Rev 6.3 4-Bit Digital TX FFE, Variable Swing, 2-Bit Pre-Driver Slew Control, 1-LSB/Word Soft Preset Stepping, S_dd22 Invariance, and PAM-4 RLM/SNDR.*

### 5.1 Rev 6.3 4-Bit Digital TX FFE Preset Table (`tx_pmux_ffe_v5` w/ Clock-Crossing Squaring Limiter `-42.7%` Notch)

| Preset Name | Hex Config (`pre/main/post`, `sign`) | `$h_{-1}$` (`mV` / `%`) | `$h_0$` (`mV`) | `$h_{+1}$` (`mV` / `%`) | `V_edge` (`mVppd`) | `V_DC` (`mVppd`) | Measured Emphasis (`dB`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Low-Swing VSR/DP** | `0x0 / 0x5 / 0x0`, `00` | `-1.11` (`-0.7%`) | `156.06` | `+3.19` (`+2.0%`) | `308.0` | `316.3` | **`+0.23 dB`** |
| **0 dB Flat Mid-Swing** | `0x0 / 0x8 / 0x0`, `00` | `-1.10` (`-0.5%`) | `238.87` | `+4.01` (`+1.7%`) | `471.9` | `483.6` | **`+0.21 dB`** |
| **`-3.5 dB` De-Emphasis** | `0x2 / 0xC / 0x4`, `00` | `-19.84` (`-5.9%`) | `334.90` | `-39.92` (`-11.9%`) | `789.3` | `550.3` | **`-3.13 dB`** |
| **`-6.0 dB` De-Emphasis** ★ | `0x3 / 0xA / 0x6`, `00` | `-27.65` (`-9.4%`) | `293.09` | `-61.92` (`-21.1%`) | `765.3` | `407.0` | **`-5.48 dB`** |
| **`-9.5 dB` Heavy LR DE** | `0x4 / 0x8 / 0x7`, `00` | `-35.22` (`-14.4%`) | `244.46` | `-72.81` (`-29.8%`) | `705.0` | `272.9` | **`-8.24 dB`** |
| **Positive-Sign Reversal** | `0x3 / 0xA / 0x6`, `11` | **`+25.40` (`+8.7%`)** | `292.61` | **`+72.68` (`+24.8%`)** | `389.1` | `781.4` | **`+6.06 dB`** |

### 5.2 NEW Rev 6.3 2-Bit Pre-Driver Slew-Rate Control (`slew_cfg[1:0]`, `tx_slew_cap2_v5` — `0.0 fF` on Output Pad at `00`)

| `slew_cfg[1:0]` | C4 Rise Time `$t_{20-80}$` (`ps`) | QFN-64 (`1.8 nH`) Overshoot (`%`) | QFN-64 Mutual-L (`0.25 nH`) Xtalk (`mV_pk`) | Recommended Application |
| :---: | :---: | :---: | :---: | :--- |
| **`00` (Fastest, Default)** | **`9.73 ps`** | `2.76%` | `25.85 mV_pk` | `25–56 Gb/s` C4 / COB (`0.0 fF` added pad cap!) |
| **`01` (Medium-Fast)** | **`39.78 ps`** | **`0.00%`** (`-100%`) | **`13.86 mV_pk`** (`-46.4%`) | `10.3125 Gb/s` QFN-64 / `12G` HDMI |
| **`10` (Medium-Slow)** | **`100.62 ps`** | **`0.00%`** (`-100%`) | **`7.79 mV_pk`** (`-69.9%`) | `3.125–6.25 Gb/s` QFN-64 / EMI-sensitive |
| **`11` (Slowest EMI-Safe)** | **`129.51 ps`** | **`0.00%`** (`-100%`) | **`6.25 mV_pk`** (**`-75.8%`**) | `1.25 Gb/s` 1000BASE-X / legacy QFN-64 |

- **Operating Guideline — `1-LSB/Word` Soft Preset Stepping (Fig. 4f):** Stepping `ffe_main_cfg[3:0]` by `1 LSB` per `4 ns` digital word clock (instead of an instantaneous `200 ps` `0x0 → 0xF` slam that peaked at `1.386 V` at `FF / -40 °C`) cuts worst-case dynamic `V_CE(npn13G2)` by **`-102.0 mV`** down to **`1.284 V < 1.30 V`** across all windows (`0→2`: `1.241 V`, `7→9` major carry: `1.284 V`, `13→15`: `1.282 V`)!
- **Rev 6.3 Swing, `$S_{dd22}$`, & PAM-4 `RLM`/`SNDR` (Figs. 4a, d, e):** 16-code TT swing spans `0.0 → 810.8 mVppd` (`54.05 mV/LSB`, `INL = 0.725 LSB`, DC `V_CE ≤ 1.278 V` across SS/TT/FF). Trimmed `rterm_50_v5` improves TX `$S_{dd22}(16\text{ GHz})$` to **`-20.41 / -19.80 / -18.74 / -16.86 dB`** across `0/0/0, 0/5/0, 3/A/6, 0/F/0` (**`max |ΔΓ| = 0.0482`**!). PAM-4 `53.125 Gb/s` TP0a presets maintain `RLM = 0.9977 / 0.9938 / 0.9806 / 0.9770` and IEEE Clause 120D **`SNDR = 51.32 / 49.02 / 50.01 / 48.50 dB`**.

---

## 6. Pulse Response (`pre=7` Headroom), 5-Bit VCO + 3rd-Order RC LPF, `< 0.71 LSB` PI, & RTL CDR `JTOL`

> **Figure (reproducible via `./scripts/reproduce_all.sh --si` → `docs/figures/fig_si_5_pulse_vco_pi_jtol.png`):** *Figure 5: Rev 6.3 Single-Bit Pulse Response with pre=7 Headroom, 5-Bit VCO & 3rd-Order LPF Phase Noise, Sub-LSB 128-Code PI, and RTL CDR JTOL.*

- **Single-Bit Pulse & Pre-Cursor Headroom (`32.0 Gb/s`, `-22 dB` `ch_lr_22db`, Fig. 5a):**
  * *Un-equalized:* `$h_0 = 23.41\text{ mV}$`, `Σ|ISI|/h_0 = 1.932`.
  * *TX `3/A/6` + RX CTLE:* `$h_0 = 123.40\text{ mV}$`, `$h_{-1} = 34.33\text{ mV}$`, `$h_{+1} = 35.95\text{ mV}$`, `Σ|ISI|/h_0 = 0.783`.
  * *TX `3/A/6` + CTLE + 1-Tap Speculative DFE:* `$h_{+1}: 35.95 → 0.02\text{ mV}$`, `Σ|ISI|/h_0 = 0.492`.
  * *TX **`pre = 0x7` (`7/A/6`)** + CTLE + 1-Tap DFE (using existing 4-bit pre-cursor DAC headroom!):* further cuts `$h_{-1}: 34.33 → 24.54\text{ mV}$` (`-28.5%`) and drops total **`Σ|ISI|/h_0` down to `0.418`**!
- **Zero-Hole 5-Bit Binary LC-VCO & Rev 6.3 3rd-Order RC LPF Phase Noise (Fig. 5b):** Full 32-code (`b = 0..31`) `ngspice-47` sweeps across SS/TT/FF verify continuous **`9.507–18.168 GHz`** common-PVT tuning (`≥ 346 MHz` min TT adjacent overlap), with **`32GFC (14.025 GHz)` cleanly mapped to `high_v5` (`lc_vco_2f0_v5`, `+409 MHz` margin!)** alongside `10GbE` (`low_v5`), `25GbE / 50G PAM-4` (`mid_v5`), and `PCIe6` (`high_v5`). Free-running `mid_v5` PN is `-104.92 dBc/Hz @ 1 MHz` / `-125.22 dBc/Hz @ 10 MHz` (`193.0 fs` Int-N `4 MHz`), while the new Rev 6.3 3rd passive RC pole in **`pll_cp_lpf_v5`** (`f_bw = 0.89 MHz`, `f_p3 ≈ 10.5 MHz`, `PM = 56.5°`, extra MASH-3 attenuation `-5.4 / -10.3 / -14.5 dB @ 15/30/50 MHz`) reduces closed-loop **Frac-N integrated RJ from `301.0 → 219.0 fs`**!
- **Rev 6.3/6.4 Sub-LSB 128-Code Quadrature PI @ `16.0 GHz` (Fig. 5c, SPICE-verified pending MPW layout integration):** Live `ngspice-47` sweep across all 128 codes of schematic `cml_pi_iq_v5` (using Python-computed sin/cos analog code weights) delivers **`357.72°` strictly monotonic span**, **`max |DNL| = 0.246 LSB (< 0.50)`**, and **`max |INL| = 0.707 LSB (< 1.00)`** (`V_ppd = 436.2–577.4 mV`), while the 32-cell Q0 integer thermometer reference **`cml_pi_iq_unary_v5`** (`32` Q0 codes, `89.93°` span in `rev63_si_polish.json`) measures **`max |DNL| = 0.459 LSB`** and **`max |INL| = 0.629 LSB`**.
- **Closed-Loop RTL CDR `JTOL` (Fig. 5d):** `cdr_gain_sel = 00` is designated for low-BW **`±100 ppm` Ethernet-only** links, while **`gain = 01 / 10 / 11`** clear **both** IEEE 802.3cd/ck and PCIe 5.0 JTOL masks (`> 25.0 UI_pp` below `92 kHz`, `1.068 UI_pp @ 851 kHz`, `0.436 UI_pp @ 11.4 MHz`) while maintaining `< 0.3 dB` JTF peaking (`+0.10..+0.19 dB`, Fig. 7a).

---

## 7. 2D Shmoo Grids, Rev 6.3 `lin_hi` RX Overload, Package Xtalk, 3D `openEMS` Coils, Power & 125 °C EM/IR

> **Figure (reproducible via `./scripts/reproduce_all.sh --si` → `docs/figures/fig_si_6_shmoo_overload_xtalk.png`):** *Figure 6: Rev 6.3 2D Rate x Loss & V x T Shmoo Grids, Standard vs lin_hi RX AM-to-AM Overload, Package Crosstalk, and Finalized 3D openEMS Coil-to-Coil Isolation.*

- **2D Reach & PVT Shmoo Grids (Figs. 6a–b):** Positive `10^-12` eye margin across the entire 80-point `10–44 Gb/s × 0–26 dB` Nyquist-loss grid (`180+ mV` for `10GbE`, `25GbE`, `PCIe5 SR`, `40G VSR`; `81.5 mV` at `32G -22 dB LR+DFE`; `13.2 mV` uncoded / `24.4 mV` KP4-FEC at `44 Gb/s -26 dB`). Across the 49-point `-10%..+10% V × -40..+125 °C` Shmoo (`32G` SR), `10^-12` eye height spans `83.6–208.5 mV` with peak `V_CE ≤ 1.202 V` inside `±5%` and **`≤ 1.266 V`** even at `+10% / -40 °C` (`<< 1.40 V BV_CEO`).
- **Rev 6.3 RX High-Linearity `lin_hi = 1.2` Overload Mode (Fig. 6c):** Enabling `lin_hi = 1.2` (`290 Ω` emitter degeneration, `C_deg` OFF) extends RX linear overload from `IP1dB = 684 mVppd` (`eq_lo = 1.2`) to **`IP1dB = 965.4 mVppd`** (bare RX, `rev63_si_polish.json`) / **`992.8 mVppd`** (with C4 pad), lifting PAM-4 linearity at `800 mVppd` from `RLM = 0.81` → **`RLM = 0.9815`** (bare) / **`0.9679`** (with C4 pad) and flattening `1–20 GHz` group delay to **`19.54 ps`**! Paired with the recommended **`~500 mVppd`** TX short-cable PAM-4 preset (`ffe_main_cfg = 0x6`), `lin_hi = 1.2` operates with **`+5.7 dB` backoff below `IP1dB` (`THD < 0.7%`, `RLM > 0.99`)**!
- **Multi-Lane Package Crosstalk & Finalized 3D `openEMS PML_8` Coil-to-Coil Isolation (Fig. 6d):**
  * *Package NEXT + FEXT (coupled `ngspice-47`):* `130 µm` C4 (`32G`): **`0.0%`**; `100 µm` GSSG (`32G`): **`0.2%`**; QFN-64 (`10.3125G`): **`1.3%`**; QFN-64 (`16.0G`): **`25.9%`** (confirming `≤ 10–16 Gb/s` multi-lane QFN ceiling; improved further `-75.8%` with `slew_cfg = 01..11`).
  * *Finalized 3D `openEMS PML_8` On-Die Magnetic Isolation (`openems_coil_coupling.json` & `_diff.s2p`, reciprocity `≤ 5 × 10^-6` @ `16 GHz`):* Increasing TX T-coil → VCO spacing from `250 µm` (`S_dd21 = -61.83 dB`, `M = 0.5246 pH`, NRZ spur `-25.04 dBc`, DJ `2,226.47 fs_pp` @ `Δf = 100 MHz`) to **`450 µm`** delivers **`+20.58 dB`** (`10.68×`) isolation to **`-82.41 dB @ 16G`** (`M = 0.0491 pH`, spur **`-45.62 dBc`**, DJ **`208.39 fs_pp`**). TX → RX T-coil NEXT improves **`+19.41 dB`** (`9.36×`) from `200 µm` (`-63.66 dB`) to **`600 µm` (`-83.07 dB`)**.

### 7.1 Live Rev 6.3 Power-vs-Rate Breakdown (`27 °C`, with `-76.73 mW` `Nx = 1` Low-Power DFE Savings!)

*(Rev 6.3/6.4 schematic replaces the `Nx = 2` speculative DFE (`156.81 mW`) with a sized `Nx = 1` half-rate speculative DFE (`w_h1 = 3.2 µm`, `80.08 mW`, `-48.9%` / **`-76.73 mW` saved**, SPICE-verified pending MPW layout integration), achieving **`0/54` LR bit errors** (`0/27` even + `0/27` odd) with **`265.3 / 269.3 mV`** even/odd eye margins and **`634.9 / 634.3 mVppd`** swings on `-22 dB` LR in `rev63_si_polish.json`.)*

| Operating Mode | Rate (`Gb/s`) | AFE Core (`mW` / `pJ/b`) | Clocking (`mW`) | SerDes Tree + PCS (`mW`) | **Total Full-Lane PHY (`mW` / `pJ/b`)** |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **10GbE (`10GBASE-R`, QFN-64)** | `10.3125` | `187.3` (`18.16`) | `93.3` | `118.0` | **`398.6 mW` (`38.65 pJ/b`)** |
| **HDMI 2.2 FRL (`3.3 V` TX)** | `24.000` | `94.5` (`3.94`) | `65.3` | `122.0` | **`281.8 mW` (`11.74 pJ/b`)** |
| **25GbE (`25GBASE-R`, COB)** | `25.78125` | `220.4` (`8.55`) | `65.3` | `152.0` | **`437.7 mW` (`16.98 pJ/b`)** |
| **PCIe Gen5 / `JESD204C` SR** ★ | `32.000` | `220.4` (`6.89`) | `65.3` | `163.0` | **`448.7 mW` (`14.02 pJ/b`)** |
| **`32.0 Gb/s` LR + `Nx = 1` Spec DFE (Rev 6.3)** ★ | `32.000` | `220.4` (`6.89`) | `65.3` | **`243.1`** *(was `329.3`)* | **`528.8 mW` (`16.52 pJ/b`, `-76.7 mW`!)** |
| **50GbE (`50GBASE-R`) PAM-4 SR** ★ | `53.125` | `228.4` (`4.30`) | `65.3` | `258.0` | **`551.7 mW` (`10.38 pJ/b`)** |

### 7.2 Worst-Branch `125 °C` DC Electromigration (`J/J_max %`) & Static IR-Drop Audit

| Critical Power / Signal Branch (`IHP SG13G2` `125 °C` Rules) | Avg DC Current (`mA`) | Foundry `I_max` (`mA`) | **`J / J_max` (`%`)** | Branch $R$ (`Ω`) | Static IR Drop (`mV`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **TX CML `50 Ω` `rterm_50_v5` (`2× 8 µm rppd`)** | `7.32` | `19.2` | **`38.1%`** | `0.45` | `3.29` |
| **HDMI `3.3 V` `50 Ω` `rterm_50_hm_v5` (`3× 8 µm rppd`)** | `11.90` | `28.8` | **`41.3%`** | `0.40` | `4.76` |
| **Bridged T-Coil `TM2` Spiral (`w = 4 µm`) + `4× TopVia2` (HDMI)** | `23.81` | `40.0` | **`59.5%`** | `1.14` | `27.14` |
| **TX CML Collector Bus (`M2/M3` + `16× TopVia1`)** | `14.64` | `25.6` | **`57.2%`** | `0.35` | `5.12` |
| **LC-VCO Tank `TM2` Spiral (`w = 5 µm`) + `4× TopVia2`** | `11.36` | `40.0` | **`28.4%`** | `0.59` | `6.70` |
| **Padring Shared `VSS` Plane (`20 µm TM2 + TM1`)** | `100.32` | `300.0` | **`33.4%`** | `0.12` | `12.04` |

---

## 8. Acquisition Waterfall & `JTF`, Continuous `PSRR`/`PSI-J`/`Z_PDN`, `N = 100` MC, DFE/KP4-FEC, & `100 ns` TLP ESD

> **Figure (reproducible via `./scripts/reproduce_all.sh --si` → `docs/figures/fig_si_7_acq_psrr_mc_fec_esd.png`):** *Figure 7: Rev 6.3 Power-On Acquisition Waterfall & CDR JTF, PSRR/PDN/PSI-J (with LDO C_ff Guard), N=100 MC Yield (6-Bit +-50 mV SAR), DFE Bursts & KP4-FEC UBER, and 100 ns TLP ESD I-V (+1.33 A Base Ammeter).*

- **Power-On → Lock Timeline, `L0s` Wake & CDR `JTF` (Fig. 7a):** LDO soft-start `1.02 µs` → 5-bit AFC `5.55 µs` → 6-bit SAR `5.98 µs` → CDR lock under `+200 ppm` & `-5000 ppm` `33 kHz` SSC **`7.04 µs`** → Clause 49 `64b/66b` `block_lock` **`7.76 µs`**; `L0s` electrical-idle analog wake **`0.18 ns`** (enter `0.47 ns`), CDR fast re-lock **`0.844 µs`**; closed-loop CDR JTF peaking **`+0.099 dB` (`gain=10`) / `+0.184 dB` (`gain=01`) / `+0.191 dB` (`gain=11`) — strictly `< 0.3 dB`!**
- **Continuous `PSRR(f)`, `PSI-J(f)`, `$Z_{\text{PDN}}(f)$`, & Honest LDO `C_ff` Guard Audit (Fig. 7b):** Damped on-die `cap_cmim` + HV-MOSCAP eliminates the `80–400 MHz` COB package-die anti-resonance peak **`16.20 → 1.24 Ω` (`13.1×`)** (`1.75 Ω` QFN-64), bounding live `PSI-J(f) ≤ 9.74 fs/mV` while RX differential PSRR (`1σ` MC) holds `45.42 dB @ 100M / 30.55 dB @ 1G`.
  > [!NOTE]
  > **Honest LDO `C_ff` Feedforward Cap Guard Result (`rev63_si_polish.json`):** Evaluating `0.5 pF` and `1.0 pF` feedforward caps across the LDO feedback divider yielded only `+0.03..+0.06 dB` PSRR improvement at `80 MHz` (`7.45 → 7.48 / 7.51 dB`, limited by `Xmp_pass` `C_gs ~ 15 pF` + `Xq_cat` `r_ds/C_jc` floor) while degrading `1 MHz` PSRR by `-0.17..-0.34 dB` (`19.91 → 19.74 / 19.57 dB`). Per our strict zero-degradation guard, the Rev 6.2 hybrid LDO is **intentionally kept untouched** (without `C_ff`).
- **`N = 100` Combined Process + Mismatch MC Yield & Volume-Yield SAR Guideline (Fig. 7c):**

| Circuit Parameter (`N = 100` Live `ngspice-47` MC) | Mean ($\mu$) | Std Dev ($\sigma$) | `$3\sigma$` Spread | Observed `[Min, Max]` | Spec & Yield |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **PAM-4 `RLM` (`tx_pmux_pam4_v5`, 4-Level DC)** | **`0.9919`** | `0.0063` | `0.0189` | `[0.9723, 0.9996]` | `≥ 0.92` (**100/100**, `> 11σ`) |
| **Half-Rate `I/Q` Phase Error (`cml_div2_iq_v5` @ `16G`)** | **`-0.080°`** | `1.272°` | `3.817°` | `[-2.921°, +3.647°]` | `90° ± 5°` (**100/100**) |
| **Half-Rate Divider `DCD` (`cml_div2_iq_v5` @ `16G`)** | **`+0.007 ps`** | `0.057 ps` | `0.171 ps` | `[-0.148, +0.172] ps` | `≤ 1.0 ps` (**100/100**) |
| **TX + Bridged T-Coil `$S_{cd21}$` (`16 GHz`)** | **`-52.06 dB`** | `5.81 dB` | `17.43 dB` | `[-71.50, -39.24] dB` | `≤ -14.0 dB` (**100/100**) |
| **RX CTLE Pre-SAR Input-Referred Offset (`V_os`)** | `+0.033 mV` | `7.622 mV` | `22.865 mV` | `[-17.415, +15.616] mV` | **`±50 mV` (`6.6σ`) volume-yield SAR** |
| **RX CTLE Post-6-Bit SAR Residual Offset** | **`+0.010 mV`** | **`0.333 mV`** | **`0.999 mV`** | **`[-0.562, +0.553] mV`** | **`22.9×` reduction** (`1.6 mV/LSB` @ `±50 mV`) |

- **Volume-Yield SAR Recommendation:** While the nominal `±35 mV` (`4.6σ`) 6-bit SAR covers 100/100 MC trials cleanly, scaling the 6-bit SAR unit-DAC step to **`1.6 mV/LSB` (`±50 mV` range = `6.6σ` coverage)** models `< 0.8 mV` residual offset across `> 6σ` input-referred offset distributions without adding extra digital bits.
- **DFE Error Bursts & `RS(544,514)` KP4-FEC UBER (Fig. 7d):** Under heavy-ISI `h_1/h_0 = 0.55` stress (`4,000,000`-bit stochastic DFE MC), enabling our RTL `1/(1+D)` precoder slashes `L ≥ 3` consecutive bursts **`9.90% → 0.06%`** (`0.0%` for `L = 3, 5+`) and increases the KP4-FEC `UBER ≤ 10^-15` pre-FEC BER threshold `1.52×` (`8.2 × 10^-5 → 1.25 × 10^-4`; `2.19 × 10^-4` i.i.d.).
- **`100 ns` Transient TLP ESD `I–V` & Live `+1.33 A` Base Ammeter Closure (Fig. 7e):** Sweeping 12 live `ngspice-47` `100 ns` TLP pulses (`-1.50 A → +1.50 A`) indicates voltage/current SOA compliance up to `±2 kV` HBM (`±1.33 A`) under foundry small-signal ESD models (`V_pkg = +10.05 / -6.54 V`, `V_rail = +1.84 / -0.35 V`, `V_LV,max = 0.153 V << 1.65 V`, `V_BE,min = -0.855 V > -1.00 V`). Direct zero-ohm base ammeter simulation into `Xq_ct1` during `+1.33 A` (`+2 kV` HBM) TLP (`rev53_esd_div16_closure.json`) shows **`I_B(Xq_ct1) = 1.40 mA` plateau / `3.14 mA` peak (`< 20 mA` HBT emitter-base metallization/thermal limit)**. **ESD Model Caveat ([sigelink_ultra_signoff_report.md](sigelink_ultra_signoff_report.md) §8.3):** Foundry small-signal ESD models (`diodevdd_2kv`, `diodevss_2kv`, `nmoscl_4`) in `sg13g2_esd.lib` are not TLP-calibrated for high-current snapback or thermal second breakdown. Treat all custom RF pads on first silicon as `≥ 500 V` HBM ESD-sensitive devices until on-die TLP test-structure silicon data validates high-current clamping characteristics.

---

## 9. Honest Silicon Guidelines & Methodology Notes

1. **Package Rate Ceilings & COB Dual-Bonding:** Bare-die `100 µm` GSSG probe, `< 250 µm` COB (dual-parallel `150 pH / 30 fF` wedge-bonding achieves `15.66 dB` ERL), or `130 µm` C4 flip-chip (`15.38 dB` ERL) is required for `≥ 25–44 Gb/s` NRZ and `53.125 Gb/s` PAM-4. QFN-64 (`1.8 nH / 300 fF`) has an honest multi-lane ceiling of `≤ 10–16 Gb/s`, with schematic `slew_cfg = 01..11` (`tx_slew_cap2_v5`, SPICE-verified pending MPW layout integration) eliminating QFN overshoot (`-100%`) and reducing `L_m dI/dt` crosstalk by `-75.8%`.
2. **TX Preset & Short-Cable Operating Guidelines:** Use `1-LSB/word` (`4 ns/step`) soft stepping during live `ffe_main_cfg[3:0]` changes to hold `FF / -40 °C` dynamic `V_CE ≤ 1.284 V < 1.30 V`, and pair `~500 mVppd` TX VSR PAM-4 swing (`ffe_main_cfg = 0x6`) with `lin_hi = 1.2` RX CTLE (`IP1dB = 965–993 mVppd`, SPICE-verified pending MPW layout integration) on `0 dB` short cables.
3. **3D `openEMS` Coil-to-Coil Provenance:** Broadband `1–36 GHz` magnetic coupling curves in Fig. 6d are loaded directly from finalized `sim/results/openems_coil_coupling.json` and `sim/openems_work_v2/*_diff.s2p` (verified passive & reciprocal to `≤ 5 × 10^-6` at `16 GHz`).
4. **Rev 6.3/6.4 Power & Jitter Methodology:** Full-lane PHY power (`448.7 mW` @ `32G` SR, `528.8 mW` @ `32G` LR with `Nx = 1` DFE `-76.7 mW`, `551.7 mW` @ `53.125G` PAM-4) reflects the flagship schematic library including the non-saturated `6× cml_buf` pre-drivers and `tx_vcc_pre_reg_v5`. Fig. 3 reports **both** the primary live 48-segment `TRNOISE` 4-mechanism `TJ` (**`11.705 ps`**, `DJ = 0.578 ps`, which includes `>5`-bit unconditioned tail dispersion in `RJ`) and the separate analytical DCC-adjusted `rev63_si_polish.json` estimate (**`9.07 ps`**, `DCD ≤ 0.15 ps`, `-8.8%` OOB CH-LA noise).
5. **PEX Scope, Schematic-vs-GDS Separation & ESD Handling:** Companion signoff reports now include real extracted BiCMOS RC-PEX (`sim/sg13g2_bicmos_pex.py`, `0` Magic errors) closed on Option B (`18/18` PASS) and Option A (`16/16` PASS), plus the honest uncompacted MPW baseline (`R_term_eff = 56.29 Ω`, VCO `9.00–10.09 GHz`, CTLE `+1.86 dB`, `32G` eye `0.0 mV`). See §1.1 for the explicit Schematic-vs-As-Built-GDS Feature Matrix (*MPW core & gearbox rework in progress*) and [sigelink_ultra_signoff_report.md](sigelink_ultra_signoff_report.md) §8.3 for the `sg13g2_esd.lib` small-signal model caveat (`≥ 500 V` HBM first-silicon handling).

---

### Reproducibility & Modular Script Inventory (`sim/si_char_*.py`)

| Script / Deliverable | Role | Size |
| :--- | :--- | :---: |
| `sim/si_char_common.py` | Portable PDK/ngspice/plotting utilities, causal channel generator, Touchstone parser | `12 KiB` |
| `sim/si_char_fig1_tdr_sparam.py` | Fig. 1 — Rev 6.3 `99.9 Ω` TDR, Dual-COB, `0.5–50 GHz` S-params, TF/GD, `$S_{cd21}$` MC, IEEE `ERL` | `29 KiB` |
| `sim/si_char_fig2_3_eyes_jitter.py` | Figs. 2 & 3 — Rev 6.3 3-corner `.noise`, 6-mode `2,112`-UI eyes, `dcc_hr_v5` + TAS-trim jitter & bathtubs | `59 KiB` |
| `sim/si_char_fig4_tx_ffe.py` | Fig. 4 — 16-code swing, Rev 6.3 notch fix, 2-bit `slew_cfg`, `1-LSB/word` soft ramp, `$S_{dd22}$`, PAM-4 | `36 KiB` |
| `sim/si_char_fig5_pulse_vco_pi_jtol.py` | Fig. 5 — `-22 dB` LR `pre=7` pulse/ISI, 5-bit VCO + `219 fs` 3rd-RC LPF, `<0.71 LSB` PI, RTL CDR `JTOL` | `34 KiB` |
| `sim/si_char_fig6_shmoo_overload_xtalk.py` | Fig. 6 — 80-pt Rate×Loss & 49-pt V×T Shmoo, `lin_hi=1.2` overload, xtalk, 3D EM coils, `Nx=1` DFE power | `50 KiB` |
| `sim/si_char_fig7_acq_psrr_mc_fec_esd.py` | Fig. 7 — Acq + `L0s` + `JTF`, PSRR/PDN/PSI-J (`C_ff` guard), `N=100` MC (`±50 mV` SAR), FEC, TLP + `I_B` | `51 KiB` |
| `sim/si_char_assemble.py` | Master rollup & audit -> `sim/results/si_characterization_summary.json` (`44.4 KiB`, `0 NaN`) | `5 KiB` |
