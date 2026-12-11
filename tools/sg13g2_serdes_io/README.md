# `SiGeLink-Ultra` — IHP SG13G2 Multi-Gigabit BiCMOS SerDes + High-Speed I/O & Tiny Tapeout Silicon Canary

High-speed multi-standard SerDes + RF I/O subsystem targeting **IHP SG13G2** (130 nm SiGe:C BiCMOS, `npn13G2` $f_T \approx 347\text{ GHz}$) alongside a dual-option **Tiny Tapeout IHP (`TTIHP`) `TopMetal2`-free Silicon Canary** and fail-safe bench evaluation carrier PCB.

Hardened across **5 serial independent engineering reviews** covering analog/RF & wafer-min SOA, digital RTL/CDC/ICG/STA/GLS, physical layout/EM/ESD/fill/LVS, Tiny Tapeout Canary & bench evaluation hardware, and final holistic cross-file verification.

## Key Verified Deliverables

| Subsystem | Verification Evidence | Location |
| :--- | :--- | :--- |
| **Analog/RF SPICE Library (Rev 5.5)** | `ngspice-47` foundry VBIC/PSP103/r3_cmc: `1.25–40 Gb/s` NRZ & `53.125 Gb/s` PAM-4 (`BER < 1e-12` noise-margined), `V_CE <= 1.37 V < 1.40 V` wafer-min `BV_CEO`, `±2 kV HBM` RX ESD (`V_BE = -0.866 V`), power-gated `/16` divider (`-105.9 mW`), `12G/24G` HDMI PRBS-7 (`V_CE(13G2v) <= 2.134 V`), `<1 uA` off / `3.05 mA @ 125C` cap-less MIM LDO, cascoded `Nx=4` calibrated `dVbe` (`+-0.54 C`) | [spice/](spice/), [sim/results/](sim/results/) |
| **Rev 4 Physical RF Pad-Ring Suite** | Official IHP `SG13_dev` PyCells: **literal `0` total KLayout DRC** (`0` OffGrid/CntB/Pad.fR/TM2.b), **`0` `antenna.drc`**, **4/4 KLayout LVS match** (`tx`, dedicated `rx`, `extclk`, 3-tile `padring`), `6x nmoscl_2`, `18.4 fF` `cap_cmim` bridges, split `VCC_TX/RX/CLK`, unified `TM2` `VSS`, `0.000 um` `MY` symmetry, `7/7` metal layers passing `filler.py` + `density.drc` | [layout/build_rev4_padring_suite.py](layout/build_rev4_padring_suite.py), [layout/run_rev4_signoff.sh](layout/run_rev4_signoff.sh), CDLs in [layout/](layout/) |
| **Flagship `v3.1` Digital PCS/CDR/BIST (Rev 3.2)** | LibreLane 80/80 (`0.3679 mm^2`, `12,202` cells, `48.0 mW` @ `1.20 V`, `12` 100%-sync ICGs, **`0` DRC/LVS/Antenna/Hold**, `300.3 MHz` @ `1.20 V` / `301.2–613.5 MHz` @ `1.50 V`), **8/8 Verilator (all `66/66` Clause 49 bit-slip offsets)**, **3/3 zero-error SDF GLS** | [rtl/sg13g2_serdes_digital_v3_1.v](rtl/sg13g2_serdes_digital_v3_1.v), [pnr/dig_v3_1_signoff/](pnr/dig_v3_1_signoff/) |
| **TTIHP Silicon Canary Core (Rev 3.1)** | LibreLane 80/80 (`0.0928 mm^2`, `4,125` cells, `694` decaps, `11.12 mW`, `5.95 mV` `VGND` / `20.95 mV` `VPWR`, **`0` `TopMetal2`**, **`0` ICGs**, **`0` `STA-1648/1650`**, **`0` DRC/LVS/Antenna/Hold**), **8/8 Verilator (`16/16` Mode-3 shifts, 19-bit raw/gated EOM `CSR 0x09`)**, **3/3 full-`INTERCONNECT` SDF GLS** + official 43-pin TT wrapper | [rtl/tt_um_sigelink_2x2_canary.v](rtl/tt_um_sigelink_2x2_canary.v), [rtl/tt_um_sigelink_canary_top.v](rtl/tt_um_sigelink_canary_top.v), [pnr/tt_2x2_canary_dig/](pnr/tt_2x2_canary_dig/) |
| **Pipelined 24-Bit MASH 1-1-1 Frac-N PLL (Rev 2)** | Verilator **`24/24` + adversarial PASS** (`0.0000 ppm` zero-mean HP dither, atomic CDC, `/16` support, underflow clamp; pre-P&R) | [rtl/sg13g2_fracn_mash_pll.v](rtl/sg13g2_fracn_mash_pll.v), [sim/tb_fracn_mash_pll.cpp](sim/tb_fracn_mash_pll.cpp) |
| **Technical Reports & Bench Handbook** | Complete open-PDK survey, full-chip signoff report, and fail-safe companion bench evaluation carrier PCB (`DAC80504`, `LTC6268`, clamped `LT3045` + `ILIM`, `100 mOhm` `INA228`, `NC7SZ125` Pmod) | [docs/open_pdk_serdes_catalog.md](docs/open_pdk_serdes_catalog.md), [docs/sigelink_ultra_signoff_report.md](docs/sigelink_ultra_signoff_report.md), [docs/tt_2x2_eval_board_design.md](docs/tt_2x2_eval_board_design.md) |

## Pre-Mask Scope Boundaries (Honest Status)
- **Physically signed-off GDSII generators & P&R macros ready today:** Digital `v2.2`, `v3.1` Rev 3.2, and Canary Rev 3.1 macros (`0` DRC/LVS/Antenna/Hold) plus the Rev 4 3-Tile GSSG RF Pad-Ring (`tx` 1x main stage, dedicated `rx`, `extclk`, 3-tile stitched `padring`).
- **Remaining work prior to full-chip MPW mask release:** Custom PyCell layouts for active analog sub-macros beyond the 1x TX stage (`tx_pmux_ffe`/`dualmode` FFE+HDMI slices, `rx_ctle_ch_v5`, `rx_spec_dfe_1tap_v5`, `cml_dff_pam4_v5`, `lc_vco_2f0_mid_v5`, `cml_div_1_2_4_8_16_v5`, `cml_pi_iq_v5`, and Canary analog strip), full-wave 2.5D/3D EM extraction (`OpenEMS`/`Palace`), `130 um` `Padb.e` C4 flip-chip padring variant (if not bare-die probe/COB), and shuttle approval for custom `4x2` analog or `1.50 V` Option B.

## Quick Reproduction

```bash
# 1. Regenerate & verify Rev 4 analog/RF GDSIIs (0 DRC, 0 Antenna, 4/4 LVS):
bash layout/run_rev4_signoff.sh

# 2. Run Verilator adversarial RTL suites:
verilator -Wall -Wno-DECLFILENAME -Wno-UNUSEDSIGNAL -Wno-SYNCASYNCNET --cc --exe --build \
  rtl/sg13g2_serdes_digital_v3_1.v sim/tb_serdes_digital_v3_1.cpp && ./obj_dir/Vsg13g2_serdes_digital_v3_1
verilator -Wall -Wno-DECLFILENAME -Wno-UNUSEDSIGNAL -Wno-SYNCASYNCNET --cc --exe --build \
  rtl/tt_um_sigelink_2x2_canary.v sim/tb_tt_2x2_canary.cpp && ./obj_dir/Vtt_um_sigelink_2x2_canary
verilator -Wall -Wno-DECLFILENAME --cc --exe --build \
  rtl/sg13g2_fracn_mash_pll.v sim/tb_fracn_mash_pll.cpp && ./obj_dir/Vsg13g2_fracn_mash_pll

# 3. Run ngspice-47 foundry verification suites (requires IHP SG13G2 PDK + OSDI):
python3 sim/verify_esd_and_div16.py
python3 sim/verify_rev4_canary_fixes.py
```
