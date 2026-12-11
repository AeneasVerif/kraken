# `SiGeLink-Ultra` Tiny Tapeout IHP Silicon Canary Test Chip & Companion Bench Evaluation Carrier Board (Rev 5.5 / Rev 3.1 Hardened)

*Complete silicon test-vehicle architecture, foundry verification (`ngspice-47` Rev 5.5 + Verilator `8/8` + LibreLane 80/80 `TopMetal2`-free P&R + 3-corner `INTERCONNECT` SDF GLS), fail-safe 4-layer bench evaluation carrier PCB schematic/BOM, and calibrated instrument-by-instrument measurement playbook for characterizing `10–56 Gb/s` IHP SG13G2 SerDes circuits on Tiny Tapeout IHP (`TTIHP`). Companion full-chip signoff report: [sigelink_ultra_signoff_report.md](sigelink_ultra_signoff_report.md).*

> [!IMPORTANT]
> **Physical Footprint, Line-Rate & Shuttle Realism (Post-Reviews 1–4):**
> - **Option A (Full `3.3 V` Dual-LDO + 7-Hook + Speculative DFE + 3-Channel Canary):** Targets a **custom `4×2` Tiny Tapeout IHP analog allocation (`~820 × 310 µm = 0.254 mm²`; note standard TT templates are `1×2` & `2×2`, so `4×2` analog requires shuttle-organiser approval or scoping down to Option B)**. Digital core Rev 3.1 (`pnr/tt_2x2_canary_dig/runs/rev31_final`, `167`-pin mixed-signal sub-macro) occupies `314.88 × 294.84 µm = 0.0928 mm²` (`4,125` cells, `86.3%` util, `694` decaps, `5.95 mV` `VGND` bounce / `20.95 mV` `VPWR` drop, `11.12 mW`, `Fmax = 201.2 MHz @ 1.08 V SS`, `250 MHz` MET @ `1.20 V TT` `+0.82 ns` & `1.35 V SS`, `0` DRC/LVS/Antenna/Hold/`STA-1648`/`TopMetal2`/ICGs, `3/3` full-`INTERCONNECT` SDF GLS PASS incl. `CSR 0x09`!), leaving `~0.161 mm²` for the analog strip (`~0.095–0.115 mm²` required with area-realistic foundry-MIM LDOs `18,650 µm²` total = `10.7%` of IHP's `Mim.gR = 174,800 µm²` limit → **≥30% routing headroom**).
> - **Option B (Digital-Only Single-Rail `1.50 V ± 5%` Non-Stacked BiCMOS Canary):** Eliminates both LDOs, `Xl_2f0`, and `rx_spec_dfe` — fits a **`2×2` digital tile (`0.125 mm²`)** with a trimmed digital core (`≤ 192 × 294 µm`) or **`4×2` digital tile** with full Rev 3.1 digital core, using the stock TT RP2040 Demo Board + `$25` SerDes-Eval Pmod + lifted-jumper `VDPWR` supply (note: raising shared shuttle `VDPWR` to `1.50 V` requires shuttle-level voltage approval; nominal `1.20 V` TT `27 °C` bench operation is also supported).
> - **Honest `4.0 Gb/s` CMOS vs. `32.0 Gb/s` CML Data-Rate Split:** The `250 MHz` 16-bit CMOS core directly drives **`4.0 Gb/s` (`16 × 250 MHz`, `5.6 Gb/s` @ `1.50 V`)** for low-speed bring-up, SPI control, 19-bit EOM/SAR, and `clk_src_sel=00` bypass. On-die **`32.0 Gb/s` NRZ / `53 Gb/s` PAM-4** stimulus & error checking inside the analog strip uses a compact **on-die `2 GHz` CML high-speed PRBS/lone-`1`/72-CID engine** clocked directly by `lc_vco_tm1_canary`, with the `250 MHz` CMOS core performing decimated 19-bit EOM slicing, SAR offset calibration, frequency counting, and SPI telemetry!

---

## 1. On-Silicon Tiny Tapeout IHP Canary Architecture (`TopMetal2`-Free)

![Tiny Tapeout IHP Silicon Canary Floorplan](img/fig5_tt_2x2_canary_floorplan.png)

### 1.1 Hardened Rev 3.1 Digital Core & Official TT-Compliant Top Wrapper ([tt_um_sigelink_2x2_canary.v](../rtl/tt_um_sigelink_2x2_canary.v), [tt_um_sigelink_canary_top.v](../rtl/tt_um_sigelink_canary_top.v))

- **Official TT Shuttle Wrapper (`tt_um_sigelink_canary_top.v`, Verilator `-Wall` 0 warnings):** Exposes **strictly official 43-pin Tiny Tapeout ports** (`ui_in[7:0], uo_out[7:0], uio_in/out/oe[7:0], ena, clk, rst_n`) as a digital-loopback wrapper (`rx_des_data = tx_ser_word`), routing TT's single dedicated `clk` pin cleanly to `ref_clk` AND the `clk_src_sel=00` bypass clock; meanwhile `rev31_final` (`167`-pin LibreLane GDSII) is the hardened digital sub-macro `tt_um_sigelink_2x2_canary` intended for mixed-signal tile assembly beside the analog strip!
- **Strict TT Safety & Zero-ICG Cleanliness (`Metal1–Metal5` ONLY, `0` `TopMetal2`, `0` ICGs, `0` `STA-1648/1650`):**
  - `spi_sclk_w = ui_in[0] & ena` and `spi_cs_eff_n = ui_in[1] | ~ena` (zero switching/writes when `ena == 0`).
  - Clockless safe-off: `blk_en_mask = (rst_n && ena && !ui_in[7]) ? csr7[6:0] : 7'd0` and `uio_oe = (rst_n && ena) ? 8'hFF : 8'h00`.
  - Per-domain 2-FF async-assert / sync-deassert reset synchronizers (`clk`, `ref_clk`, `vco_div_clk`).
- **Pattern Engine & Reviewer-4 Measurement Hardening (New CSR `0x09`!):**
  - **PRBS-7/15/31** (zero-escape guarded), **Mode 3 Programmable 32-bit Arbitrary Pattern** (`0x04/0x05`) with **4-bit barrel-shifter `rx_bit_align[3:0]`** auto-aligning across **ALL `16 / 16` arbitrary bit-phase shifts (`0..15`)**, **Mode 4 72-bit CID**, and **Mode 5 Exact MSB-First Gray PAM-4 Ramp (`16'b00_01_10_11_11_10_01_00 = 0x1BE4` → `0,1,3,2,2,3,1,0`)** (`prbs_lock` valid for Modes `0–3`).
  - **19-Bit Raw/XOR & Bit/Word-Gated 2D EOM (`CSR 0x09` + `0x0C`):**
    - `eom_raw_ones` (`0x09[15]`): counts raw `1`s on `rx_mon_s1` (bypassing XOR against noisy `rx_des_data` — fixes `CH0` Noise CDF & PAM-4 level CDFs!).
    - `eom_gate_en` (`0x09[14]`) + `eom_word_sel[3:0]` (`0x09[13:10]`) + `eom_bit_sel[3:0]` (`0x09[9:6]`): isolates any exact single bit & word inside lone-`1` $h(t)$, 72-CID bit #1 vs #72, and PAM-4 ramp!
    - **19-bit accumulator (`0..524,287`):** `{0x09[2:0], 0x0C[15:0]}` NEVER saturates up to full `262,144`-bit dwell (`100%` clean `50%` CDF crossings!).
  - **Atomic BER Snapshot (`ber_latch = 0x09[4]`) + Error-Triggered Snapshot (`err_trig_snap = 0x09[5]`):** Atomically captures `{ber_hi_q + ber_cy_q, ber_lo_q}` into static `ber_snap_q` (`0` CDC/carry-wrap `-65,536` glitches!), freezes 32-bit raw snapshot automatically on the first PRBS error word (catching rare `1e-6` DFE bursts!), stretches `ber_err_pulse` (`uo_out[1]`) to **16 cycles**, divides `pat_sync_trig` (`uo_out[2]`) by `/16` (`≤ 15.6 MHz` ≤ TT pad BW!), and runs **16-bit full-word even+odd SAR** with alternating zero-bias tie-break!

**Adversarial Verification (`Verilator 8/8` + `4-State Icarus RTL` + `LibreLane 80/80` + `3-Corner Full-INTERCONNECT SDF GLS`):**
- `[T1]` SPI ID (`0x22C4`) + 40-SCLK overshift guard → **PASS**
- `[T2]` Mode 3 Lone-`1` Auto-Align across **ALL `16 / 16` arbitrary bit-phase shifts (`0..15`)** → **PASS**
- `[T3]` 72-CID (`78` 1s, `74` 0s) + Exact Gray PAM-4 Ramp (`0x1BE4`) → **PASS**
- `[T4]` PRBS-31 + `1/(1+D)` + Atomic `ber_latch` + Error-Triggered Snapshot (`trig_snap=1/1`) + 16-cycle stretcher (`str=16`) + All-Zeros Unlock → **PASS**
- `[T5]` 16-bit Full-Word SAR w/ `prec_en=1 & lb_dig=1` (`Vos=+47 mV → dac=43`, res `+3.88 mV`) → **PASS**
- `[T6]` **19-Bit Raw-1s (`262,144 / 262,144`, ZERO saturation!) & Bit/Word-Gated EOM (`bit0=16, bit1=0`)** → **PASS**
- `[T7]` 2-Phase Freeze-Read VCO Freq Counter (`1024/1024`) + PDN Aggressor (`÷2..÷16`) → **PASS**
- `[T8]` TT `ena==0` SPI block + clockless `safe_kill` + `0x7F→0xA55A` + 32b raw snapshot → **PASS**

### 1.2 Strictly `TTIHP`-Legal Analog/RF Canary Verification ([tt_2x2_canary_analog.sp](../spice/tt_2x2_canary_analog.sp), [rev4_canary_fixes.json](../sim/results/rev4_canary_fixes.json), [rev53_p0_closure.json](../sim/results/rev53_vco_3tank_clean.json))

| On-Die Canary Circuit Block (Rev 5.5) | Real Foundry `ngspice-47` Verified Performance | Key Silicon Verification Role |
| :--- | :--- | :--- |
| **`TopMetal1`-Only `cap_rfcmim` $2f_0$ LC-VCO (`lc_vco_tm1_canary`)** | **`6/6` PVT PASS:** Real `cap_rfcmim` + 3-NMOS monotonic bank → **Common PVT `12.40–21.31 GHz`**, **`max V_CE ≤ 1.369 V < 1.40 V`** wafer-min `BV_CEO`! | Proves `16.0 GHz` (`32 Gb/s`) VCO oscillation & `K_VCO` using `TopMetal1` (`Q≈14`) ONLY! |
| **Rev 5.5 Foundry-MIM `3.3 V` LDO (`ldo_3v3_canary_v55`)** | `lvl_1v2_to_3v3`-gated `en_ldo` shutdown (**`0.0000 mA < 1 µA`** off!), **temp-stable `vfb`-referenced active shunt clamp** (`+125 °C` 0 mA `I_q = 3.045 mA`, ZERO `37.7 mA` thermal runaway!), `87.0°` FF 0 mA PM, `9,325 µm²/LDO` (`10.7%` `Mim.gR`), `SS 3.0 V 45 mA = 2.377 V`, **`1 µs` RC `vbias_n` soft-start/off (`-16 mV` droop / `+12 mV` overshoot!)** | Safely powers `2.4 V` CML & `2.0 V` CTLE/VCO inside a `4×2` tile with zero thermal runaway & `<1 µA` boot safe-off! |
| **4-Path Real Foundry `rppd+cap_rfcmim` Channel Matrix (`32.0 Gb/s`)** | `CH0` Short (`V_os`/`V_n,rms`); `CH1` `0 dB` (`409.9 mV / 0.750 UI`); `CH2` (`-11.00 dB @ 16G` real `rppd+cap_rfcmim`, `0.625 UI`); `CH3` (`-17.49 dB @ 16G`, `0.359 UI`); `4.05 pF` `cap_cmim` `C_vcm_dec` verified (`409.9 mV / 0.642 UI @ 32G SR`)! | Apples-to-apples FFE, CTLE & 1-tap Speculative DFE (`ON/OFF`, `1/(1+D)`) characterization on one die! |
| **Cascoded `Nx=4` `1:10` `ΔV_BE` Temp Sensor + `ATEST → ua[0]`** | Wide-swing cascoded HV-PMOS mirror + `Nx=4` `npn13G2` (`4×` lower `re` & `3.5×` lower `R_th`) @ `1.08 V` SS SPI: **`47.21 mV (-40°C)`, `61.38 mV (+27°C)`, `82.68 mV (+125°C)`** → calibrated linear fit **`T_j = (ΔV_BE - 55.688 mV) / (0.2150 mV/°C)`** (`±0.54 °C` residual `-40..125 °C`, **`0.39 °C`** `VAPWR 3.00–3.45 V` drift; `±0.3 °C` after 1-pt `TMP117` trim)! | Eliminates `+11..+28 °C` ideal-equation error & `2.1 °C` supply drift! |

### 1.3 Complete Option A Tiny Tapeout Pin Allocation & `atest_sel[2:0]` Truth Table

| Tiny Tapeout Pin | Direction | Signal Name | Hardened Companion Carrier PCB Connection |
| :--- | :---: | :--- | :--- |
| **`ua[0]`** | Out (Analog) | **`ATEST` (8:1) → `LTC6268` Buffer** | Unity-gain PMOS-input HV buffer (`400 Ω` `tt_asw_3v3`) → **`ADI LTC6268`** (`+5.0 V` single rail, `C_in = 0.45 pF`, CM `0..4.5 V`, `< 3 mm` from QFN w/ GND cutout) → **`ADS127L11`** (`AVDD1=+5 V`, `REF6225=2.5 V`) + Scope Tap! |
| **`ua[1]`** | Out (Analog/RF) | **Default `f_VCO / 512` (`31.25 MHz`) / Opt `/ 128` (`125 MHz`)** | HBT-first `÷8 → ÷512` (**`-0.63 dB`** through `400 Ω` + `5.0 pF` QFN/pad/LTC6268, `f_-3dB = 79.4 MHz`) → **`ADI LTC6268`** → `49.9 Ω` back-term → **SMA2** → **FSWP / E5052B (`10 kHz – 300 kHz` close-in PN)**. |
| **`ua[2]`** | In (Analog) | **`V_tune` Override (`0.2–1.5 V`)** | **Single-supply `3.3 V` `TI DAC80504` Ch A (`0–2.5 V`, `38 µV/LSB`)** → `1 kΩ` series R + `BAT54S` clamps to `VAPWR/GND` → `lvl_1v2_to_3v3` pass-gate! *(Physically CANNOT exceed `3.3 V` or go `< 0 V`!)* |
| **`ua[3]`** | In (Analog) | **`I_ref_ext` Bias Current Sweep** | **`TI DAC80504` Ch C** → **Active Op-Amp Precision V-to-I Source/Sink** (immune to `V_GS` variation!) or bench SMU (`Keithley 2450`) w/ `BAT54S` clamps! |
| **`ua[4]`** | In (Analog) | **Dual-Use: `V_ref_ext` (`38 µV/LSB`) / `RX_EXT_P`** | **`TI DAC80504` Ch B** (`1 kΩ + BAT54S`) via `lvl_1v2_to_3v3` pass-gate (`5.59 µV` error @ `1.08 V` SS!) for noise CDF & $h(t)$; jumper-selectable **`50 Ω` shunt + `100 nF` AC cap** for matched AWG `RX_EXT_P` (`100 kHz–20 MHz`)! |
| **`ua[5]`** | In (Analog) | **Dual-Use: `V_ref` PSI-J Tap (`1–50 MHz`) / `RX_EXT_N`** | Jumper-selectable **`50 Ω` shunt + `100 nF` AC cap** ← AWG (`1–50 MHz` calibrated PSI-J Test 9b, RC de-embedded) OR matched `RX_EXT_N` diff pair with `ua[4]` for AWG CTLE DC gain, `P1dB`/`IIP3` & CMRR! *(True LDO PSRR Test 9a injects via `ZFBT-4R2GW+` on `VAPWR`!)* |
| **`clk`** | In (Digital) | **TT Dedicated `ref_clk` & `clk_src_sel=00` Bypass** | **SMA1** (`10–50 MHz` clean ref clock; `≥ 2.8 MHz` prevents 16-bit `vco_cnt_q` overflow at `FF 22.7 GHz`!) → TT `clk` pin (NOT `ua[4]`!). |
| **`ui_in[2:0]`, `uo_out[0]`** | SPI (4-pin) | `spi_sclk`, `spi_cs_n`, `spi_mosi`, `spi_miso` | USB-C host (`RP2040` / `FT232H` @ `10–20 MHz` SPI, gated by `ena`!). |
| **`ui_in[7:3]`** | In (Digital) | `ext_pat_trig` (`[3]`), `pdn_agg_ext_en` (`[4]`), **`safe_kill` (`[7]`)** | DIP switches ONLY on `ui_in[3,4,7]`; physical E-stop + `INA228 ALERT` open-drain OR'd to `ui_in[7]` & `LT3045 EN`! |
| **`uo_out[7:1]`** | Out (Digital) | `ber_err_pulse` (`[1]`, 16× stretch), `pat_sync_trig` (`[2]`, `/16`), `vco_div512_dig` (`[3]`), `prbs_lock` (`[4]`), `os_cal_done` (`[5]`), `eom_done` (`[6]`), `rx_los` (`[7]`) | **SMA3** (`pat_sync_trig` `≤ 15.6 MHz` & stretched `ber_err_pulse`) + LED/logic header! |
| **`uio[7:0]`** | Out (Digital) | `{ch_sel[1:0], rx_os_dac_cfg[5:0]}` | Passive 2.54 mm logic-analyzer header ONLY (**ZERO DIP switches** — avoids `uio_oe = 0xFF` bus contention!). |

**`atest_sel[2:0]` (`0x00[7:5]`) 8:1 Analog Test Mux Map (All Buffered to `ua[0]`):**
`000` = `ΔV_BE` `V_temp` (`Nx=4` HBT) · `001` = `V_ldo_2v4 / 2` (`1.20 V` nom) · `010` = `V_ldo_2v0 / 2` (`1.00 V` nom) · `011` = `vbias_n` (`0.65 V`) · `100` = `vcm_rx` (`1.36 V`) · `101` = `V_los_peak` (`em_sig`, CTLE scalar Bode) · `110` = `V_los_ref` (`em_ref` replica) · `111` = Differential-to-Single-Ended T&H Sub-Sampler Output!

---

## 2. Fail-Safe Companion Bench Evaluation Carrier PCB Architecture & BOM

![SiGeLink-Ultra Silicon Canary Companion Bench Evaluation Carrier Board](img/fig6_eval_board_architecture.png)

### 2.1 Hardened 4-Layer Carrier PCB Architecture (`100 × 80 mm`, FR4 / Rogers RO4350B, `~$150–230` BOM)
- **Layer Stackup:** `L1` (50 Ω controlled-impedance clock/trigger microstrips + guard-ringed `ua[0..5]` traces with GND cutout beneath `ua[0..1]` pads) / `L2` (unbroken solid `GND` plane) / `L3` (split low-noise `VAPWR` & `VDPWR` planes + SPI/I2C) / `L4` (USB-C host, `ui_in` DIPs, flat thermal-chuck landing pad directly under QFN-64 with **`TI TMP117` (`±0.1 °C`)** placed in a via-stitched pocket `1.5 mm` **adjacent** to the chuck pad to avoid mechanical collision!).
- **Fail-Safe Hardware-Clamped Power Tree (Zero Overvoltage / Zero Midscale Boot Hazard!):**
  - `2×` **`ADI LT3045`** (`0.8 µV_rms`, `76 dB` PSRR) controlled by **SPI `AD5270-50k`** (or I2C `AD5272-50k`) with **hard fail-safe series + parallel `R_SET` clamping** (`LT3045 EN` held LOW via `10 kΩ` pull-down until `RP2040` initializes!):
    - **`VAPWR` (`3.00–3.45 V`):** `R_min = 30.0 kΩ (0.1%)` + `(AD5270-50k || 4.50 kΩ)` → `3.006 V` (code 0), `3.381 V` (POR midscale), **`3.450 V` hard ceiling even if pot open-circuits!**
    - **`VDPWR` (`1.08–1.55 V`):** `R_min = 10.8 kΩ (0.1%)` + `(AD5270-50k || 4.70 kΩ)` → `1.086 V` (code 0), `1.476 V` (POR midscale, firmware sets `1.20 V` before raising `EN`), **`1.550 V` hard ceiling even on open fault!**
  - **True Hardware Current Limiting on `LT3045` `ILIM` Pin (`R_ILIM = 150 mA·kΩ / I_LIM`):** `2.49 kΩ` (`60 mA` `VDPWR`) and `1.50 kΩ` (`100 mA` `VAPWR`), backed by `2×` **`INA228`** across **`100 mΩ` Kelvin shunts** (`100 µV` @ `1 mA` = `±1%` accuracy, only `6 mV` drop @ `60 mA`) with open-drain `ALERT` OR'd into `LT3045 EN` & `safe_kill`!
- **Safe Single-Supply Analog Instrumentation (Zero `±15 V` Parts!):**
  - **`TI DAC80504`** (single `+3.3 V` quad 16-bit DAC, `0–2.5 V`, `38 µV/LSB`, `$8`, physically incapable of exceeding `3.3 V` or going `< 0 V`!) + `1 kΩ` series protection + `BAT54S` clamps + active op-amp V-to-I on `ua[3]`.
  - `2×` **`ADI LTC6268`** (`+5.0 V` single rail ONLY, **`C_in = 0.45 pF`**, CM `0..4.5 V`, `e_n = 4.3 nV/√Hz`, `< 3 mm` from QFN `ua[0..1]`; replaces `OPA659`/`BUF802` which violated CM, supply, offset & `C_in`!) feeding **`ADS127L11`** (`+5 V`) and `49.9 Ω` back-terminated **SMA2**.
  - **`Mini-Circuits ZFBT-4R2GW+`** bias-T on **`VAPWR`** (with `LT3045` output cap placed upstream of the bias-T choke!) for true LDO PSRR (Test 9a), plus jumper-selectable matched `50 Ω + 100 nF` ports on `ua[4..5]` for calibrated PSI-J (Test 9b) & AWG `RX_EXT_P/N`.

---

## 3. Calibrated Instrument-by-Instrument Bench Measurement Playbook

| Target Silicon Parameter | Exact Chip Mode & SPI CSR (`0x00..0x09`) | Active Pin(s) & Equipment | Exact Calibrated Extraction Method / Equation |
| :--- | :--- | :--- | :--- |
| **1. DC Offset Mismatch (`σ_Vos`) & 16b SAR** | `CH0` Short (`0x00[9:8]=00`), pulse `os_cal_start` (`0x06[15]`: `0→1→0`) | SPI (`0x08`) / `uio[5:0]` · Host PC | Read `rx_os_dac_cfg` across `N` dies: $V_{os} = (\text{code}-32)\times 3.92\text{ mV}$. Verify residual $<4\text{ mV}$. |
| **2. RX Thermal/Shot Noise Floor (`V_n,rms`)** | `CH0` Short, **`eom_raw_ones=1` (`0x09[15]=1`, NO XOR!)**, enable `vref_ext_sel=1` (`0x07[13]=1`), sweep `DAC80504` Ch B (`ua[4]`) | `ua[4]` + SPI (`0x03,0x09,0x0C`) · `DAC80504` + Host PC | Read 19-bit raw 1s count `{0x09[2:0], 0x0C}` (zero saturation up to `262,144` bits!); fit $P(1)=\frac{1}{2}\operatorname{erfc}\!\bigl(\frac{V_{\text{ref}}-V_{os}}{\sqrt{2}\,V_{n,\text{rms}}}\bigr)$. Compare `eom_tap_sel=0` (CTLE `~1.04 mV_rms`) vs `1` (CH-LA `~4.01 mV_rms`)! |
| **3. 2D Eye Diagram & `BER = 1e-12` Bathtub** | `CH1/2/3`, `PRBS-31`, `eom_raw_ones=0`, `eom_gate_en=0`, sweep `eom_pi` (`0..127`, `0.488 ps/LSB` over `2 UI` half-rate PI) × `eom_vref` (`±250 mV` coarse or `ua[4]` fine) | SPI (`0x03,0x09,0x0C`) · Host PC | Accumulate **`≥ 40` dwells (`≥ 10^7` bits/pt)** in Python for statistically valid `1e-6` tail points (`≥ 10` err) before dual-Dirac Q-scale extrapolation to `1e-12`! |
| **4. Single-Bit Pulse Response $h(t)$ & ISI Taps** | `CH1/2/3`, `pat_mode=3`, `csr_pat=32'h0000_0001`, **`eom_raw_ones=1, eom_gate_en=1` (`0x09[15:14]=11`)**, step **`eom_bit_sel` (`0..15`)** & `eom_word_sel` (`0..1`) across `h_{-1}, h_0, h_{+1}, h_{+2}` × `eom_pi` × `V_ref_ext`! | `ua[4]` + SPI (`0x03,0x09,0x0C`) · `DAC80504` + Host PC | Find 50% raw-1s crossing $V_{50\%}(\text{bit}, \phi)$ at each bit cursor & `0.488 ps` PI step → exact multi-UI sub-ps $h(t)$ & ISI taps $h_{-1}, h_0, h_{+1}, h_{+2}$! |
| **5. 1-Tap Speculative DFE & `1/(1+D)` Gain** | `CH3` (`-17.5 dB`), `PRBS-31`: compare `dfe_h1=0` vs optimal & `prec_en=0` vs `1`; arm **`err_trig_snap=1` (`0x09[5]=1`)** + `snap_arm` (`0x06[6]`)! | SPI (`0x02,0x09,0x0A,0x10..11`) + stretched `uo_out[1]` | Pulse `ber_latch` (`0x09[4]`) for atomic 32-bit BER; dump error-triggered 32-bit raw snapshot (`0x10..0x11`) to inspect exact bit-level DFE burst lengths (`prec_en=0` vs `1`)! |
| **6. 72-Bit CID Baseline Wander Immunity** | `CH2` (`-11.0 dB`), `pat_mode=4` (72-CID), **`eom_raw_ones=1, eom_gate_en=1`**: scan `eom_word_sel = 0..15` to lock round-trip pipeline offset $\Delta_w$, then compare **`(0 + Δ_w) mod 16, bit=0` (bit 1)** vs **`(4 + Δ_w) mod 16, bit=7` (bit 72)**! | `ua[4]` + SPI (`0x00,0x03,0x09`) · Host PC | Direct 50% CDF height at bit 1 vs bit 72 of the 72-bit run (accounting for RX round-trip pipeline offset $\Delta_w$) → confirms `<1%` DC-coupled CTLE droop! |
| **7. PAM-4 3-Eye RLM & Level CDFs** | `CH2`, `pam4_en=1`, `pat_mode=5` (exact Gray `0x1BE4`), **`eom_raw_ones=1, eom_gate_en=1`**: gate `eom_bit_sel` to each symbol slot (`0, 1, 3, 2`) & sweep `V_ref_ext` (`ua[4]`) | `ua[4]` + SPI (`0x00,0x03,0x09`) · Host PC | True `50%` CDF for each gated level $V_{0..3}$ (or `87.5/62.5/37.5/12.5%` ungated!) → exact IEEE 802.3cd $\text{RLM}$! |
| **8. `TM1` LC-VCO Tuning, `K_VCO` & Close-In PN** | Sweep `vco_band` (`0..15`) × `V_tune` (`0.2–1.5 V` via `DAC80504` on `ua[2]`); default `div128_sel=0` (`÷512`) | `ua[1]` (`SMA2`) + `ua[2]` + SPI (`0x0D`) · **FSWP / E5052B** | $f_{\text{VCO}} = 512\cdot f_{\text{SMA2}} = f_{\text{ref}}\cdot\text{fcnt}/8$ (`f_ref ≥ 2.8 MHz`). Measure **close-in `10–300 kHz`** PN ($\mathcal{L}_{16\text{G}} = \mathcal{L}_{\text{div}} + 54.19\text{ dB}$, `÷128` up to `1 MHz` `+42.1 dB`); **for `1–100 MHz` PN & sub-ps RMS jitter use bare-die `16 GHz` near-field H-probe (Hook 7)** so divider/buffer floor doesn't mask VCO! |
| **9. True LDO PSRR (9a) & Calibrated PSI-J (9b)** | **9a:** `ZFBT-4R2GW+` ripple on `VAPWR` (`1–50 MHz`). **9b:** `50 Ω`-terminated AWG ripple on `ua[5]` `V_ref` (`1–50 MHz`, de-embed `400 Ω + 5 pF` RC) + on-die `pdn_agg_drv` (`÷2..÷16` = `15.6–125 MHz`) | `VAPWR` bias-T / `ua[5]` + SPI (`0x02,0x03`) · **RF AWG** | **9a:** Direct LDO PSRR via `ATEST` (`001/010`) + eye closure. **9b:** Calibrated $\text{PSI-J} = \Delta T_{\text{eye}} / V_{\text{ldo,pp}}\ [\text{ps/mV}]$! |
| **10. Power Pareto & Calibrated `ΔV_BE` `T_j`** | Sweep `I_ref_ext` (`ua[3]` V-to-I) & `VDPWR` (`1.08–1.55 V`); toggle `0x07[14]` (`1:10` `ΔV_BE`) with `atest_sel=000` | `ua[0]` (`ADS127L11`), `ua[3]`, `INA228`, `TMP117` | Foundry-calibrated linear fit (`Nx=4` cascoded HBT): **$T_j = \frac{\Delta V_{BE} - 55.688\text{ mV}}{0.2150\text{ mV/}^\circ\text{C}}$** (`±0.54 °C` uncalibrated `-40..125 °C`, **`±0.3 °C`** after 1-pt `TMP117` room trim, only `0.39 °C` `VAPWR` drift)! |

---

## 4. Verified 7 On-Chip Instrumentation Hooks & Symmetric-PDN Physical Signoff

| # | On-Chip Instrumentation Hook (`tt_2x2_canary_analog.sp` Rev 5.5) | Real Foundry `ngspice-47` Verified Result (`1.08 V` SS SPI!) |
| :---: | :--- | :--- |
| **1** | **Level-Shifted `V_ref_ext` (`ua[4]`) 2:1 Pass-Gate (`lvl_1v2_to_3v3`)** | **`5.59 µV`** error & **`0.00 µA`** static current @ `1.08 V` SS SPI (`DAC80504` `38 µV/LSB`!) |
| **2** | **8:1 `ATEST` Mux + `rx_los_det_v5` Peak-Rectifier Tap (`em_sig/ref`) → `ua[0]`** | Monotonic scalar peaking: **`-12.20 mV (1G)` → `-3.99 mV (8G)` → `+14.33 mV (16G)`** |
| **3** | **Cascoded `Nx=4` `1:10` `ΔV_BE` Temp Sensor + HV OpAmp (`l=0.60u`)** | **`47.21 mV (-40°C)` · `61.38 mV (+27°C)` · `82.68 mV (+125°C)`** (`±0.54 °C` linear fit, **`0.39 °C`** `VAPWR` drift!) |
| **4** | **Level-Shifted HV-NMOS Track-and-Hold w/ `W/2` Dummy Cancel (`cap_rfcmim`)** | **Signed bipolar capture:** **`+195.6 mV` / `-194.1 mV`** (`97.4%` fidelity; diff-to-SE into `ATEST=111`!) |
| **5** | **`4+1` Channel Switch Matrix (`CH0..CH3` real `rppd+cap_rfcmim` + `RX_EXT_P/N`)** | `CH1` `0.750 UI`, `CH2` (`-11.00 dB`) `0.625 UI`, `CH3` (`-17.49 dB`) `0.359 UI` + matched `50 Ω` AWG port |
| **6** | **HBT-First `÷8 → ÷512` (`31.25 MHz`, default) / `÷128` (`ua[1]`) + `V_tune`/`I_ref`** | **`-0.63 dB`** @ `31.25 MHz` into `400 Ω + 5.0 pF` (`LTC6268`, `f_-3dB = 79.4 MHz`); close-in PN `10–300 kHz` |
| **7** | **7 Per-Block Enables (`en_ldo` `< 1 µA` off!) + `1 µs` RC `vbias_n` Soft-Start + `TM1` H-Probe Window** | Clockless safe-off + `125 °C` clamp `I_q = 3.05 mA` + `-16/+12 mV` soft-start + bare-die `16 GHz` H-probe PN! |

---

## 5. Option B: Digital-Only Single-Rail `1.50 V ± 5%` Canary + Plug-In "$25 SerDes-Eval Pmod"

| Single-Rail `VDPWR` Metric (Retuned Rev 5.5 — ZERO `3.3 V`, ZERO `TopMetal2`!) | Rate / Freq | Measured Eye / Swing | Rail Current | Peak `V_CE` |
| :--- | :---: | :---: | :---: | :---: |
| **`1.50 V` TT `27 °C` TX+RX (`-10.4 dB` `CH2` / `0 dB` `CH1`)** | **`32.0 Gb/s` NRZ** | **`144.6 / 197.0 mVppd` (`0.609 / 0.719 UI`)**, `0` err | `23.6 mA` | `< 1.35 V` |
| **Retuned `1.50 V ± 5%` `3/3` PVT `TM1` `16 GHz` LC-VCO (`rev4_canary_fixes.json`)** | **`14.75 / 15.57 / 16.49 GHz`** (`SS/TT/FF`) | **`815 / 1203 / 1996 mVppd`** | **`2.09–3.30 mA`** | **`1.094 / 1.192 / 1.285 V < 1.40 V`!** |
| **Option B Pmod Hardware (3.3 V Safe!)** | `uo_out[3]` (`÷512`) → **`3.3 V` `NC7SZ125` + `43 Ω` → SMA** (replaces `OPA695` which fails at `3.3 V`!) + SMA RefClk (`clk`) + Scope Triggers + spliced **`VDPWR` Fail-Safe Jumper Mini-Board** (`LT3045` `1.08–1.55 V` hard-clamped + `100 mΩ` `INA228`; requires lifting stock TT daughterboard `1.2 V` LDO jumper & shuttle approval for `1.50 V`). | | | |

> [!NOTE]
> **Option B Honest Scope:** Without `ua[0..5]` pins or an added on-die SAR ADC, Option B performs **100% digital-SPI characterization** (2D EOM bathtubs with `6-bit` internal DAC, BER, Mode 3 lone-`1` / 72-CID gated EOM, `f_VCO/512` close-in phase noise on `uo_out[3]`, and on-die PDN aggressor PSI-J), while **sub-mV noise CDF (`ua[4]`), `ΔV_BE` `T_j` (`ua[0]`), CTLE Bode (`V_los_peak`), and `RX_EXT` AWG tests require Option A (`ua[0..5]`)**.

---

## 6. Complete Verified SPI CSR Register Map ([tt_um_sigelink_2x2_canary.v](../rtl/tt_um_sigelink_2x2_canary.v))

4-pin SPI Mode 0 (`24`-bit `{wr[23], addr[22:16], data[15:0]}`, overshift-saturated, gated by `ena`). **All trigger strobes (`err_inj`, `ber_clr`, `eom_start`, `os_cal_start`, `fcnt_start`, `snap_arm`, `ber_latch`) are edge-triggered and NON-self-clearing** — write `0 → 1 → 0` over SPI!

| Addr | R/W | Reset | Exact Verified Bitfield Definition |
| :---: | :---: | :---: | :--- |
| **`0x00`** | R/W | `0x0100` | `{pam4_en[15], prec_en[14], lb_dig[13], pat_mode[12:10], ch_sel[9:8], atest_sel[7:5], err_burst[4:1], err_inj[0]}` (`prbs_lock` valid for Modes `0–3`; `prec_en` auto-bypassed if `pam4_en=1`) |
| **`0x01`** | R/W | `0x2B56` | `{ffe_pre[15:12], ffe_main[11:8], ffe_post[7:4], ctle_boost[3:0]}` |
| **`0x02`** | R/W | `0x4700` | `{dfe_h1[15:12], vco_band[11:8], pdn_agg_en[7], pdn_agg_div[6:5], pdn_agg_str[4:1], ber_clr[0]}` (**`pdn_agg_div`: `00=÷2, 01=÷4, 10=÷8, 11=÷16` = `15.6–125 MHz` @ `250 MHz`!**) |
| **`0x03`** | R/W | `0x0020` | `{eom_start[15], eom_dwell[14:13], eom_pi[12:6], eom_vref[5:0]}` (`16/256/2048/16384` words + 8-cyc settle; `0.488 ps/LSB` over `2 UI` half-rate PI; `±250 mV` coarse or `ua[4]` fine!) |
| **`0x04/05`** | R/W | `0x0001/0000` | `csr_pat_lo[15:0]` (`0x04`) & `csr_pat_hi[15:0]` (`0x05`) — Mode 3 32-bit arb pattern (default lone-`1`!) |
| **`0x06`** | R/W | `0x0000` | `{os_cal_start[15], fcnt_start[14], os_ovrd_en[13], os_ovrd_val[12:7], snap_arm[6], div128_sel[5], 5'd0}` (`div128_sel=0` default `÷512`) |
| **`0x07`** | R/W | **`0x0000`** | **Boot Safe-Off & Hook Control:** `{rx_ext_en[15], temp_10x_sel[14], vref_ext_sel[13], eom_tap_sel[12], ldo_trim[11:9], clk_src_sel[8:7], blk_en_mask[6:0]}` (`{en_agg, en_pam4, en_dfe, en_rx, en_tx, en_vco, en_ldo}` = **ALL `0` SAFE-OFF!**) |
| **`0x08`** | RO | — | `{os_cal_done[15], fcnt_done[14], eom_done[13], prbs_lock[12], rx_los[11], snap_done[10], 4'd0, rx_os_dac_cfg[5:0]}` |
| **`0x09`** | R/W+RO | `0x0000` | **NEW EOM/BER/Snap Control:** `{eom_raw_ones[15], eom_gate_en[14], eom_word_sel[13:10], eom_bit_sel[9:6], err_trig_snap[5], ber_latch[4], 1'b0, eom_err_cnt[18:16](RO)}` |
| **`0x0A/0B`** | RO | `0x0000` | Atomic `ber_snap_q[15:0]` (`0x0A`) & `ber_snap_q[31:16]` (`0x0B`) — pulse `ber_latch` (`0x09[4]`: `0→1→0`) before reading! |
| **`0x0C/0D`** | RO | `0x0000` | `eom_err_cnt[15:0]` (`0x0C`, combined with `0x09[2:0]` = 19-bit!) & `vco_fcnt_val[15:0]` (`0x0D`: `f_VCO = f_ref × fcnt / 8`, `f_ref ≥ 2.8 MHz`) |
| **`0x10..17`** | RO | `0x0000` | 32-bit Raw Snapshot: `snap_main[0..1]` (`0x10..0x11`, aliased `0x12..0x13`) & `snap_mon[0..1]` (`0x14..0x15`, aliased `0x16..0x17`) |
| **`0x7F`** | RO | **`0xA55A`** | Hardwired Never-Brick Alive Echo (`0xA55A`; unmapped addresses return **`0x22C4`**!) |

---

## 7. Step-by-Step First-Silicon Bring-Up (Option A & Option B) & Diagnostic Tree

### 7.1 Zero-Risk First-Silicon Bring-Up Sequence
1. **Fail-Safe Power-Up (Both Options):** Confirm hardware E-stop released, `ui_in[7] = 1` (`safe_kill`), and `LT3045 EN = LOW` (`10 kΩ` pull-down). Host `RP2040` initializes `AD5270` (`VDPWR = 1.20 V` Option A or `1.50 V` Option B; `VAPWR = 3.30 V` Option A) and `DAC80504` (`0.00 V` on all outputs), THEN raises `LT3045 EN` (protected by `LT3045 ILIM` `60 / 100 mA` hardware limits + `INA228 ALERT` trip!). Verify quiescent `I_VAPWR < 0.1 mA` (`en_ldo = 0` → `< 1 µA` in SPICE!).
2. **SPI Alive & Process Corner Fingerprint:** Set `ena = 1`, release `rst_n = 1`, read `0x7F` (`0xA55A`) and `0x0F` (`0x22C4`). Measure the **Standalone Process Canaries** ([tt2x2_process_canaries.json](../sim/results/tt2x2_process_canaries.json)):
   - *CMOS Ring Osc:* `1.58 GHz` (`TT 1.2 V`), `2.27 GHz` (`TT 1.5 V` / `FF 1.32 V`).
   - *`rppd + cap_cmim` RC Osc:* `107.7 MHz` (`TT 1.2 V`), `147.2 MHz` (`TT 1.5 V`), `166.9 MHz` (`FF 1.32 V`).
   - *Option A `Nx=4` `1:10` `ΔV_BE` (`atest_sel=000`, `0x07[14]=0→1`):* `61.38 mV @ 27 °C`, 1-point trim vs adjacent `TMP117`.
3. **One-by-One Soft-Start Block Bring-Up:** Lower `ui_in[7] = 0`.
   - **Option A (`3.3 V` Dual-LDO):** Enable **`en_ldo`** (`0x07 = 0x0001`), verify `I_VAPWR ≈ 6 mA` (`2× 3.0 mA` bleed+amp, zero thermal runaway!) and read `V_ldo_2v4/2` (`atest_sel=001`) & `V_ldo_2v0/2` (`010`). Next enable `en_vco → en_tx → en_rx → en_dfe` one bit at a time (each block ramps smoothly via its `1 µs` RC `vbias_n` soft-start, limiting LDO droop to `-16 mV`!) while logging `ΔI_dd` on `INA228`.
   - **Option B (`1.50 V` Single-Rail):** Skip `en_ldo`/`ATEST`; enable `en_vco → en_tx → en_rx` directly (`I_VDPWR ≈ 15 → 46 mA`).
4. **3-Tier Clock & Peel-the-Onion Link Bring-Up:** Verify digital loopback (`lb_dig=1`, `4.0 Gb/s` CMOS path) at `10 MHz` (`clk_src_sel=00` on TT `clk` pin) → Backup CMOS RO (`01`) → `16 GHz` `TM1` LC-VCO (`10`, `32 Gb/s` on-die CML engine; `11` `2×` overdrive if `TM1 Q` is degraded) → `CH0` Short (`V_os` SAR + raw-1s `0x09[15]=1` `V_n,rms` CDF) → `CH1` `0 dB` → `CH2` `-11.0 dB` → `CH3` `-17.5 dB` (`dfe_h1` + `prec_en` + `err_trig_snap`)!

### 7.2 "If-It-Fails" Root-Cause Diagnostic Decision Tree

| Observed Bench Symptom | Diagnostic Test Using Never-Brick Hooks | Isolated Root Cause |
| :--- | :--- | :--- |
| **SPI does not answer `0xA55A`** | Check `LT3045` `VDPWR` & `ILIM`; confirm `ena=1`, `rst_n=1`, `ui_in[7]=1`; drop `spi_sclk` to `100 kHz` | `ena=0` mux deselected, `LT3045 EN` still pulled low, or pin swap |
| **Excess `I_VAPWR` when enabling 1 block** | Sweep `I_ref_ext` (`ua[3]` V-to-I) while logging `INA228` `I_dd` vs `I_ref` | Non-linear jump = `46–65 GHz` EF parasitic osc (check `48/18 Ω rppd` damping); flat high = latch-up/short |
| **`TM1` LC-VCO silent (`fcnt = 0`)** | Confirm `f_ref ≥ 2.8 MHz` on TT `clk`; try `clk_src_sel=11` (`2×` overdrive); fall back to `01` (RO) / `00` (Ext `clk`) | `TM1` coil `Q` degraded by fill; threshold `I_osc` directly extracts true silicon `Q` |
| **Raw 32b Snapshot (`0x10..0x11`) all `0`s or `1`s** | Switch `CH0`, **set `os_ovrd_en=1` (`0x06[13]=1`)** and sweep `os_ovrd_val` (`0x06[12:7]`) + `eom_tap_sel` (`0=CTLE`, `1=CH-LA`) | Offset exceeds auto-SAR range, or dead stage isolated via `eom_tap_sel` |
| **Eye closed on `CH2/CH3` but open on `CH1`** | Read RC Process Canary + sweep `V_los_peak` (`atest_sel=101`, `1–16 GHz` scalar Bode) | RC shift `>15%` shifted CTLE zero/channel pole; else adjust `ffe`/`ctle`/`dfe_h1` |
| **Isolated flips vs. DFE bursts on `CH3`** | Arm **`err_trig_snap=1` (`0x09[5]=1`)** + `snap_arm`, compare `prec_en=0` vs `1` & dump `0x10..0x11` | Isolated = thermal noise (verify via `CH0` raw-1s CDF); multi-bit burst = 1-tap DFE error propagation (killed by `prec_en=1`!) |
