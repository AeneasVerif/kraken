# Silicon-Risk Simulation Summary (`Tracks S1–S5`) — `TV0Bio-Harvard` Dual-PDK (`ihp-sg13cmos5l` & `ihp-sg13g2`)

Compact engineering digest of the transistor-level `ngspice-47` (IHP PSP 103.6 OSDI), post-GRT
OpenSTA/SDF gate-level, and Monte Carlo silicon-risk campaigns executed on locked `1,259`-FF
(`2b7251cd7`) `TV0Bio-Harvard` designs across both `TTIHP27a` (`ihp-sg13cmos5l`, 4-Metal) and
`ihp-sg13g2` (5-Metal).

---

## 1. Track S1 — Transient `L·di/dt` PDN Droop, `diet14_v2`, & 18-Point Switched-RC Envelope

- **Engine & Scale:** `ngspice-47` (KLU + `psp103.osdi`), foundry Liberty `.lib` power tables,
  5-zone distributed RLC PDNs (`816` bounded transient runs = `485` Sweeps A–D + `81` Sweep E +
  `232` Sweeps F–H + `18` charge-conserving switched-RC runs across `1.08 V / 1.20 V / 1.25 V`,
  `0` errors), calibrated against `28,000`-cycle gate-level switching (`6,000` `rst360_wfe.hex` +
  `22,000` `quartz_full_soc.hex`: peak `72 / 1,259` FFs, `13 / 37` ICGs, `7 / 24` IOs + SRAM WR).
- **Mandatory `diet14_v2` Split-Stripe PDN (`TTIHP27a` `Metal4`):** Modeling the exact
  `y = 77.725..84.365 µm` obstruction cut (double-ending `VDDARRAY!` via bottom `2.00 µm` tie-bar +
  `x = 852.10 µm` right `VPWR` stripe -> `~3.91 Ω` midpoint vs `diet14_v1`'s `11.49 Ω` cantilever)
  cuts differential `V_WL − V_VDDARRAY` **`7.3×–7.9×`**:
  - Under `35%` SRAM array stress: **`0.0 mV`** (Slow) / **`0.1 mV`** (Typ/Fast) vs `diet14_v1` `17.3 / 23.9 / 33.5 mV`.
  - Under pessimistic `50%` stress with `4×` weak internal M3 mesh: **`4.8 / 6.9 / 10.2 mV`** (Slow/Typ/Fast)
    vs `diet14_v1` **`38.1 / 53.0 / 74.7 mV`**, staying within `4.6 mV` (Slow) of `ihp-sg13g2` `TopMetal1`.
- **On-Tile MOSCAP Decap Floors (`decap_8 = 38.5 fF` nom / `33.77–33.88 fF` PSP103 Slow; `decap_4 = 19.2 fF` nom / `16.90–17.07 fF` Slow):**
  - `ihp-sg13g2`: **`≥ 45.0 pF`** nominal (**`≥ 39.5 pF`** PSP103 Slow).
  - `TTIHP27a` (`ihp-sg13cmos5l`, `diet14_v2`): **`≥ 50.0 pF`** minimum (`≥ 44.0 pF` PSP103 Slow), `65 pF` target
    (`50 MHz` Slow GLS-peak droop improves `221 mV @ 25 pF -> 186 mV @ 50 pF -> 166 mV @ 65 pF`).
  - ESR insensitivity verified across `4 / 50 / 120 Ω/cell` (`< 0.3 mV` delta).

### Full 18-Point Charge-Conserving Switched-RC (`Q = C · V_eff`) Envelope (`85 MHz`, `R_pg = 4 Ω`, `L_pkg = 5 nH`, `250 pF` TT Shuttle Ring)

Cross-checked against Track S5's `6σ` global `RM_IHPSG13_1P_256x32` write floor (**`0.95 V` safe** /
**`0.90 V` hard `6σ` global `WTV_min` ceiling**):

| PDK / PDN | Supply `V_DD` | Workload | Core Droop | `u_sram` Min `VDD!` | `u_sram` Min `VDDARRAY!` | Margin vs `0.95 V` | Margin vs `0.90 V` | `S5 6σ` Write Verdict |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `sg13g2` (`47.9 pF`) | `1.08 V` | `gls_real_peak` | `219.9 mV (20.4%)` | `0.8578 V` | `0.8638 V` | `-92.2 mV` | `-42.2 mV` | Below `0.90 V` hard floor |
| `sg13g2` (`47.9 pF`) | `1.08 V` | `mitigated_stagger` | `312.2 mV (28.9%)` | `0.7689 V` | `0.7754 V` | `-181.1 mV` | `-131.1 mV` | Below `0.90 V` hard floor |
| `sg13g2` (`47.9 pF`) | `1.08 V` | `wc_ttmux_0p5pF` | `339.1 mV (31.4%)` | `0.7427 V` | `0.7486 V` | `-207.3 mV` | `-157.3 mV` | Below `0.90 V` hard floor |
| `cmos5l diet14_v2` (`50 pF`) | `1.08 V` | `gls_real_peak` | `221.6 mV (20.5%)` | `0.8513 V` | `0.8671 V` | `-98.7 mV` | `-48.7 mV` | Below `0.90 V` hard floor |
| `cmos5l diet14_v2` (`50 pF`) | `1.08 V` | `mitigated_stagger` | `316.7 mV (29.3%)` | `0.7635 V` | `0.7802 V` | `-186.5 mV` | `-136.5 mV` | Below `0.90 V` hard floor |
| `cmos5l diet14_v2` (`50 pF`) | `1.08 V` | `wc_ttmux_0p5pF` | `344.2 mV (31.9%)` | `0.7372 V` | `0.7533 V` | `-212.8 mV` | `-162.8 mV` | Below `0.90 V` hard floor |
| `sg13g2` (`47.9 pF`) | `1.20 V` | `gls_real_peak` | `270.7 mV (22.6%)` | `0.9257 V` | `0.9341 V` | `-24.3 mV` | `+25.7 mV` | Marginal (`0.90–0.95 V`) |
| `sg13g2` (`47.9 pF`) | `1.20 V` | `mitigated_stagger` | `381.0 mV (31.8%)` | `0.8200 V` | `0.8285 V` | `-130.0 mV` | `-80.0 mV` | Below `0.90 V` hard floor |
| `sg13g2` (`47.9 pF`) | `1.20 V` | `wc_ttmux_0p5pF` | `413.8 mV (34.5%)` | `0.7882 V` | `0.7961 V` | `-161.8 mV` | `-111.8 mV` | Below `0.90 V` hard floor |
| `cmos5l diet14_v2` (`50 pF`) | `1.20 V` | `gls_real_peak` | `272.4 mV (22.7%)` | `0.9172 V` | `0.9386 V` | `-32.8 mV` | `+17.2 mV` | Marginal (`0.90–0.95 V`) |
| `cmos5l diet14_v2` (`50 pF`) | `1.20 V` | `mitigated_stagger` | `385.7 mV (32.1%)` | `0.8133 V` | `0.8358 V` | `-136.7 mV` | `-86.7 mV` | Below `0.90 V` hard floor |
| `cmos5l diet14_v2` (`50 pF`) | `1.20 V` | `wc_ttmux_0p5pF` | `418.9 mV (34.9%)` | `0.7819 V` | `0.8033 V` | `-168.1 mV` | `-118.1 mV` | Below `0.90 V` hard floor |
| `sg13g2` (`47.9 pF`) | `1.25 V` | `gls_real_peak` | `289.3 mV (23.1%)` | **`0.9568 V`** | **`0.9658 V`** | **`+6.8 mV`** | **`+56.8 mV`** | **SAFE (`>= 0.95 V`)** |
| `sg13g2` (`47.9 pF`) | `1.25 V` | `mitigated_stagger` | `406.1 mV (32.5%)` | `0.8450 V` | `0.8541 V` | `-105.0 mV` | `-55.0 mV` | Below `0.90 V` hard floor |
| `sg13g2` (`47.9 pF`) | `1.25 V` | `wc_ttmux_0p5pF` | `440.7 mV (35.3%)` | `0.8113 V` | `0.8197 V` | `-138.7 mV` | `-88.7 mV` | Below `0.90 V` hard floor |
| `cmos5l diet14_v2` (`50 pF`) | `1.25 V` | `gls_real_peak` | `290.7 mV (23.3%)` | **`0.9475 V`** | **`0.9711 V`** | `-2.5 mV` | **`+47.5 mV`** | Marginal (`0.90–0.95 V`) |
| `cmos5l diet14_v2` (`50 pF`) | `1.25 V` | `mitigated_stagger` | `410.9 mV (32.9%)` | `0.8376 V` | `0.8623 V` | `-112.4 mV` | `-62.4 mV` | Below `0.90 V` hard floor |
| `cmos5l diet14_v2` (`50 pF`) | `1.25 V` | `wc_ttmux_0p5pF` | `445.9 mV (35.7%)` | `0.8045 V` | `0.8280 V` | `-145.4 mV` | `-95.5 mV` | Below `0.90 V` hard floor |

- **Bring-Up Rule:** Target **`Typ 1.20 V`** (`+17 to +26 mV` above `0.90 V` hard `6σ` floor) or **`1.25 V`**
  (+50 mV lab trim -> `0.948–0.957 V` `VDD!`, `0.966–0.971 V` `VDDARRAY!`), insert a **1-cycle NOP stagger**
  after `WFE` wake before heavy SRAM writes (`−25 mV` peak droop), and shmoo `40/50/62.5/75/85 MHz` to avoid
  `L_pkg · C_ring` resonance notches (`+37–51 mV`).

---

## 2. Track S2 — Transistor-Level Analog / Mixed-Signal (`10b ΣΔ-DAC`, `HW PWM`, `Mode-1 ΣΔ AdcAssist`)

- **Foundry Input Pads (`ngspice-47`, native PDK libraries):**
  - `sg13cmos5l_IOPadIn`: `3.3 V` IOVDD HV inverter -> crisp **`V_th = 1.653 V`** (`0.501 × IOVDD`,
    `0` static hysteresis, `1.28%` `p2c` mid-rail dwell).
  - `sg13g2_IOPadIn`: thick-oxide HV inverter powered off `1.2 V` VDD -> **`V_th = 0.589 V`**
    (`0.178 × IOVDD`, weak inversion, `85–109 mV` `1 µs`-ramp lag, `13.75%` `p2c` dwell).
- **Track S2a (`uo_out[7]` DAC / PWM):**
  - `10b ΣΔ-DAC (Mode 00)` at `55–85 MHz` suffers `32–176 LSB` mid-scale V-bowing INL (`3.4–5.5 ENOB`)
    due to `IOPadOut4mA/16mA` edge asymmetry (`+1.0–2.0 ns` skew through TT mux RC); recovers to `7.60 ENOB` at `12 MHz`.
  - **`Prescaled HW PWM Mode 01 (/1)` + 2-pole RC (`2× 10 kΩ 0.1% + 2× 47 nF C0G/NP0`, `f_c = 339 Hz`):**
    **`0.06–0.53 LSB` INL**, **`9.84–9.85 ENOB`**, **`0.17 mVpp` (`0.05 LSB`) ripple**, true `100%` (`3.30000 V`, `0.00 LSB`) at `0x3FF`.
- **Track S2b (`uo_out[6]` -> `ui_in[2]` Mode-1 `ΣΔ AdcAssist`):**
  - Removal of `/4` is validated (`MeanRun = 3.8` on `5l` / `13.5` on `g2` at `85 MHz` + `25 ns` mux).
  - **`divSel = 1 (/16)` + `winSel = 1 (4096)`** with `R1 = R2 = 47 kΩ (0.1%)`, `C = 2.2 nF (C0G/NP0)` (`τ = 51.7 µs`):
    - `TTIHP27a` (`sg13cmos5l`) raw pad: **`7.99–8.68 ENOB`** (`1.59–2.86 LSB` INL post-2pt-cal across `ss/tt/ff`).
    - External `TLV3501` comparator (recommended for zero-cal on `5l` and **strongly recommended** on `sg13g2`):
      **`6.6–12.0 mV` zero-cal raw accuracy**, **`7.57–8.46 ENOB`**, **`0.0059%` mid-rail dwell**.

---

## 3. Track S3 — Tiny Tapeout Shuttle-Mux QSPI SOA (`S3a`) & 2-Chip `BIO-Bus8` (`S3b`)

- **Frozen Evidence SHA-256 (`track_s3/results.json`):**
  `44f03e92edb6641d32af69ebf047794ddc237d3b012ae19373e40cfbb9dab60d` (locked `1,259`-FF `2b7251cd7`
  netlists; `2,518` coupled FFs in `S3b`; `0` errors).
- **Post-GRT Slow (`1.08 V, 125 °C`) Internal Chip RT Calibration:**
  - `ihp-sg13cmos5l`: `CLK->SCK = 6.819 ns`, `uio_in[2]->RX = 2.656 ns` (**`9.475 ns`** Slow RT; `3.944 ns` Fast).
  - `ihp-sg13g2`: `CLK->SCK = 4.520 ns`, `uio_in[2]->RX = 2.423 ns` / `SD0 = 3.215 ns` (**`6.94–7.74 ns`** Slow RT; `3.217 ns` Fast).

### Track `S3a` — QSPI Shuttle-Mux SOA (`184` Bounded Runs = `176` STA-Calibrated + `8` Real `$sdf_annotate`)

- **`0 / 184` Protocol / Timing Violations:** `t_DS >= 2 ns`, `t_DH >= 2 ns`, `t_SLCH >= 5 ns` (min `13.87 ns`),
  `t_CHSH >= 5 ns` (min `6.50 ns`), `t_SHSL >= 10 ns` (min `62.50 ns`), `t_SHQZ = 5.0–7.0 ns` (`0` bus fights), `0-X`,
  `T4` Flash RO, and `R1` `0xF` mode-byte.
- **Extreme `28 ns / 28 ns` TT Shuttle-Mux (`56 ns` mux RT + `±3 ns` lane skew + Slow `1.08 V, 125 °C`):**
  **PASS at `25.0 MHz`** on BOTH `ihp-sg13cmos5l` (`R18` Slow SDF, `SDF ERROR = 0`) AND `ihp-sg13g2`
  (`Run36` Slow SDF, `SDF ERROR = 0`) across `0x03` boot, `0xEB` Quad XIP, `APS6404L` PSRAM, and Raw SPI Modes 0–3.

| `T_mux` (out/in) | `cmos5l` Slow `T_rt` | `cmos5l` Cold Boot (`sd=1,rl=0`) Ceiling | `cmos5l` Post-Boot (`sd=1,rl=1`) Ceiling | `sg13g2` `sd=1,rl=1` Verified (`0x03`/`0xEB`/`PSRAM`/`Raw`) |
| :---: | :---: | :---: | :---: | :---: |
| `5 / 5 ns` | `31.48 ns` | `63.5 MHz` (`50 MHz` verified) | `127.1 MHz` | `66.7 / 66.7 / 66.7 / 66.7 MHz` |
| `10 / 10 ns` | `41.48 ns` | `48.2 MHz` (`33 MHz` verified) | `96.4 MHz` | `50.0 / 50.0 / 50.0 / 50.0 MHz` |
| `15 / 15 ns` | `51.48 ns` | `38.9 MHz` (`33 MHz` verified) | `77.7 MHz` | `33.0 / 33.0 / 33.0 / 33.0 MHz` |
| `20 / 20 ns` | `61.48 ns` | `32.5 MHz` (`25 MHz` verified) | `65.1 MHz` | — |
| `28 / 28 ns` | `77.48 ns` | `25.8 MHz` (**`25 MHz` Slow SDF PASS**) | `51.6 MHz` | **`25.0 / 25.0 / 25.0 / 25.0 MHz`** (Slow SDF PASS) |

*(Note: Pass-5D Feature `F` extends `rxLate = 1` to `RAW_SPI` `CPHA = 0` Modes 0 & 2, lifting the Pass-5BC `sd = 0, rl = 1` Raw-SPI bottleneck verified in `S3a`.)*

### Track `S3b` — Coupled 2-Chip `BIO-Bus8` (`8+1`, `2,518` FFs Coupled)

- **`9 / 9` PASS (100%):** `0` hangs, `0` X-propagation, `0` lost bytes (`20/20` verified/case), `SDF ERROR = 0`.
- Verified across `+2%`, `-2%`, and extreme **`4.08%` differential drift** (`49.0 MHz` vs `51.0 MHz`),
  `15 ns` TT mux per chip (`30 ns` RT), `10 ns` and `40 ns` open-drain RC pull-up rise, wired-AND `BCLK`
  clock-stretching (`20` stretches/run, up to `3,435 ns`), deep `WFI` + `EXTI_PEND = 0x5A` wake,
  and simultaneous bus collision (`bus = 0xFC`) with deterministic arbitration & retry (including a
  full coupled Post-GRT Slow `$sdf_annotate` run on `ihp-sg13cmos5l` `R18`, `63,453` cycles).

---

## 4. Track S4 — Async CDC Metastability, Partial-Reset Brown-Out, & `ena` Deselect

- **3/3 Targets PASS** (`rtl_p5bc_hard`, `sg13g2_cg16_fmax_N8`, `cmos5l_area_N8`):
  - **Structural CDC Audit:** `8/8` `uiSync1` and `8/8` `uioSync1` (AON) stage-1 FFs have strict `fanout = 1`
    exclusively into stage-2 `uiSync2`/`uioSync2`; `u_sram.A_DLY` tied to `tiehi`, `A_BIST_*` tied to `tielo`.
  - **Metastability & Active-Control Breach:** `110` `uiSync1` X-pulses + `66` slips and `41` `uioSync1`
    X-pulses + `25` slips -> **`0` X-escapes**; forced mid-execution stage-2 breaches preserve `0` SRAM tie, `T2`, and `T4` errors.
  - **Reset & Brown-Out:** `20/20` fine `rst_n` phases, `9/9` sub-cycle glitches (`2/5/9 ns`), and `6/6`
    partial-reset brown-out FF subsets (`AON-only`, `Gated-only`, `25%/50%/75%` random, `QSPI-only`) -> **`0` safety glitches**, 100% clean recovery.
  - **`ena` Deselect (`5/5` PASS with `rst_n`):** Immediate async `T2` bus release (`uio_oe = 8'h00`, `0` glitches).
    **Board Rule (`S4-VULN-1`):** Never toggle `ena` `1 -> 0 -> 1` without pulsing `rst_n = 0`, because
    background I-Cache prefetch can be mid-`0xEB` transfer when `ena` drops.

---

## 5. Track S5 — `RM_IHPSG13_1P_256x32` 6T Bitcell MC & Boot-TRNG `CLMUL` Toeplitz Stress

- **6T Bitcell (`MN0/1` `300/130 nm`, `MN2/3` `300/130 nm`, `MP0/1` `150/130 nm`, `β = 1.0`, `γ = 0.5`):**
  Across `1,400` PSP 103.6 Monte Carlo cells (`7,000` operating points across 7 corners × `0.90–1.20 V`):
  - Local mismatch (`N = 200`/corner): `> 63.4 mV` `6σ` `RSNM` (`FS@125 °C`) and `> 68.0 mV` `6σ` `WTV_min` (`SF@125 °C`) down to `0.90 V`.
  - Global die-to-die (`mos_tt_stat@125 °C`): `6σ` `WTV_min = 0.30 mV` at `0.90 V` vs **`29.52 mV` at `0.95 V`** and `57.89 mV` at `1.00 V`
    -> establishes **`0.95 V` safe / `0.90 V` hard** Track-S1 PDN write floor.
- **Power-Up PUF & Reboot TRNG (`6,400+` transient MC runs):**
  - Inter-cell Static PUF (`2,400` runs across `1/10/100 µs` ramps & `0–5%` cap asymmetry): `H_min = 0.798–1.000 b/b`
    (`4,821–6,214` bits conservative 99% UCB min-entropy per 1 KB array -> `> 9×` margin for `128b`/`256b` PUF).
  - Intra-cell Reboot TRNG (`4,000` runs): `267.6–607.6` bits/KB in physical `sqrt(kT/C)` (`1.66–2.83 mV_rms`)
    bracket (passes `128b` LHL/SP 800-90B; mix multi-boot or RO/counter entropy for `256b` fresh-boot TRNG).
- **RV32 `Zbkc` `CLMUL`/`CLMULH` Toeplitz Extractor (`60,000` keys):**
  `0` bit mismatches vs exact GF(2) matmul, `0` key collisions, `15/15` scenarios pass empirical Šidák uniformity
  (`p_sidak >= 0.011`), and LHL/SP 800-90B bounds accurately flag under-entropic inputs.
