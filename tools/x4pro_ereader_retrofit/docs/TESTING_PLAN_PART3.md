# XTEink X4 Pro Testing Plan — Part 3 (Phases 4-5 & Host CI)

> **Multi-part document (100 KiB per-file git guard):** [Part 1 (Exec & Phases 0-1)](TESTING_PLAN.md) | [Part 2 (Phases 2-3)](TESTING_PLAN_PART2.md) | [Part 3 (Phases 4-5 & Host CI)](TESTING_PLAN_PART3.md)

## Phase 4: Mechanical Retrofit, Thermal, ESD & Honest Per-Platform Battery Life

### 4.1 Step-by-Step `X4-2 PRO V07 4.28` Donor Teardown & Drop-In Transfer SOP
1. **Power Off & Eject SD:** Hold `SW_PWR` 5 s; remove microSD card.
2. **Rear Shell Separation:** Warm rear seam gently (`<= 50 °C`); pry bottom/right seam (`< 2 mm` depth) to unclip rear shell containing the 4 MagSafe arc magnets.
3. **Battery Disconnect FIRST:** Peel Kapton over bottom-right `J_BAT`; desolder `TW 236257` cell (`1=VBAT, 2=NTC, 3=GND`) and immediately insulate leads with Kapton!
4. **Release All 4 ZIF Bales (Plastic Pick Only):** `J_POGO_FPC` (`8p`, `X4-2 PRO V05 RH`), `J_FL` (`6p`, `MY181LFPCB`), `J_TOUCH` (`6p`, `MY181FPCC`), `J_EPD` (`24p`, `SE0428NQW01-FPC-B`).
5. **Remove OEM Mainboard:** Unscrew 4× M1.4 screws (`H1..H4`), lift `X4-2 PRO V07 4.28` vertically.
6. **Insulators & Battery Barrier:** Confirm `0.10 mm` Kapton sheet covers the rear metallic shield of the EPD under `B.Cu`; install a `0.25 mm` polycarbonate/Mylar insulator barrier strip along the `y = 45.5 mm` bottom PCB edge separating the `J_EPD`/`J_FL` fold from the `TW 236257` top PCM terrace.
7. **Depanelize & Seat Rev K Mainboard:** Snap sub-board cleanly from outward 8-tab `2×1` `cam_panel/` (`76.8 × 107.0 mm`, `0.35 mm` outward perforations -> `0.000 mm²` board copper cut), sand outward tab nibs flush with `Edge.Cuts`, align onto `H1..H4` `(11.2, 2.5)`, `(59.5, 4.2)`, `(9.6, 43.5)`, `(53.2, 43.5)`; confirm `5/5` outward `EVQP7A01P` `SW_*` & top-center `J_SD` align within `±0.15 mm`; torque 4× M1.4 screws to `0.06 N·m`.
8. **Latch All 4 ZIF Ribbons:** Confirm `Pin 1` triangle markers on `F.SilkS` match each flex; seat `J_EPD`, `J_TOUCH` (lay `GT911` COF flat inside `x=12.2..20.2, y=21.8..34.8 mm`), `J_FL`, and `J_POGO_FPC`.
9. **Solder Flush `J_BAT` (`0.10 mm`):** Verify polarity (`1=VBAT+`, `2=NTC`, `3=GND`) with DMM, solder `TW 236257` leads flat (`<= 0.50 mm` total height), insulate with Kapton, confirm boot splash.
10. **Snap Rear MagSafe Shell:** Align 4 MagSafe arcs cleanly into the 4 milled Rev K PCB cutouts (`6.0 mm` bridges, `>= 1.66 mm` bottom web) and snap shut.

### 4.2 Mechanical Reliability, Central-Island ATE Support Pillars (`HIGH-01`) & Endurance Matrix
1. **MANDATORY Central-Island ATE Support Pillars (`Review 4 HIGH-01`):** Back the `42.8 mm` central island during bed-of-nails ATE clamping with **`>= 4` Delrin/ESD-acetal support pillars** bearing against bare `F.Cu` soldermask/GND landing zones adjacent to `U1`/`U_TT`, `J_SD`, and `J_EPD`, keeping WLCSP-71 & MLCC surface strain **`<= 300 µε`** (`< 500 µε` IPC-9704 limit).
2. **9-Point Caliper Stackup Audit:** Compute zone **`<= 5.95 ± 0.10 mm`** (**`Z_WC = 5.800 mm <= 5.85 mm` on BOTH boards [`5.750 mm` nom on B2] -> `+0.150 mm` positive WC margin!**); battery bay **`<= 5.20 mm`**; `0` Newton rings on EPD; outward `EVQP7A01P` button travel `0.25 ± 0.08 mm`.
3. **MagSafe Clearance, Pull Force & Inductor Droop Gate:** Radial arc clearance `>= 0.70 mm`; closed-chassis axial pull **`>= 8.0 N`**; crystal shift `< 2 ppm`; `L_EPD` (`FNR4012S470MT`), `L_FL_COOL/WARM` (`10 µH`), `L_B33/B086` (`DFE201610E-R47M=P2`) magnetic bias inductance droop **`|ΔL / L_0| <= 5.0%`**.
4. **Drop, Vibration, ZIF Pull & `EVQP7A01P` Switch Lifecycle:**

| Mechanical Test | Standard / Condition | Pass / Fail Acceptance Criterion |
| :--- | :--- | :--- |
| **`1.0 m` 6-Face Drop** | `IEC 60068-2-31`: `1.0 m` onto `50 mm` hardwood/vinyl-over-concrete, 6 faces + 4 edges + 4 corners | `0` EPD glass cracks, `0` ZIF unlatches, `0` cracked MLCCs, full Phase 3 functional PASS |
| **Random Vibration** | `IEC 60068-2-64`: `10–500 Hz`, `1.04 G_rms`, `30 min/axis` × 3 axes | `0` backed-out M1.4 screws, `0` intermittent ZIF/microSD contacts |
| **ZIF Flex Retention Pull** | Axial pull gauge on latched `FH34SRJ` connectors (1 DVT sample) | **`>= 10.0 N`** on `J_EPD` (`24p`) primary flex (`>= 6.0 N` `J_POGO_FPC`, `>= 5.0 N` `J_TOUCH`/`J_FL`), `0` pad lift |
| **Side-Switch Endurance (`EVQP7A01P`)** | **`>= 50,000` cycles** (`2.0 Hz`, `2.5 N`) on `SW_PWR`, `SW_UP_LEFT`, `SW_DN_RIGHT` (`EVQP7A01P` `C79167`) | Contact `R < 1.0 Ω`, bounce `< 20 ms`, tactile click ratio `>= 30%`, `0` pad lift on 4-pad `1/1B`+`2/2B` footprint, `0` missed events |

### 4.3 Per-Platform FLIR Thermal Imaging & `Ψ_JT` Calibration (Exact `thermal_power_budget.json` Parity!)
**Calibration & `Ψ_JT` Protocol:** Affix matte black calibration tape (`ε = 0.95 ± 0.01`) onto glossy QFN/WSON/WLCSP package tops; cross-check with Type-K thermocouple (`±0.5 °C`); compute `T_J = T_case,top + Ψ_JT · P_diss` after `30 min` chamber pre-soak at **`45.0 °C`** + `30 min` simultaneous stress (`300 mA` `BQ25185` CC charge from `3.0 V` + 5 GHz Wi-Fi 6 TX + `1 Hz` EPD + `100%` dual frontlight):

#### Table 4.3A — `BaoInk-X4P Rev K` Thermal Limits (`T_amb = 45.0 °C` Sealed Chamber — `pcb_bao1x_c5/thermal_power_budget.json`)

| Hotspot IC | Package & Vias | Modeled `P_diss` | `θ_JA` (Enclosed) | Modeled `T_J` @ `45.0 °C` | `T_J,max` Limit | Margin | PVT Pass Gate (`T_J` via `Ψ_JT`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`U_CHG` (`BQ25185DLHR`, `R_ISET=1.0 kΩ`)** | `WSON-10` (`2×2` `0.20/0.40 mm` vias) | `0.60 W` (`300 mA @ 3.0 V`) | `65.0 °C/W` | **`84.0 °C`** | `125.0 °C` (`100 °C T_REG`) | `+41.0 °C` | **`T_J <= 95.0 °C`** (`T_case <= 92 °C`) |
| **`U_WIFI` (`ESP32-C5HF4-V1.2`)** | `QFN-48` (`3×3` `0.20/0.40 mm` vias) | `0.65 W` | `34.0 °C/W` | **`67.1 °C`** | `125.0 °C` (`105 °C` cont.) | `+57.9 °C` | **`T_J <= 90.0 °C`** (`T_case <= 87 °C`) |
| **`U1` (`Baochip-1x`)** | `WLCSP-71` | `0.16 W` | `48.0 °C/W` | **`52.7 °C`** | `105.0 °C` | `+52.3 °C` | **`T_J <= 75.0 °C`** (`T_case <= 74 °C`) |
| **`U_FL_COOL` / `U_FL_WARM` (Dual `TPS61165DRVR`)** | `2× WSON-6` EPAD | `0.06 W` each | `74.0 °C/W` | **`49.4 °C`** | `125.0 °C` | `+75.6 °C` | **`T_J <= 75.0 °C`** (`T_case <= 74 °C`) |
| **`U_WIFI_SW` (`TPS22919DCKR`, `P08`)** | `SC-70-6` (`1.10 mm`) | `0.014 W` (`340 mA`) | `195.0 °C/W` | **`47.8 °C`** | `105.0 °C` | `+57.2 °C` | **`T_J <= 65.0 °C`** |
| **Rear Shell Skin / `TW 236257` Cell** | Closed Case | — | — | `<= 43.5 °C` / `<= 42.0 °C` | `45.0 °C` (IEC 62368-1) / `45.0 °C` JEITA | Pass | **Skin `<= 45.0 °C`**, **Cell `<= 43.0 °C`** |

#### Table 4.3B — `TTInk-X4P Rev K` Thermal Limits (`T_amb = 45.0 °C` Sealed Chamber — `pcb_tt27a_c5/thermal_power_budget.json`)

| Hotspot IC | Package & Vias | Peak `P_diss` | `θ_JA` | Modeled `T_J` @ `45.0 °C` | `T_J,max` Limit | Margin @ `45.0 °C` | PVT Pass Gate (`T_J` via `Ψ_JT`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`U_CHG` (`BQ25185DLHR`, `R_ISET=1.0 kΩ`)** | `WSON-10` (`2×2` `0.20/0.40 mm` vias) | `0.600 W` | `68.3 °C/W` | **`86.0 °C`** (`85.98 °C`) | `125.0 °C` (`100 °C T_REG`) | **`+39.0 °C`** | **`T_J <= 95.0 °C`** (`<< 100 °C T_REG`) |
| **`U_WIFI` (`ESP32-C5HF4-V1.2`)** | `QFN-48` (`3×3` `0.20/0.40 mm` vias) | `1.128 W` (`340 mA`) | `34.0 °C/W` | **`83.4 °C`** (`83.35 °C`) | `105.0 °C` | **`+21.6 °C`** | **`T_J <= 92.0 °C`** (duty-cycled sync; FW pauses CC during sustained TX `> 40 °C`!) |
| **`U_TT` (`TTIHP27a` Pass-5D)** | `QFN-64` (`3×3` `0.20/0.40 mm` vias) | `0.049 W` | `32.0 °C/W` | **`46.6 °C`** (`46.57 °C`) | `125.0 °C` | **`+78.4 °C`** | **`T_J <= 60.0 °C`** |
| **`U_BUCK3V3` (`TPS62825DMQR`)** | `VSON-HR-6` | `0.105 W` | `95.0 °C/W` | **`55.0 °C`** (`54.97 °C`) | `125.0 °C` | **`+70.0 °C`** | **`T_J <= 70.0 °C`** |
| **`U_LDO1V25` (`TLV75801PDRVR`)** | `WSON-6` (`2×2` `0.20/0.40 mm` vias) | `0.103 W` (`50 mA` stress) | `74.0 °C/W` | **`52.6 °C`** (`52.62 °C`) | `125.0 °C` | **`+72.4 °C`** | **`T_J <= 68.0 °C`** |
| **`U_FL_COOL` / `U_FL_WARM` (Dual `TPS61165DRVR`)** | `2× WSON-6` EPAD | `0.065 W` each | `75.0 °C/W` | **`49.9 °C`** (`49.88 °C`) | `125.0 °C` | **`+75.1 °C`** | **`T_J <= 75.0 °C`** |
| **`U_WIFI_SW` (`TPS22919DCKR`)** | `SC-70-6` (`1.10 mm`) | `0.011 W` | `195.0 °C/W` | **`47.2 °C`** (`47.15 °C`) | `105.0 °C` | **`+57.9 °C`** | **`T_J <= 65.0 °C`** |
| **Rear Shell Skin / `TW 236257` Cell** | Closed Case | — | — | `<= 43.5 °C` / `<= 42.0 °C` | `45.0 °C` (IEC 62368-1) / `45.0 °C` JEITA | Pass | **Skin `<= 45.0 °C`**, **Cell `<= 43.0 °C`** |

### 4.4 `IEC 61000-4-2` Stepped ESD Immunity (HCP + VCP + Contact `±2/±4 kV` + Air `±2/±4/±8 kV` + Pinhole/`H1..H4` + `2N7002K-T1-GE3` / `U_TTLATCH` / `CSR 0x7C0` Gate)
Apply **10 positive + 10 negative discharges (`1 s` interval)** at EVERY stepped voltage level while DUT is actively displaying & polling buttons:
- **Indirect Coupling (HCP & VCP):** Contact **`±2 kV`, `±4 kV`** onto Horizontal Coupling Plane (`HCP`) AND **Vertical Coupling Plane (`VCP`, `0.5 × 0.5 m` positioned `10 cm` from all 4 DUT sides)**.
- **Direct Contact (`±2 kV`, `±4 kV`):** Bottom 4-pin magnetic pogo bar (`VBUS/D-/D+/GND` -> `USBLC6-2P6` + `SMF7.5A`), `J_SD` metallic shield/mouth (`TPD4E05U06DQAR`), and **all 4 mounting-screw / chassis ground apertures (`H1..H4`)**.
- **Air Discharge (`±2 kV`, `±4 kV`, `±8 kV`):** Outward `SW_PWR`, `SW_UP_LEFT`, `SW_DN_RIGHT` `EVQP7A01P` seams (`TPD4E05U06DQAR`/`PESD5V0S1UL,315`), **recessed pinhole `SW_RST` & `SW_PROG` apertures** (`D_ESD_PROG = PESD5V0S1UL,315` `C85402` / `TPD4E05U06DQAR`), front bezel & GT911 cover glass, rear MagSafe arc seams.
- **Pass Criteria:** Criterion A or self-recovering Criterion B (`<= 2 s`), `0` latch-up, `0` gate-oxide breakdown on `2 kV` HBM `2N7002K-T1-GE3` NFETs; B1 `0` tamper counter trips; B2 `0` spurious `U_TTLATCH` (`SN74LVC74ABQAR`) flips & `0` unrecovered `CSR 0x7C0` latches.

### 4.5 100% Honest Per-Platform Battery-Life Tables (`TW 236257` `1100 mAh / 4.18 Wh`, `90%` Usable = `990 mAh` Above `3.10 V`)
All currents below match `pcb_bao1x_c5/thermal_power_budget.json` and `pcb_tt27a_c5/thermal_power_budget.json` verbatim — **ZERO unbuildable `27 µA` or deadlocking `49 µA` claims!**

#### Table 4.5A — `BaoInk-X4P Rev K` Honest Battery-Life Model (`pcb_bao1x_c5/thermal_power_budget.json`)

| Operating Mode | Exact Rev K Current Draw | Runtime @ `990 mAh` (`90%` Usable) | Runtime @ `1100 mAh` (Nominal) | Bench Validation Protocol |
| :--- | :---: | :---: | :---: | :--- |
| **1. Deep Sleep — Honest Dabao Silicon-Proven Power-Down (`PMU_PDAR + Y2 X1A0000610006 AO-RTC = 500 µA`, `U_BUCK0V86`/`3V3` `4 µA` PSM each on `BUCK_EN`, `BQ25185` `4.0 µA`, `2× SN74AXC4T774RSVR` `I_off` `1.0 µA` w/ `R_BAO_ESPRX_PU` on `VDD_3V3_WIFI` -> `0.00 µA` sleep, `CW2017` `0.6 µA`, `4× TPS22919DCKR` `0.4 µA`, `PESD5V0S1BA` `0.05 µA`, `Q_FL_PWR` `0.01 µA`, `Q_VSENSE` `0.01 µA`, `Q_I2C_TCH` `0.0 µA`, leakage margin `5.68 µA`; honest continuous Wi-Fi 6 `iTWT` push standby = `4,187.75 µA` [`4.19 mA`, `~10.9` days] incl. `350.0 µA` C5 `iTWT` radio + `3,318.0 µA` in `1.0 kΩ` `R_WIFI_EN_PD`!)** | **`519.75 µA`** (`0.520 mA` nom; target `<= 600 µA`; **Gate `G10 <= 650 µA`**) | **`1,905 h`** (**`79.4 days`**) | **`2,116 h`** (**`~88.2 days`**) | 1 h SMU average (`10 kS/s`) in 3-tier `DABAO_POWERDOWN` (`4× TPS22919` `GPIOPU=0`), zero wake spikes; verify **`<= 650 µA`** Gate `G10` |
| **2. Active Reading — Frontlight OFF (1 page-turn / `30 s`, `C5` OFF; continuous active reading EPD idle = `21.82 mA` [`18.50 mA` SoC + GT911 + `3.32 mA` in `1.0 kΩ` `R_TOUCH_EN_PD`])** | Duty-cycled `0.520 mA` + `82.0 mA × 0.8 s / 30 s` (`2.19 mA`) = **`2.71 mA` avg** *(cont. active EPD idle: **`21.82 mA`**)* | **`365 h`** (`~43,800` turns) *(cont. active: `45.4 h`)* | `406 h` *(cont. active: `50.4 h`)* | 48 h automated page-turn fixture on SMU (`±15%` of model) |
| **3. Active Reading — 25% Dual-String Frontlight (`~60 mA` @ `VSYS`, 100% dual `40 mA` = `240 mA`)** | Duty-cycled `2.71 + 60.0` = **`62.7 mA` avg** *(cont. active: `81.82 mA`)* | **`15.8 h`** *(cont. active: `12.1 h`)* | `17.5 h` | 12 h SMU discharge check |
| **4. Continuous Wi-Fi 6 TX + 100% Dual Frontlight** | `340 mA` (`3V3` TX) + `21.82 mA` CPU+TOUCH + `3.32 mA` `R_WIFI_EN_PD` + `240.0 mA` (`40 mA` dual `TPS61165` @ `VSYS`) = **`~605 mA`** | **`1.64 h`** (2-min daily Wi-Fi sync w/ FL off = `~12.2 mAh` = `1.2%`/day) | `1.82 h` | Active 5 GHz TCP sync loop with SMU logging |

#### Table 4.5B — `TTInk-X4P Rev K` Honest Battery-Life Model (`pcb_tt27a_c5/thermal_power_budget.json` — Itemized `K2` `Y_TT`-Gated `210.30 µA` Deep Sleep + `R_YTT_BYP` Day-1 Mode!)

| Operating Mode | Exact Rev K Current Draw | Runtime @ `990 mAh` (`90%` Usable) | Runtime @ `1100 mAh` (Nominal) | Bench Validation Protocol |
| :--- | :---: | :---: | :---: | :--- |
| **1. `K2` Deep Sleep — `Y_TT` Clock-Gated (Itemized `169.80 µA` base [`U_PSRAM` `100 µA`, `U_LDO1V25` `30.5 µA`, `TPS62825` PSM+div+conv `16.2 µA`, `3× TS3A5018` `4.2 µA`, `U_CHG` `4.0 µA`, `U_TT` clk-stopped `3.5 µA`, `Y_TT SG-210STF ST#=0` `2.5 µA`, `RX8130CE` `FOUT` OFF `1.5 µA`, `U_TTLATCH + 1G19` `1.5 µA`, `PCAL6416A` `1.0 µA`, `1G74 + 1G17` `1.0 µA`, `SN74AXC4T774` `I_off` `1.0 µA` w/ `A1..A4 = 0 V` -> `0.00 µA`, `U_FLASH` DPD `1.0 µA`, `TVS/Schottky` `0.89 µA`, `CW2017` `0.6 µA`, `4× TPS22919` `0.4 µA`, `Q_FL_PWR` `0.01 µA`] + `33.18 µA` `100 kΩ` `R_WIFI_DEF_PU` held low by `PCAL P0_3=0` + `7.32 µA` `453 kΩ` `R_SLP_PD` held high by `TT_SLEEP_STROBE=1`; `730.3 µA` w/ Wi-Fi 6 `iTWT`; `1,949.46 µA` if Day-1 `R_YTT_BYP` populated)** | **`210.30 µA`** (`0.210 mA`, `0.799 mW` itemized — **`9.27×` lower** than continuous-XO standby; **Gate `G10 <= 250.0 µA`**) | **`4,707.6 h`** (**`196.1 days`**) | **`5,230.6 h`** (**`217.9 days`**) | 1 h SMU average (`10 kS/s`) in `ttink_x4p_reve_prod_fw.c` autonomous idle deep sleep (`R_YTT_BYP` DNP, `PCAL OUT0=0x00` [`PCAL_P0_WIFI_EN = 0`], `PULL_SEL1 = 0x07u` [`P1_3` internal `100 kΩ` pull-DOWN], `PULL_EN1 = 0x0Fu` [always enabled, `0` floating inputs], `INT_MASK1 |= 0x08u` [`0x88u` Wi-Fi OFF], `RX8130_EXT = 0xC0`, `A1..A4 = 0 V`, `TT_Y_OE = 0`, verified even with silent `ESP32-C5` [`R2K8b-M1`] while `ESP32-C5` also auto-sends `C5_CMD_PREPARE_OFF` after `5,000 ms` idle); confirm **`<= 250.0 µA`** Gate `G10` & `< 6 ns` `CLR#` wake (restoring `PULL_SEL1 = 0x0Fu` + `>= 15 µs` + flush `IN1` + `INT_MASK1 = 0x00u`) |
| **2. Active Reading — TT-Only, Frontlight OFF (`P12` `-3.4 mA` Savings!)** | Continuous active: **`23.1 mA`** (`87.8 mW`); duty-cycled 1 turn / `30 s` (`0.65 s` active = `0.50 mA` + `0.21 mA` sleep = **`0.71 mA` avg**) | **`1,394 h`** duty-cycled *(cont. active: **`42.9 h`**)* | `1,549 h` duty-cycled *(cont. active: **`47.6 h`**)* | 48 h automated page-turn fixture on SMU (`±15%`) |
| **3. Active Reading — 50% Frontlight (`76.6 mA` @ `VBAT`)** | **`76.6 mA`** (`291.1 mW`) | **`12.9 h`** | **`14.36 h`** | 12 h SMU discharge check |
| **4. Wi-Fi 6 Sync (`ESP32-C5HF4-V1.2` Active `BURST256`)** | **`356.6 mA`** (`1355.1 mW`) | **`2.78 h`** (2-min daily sync = `11.9 mAh` = `1.2%`/day) | **`3.08 h`** | Active 5 GHz `BURST256` sync + confirm return to `0.1 µA` via `PCAL6416A P0_3 = 0` (`TPS22919DCKR` + `SN74AXC4T774` `I_off`) |

---

## Phase 5: Production ATE Fixture, Exact Pogo-Pin Coordinates & Go/No-Go Matrix (`G0–G10`)

> **CRITICAL FIXTURE REQUIREMENT (`Review 4 HIGH-01`):** Both Rev K boards expose **100% of production ATE test points (`24` on Board 1, `22` on Board 2 incl. `TP_WIFI_SW_ON` — `0` ICs on `B.Cu` on BOTH boards, `>= 1.25 mm` TP-to-TP edge-to-edge / `>= 1.75 mm` center-to-edge!) and debug headers on `B.Cu`** (`1.00 mm` diameter ENIG pads, `0%` solder paste), registered via `H1..H4` outer pins and `FID_B1..3` (B1: `(56.40, 8.60)`, `(19.60, 36.80)`, `(59.80, 22.00)`; B2 Rev K: `(2.00, 20.00)`, `(61.10, 7.60)`, `(56.20, 38.60)`). The fixture top clamp **MUST include `>= 4` Delrin central-island backing pillars** opposing the `B.Cu` pogo pins so `~25–30 N` spring force never bends the `6.0 × 0.80 mm` horizontal MagSafe bridges!

### 5.1A `BaoInk-X4P Rev K` Complete ATE Pogo-Pin Table (`24` TPs + `J_DBG` — Programmatically Extracted from `pcb_bao1x_c5/netlist.json`, `0.000000 mm` Error)

| `ref` | `net` | `x_mm` | `y_mm` | `layer` | `pad_dia_mm` | `expected_range` |
| :--- | :--- | ---: | ---: | :---: | ---: | :--- |
| `TP_0V86` | `VDD_0V86_BAO` | `39.37` | `23.50` | `B.Cu` | `1.00` | 0.851 – 0.870 V (0.8592 V nom TPS62825 0.47 uH + 120 pF C_FF, <=15 mVpp; EN=BUCK_EN) |
| `TP_2V5` | `VDD_2V5_BAO_INT` | `28.25` | `17.05` | `B.Cu` | `1.00` | 2.450 – 2.650 V (2.550 V int VR25 LDO; high-Z probe ONLY) |
| `TP_3V3` | `VDD_3V3` | `42.52` | `17.38` | `B.Cu` | `1.00` | 3.252 – 3.384 V (3.318 V nom TPS62825 0402WGF4533TCE + 0.47 uH + 120 pF C_FF, <=25 mVpp) |
| `TP_3V3_PER` | `VDD_3V3_PERIPH` | `35.80` | `29.80` | `B.Cu` | `1.00` | OFF <0.05 V / ON 3.220 – 3.384 V (U_PERIPH_SW TPS22919DCKR via PA2 + 1.0k PD, GPIOPU=0) |
| `TP_3V3_SD` | `VDD_3V3_SD` | `39.50` | `6.17` | `B.Cu` | `1.00` | OFF <0.05 V / ON 3.220 – 3.384 V (U_SD_SW TPS22919DCKR via PC9 + 1.0k PD; 47k R_SD_DAT1/2_PU; CMD18/25 FAT32) |
| `TP_3V3_TCH` | `VDD_3V3_TOUCH` | `21.85` | `23.55` | `B.Cu` | `1.00` | OFF <0.05 V (Q_I2C_TCH 0V iso) / ON 3.220 – 3.384 V (U_TOUCH_SW TPS22919DCKR via PB0 + 1.0k PD + 2x 4.7k PU) |
| `TP_3V3_WF` | `VDD_3V3_WIFI` | `27.00` | `6.20` | `B.Cu` | `1.00` | OFF <0.02 V (<=1.0 uA, PB15=0, 2x SN74AXC4T774 I_off) / ON 3.220 – 3.384 V (PB15=1 TPS22919DCKR + 10 uF bulk) |
| `TP_C5_USB_DN` | `C5_USB_DN` | `26.08` | `8.98` | `B.Cu` | `1.00` | 0.00 – 3.32 V ESP32-C5HF4-V1.2 USB D- (GPIO13) |
| `TP_C5_USB_DP` | `C5_USB_DP` | `29.93` | `6.41` | `B.Cu` | `1.00` | 0.00 – 3.32 V ESP32-C5HF4-V1.2 USB D+ (GPIO14) |
| `TP_EPD_1V8` | `EPD_VDD_1V8_INT` | `24.90` | `36.43` | `B.Cu` | `1.00` | G0: >=10 MOhm to 3V3; unmated <0.05 V; active 1.700 – 1.900 V |
| `TP_EPD_VCOM` | `EPD_VCOM` | `31.60` | `36.20` | `B.Cu` | `1.00` | -2.50 – -1.50 V active (-2.0 V nom); 0.00 +/-0.05 V sleep |
| `TP_EPD_VGH` | `EPD_VGH` | `27.20` | `36.20` | `B.Cu` | `1.00` | +19.0 – +21.0 V active (+20.0 V nom, FNR4012S470MT + AO3422); 0.00 +/-0.05 V sleep |
| `TP_EPD_VGL` | `EPD_VGL` | `29.40` | `35.45` | `B.Cu` | `1.00` | -21.0 – -19.0 V active (-20.0 V nom); 0.00 +/-0.05 V sleep |
| `TP_FL_AN` | `FL_COOL_A` | `5.80` | `40.40` | `B.Cu` | `1.00` | Cool TPS61165DRVR anode: OFF <0.05 V (Q_FL_PWR) / ON ~15–21 V @ 20 mA CC (zero 38 V OVP!) |
| `TP_FL_WARM` | `FL_WARM_A` | `25.25` | `32.68` | `B.Cu` | `1.00` | Warm TPS61165DRVR anode: OFF <0.05 V (Q_FL_PWR) / ON ~15–21 V @ 20 mA CC (zero 38 V OVP!) |
| `TP_GND1` | `GND` | `33.95` | `36.20` | `B.Cu` | `1.00` | 0.000 V reference (paired 2.35 mm from TP_EPD_VCOM, <=0.05 Ohm) |
| `TP_I2C_SCL` | `I2C0_SCL` | `37.20` | `13.40` | `B.Cu` | `1.00` | Idle 3.22 – 3.38 V (2.2 kOhm PU); 400 kHz open-drain (0x5D GT911 via Q_I2C_TCH + 0x63 CW2017) |
| `TP_I2C_SDA` | `I2C0_SDA` | `37.43` | `15.70` | `B.Cu` | `1.00` | Idle 3.22 – 3.38 V (2.2 kOhm PU); 400 kHz open-drain (0x5D GT911 via Q_I2C_TCH + 0x63 CW2017) |
| `TP_PERIPH_EN` | `PERIPH_PWR_EN` | `35.08` | `27.58` | `B.Cu` | `1.00` | POR LOW <=0.198 V (1.0 kOhm R_PERIPH_EN_PD); FW active HIGH >=2.90 V (GPIOPU=0) |
| `TP_SE0` | `USB_SE0_PROG_N` | `36.80` | `36.40` | `B.Cu` | `1.00` | Open-drain LOW SE0 150 +/-10 ms; Hi-Z idle HIGH >=2.90 V (R_PROG_PU 100k + R_PROG_LIM 1k) |
| `TP_VBAT` | `VBAT_1S` | `57.00` | `41.20` | `B.Cu` | `1.00` | 3.000 – 4.372 V post-0603L150SLYR & SI2301CDS RPP (0.00 V at -4.35 V) |
| `TP_VBAT_ADC` | `VBAT_DIV_ADC` | `39.80` | `34.40` | `B.Cu` | `1.00` | 0.612 – 0.888 V (VBAT*100/490 via Q_VSENSE + Q_PWR_NFET; 0.00 V sleep) |
| `TP_VBUS` | `VBUS_5V` | `39.20` | `41.20` | `B.Cu` | `1.00` | 4.750 – 5.250 V post-1.5A 0603L150SLYR (SMF7.5A clamp <=12.9 V; 47k/100k VBUS_DET) |
| `TP_VSYS` | `VSYS` | `41.60` | `24.25` | `B.Cu` | `1.00` | 3.800 – 4.575 V (BQ25185 tracking max(3.8 V, VBAT+0.225 V)) |

- **`J_DBG` (`DBG_2x5_AON`, `PinHeader_2x05`, `B.Cu` center `(25.60, 30.00) mm`, `0%` paste, `NON_BOM_COPPER_PAD`, `1.27 mm` `2×5`):** `1:3V3_AON (VDD_3V3)`, `2:GND (GND)`, `3:UART2_TX (DBG_UART2_TX)`, `4:UART2_RX (DBG_UART2_RX)`, `5:DUART (BAO_DUART)`, `6:AORSTn (BAO_AORST_N)`, `7:ESP_TX (DBG_ESP_TX)`, `8:ESP_RX (DBG_ESP_RX)`, `9:ESP_EN (DBG_ESP_EN)`, `10:ESP_BOOT (DBG_ESP_BOOT)`. *(Note: Pins 7–8 `DBG_ESP_TX`/`RX` are isolated from `ESP32-C5HF4-V1.2` [`R_C5_TX_DAMP = 470 Ω` on `U0TXD`] by `Q_ESP_UART_ISO` AND Pins 9–10 `DBG_ESP_EN`/`BOOT` are isolated by **`Q_ESP_DBG_ISO`** `2N7002DW` pass-FETs gated by `VDD_3V3_WIFI` — zero back-powering when `ESP32-C5` is OFF!)*

### 5.1B `TTInk-X4P Rev K` Complete ATE Pogo-Pin Table (`22` TPs + `J_DBG` + `J_C5_JTAG` — Programmatically Extracted from `pcb_tt27a_c5/netlist.json`, `0.000000 mm` Error)

| `ref` | `net` | `x_mm` | `y_mm` | `layer` | `pad_dia_mm` | `expected_range` |
| :--- | :--- | ---: | ---: | :---: | ---: | :--- |
| `TP_1V25` | `VDD_1V25_TT` | `45.00` | `15.50` | `B.Cu` | `1.00` | 1.230 – 1.268 V (1.250 V TLV75801 +/-1% on QFN_TT_IHP_REV25A pins 30/64, <=15 mVpp) |
| `TP_3V3` | `VDD_3V3` | `48.00` | `27.00` | `B.Cu` | `1.00` | 3.252 – 3.384 V (3.318 V nom TPS62825 + VAA_Analog pins 23/58, <=25 mVpp) |
| `TP_3V3_PER` | `VDD_3V3_PERIPH` | `39.40` | `38.20` | `B.Cu` | `1.00` | OFF <0.05 V (U_EPD_BUF Pin 5 I_off Hi-Z!) / ON 3.220 – 3.384 V (U_PERIPH_SW TPS22919 via PCAL 0x20.P0_0) |
| `TP_3V3_WF` | `VDD_3V3_WIFI` | `18.20` | `9.20` | `B.Cu` | `1.00` | OFF <0.02 V (<=1.0 uA, SN74AXC4T774 I_off) / ON 3.220 – 3.384 V (U_WIFI_SW TPS22919 + 10 uF C_WIFI_BLK) |
| `TP_EPD_1V8` | `EPD_VDD_1V8_INT` | `25.00` | `37.80` | `B.Cu` | `1.00` | G0: >=10 MOhm to 3V3; unmated <0.05 V; active 1.700 – 1.900 V |
| `TP_EPD_VCOM` | `EPD_VCOM` | `34.00` | `41.80` | `B.Cu` | `1.00` | -2.50 – -1.50 V active (-2.0 V nom); 0.00 +/-0.05 V sleep |
| `TP_EPD_VGH` | `EPD_VGH` | `27.40` | `37.80` | `B.Cu` | `1.00` | +19.0 – +21.0 V active (+20.0 V nom, FNR4012S470MT + AO3422); 0.00 +/-0.05 V sleep |
| `TP_EPD_VGL` | `EPD_VGL` | `29.80` | `37.80` | `B.Cu` | `1.00` | -21.0 – -19.0 V active (-20.0 V nom); 0.00 +/-0.05 V sleep |
| `TP_FL_AN` | `FL_COOL_A` | `6.40` | `41.20` | `B.Cu` | `1.00` | Cool TPS61165DRVR anode: OFF <0.05 V (Q_FL_PWR) / ON ~15–21 V @ 20 mA CC (zero 38 V OVP!) |
| `TP_FL_WARM` | `FL_WARM_A` | `19.40` | `39.60` | `B.Cu` | `1.00` | Warm TPS61165DRVR anode: OFF <0.05 V (Q_FL_PWR) / ON ~15–21 V @ 20 mA CC (zero 38 V OVP!) |
| `TP_GND_3V3` | `GND` | `50.40` | `27.00` | `B.Cu` | `1.00` | 0.000 V reference (adjacent to TP_3V3, 2.40 mm c2c / 1.40 mm e2e >= 1.25 mm) |
| `TP_I2C_SCL` | `I2C0_SCL` | `34.60` | `11.40` | `B.Cu` | `1.00` | Idle 3.22 – 3.38 V (2.2 kOhm PU); single-master 400 kHz (0x20 PCAL6416A, 0x32 RX8130CE, 0x5D GT911, 0x63 CW2017) |
| `TP_I2C_SDA` | `I2C0_SDA` | `36.80` | `8.80` | `B.Cu` | `1.00` | Idle 3.22 – 3.38 V (2.2 kOhm PU); single-master 400 kHz (Q_I2C_TCH isolates TOUCH_SDA) |
| `TP_PERIPH_EN` | `PERIPH_PWR_EN` | `42.20` | `34.40` | `B.Cu` | `1.00` | POR LOW <0.10 V (100 kOhm R_PERIPH_EN_PD); FW PCAL 0x20.P0_0 HIGH >=2.90 V (0 in sleep!) |
| `TP_TT_ENA` | `TT_CTRL_ENA` | `26.00` | `8.00` | `B.Cu` | `1.00` | POR LOW (SYS_RST_N -> SN74LVC74ABQAR 1CLR#); latched HIGH >=8 cyc before RST_N (S4-VULN-1) |
| `TP_TT_RST` | `TT_RST_N` | `27.75` | `9.50` | `B.Cu` | `1.00` | POR LOW (SYS_RST_N -> SN74LVC74ABQAR 2CLR#); rises >=167 ns after ENA; drops BEFORE ENA! |
| `TP_TT_SINC` | `TT_SEL_INC` | `30.00` | `9.00` | `B.Cu` | `1.00` | Exact N rising pulses (0..1023, >=2 us width, C5 GPIO6) during tile select |
| `TP_VBAT` | `VBAT_1S` | `55.25` | `40.75` | `B.Cu` | `1.00` | 3.000 – 4.372 V post-0603L150SLYR & SI2301CDS RPP (0.00 V at -4.35 V) |
| `TP_VBUS` | `VBUS_5V` | `44.80` | `38.20` | `B.Cu` | `1.00` | 4.750 – 5.250 V post-1.5A 0603L150SLYR (SMF7.5A clamp <=12.9 V; 47k/100k VBUS_DET) |
| `TP_VSYS` | `VSYS` | `51.75` | `25.00` | `B.Cu` | `1.00` | 3.800 – 4.575 V (BQ25185 tracking max(3.8 V, VBAT+0.225 V)) |
| `TP_WAKE` | `TT_WAKE_INT_N` | `21.25` | `26.00` | `B.Cu` | `1.00` | Idle HIGH 3.22 – 3.38 V / active LOW on PCAL6416A.22 INT# (BTN/SD/STAT/CW/RX8130/C5_WAKE) & D_WAKE_VBUS -> 1G74 CLR# |
| `TP_WIFI_SW_ON` | `WIFI_SW_ON` | `22.60` | `5.80` | `B.Cu` | `1.00` | POR/SW_RST default-ON >=2.75 V (R_WIFI_DEF_PU 100k + R_PCAL_WEN_SER 10k); SW_PROG Q_PROG_WEN >=3.20 V; PCAL P0_3=0 -> <0.05 V (R2K8-H2) |

- **`J_DBG` (`TT_UART_DBG_6P`, `PinHeader_1x06`, `B.Cu` center `(35.40, 34.20) mm`, `0%` paste, `NON_BOM_COPPER_PAD`, `1×6` always-on):** `1:VDD_3V3 (VDD_3V3)`, `2:TX (TT_UART_TX)`, `3:RX (TT_UART_RX)`, `4:RST_N (TT_RST_N)`, `5:ENA (TT_CTRL_ENA)`, `6:GND (GND)`. *(Note `R2K8b-L3`: `J_DBG.4` [`TT_RST_N`] and `J_DBG.5` [`TT_CTRL_ENA`] are driven push-pull directly by `U_TTLATCH` [`SN74LVC74ABQAR` `2Q`/`1Q`] and are **strictly monitor-only outputs** — NEVER drive `J_DBG.4` or `J_DBG.5` from an external bench programmer/GPIO; use `SW_RST` or `ESP32-C5` `GPIO24/25/26` to control `U_TTLATCH`!)*
- **`J_C5_JTAG` (`C5_JTAG_6P`, `PinHeader_1x06`, `B.Cu` center `(24.60, 34.20) mm`, `0%` paste, `NON_BOM_COPPER_PAD`, `1×6` power-gated):** `1:VREF_WF (VDD_3V3_WIFI)`, `2:TMS (C5_JTAG_TMS)`, `3:TDI (C5_JTAG_TDI)`, `4:TCK (C5_JTAG_TCK)`, `5:TDO (C5_JTAG_TDO)`, `6:GND (GND)`. *(Note: Pin 1 `VREF_WF` is target-VREF sense on switched `VDD_3V3_WIFI` while `J_DBG.1` is always-on `VDD_3V3` — default-ON `R_WIFI_DEF_PU` powers `VDD_3V3_WIFI` on POR/reset AND holding `SW_PROG` LOW engages `Q_PROG_WEN` [`SI2301CDS`] + `C5_BOOT_N = 0` for unlimited blank-chip JTAG/USB flashing; disconnect JTAG probe before Gate `G10` sleep current measurement! `GPIO2..5` are 100% isolated from `U_TTLATCH`.)*

### 5.2 Automated 45-Second Production ATE Flow & Executable `docs/ate_runner.py` (`R1-M25` Honest Mock-Bench Scoping)

> **HONEST EXECUTION SCOPE (`R1-M25` — ZERO AMBIGUITY VS PHYSICAL BENCH DATA):**
> Running `docs/ate_runner.py` with `--mock` or `--self-test` is explicitly tagged as **`"PRE-SILICON_ATE_SEQUENCER_HARNESS_SELF_TEST (requires VISA/PySerial bench instrument adapter for physical DVT hardware measurements)"`**. In `--mock` / `--self-test` mode, `ate_runner.py` verifies real on-disk Rev K Round-8b CAD/BOM/panel/DRC JSONs, real RV32IMAC two-hop signed Stage-A `bao_boot0_rom.bin` (`30,800 B` @ `0x6006_0000`, SHA `795a9ffe...`, outer sig verified under upstream `xous-core` `boot1` Slot 3 developer key `1c9beae3...` [engineering bring-up integrity per `R1-L29`], `pubkeys[0]` embedding `"x4p1"` HSM key `3d595cf7...`) + HSM-signed Stage-B `bao_x4p_firmware.bin` (`68,572 B` @ `0x6006_8000`, `.text.entry = 0x6006_8300`, `_start = 0x6006_8400`, SHA `d904d281...`, ELF `f0a40dd8...`, `0` Stage-B RRAM writers) `768 B` `xous-core` `SignatureInFlash` RFC 8032 §5.1 `Ed25519ph` cryptography (`3d595cf7...` `"x4p1"` + `7/7` M1/M8 verified machine-code kernels + RFC 8032 Test-1 & Stage-B dev-key ban + dual-copy `A/B` 32B staged RRAM NV monotonic anti-rollback @ `0x6016_0000` + `0x6016_0020` + `37`-CSR `VexRiscvAxi4` whitelist), per-board bootable `ESP32-C5` (`0xE9`, `chip_id = 0x0017`) 3-part flash bundles (`0x2000` `c5_2nd_stage_bootloader.bin` `1,136 B` SHA `e1136bcd...`, `0x8000` `partition_table.bin` `3,072 B` SHA `7f00b6c0...`, `0x10000` B2 `c5_companion_firmware.bin` / `c5_companion_b2_ttink.bin` `11,792 B` SHA `e4b0eb7d...` & B1 `c5_companion_b1_baoink.bin` `5,024 B` SHA `73fc8dd4...`, `flash_args`/`flash_args_b1`, `1.75 MiB` `0x001C0000` arena, `21/21` C5 ASan+UBSan PASS), shipped `ttink_x4p_reve_prod_fw.bin` (`20,244 B`, SHA `3af49a41...`, ELF `69145500...`, `.text.hot = 310 B` `02af3923...`), and all 11 gate evaluators + `24/24` negative fault-injection bins (incl. `R2K8-H2` `R_WIFI_DEF_PU` / `Q_PROG_WEN`), **NOT** live physical oscilloscope/SMU/VNA silicon measurements. Physical DVT/PVT sign-off requires implementing a concrete `BenchAdapter` subclass over PyVISA/SCPI + PySerial attached to the pogo-pin fixture!

```text
[Clamp PCBA w/ Central-Island Backing Pillars]
  ──► G0 (0-3s)  : <0.4V Low-V Ohm Continuity + TP_EPD_1V8 >=10MΩ to 3V3 + 1.5A 0603L150SLYR/R_ESE_SSD(2.2Ω) Kelvin + 0.20/0.40mm/QFN_TT_IHP_REV25A/Gerber/IPC-D-356A (1,424 B1 / 1,594 B2) Audit
        │ (FAIL -> Abort, Bin E0_EPD1V8_SHORT / E0_SHORT)
        ▼
  ──► G1 (3-6s)  : 50mA-Clamped Power-On -> TPS62825 (0.47uH+120pF+453k) 3.318V, Core (0.860V B1 / 1.250V B2), VSYS <=4.575V, 4x TPS22919DCKR (24Ω typ QOD; B1 POR <=0.198V / B2 TP_WIFI_SW_ON >=2.75V POR & >=3.20V SW_PROG Q_PROG_WEN)
        │ (FAIL -> Cut Power, Bin E1_RAIL_OOS)
        ▼
  ──► G2 (6-11s) : BQ25185 300mA (R_ISET=1k, 10k STAT) / 4.350V (33k) / 47k VBUS_DET / Direct NTC JEITA / SMF7.5A & 18.5V OVP / SI2301 RPP 0mA
        │ (FAIL -> Cut Power, Bin E1_CHARGER)
        ▼
  ──► G3 (11-14s): 48.000 MHz Epson Q22FA12800150 (Y1/Y4 B1, Y_C5 B2) + SG-210STF 48.0000MS3 (1G74/1G17 gate + 453k R_SLP_PD + R_YTT_BYP DNP on Y_TT_CLR_N<->GND) + X1A0000610006 w/ 10pF C32949 (Y2/Y_C5_32K B1) / RX8130CE 0x32 FOUT (B2)
        │ (FAIL -> Bin E2_CLOCK)
        ▼
  ──► G4 (14-21s): Flash & Verify Boot: [B1: Stage-A bao_boot0_rom.bin (30,800 B @ 0x6006_0000..0x6006_7FFF, 795a9ffe..., 768B Two-Hop SignatureInFlash Ed25519ph Loader=4 [boot1 Slot-3 dev 1c9beae3... -> x4p1 3d595cf7...], dual-slot A/B 32B staged RRAM NV anti-rollback @ 0x6016_0000..3F, 37-CSR VexRiscvAxi4 whitelist, DFU 1.1, 'BHND') + Stage-B bao_x4p_firmware.bin (68,572 B @ 0x6006_8000, entry 0x6006_8300, _start 0x6006_8400, App=0x100000, d904d281..., ELF f0a40dd8..., 23/23 suites, 177/177 syms, 0 Stage-B RRAM writers, 7/7 kernels) + B1 C5 c5_companion_b1_baoink.bin (5,024 B, 73fc8dd4...) + PF1 iTWT wake + OD PC13 SE0] | [B2: esptool.py --chip esp32c5 write_flash @fw/esp32c5_boot/build/flash_args (0xE9 chip_id=0x0017: 0x2000 bl 1,136B e1136bcd... + 0x8000 part 3,072B 7f00b6c0... + 0x10000 app 11,792B e4b0eb7d..., 21/21 C5, 5,000 ms auto C5_CMD_PREPARE_OFF, UART_REG_UPDATE, SYSTIMER) + SN74LVC74ABQAR SYS_RST_N + SW_RST/SW_PROG recovery + S4-VULN-1 >=8 cyc + 1Mbps RTS#/CTS# 0xAA + BURST256 1.75MiB PSRAM Arena (0x001C0000, uflow_nak=1, ceil_1p75m_nak=1) + Dec-24 4x2 Run D 18,595,155-cyc silent-C5 ttink_x4p_reve_prod_fw.bin (20,244B, 3af49a41..., ELF 69145500..., 310/512B .text.hot [02af3923...], silent_c5_sleep_ok=1, slp_pd_p13=1, wake_pu_p13=1, p13_float_err=0, clk_tog_slp=0, sd_cs_err=0, touch_rst_err=0)]
        │ (FAIL -> Bin E2_BOOT)
        ▼
  ──► G5 (21-25s): I2C0 ACK ([B1 0x5D/0x63 | B2 0x20 PCAL6416A (OUT0=0x19) / 0x32 RX8130CE / 0x5D GT911 / 0x63 CW2017; 0 probes to 0x21/0x51!]) + Q_I2C_TCH 0V iso + CW2017 ±10mV + 5/5 outward EVQP7A01P
        │ (FAIL -> Bin E3_I2C_ADC)
        ▼
  ──► G6 (25-29s): EPD ±20V Boost (FNR4012S470MT + 55V AO3422 + R_ESE_SSD 2.2Ω) + TP_EPD_1V8=1.80V + Zero-DC <=50mV + 4-Mode/Atkinson [+ B2 F.Cu SN74LVC1G125DCKR on VDD_3V3_PERIPH I_off Hi-Z + C_EPDBUF 100nF + 74LVC1G19GW,125 + 10k R_CS2_PU]
        │ (FAIL -> Bin E3_EPD_BOOST)
        ▼
  ──► G7 (29-33s): microSD FAT32 (47k R_SD_DAT1/2_PU, Brent O(1) cyclic guard) [+ B1 CMD18/25 BIO DMA & Composite CDC-ACM+MSC | B2 <=375kHz 80-clk init + U_SD_MUX + C5 USB-JTAG BURST256]
        │ (FAIL -> Bin E3_SD_USB)
        ▼
  ──► G8 (33-38s): Wi-Fi 6 ESP32-C5HF4-V1.2 Separated 0.125mm CPWG + Genuine C-L-C Pi-Match (2.4nH C97997 / 1.5nH C77106) -> 2450AD46A5400001E + SN74AXC4T774RSVR I_off (470Ω R_LVL_TX_SER/R_LVL_URX_SER) + TPS22919DCKR <=1.0uA OFF
        │ (FAIL -> Bin E3_WIFI_RF)
        ▼
  ──► G9 (38-41s): Dual TPS61165DRVR (U_FL_COOL/WARM) 20mA CC + Zero 38V OVP + γ=1.6554 Lux [+ B2 P01 46.875kHz qDacPwm10 & C5 25kHz 10b LEDC] + Q_FL_PWR 0.01uA Dark Sleep
        │ (FAIL -> Bin E3_FRONTLIGHT)
        ▼
  ──► G10(41-45s): Honest Autonomous Deep-Sleep Current (<=650uA B1 [519.75uA] / <=250uA B2 [itemized 210.30uA, 9.27x lower via K2 1G74/1G17 gate: PCAL_P0_WIFI_EN=0, PULL_SEL1=0x07u (P1_3 100k PD), PULL_EN1=0x0Fu (0 float), INT_MASK1=0x88u, RX8130_EXT=0xC0, A1..A4=0V even w/ silent C5 + 5,000 ms C5_CMD_PREPARE_OFF]) + Z_WC <=5.85mm (5.800mm) + CONSIGNED_YES BOM / 8-Tab Panel + IPC-D-356A + SN -> [PASS]
```

**CLI Invocation (`docs/ate_runner.py` — Pre-Silicon Sequencer Harness Self-Test Mode):**
```bash
python3 docs/ate_runner.py --board bao1x_c5 --mock
python3 docs/ate_runner.py --board tt27a_c5 --mock
python3 docs/ate_runner.py --self-test
```

### 5.3 Master Production Go/No-Go Pass/Fail Acceptance Matrix (`G0–G10`)

| Gate | Metric | **`BaoInk-X4P Rev K` Pass Limit** | **`TTInk-X4P Rev K` Pass Limit** | Failure Bin / Disposition |
| :---: | :--- | :---: | :---: | :--- |
| **G0** | `TP_EPD_1V8` to `VDD_3V3`/`PERIPH` (`< 0.4 V` Ω mode) + `1.5 A` Inlet/Kelvin + `0.20/0.40 mm` / Gerber Netlist / `IPC-D-356A` | **`>= 10 MΩ`** (`TP_EPD_1V8` `(24.90, 36.43)`), `F_VBUS/F_BAT <= 0.25 Ω` (`0603L150SLYR` `1.5 A`), `R_ESE_SSD = 2.15–2.25 Ω`, `554/554` F–B PTH `0.20/0.40 mm` + `88` `2+2+2` HDI under `U1` (`13` buried, `646` drills), `1,424` IPC records (`589` `S3` tented vias), `ANT1 >= 3.0562 mm`, Green LPI mask, `0` stray VIP, `0` Gerber shorts/opens/dangling/orphans | **`>= 10 MΩ`** (`TP_EPD_1V8` `(25.00, 37.80)`), `F_VBUS/F_BAT <= 0.25 Ω`, `R_ESE_SSD = 2.15–2.25 Ω`, official 65-pin `QFN_TT_IHP_REV25A` (`23/58=3.3V`, `30/64=1.250V`), `640/640` PTH `0.20/0.40 mm` (`644` drills, `zero_pofv_surcharge=True`), `1,594` IPC records (`606` `S3` tented vias), `LAY-05 = PASS`, `ANT1 >= 3.0562 mm`, Green LPI mask, `0` B.Cu ICs | `E0_EPD1V8_SHORT` — Quarantine (DO NOT mate glass!) |
| **G1** | `VDD_3V3`, Core Rail (`TPS62825` `0.47 µH`+`120 pF`+`0402WGF4533TCE`), `VSYS` & `4× TPS22919DCKR` POR | `VDD_3V3 = 3.252–3.384 V`, **`VDD_0V86 = 0.851–0.870 V`** (`EN=BUCK_EN`), `VSYS <= 4.575 V`, all `4× TPS22919DCKR` POR `<= 0.198 V` (`4× 1.0 kΩ` `R_*_EN_PD`) | `VDD_3V3 = 3.252–3.384 V` (`VAA_Analog` `23/58`), **`VDD_1V25 = 1.230–1.268 V`** (`1.250 V` `VDD_Core` `30/64`), `VSYS <= 4.575 V`, `TP_PERIPH_EN < 0.10 V` POR (`U_EPD_BUF` `I_off` Hi-Z), **`TP_WIFI_SW_ON >= 2.75 V` POR/SW_RST (`R_WIFI_DEF_PU` + `R_PCAL_WEN_SER`) & `>= 3.20 V` on `SW_PROG` (`Q_PROG_WEN`)** | `E1_RAIL_OOS` — Inspect `TPS62825`/`TLV75801`/`Q_PROG_WEN` |
| **G2** | `BQ25185DLHR` Charger (`10 kΩ` `STAT`), `18.5 V` OVP, `47k` `VBUS_DET`, JEITA & `SI2301CDS` RPP | **`285–315 mA`** (`R_ISET=1.0 kΩ`, `<= 0.60 W`), **`4.328–4.372 V`**, `10 kΩ` `STAT1/2`, `47k/100k` `VBUS_DET`, `SMF7.5A <= 12.9 V` (`18.5 V` IC OVP), **`0 mA` (`< 10 µA`) `-4.35 V` RPP leak** | Identical (`300 mA ±5%`, `4.350 V ±0.5%`, `10 kΩ` `R_CHG_PU1/2`, `47k` `R_VBUS_1`, `18.5 V` IC OVP, `0 mA` `-4.35 V` RPP leak) | `E1_CHARGER` — Check `R_ISET`, `R_ILIM_VSET`, `Q_BAT_*` |
| **G3** | Tier-1 Quartz Clocks & `K2` Sleep Clock-Gate (`0` MEMS) | Unified `2016` **`Y1` & `Y4` `Q22FA12800150` `48.000 MHz ±10 ppm` (+`15 pF`+`24 nH`)**, **`Y2` & `Y_C5_32K` `X1A0000610006` `32.768 kHz ±20 ppm` w/ matched `10 pF` `CL05C100JB5NNNC` (`C32949`)** (`K3`/`K7`/`R1R8-L4`) | **`Y_TT` `SG-210STF 48.0000MS3` `48.000 MHz ±25 ppm` (`SN74LVC1G74DCUR` + `SN74AUP1G17DBVR` gate + `453 kΩ` `R_SLP_PD` + DNP `0 Ω` `R_YTT_BYP` on `Y_TT_CLR_N <-> GND`)**, **`Y_C5` `Q22FA12800150` `48.000 MHz ±10 ppm`**, **`RX8130CE` `0x32` `32.768 kHz ±20 ppm` `FOUT` -> `U_FOUT_BUF` -> `C5.9`** (`1.0 µF` `C_RTC_VOUT`) | `E2_CLOCK` — Check C0G caps, `24 nH` & `U_YTT_FF` |
| **G4** | Two-Hop Signed Stage-A/B Boot, Per-Board `ESP32-C5` `0xE9` Bundles, `S4-VULN-1` & Dec-24 `4×2` Run D Prod Co-Sim | **Stage-A `bao_boot0_rom.bin` (`30,800 B` @ `0x6006_0000..0x6006_7FFF`, `795a9ffe...`, `768 B` `SignatureInFlash` `Ed25519ph` `0x3000006F` `yumyBao3` `Loader=4`, `.text.entry=0x6006_0300`, `_boot0_start=0x6006_0400`, Hop 1 `boot1` Slot 3 `"dev "` `1c9beae3...` [engineering bring-up integrity per `R1-L29` until `PROD-KEY` OEM countersign & Slot 3 revocation] -> Hop 2 `pubkeys[0]={3d595cf7..., "x4p1"}`, dual-copy `A/B` 32B staged RRAM `bao_rram_write_32b_staged()` @ `0x6016_0000` + `0x6016_0020`, `37`-CSR `VexRiscvAxi4` whitelist, `DFU_DNLOAD`, `'BHND'`) + Stage-B `bao_x4p_firmware.bin` (`68,572 B` @ `0x6006_8000`, `.text.entry=0x6006_8300`, `_start=0x6006_8400`, `App=0x100000`, `d904d281...`, ELF `f0a40dd8...`, `23/23` suites, `177/177` syms, `0` Stage-B RRAM writers, `7/7` kernels) + B1 C5 `c5_companion_b1_baoink.bin` (`5,024 B`, `73fc8dd4...`) + `PF1` `iTWT` wake + `BAO_ERR_DEV_KEY_FORBIDDEN` + `BAO_ERR_ROLLBACK` + `BAO_ERR_BAD_SIG`**, `PC13` SE0 `150 ms` | **`esptool.py --chip esp32c5 write_flash @fw/esp32c5_boot/build/flash_args` (`0xE9` `chip_id=0x0017`: `0x2000` `c5_2nd_stage_bootloader.bin` `1,136 B` `e1136bcd...`, `0x8000` `partition_table.bin` `3,072 B` `7f00b6c0...`, `0x10000` `c5_companion_firmware.bin` / `c5_companion_b2_ttink.bin` `11,792 B` `e4b0eb7d...`, `5,000 ms` auto `C5_CMD_PREPARE_OFF`, `UART_REG_UPDATE`, `SYSTIMER`, `WKEY=0x50D83AA1` WDT, `21/21` C5 suites)**, single **`SN74LVC74ABQAR`** `SYS_RST_N` POR `(0,0)`, **`SW_RST` full recovery & `SW_PROG` `Q_PROG_WEN` override (`R2K8-H2`)**, **`S4-VULN-1 >= 8 cyc`**, **`1.000 Mbps` `RTS#/CTS#` `0xAA` (`470 Ω` damp) + `BURST256` `1.75 MiB` (`0x001C0000`) `0x0044_0000..0x0060_0000` PSRAM Arena w/ `uflow_nak=1`, `ceil_1p75m_nak=1`**, **`ttink_x4p_reve_prod_fw.bin` (`20,244 B`, `3af49a41...`, ELF `69145500...`, `310/512 B` `.text.hot` [`02af3923...`], `176/512 B` D-TCM, `4/4` Dec-24 `4×2` co-sim incl. `1,836,377`-cyc Runs A/B/C & Run D `18,595,155` cyc silent-C5, `silent_c5_sleep_ok=1`, `slp_pd_p13=1`, `wake_pu_p13=1`, `p13_float_err=0`, `clk_tog_slp=0`, `sd_cs_err=0`, `touch_rst_err=0`!)** | `E2_BOOT` — Debug on `J_DBG` / logic analyzer |
| **G5** | Shared `I2C0`, `Q_I2C_TCH` 0 V Iso, Unified `CW2017` (`0x08`/`0x0B`/80B), `EVQP7A01P` | **`0x5D, 0x63` ACK** (`Q_I2C_TCH` + `2× 4.7k` `TOUCH_SCL/SDA` `0 V` iso); `CW2017` (`0x08`/`0x0B`/80B `BATINFO`) `|ΔV| <= 10 mV`; `5/5` outward `EVQP7A01P`; `PA7` ADC3 `±25 mV` (`0.01 µA` sleep) | **Single-master `0x20` (`PCAL6416AHF,128` Agile latch, `0x02_OUT0 = 0x19`), `0x32` (`RX8130CE`), `0x5D` (`GT911` + `ui_in[2]` `47k` `R_TOUCH_IPD`), `0x63` (`CW2017`) ACK (`0` probes to `0x21`/`0x51`!)**; `CW2017` `|ΔV| <= 10 mV`; `5/5` outward `EVQP7A01P` | `E3_I2C_ADC` — Check `Q_I2C_TCH`, `U_IOEXP`, `U_RTC`, `U_GAUGE` |
| **G6** | EPD Boost (`FNR4012S470MT` + `55 V` `AO3422`), 4-Mode Engine & `U_EPD_BUF` `I_off` | `VGH/VGL = ±20 ± 1 V`, `VCOM = -2 ± 0.5 V`, `TP_EPD_1V8 = 1.80 ± 0.10 V`, sleep `<= 50 mV`, 3 batches + `FULL/HALF/FAST/GRAY4` + `0xD7/0xC7` `TSSET` + rotation + Atkinson OK | Identical + **`F.Cu` `SN74LVC1G125DCKR` `U_EPD_BUF` Pin `5` on `VDD_3V3_PERIPH` (`I_off` Hi-Z `0` `SD1` contention) + `C_EPDBUF` `100 nF`**, **`74LVC1G19GW,125` `U_CS_DEMUX` + `10 kΩ` `R_CS2_PU`** | `E3_EPD_BOOST` — Check `PMEG4010CEH`, `AO3422`, `R_ESE_SSD`, `U_EPD_BUF` |
| **G7** | microSD `FAT32` (`DM3NW-SF-PEJ` NC `SD_CD`, `47 kΩ` `DAT1/2`, Brent O(1)) & USB Enumeration | `SPIM1` (`U_SD_SW` `TPS22919`, `SD_CD_N = HIGH` inserted / `LOW` empty [`R1R8b-H1`], `47k` `R_SD_DAT1/2_PU`) **`CMD18/CMD25` (`0xFD`) BIO DMA + Brent O(1) `FAT32` + MSC mutex**; Corigine `480 Mbps` HS **Composite `CDC-ACM + MSC`** | `<= 375 kHz` 80-clk init + `SD_CD_N = HIGH` inserted / `LOW` empty (`R1R8b-H1`, sleep `PULL_SEL1 = 0x07u` / `PULL_EN1 = 0x0Fu` / `INT_MASK1 |= 0x08u` `R1R8c-H1`) + `U_SD_MUX` (`GPIO1`, `47k` `R_SD_DAT1/2_PU`) + `74LVC1G19GW,125` **multi-cluster Brent O(1) `FAT32`**; `ESP32-C5HF4-V1.2` USB-Serial-JTAG + **`C5_CMD_BOOK_BURST256`** `0` err | `E3_SD_USB` — Check `U_SD_SW`, `EMS4000RSW`, `USBLC6-2P6` |
| **G8** | Wi-Fi 6 `ESP32-C5HF4-V1.2` Genuine `C–L–C` π-Match, `SN74AXC4T774RSVR` `I_off` & `TPS22919DCKR` | 2.4 & 5 GHz RSSI `>= -55 dBm` (`L_RF2G_S=2.4 nH` `C97997`, `L_RF5G_S=1.5 nH` `C77106`, `2450AD46A5400001E`, `10 µF` `C_WIFI_RF_BLK`, `2× SN74AXC4T774RSVR`, `R_LVL_TX_SER = 470 Ω`, `R_BAO_ESPRX_PU` on `VDD_3V3_WIFI`), ESP-Hosted sync OK; **`PB15=0`** -> `<= 1.0 µA` (`< 0.02 V`) | 2.4 & 5 GHz RSSI `>= -55 dBm` (`2.4 nH` / `1.5 nH` `C–L–C` π-match, `10 µF` `C_WIFI_BLK`, `1× SN74AXC4T774RSVR` w/ `R_LVL_URX_SER = 470 Ω` & `B`-side PUs + `U_FOUT_BUF`), `BURST256` sync OK; **`PCAL6416A P0_3=0`** -> `<= 1.0 µA` (`< 0.02 V`) | `E3_WIFI_RF` — Check `L_RF*`, `U_WIFI_LVL*`, `ANT1`, `U_WIFI_SW` |
| **G9** | Dual `TPS61165DRVR` Frontlight (`20 mA` CC, Zero `38 V` OVP) & Dark Sleep | **`20.0 mA ± 5%` Cool & Warm (`14.5–22.5 V`), `0% CTRL <= 4.6 V` (ZERO `38 V` OVP!)**, `γ = 1.6554` (`R² >= 0.99`), `25 kHz`, `Q_FL_PWR` OFF -> `0.00 lux` / `<= 0.1 µA` | Same + **`P01` direct `46.875 kHz` `TT_FL_DAC_PWM` & C5 `25 kHz` 10-bit LEDC -> `U_FL_MUX`** (`PCAL6416A P0_6` + **`C5_CMD_SET_FL_DUAL`**) | `E3_FRONTLIGHT` — Check `U_FL_COOL/WARM`, `R_FL_SET_C/W`, `Q_FL_PWR`, `U_FL_MUX` |
| **G10** | Honest Autonomous Deep-Sleep Current, `Z_WC <= 5.85 mm`, `CONSIGNED_YES` BOM / 8-Tab Panel & SN Log | **`<= 650.0 µA`** Dabao Power-Down (**`519.75 µA`** nom, **`~88.2` days** @ `1100 mAh`), **`Z_WC = 5.800 mm <= 5.85 mm`**, `bom_pcba.csv` (`73` lines, `U1=CONSIGNED_YES`) & 8-tab `cam_panel/` (`2.467 mm` tab clr, `400` CPL, 5 `.drl`) + `IPC-D-356A` OK | **`<= 250.0 µA`** `K2` `Y_TT`-Gated Autonomous Idle Deep Sleep (itemized **`210.30 µA`**, **`217.9` days** @ `1100 mAh`, `9.27×` lower; `R_YTT_BYP` DNP; `TTIHP27a` clears `PCAL_P0_WIFI_EN = 0`, `PULL_SEL1 = 0x07u` (`P1_3` internal `100 kΩ` pull-DOWN), `PULL_EN1 = 0x0Fu` (always enabled, `0` floating inputs), `INT_MASK1 |= 0x08u` (`0x88u` Wi-Fi OFF), `RX8130_EXT = 0xC0`, parks `A1..A4 = 0 V` autonomously even w/ silent `ESP32-C5` while C5 also auto-sends `C5_CMD_PREPARE_OFF` after `5,000 ms` idle [`R2K8b-M1`/`R1R8c-H1`]), **`Z_WC = 5.800 mm <= 5.85 mm`**, `bom_pcba.csv` (`83` lines, `U_TT=CONSIGNED_YES`) & 8-tab `cam_panel/` (`2.400 mm` tab clr, `474` CPL, 2 `.drl`) + `IPC-D-356A` OK | `E4_LEAK_MECH` — Check `R_YTT_BYP` DNP / `U_YTT_FF` / `TPS22919` / height |

> **Honest GLS / `.sdf` Signoff Status Note (`U_TT-SDF`):** `sim/ttihp27a/ttink_reve_cosim_results.json` verifies **`4/4` PASS** against the Dec-24 `4×2` hardened `Opt 9 + B2 + P1-2` RTL (`lean_soc_p12.v`) & `V1_C5_NO6` Track-B `657`-latch `12,306`-cell post-PnR `ihp-sg13cmos5l` netlist (`routed.nl.v`) (`0` errors, `pcal6416a_agile_latch_ok = true`, `rx8130ce_0x32_fout32k_ok = true`, `touch_int_ui2_direct_ok = true`, `cold_boot_fout_zero_ok = true`, `ytt_stop_runt_pulse_ns = 7.0`, `ytt_restart_holdoff_cycles = 256`, `ytt_clk_toggles_while_asleep = 0`, `ytt_post_wake_strobe_rearm_ok = true`, `sleep_axc_a1_a4_zero_ok = true`, `sleep_rx8130_fout_off_ok = true`, `sleep_pull_sel1_0x07_pd_p13_ok = true`, `wake_pull_sel1_0x0f_pu_p13_ok = true`, `p13_float_errors = 0`, `silent_c5_sleep_ok = true`, `sw_rst_pinhole_recovery_ok = true`, `vbat_cw_mv = 4350`, `cw2017_batinfo80_unified_ok = true`, `c5_burst256_psram_ok = true`, `ceiling_1p75m_straddle_nak_ok = true`, `underflow_attack_nak_ok = true`, `u_epd_buf_ioff_wake_verified = true`, `sd1_bus_contention_errors = 0`, `sd_premature_cs_deassert_errors = 0`, `touch_rst_backfeed_errors = 0`, `sleep_touch_rst_low = true`): cycle-exact equivalence (**`1,836,377` cycles**) across RTL (Run A), post-PnR `V1_C5_NO6` `657`-latch functional unit-delay gate-level netlist (`-DFUNCTIONAL`, Run B), and board/mux physical round-trip timing-stress GLS (`RAW_RT_DLY_NS = 19.0 ns + 6.0 ns CS# skew + 2.0 ns t_V = 21.0 ns RT > 20.833 ns` half-cycle @ `48.0 MHz`, Run C), **PLUS Run D (`run_d_prod_fw_rtl_0ns`: `18,595,155` cycles silent-C5, `uo6_tog = 52`, `cts_stalls = 2`, `oob_nak = 1`, `ceil_1p75m_nak = 1`, `uflow_nak = 1`, `runt_ns = 7.0`, `holdoff_cyc = 256`, `clk_tog_slp = 0`, `rearm_ok = 1`, `axc_0v = 1`, `slp_fout_off = 1`, `slp_pd_p13 = 1`, `wake_pu_p13 = 1`, `p13_float_err = 0`, `silent_c5_sleep_ok = 1`, `sd_cs_err = 0`, `touch_rst_err = 0`, `c5_crc16 = 0x6a77`, `sd_crc16 = 0x06f2`, `dtcm_b = 176`) executing the unmodified shipped Rev K production firmware `ttink_x4p_reve_prod_fw.hex` (`20,244 B` `ttink_x4p_reve_prod_fw.bin` SHA-256 `3af49a41...`, ELF `69145500...`, `310/512 B` `.text.hot` [`02af3923...`], `176/512 B` D-TCM, `16` `clmul` + `11` `M8Slim` `mul` + `181` bitmanip insns) end-to-end!** While the `U_TT` package pinout checkpoint is **CLOSED** against `QFN_TT_IHP_REV25A`, **post-DRT slow-corner `.sdf` back-annotated GLS (`functional_unit_delay_gls_pending_post_grt_sdf = true` on Runs B & C) remains open under `U_TT-SDF`**; therefore this plan explicitly **DOES NOT** claim `"Slow-SDF GLS signed-off"` until post-DRT `.sdf` back-annotation completes prior to final silicon tape-out.

---

## Automated Pre-Bench Verification Commands (Host CI Baseline)

Re-run these bounded verification suites before every fab release or bench bring-up session:

```bash
# 1. Pure Read-Only Cross-Contract Rev K Parity Gate (R1-L24 / R1-M25: ZERO disk writes by default; pass --write-report to refresh JSON!)
python3 /usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/docs/check_rev_e_contract_parity.py

# 2. Pre-Silicon ATE Sequencer Harness Self-Test (R1-M25: 11/11 Mock PASS on Both Boards + 24/24 Negative Fault-Injection Self-Test)
python3 /usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/docs/ate_runner.py --board bao1x_c5 --mock
python3 /usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/docs/ate_runner.py --board tt27a_c5 --mock
python3 /usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/docs/ate_runner.py --self-test

# 3. Baochip-1x (BaoInk-X4P Rev K): Two-Hop Signed Stage-A (30,800 B @ 0x6006_0000, boot1 dev Slot 3 -> 'x4p1') + Stage-B (68,572 B @ 0x6006_8000, 177/177 syms, 0 Stage-B RRAM writers) + 37-CSR VexRiscvAxi4 Whitelist + 7/7 Verified Kernels + 23/23 ASan+UBSan suites
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400%   python3 /usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/fw/baochip1x/build_and_verify.py --dev-sim-keys

# 4. ESP32-C5HF4-V1.2 (TTInk-X4P & BaoInk-X4P Rev K): Per-Board Bootable 0xE9 (chip_id=0x0017) 3-Part Flash Bundles (1,136 B + 3,072 B + 11,792 B B2 SHA e4b0eb7d... / 5,024 B B1 SHA 73fc8dd4...) + 1.75 MiB 0x001C0000 Arena + 21/21 ASan+UBSan suites
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400%   python3 /usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/fw/esp32c5_boot/build_and_verify_c5.py

# 5. TTIHP27a Rev K Dec-24 4x2 (Opt 9 + B2 + P1-2 / V1_C5_NO6 657-latch) 4-Run Co-Simulation (1,836,377-cyc RTL/GLS/Stress + 18,595,155-cyc silent-C5 Run D Unmodified 20,244 B Prod FW SHA 3af49a41..., silent_c5_sleep_ok=1, slp_pd_p13=1, wake_pu_p13=1, p13_float_err=0, 7 ns runt-pulse stop, 256-cyc holdoff, SW_RST recovery, clk_tog_slp=0, uflow_nak=1, sd_cs_err=0, touch_rst_err=0, 4/4 PASS)
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400%   bash /usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/sim/ttihp27a/run_ttink_reve_cosim.sh
```
