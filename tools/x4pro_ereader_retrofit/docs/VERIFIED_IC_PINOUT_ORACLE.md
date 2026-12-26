# VERIFIED IC PINOUT & FOOTPRINT ORACLE (Rev K Ground Truth)

**Date:** 2026-12-24
**Author:** Primary Datasheet Pinout & Footprint Oracle Engineer
**Machine-Readable Companion:** `docs/verified_ic_pinout_oracle.json`
**Archived Official Vendor PDFs:** `/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/docs/datasheets/`

> **Verification Policy:** Every single pin assignment, package outline, Z-height ceiling, ordering code, and electrical spec in this document was extracted **directly from official vendor PDFs** using `pdftotext -layout` and rendered mechanical drawing PNGs (`pdftoppm`), plus live LCSC catalog verification via `wmsc.lcsc.com/ftps/wm/product/detail`. **Zero pins were guessed from memory.**

---

## 1. Executive Discrepancy Summary

### 1A. TEN Brand-New / Critical Defects Missed by ALL 5 Reviewers!

| ID | Severity | Boards | Component | Primary-Source Datasheet Finding |
| :--- | :---: | :---: | :--- | :--- |
| **ORACLE-NEW-01** | **CRITICAL** | B1 & B2 | `Y_C5` (`ESP32-C5` Crystal) | Both Rev D boards populate a **`40.000 MHz`** crystal (`X201640MLB4SI`). Official `esp32-c5_hw_design_guidelines_en.pdf` **p.11 (Sec 1.3.5)** explicitly states: ***"The ESP32-C5 firmware only supports 48 MHz crystal (±10 ppm)"*** and recommends a **`24 nH`** series inductor on `XTAL_P`. |
| **ORACLE-NEW-02** | **CRITICAL** | B1 & B2 | `ANT1` (`2450AD46A5400`) | Both Rev D boards use a fabricated **`5.0 × 2.0 mm` 2-pin** footprint and **tie Pin 2 to GND**. Per `johanson_2450AD46A5400.pdf` **p.1**, real dimensions are **`8.50 × 1.60 × 1.20 mm`** (`1.30 mm` max) with **4 pins**: **Pin 1 = `5G Band Feed`**, **Pin 2 = `2.4G Band Feed` (DEAD-SHORTED TO GND ON BOTH BOARDS!)**, Pins 3 & 4 = `NC` (must solder to floating pads). Even better: Page 6 (Mounting Consideration 2) natively supports **direct dual 2.4G/5G feeds**, eliminating the diplexer and its `0.8–1.2 dB` insertion loss! |
| **ORACLE-NEW-03** | **CRITICAL** | B1 & B2 | `U_WIFI` (`ESP32-C5-NR4` & EPAD) | **`ESP32-C5-NR4` DOES NOT EXIST** in `esp32-c5_datasheet_en.pdf` **p.14 (Table 1-1)**! Real QFN48 (`6×6 mm`) ordering codes are **`ESP32-C5HF4`** (`4 MB` in-package Quad SPI flash, no external flash needed!), **`ESP32-C5HR2`** (`2 MB` PSRAM + external flash), and **`ESP32-C5HR8`** (`8 MB` PSRAM + external flash). Also the real QFN48 exposed pad is **`4.70 × 4.70 mm`** (**p.88 Fig 7-1**), NOT `4.2 × 4.2 mm`! |
| **ORACLE-NEW-04** | **CRITICAL** | B2 | `U_LDO1V25` (`TLV755125PDRVR`) | **`TLV755125PDRVR` (`1.25 V`) DOES NOT EXIST** in TI `tlv755p.pdf` **p.26**! Fixed `TLV755P` jumps from `1.20 V` (`TLV75512PDRVR`) to `1.50 V` (`TLV75515PDRVR`). For `1.25 V` TTIHP27a core trim, use adjustable **`TLV75801PDRVR`** (`tlv758p.pdf` **p.3, p.26**, WSON-6 `0.80 mm` max, `±1%`)! |
| **ORACLE-NEW-05** | **HIGH** | B2 | `U_DIPLEX` (`DPX165950DT-8031A1`) | **`DPX165950DT-8031A1` DOES NOT EXIST** in TDK's catalog (`-8030A1` is obsolete; active `-8048A1` uses a *different* pinout: `1=5G, 2=GND, 3=2.4G, 4=GND, 5=COM, 6=GND`). Use **Johanson `2450DP14C5400`** (`johanson_2450DP14C5400.pdf` p.1), **Murata `LFD182G45DCHD481`** (Espressif HDG **p.13**), or direct dual-feed into `2450AD46A5400`! |
| **ORACLE-NEW-06** | **HIGH** | B1 & B2 | `U_CHG` (`BQ25185DLHR` OVP & `VSYS`) | Per `bq25185.pdf` **p.6 & p.15**: (1) **`VIN_OVP` is `18.0–19.0 V` (`18.5 V` typ)**, NOT `6.6 V` (so `TESTING_PLAN.md`'s `6.8 V` OVP test will NOT trip OVP!); (2) For `VBATREG = 4.35 V` (`> 4.3 V`), **`VSYS` enters battery-tracking mode**: `VSYS = max(3.8 V, VBAT + 225 mV)`, reaching **`4.575 V`** at full charge (NOT fixed `4.5 V` — note `EMS4000RSW` max operating VDD is `4.5 V`!). |
| **ORACLE-NEW-07** | **HIGH** | B1 & B2 | `U_RTC` (`PCF8563BS` EPAD & Height) | Per `PCF8563.pdf` **p.9 Footnote [1] & p.37**: (1) Die paddle (EPAD) is attached via high-ohmic silicon to `VSS` and **MUST be electrically isolated** (both Rev D boards illegally tied Pin 11 to GND); (2) `SOT650-1` max height is **`1.00 mm`** (`0.85 mm` nom), exceeding the `0.80 mm` `B.Cu` Z-height ceiling (BOM falsely claimed `0.75 mm`). |
| **ORACLE-NEW-08** | **HIGH** | B2 | `U_PSRAM` (`APS6404L-3SQR-ZR` Sleep) | Per `aps6404l-3sqr-zr.pdf` **p.22 (Table 9)**: `APS6404L-3SQR-ZR` has **NO Deep Power-Down mode** and draws **`100 µA` typ / `140 µA` max** at 25°C (`250 µA` at 85°C) in standby — blowing past Board 2's `45–60 µA` sleep budget unless power-gated! |
| **ORACLE-NEW-09** | **MEDIUM** | B2 | `U_IOEXP` / `U_IOEXP_IN` (`TCA6408ARSVR`) | Per `tca6408a.pdf` **p.3 Fig 5-3 & p.44 (`RSV0016A`)**: UQFN-16 `RSV` has **NO exposed pad** (only `RGT` VQFN-16 has one). Board 2 fabricated a Pin 17 EPAD tied to GND. |
| **ORACLE-NEW-10** | **CRITICAL** | B1 & B2 | BOM LCSC C-Codes (Both Boards) | Live query of all 93 unique LCSC C-codes across BOTH Rev D BOMs against `wmsc.lcsc.com` proved **83 of 93 (89%) are mismatched or non-existent!** Examples: `C2843782` (`CW2017`) = RGB LED; `C514289` (`PCF8563BS`) = ADI 64-pin clock gen; `C142310` (`TPD4E05U06`) = 1206 LED; `C145759` (`SMF5.0A`) = PIC32 MCU; `C143801` (`Si1308EDL`) = rotary encoder; `C424667` (`FH34SRJ-24S`) = 120-pin 0.2 mm FPC; `C5123456` (`APS6404L`) = ESD diode (real: `C3040877`); `C106224`/`C106225`/`C76934`/`C76935` (`0402`) = `0201`! |

---

### 1B. NINE Reviewer Errors & Dangerous False Positives Caught!

> **WARNING:** Blindly implementing all reviewer recommendations without this PDF oracle would have **introduced NEW dead-shorts** onto Rev E!

| Reviewer Finding | Component | Reviewer's Erroneous Claim | Ground-Truth Oracle Verdict (with PDF Citation) |
| :--- | :--- | :--- | :--- |
| **Review 5 (`REV5-CRIT-02`)** | `USBLC6-2P6` (`U_ESD_USB`) | Claimed Pins 5 & 6 were swapped on both boards, dead-shorting `5 V VBUS` to `USB D+`. | **DANGEROUS FALSE POSITIVE!** Per `usblc6-2.pdf` **p.1**, **Pin 5 = `VBUS`** and **Pin 6 = `I/O1`**. Both Rev D boards wired `U_ESD_USB` **6/6 EXACTLY RIGHT**. Following Review 5 would short 5 V directly to USB D+! |
| **Review 5 (`REV5-CRIT-09`)** | `EMS4000RSW` (`U5`, Board 1) | Claimed Board 1 `U5` was scrambled, shorting `VDD_3V3` to `C0+` and `USBC_N` to `GND`. | **DANGEROUS FALSE POSITIVE!** Per `ems4000rsw.pdf` **p.3 Fig 3 & p.4 Table 2 (`QFN1.4×1.8-10L`)** AND `dabao_v3c.kicad_sch` `U5`, Board 1's **10/10 pinout is 100% EXACT** (`1=C0+, 2=C0-, 3=GND, 4=L0-, 5=L0+, 6=L1-, 7=L1+, 8=EN#, 9=VDD, 10=SEL`). Review 5 read the wrong package diagram (QFN1.5×2.0 / DFN / MSOP). (Only the PCB pad geometry needed fixing per **p.9**!) |
| **Review 1 (`REV1-C03`)** | `PCF8563BS` (`U_RTC`) | Claimed `HVSON-10` shorts `I2C0_SCL` to `VSS (Pin 7)` and leaves `VDD (Pin 3)` unpowered. | **WRONG PINOUT CITED!** Per `PCF8563.pdf` **p.8 Fig 2 & Table 3**, **Pin 7 = `SCL`**, **Pin 5 = `VSS`**, **Pin 9 = `VDD`**, **Pin 3 = `n.c.`**, **Pin 4 = `INT#`**. Review 5 (`REV5-CRIT-04`) got the actual bug right: Rev D shifted Pins 3/4/5, grounding `INT#` (Pin 4) and floating `VSS` (Pin 5). |
| **Review 1 (`REV1-C07`)** | `SN74AUP2G79` / `SN74LVC2G74` | Claimed Board 2 swapped Pins 5 & 6 (`2D`/`2CLK`) on `SN74AUP2G79DCUR`, and proposed a single `SN74AUP2G74` replacement. | **TWO ERRORS!** (1) Per `ti_sn74aup2g79.pdf` **p.1**, **Pin 5 = `2CLK`** and **Pin 6 = `2D`** — Board 2's pinout was 8/8 exact (only missing `CLR#` and shared `JTAG_TDO` clock were real bugs). (2) Per `sn74lvc2g74.pdf` **p.3**, `2G74` is a **SINGLE** D-FF (`1× FF` with `Q`/`Q#`/`PRE#`/`CLR#`), NOT a dual FF — need **2× `SN74LVC2G74DCUR`** or **1× `SN74LVC74A`**! |
| **Review 1 (False Passes)** | `TS3A5018RSVR` & `TLV755125PDRVR` | Marked both `TS3A5018RSVR` and `TLV755125PDRVR` as verified/PASS. | **MISSED TWO CRITICAL BUGS!** All 3 `TS3A5018RSVR` muxes on Board 2 used SOIC-16 pinouts on UQFN-16 footprints (Pin 8=GND instead of Pin 6=GND — caught by Review 5), and `TLV755125PDRVR` does not exist! |
| **Review 1 (`REV1-C12`)** | `BQ25185DLHR` `TS/MR` | Claimed `10 kΩ R_TS_BIAS` in parallel with `10 kΩ` NTC trips hot fault at 25°C. | **WRONG THRESHOLD (right fix):** Per `bq25185.pdf` **p.8**, `38 µA × (10k‖10k = 5 kΩ) = 0.190 V > V_HOT_ENTRY (0.115 V typ / 0.125 V max)`, so it does NOT trip at 25°C. Instead, it shifts hot cutoff down to `~45°C` AND **permanently disables sub-0°C cold protection** (`R_total` can never reach `26.5 kΩ`)! `R_TS_BIAS` MUST still be **DNP** when NTC is connected. |
| **Review 3 (`R3-CRIT-06`)** | `CW2017BAAD` (`U_GAUGE`) | Listed package as `2×3 mm` and advised wiring `Pin 3 = VDD_3V3` with `Pin 2 = VBAT_1S`. | **WRONG SIZE & UNSAFE SUPPLY!** Per `cw2017.pdf` **p.1–2** & `cw2017_ds_v1_1_page3.png`, package is **`2×2 mm` TDFN-8**, and CellWise Figure 1 powers **BOTH `VDD` (`100 Ω + 1.0 µF`) AND `VCELL` (`470 Ω + 1.0 µF`) from `VBAT+` (`P+`)** (applying `4.35 V` on `VCELL` with `VDD = 3.3 V` violates input clamp rails!). |
| **Review 4 (`CRIT-04` & `MED-04`)** | `ESP32-C5` & `PCF8563BS` | Claimed `-NR4` has in-package SiP flash conflicting with `U_C5_FLASH`, and Board 1 `U_RTC` used a 20-pin Maxim `MAX31328` pinout. | **BOTH HALLUCINATED!** `-NR4` does not exist and `R` = PSRAM in Espressif's nomenclature (`esp32-c5_datasheet_en.pdf` **p.14**); Board 1 `U_RTC` is a 10-pin HVSON-10 with an off-by-one pin 3/4/5 shift, not a 20-pin MAX31328. |
| **Review 1 (`REV1-C10`)** | `DPX165950DT-8031A1` | Claimed 2.4 GHz and 5 GHz ports were swapped on `DPX165950DT-8031A1`. | **PART DOES NOT EXIST!** Board 2's pinout (`2=COM, 4=5G, 6=2.4G`) actually matched obsolete TDK `DPX165950DT-8030A1`, whereas `-8031A1` does not exist and active `-8048A1` / Johanson `2450DP14C5400` use `1=5G, 2=GND, 3=2.4G, 4=GND, 5=COM, 6=GND`. |

---

## 2. Verified IC-by-IC Pinout & Footprint Reference

### 2.1 Espressif `ESP32-C5` QFN-48 (`6.0 × 6.0 × 0.90 mm` max)
* **Sources:** `esp32-c5_datasheet_en.pdf` (v1.5) **p.14, 16–25, 30–35, 88**; `esp32-c5_hw_design_guidelines_en.pdf` **p.8–16**.
* **Valid Ordering Codes (`p.14 Table 1-1`):**
  * **`ESP32-C5HF4`** *(RECOMMENDED for e-reader)*: `4 MB` in-package Quad SPI flash, no PSRAM, `-40..105°C`, QFN48 `6×6 mm`. **Pins 26–32 are `NC` (no external flash chip needed!)**; Pin 25 = `SPICS1`.
  * **`ESP32-C5HR2`** / **`ESP32-C5HR8`**: `2 MB` / `8 MB` in-package PSRAM, **requires off-package flash** on Pins 26–32 (`26=SPICS0, 27=SPIQ, 28=SPIWP, 29=VDD_SPI, 30=SPIHD, 31=SPICLK, 32=SPID`).
  * `ESP32-C5NF8R2LA`: `8 MB` flash + `2 MB` PSRAM, LGA48 `6×6 mm` (*not yet in mass production*).
* **Mechanical (`p.88 Fig 7-1`):** `D = E = 6.00 ± 0.05 mm`, `A = 0.85 ± 0.05 mm` (**`0.90 mm` max**), `e = 0.40 mm BSC`, `b = 0.20 ± 0.05 mm`, `L = 0.35 ± 0.05 mm`, **Exposed Pad `D1 = E1 = 4.70 ± 0.05 mm` (Pin 49 = `GND`)**.
* **Crystal (`HDG p.11–12`):** **`48.000 MHz ±10 ppm` ONLY** (`40 MHz` NOT supported!), add `24 nH` series inductor on `XTAL_P` (Pin 5). Optional `32.768 kHz` (`ESR <= 70 kΩ`) on Pins 9–10.
* **Strapping Pins (`p.33–35 Tables 3-1, 3-3, 3-4`):**
  * **Boot Mode:** `GPIO28` (Pin 38, WPU=1), `GPIO27` (Pin 37, WPU=1), `GPIO26` (Pin 36, float).
    * `GPIO28 = 1` → **SPI Boot** (default).
    * `GPIO28 = 0, GPIO27 = 1` → **Joint Download Boot 0** (USB-Serial-JTAG / UART0).
    * `GPIO28 = 0, GPIO27 = 0, GPIO26 = 0` → **Joint Download Boot 1** (UART0 / SDIO).
  * **Other Straps:** `GPIO25` (Pin 35) & `MTDI/GPIO3` (Pin 12) = SDIO clock edge; `GPIO27` (Pin 37) = ROM print; `GPIO7` (Pin 16) = JTAG sel; `MTMS` (Pin 11).
  * **Timing (`p.31, 34`):** `t_STBL >= 50 µs`, `t_RST >= 50 µs`, `t_H >= 3 ms` (`10 kΩ + 1 µF` RC on `CHIP_PU` Pin 7).
* **Complete Pinout (Pins 1–49, `p.16–20`):**

| Pin | Name (`HR2`/`HR8`) | `HF4` Diff | Pin | Name (`HR2`/`HR8`) | `HF4` Diff | Pin | Name (`HR2`/`HR8`) | Pin | Name (`HR2`/`HR8`) |
| :-: | :--- | :--- | :-: | :--- | :--- | :-: | :--- | :-: | :--- |
| **1** | `VDDA6` (3.3V) | — | **13** | `MTCK` (`GPIO4`) | — | **25** | `SPICS1` (`GPIO15`) | **37** | `GPIO27` (Strap/WPU) |
| **2** | `GND` | — | **14** | `MTDO` (`GPIO5`) | — | **26** | `SPICS0` (`GPIO16`) [`NC` on HF4] | **38** | `GPIO28` (Boot Strap/WPU) |
| **3** | `VDDA7` (3.3V) | — | **15** | `GPIO6` (`LP_GPIO6`) | — | **27** | `SPIQ` (`GPIO17`) [`NC` on HF4] | **39** | `VDDPST3` (3.3V) |
| **4** | `XTAL_N` (48MHz) | — | **16** | `GPIO7` (JTAG Strap) | — | **28** | `SPIWP` (`GPIO18`) [`NC` on HF4] | **40** | `VDDA1` (3.3V) |
| **5** | `XTAL_P` (48MHz) | — | **17** | `GPIO8` (`PAD_COMP0`) | — | **29** | `VDD_SPI` (`GPIO19`) [`NC` on HF4] | **41** | `VDDA2` (3.3V) |
| **6** | `VDDA8` (3.3V) | — | **18** | `GPIO9` (`PAD_COMP1`) | — | **30** | `SPIHD` (`GPIO20`) [`NC` on HF4] | **42** | **`ANT_2G`** (2.4 GHz RF) |
| **7** | `CHIP_PU` (EN/RST) | — | **19** | `GPIO10` (`FSPICS0`) | — | **31** | `SPICLK` (`GPIO21`) [`NC` on HF4] | **43** | `GND` |
| **8** | `VDDPST1` (3.3V) | — | **20** | `U0TXD` (`GPIO11`) | — | **32** | `SPID` (`GPIO22`) [`NC` on HF4] | **44** | `VDDA3` (3.3V) |
| **9** | `XTAL_32K_P` (`GPIO0`) | — | **21** | `U0RXD` (`GPIO12`) | — | **33** | `GPIO23` | **45** | `VDDA4` (3.3V) |
| **10** | `XTAL_32K_N` (`GPIO1`) | — | **22** | `GPIO13` (**`USB_D-`**) | — | **34** | `GPIO24` | **46** | `VDDA5` (3.3V) |
| **11** | `MTMS` (`GPIO2`) | — | **23** | `GPIO14` (**`USB_D+`**) | — | **35** | `GPIO25` (SDIO Strap) | **47** | `GND` |
| **12** | `MTDI` (`GPIO3`) | — | **24** | `VDDPST2` (3.3V) | — | **36** | `GPIO26` (Boot Strap) | **48** | **`ANT_5G`** (5 GHz RF) |
| — | — | — | — | — | — | — | — | **49** | **`GND` (EPAD `4.70×4.70 mm`)** |

---

### 2.2 ST `USBLC6-2P6` (`SOT-666`)
* **Sources:** `usblc6-2.pdf` **p.1, p.14** | **LCSC Verified:** `C15999` (43.7k stock).
* **Package:** `SOT-666`, `1.50–1.70 × 1.10–1.30 mm` (lead span `1.50–1.70 mm`), `e = 0.50 mm`, **`H_max = 0.62 mm`**.
* **Pins (Top View):** `1 = I/O1`, `2 = GND`, `3 = I/O2`, `4 = I/O2`, **`5 = VBUS`**, **`6 = I/O1`**.
* **Specs:** `C_line <= 3.5 pF`, `I_RM <= 150 nA`, IEC 61000-4-2 `±15 kV` air / `±8 kV` contact.
* **Rev D Status:** **6/6 CORRECT on both boards** (Review 5 `REV5-CRIT-02` was a false positive!).

### 2.3 EnergyMath `EMS4000RSW` (`QFN1.4×1.8-10L`)
* **Sources:** `ems4000rsw.pdf` **p.2–5, p.9**; `dabao_v3c.kicad_sch` `U5` (`L2791–3043`, `L14939–15095`) | **LCSC Verified:** `C49186227` (2,020 stock).
* **Package:** `QFN1.4×1.8-10L` (NO EPAD), `D = 1.40 ± 0.05 mm` (3-pin sides, `e = 0.40 mm`), `E = 1.80 ± 0.05 mm` (2-pin sides), **`H_max = 0.55 mm`**, `L = 0.35–0.45 mm` (`L1 = 0.45–0.55 mm` chamfered Pin 1), `b = 0.15–0.25 mm`.
* **Pins (`Fig 3 p.3` & `Table 2 p.4`):** `1 = C0+`, `2 = C0-`, `3 = GND`, `4 = L0-`, `5 = L0+`, `6 = L1-`, `7 = L1+`, **`8 = EN#` (active LOW)**, `9 = VDD (2.5–4.5 V)`, `10 = SEL (0→L0, 1→L1)`.
* **Rev D Status:** **Board 1 `U5` pinout is 10/10 EXACT** (Review 5 `REV5-CRIT-09` was a false positive; fix only PCB footprint pad coordinates per p.9!).

### 2.4 NXP `PCF8563BS/4,118` (`HVSON-10`, `SOT650-1`)
* **Sources:** `PCF8563.pdf` (Rev 11.1, Jan 2026) **p.8–9, 31, 34, 36–37**.
* **Package:** `HVSON10` (`SOT650-1`), `3.00 ± 0.10 × 3.00 ± 0.10 mm`, `e = 0.50 mm`, **`H_max = 1.00 mm` (`0.85 mm` nom — exceeds `0.80 mm` B.Cu limit!)**, EPAD `2.15–2.55 × 1.45–1.75 mm` (**MUST BE ELECTRICALLY ISOLATED — DO NOT TIE TO GND**, p.9 Footnote `[1]`).
* **Pins (`Fig 2 & Table 3 p.8–9`):** `1 = OSCI`, `2 = OSCO`, **`3 = n.c.`**, **`4 = INT#` (open-drain, active LOW)**, **`5 = VSS (GND)`**, `6 = SDA`, `7 = SCL`, `8 = CLKOUT`, `9 = VDD`, `10 = n.c.`, `EP = ISOLATED`.
* **Crystal & `C_OSCO` (`p.34 Table 30`):** Internal **`C_OSCO = 25 pF` typ (`15–35 pF`)**. Formula: `C_L = (C_trim · C_OSCO) / (C_trim + C_OSCO) + C_stray`. Place a **SINGLE** `~6.8–7.5 pF` C0G cap on `OSCI` ONLY (for `C_L = 7.0 pF` crystal) and **`0 pF` (DNP) on `OSCO`**!
* **Standby `I_DD` (`p.31`):** `250 nA` typ / `500 nA` max @ 3 V, 25°C (`CLKOUT` disabled). I2C address: **`0x51`** (`0xA2`/`0xA3`).

### 2.5 CellWise `CW2017BAAD` (`TDFN-8`, `2.0 × 2.0 mm`)
* **Sources:** `cw2017.pdf` (`CW2017-DS V1.5` **p.1–2**) + `cw2017_ds_v1_1_page3.png` (`CW2017-DS V1.1` **p.3**).
* **Package:** `TDFN 2×2 mm - 8L` (`0.50 mm` pitch, `0.80 mm` max; NOT `2×3 mm`). Top mark: `2017BA / ADXXXX`.
* **Pins (`CW2017-DS V1.1 p.3`):** `1 = ID`, **`2 = VCELL`**, **`3 = VDD`**, **`4 = VSS (GND)`**, `5 = INT_N` (open-drain), `6 = TS`, `7 = SCL`, `8 = SDA`.
* **Application RC (`CW2017-DS V1.5 p.2 Fig 1`):** Power **BOTH** `VCELL` (`470 Ω + 1.0 µF`) **AND** `VDD` (`100 Ω + 1.0 µF`) from **`VBAT+` (`P+`)** (separate RC filters!). Do NOT power `VDD` from `3.3 V` while `VCELL` sees `4.35 V`.
* **Specs:** `I2C = 0x63`, `17 µA` normal / `0.6 µA` sleep, 14-bit ADC, `±3%` SOC accuracy.

### 2.6 TI `BQ25185DLHR` (`WSON-10`, `DLH0010A`)
* **Sources:** `bq25185.pdf` (SLUSF65B, Aug 2026) **p.4–8, 15–18, 29**.
* **Package:** `DLH0010A` WSON-10, `2.2 × 2.0 mm`, `e = 0.40 mm`, **`H_max = 0.80 mm`**, EPAD `0.9 × 1.5 mm` (`Pin 11 = GND`).
* **Pins (`p.4`):** `1 = SYS`, `2 = BAT`, `3 = STAT2`, `4 = /CE` (active LOW), `5 = GND`, `6 = TS/MR`, `7 = ILIM/VSET`, `8 = ISET`, `9 = STAT1`, `10 = IN`, `11 = GND (EPAD)`.
* **Key Specs:**
  * **`R_ILIM_VSET` for `4.35 V ±0.5%` (`p.16 Table 6-1`):** **`33 kΩ`** → `ILIM1100` (`1100 mA`), **`43 kΩ`** → `ILIM500` (`500 mA`), `V_LOWV = 3.0 V`.
  * **`R_ISET` (`p.7`):** `I_CHG = 300 A·Ω / R_ISET` (`±10%`); `600 Ω → 500 mA`, `375 Ω → 800 mA`; `R_ISET <= 264 Ω` triggers `RISET_SHORT` fault.
  * **`TS/MR` NTC (`p.8, 18`):** `I_TSMR = 38 µA` typ into **`10 kΩ @ 25°C, β(25/85)=3435 K` NTC** directly to GND (`V_HOT = 0.115 V` ≈ 3.03 kΩ, `V_COLD = 1.0075 V` ≈ 26.5 kΩ). Populate a `10 kΩ` resistor to GND **ONLY if no NTC is used** (DNP when NTC is present!).
  * **`VIN_OVP` (`p.6`):** **`18.5 V` typ (`18.0–19.0 V`)**, `25 V` abs max on `IN` (**NOT `6.6 V`!**).
  * **`VSYS` at `4.35 V` (`p.15`):** Because `VBATREG > 4.3 V`, `VSYS` operates in **battery-tracking mode**: `VSYS = max(3.8 V, VBAT + 225 mV)` → up to **`4.575 V`** at full charge!
  * **Thermal (`p.5, 8, 17`):** `P_DISS = (V_IN - V_SYS)·I_IN + (V_SYS - V_BAT)·I_BAT`, `R_θJA = 68.3 °C/W` (JEDEC), `T_REG = 100°C`, `T_SHUT = 150°C`, `I_Q_BAT = 4 µA` typ / `5 µA` max.

### 2.7 TI Frontlight Boost Options: `TPS61165` vs `TLV61046A` vs `TPS61040`
* **`TPS61165` (`tps61165.pdf` p.3–5, 8–10, 28–37):** Constant-current white LED boost (`V_FB = 200 mV ±2%`, `V_OVP = 38 V typ [37–39 V]`, `CTRL` PWM dimming `5–100 kHz`, shutdown `CTRL LOW >= 2.5 ms`). **INCOMPATIBLE with low-side cathode PWM MOSFETs** (opening cathodes drives `FB = 0 V` → `38 V` OVP destroys 20 V FETs & 30 V diodes + latches off!).
  * `DRVR` (WSON-6, `0.80 mm` max): `1=FB, 2=COMP, 3=GND, 4=SW, 5=CTRL, 6=VIN, EP=GND`.
  * `DBVR` (SOT-23-6, `1.45 mm` max): `1=VIN, 2=CTRL, 3=SW, 4=GND, 5=COMP, 6=FB` *(exact reverse of DRV!)*.
* **`TLV61046ADBVR` (`tlv61046a.pdf` p.3–5, 9, 25 — BEST ELECTRICAL CHOICE for 18.5 V dual cathode-PWM frontlight):**
  * `SOT-23-6` (`1.45 mm` max): `1=SW, 2=GND, 3=FB, 4=EN, 5=VOUT, 6=VIN`.
  * **Voltage-regulated** (`V_REF = 0.795 V`, `V_OUT = 3.3–28 V`, `V_OVP = 29.2 V`, `I_LIM = 980 mA` typ), **INTEGRATED rectifier diode + true load-disconnect isolation FET (`I_SD < 1 µA`)** — zero OVP trip at 0% cathode PWM!
* **`TPS61040` (`tps61040.pdf` p.3–5, 26–38 — BEST ULTRA-THIN `<= 1.20 mm` VOLTAGE-REGULATED OPTION):**
  * `DRVR` (WSON-6, **`0.80 mm` max**): `1=GND, 2=VIN, 3=EN, 4=FB, 5=NC, 6=SW, EP=GND`.
  * `DDCR` (Thin SOT-23-5, **`1.10 mm` max**): `1=SW, 2=GND, 3=FB, 4=EN, 5=VIN`.
  * Voltage-regulated (`V_FB = 1.233 V ±2%`, `V_OUT <= 28 V`, `I_LIM = 400 mA` typ, `I_Q = 28 µA`, `I_SD = 0.1 µA`, external 40 V Schottky required; LED series `Vf ~18 V >> VSYS` blocks DC shutdown leakage).

### 2.8 TI Buck Converters (3.3 V Main & 0.86 V Baochip-1x Core)
| MPN | PDF Citation | Package & Max H | Pinout | `V_OUT` Range | `V_FB` / `V_OUT` Acc | `I_OUT` | `I_Q` | Fit for Baochip `0.86 V`? |
| :--- | :--- | :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| **`TPS62825DMQR`** *(BEST)* | `tps62825a.pdf` p.1,3–6,32 | VSON-HR-6 (`1.5×1.5`, **`1.00 mm`**) | `1=EN, 2=PG, 3=FB, 4=GND, 5=SW, 6=VIN` | `0.6–4.0 V` | **`±1.0%`** (full temp) | `2.0 A` | **`4 µA`** (PSM) | **IDEAL** (use non-A `DMQR` for PSM 4 µA sleep!) |
| **`TPS62A02DRLR` / `PDDCR`** | `tps62a01.pdf` p.1,3–5,25–30 | SOT-563 (`0.60 mm`) / SOT-23-6 (`1.10 mm`) | `DRL`: `1=GND,2=SW,3=VIN,4=EN,5=FB,6=PG`; `DDC`: `1=EN,2=GND,3=SW,4=VIN,5=PG,6=FB` | `0.6 V–VIN` | **`±1.0%`** (0..125°C) / `±1.5%` | `2.0 A` | `23 µA` | **EXCELLENT** (`PDDCR` pin-compat w/ `TLV62569P`!) |
| **`TLV62569DBVR` / `DRLR`** | `tlv62569.pdf` p.3–4,8–9,21–29 | SOT-23-5 (`1.45 mm`) / SOT-563 (`0.60 mm`) | `DBV`: `1=EN,2=GND,3=SW,4=VIN,5=FB`; `DRL`: `1=FB,2=GND,3=VIN,4=SW,5=EN,6=NC` | `0.6 V–VIN` | **`±2.0%`** (`0.588–0.612 V`) | `2.0 A` | `35 µA` | Margin tight at `0.86 V` (`±2%` VFB); trim `0.88 V` or use `TPS62825` |
| **`TPS62840` / `TPS62841`** | `tps62840.pdf` p.4–8,13,35–44 | SON-8 `DLC` (`1.00 mm`) / HVSSOP-8 `DGR` (`1.10 mm`) | `DLC`: `1=GND,2=VIN,3=MODE,4=EN,5=VSET,6=STOP,7=SW,8=VOS` | `840`: `1.8–3.3V`; `841`: `0.8–1.55V` (50mV step) | `±1.5%` / `±2.0%` | `0.75 A` | **`60 nA`** | **NO** for `0.86 V` (only `0.85 V` or `0.90 V` steps); great for ultra-low-Iq `3.3 V` if `<= 750 mA` |
| **`TPS62745`** | `tps62745.pdf` p.3,32 | WSON-12 (`0.80 mm`) | `1=VIN,2=SW,3=GND,4=EN_VIN_SW,5=VOUT,6=VIN_SW,7=PG,8-11=VSEL4..1,12=EN` | `1.8–3.3 V` (`7451`: `1.3–2.8 V`) | — | `0.3 A` | `0.4 µA` | **NO** (min `V_OUT = 1.3 V`) |

### 2.9 TI Core LDO (`TLV755P` & `TLV758P`), Load Switch (`TPS22918`), Comparator (`TLV3501`)
* **`TLV75512PDRVR` (`1.20 V` fixed) / `TLV75801PDRVR` (`0.55–5.5 V` adj for `1.25 V`):**
  * Sources: `tlv755p.pdf` **p.3, 5, 15, 26, 48**; `tlv758p.pdf` **p.1, 3, 5–6, 26, 34**.
  * `DRV` WSON-6 (`2×2 mm`, **`0.80 mm` max**): `1=OUT, 2=NC(755)/FB(758), 3=GND, 4=EN, 5=NC(755)/DNC(758), 6=IN, EP=GND`.
  * `DBV` SOT-23-5 (`1.45 mm` max): `1=IN, 2=GND, 3=EN, 4=NC(755)/FB(758), 5=OUT`.
  * Stability: `C_OUT >= 0.47 µF` effective X5R/X7R (`1 µF` nom, `<= 200 µF`), `C_IN >= 1 µF`, `I_GND = 25 µA` typ (`33 µA` max @ 85°C).
* **`TPS22918DBVR` (`tps22918.pdf` p.3–6, 27):** `SOT-23-6` (`1.45 mm` max), `1=VIN, 2=GND, 3=ON (active HIGH), 4=CT, 5=QOD, 6=VOUT`, `1.0–5.5 V`, `2 A`, `R_ON = 52 mΩ` typ, `I_SD <= 0.1 µA`.
* **`TLV3501AIDBVR` (`tlv3501.pdf` p.1, 3, 5, 22, 30–32):** **ONLY** `SOT-23-6 (DBV, 1.45 mm)` and `SOIC-8 (D, 1.75 mm)` exist (`AIDRVR` WSON-6 is fabricated!).
  * `SOT-23-6` pins: **`1 = -IN`, `2 = V- (GND)`, `3 = +IN`, `4 = V+`, `5 = OUT`, `6 = SHDN`**.
  * **`SHDN` is ACTIVE-HIGH:** `>= V+ - 0.9 V` = **DISABLED** (`2 µA`), `<= V+ - 1.7 V` = **ENABLED** (**`3.2 mA` typ / `5.0 mA` max** — must drive HIGH in sleep!).

### 2.10 TI Muxes, I/O Expander, Logic, and ESD Array
* **`TS3A5018RSVR` (`ts3a5018.pdf` p.3–5, 17, 30–32):** `UQFN-16 RSV0016A` (`1.80×2.60×0.55 mm` max, **NO EPAD**): `1=NO1, 2=COM1, 3=NC2, 4=NO2, 5=COM2, 6=GND, 7=COM3, 8=NO3, 9=NC3, 10=COM4, 11=NO4, 12=NC4, 13=EN# (active LOW), 14=V+, 15=IN, 16=NC1`. (`EN=L, IN=L → COM-NC`; `EN=L, IN=H → COM-NO`; `EN=H → OFF`).
* **`TCA6408ARSVR` (`tca6408a.pdf` p.3–4, 7, 25, 44):** `UQFN-16 RSV0016A` (`1.80×2.60×0.55 mm` max, **NO EPAD**): `1=RESET#, 2=P0, 3=P1, 4=P2, 5=P3, 6=GND, 7=P4, 8=P5, 9=P6, 10=P7, 11=INT#, 12=SCL, 13=SDA, 14=VCCP, 15=VCCI, 16=ADDR`. `ADDR=GND → 0x20`, `ADDR=VCCP → 0x21`. Standby `I_CC = 1.0 µA` typ / `3.2 µA` max (2.3–3.6 V).
* **`TPD4E05U06DQAR` (`tpd4e05u06.pdf` p.4, 27–30):** `USON-10 DQA0010A` (`2.50×1.00×0.55 mm` max, NO EPAD).
  * Pins: `1=D1+, 2=D1-, 3=GND, 4=D2+, 5=D2-, 6=NC(D2-), 7=NC(D2+), 8=GND, 9=NC(D1-), 10=NC(D1+)` (straight-through `1↔10, 2↔9, 3↔8, 4↔7, 5↔6`).
  * **Exact Land Pattern (`p.29`):** Pitch along `2.5 mm` axis = **`0.50 mm`** (`2.00 mm` Pin 1–5 span), row center-to-center across `1.0 mm` axis = **`0.835 mm`**, pad length = **`0.565 mm`** (`0.270 mm` center gap), signal pad width = **`0.20 mm`**, GND pad width (Pins 3 & 8) = **`0.40 mm`**.
* **`SN74LVC2G74DCUR` / `DCTR` (`sn74lvc2g74.pdf` p.3, 21–24):** **SINGLE** D-FF (`DCU` VSSOP-8 `0.90 mm` max; `DCT` SSOP-8 `1.30 mm` max): `1=CLK, 2=D, 3=Q#, 4=GND, 5=Q, 6=CLR# (active LOW), 7=PRE# (active LOW), 8=VCC`.
* **`SN74LVC2G32DCTR` / `DCUR` (`sn74lvc2g32.pdf` p.3, 17, 20):** Dual 2-input OR (`DCT` `1.30 mm`; `DCU` `0.90 mm`): `1=1A, 2=1B, 3=2Y, 4=GND, 5=2A, 6=2B, 7=1Y, 8=VCC`.
* **`SN74LVC1G125DPWR` (`sn74lvc1g125.pdf` p.3; `sn74lvc1g04.pdf` p.24–25):** `X2SON-5 DPW0005A` (`0.80×0.80×0.40 mm` max): `1=OE# (active LOW), 2=A, 3=GND (0.25×0.25 mm 45° diamond center pad), 4=Y, 5=VCC`.
* **`SN74LVC1G04DPWR` (`sn74lvc1g04.pdf` p.3, 24–25):** `X2SON-5 DPW0005A` (`0.80×0.80×0.40 mm` max): `1=NC, 2=A, 3=GND (center diamond), 4=Y, 5=VCC`.

### 2.11 Memory & RF Front-End
* **`W25Q128JVPIQ` (`w25q128jv.pdf` p.6, 70):** `WSON-8 6×5 mm` (`6.00×5.00×0.80 mm` max, `e = 1.27 mm`, EP `3.40×4.30 mm`): `1=/CS, 2=DO(IO1), 3=/WP(IO2), 4=GND, 5=DI(IO0), 6=CLK, 7=/HOLD(IO3), 8=VCC`. DPD `< 1 µA`.
* **`APS6404L-3SQR-ZR` (`aps6404l-3sqr-zr.pdf` p.4, 6, 22 | LCSC `C3040877`):** `USON-8 3×2 mm` (`3.00×2.00×0.50 mm` max, `e = 0.50 mm`, narrow EP bar `0.20×1.60 mm`): `1=/CE, 2=SO/SIO1, 3=SIO2, 4=VSS, 5=SI/SIO0, 6=SCLK, 7=SIO3, 8=VDD`. **Standby `I_SB = 100 µA` typ / `140 µA` max (25°C) — power-gate for `< 60 µA` sleep!**
* **Dual-Band Diplexer (`johanson_2450DP14C5400.pdf` p.1–2 / Espressif HDG p.13):** Use **Johanson `2450DP14C5400`** (`0603 1.6×0.8×0.6 mm`, `1=5G, 2=GND, 3=2.4G, 4=GND, 5=COM, 6=GND`) or **Murata `LFD182G45DCHD481`** — OR eliminate the diplexer using **`2450AD46A5400`** Page 6 direct dual-feed (`1=5G Feed, 2=2.4G Feed, 3=NC, 4=NC`, `8.50×1.60×1.20 mm`)!

---

## 3. Verified Orderable Low-Profile Mechanical, Magnetics, and Live-Checked LCSC Passives

* **`<= 1.25 mm` `F.Cu` Push-Push microSD Slot:** **Hirose `DM3NW-SF-PEJ(800)`** — **`1.15 mm` height**, push-push with NC card-detect switch & nano-SIM jam prevention, 10,000 mating cycles (active on DigiKey/Mouser/Hirose; replaces `1.42 mm` Amphenol `114-00841-68`).
* **`<= 1.20 mm` Shielded Power Inductors:**
  * `47 µH` (EPD Boost): **TDK `VLS4012ET-470M`** (`4×4×1.20 mm`, `I_sat = 410 mA`, `DCR <= 1.02 Ω`), **Taiyo Yuden `NRS4012T470MDGJ`** (`I_sat = 350 mA`, `DCR <= 0.924 Ω`), or **Sunlord `SWPA4012S470MT`** (`I_sat = 350 mA`, `DCR <= 1.43 Ω`).
  * `10 µH` (Frontlight Boost): **TDK `VLS3012HBX-100M`** (`3×3×1.20 mm`, `I_sat = 1.33 A`, `DCR <= 0.415 Ω`) or **Sunlord `SWPA4012S100MT`** (`4×4×1.20 mm`, `I_sat = 1.10 A`, `DCR <= 0.345 Ω`).
  * `2.2 µH` / `1.0 µH` (3.3 V & 0.86 V Bucks): **Murata `DFE252012F-2R2M`** (`2.5×2.0×1.20 mm`, `I_sat = 3.3 A`, `82 mΩ`) and **`DFE252012F-1R0M`** (`I_sat = 4.7 A`, `40 mΩ`).
* **`40 V` Low-Profile Schottky Diodes (`<= 1.20 mm`):** **Nexperia `PMEG4010CEH,115`** (`SOD-123F`, `40 V 1 A`, `1.20 mm` max; replaces `1.35 mm` 30 V `MBR0530`).
* **Real `0603` PTC Fuses (`<= 1.15 mm`):** **Littelfuse `0603L110SLYR` (`1.1 A`) / `0603L150SLYR` (`1.5 A`)** (replaces `1812` Bel Fuse `0ZCG` falsely placed on `0603` pads).
* **Live-Verified LCSC Stocked Passives (see full table in `verified_ic_pinout_oracle.json`):**
  * Caps: `C1525` (`CL05B104KO5NNNC` 0402 100nF 16V X7R), `C307331` (0402 100nF 50V X7R), `C14445` (0402 1µF 10V X5R), `C52923` (0402 1µF 25V X5R), `C12530` (0402 2.2µF 6.3V X5R), `C23733` (0402 4.7µF 10V X5R), `C15849` (0603 1µF 50V X5R), `C19666` (0603 4.7µF 16V X5R), `C19702` (0603 10µF 10V X5R), `C96446` (0603 10µF 25V X5R), `C59461` (0603 22µF 6.3V X5R), `C440198` (`GRM21BR61H106KE43L` 0805 10µF 50V X5R), `C15850` (0805 10µF 25V X5R), `C45783` (0805 22µF 25V X5R), `C1545`/`C1547`/`C1548`/`C1555`/`C1562`/`C1546` (0402 50V C0G 10/12/15/22/33/100 pF).
  * Resistors (0402 1%): `C17168` (`0Ω`), `C106232` (`100Ω` Yageo), `C11702` (`1k`), `C25879` (`2.2k`), `C105871` (`4.7k` Yageo), `C105872` (`5.1k` Yageo), `C60490` (`10k` Yageo), `C25779` (`33.0k` BQ25185 4.35V/1.1A), `C25894` (`43.2k` BQ25185 4.35V/0.5A), `C25792` (`47k`), `C60491` (`100k` Yageo), `C474132` (`4.7M`).
  * Ferrites / Discretes: `C76891` (`BLM15PD121SN1D` 120Ω 1.5 A RF/power bead — replaces 200 mA `BLM15HD182SN1D`!), `C76890` (`BLM15HG601SN1D` 600Ω analog bead), `C10487` (`SI2301CDS-T1-GE3`), `C37704` (`BAT54C,215`), `C15999` (`USBLC6-2P6`), `C49186227` (`EMS4000RSW`), `C3040877` (`APS6404L-3SQR-ZR`).

## 4. Rev F.1 / F.2 / Rev G Primary Datasheet Additions (Archived under `docs/datasheets/`)
* **TI `SN74LVC74ABQAR`** (`WQFN-14-1EP_3x2.5mm_P0.5mm` / TI `BQA0014A`, `2.50 × 3.00 × 0.80 mm` max height; `docs/datasheets/sn74lvc74a.pdf`, TI `SCAS287W` Rev Dec 2024 **p.1, p.3 Fig 4-2 & Table 4-1, p.27–28**): Dual positive-edge-triggered D-type flip-flop with async active-LOW `CLR#` and `PRE#` (`1.65–3.6 V` VCC, 5.5 V tolerant inputs, `t_pd <= 5.2 ns @ 3.3 V`, `R_θJA = 102.3 °C/W`).
  * **Pins (Top View, `BQA0014A`):** **`1 = 1CLR#`**, **`2 = 1D`**, **`3 = 1CLK`**, **`4 = 1PRE#` (`VDD_3V3`)**, **`5 = 1Q`**, **`6 = 1Q#`**, **`7 = GND`**, **`8 = 2Q#`**, **`9 = 2Q`**, **`10 = 2PRE#` (`VDD_3V3`)**, **`11 = 2CLK`**, **`12 = 2D`**, **`13 = 2CLR#`**, **`14 = VCC` (`VDD_3V3`)**, **`15 = EPAD` (`GND`, `1.00 × 1.50 mm`, 65% segmented paste)**.
  * **Exact Land Pattern (`p.28 BQA0014A`):** Top/bottom vertical pads (`0.25 × 0.60 mm`) at `x = ±0.25, y = ±1.40` (Pins `1, 14, 7, 8`); left/right horizontal pads (`0.60 × 0.25 mm`) at `x = ±1.15, y = -1.00..+1.00` (0.50 mm pitch, Pins `2..6` & `9..13`); EPAD `1.00 × 1.50 mm` at `(0, 0)`. Verified `min_cu_gap = 0.250 mm`, `min_mask_web = 0.150 mm`.
* **TI `SN74LVC1G19DCKR`** (`SC-70-6` / TI `DCK0006A`, `2.00 × 1.25 × 1.10 mm` max height, `0.65 mm` pitch; `docs/datasheets/sn74lvc1g19.pdf`, TI `SCES464H` **p.3 Fig 4-3 & Table 4-1, p.10 Table 7-1, p.20**): 1-of-2 decoder/demultiplexer (`1.65–5.5 V` VCC, 5.5 V tolerant inputs, `I_off` partial-power-down isolation, `±24 mA @ 3.3 V`, `I_CC <= 10 µA`, `t_pd <= 5.4 ns @ 3.3 V`).
  * **Pins (Top View, `DCK-6`):** **`1 = A`** (address select), **`2 = GND`**, **`3 = E#`** (active-LOW enable), **`4 = Y1#`** (active-LOW output when `E#=L, A=H`), **`5 = VCC`**, **`6 = Y0#`** (active-LOW output when `E#=L, A=L`).
* **TI `TPS22919DCKR`** (`SC-70-6` / `DCK-6`, `1.10 mm` max height; `docs/datasheets/tps22919.pdf`, TI `SLVSEN5B` **p.1, p.3–5 Sec 6.5, p.20**): **`1 = IN` (`VDD_3V3`), `2 = GND`, `3 = ON` (`WIFI_SW_ON`, active HIGH, `V_IH_min = 1.0 V`, `V_IL_max = 0.35 V`), `4 = NC` (isolated, 0 copper connection), `5 = QOD` (tied to `VDD_3V3_WIFI` for active quick output discharge: internal **`R_PD = 24 Ω` typ / `35 Ω` max** @ `VIN = 3.3 V`; note `150 Ω` was legacy `TPS22918DBVR`, NOT `TPS22919DCKR`!), `6 = VOUT` (`VDD_3V3_WIFI`)**. *(`1.6–5.5 V`, `1.5 A` max, `90 mΩ` typ / `150 mΩ` max `R_ON @ 3.6 V`, **ON-state `I_Q = 8 µA` typ / `15 µA` max**, `2 nA` typ / `20 nA` max shutdown @ 25°C, Smart ON `R_PD = 530 kΩ` typ. On Board 1 Rev G `P08` with Baochip-1x `U1`, MUST use `<= 1.5 kΩ` pulldown on Pin 3 `ON` to `GND` so cold `16 kΩ` POR `GPIOPU` stays strictly `< 0.35 V` `V_IL_max`!)*
* **Alpha & Omega `AO3422`** (`SOT-23`, `1.15 mm` max height; `docs/datasheets/AO3422.pdf`, Rev 2.1 Mar 2024 **p.1–2**): **`1 = G` (`EPD_GDR`), `2 = S` (`EPD_RESE`), `3 = D` (`EPD_SW`)** — `55 V V_DS`, `2.1 A I_D`, `V_GS(th) = 0.6–2.0 V` (`1.3 V` typ), `R_DS(on) < 160 mΩ @ V_GS = 4.5 V` / `< 200 mΩ @ V_GS = 2.5 V` (`2.2 Ω` direct `R_ESE_SSD` EPD boost switch on both Rev G boards).
* **onsemi `BAT54XV2T1G`** (genuine 2-pin **`SOD-523`** Case 502 Issue G, `1.20 × 0.80 × 0.65 mm` max height; `docs/datasheets/BAT54XV2T1G.pdf`, **p.1–2, p.4**): **`1 = CATHODE` (polarity band), `2 = ANODE`** — `30 V`, `200 mA`, `V_F = 0.35 V typ / 0.40 V max @ 10 mA`, `I_R <= 2.0 µA @ 25 V`, `t_rr <= 5.0 ns`. Replaces 3-pin SOT-323 `BAT54WT1G` on Board 2 `D_WAKE_TT2` & `D_BOOT_DIS`.
* **TI `SN74LVC1G125DCKR`** (`SC-70-5` / `SOT-353` / TI `DCK0005A`, `2.00 × 1.25 × 1.10 mm` max height, `0.65 mm` pitch; `docs/datasheets/sn74lvc1g125.pdf`, TI `SCES223U` Rev Aug 2026 **p.1, p.3 Sec 4 Pin Functions, p.5–7 Sec 5.3–5.8, p.20 Orderable Addendum, p.47–49 `DCK0005A`**): Single 3-state bus buffer gate (`1.65–5.5 V` VCC, 5.5 V tolerant inputs & Hi-Z/power-off outputs, `I_off <= ±10 µA`, `I_CC <= 10 µA`, `±24 mA @ 3.0 V`, `t_pd <= 3.7 ns @ 3.3 V / 15 pF` or `<= 4.5 ns @ 3.3 V / 50 pF`, `t_en <= 5.3 ns`, `t_dis <= 5.0 ns`, `R_θJA = 371.0 °C/W`, ESD `2 kV` HBM / `1 kV` CDM, Active Production, MSL1).
  * **Pins (Top View, `DCK-5`):** **`1 = OE#`** (active-LOW output enable; HIGH = Hi-Z), **`2 = A`** (data input), **`3 = GND`**, **`4 = Y`** (3-state output), **`5 = VCC`** (`1.65–5.5 V`).
  * **Exact Package & Land Pattern (`p.47–48 DCK0005A` Rev `4214834/G 11/2024`, JEDEC MO-203):** Body `1.85–2.15 × 1.10–1.40 mm` (`2.00 × 1.25 mm` nom), lead span `1.80–2.40 mm`, max height **`1.10 mm`**, no exposed pad. NSMD land pattern: `5 × (0.95 × 0.40 mm, R0.05)` pads at `x = ±1.10 mm` (`2.20 mm` center-to-center, `1.25 mm` inner gap), `0.65 mm` vertical pitch (`y = -0.65, 0.00, +0.65 mm` for Pins `1, 2, 3`; `y = +0.65, -0.65 mm` for Pins `4, 5`; `1.30 mm` span, `0.25 mm` vertical copper gap).
* **Murata `GRM153R61A105ME95D`** (active 0402 low-profile `0.30 ± 0.03 mm = 0.33 mm` max height, `1.0 µF 10 V X5R` MLCC; Board 2 `B.Cu` bypass array).

## 5. Rev H / Rev I Active BOM Additions & Datasheet Archive Hygiene (`2026-12-16`)

* **Espressif `ESP32-C5HF4-V1.2`** (`QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm`, `0.90 mm` max height; LCSC **`C54951939`**, 1,990 JLCPCB stock, DigiKey `1904-ESP32-C5HF4CT-ND`): Active v1.2 production silicon ordering MPN for `ESP32-C5HF4` (`4 MB` in-package Quad SPI flash; identical 49-pin QFN-48 pinout per `esp32-c5_datasheet_en.pdf` p.17 Fig 2-2).
* **Nexperia `74LVC1G19GW,125`** (`SC-70-6` / `SOT363-2`, `2.00 × 1.25 × 1.10 mm` max height; LCSC **`C148208`**, 1,571 JLCPCB stock, DigiKey `1727-6072-1-ND`): 6/6 pin-identical drop-in for TI `SN74LVC1G19DCKR` (`1 = A`, `2 = GND`, `3 = E#`, `4 = 2Y#/Y1#`, `5 = VCC`, `6 = 1Y#/Y0#`; `1.65–5.5 V`, `I_off` partial-power-down isolation, `I_CC <= 4 µA`). *Provenance note: TI `sn74lvc1g19.pdf` is archived locally; Nexperia `SOT363-2` pinout and dimensions are cross-verified via live LCSC/Nexperia catalog parameters.*
* **Diodes Inc. `2N7002DW-7-F`** (`SOT-363` / `SC-70-6`, `2.00 × 1.25 × 1.10 mm` max height; LCSC **`C83571`**, 291,262 JLCPCB stock, DigiKey `2N7002DW-FDICT-ND`): Dual 60 V 115 mA N-channel enhancement MOSFET (`1 = S1`, `2 = G1`, `3 = D2`, `4 = S2`, `5 = G2`, `6 = D1`; `V_GS(th) = 1.0–2.5 V`).
* **Vishay `2N7002K-T1-GE3`** (`SOT-23` / `TO-236AB`, `1.12 mm` max height; `docs/datasheets/vishay_2n7002k.pdf`, Alt: Diodes `2N7002K-7` `C85047` `docs/datasheets/diodes_2n7002k.pdf`; LCSC **`C81445`**, 135,972 JLCPCB stock, DigiKey `2N7002K-T1-GE3CT-ND`): Single 60 V 300 mA N-channel MOSFET with integrated **2 kV HBM** gate-source Zener ESD diode (`1 = G`, `2 = S`, `3 = D`; `R_DS(on) <= 2.0 Ω @ 10 V / <= 4.0 Ω @ 4.5 V`).
* **Live-Verified `ESP32-C5` Genuine `C–L–C` RF Matching Passives (`esp32-c5_hw_design_guidelines_en.pdf` Sec 1.3.6, `R1-H05`):**
  * **2.4 GHz Port (Pin 42 `ANT_2G`):** Series `2.4 nH` 0402 RF inductor — **Murata `LQG15HS2N4S02D`** (**`C97997`**, 37,586 JLCPCB stock, SRF ≥ 6 GHz, DK `490-2607-1-ND`), **Sunlord `SDCL1005C2N4STDFM01`** (**`C370211`**, 43,057 stock) / `SDCL1005C2N4STDF` (**`C22727`**, 1,902 stock), or **TDK `MLG1005S2N4ST000`** (`C307724`, DK `445-6265-1-ND`) — flanked by two DNP **`1.5 pF` 50 V C0G 0402** tuning shunts (**FH `0402CG1R5B500NT` `C285112`** [40.5k stock, ±0.1 pF] / **`0402CG1R5C500NT` `C1552`** [195.5k stock] / **Murata `GRM1555C1H1R5BA01D` `C76957`** [64.5k stock] / **`GRM1555C1H1R5CA01D` `C76958`** [19.6k stock]).
  * **5 GHz Port (Pin 48 `ANT_5G`):** Series `1.5 nH` 0402 RF inductor — **Murata `LQG15HS1N5S02D`** (**`C77106`**, 84,895 JLCPCB stock, SRF ≥ 6 GHz, DK `490-2601-1-ND`), **TDK `MLG1005S1N5ST000`** (**`C98763`**, 2,629 stock, DK `445-6261-1-ND`), or **Sunlord `SDCL1005C1N5STDF`** (**`C27146`**, 26,581 stock) — flanked by two DNP **`0.5 pF` 50 V C0G 0402** tuning shunts (**FH `0402CG0R5B500NT` `C285052`** [81.5k stock, ±0.1 pF] / **`0402CG0R5C500NT` `C1544`** [130.3k stock] / **Murata `GRM1555C1HR50BA01D` `C77179`** [5.9k stock] / **`GRM1555C1HR50CA01D` `C76987`** [4.0k stock]).
* **Datasheet Archive Hygiene (`R1-L02`):** Deleted corrupt 737 KB HTML file `docs/datasheets/si2318cds.pdf` and updated `AO3422` `Alt_MPN` to `DMN6140L-7` (`docs/datasheets/DMN6140L.pdf`). Legacy comparison entries (`SN74AUP2G79DCUR`, `TPS22918DBVR`, `TLV61046A`, `TPS61040`, `TLV3501`, `TLV62569`, `SN74LVC2G74`, `SN74LVC2G32`, `SN74LVC1G125DPWR`, `SN74LVC1G04DPWR`) are explicitly tagged `"status_in_rev_i": "HISTORICAL_REFERENCE_SUPERSEDED"` in `verified_ic_pinout_oracle.json`.

---

## 6. Official Upstream `TinyTapeout` `TTIHP27a` QFN-64 (`QFN_TT_IHP_REV25A`) 65-Pin Bondout Lock — Closing `PRE-TAPEOUT_CHECKPOINT U_TT` (`2026-12-24`)

* **Archived Primary Reference:** `docs/datasheets/ttihp27a_qfn64_pinout_reference.md`
* **Upstream Primary Sources (`SPDX-License-Identifier: Apache-2.0`):**
  1. `TinyTapeout/tt-multiplexer` (`dev-ihp-sg13cmos5l`: `ol2/tt_top/tt_ihp_wrapper.v` & `rtl/tt_ihp_gpio.v`)
  2. `TinyTapeout/tinytapeout-ihp-27a` (`main`: `verilog/dv/mux/test_mux_tb.v`)
  3. `TinyTapeout/breakout-pcb` (`main`: `breakout-ihp-qfn/breakout-ihp-qfn.kicad_sch` `TinyTapeout:QFN_TT_IHP_REV25A`)
* **Package (`U_TT` on Board 2 `TTInk-X4P Rev K`):** `QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm` (`9.00 × 9.00 × 0.90 mm` max, `e = 0.50 mm`, `16` leads per side, `4.70 × 4.70 mm` center exposed substrate pad `Pin 65 = SUB = GND` with `3×3` `60.0%` segmented paste window array and `0.000000 mm²` paste-over-via).
* **Critical Silicon Padring Invariants Enforced by `pcb_common/true_drc_and_checklist.py` (`verify_against_pinout_oracle`):**
  1. **Pins `4, 5, 6` (`ctl[3..5]`):** Configured as `TT_PAD_IN` (`sg13cmos5l_IOPadIn` live CMOS inputs) in `tt_ihp_wrapper.v` — **MUST be tied to `GND` (NEVER left floating `NC`!)** to prevent CMOS crowbar shoot-through.
  2. **Pins `7, 8` (`nc` / `rsvd@7..8`):** Configured as `TT_PAD_NC = 16'b0000000000_00_0110` (`MODE = 4'b0110` -> `sg13cmos5l_IOPadIOVss` internal `IOVSS` tie!) — **MUST be tied to `GND` (NEVER `VDD_3V3`!)**.
  3. **Pins `23, 58` (`VAA_Analog`):** Configured as `TT_PAD_PWR_ANALOG` powering `tt_pg_3v3` `3.3 V` analog switch rail — **MUST be tied to `VDD_3V3`** with local `100 nF` decoupling (`C_TT_VAA_N`, `C_TT_VAA_S`).
  4. **Pins `30, 64` (`VDD_Core`):** Configured as `TT_PAD_PWR_CORE` (`sg13cmos5l_IOPadVdd`) — **MUST be tied to `VDD_1V25_TT`** (`1.250 V` from `U_LDO1V25` `TLV75801PDRVR`) with local `100 nF` decoupling (`C_TT_1V25_N`, `C_TT_1V25_S`) + `1.0 µF` low-profile bypass.
  5. **Pins `19..22, 25..28, 53..56, 59..62` (`analog[0..15]`):** Configured as `TT_PAD_ANALOG` (`sg13cmos5l_IOPadAnalog` + `tt_ckt_ana`) — **MUST be distinct single-pin `NC_UTT_*` nets** so zero analog mux switches short together.

| QFN-64 Pin(s) | Side (`QFN_TT_IHP`) | Official `tt_ihp_wrapper` / `QFN_TT_IHP_REV25A` Pad | IHP `sg13cmos5l` Pad Cell | `TTInk-X4P Rev K` Net Assignment | Notes |
| :---: | :---: | :--- | :--- | :--- | :--- |
| **`1`** | West | `ctl[0]` / `ctrl_ena` | `IOPadIn` | `TT_CTRL_ENA` | Driven from `U_TTLATCH` (`SN74LVC74ABQAR` `1Q`) |
| **`2`** | West | `ctl[1]` / `ctrl_sel_inc` | `IOPadIn` | `TT_SEL_INC` | Driven from `ESP32-C5` `GPIO6` (`R_TT_SINC_ISO` `1 kΩ` + `100 kΩ` PD) |
| **`3`** | West | `ctl[2]` / `ctrl_sel_rst_n` | `IOPadIn` | `TT_SEL_RST_N` | Driven from `Q_SEL_RST` (`ESP32-C5` `GPIO23`) + `10 kΩ` `R_TT_SELRST_PU` |
| **`4, 5, 6`** | West | `ctl[3..5]` / `rsvd@4..6` | `IOPadIn` | **`GND`** | Unused CMOS inputs — **tied to `GND` (never float)** |
| **`7, 8`** | West | `nc` / `rsvd@7..8` | `IOPadIOVss` | **`GND`** | Internal `IOVSS` tie — **must be `GND` (never `VDD_3V3`)** |
| **`9..16`** | West | `uo[0]..uo[7]` | `IOPadOut30mA` | `9`: `TT_EPD_DC_N`<br>`10`: `TT_SLEEP_STROBE`<br>`11`: `TT_I2C_SCL_DRV`<br>`12`: `TT_I2C_SDA_DRV`<br>`13`: `TT_UART_TX`<br>`14`: `TT_SPI_DEV_SEL`<br>`15`: `TT_UART_RTS_N`<br>`16`: `TT_FL_DAC_PWM` | `30 mA` CMOS outputs (`uo[1]` -> `10 kΩ+100 pF` -> `SN74AUP1G17` -> `SN74LVC1G74.CLK`; `uo[6]` `BIO-10` -> `U_WIFI_LVL` -> `C5_UART0_CTS`) |
| **`17, 32, 52`** | S / S / N | `VDD_IO` | `IOPadIOVdd` | **`VDD_3V3`** | `3.3 V` padring supply (`100 nF` + `1.0 µF` local bypass) |
| **`18, 31, 51`** | S / S / N | `GND_IO` | `IOPadIOVss` | **`GND`** | `3.3 V` padring ground |
| **`19..22, 25..28`** | South | `analog[0..7]` | `IOPadAnalog` | `NC_UTT_19..22`, `NC_UTT_25..28` | Distinct single-pin `NC` nets (zero analog shorts) |
| **`23, 58`** | S / N | `VAA_Analog` | `IOPadAnalog` (`3.3 V`) | **`VDD_3V3`** | Powers `tt_pg_3v3` `3.3 V` analog switch rail (`100 nF` local) |
| **`24, 57`** | S / N | `GND_Analog` | `IOPadVss` | **`GND`** | Analog ground return |
| **`29, 63`** | S / N | `GND_Core` | `IOPadVss` | **`GND`** | Core ground return |
| **`30, 64`** | S / N | `VDD_Core` | `IOPadVdd` | **`VDD_1V25_TT`** | `1.250 V` core rail (`TLV75801P`, local `100 nF` + `1.0 µF` + `4.7 µF`) |
| **`33..40`** | East | `uio[0]..uio[7]` | `IOPadInOut30mA` | `33`: `TT_FLASH_CS0_N`<br>`34`: `TT_QSPI_SD0_IC`<br>`35`: `TT_QSPI_SD1_IC`<br>`36`: `TT_QSPI_SCK_IC`<br>`37`: `TT_QSPI_SD2_IC`<br>`38`: `TT_QSPI_SD3_IC`<br>`39`: `TT_PSRAM_CS1_N`<br>`40`: `TT_RAW_CS2_N` | `30 mA` QSPI XIP Flash / PSRAM / `RAW_SPI` (`CS2#`) bus |
| **`41..48`** | East | `ui[0]..ui[7]` | `IOPadIn` | `41`: `EPD_BUSY`<br>`42`: `I2C0_SDA`<br>`43`: `TOUCH_INT` (`47 kΩ` PD)<br>`44`: `TT_WAKE_INT_N`<br>`45`: `TT_UART_RX`<br>`46`: `TT_SYS_FAULT_IN`<br>`47`: `GND` (`ui[6]` strap 0)<br>`48`: `GND` (`ui[7]` strap 0) | `ui[7:6] = 2'b00` selects stock QSPI boot (`bootPort = 00`); `ui[2]` direct `TOUCH_INT` w/ `R_TOUCH_IPD = 47 kΩ` (`0x5D` strap + `0 V` in sleep) |
| **`49`** | North | `u_rst_n` (`rst_n`) | `IOPadIn` | **`TT_RST_N`** | Driven from `U_TTLATCH` (`SN74LVC74ABQAR` `2Q`); synced on-die by `B2` |
| **`50`** | North | `u_clk` (`clk`) | `IOPadIn` | **`TT_CLK_48M`** | `48.000 MHz` from `Y_TT` (`SG-210STF` via `22 Ω` `R_TT_CLK`, `ST#` gated by `SN74LVC1G74.3 Q#`) |
| **`53..56, 59..62`** | North | `analog[8..15]` | `IOPadAnalog` | `NC_UTT_53..56`, `NC_UTT_59..62` | Distinct single-pin `NC` nets (zero analog shorts) |
| **`65` (`EPAD`)** | Center | `SUB` (`4.7×4.7 mm` EPAD) | Substrate | **`GND`** | `3×3` `60.0%` paste window array, `0.000000 mm²` paste-over-via |

---

## 7. Rev K Primary Datasheet Additions — Verified Vendor PDFs & Critical Package Catches (`2026-12-24`)

### 7.1 NXP `PCAL6416AHF,128` (`HWQFN-24` / `SOT994-1`, `LCSC C2652287`, `stk = 4,126`)
* **Primary PDF:** `docs/datasheets/PCAL6416A.pdf` (NXP Rev. 5, `3,139,316` bytes, **p.5 Fig 3, p.7 Table 3, p.9–16 Tables 5–29, p.31–32 Table 34, p.42 Fig 38, p.52 Fig 46**).
* **Package & Land Pattern (`SOT994-1`, `HWQFN-24_4x4mm_P0.5mm_EP`):**
  * Body: `4.00 × 4.00 × 0.75 mm` nom (**`0.80 mm` max**, `<= 0.85 mm`), `0.50 mm` pitch (`6` leads per side), center thermal pad `D_h = E_h = 1.95–2.25 mm` (`2.10 mm` nom).
  * Verbatim NXP Reflow Footprint (`p.52 Fig 46`): outer span `Ax = Ay = 5.000 mm`, inner span `Bx = By = 3.200 mm` → `24 × (0.900 × 0.240 mm)` perimeter lands at `span = ±2.050 mm`, `pitch = 0.500 mm` (`-1.25..+1.25 mm`), plus **`2.100 × 2.100 mm` grounded center pad (`Pin 25 = VSS/GND`)** with `3×3` `60.2%` segmented paste (`min_cu_gap = 0.260 mm`, `min_mask_web = 0.160 mm`).
* **CRITICAL `HWQFN24` vs `TSSOP24` 3-Pin Shift (`p.5 Fig 3` & `p.7 Table 3`):**
  * On `TSSOP24` (`PCAL6416APW`), `Pin 1 = INT#`, `Pin 4 = P0_0`, `Pin 12 = VSS`, `Pin 24 = VDD(P)`.
  * On **`HWQFN24` (`PCAL6416AHF`)**, all perimeter pins shift by **3**:
    * **West (`1..6`):** `1 = P0_0`, `2 = P0_1`, `3 = P0_2`, `4 = P0_3`, `5 = P0_4`, `6 = P0_5`
    * **South (`7..12`):** `7 = P0_6`, `8 = P0_7`, **`9 = VSS (GND)`**, `10 = P1_0`, `11 = P1_1`, `12 = P1_2`
    * **East (`13..18`):** `13 = P1_3`, `14 = P1_4`, `15 = P1_5`, `16 = P1_6`, `17 = P1_7`, **`18 = ADDR`** (`GND` → `0x20`, `VDD(P)` → `0x21`)
    * **North (`19..24`):** **`19 = SCL`**, **`20 = SDA`**, **`21 = VDD(P)`**, **`22 = INT#`** (open-drain active-LOW), **`23 = VDD(I2C-bus)`**, **`24 = RESET#`** (active-LOW)
    * **Center (`25`):** **`25 = EPAD (VSS / GND)`** (*p.5 Fig 3: "connected only as a secondary ground or left electrically open"*)
* **Exact Register Map (`p.10 Table 6`):**
  * Standard registers: `IN0/1 = 0x00/0x01`, `OUT0/1 = 0x02/0x03` (POR `0xFF`), `POL0/1 = 0x04/0x05` (POR `0x00`), `CFG0/1 = 0x06/0x07` (POR `0xFF` = all inputs).
  * Agile I/O registers: `OUT_DRV0A/0B/1A/1B = 0x40..0x43` (POR `0xFF`), `IN_LATCH0/1 = 0x44/0x45` (POR `0x00`), `PULL_EN0/1 = 0x46/0x47` (POR `0x00`), `PULL_SEL0/1 = 0x48/0x49` (`1 = 100 kΩ PU`, `0 = 100 kΩ PD`, POR `0xFF`), `INT_MASK0/1 = 0x4A/0x4B` (`0 = enabled`, `1 = masked`, POR `0xFF` = all interrupts masked at POR!), `INT_STATUS0/1 = 0x4C/0x4D` (read-only), `OUT_PORT_CFG = 0x4F` (`bit1=ODEN1, bit0=ODEN0`). Standby `I_DD = 1.0 µA` typ / `3.2 µA` max @ `3.3 V`.

### 7.2 TI `SN74LVC1G74DCUR` (`VSSOP-8` / `DCU0008A`, `LCSC C70285`, `stk = 17,660`) & `SN74AUP1G17DBVR` (`SOT-23-5` / `DBV0005A`, `LCSC C183012`, `stk = 3,458`)
* **Primary PDFs:** `docs/datasheets/SN74LVC1G74.pdf` (`SCES794G`, `1,427,201` bytes, **p.4 Fig 5-1, p.10 Table 8-1, p.22–24 `DCU0008A`**) & `docs/datasheets/SN74AUP1G17.pdf` (`SCES579J`, `2,727,870` bytes, **p.3, p.5–7, p.12–13, p.25–27 `DBV0005A`**).
* **`SN74LVC1G74DCUR` (`VSSOP-8_2.3x2mm_P0.5mm`, `0.90 mm` max height):**
  * **Pins (`p.4`):** `1 = CLK`, `2 = D`, **`3 = Q#`** (`\overline{Q}`), `4 = GND`, `5 = Q`, **`6 = CLR#`** (`\overline{CLR}`), **`7 = PRE#`** (`\overline{PRE}`), `8 = VCC` (`1.65–5.5 V`, `I_CC <= 10 µA` max / `< 0.1 µA` typ).
  * **Land Pattern (`p.23 DCU0008A`):** `8 × (0.85 × 0.30 mm, R0.05)` NSMD pads at `lx = ±1.55 mm` (`3.10 mm` center span), `ly = [-0.75, -0.25, +0.25, +0.75] mm` (`0.50 mm` pitch; `min_cu_gap = 0.200 mm`, `min_mask_web = 0.100 mm`).
* **`SN74AUP1G17DBVR` (`SOT-23-5`, `1.45 mm` max height):**
  * **Pins (`p.3`):** **`1 = N.C.`**, `2 = A` (Schmitt-trigger input, `V_hys = 0.42–0.77 V @ 3.3 V`), `3 = GND`, `4 = Y` (push-pull output), `5 = VCC` (`0.8–3.6 V` ONLY, `4.6 V` abs max, `I_CC <= 0.5 µA` @ 25°C / `0.9 µA` @ 85°C).
* **Verified Deadlock-Free `Q#` (`Pin 3`) `Y_TT` (`48 MHz`) Sleep Clock-Gate Truth Table (`SN74LVC1G74.pdf` p.10 Table 8-1):**
  * Wiring: `Pin 8 (VCC) = VDD_3V3`, `Pin 7 (PRE#) = VDD_3V3` (permanently `H` → zero `L/L` nonstable state!), `Pin 2 (D) = VDD_3V3` (`H`), `Pin 6 (CLR#) = Y_TT_CLR_N` (`BAT54AW` common-anode wired-AND of `SYS_RST_N` & `TT_WAKE_INT_N` + `100 kΩ` PU to `VDD_3V3`, plus DNP `0 Ω` Day-1 continuous-48MHz bypass `R_YTT_BYP` from `Y_TT_CLR_N` to `GND` — **NEVER directly shorting push-pull `Pin 3 Q#` to `VDD_3V3`!**), `Pin 1 (CLK) = SLP_CLK_SCHMITT` (`TT_SLEEP_STROBE` → `10 kΩ + 100 pF` `1 µs` RC → `SN74AUP1G17`), **`Pin 3 (Q#) = TT_Y_OE`** (`→ Y_TT.1 ST#`), `Pin 5 (Q) = NC_YTT_FF_Q`:
    1. **Cold POR / `SW_RST` (`SYS_RST_N = L`):** `PRE# = H, CLR# = L` → **`Q = L, Q# = H`** (`Y_TT` `48 MHz` **RUNNING AT COLD BOOT!**)
    2. **Sleep Entry (`SYS_RST_N = H, TT_WAKE_INT_N = H, CLK ↑, D = H`):** `PRE# = H, CLR# = H, CLK = ↑, D = H` → **`Q = H, Q# = L`** (`Y_TT.ST# = 0` → `2.5 µA` oscillator shutdown!)
    3. **Async Wake (`TT_WAKE_INT_N = L` from `PCAL6416A.INT#` / `VBUS_DET_N`):** `PRE# = H, CLR# = L, CLK = X` → **`Q = L, Q# = H` in `< 6 ns`** (`Y_TT` restarts `48 MHz` immediately without needing any clock edge; also overrides concurrent `CLK ↑` race!)

### 7.3 TI `SN74AXC4T774RSVR` (`UQFN-16` / `RSV0016A`, `LCSC C1849454`, `stk = 12,222`)
* **Primary PDF:** `docs/datasheets/SN74AXC4T774.pdf` (`SCES898C`, `2,480,290` bytes, **p.1, p.3 Fig 4-3 & Table 4-1, p.5–6, p.20–22 Table 7-1, p.40–42 `RSV0016A`**).
* **Package & Land Pattern (`UQFN-16_1.8x2.6mm_P0.4mm_RSV`, `0.55 mm` max height, NO EPAD):**
  * Verbatim `RSV0016A` (`4220314/C`, p.41): `1.80 × 2.60 × 0.55 mm`, `0.40 mm` pitch (`4-4-4-4` perimeter), `15 × (0.60 × 0.20 mm)` pads at `lx = ±0.80 mm` / `ly = ±1.20 mm` + elongated **Pin 1** `0.70 × 0.20 mm` at `(-0.75, -0.60) mm`, `mask_margin = 0.035 mm` (`min_cu_gap = 0.200 mm`, `min_mask_web = 0.130 mm`).
* **CRITICAL `RSV` Pinout (Differs from `PW`/`BQB`!) & `VCCA`-Referenced `DIRx`/`OE#` Rule (`p.3 Table 4-1`):**
  * **West (`1..4`):** `1 = A1`, `2 = A2`, `3 = A3`, `4 = A4` (referenced to `VCCA`)
  * **South (`5..8`):** **`5 = DIR3`**, **`6 = DIR4`**, **`7 = OE#`**, **`8 = GND`** *(Note: on `PW`/`BQB`, GND is Pin 10 — never mix up!)*
  * **East (`9..12`):** `9 = B4`, `10 = B3`, `11 = B2`, `12 = B1` (referenced to `VCCB`)
  * **North (`13..16`):** **`13 = VCCB`**, **`14 = VCCA`**, **`15 = DIR1`**, **`16 = DIR2`**
  * **Hard Hardware Rule (`p.1, p.3 Table 4-1, p.5 Sec 5.3`):** `DIR1..4` and `OE#` are referenced **strictly to `VCCA` (Pin 14)**! Therefore **`VCCA` (Pin 14) MUST be Always-On host `VDD_3V3`**, **`VCCB` (Pin 13) MUST be switched `VDD_3V3_WIFI`**, and **`DIR1..4` / `OE#` MUST be strapped to `VDD_3V3` (`VCCA`) or `GND` — NEVER to `VDD_3V3_WIFI` (`VCCB`)!** (`DIRx = VCCA, OE# = GND` → `A → B`; `DIRx = GND, OE# = GND` → `B → A`).
  * **`VCC` Isolation, `71 kΩ` Internal Pull-Down & `J_DBG` Series-Isolation Rule (`p.20–21 Sec 7.3.3–7.3.9` & `R2K8-M3`):** Whenever either `VCCA < 100 mV` or `VCCB < 100 mV` (`VDD_3V3_WIFI = 0 V` via `TPS22919DCKR` `24 Ω` QOD), **all `A1..A4` and `B1..B4` I/Os automatically enter Hi-Z regardless of `OE#`/`DIRx`**. Data I/Os include weak internal `~71 kΩ` pull-downs (`I_I / I_off / I_OZ <= ±4 µA` max @ 85°C); any active-LOW line needing an external pull-up (`WIFI_SPI_CS_N`, `UART_RX`, `C5_WAKE_TT_N`) MUST use **`<= 4.7 kΩ`** (`<= 7 kΩ` per p.21 Sec 7.3.9) so `V_H >= 3.1 V >> 2.0 V V_IH`! Furthermore, any enabled push-pull output (`U_WIFI_LVL2.12 B1` on Board 1, `U_WIFI_LVL.2 A2` on Board 2) MUST include a **`>= 330 Ω` (`470 Ω`) series isolation resistor** before joining any `J_DBG` UART header or pass-FET net so external debug UART injection never contends with `SN74AXC4T774`!

### 7.4 Seiko Epson `RX8130CE B6` (`SMD-10P 3.2×2.5 mm`, `LCSC C5879784`, `stk = 4,083`)
* **Primary PDF:** `docs/datasheets/RX8130CE.pdf` (Epson Application Manual `ETM50E-02`, `929,579` bytes, **p.1–7, p.14–16, p.25–28, p.36–38**).
* **CRITICAL PRIMARY-PDF CATCH — 10-Pin `SMD-10P` (NOT 8-Pin SON-8!):**
  * Live LCSC catalog (`C5879784`, `SMD-10P`) and Epson `ETM50E-02` **p.2 Fig 3.1 & p.3 Fig 5.1** prove `RX8130CE` is a **10-pin `3.2 × 2.5 × 1.00 mm` max** (`1.05 mm` WC ceiling, **NO EPAD**, must be placed on `F.Cu` outside `ANT_KEEPOUT_POLY`) ceramic module with **no external `FOE` pin** (`FOUT` is controlled over I²C via `Extension Register 0x1C` `FSEL[1:0]`!).
  * **Exact 10-Pin Map (`p.2 Fig 3.1` Top View):**
    * **West (`1..5`, top→bottom):** `1 = VIO` (`VDD_3V3`), `2 = SCL` (`I2C0_SCL`), `3 = SDA` (`I2C0_SDA`), **`4 = FOUT`** (CMOS `32.768 kHz` output; `FSEL[1:0]=00b` POR default = `32.768 kHz`, `11b` = OFF/Hi-Z), `5 = /RST` (N-ch open-drain, `NC_RTC_RST`)
    * **East (`6..10`, bottom→top):** **`6 = /IRQ`** (N-ch open-drain active-LOW → `RTC_IRQ_N`), **`7 = GND`**, **`8 = VDD`** (`VDD_3V3`), **`9 = VOUT`** (*internal switched regulator node — **MUST connect ONLY to a `1.0 µF` smoothing capacitor to `GND` (`C_RTC_VOUT`), NEVER directly to `VDD_3V3` or `GND`!***), **`10 = VBAT`** (`VDD_3V3` with `CHGEN = 0` in `0x1F`).
  * **Exact Land Pattern (`p.3 Fig 5.1`, `SON-10_3.2x2.5mm_RX8130CE` / alias `SON-8_3.2x2.5mm_RX8130CE`):** `10 × (0.90 × 0.40 mm)` pads at `lx = ±1.00 mm` (`1.10 mm` inner gap, `2.90 mm` outer X span) and `ly = [-1.40, -0.70, 0.00, +0.70, +1.40] mm` (`0.70 mm` pitch along `3.20 mm` Y-axis; `min_cu_gap = 0.300 mm`, `min_mask_web = 0.200 mm`).
  * **I²C Address & Registers (`p.14, p.25, p.36`):** 7-bit address **`0x32`** (`0110010b`, `0x64` W / `0x65` R); BCD calendar `0x10..0x16` (`SEC, MIN, HOUR, WEEK [1-hot bit0..6], DAY, MONTH, YEAR`), Alarm `0x17..0x19`, Timer `0x1A..0x1B`, Extension `0x1C` (`[7:6]=FSEL1:0`, `00=32.768 kHz`, `11=OFF/Hi-Z`), Flag `0x1D` (`bit1=VLF`), Control0 `0x1E` (`bit7=TEST=0, bit6=STOP, bit4=TIE, bit3=AIE`), Control1 `0x1F` (`bit5=CHGEN=0, bit4=INIEN`), User RAM `0x20..0x23`, Digital Offset `0x30`. Current: `1.5 µA` typ (`FOUT` OFF) / `3.5 µA` typ (`FOUT = 32.768 kHz`).
  * **Board 2 Cross-Domain `FOUT` Buffer (`U_FOUT_BUF`):** `RX8130CE.4 (FOUT)` (`VDD_3V3` domain) feeds `ESP32-C5` `Pin 9 (GPIO0 / XTAL_32K_P)` (`VDD_3V3_WIFI` domain) via `SN74LVC1G125DCKR` (`C7833`, `VCC = VDD_3V3_WIFI`, `OE# = GND`) so `Pin 9` is `I_off` Hi-Z (`0.00 V`, zero back-feed!) whenever `VDD_3V3_WIFI = 0 V`.

### 7.5 Yageo `YC124` / UNI-ROYAL `4D02` (`0402×4` Convex 8-Pin Resistor Arrays)
* **Primary PDF:** `docs/datasheets/YC124.pdf` (Yageo Rev V.10 Dec 2024, `464,611` bytes, **p.5–7**): `YC124-JR-0710KL` (`C326872`, `stk = 3,196`), `YC124-FR-0710KL` (`C136853`, `stk = 6,103`), `YC124-JR-07100KL` (`C695189`, `stk = 9,592`), `4D02WGJ0103TCE` (`C25725`, `stk = 141,506`), `4D02WGJ0104TCE` (`C25724`, `stk = 27,591`). Body `2.00 × 1.00 × 0.45 mm` (`0.55 mm` max → **`F.Cu` only on Board 2** to preserve `B.Cu <= 0.40 mm` Z-stack!), `0.50 mm` pitch, 4 isolated resistors (`1↔8, 2↔7, 3↔6, 4↔5`).

### 7.6 Seiko Epson `SG-210STF` (`Y_TT`, `2.5×2.0×0.80 mm` CMOS SPXO) & Diodes Inc. `BAT54AW-7-F` (`D_YTT_CLR`, `SOT-323` Common-Anode Dual Schottky)
* **`Seiko Epson SG-210STF 48.0000MS3` (`Osc_SG210STF_2520_4Pin`, DigiKey `SER3806CT-ND`):**
  * **Primary PDF:** `docs/datasheets/SG-210STF.pdf` (Seiko Epson `X1G004171xxxx00`, `808,475` bytes, **p.1 Specifications, p.2 External Dimensions & Pin Map**).
  * **Package & Electrical (`p.1–2`):** `2.50 × 2.00 × 0.80 mm` max 4-pad ceramic SMD CMOS SPXO (`Osc_SG210STF_2520_4Pin`: `4 × 0.90 × 0.75 mm` pads at `lx = ±0.85 mm, ly = ±0.675 mm`), `V_CC = 1.60–3.63 V` (`1.2 MHz <= f_o <= 60 MHz`), `48.0000 MHz ±25 ppm` (`-20..+70°C` `S` / `-40..+85°C` `J`), `I_CC <= 2.6 mA` max @ `3.3 V ±10%` no-load (`40 MHz < f_o <= 60 MHz`), **standby `I_std <= 2.7 µA` max @ `3.3 V` (`2.5 µA` @ `2.5 V`) when `ST# = GND`**, `V_IH >= 0.80·V_CC`, `V_IL <= 0.20·V_CC`, `t_r / t_f <= 3 ns` (`15 pF`), **`t_str <= 3 ms` max**.
  * **Exact 4-Pin Map (`p.2`):** **`1 = ST#`** (`\overline{\text{ST}}` standby/OE: `HIGH` or open → oscillation enabled; `LOW` → oscillation stopped + `OUT` High-Z), **`2 = GND`**, **`3 = OUT`** (CMOS clock output), **`4 = VCC`** (`VDD_3V3`, `0.01–0.1 µF` local bypass to `GND`).
* **`Diodes Inc. BAT54AW-7-F` / Nexperia `BAT54AW,115` (`SOT-323` / `SC-70-3`, `LCSC C134404`, `stk = 2,856`, DigiKey `BAT54AW-FDICT-ND`):**
  * **Primary PDF:** `docs/datasheets/BAT54AW.pdf` (Diodes Inc. `DS30015`, `557,806` bytes, **p.1 Top-View Pinout & Product Summary, p.4–5 SOT-323 Package Outline**).
  * **Package & Electrical:** `SOT-323` (`SC-70-3`, `2.00 × 1.25 × 1.10 mm` max, top mark `KL6`), dual common-anode 30 V 200 mA surface-mount Schottky barrier diode (`V_F <= 320 mV @ 1 mA`, `I_R <= 2 µA @ 25 V`, `t_rr <= 5 ns`).
  * **Exact 3-Pin Map (`p.1` Top View `BAT54AW`):** **`1 = K1`** (Cathode 1 → `SYS_RST_N`), **`2 = K2`** (Cathode 2 → `TT_WAKE_INT_N`), **`3 = A_COM`** (Common Anode → `Y_TT_CLR_N` into `U_YTT_FF.6 CLR#` with `100 kΩ` `R_YTT_CLR_PU` to `VDD_3V3`).
