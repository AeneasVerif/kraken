# Baochip-1x Hardware, Dabao SDK, and Lean 4 Formal Verification Specification

> **Purpose:** Complete engineering reference for designing a custom Baochip-1x (`WLCSP-71`) e-reader PCB, porting bare-metal peripheral drivers on `dabao-sdk`, and writing machine-checked Lean 4 driver proofs (`<= std3`) on the `LeanQbe/Quartz/Bao1x` verification stack.
>
> **Sources verified:**
> - Dabao v3c schematic, pin table, and BOM (`dabao_v3c.kicad_sch`, `dabao_pins.csv`, `dabao_bom.csv`)
> - Official Baochip-1x hardware documentation & authoritative pinout (`github.com/baochip/baochip-1x`: `baochip1x-pinout.ods`, `baochip1x.kicad_mod`, `ch01-00-electrical-specifications.md`, `ch03-00-io-configuration.md`, `ch04-00-adc.md`, `pmu.md`, `system-control.md`)
> - Dabao C SDK (`github.com/ArmstrongSubero/dabao-sdk` @ `main`, including `third_party/tinyusb/src/portable/corigine/udc/`)
> - Lean 4 Formal Verification Stack (`/usr/local/google/home/andreser/kraken/leanqbe/main/LeanQbe/T/Examples/Quartz/Bao1x/`, read-only)

---

## Table of Contents
1. [Part 1: Baochip-1x Physical Hardware & Dabao v3c Circuit Analysis](#part-1-baochip-1x-physical-hardware--dabao-v3c-circuit-analysis)
   - [1.1 Package Geometry & Complete 71-Ball WLCSP Grid](#11-package-geometry--complete-71-ball-wlcsp-grid)
   - [1.2 Complete 71-Ball Pinout, IOX Alternate Functions, BIO, ADC & Dabao v3c Net Mapping](#12-complete-71-ball-pinout-iox-alternate-functions-bio-adc--dabao-v3c-net-mapping)
   - [1.3 Exact Pin-Count & Peripheral Availability Census (WLCSP-71 vs. Dabao Header)](#13-exact-pin-count--peripheral-availability-census-wlcsp-71-vs-dabao-header)
   - [1.4 Power Tree, Buck Converters, Voltage Dividers & Sequencing](#14-power-tree-buck-converters-voltage-dividers--sequencing)
   - [1.5 Clocking: 48 MHz Crystal, Load Caps & Optional 32.768 kHz RTC Crystal](#15-clocking-48-mhz-crystal-load-caps--optional-32768-khz-rtc-crystal)
   - [1.6 Reset, Boot, RUN, ON, Test & USB 2.0 HS + EMS4000RSW SE0 Switch](#16-reset-boot-run-on-test--usb-20-hs--ems4000rsw-se0-switch)
   - [1.7 Complete Dabao v3c BOM & Schematic Notes](#17-complete-dabao-v3c-bom--schematic-notes)
2. [Part 2: Dabao SDK Memory Map, Peripheral APIs, Register Layouts & Errata](#part-2-dabao-sdk-memory-map-peripheral-apis-register-layouts--errata)
   - [2.1 Complete SoC Memory Map, Linker Layout & Board-Killing Tamper Regions](#21-complete-soc-memory-map-linker-layout--board-killing-tamper-regions)
   - [2.2 Clock Tree & Timing Constants](#22-clock-tree--timing-constants)
   - [2.3 Interrupt Controller (`VexRiscv` MIM/MIP + 20 IRQ Arrays + Timer0/TickTimer)](#23-interrupt-controller-vexriscv-mimmip--20-irq-arrays--timer0ticktimer)
   - [2.4 Peripheral Register Layouts & Dabao SDK C APIs](#24-peripheral-register-layouts--dabao-sdk-c-apis)
   - [2.5 Corigine USB 2.0 HS UDC (`usb_cdc` / TinyUSB DCD): TRB Rings, Event Rings & Doorbells](#25-corigine-usb-20-hs-udc-usb_cdc--tinyusb-dcd-trb-rings-event-rings--doorbells)
   - [2.6 Master Catalog of Baochip-1x Silicon Errata & Hardware Quirks](#26-master-catalog-of-baochip-1x-silicon-errata--hardware-quirks)
3. [Part 3: Lean 4 Formal Verification Stack (`Quartz/Bao1x`)](#part-3-lean-4-formal-verification-stack-quartzbao1x)
   - [3.1 Architecture, Flip-Flop Census & Axiom Hygiene (`<= std3`)](#31-architecture-flip-flop-census--axiom-hygiene--std3)
   - [3.2 SoC Address & Interrupt Map (`Arch.Soc.AddrMap`)](#32-soc-address--interrupt-map-archsocaddrmap)
   - [3.3 BIO Hardware Schema (`Bio.Arch.BioBdmaTypes`, 11,849 FF)](#33-bio-hardware-schema-bioarchbiobdmatypes-11849-ff)
   - [3.4 BIO Instruction-Level ISA Specification (`Bio.Verify.BioIsa.*`)](#34-bio-instruction-level-isa-specification-bioverifybioisa)
   - [3.5 BIO Layer-L5 Verified Firmware Proof Patterns (`Bio.Verify.Programs.*`)](#35-bio-layer-l5-verified-firmware-proof-patterns-bioverifyprograms)
   - [3.6 5-Core AMBA Bus & Dual-Silicon Composition (`Verify.FiveCore.*`)](#36-5-core-amba-bus--dual-silicon-composition-verifyfivecore)
   - [3.7 Main-Chip End-to-End Proofs & Silicon Datasheet Theorems (`EndToEnd`, `SiliconDatasheetTheorems`, `AuditCaveats`)](#37-main-chip-end-to-end-proofs--silicon-datasheet-theorems-endtoend-silicondatasheettheorems-auditcaveats)
   - [3.8 Actionable Blueprint for Writing New Machine-Checked Baochip-1x Driver Proofs](#38-actionable-blueprint-for-writing-new-machine-checked-baochip-1x-driver-proofs)

---

# Part 1: Baochip-1x Physical Hardware & Dabao v3c Circuit Analysis

## 1.1 Package Geometry & Complete 71-Ball WLCSP Grid

- **Package:** `WLCSP-71_9x8_4.062x3.762mm` (TSMC 22 nm SoC, internal codename *Daric*)
- **Body size:** `4.062 mm × 3.762 mm`
- **Grid:** `8 rows (A–H) × 9 columns (1–9)` = 72 sites minus depopulated corner ball **`A1`** (pin-1 orientation key) = **71 balls**
- **Ball pitch:** **`0.40 mm`** uniform (`X ∈ [-1.6, +1.6] mm`, `Y ∈ [-1.4, +1.4] mm` in `baochip1x.kicad_mod`)
- **PCB Land Pad:** `0.23 mm` diameter circular SMD pad (`F.Cu`, `F.Mask`, `F.Paste`)
- **PCB Escape Note:** Because of the `0.40 mm` ball pitch, **Dabao v3c** is a 2-layer board that escapes only the outer perimeter balls (plus `PA4` bridged directly to adjacent `PC9`) and ties selected interior unused GPIOs to adjacent power/ground balls to avoid via-in-pad. A **4-layer or 6-layer HDI PCB** (e.g., `0.15/0.25 mm` via-in-pad or `0.10/0.20 mm` microvias, 3/3 mil trace/space) can escape **all 47 GPIO balls** plus `X32KIN`/`X32KOUT`/`DUART`/`XRSTn`.

### Physical 8×9 Ballout Grid (Top-Down View from `baochip1x-pinout.ods` & `dabao_v3c.kicad_sch`)

| Row \ Col | **1** | **2** | **3** | **4** | **5** | **6** | **7** | **8** | **9** |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **A** | *(DEPOP)* | `USB_D+` (`USB0PP`) | `V3.3IN` (`VDD33`) | `VDD.85` (`VDD85`) | `PB5` | `PB4` | `PB3` | `PB2` | `PB1` |
| **B** | `USB_D-` (`USB0PN`) | `GND` | `X32KIN` | `X32KOUT` | `PB6` | `PB7` | `VDDIO` | `PB8` | `PB11` |
| **C** | `VDD2.5` (`VDD25`) | `PC15` | `GND` | `PA5` | `GND` | `PF9_PA0` | `VDDIO` | `PB9` | `PB12` |
| **D** | `PC13` | `PC14` | `DUART` | `GND` | `WMS` (`GND_TP`) | `PB0` | `PA7` | `PB10` | `PB13` |
| **E** | `PC12` | `PF0` | `PC5` | `PF1` | `XRSTn` | `VDDAO` | `VDD.85` | `PC4` | `PB14` |
| **F** | `PC11` | `PF8_PA1` | `PA3` | `PC6` | `GND` | `PA6` | `VDD.85` | `PF7_PA2` | `PC0` |
| **G** | `PC10` | `PF3` | `PA4` | `PF2` | `PF4` | `PB15` | `PF5` | `PF6` | `PC1` |
| **H** | `X48MI` | `X48MO` | `PC9` | `V3.3RR` (`VDD33R`) | `AORSTn` | `PC8` | `PC7` | `PC3` | `PC2` |

---

## 1.2 Complete 71-Ball Pinout, IOX Alternate Functions, BIO, ADC & Dabao v3c Net Mapping

All GPIO pads support selectable drive strength (`2 / 4 / 8 / 12 mA`), Schmitt trigger input, slew-rate control, and **internal pull-up only** (enabled by default at reset: `GPIOPU* = 0xFFFF`).
When `IOX_BIOSEL[n] = 1` (and pin set to `AF1`), **BIO[n] overrides AF1 and pad OE**. When the Always-On Keypad Controller (`KPC`) is active, **KPC overrides `PF2..PF9` (and therefore conflicts with `PA0..PA2` on shared balls `C6/F2/F8`!)**.

### A. Power & Ground Balls (15 Balls)

| Ball | KiCad Name | Official Name | Power Domain / Rail | Dabao v3c Net & Decoupling | Notes |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **A3** | `V3.3IN` | `VDD33` | 2.7–3.6 V (3.3 V nom) | `+3.3V` (`C9` 2.2 µF, `C4` 0.1 µF) | Main PMU, Ports A & F, TEST, XTAL48M, USB PHY 3.3 V |
| **H4** | `V3.3RR` | `VDD33R` | 2.7–3.6 V (3.3 V nom) | `+3.3V` (`C2` 1.0 µF) | ReRAM analog supply (`VDDRR0`/`VDDRR1`; doc also notes `USBVCC33`) |
| **B7** | `VDDIO` | `VDDIO` | **1.8 V – 3.3 V** | `+3.3V` (`C7` 0.1 µF) | I/O bank supply for **Ports B & C** (`VDD33_BCPAD`) |
| **C7** | `VDDIO` | `VDDIO` | **1.8 V – 3.3 V** | `+3.3V` | Second I/O bank ball for **Ports B & C** |
| **A4** | `VDD.85` | `VDD85` | 0.7–0.9 V (0.85 V nom) | `+0.9V` (`0.8592 V` from U4; `C15` 2.2 µF, `C11` 1.0 µF, `C8` 0.1 µF) | Core logic + USB/PLL/ADC 0.85 V (`VDD85D` + `VDD85A` ganged in pkg) |
| **E7** | `VDD.85` | `VDD85` | 0.7–0.9 V (0.85 V nom) | `+0.9V` (`0.8592 V`) | Core logic supply |
| **F7** | `VDD.85` | `VDD85` | 0.7–0.9 V (0.85 V nom) | `+0.9V` (`0.8592 V`) | Core logic supply |
| **E6** | `VDDAO` | `VDDAO` | 0.8 V (0.77 V LDO nom) | `+0.9V` (`0.8592 V` tied to `VDD.85`) | Always-On core supply; can be standalone (decouple 1.0 µF) or tied to `VDD85` |
| **C1** | `VDD2.5` | `VDD25` | 2.55 V (internal LDO out) | `2.5V` (`C5` 2.2 µF 6.3 V X5R to GND) | Internal `ANA_VDD25` LDO output feeding PLL (`PLL25VPAD`) & ADC (`ADCAVDD`) |
| **B2** | `GND` | `GND` | Ground | `GND` | Common internal ground (`VSS`/`DVSS`/`VSSA`/`VSSPLL`/`ADCAVSS`) |
| **C3** | `GND` | `GND` | Ground | `GND` | Common ground |
| **C5** | `GND` | `GND` | Ground | `GND` | Common ground |
| **D4** | `GND` | `GND` | Ground | `GND` | Common ground |
| **F5** | `GND` | `GND` | Ground | `GND` | Common ground |
| **D5** | `GND_TP` | `WMS` | `VDD33_TESTPAD` | `GND` (**MUST tie to GND**) | Work/Test Mode Select input — tie solidly to `GND` for normal boot |

### B. Dedicated Clocks, Reset, USB PHY & Debug Balls (9 Balls)

| Ball | KiCad Name | Official Name | Power Domain | Dabao v3c Connection | Function & Design Guidance |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **A2** | `USB_D+` | `USB0PP` | `VDD33`/`VDD85` | `USBC_P` → `U5.7 (L1+)` | USB 2.0 HS (480 Mbps) / FS D+ differential pair (45 Ω internal $R_{\text{OUT}}$, $\le 3\text{ pF}$) |
| **B1** | `USB_D-` | `USB0PN` | `VDD33`/`VDD85` | `USBC_N` → `U5.6 (L1-)` | USB 2.0 HS / FS D- differential pair |
| **H1** | `X48MI` | `XTAL481` | `VDD33` | `XI_48M` → `Y2.1`, `C1` (33 pF C0G), `R3` (4.7 MΩ) | 48.000 MHz crystal oscillator input |
| **H2** | `X48MO` | `XTAL480` | `VDD33` (12 mA) | `XO_48M` → `Y2.3`, `C10` (33 pF C0G), `R3` (4.7 MΩ) | 48.000 MHz crystal oscillator output |
| **B3** | `X32KIN` | `XTAL32KIN` | `VDD33` (AO) | `[NC]` on Dabao | 32.768 kHz RTC crystal input (**populate on custom e-reader PCB!**) |
| **B4** | `X32KOUT` | `XTAL32KOUT` | `VDD33` (AO, 2 mA) | `[NC]` on Dabao | 32.768 kHz RTC crystal output |
| **H5** | `AORSTn` | `AOXRSTN` | `VDD33` (AO) | `RST_N` → `U3.30 (RUN)`, `R4` (10 kΩ), `C13` (0.1 µF), `R2` (100 Ω)+`SW1` | Always-On active-low full-chip reset (clears AO domain/BUREG/RTC too) |
| **E5** | `XRSTn` | `XRSTN` | `VDD33` (TEST) | Unconnected on Dabao v3c | Core-only active-low reset (preserves AO domain) |
| **D3** | `DUART` | `DUART` | `VDD33` (TEST, 2 mA) | `[NC]` on Dabao | Dedicated debug UART console (boot0 output; add test pad on custom PCB) |

### C. Port A & Port F (Always-On) GPIO Balls (15 Physical Balls; Powered by `VDD33` = Fixed 3.3 V)

> **CRITICAL SHARED-BALL WARNING:** `PF9`/`PA0` (`C6`), `PF8`/`PA1` (`F2`), and `PF7`/`PA2` (`F8`) are physically ganged inside the WLCSP-71 package! Never drive conflicting values on both banks, and never enable KPC while using `PA0..PA2`!

| Ball | KiCad Name | Official Name | AF0 (GPIO) | AF1 | AF2 | AF3 | Analog / AO | Dabao v3c Connection |
| :---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **C6** | `PF9_PA0` | `PF9_KP03_PA0` | `PA0` / `PF9` | `KPO[3]` (PF9) | `I2C1_SCL_A` (PA0) | `PWM0[0]` (PA0) | — | Tied to `+3.3V` (2-layer escape tie-off) |
| **F2** | `PF8_PA1` | `PF8_KPI3_PA1` | `PA1` / `PF8` | `KPO[2]` (PF8) | `I2C1_SDA_A` (PA1) | `PWM0[1]` (PA1) | — | `[NC]` |
| **F8** | `PF7_PA2` | `PF7_KP02_PA2` | `PA2` / `PF7` | `KPO[1]` (PF7) | — | `PWM0[2]` (PA2) | — | `[NC]` |
| **F3** | `PA3` | `PA3_RX0` | `PA3` | `UART0_RX_A` | — | `PWM0[3]` | — | Tied to `GND` |
| **G3** | `PA4` | `PA4_TX0` | `PA4` | `UART0_TX_A` | — | — | **`ADC0`** | **Shorted to `PC9` (Pin 6)** on Dabao! |
| **C4** | `PA5` | `PA5` | `PA5` | — | `I2C0_SCL_A` | — | **`ADC1`** | Tied to `GND` |
| **F6** | `PA6` | `PA6` | `PA6` | — | `I2C0_SDA_A` | — | **`ADC2`** | Tied to `+0.9V` (0.8592 V core rail!) |
| **D7** | `PA7` | `PA7` | `PA7` | — | — | — | **`ADC3`** | Tied to `+3.3V` |
| **E2** | `PF0` | `PF0` | `PF0` | — | — | — | **AO Wake (low)** | `[NC]` (**Use for Power-Down wake button!**) |
| **E4** | `PF1` | `PF1` | `PF1` | — | — | — | **AO Wake (low)** | Tied to `GND` (why `power.c` masks PF1!) |
| **G4** | `PF2` | `PF2_KPI0` | `PF2` | `KPI[0]` | — | — | AO GPIO | `[NC]` |
| **G2** | `PF3` | `PF3_KPO0` | `PF3` | `KPI[1]` *(IO_Map)* | — | — | AO GPIO | `[NC]` |
| **G5** | `PF4` | `PF4_KPI1` | `PF4` | `KPI[2]` | — | — | AO GPIO | `[NC]` |
| **G7** | `PF5` | `PF5_KP01` | `PF5` | `KPI[3]` | — | — | AO GPIO | Unconnected |
| **G8** | `PF6` | `PF6_KPI2` | `PF6` | `KPO[0]` | — | — | AO GPIO | `[NC]` |

*(Note: Official `IO_Mapping` sheet assigns `PF2..PF5 = KPI[0..3]` and `PF6..PF9 = KPO[0..3]`, whereas legacy ball-name labels swap KPO/KPI names on some balls; `ch01-00-electrical-specifications.md` states `IO_Mapping` / `baochip1x-pinout.ods` is authoritative.)*

### D. Port B GPIO / BIO[0..15] Balls (16 Physical Balls; Powered by `VDDIO` = 1.8 V or 3.3 V)

| Ball | Pin | BIO | AF1 (BIO overrides if `BIOSEL=1`) | AF2 | AF3 | Dabao Header Pin | Dabao v3c Net |
| :---: | :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **D6** | `PB0` | `BIO0` | `CAM_DATA[0]` | — | `PWM1[0]` | — | Tied to `+3.3V` |
| **A9** | `PB1` | `BIO1` | `CAM_DATA[1]` | — | `PWM1[1]` | **29** | `PB1` |
| **A8** | `PB2` | `BIO2` | `CAM_DATA[2]` | — | `PWM1[2]` | **31** | `PB2` |
| **A7** | `PB3` | `BIO3` | `CAM_DATA[3]` | — | `PWM1[3]` | **32** | `PB3` |
| **A6** | `PB4` | `BIO4` | `CAM_DATA[4]` | — | — | **34** | `PB4` |
| **A5** | `PB5` | `BIO5` | `CAM_DATA[5]` | — | — | **35** | `PB5` |
| **B5** | `PB6` | `BIO6` | `CAM_DATA[6]` | — | — | — | `[NC]` |
| **B6** | `PB7` | `BIO7` | `CAM_DATA[7]` | — | — | — | `[NC]` |
| **B8** | `PB8` | `BIO8` | `CAM_HSYNC` | `SPIM2_CLK_A` | — | — | `[NC]` |
| **C8** | `PB9` | `BIO9` | `CAM_VSYNC` | `SPIM2_SD0_A` (MOSI) | — | — | `[NC]` |
| **D8** | `PB10` | `BIO10` | `CAM_CLK` | `SPIM2_SD1_A` (MISO) | — | — | `[NC]` |
| **B9** | `PB11` | `BIO11` | **`I2C0_SCL_B`** | `SPIM2_CSN0_A` | — | **27** | `PB11` |
| **C9** | `PB12` | `BIO12` | **`I2C0_SDA_B`** | `SPIM2_CSN1_A` | — | **26** | `PB12` |
| **D9** | `PB13` | `BIO13` | **`UART2_RX_B`** | `SCIF_SCK` | — | **16** | `PB13` (console RX) |
| **E9** | `PB14` | `BIO14` | **`UART2_TX_B`** | `SCIF_DAT` | — | **15** | `PB14` (console TX) |
| **G6** | `PB15` | `BIO15` | — | — | — | — | `[NC]` |

### E. Port C GPIO / BIO[16..31] Balls (16 Physical Balls; Powered by `VDDIO` = 1.8 V or 3.3 V)

| Ball | Pin | BIO | AF1 (BIO overrides if `BIOSEL=1`) | AF2 | AF3 | Dabao Header Pin | Dabao v3c Net |
| :---: | :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **F9** | `PC0` | `BIO16` | `SDIO_CLK` *(buggy)* | **`SPIM2_CLK_B`** | `PWM2[0]` | **14** | `PC0` |
| **G9** | `PC1` | `BIO17` | `SDIO_CMD` *(buggy)* | **`SPIM2_SD0_B`** (MOSI) | `PWM2[1]` | **12** | `PC1` |
| **H9** | `PC2` | `BIO18` | `SDIO_DATA[0]` *(buggy)* | **`SPIM2_SD1_B`** (MISO) | `PWM2[2]` | **11** | `PC2` |
| **H8** | `PC3` | `BIO19` | `SDIO_DATA[1]` *(buggy)* | **`SPIM2_CSN0_B`** | `PWM2[3]` | **10** | `PC3` |
| **E8** | `PC4` | `BIO20` | `SDIO_DATA[2]` *(buggy)* | `SPIM2_CSN1_B` | — | — | `[NC]` |
| **E3** | `PC5` | `BIO21` | `SDIO_DATA[3]` *(buggy)* | **`I2C3_SCL_B`** | — | — | Tied to `GND` |
| **F4** | `PC6` | `BIO22` | — | **`I2C3_SDA_B`** | — | — | Tied to `GND` |
| **H7** | `PC7` | `BIO23` | **`SPIM1_SD0_A`** (QSPI D0) | `SDDC_DAT0` | — | **9** | `PC7` |
| **H6** | `PC8` | `BIO24` | **`SPIM1_SD1_A`** (QSPI D1) | `SDDC_DAT1` | — | **7** | `PC8` |
| **H3** | `PC9` | `BIO25` | **`SPIM1_SD2_A`** (QSPI D2) | `SDDC_DAT2` | — | **6** | `PC9` (+ `PA4` ADC0) |
| **G1** | `PC10` | `BIO26` | **`SPIM1_SD3_A`** (QSPI D3) | `SDDC_DAT3` | — | **5** | `PC10` |
| **F1** | `PC11` | `BIO27` | **`SPIM1_CLK_A`** (QSPI CLK) | `SDDC_CLK` | — | **4** | `PC11` |
| **E1** | `PC12` | `BIO28` | **`SPIM1_CSN0_A`** (QSPI CS0) | `SDDC_CMD` | — | **2** | `PC12` |
| **D1** | `PC13` | `BIO29` | `SPIM1_CSN1_A` *(avoid if SE0)* | — | — | **1** | `PC13` (`SW2` PROG + `U5.SEL`!) |
| **D2** | `PC14` | `BIO30` | — | — | — | — | `[NC]` (`PC14_SE0` on Baosec) |
| **C2** | `PC15` | `BIO31` | — | — | — | — | `[NC]` |

---

## 1.3 Exact Pin-Count & Peripheral Availability Census (WLCSP-71 vs. Dabao Header)

> **CRITICAL ARCHITECTURE CATCH FOR CUSTOM E-READER PCB DESIGN:**
> On the die, Baochip-1x has 6 GPIO ports (`PA`–`PF`), 4 SPI masters (`SPIM0..3`), 4 I2C masters (`I2C0..3`), 4 UARTs (`UART0..3`), and 4 PWM slices (`PWM0..3`). **However, `PD[15:0]` and `PE[15:0]` are NOT bonded out on the `WLCSP-71` package!**

| Resource | On-Die Silicon | Available on `WLCSP-71` (Custom PCB) | Available on Dabao Eval Header (`U3`) | Design Implication for E-Reader |
| :--- | :---: | :---: | :---: | :--- |
| **Total physical GPIO balls** | 82 (`PA`–`PF`) | **47 balls** (`8 PA + 7 PF0..6 + 16 PB + 16 PC`; `PF7..9` tied to `PA2..0`) | **20 header pins** (`9 PB + 11 PC`, with `PA4` shorted to `PC9`, `PC13` shared w/ PROG+SE0) | Custom 4/6-layer PCB gains **+27 extra GPIOs** over Dabao (including `PF0/PF1` AO wake, `PC5/6` I2C3, `PA0/1` I2C1, `PA3/4` UART0, `PB6..10/15`, `PC4/14/15`, `PF2..6`)! |
| **BIO[0..31] channels** | 32 | **All 32** (`PB0..15`, `PC0..15`) | 20 (`PB1..5,11..14`, `PC0..3,7..13`) | All 32 BIO pins usable on custom PCB! |
| **Hardware UDMA SPI Masters** | 4 (`SPIM0..3`) | **2 independent instances** (`SPIM1` QSPI on `PC7..13`; `SPIM2` on `PC0..4` *or* `PB8..12`). **`SPIM0` & `SPIM3` are unbonded (`PD`/`PE`)!** | 2 (`SPIM1` QSPI on `PC7..12`, `SPIM2` on `PC0..3`) | For 3 SPI devices (EPD + microSD + ESP32-C5): put EPD + SD on `SPIM1`/`SPIM2` (or share a bus with GPIO CS), **OR** implement a 3rd dedicated SPI master at 25+ MHz in a **700 MHz BIO core** (formally verifiable in Lean 4!). |
| **Hardware UDMA I2C Masters** | 4 (`I2C0..3`) | **3 independent instances:** `I2C0` (`PB11/12` AF1 or `PA5/6` AF2), `I2C1` (`PA0/1` AF2), `I2C3` (`PC5/6` AF2). (`I2C2` unbonded) | 1 (`I2C0` on `PB11/12`) | Can isolate high-speed 400 kHz GT911 touch (`I2C0`) from CW2017 fuel gauge / PMIC (`I2C3`)! |
| **Hardware UDMA UARTs** | 4 + `DUART` | **2 + `DUART`:** `UART0` (`PA3/4` AF1), `UART2` (`PB13/14` AF1, console), `DUART` (`D3`). (`UART1/3` unbonded) | 1 (`UART2` on `PB13/14`) | Keep `UART2` on `PB13/14` for `dabao-sdk` / `boot1` console compatibility! |
| **Hardware PWM Slices** | 4 × 4 ch = 16 | **3 slices × 4 ch = 12 outputs:** `PWM0` (`PA0..3`), `PWM1` (`PB0..3`), `PWM2` (`PC0..3`). (`PWM3` unbonded) | 7 (`PB1..3` PWM1.1–3, `PC0..3` PWM2.0–3) | Dedicated `PWM1.1`/`PWM1.2` (`PB1`/`PB2`) for dual warm/cool frontlight! |
| **ADC Inputs (10-bit SAR)** | 4 + Temp | **4 channels:** `PA4` (`ADC0`), `PA5` (`ADC1`), `PA6` (`ADC2`), `PA7` (`ADC3`) | 1 (`ADC0` on `PC9`/`PA4`) | Input range strictly **0.3 V – 1.0 V** ($V_{\text{BG}} = 1.208\text{ V}$). Always disable pull-up on analog pin! |
| **GPIO IRQ Lines (`INTCR`)** | **8 lines total** | **8 simultaneous lines** across all 47 GPIOs (`INTCR0..7` → NVIC 144 / `IRQ_ARRAY10`) | 8 lines | Budget carefully across EPD `BUSY`, GT911 `INT`, ESP32-C5 `DATA_READY`/`HANDSHAKE`, buttons, SD `CD`! (Or poll via BIO!) |
| **AO Power-Down Wake Pins** | 2 (`PF0`, `PF1`) + KPC + RTC | **2 pins (`PF0`, `PF1`)** + 4×4 `KPC` + `RTC` | **0 pins** (`PF1` tied GND, `PF0` NC) | On custom PCB, route Power button to `PF0` (`E2`) and Page/Charger wake to `PF1` (`E4`) with external pull-ups! |
| **SDIO Host** | 1 (`PC0..PC5`) | **UNUSABLE (3 silicon RTL bugs)** | Unusable | Must use **SPI mode** for microSD! |

---

## 1.4 Power Tree, Buck Converters, Voltage Dividers & Sequencing

### Dabao v3c Power Architecture

```text
USB-C J1 (VBUS 5V) ──┬── R1 (10k 1%) ── GND
                     ├── U3.40 (VBUS)
                     └── D1 (1N5819WS Schottky) ──► VSYS (U3.39)
                                                      ├── R10 (10k 1%) ──► EN (U3.37 ON / 3V3_EN)
                                                      │                      ├──► U6.1 (EN)
                                                      │                      └──► U4.1 (EN)
                                                      ├── C12 (10uF 25V) ──► U6 (MT3406, 3.3V Buck)
                                                      │                       ├── SW → L1 (2.2uH) → +3.3V (3.318 V)
                                                      │                       ├── FB_3.3V ← R7 (453k) / R6 (100k)
                                                      │                       └── C14 (10uF), C2 (1uF), C9 (2.2uF), C4/C7/C18 (0.1uF)
                                                      │                             ├──► U1.A3 (V3.3IN), U1.H4 (V3.3RR)
                                                      │                             ├──► U1.B7/C7 (VDDIO), U5.9 (VDD), U3.36 (3V3)
                                                      └── C17 (10uF 25V) ──► U4 (MT3406, 0.85V Core Buck)
                                                                              ├── SW → L2 (2.2uH) → +0.9V (0.8592 V)
                                                                              ├── FB_0.85V ← R9 (43.2k) / R8 (100k)
                                                                              └── C16 (10uF), C15 (2.2uF), C11 (1uF), C8 (0.1uF)
                                                                                    └──► U1.A4/E7/F7 (VDD.85), U1.E6 (VDDAO)

Internal LDOs inside U1 (Baochip-1x):
  - VR25 (2.55 V analog LDO for PLL + ADC) ──► U1.C1 (VDD2.5) ── C5 (2.2uF 6.3V X5R) ── GND
  - VR85D / VR85A (0.85 V internal LDOs)   ──► Overridden by external U4 (0.8592 V > 0.85 V LDO default!)
  - VRAO (0.77 V AO LDO)                   ──► Overridden on Dabao (VDDAO tied to +0.9V); standalone needs 1.0uF cap
```

### Exact Feedback Divider Voltage Calculations (`MT3406`, $V_{\text{FB}} = 0.600\text{ V}$)

Formula from `MT3406` datasheet and verbatim schematic text notes in `dabao_v3c.kicad_sch`:
$$V_{\text{OUT}} = V_{\text{FB}} \cdot \left(1 + \frac{R_{\text{top}}}{R_{\text{bot}}}\right) = 0.6\text{ V} \cdot \left(1 + \frac{R_{\text{top}}}{R_{\text{bot}}}\right)$$

1. **+3.3 V Rail (`U6` `MT3406`):**
   - $R_{\text{top}} = \text{R7} = 453\text{ k}\Omega\ (\pm 1\%)$, $R_{\text{bot}} = \text{R6} = 100\text{ k}\Omega\ (\pm 1\%)$
   - **Nominal output:**
     $$V_{\text{OUT,3V3}} = 0.6 \times \left(1 + \frac{453}{100}\right) = 0.6 \times 5.53 = \mathbf{3.318\text{ V}}$$
   - **Resistor-only $\pm 1\%$ worst-case range** (at nominal $V_{\text{FB}} = 0.600\text{ V}$):
     - Min ($453 \times 0.99 / (100 \times 1.01)$): $0.6 \times (1 + 4.4403) = \mathbf{3.264\text{ V}}$
     - Max ($453 \times 1.01 / (100 \times 0.99)$): $0.6 \times (1 + 4.6215) = \mathbf{3.373\text{ V}}$
   - Well within Baochip-1x `VDD33` operating spec (`2.7 V – 3.6 V`, USB PHY `2.97 V – 3.63 V`).

2. **+0.85 V Core Rail (`U4` `MT3406`, schematic net `+0.9V`):**
   - $R_{\text{top}} = \text{R9} = 43.2\text{ k}\Omega\ (\pm 1\%)$, $R_{\text{bot}} = \text{R8} = 100\text{ k}\Omega\ (\pm 1\%)$
   - **Nominal output:**
     $$V_{\text{OUT,CORE}} = 0.6 \times \left(1 + \frac{43.2}{100}\right) = 0.6 \times 1.432 = \mathbf{0.8592\text{ V}}$$
   - **Resistor-only $\pm 1\%$ worst-case range** (at nominal $V_{\text{FB}} = 0.600\text{ V}$):
     - Min: $0.6 \times (1 + 0.4234) = \mathbf{0.8541\text{ V}}$
     - Max: $0.6 \times (1 + 0.4407) = \mathbf{0.8644\text{ V}}$
   - **Why trimmed to `0.8592 V`?** Verbatim schematic notes:
     - *"External regulator needed for full frequency operation / Thermal dissipation is too high using LDO alone"*
     - *"Trim slightly high to ensure SW > LDO default voltage over tolerance"*
   - Fits comfortably inside Baochip-1x `VDD85` spec (`0.7 V – 0.9 V`; USB PHY `VCCCORE` `0.72 V – 0.88 V`).

### Power Consumption & Sequencing (`ch01` & `pmu.md`)
- **Typical currents (25 °C):** Active @ 700 MHz = **90 mA**; Idle = **35 mA**; Deep Sleep = **12 mA**; Power-Down = **0.5 mA** (note: if external 0.85 V buck stays on during Power-Down as on Dabao, the chip holds the core in reset rather than cutting core voltage; for true ultra-low-power e-reader battery life, either keep `VDDAO` on its internal LDO with 1.0 µF bypass and gate the external 0.85 V buck, or switch the 0.85 V buck to ultra-low-Iq PFM mode!).
- **Power-up sequence:** `VDD33` and `VDDIO` may rise simultaneously, or `VDDIO` may rise after `VDD33` ($t_2 > 0$, no I/O activity before `VDDIO` is stable). Internal POR/PDR releases at `VDD33 > 1.6 V` (PMU `POR ready` > 1.3 V); typical `VDD33` ramp time `1000 µs`.
- **Mandatory per-ball decoupling:** `V3.3IN` ≥ 2.2 µF; `V3.3RR` ≥ 1.0 µF; `VDD85` 0.1 µF + 1.0 µF + 2.2 µF; `VDD2.5` 2.2 µF; `VDDAO` 1.0 µF if standalone.

---

## 1.5 Clocking: 48 MHz Crystal, Load Caps & Optional 32.768 kHz RTC Crystal

### 48.000 MHz Main Crystal (`Y2`)
- **Crystal:** `Y2` = `48.000 MHz`, `3225` 4-pin SMD (`3.2 × 2.5 mm`, LCSC `C2892060`).
  - Pin 1 (`X1`) → `XI_48M` → `U1.H1 (X48MI)`
  - Pin 3 (`X2`) → `XO_48M` → `U1.H2 (X48MO)`
  - Pins 2 & 4 (`CASE2`, `CASE4`) → `GND`
- **Load Capacitors:** `C1` (`XI_48M` to `GND`) and `C10` (`XO_48M` to `GND`) = **`33 pF C0G/NP0`**, 0201 (LCSC `C56903`).
  - Schematic ECO note: **`"ECO: 33pF NP0 caps"`** — keep `33 pF` C0G/NP0 if reusing `C2892060` (or match $C_L$ of your chosen 48 MHz crystal).
- **Parallel Feedback Resistor:** `R3` = **`4.7 MΩ`**, 0402 (LCSC `C474132`), wired directly across `XI_48M` and `XO_48M`.

### 32.768 kHz RTC Crystal (Optional — Recommended for Custom E-Reader PCB)
- On **Dabao v3c**, `U1.B3 (X32KIN)` and `U1.B4 (X32KOUT)` are `[NC]`, forcing fallback to the uncalibrated ~24 kHz internal RC oscillator (`AO_CLK32K_SEL[0] = 0`).
- On a **custom e-reader PCB**, populating a 32.768 kHz crystal + matched C0G load caps on `B3`/`B4` lets firmware set `AO_CLK32K_SEL[0] = 1` and `AO_CLK1HZ_FD = 0x3FFF` (`16383`, giving $32768 / (2 \times 16384) = 1.0000\text{ Hz}$ exact!), enabling accurate wall-clock timekeeping and deep-sleep alarm wakeup without needing an external BM8563 RTC chip.

---

## 1.6 Reset, Boot, RUN, ON, Test & USB 2.0 HS + EMS4000RSW SE0 Switch

### Reset (`RUN` / `RST_N`)
- Connected to **`U1.H5 (AORSTn)`** (Always-On full-chip active-low reset) and Dabao header pin 30 (`RUN`):
  - `R4` = `10 kΩ 1%` pull-up to `+3.3V`
  - `C13` = `0.1 µF 10 V X5R` to `GND` ($RC = 1.0\text{ ms}$ POR delay / debounce)
  - `SW1` (RESET tactile switch) to `GND` via **`R2` = `100 Ω`** current-limiting series resistor (prevents `C13` discharge surge from damaging switch contacts).
- **`U1.E5 (XRSTn)`** is left unconnected on Dabao v3c.

### Power Enable (`ON` / `3V3_EN`)
- Header pin 37 (`ON` / `3V3_EN`) connects to net `EN`, pulled up to `VSYS` via `R10` (`10 kΩ 1%`) and wired to both `U6.1 (EN)` and `U4.1 (EN)`. Pulling `ON` low disables both buck converters simultaneously.

### USB 2.0 HS + `EMS4000RSW` (`U5`) Hardware SE0 / Bootloader Switch
- **Receptacle:** `J1` = USB-C 16-pin USB 2.0 (`HRO TYPE-C-31-M-12`, LCSC `C165948`), `CC1` → `R5` (`5.1 kΩ 1%`) → `GND`, `CC2` → `R11` (`5.1 kΩ 1%`) → `GND`, `SBU1/2` `[NC]`, `SHIELD` → `GND`.
- **High-Speed USB DPDT Analog Switch:** `U5` = **`EMS4000RSW`** (symbol `WMS4000RSW`, QFN-10 `1.4 × 1.8 mm` 0.4 mm pitch, LCSC `C49186227`):
  - Pin 1 (`C0+`) = `USBCONN_P` (`J1.A6/B6 D+`, `TP1`)
  - Pin 2 (`C0-`) = `USBCONN_N` (`J1.A7/B7 D-`, `TP2`)
  - Pin 7 (`L1+`) = `USBC_P` → `U1.A2 (USB_D+)`
  - Pin 6 (`L1-`) = `USBC_N` → `U1.B1 (USB_D-)`
  - Pin 5 (`L0+`) = `GND`, Pin 4 (`L0-`) = `GND`
  - Pin 8 (`EN`) = `GND` (active-low enable, permanently ON)
  - Pin 9 (`VDD`) = `+3.3V` (decoupled by `C18` `0.1 µF`)
  - Pin 3 (`GND`) = `GND`
  - Pin 10 (`SEL`) = **`PC13`** (`U1.D1`, `U3.1`, and `SW2` push-button to `GND`)
- **Why `EMS4000RSW` is MANDATORY (not optional!):**
  1. **Silicon bug in Corigine UDC PHY:** Clearing `USBCMD.RUN_STOP` does **NOT** drop D+ on the wire (verified against Linux `xhci_hcd` / `DWC2.HPRT`). Software MUST assert SE0 for 100–200 ms via `PC13 = LOW` (`TUD_CORIGINE_SE0_ASSERT()`) to force host disconnect/re-enumeration between `boot1` and application firmware or after a UDC wedge!
  2. **Bootloader entry (`PROG` button `SW2`):** Holding `SW2` pulls `PC13` LOW, which simultaneously disconnects USB (`L0+/- = GND`) and signals `boot1` to enter the USB UF2/REPL bootloader (`"press to toggle bootloader mode (also disconnects USB)"`).

---

## 1.7 Complete Dabao v3c BOM & Schematic Notes

| Designators | Qty | Footprint | Value / Part | LCSC Part # | Circuit Function |
| :--- | :---: | :--- | :--- | :--- | :--- |
| `U1` | 1 | `WLCSP-71_9x8_4.062x3.762mm` | `baochip1x` | — | Baochip-1x RISC-V SoC (0.40 mm pitch, 0.23 mm pads) |
| `U4, U6` | 2 | `SOT-23-5` | `MT3406` | `C22462728` | Synchronous bucks: `U6` = 3.318 V, `U4` = 0.8592 V |
| `U5` | 1 | `QFN-10_1.4x1.8_Pitch0.4mm` | `EMS4000RSW` | `C49186227` | USB 2.0 HS DPDT switch (SE0 disconnect on `PC13` LOW) |
| `Y2` | 1 | `Crystal_SMD_3225-4Pin` | `48.000MHz` | `C2892060` | Main 48 MHz crystal |
| `D1` | 1 | `D_SOD-323` | `1N5819WS` | `C191023` | `VBUS` → `VSYS` OR-ing Schottky diode |
| `J1` | 1 | `HRO_TYPE-C-31-M-12` | `USB2.0_16P` | `C165948` | USB-C receptacle |
| `L1, L2` | 2 | `0805` | `2.2uH MGFL2012F2R2MT-LF` | `C281115` | Buck inductors for `U6` (+3.3 V) and `U4` (+0.859 V) |
| `C1, C10` | 2 | `0201` | `33pF C0G` | `C56903` | 48 MHz crystal load caps (ECO: 33 pF NP0) |
| `C11, C2` | 2 | `0201` | `1.0uF, 10V, X5R` | `C76935` | Decoupling: `C2` (`+3.3V`/`V3.3RR`), `C11` (`+0.9V`) |
| `C12, C14, C16, C17` | 4 | `0603` | `10uF, 25V, X5R` | `C96446` | Buck input/output bulk caps (`C12/14` U6, `C17/16` U4) |
| `C13, C18, C4, C7, C8` | 5 | `0201` | `0.1uF, 10V, X5R` | `C76934` | `C13` (`RST_N`), `C18` (`U5`), `C4/C7` (`+3.3V`), `C8` (`+0.9V`) |
| `C15, C5, C9` | 3 | `0201` | `2.2uF, 6.3V, X5R` | `C76933` | `C5` (`VDD2.5` LDO), `C9` (`+3.3V`), `C15` (`+0.9V`) |
| `R1, R10, R4` | 3 | `0201` | `10k, 1%` | `C106225` | `R1` (VBUS bleed), `R10` (`EN` pull-up), `R4` (`RST_N` pull-up) |
| `R11, R5` | 2 | `0402` | `5.1k, 1%` | `C25905` | USB-C `CC1`/`CC2` UFP Rd pull-downs |
| `R2` | 1 | `0402` | `100 ohm` | `C106232` | Series current limit on `SW1` (`RST_N`) |
| `R3` | 1 | `0402` | `4.7M` | `C474132` | Parallel bias resistor across `Y2` (`XI_48M`/`XO_48M`) |
| `R6, R8` | 2 | `0201` | `100k, 1%` | `C106224` | Bottom feedback resistors (`U6` & `U4`) |
| `R7` | 1 | `0201` | `453k, 1%` | `C423509` | Top feedback resistor (`U6` → `3.318 V`) |
| `R9` | 1 | `0201` | `43.2k, 1%` | `C158519` | Top feedback resistor (`U4` → `0.8592 V`) |
| `SW1, SW2` | 2 | `XKB_TS-1187A` | `SW_Push` | `C528026` | `SW1` = RESET (`RST_N`), `SW2` = PROG/SE0 (`PC13`) |

---

# Part 2: Dabao SDK Memory Map, Peripheral APIs, Register Layouts & Errata

## 2.1 Complete SoC Memory Map, Linker Layout & Board-Killing Tamper Regions

### AXI4 Crossbar Apertures (`AddrMap.lean` + `addressmap.h` + `bao1x.ld`)
- **`M0` (`0x4000_0000 – 0x5FFF_FFFF`, PMA = IO):** External Daric AHB/APB peripherals, IFRAM0/IFRAM1, UDMA, PWM, BIO, IOX, USB UDC, SCE, CGU/AON/RTC/WDT/RRC.
- **`M2` (`0x6000_0000 – 0x7FFF_FFFF`, PMA = Cacheable Memory):** RRAM (4 MiB), Main SRAM (2 MiB), XIP (`0x7000_0000`).
- **`M1` (`0xE000_0000 – 0xEFFF_FFFF`, PMA = IO):** LiteX/CramSoC CSR Bridge (`0xE000_0000 – 0xE003_FFFF`, 29 banks at `0x1000` stride: `D11CTIME`, `SUSRES`, `COREUSER`, `IRQARRAY0..19`, `MAILBOX`, `TICKTIMER`, `TIMER0`).

### Complete Peripheral & Memory Base Address Table

| Region / Peripheral | Base Address | Size / End | Notes / Access Rules |
| :--- | :--- | :--- | :--- |
| **RRC (ReRAM Controller)** | `0x4000_0000` | 64 KiB | **FORBIDDEN / TAMPER TRAP! Even a read bricks the chip!** |
| **SCE (Secure Crypto Engine)** | `0x4002_0000` | 64 KiB | `CTRL` `0x4002_8000`, `SDMA` `0x4002_9000`, `HASH` `0x4002_B000`, `PKE` `0x4002_C000`, `AES` `0x4002_D000`, `TRNG` `0x4002_E000`, `ALU` `0x4002_F000` |
| **CGU / RCU (Clock & Reset)** | `0x4004_0000` | 4 KiB | `CGU` `+0x00..0x3C`, `RCU` `0x4004_0080` (`audit_addresses.py` restricted; SDK-only) |
| **WDT (SoC Watchdog)** | `0x4004_1000` | 4 KiB | ARM CMSDK WDT; `WDT_LOCKCR` at `0x4004_1C00` (`0x1ACCE551` unlock) |
| **ATIMER (SoC)** | `0x4004_3000` | `0x28` B | 2× 32-bit up-counters (cascadable to 64-bit); safe to access |
| **EVC (Event Controller)** | `0x4004_4000` | 4 KiB | **FORBIDDEN** (maps events to irreversible RRAM one-way counters!) |
| **AON / PMU** | `0x4006_0000` | 4 KiB | `CLK32K_SEL`, `CLK1HZ_FD`, `WKUPMASK`, `PMU_CR/CRLP/CRPD`, `PMU_PDAR` |
| **RTC (Always-On)** | `0x4006_1000` | 4 KiB | PL031-style 32-bit 1 Hz counter + match alarm |
| **ATIMER_AO (Always-On)** | `0x4006_3000` | `0x28` B | Always-on twin of ATimer |
| **KPC (Keypad Controller)** | `0x4006_4000` | 4 KiB | 4×4 matrix on `PF2..PF9` |
| **AOBUREG (AO Backup Regs)** | `0x4006_5000` | 32 B | Preserved across Power-Down wake via PF0/PF1/RTC (cleared on `AORSTn`) |
| **IFRAM0 (DMA SRAM Bank 0)** | `0x5000_0000` | **128 KiB** | `.dma_buffers` lives here (`0x5000_0000..0x5001_EFFF`); **top 4 KiB `0x5001_F000` reserved for `boot1` UART TX!** |
| **IFRAM1 (DMA SRAM Bank 1)** | `0x5002_0000` | **128 KiB** | UDMA & USB UDC DMA-accessible SRAM (`0x5002_0000..0x5003_FFFF`) |
| **UDMA_CTRL** | `0x5010_0000` | 4 KiB | `+0x000` = `UDMA_CTRL_CG` peripheral clock gate bitmask |
| **UDMA_UART0..3** | `0x5010_1000` + `i*0x1000` | 4 × 4 KiB | `UART0`=`0x5010_1000`, `UART1`=`2000`, `UART2`=`3000`, `UART3`=`4000` |
| **UDMA_SPIM0..3** | `0x5010_5000` + `i*0x1000` | 4 × 4 KiB | `SPIM0`=`0x5010_5000`, `SPIM1`=`6000`, `SPIM2`=`7000`, `SPIM3`=`8000` |
| **UDMA_I2C0..3** | `0x5010_9000` + `i*0x1000` | 4 × 4 KiB | `I2C0`=`0x5010_9000`, `I2C1`=`A000`, `I2C2`=`B000`, `I2C3`=`C000` |
| **UDMA_SDIO** | `0x5010_D000` | 4 KiB | **BROKEN in silicon (3 RTL bugs — do NOT use)** |
| **UDMA_ADC** | `0x5011_4000` | 4 KiB | 10-bit SAR ADC + temp sensor (`RX` DMA channel + `CR_CFG` at `+0x10`) |
| **PWM (Slices 0–3)** | `0x5012_0000` | 4 KiB | Slice stride `0x40`; `EVENT_CFG` `+0x100`, `CG` `+0x104`, `PREFD0..3` `+0x140..0x14C` |
| **BIO_BDMA (SFR Bank)** | `0x5012_4000` | 4 KiB | `apbper[4]`: Core control, TXF/RXF, Events, QDIV, IO inv, IRQ, Filters |
| **BIO_IMEM0..3** | `0x5012_5000` + `c*0x1000` | 4 × 4 KiB | `apbper[5..8]`: 4 KiB private SRAM (`1024 × 32`) per PicoRV32 BIO core |
| **BIO_FIFO0..3 Aliases** | `0x5012_9000` + `f*0x1000` | 4 × 4 KiB | `apbper[9..12]`: Per-process page-aliased FIFO windows |
| **IOX (I/O Crossbar & GPIO)** | `0x5012_F000` | 4 KiB | `AFSEL`, `INTCR0..7`, `INTFR`, `GPIOOUT/OE/PU/IN`, `BIOSEL`, `SCHM`, `DRVSEL` |
| **USB UDC (Corigine HS)** | `0x5020_2000` | 12 KiB | PHY regs `+0x000..0x3FF`, Device regs `0x5020_2400`, UICR `0x5020_2500` |
| **AORAM (Always-On SRAM)** | `0x5030_0000` | 16 KiB | Preserved in Power-Down (**Erratum: avoid words `0x5030_0000` & `0x5030_2000`!**) |
| **RRAM: `boot0`** | `0x6000_0000` | 128 KiB | Immutable, write-locked (**FORBIDDEN**) |
| **RRAM: `boot1`** | `0x6002_0000` | 256 KiB | Signed bootloader (**FORBIDDEN**) |
| **RRAM: Program Image** | `0x6006_0000` | 1 MiB | `0x6006_0000..0x6006_02FF` signature block; `.text.entry` at `0x6006_0300`, `_start` at `0x6006_0400` |
| **RRAM: Runtime Storage** | `0x6016_0000` | ~2.48 MiB | `0x6016_0000..0x603D_9FFF`: Writable via `rram_write()` (32-byte staging commits, IRQs disabled!) |
| **RRAM: Security & Counters** | `0x603D_A000` | 152 KiB | **FORBIDDEN** (`0x603D_B000` one-way counters, key slots, ACLs; **only** `0x603E_0000..0x603E_003F` public SERIAL/UUID readable) |
| **Main SRAM** | `0x6100_0000` | **2 MiB** | `.data`, `.bss`, `_sevs_crash` (`0x100`), main stack (`8 KiB`), trap stack (`2 KiB`). **NOT accessible by UDMA or USB UDC DMA!** |
| **XIP Window** | `0x7000_0000` | 256 MiB | External QSPI XIP aperture (QFC unbonded on WLCSP-71) |
| **D11CTIME** | `0xE000_0000` | 4 KiB | CSR bank 0: Always-on heartbeat timer (`+0x00 CONTROL`, `+0x04 HEARTBEAT`) |
| **IRQARRAY0..19** | `0xE000_4000`–`0xE001_7000` | 20 × 4 KiB | **Non-contiguous mapping! See §2.3 table!** (`+0x10 EV_PENDING`, `+0x14 EV_ENABLE`) |
| **TICKTIMER** | `0xE001_B000` | 4 KiB | CSR bank 27: 64-bit free-running ms counter + msleep comparator (IRQ 20) |
| **TIMER0 (CramSoC Timer)** | `0xE001_C000` | 4 KiB | CSR bank 28: 32-bit countdown/reload timer clocked at `ACLK` 350 MHz (IRQ 30) |

> **BOARD-BRICKING WARNING (`bao_forbidden.h` / `audit_addresses.py`):**
> Reading the RRAM Controller config registers at `0x4000_0000..0x4000_0FFF`, touching one-way counters at `0x603D_B000`, or writing `0x6000_0000..0x6005_FFFF` or `0x603D_A000..0x603F_FFFF` trips an irreversible hardware tamper counter in RRAM. `boot1` permanently refuses to boot afterwards — **unrecoverable**. Always run `tools/audit_addresses.py` or build with `BAO_MMU=1` (Sv32 supervisor sandbox unmapping `0x4000_0000..0x4007_FFFF`, `boot0/1`, and security RRAM; note `BAO_MMU` does not currently compile TinyUSB).

---

## 2.2 Clock Tree & Timing Constants

| Clock | Frequency | Source / Divider | Used By |
| :--- | :--- | :--- | :--- |
| **XOSC** | `48.000 MHz` | External crystal `Y2` (`X48MI`/`X48MO`) | PLL reference |
| **FCLK** | `700 MHz` | PLL (`0x0700_01FF` fast mode in `CGU_FD_FCLK` + `CGU_SET = 0x32`) | BIO cores (after `bio_init(700000000)`; `boot1` boots BIO at 350 MHz!) |
| **ACLK** | `350 MHz` | `FCLK / 2` | `VexRiscv` CPU core, `Timer0`, AXI crossbar |
| **PCLK** | `43.75 MHz` | `ACLK / 8` | APB peripherals, `PWM` (`CLKSEL=0`), `WDT`, `ATimer` |
| **perclk** | **`99 MHz`** (~99.8 MHz) | PLL integer-only divider (fractional divider broken!) | All `UDMA` peripherals (`UART`, `SPI/QSPI`, `I2C`, `ADC`). Detected at runtime from `boot1`'s `UART2` divider (`SETUP >> 16` × 1 MHz). |
| **clk32k** | ~24 kHz (Dabao RC) or `32.768 kHz` (ext XTAL) | `AO_CLK32K_SEL[0]` (`0` = internal RC, `1` = ext XTAL) | `RTC`, `KPC`, `ATimer` (`32K` mode), `PMU` power-down FSM |

---

## 2.3 Interrupt Controller (`VexRiscv` MIM/MIP + 20 IRQ Arrays + Timer0/TickTimer)

Baochip-1x uses VexRiscv's custom 32-bit external interrupt controller (NOT a standard PLIC):
- **VexRiscv CSRs** (Machine mode / Supervisor `BAO_MMU` mode):
  - Interrupt Mask (`MIM` / `SIM`): CSR **`0xBC0`** (M-mode) / **`0x9C0`** (S-mode) — atomic updates via `csrrs`/`csrrc`!
  - Interrupt Pending (`MIP_VEX` / `SIP_VEX`): CSR **`0xFC0`** (M-mode) / **`0xDC0`** (S-mode)
  - Global enable: `mstatus.MIE` (bit 3) + `mie.MEIE` (bit 11); all external interrupts arrive as `mcause = 0x8000_000B` (S-mode: `0x8000_0009`).
- **Wired CPU IRQ bits (`cpuIrqPinMask = 0x40FF_FFFF`):** bits `0..19` = `IRQARRAY0..19`; bit `20` = `TickTimer`; bit `21` = `SusRes`; bit `22` = `Mailbox`; bit `23` = `MbClient`; bit `30` = `Timer0`.
- **Each IRQ Array (`0..19`)** aggregates 16 event lines (`+0x10 EV_PENDING` W1C, `+0x14 EV_ENABLE` R/W).

### Exact Non-Contiguous `IRQARRAY0..19` Base Address Map (`irq.c` & `AddrMap.lean`)

| IRQ Bit | Macro (`irq.h`) | Base Address | CSR Bank | Aggregated Peripheral Sources |
| :---: | :--- | :--- | :---: | :--- |
| **0** | `IRQ_ARRAY0` | `0xE000_4000` | 4 | MDMA, BIO |
| **1** | `IRQ_ARRAY1` | `0xE000_5000` | 5 | **USB UDC** (`bit 0 = USBC`, `bit 1 = SW`) |
| **2** | `IRQ_ARRAY2` | `0xE001_0000` | 16 | QFC, MDMA, Mailbox, AO wakeup |
| **3** | `IRQ_ARRAY3` | `0xE001_1000` | 17 | Crypto (TRNG, AES, PKE, Hash) |
| **4** | `IRQ_ARRAY4` | `0xE001_2000` | 18 | Crypto dupes |
| **5** | `IRQ_UART` | `0xE001_3000` | 19 | **UART0..3** (`4*i + {0:RX, 1:TX, 2:RX_CHAR, 3:ERR}`) |
| **6** | `IRQ_SPI` | `0xE001_4000` | 20 | **SPIM0..3** (`4*i + {0:RX, 1:TX, 2:CMD, 3:EOT}`) |
| **7** | `IRQ_I2C` | `0xE001_5000` | 21 | **I2C0..3** (`4*i + {0:RX, 1:TX, 2:CMD, 3:EOT}`) |
| **8** | `IRQ_ARRAY8` | `0xE001_6000` | 22 | SDIO, I2S, Camera, ADC, Filter |
| **9** | `IRQ_ARRAY9` | `0xE001_7000` | 23 | SCIF, SPI slave, PWM |
| **10** | `IRQ_ARRAY10` | `0xE000_6000` | 6 | **IOX (GPIO INTCR0..7, NVIC 144)**, USB, SDDC, BIO |
| **11** | `IRQ_ARRAY11` | `0xE000_7000` | 7 | I2S dupes |
| **12** | `IRQ_I2C_ERR` | `0xE000_8000` | 8 | **I2C NACK (`bits [11:8]`) & Bus-Busy-Rise/ERR (`bits [15:12]`)** |
| **13** | `IRQ_ARRAY13` | `0xE000_9000` | 9 | Bus errors, SCE errors, security |
| **14** | `IRQ_ARRAY14` | `0xE000_A000` | 10 | UART2/3 dupes, TRNG done dupe |
| **15** | `IRQ_ARRAY15` | `0xE000_B000` | 11 | Security sensor |
| **16** | `IRQ_ARRAY16` | `0xE000_C000` | 12 | Camera, I2S, SPIM1/2, I2C0 dupes |
| **17** | `IRQ_ARRAY17` | `0xE000_D000` | 13 | I2C1, BIO, QFC, ADC, IOX dupes |
| **18** | `IRQ_ARRAY18` | `0xE000_E000` | 14 | BIO, I2C2, I2C NACK/err dupes |
| **19** | `IRQ_ARRAY19` | `0xE000_F000` | 15 | Mailbox, BIO, SDIO dupes |
| **20** | `IRQ_TICKTIMER` | `0xE001_B000` | 27 | TickTimer (dedicated, `+0x18 EV_PENDING`) |
| **30** | `IRQ_TIMER0` | `0xE001_C000` | 28 | Timer0 (dedicated, `+0x18 EV_PENDING`) |

- **`hardware/irq.h` API:**
  - `void irq_init(void);`
  - `void irq_set_handler(uint32_t irq_no, irq_handler_t handler);` (`typedef void (*irq_handler_t)(uint32_t pending);`)
  - `void irq_enable(uint32_t irq_no);` / `void irq_enable_events(uint32_t irq_no, uint32_t event_mask);`
  - `void irq_disable(uint32_t irq_no);`

---

## 2.4 Peripheral Register Layouts & Dabao SDK C APIs

### A. GPIO & IOX (`0x5012_F000`, `hardware/gpio.h`, `hardware/regs/iox.h`)
- **Register Layout (offset from `0x5012_F000`):**
  - `0x000..0x02C`: `CRAFSEL0..11` (`2` bits/pin, `8` pins/reg, `port*2 + (pin >> 3)`; `00=GPIO, 01=AF1, 10=AF2, 11=AF3`)
  - `0x100..0x11C`: `INTCR0..7` (`[6:0]=intsel` 0..81, `[8:7]=intmode` `00=rise/01=fall/10=hi/11=lo`, `[9]=inten`, `[10]=wkupe`)
  - `0x120`: `INTFR` (W1C — **REVERSED BIT ORDER**: `bit 0 = IT7`, `bit 1 = IT6`, ..., `bit 7 = IT0`!)
  - `0x130..0x144`: `GPIOOUT_PA..PF` (`+0x130 + 4*port`, 16-bit)
  - `0x148..0x15C`: `GPIOOE_PA..PF` (`+0x148 + 4*port`, 1 = output)
  - `0x160..0x174`: `GPIOPU_PA..PF` (`+0x160 + 4*port`, **reset = `0xFFFF`, pull-up ONLY**)
  - `0x178..0x18C`: `GPIOIN_PA..PF` (`+0x178 + 4*port`, read-only)
  - `0x200`: `BIOSEL` / `PIOSEL` (32-bit: `bit N = 1` hands `BIO[N]` = `{PC[15:0], PB[15:0]}` to BIO)
  - `0x230..0x244`: `SCHMITT_PA..PF`; `0x248..0x25C`: `RATCLR_PA..PF`; `0x260..0x274`: `DRVSEL_PA..PF` (`2` bits/pin: `00=2mA, 10=4mA, 01=8mA, 11=12mA` per official docs; note `gpio.h` enum orders `0/1/2/3` — verify drive bit encoding when configuring `4mA`/`8mA`!)
- **C API (`hardware/gpio.h`):**
  `gpio_init(port, pin)`, `gpio_set_function(port, pin, fn)`, `gpio_set_dir(port, pin, out)`, `gpio_put(port, pin, val)`, `gpio_get(port, pin)`, `gpio_toggle(port, pin)`, `gpio_pull_up(port, pin)`, `gpio_disable_pulls(port, pin)`, `gpio_get_pull(port, pin)`, `gpio_set_schmitt(port, pin, en)`, `gpio_put_all(port, val)`, `gpio_get_all(port)`, `gpio_set_dir_masked(port, mask)`, `gpio_get_dir(port, pin)`. *(Note: `dabao-sdk` does not yet wrap `INTCR0..7`/`INTFR` in `gpio.h`; program `IOX_BASE + 0x100..0x120` directly + `IRQ_ARRAY10`!)*

### B. UDMA Common Engine (`hardware/regs/udma.h`)
- **Clock gate:** `REG32(0x5010_0000)` (`UDMA_CTRL_CG`): bits `0..3`=`UART0..3`, `4..7`=`SPIM0..3`, `8..11`=`I2C0..3`, `12`=`SDIO`, `19`=`ADC`.
- **Per-channel DMA registers:**
  - RX: `+0x00 RX_SADDR`, `+0x04 RX_SIZE`, `+0x08 RX_CFG`
  - TX: `+0x10 TX_SADDR`, `+0x14 TX_SIZE`, `+0x18 TX_CFG`
  - CMD (SPI/I2C): `+0x20 CMD_SADDR`, `+0x24 CMD_SIZE`, `+0x28 CMD_CFG`
- **`CFG` bits:** `bit 0 = CONTINUOUS`, `bits [2:1] = SIZE` (`00=8b, 01=16b, 10=32b`), `bit 4 = EN`, `bit 5 = PENDING`, `bit 6 = CLR`.
- **DMA memory rule:** All `SADDR` pointers MUST point into **IFRAM0/IFRAM1** (`.dma_buffers`, `0x5000_0000..0x5003_FFFF`). Issue `fence` before arming `CFG_EN` and after DMA completion before reading RX buffers!

### C. UDMA SPI & QSPI (`0x5010_5000..8000`, `hardware/spi.h`, `hardware/qspi.h`)
- **Clock formula:** $f_{\text{SCLK}} = \text{perclk} / (2 \cdot \text{clkdiv})$ (or `perclk` if `clkdiv = 0`). **Hardware timing spec limits SPI clock to $\le 25\text{ MHz}$ ($T_{\text{clk}} \ge 40\text{ ns}$)** → use `clkdiv >= 2` at `99 MHz` (`24.75 MHz` max)!
- **32-bit UDMA SPI Command Words (written to IFRAM `CMD` buffer, `UDMA_CFG_EN | UDMA_CFG_SIZE_32`):**
  - `CFG` (`0x0`): `(0 << 28) | (cpol << 9) | (cpha << 8) | (clkdiv & 0xFF)`
  - `SOT` (`0x1`): `(1 << 28) | (cs & 0x3)` — asserts CS
  - `SEND_CMD` (`0x2`): `(2 << 28) | (quad << 27) | (((nbits-1)&0x1F) << 16) | (val & 0xFFFF)`
  - `DUMMY` (`0x4`): `(4 << 28) | (((cycles-1)&0x1F) << 16)` (1–31 cycles)
  - `TX_DATA` (`0x6`): `(6 << 28) | (quad << 27) | (lsbfirst << 26) | ((bitsword-1) << 16) | ((words-1) & 0xFFFF)`
  - `RX_DATA` (`0x7`): `(7 << 28) | (quad << 27) | (lsbfirst << 26) | ((bitsword-1) << 16) | ((words-1) & 0xFFFF)`
  - `RPT` (`0x8`): `(8 << 28) | (count & 0xFFFF)`; `RPT_END` (`0xA`): `(0xA << 28)`
  - `EOT` (`0x9`): `(9 << 28) | (cs_keep << 1) | evt` — **ALWAYS keep `evt = 0` (`SPI_EOT_EVT = 0`) to avoid tripping RRC one-way counters via `evc.sv`!**
  - `FULL_DUPLEX` (`0xC` — **NOT `0x8`!**): `(0xC << 28) | (lsbfirst << 26) | ((bitsword-1) << 16) | ((words-1) & 0xFFFF)`
- **C APIs:**
  - `spi.h`: `spi_init(inst)`, `spi_set_mode(inst, cpol, cpha)`, `spi_write_blocking(inst, data, len, clkdiv)`, `spi_write_read_blocking(inst, tx, rx, len, clkdiv)`, `spi_write_read_async(inst, tx, len, clkdiv)`, `spi_async_done(inst)`, `spi_async_wait(inst)`, `spi_async_read(inst, rx, len)`. *(Note: stock `spi.c` shares a single 256-byte IFRAM staging buffer across all 4 instances and hardcodes pin mux only for `inst == 2`; for an e-reader EPD streaming 48–100 KB frames, write a dedicated zero-copy/large-IFRAM UDMA SPI driver or use up to 64 KB chunks!)*
  - `qspi.h`: `qspi_init(inst, clkdiv)`, `qspi_select(inst, cs)`, `qspi_deselect(inst)`, `qspi_send_cmd(inst, cmd)`, `qspi_send_cmd_quad(inst, cmd)`, `qspi_dummy(inst, cycles)`, `qspi_write_blocking(inst, data, len, quad)`, `qspi_read_blocking(inst, data, len, quad)`, `qspi_exec_cmds(inst, cmds, ncmds)`, `qspi_busy/wait/timed_out/clear_timeout`.

### D. UDMA I2C (`0x5010_9000..C000`, `hardware/i2c.h`)
- **Extra registers:** `+0x30 I2C_STATUS` (`bit 0 = BUSY`), `+0x34 I2C_SETUP` (`bit 0 = soft reset`).
- **Clock divider:** `div = (perclk / (5 * speed_hz)) - 1` (e.g., at 99 MHz, 400 kHz → `div = 48`).
- **Command opcodes (`[31:28]`):** `CFG` (`0xE`, `div[15:0]`), `START` (`0x0`), `STOP` (`0x2`), `RD_ACK` (`0x4`), `RD_NACK` (`0x6`), `WRB` (`0x7`, inline byte `[7:0]`), `WR` (`0x8`, from TX DMA), `EOT` (`0x9`), `REPEAT` (`0xC`, `n[15:0]`).
- **Completion & NACK rules (`i2c.c`):**
  - Enable `IRQ_ARRAY12` (`0xE000_8000 + 0x14`) bits `0xF00` (latch NACK `[11:8]` + BUSY_RISE `[15:12]` without enabling CPU IRQ in `MIM`).
  - **Wait for bus done:** DMA idle is insufficient (2+4-entry CDC FIFOs); must wait until `(IRQ12_EV_PENDING & (1 << (12+inst))) != 0` AND `(I2C_STATUS & 1) == 0`!
  - **NACK detection:** Check `IRQ12_EV_PENDING & (1 << (8+inst))` (a NACK does NOT stall DMA and leaves RX buffer filled with `0xFF`).
- **C API (`I2C_MAX_XFER = 4096`):** `i2c_init(inst, speed_hz)`, `i2c_write_blocking`, `i2c_read_blocking`, `i2c_write_read_blocking`, `i2c_write_read_async`, `i2c_async_done/wait/read/status`.

### E. PWM (`0x5012_0000`, `hardware/pwm.h`, `hardware/regs/pwm.h`)
- **Register layout:** 4 slices (`s = 0..3`) at stride `0x40`: `+0x00 CMD` (`START=1, STOP=2, UPDATE=4, RESET=8, ARM=16`), `+0x04 CONFIG` (`CLKSEL` bit 11 `0=PCLK 43.75MHz / 1=FLL`, `UPDOWN` bit 12 `0=center / 1=sawtooth`, `PRESC[23:16]`), `+0x08 THRESHOLD` (`lo[15:0] | hi[31:16]`), `+0x0C..0x18 TH_CH0..3` (`mode[18:16] | cmp[15:0]`), `+0x2C COUNTER`. Shared: `+0x100 EVENT_CFG`, `+0x104 CG` (`1 << slice`), `+0x140..0x14C PREFD0..3`.
- **Full 0–100% glitch-free duty recipe (`pwm.c`):** Counter runs `0..(period-1)` inclusive; `0%` uses `PWM_TH_MODE_CLEAR | 0`, `100%` uses `PWM_TH_MODE_SET | 0`, interior `1..period-1` uses `PWM_TH_MODE_CLR_SET | (duty - 1)`, then write `CMD = PWM_CMD_UPDATE`. Slowest frequency @ 43.75 MHz = `43.75M / 256 / 65535 ≈ 2.61 Hz`.
- **C API:** `pwm_init_pin(port, pin)`, `pwm_init(slice, freq_hz)`, `pwm_set_duty(slice, ch, duty)`, `pwm_set_percent(slice, ch, pct)`, `pwm_stop(slice)`, `pwm_get_period(slice)`.

### F. BIO Coprocessor & BIO DMA (`0x5012_4000`, `hardware/bio.h`, `hardware/bio_dma.h`)
- **Architecture:** 4× `PicoRV32` (`RV32E+M(Zmmul)+C`) cores at up to **700 MHz**, each with 4 KiB private IMEM (`0x5012_5000 + c*0x1000`), sharing 4× 9-word FIFOs (`x16..x19`), 32 GPIO pins (`x21..x26`), 24 sticky + 8 FIFO-level events (`x27..x30`), 1-quantum barrier (`x20`), `{core_id[31:30], clk_count[29:0]}` (`x31`), and AXI/AHB BDMA master with 4 whitelist windows (`0xE0..0xFC`, **write-only due to silicon bug!**).
- **Key SFRs (`0x5012_4000`):**
  - `+0x00 CTRL` (`[3:0] EN`, `[7:4] RESTART`, `[11:8] CLKDIV_RESTART` — only `[3:0]` readable!)
  - `+0x04 CFGINFO` (`version=8`, `cores=4`, `ram=4096`)
  - `+0x08 CONFIG` (`[1:0] SNAP_OUT_WHICH`, `[2] SNAP_OUT_EN`, `[4:3] SNAP_IN_WHICH`, `[5] SNAP_IN_EN`, `[6] DISABLE_FILTER_PERI` *(unconnected!)*, `[7] DISABLE_FILTER_MEM` *(disables BOTH!)*, `[9:8] CLOCKING_MODE = 3` isochronous)
  - `+0x0C FLEVEL` (4×4-bit levels `0..9`); `+0x10..0x1C TXF0..3`; `+0x20..0x2C RXF0..3`
  - `+0x30 ELEVEL`, `+0x34 ETYPE`, `+0x38 EVENT_SET`, `+0x3C EVENT_CLR`, `+0x40 EVENT_STATUS`
  - `+0x44 EXTCLOCK`; `+0x48 FIFO_CLR`; `+0x50..0x5C QDIV0..3` (`div_int[31:16] | div_frac[15:8]`)
  - `+0x60 SYNC_BYPASS`, `+0x64 IO_OE_INV`, `+0x68 IO_O_INV`, `+0x6C IO_I_INV`
  - `+0x70..0x7C IRQMASK_0..3`, `+0x80 IRQ_EDGE`; `+0x84..0x9C DBG_*` (`DBG0..3` = `{trap[12], pc[11:0]}`)
  - `+0xA0 MEM_GUTTER`, `+0xA4 PERI_GUTTER`; `+0xB0..0xDC EVMAP0..5` / `EVSTAT0..5`
  - `+0xE0..0xFC FILTER_BASE_0..3` / `FILTER_BOUNDS_0..3` (4 KiB page units: `addr >> 12` and page count; **write-only!**)
- **C APIs:**
  - `bio.h`: `bio_init(fclk_hz)`, `bio_load_code/words`, `bio_set_divider`, `bio_set_target_freq`, `bio_set_extclk/clear_extclk`, `bio_start_cores`, `bio_stop_cores/all` (implements safe `ebreak` parking workaround for E15!), `bio_map_pin/unmap_pin/map_pins_mask`, `bio_fifo_push/pop/level/empty/full/drain`, `bio_event_set/clear/status`, `bio_allow_range(win, addr, len)`.
  - `bio_dma.h` (reserves **Core 3** + filter windows `0..2` for SRAM/IFRAM/user-RRAM): `bio_dma_init()`, `bio_dma_memcpy(dst, src, len)`, `bio_dma_start(dst, src, len)`, `bio_dma_busy()`, `bio_dma_wait()`. **Word-aligned `src`/`dst`, `len % 4 == 0`; flushes VexRiscv D-cache with custom `.word 0x500F` (`fence` + cache flush + 4× `nop`) before and after!**

### G. Power, RTC, Timers & ADC (`power.h`, `rtc.h`, `timer.h`, `adc.h`)
- **Power (`power.h`):** `bool power_down(uint32_t wake_sources);` (`POWER_WAKE_RTC = 1<<1`). Writes `PMU_WKUPMASK = ((0x3FF & ~wake) << 8)` (0 = unmasked, 1 = masked; bits `[17:16]` = `PF0`/`PF1`), `PMU_CRPD = 0x0C` (keeps POC+IOUT, disables VR25 & VR85A/D), `PMU_PDAR = 0x5A`. Wake triggers full reboot from `boot0` (preserving `AOBUREG`, `RTC`, `AORAM` unless woken by `AORSTn`).
- **RTC (`0x4006_1000`, `rtc.h`):** `rtc_init`, `rtc_start`, `rtc_stop`, `rtc_set_time`, `rtc_get_time`, `rtc_set_divider` (`AON_CLK1HZ_FD` 14-bit), `rtc_set_alarm`, `rtc_alarm_fired`, `rtc_clear_alarm`, `rtc_alarm_wake`.
- **Timers (`timer.h`):**
  - `TickTimer` (`0xE001_B000`, IRQ 20): 64-bit ms counter (`TIME1:TIME0`), `MSLEEP_TARGET1:0`, `CLOCKS_PER_TICK`.
  - `Timer0` (`0xE001_C000`, IRQ 30): 32-bit countdown @ `ACLK` 350 MHz (`timer0_start_periodic_ms`, `timer0_stop`, `timer0_get_value`).
  - `ATimer` (`0x4004_3000` / `0x4006_3000`): 2× 32-bit up-counters (PCLK or 32 kHz, 8-bit prescaler, 64-bit cascade).
- **ADC (`0x5011_4000`, `adc.h`):** 10-bit SAR (`VBG = 1.208 V`, input `0.3–1.0 V`, `adc_clk` `0.2–1.6 MHz` = `perclk / (2*(CLKFD+1))`), uses 1 UDMA RX channel in IFRAM. `adc_init()`, `adc_read_raw(ch 0..3)`, `adc_read_temp_raw()`, `adc_raw_to_mv(raw)`.

---

## 2.5 Corigine USB 2.0 HS UDC (`usb_cdc` / TinyUSB DCD): TRB Rings, Event Rings & Doorbells

The Baochip-1x integrates a **Corigine USB 2.0 High-Speed (480 Mbps) / Full-Speed Device Controller** (`UDC_BASE = 0x5020_2000`, 12 KiB) with an **xHCI-style ring-buffer DMA architecture** (`EP0` control + `EP1..EP4` bulk/interrupt/isoch → 5 EPs = **10 Physical Endpoint Indices**, `PEI = ep_num * 2 + dir`).

> **CRITICAL DIRECTION CONVENTION:** Corigine reverses USB terminology:
> - **USB IN** (device → host) = Corigine *outbound* / `UDC_DIR_IN = 0` (`PEI` even: `0, 2, 4, 6, 8`; EPCX type `1=Iso, 2=Bulk, 3=Intr`)
> - **USB OUT** (host → device) = Corigine *inbound* / `UDC_DIR_OUT = 1` (`PEI` odd: `1, 3, 5, 7, 9`; EPCX type `5=Iso, 6=Bulk, 7=Intr`)

### Register Map (`udc_regs.h`)
- **PHY Vendor Tuning Block (`0x5020_2000 + off`):** 18 mandatory undocumented magic writes (`0x0FC..0x110`, see `dcd_corigine_udc.c:330-349`) MUST be applied before Phase-1 `SOFT_RESET` or no `SETUP` packets ever arrive!
- **Device Register Block (`UDC_DEV_BASE = 0x5020_2400`):**
  - `+0x00 DEVCAP`, `+0x10 DEVCONFIG` (`MAX_SPEED[3:0]`: `1=FS, 3=HS`), `+0x14 EVENTCONFIG` (`CSC|PEC|PPC|PRC|PLC|CEC|SETUP`)
  - `+0x20 USBCMD` (`RUN_STOP=bit0, SOFT_RESET=bit1, INT_ENABLE=bit2, SYS_ERR_ENABLE=bit3, FORCE_TERM=bit11`)
  - `+0x24 USBSTS` (`CTL_HALTED=bit0, SYSTEM_ERR=bit2, EINT=bit3 W1C, CTL_IDLE=bit12`)
  - `+0x28/2C DCBAPLO/HI` (points to EPCX array in IFRAM)
  - `+0x30 PORTSC` (`CCS=0, PP=3, PR=4, PLS[8:5], SPEED[13:10] 1=FS/3=HS, W1C changes [23:17]`)
  - **`+0x40 DOORBELL`** (write-only, `bits [4:0] = PEI`! For EP0, ALWAYS ring `PEI = 0`!)
  - `+0x60 EPENABLE` (R: active mask; **W1-to-DISABLE**!), `+0x64 EPRUNNING` (RO)
  - `+0x70/74 CMDPARA0/1`, `+0x78 CMDCTRL` (`ACTIVE=bit0` self-clearing, `TYPE[7:4]`: `0=INIT_EP0, 1=UPDATE_EP0_MPS, 2=SET_ADDR, 4=CONFIG_EP, 5=SET_HALT, 6=CLEAR_HALT, 7=RESET_EP, 8=STOP_EP`, `STATUS[19:16]`)
- **Interrupter Block (`UDC_UICR_BASE = 0x5020_2500`):**
  - `+0x00 IMAN` (`IP=bit0 W1C, IE=bit1`), `+0x04 IMOD`, `+0x08 ERSTSZ` (`= 1`), `+0x10/14 ERSTBALO/HI`, `+0x18/1C ERDPLO/HI` (`DQ_PTR[31:4]` 16-B aligned | `EHB=bit3 W1C`).
- **IRQ Routing:** `IRQ_ARRAY1` (`0xE000_5000`), `bit 0 = USBC`.

### Data Structures (ALL MUST live in IFRAM `.dma_buffers`, 64-byte aligned, total `20 KiB` / 5 pages!)
1. **ERST (`0x100` B):** 16-byte entry `{seg_addr_lo, seg_addr_hi, seg_size=32, rsvd}` pointing to the Event Ring.
2. **Event Ring (`32 × 16 B = 512 B`):** Hardware writes 16-byte `udc_trb_t` (`dw0..dw3`) with cycle bit `ccs` (starts `1`, toggles on wrap). Types in `dw3[15:10]`: `32=EVENT_TRANSFER`, `33=EVENT_CMD_COMPLETION`, `34=EVENT_PORT_STATUS`, `40=SETUP_PKT` (carries 8-byte SETUP in `dw0:dw1` + 2-bit `setup_tag` in `dw3[22:21]`). Consumer updates `ERDPLO = dq | EHB`.
3. **Device Context / EPCX Array (`0x200` B):** 16-byte `udc_epcx_t` entries — **CRITICAL: indexed by `pei - 2`!** (`PEI 0/1` belong to EP0 via `INIT_EP0`). `dw0 = ep_num<<3`, `dw1 = (ep_type<<3) | (15<<8 /*MAX_BURST=15 REQUIRED!*/) | (mps<<16)`, `dw2 = ring_addr | DCS(1)`. Enable with `CMD_CONFIG_EP(1 << pei)` and **poll `EPENABLE & (1 << pei)`**.
4. **Transfer Rings (`EP0`: 16 TRBs = `256 B`; `EP1..4 IN/OUT`: 64 TRBs each = `10 KiB`):** Circular rings terminated by a `LINK` TRB (`type=6`, `TOGGLE_CYCLE=bit1`) pointing back to slot 0.
   - `DATA_STAGE` (`type=3`): set `CYCLE | ISP | IOC | dir | setup_tag` (EP0 data chunks).
   - `STATUS_STAGE` (`type=4`): set `CYCLE | IOC | dir | setup_tag | (SET_ADDR_BIT if SET_ADDRESS)`.
   - `XFER_NORMAL` (`type=1`, Bulk/Intr): `dw0 = ifram_stage_buf`, **`dw2 = len | (1 << 18)` (`TD_SIZE = 1` REQUIRED!)**, `dw3 = CYCLE | IOC | (1 << 10)` (**leave `ISP = 0` and `DIR = 0` on bulk!**), then ring `DOORBELL = pei`!
5. **Staging Buffers:** `EP0` (`256 B`) + `10 × 512 B` per-PEI app buffers (`5 KiB`) in IFRAM (copy between SRAM user buffers and IFRAM staging buffers on TX/RX).

### Mandatory Bring-Up & Recovery Sequence (`dcd_corigine_udc.c`)
1. Zero entire 20 KiB IFRAM working set; assert **hardware SE0** (`PC13 = LOW`) for **200 ms**, then release.
2. Clear `RUN_STOP | INT_ENABLE | FORCE_TERM`; poll `CTL_HALTED`.
3. **Phase 1:** Write all 18 PHY magic registers → `SOFT_RESET` → wait clear → dummy-read first 72 words (`288 B`) of `UDC_BASE`.
4. **Phase 2:** Second `SOFT_RESET` → program `DEVCONFIG = HS`, `EVENTCONFIG`, `DCBAP`, `ERST`, `ERSTSZ=1`, `ERSTBA`, `ERDP`, `IMAN = IE|IP`, `INIT_EP0`, `USBCMD = RUN_STOP | INT_ENABLE | SYS_ERR_ENABLE`.
5. **Initial EP0 primer:** Issue `CMD_SET_ADDR(0)` + enqueue `STATUS_STAGE(IN, set_addr=1)` + ring `DOORBELL(0)` (without this, multi-packet `GET_DESCRIPTOR` hits `PROTOCOL_STALL 192`!).
6. **Runtime quirks:**
   - Re-arm `EVENTCONFIG |= SETUP` after every `PORT_STATUS` event (auto-cleared by HW!).
   - On `PRC` / `cable_connect`, issue `CMD_UPDATE_EP0_MPS(64)` (do NOT re-issue `INIT_EP0` in IRQ!).
   - **IRQ-propagation wedge workaround:** Periodically call `dcd_corigine_poll_pending_events(0)` from main loop — if `USBSTS.EINT == 1` while `IMAN.IP == 0` / no IRQ fired, invoke `dcd_int_handler(0)` directly!
   - **Full PHY wedge recovery:** Call `dcd_corigine_reinit(0)` from task context (never ISR) if host enumeration wedges.

---

## 2.6 Master Catalog of Baochip-1x Silicon Errata & Hardware Quirks

| # | Subsystem | Silicon Erratum / Quirk | Verified Mitigation / Impact |
| :---: | :--- | :--- | :--- |
| **1** | **SDIO Host** | **3 RTL bugs** (response timeout, clock gating, output enable) | **Unusable.** Use **SPI mode** over `UDMA SPIM` (`SPIM1` or `SPIM2`) for microSD! |
| **2** | **PL230 MDMA** | **Not writable from bare metal** | Use **BIO DMA** (Core 3 at 700 MHz via `bio_dma.h`) with D-cache flush `.word 0x500F`. |
| **3** | **SPI Master** | Max clock **25 MHz** ($T_{\text{clk}} \ge 40\text{ ns}$); `perclk = 99 MHz` (PLL frac divider broken); full-duplex opcode is **`0xC`** (not `0x8` RPT); `EOT(evt=1)` can trip irreversible RRAM one-way counters via `evc.sv` | Use `clkdiv >= 2` (≤ 24.75 MHz); use `SPI_CMD_FULL_DUPLEX` (`0xC`); **always pass `evt = 0` to `SPI_CMD_EOT`**! |
| **4** | **GPIO / IOX** | Hard limit of **8 simultaneous interrupt lines** (`INTCR0..7` → NVIC 144 / `IRQ_ARRAY10`); `INTFR` bit order is reversed (`bit 0 = IT7 .. bit 7 = IT0`); **pull-up only** (all enabled at reset = `0xFFFF`, leaking `0.14 mA` into `PA4` ADC0) | Budget ≤ 8 GPIO IRQs; reverse bit check in `INTFR`; explicitly disable pull-ups on `PA4`–`PA7` ADC inputs (and `PC9` if shorted). |
| **5** | **DMA Memory** | UDMA and Corigine USB UDC **cannot access main SRAM (`0x6100_0000`)**; top 4 KiB of IFRAM0 (`0x5001_F000`) holds `boot1` console TX buffer | Place all UDMA & USB buffers in `.dma_buffers` (`IFRAM0` `0x5000_0000..0x5001_EFFF` or `IFRAM1` `0x5002_0000..0x5003_FFFF`). |
| **6** | **RRC / Tamper** | Reading `0x4000_0000..0x4000_0FFF`, touching `0x603D_A000..0x603F_FFFF` (except public slots `0x603E_0000..0x603E_003F`), or writing `boot0`/`boot1` (`< 0x6006_0000`) **permanently bricks the chip** | Guard via `bao_forbidden.h`, `tools/audit_addresses.py`, and disable IRQs (`critical_enter()`) during any `rram_write()`. |
| **7** | **USB UDC** | `RUN_STOP=0` doesn't drop D+ on wire; needs 18 PHY magic writes + double `SOFT_RESET` + initial `SET_ADDR(0)` + `MAX_BURST=15` + `TD_SIZE=1` + `ISP=0` on bulk OUT + `SETUP` re-arm; IRQ edge can wedge (`USBSTS.EINT=1, IMAN.IP=0`) | Include **`EMS4000RSW`** SE0 switch on `PC13`; follow `dcd_corigine_udc.c` bring-up verbatim; poll `dcd_corigine_poll_pending_events()`. |
| **8** | **UDMA I2C** | NACK does not stall DMA; CMD channel idle ≠ bus STOP (2+4-entry CDC FIFOs) | Enable `IRQ_ARRAY12` (`0xE000_8000`) bits `0xF00`; poll `BUSY_RISE` + `I2C_STATUS.BUSY == 0`, then inspect `NACK` bits `[11:8]`. |
| **9** | **RTC & AORAM** | Dabao lacks 32 kHz XTAL (internal RC ~24 kHz); `CLK1HZ_FD` is 14-bit (`0x3FFF` max, `FD=0` gives 0.7× rate); **`AORAM` words `0x5030_0000` and `0x5030_2000` can reset to 0 on power cycle** | Populate 32.768 kHz XTAL on custom PCB (`FD = 0x3FFF`); never store persistent sleep data at `0x5030_0000` or `0x5030_2000`. |
| **10** | **SCE / PKE** | Every PKE call clears SCE RAM including AES key | Re-call `aes_set_key()` after any PKE/ECDSA/Ed25519 call. |
| **11** | **BIO RTL (`E1`–`E16`)** | Phantom `rs1`/`rs2` on `LUI`/`AUIPC`/`JAL`/`FENCE`/compressed `C.SLLI/SRLI/SRAI shamt=20` (`E1`–`E4`); `MUL*` pops FIFO 4× (`E5`); `CATCH_MISALIGN=0` (`E6`); FIFO depth = **9**, `RESTART[k]` clears FIFO `k` (`E8`); contested FIFO write silently drops (`E9.1`); 5-way `priority_demux` drops concurrent `event_set`/`event_clr` even on **disjoint** bits (`E10`); `DISABLE_FILTER_PERI` unconnected (`DISABLE_FILTER_MEM` disables both!), filter regs write-only, page `0xFFFFF` unmatchable, filtered ops redirect to gutters (`E11`/`E12.1`); `irq[1..3]` edge-detect uses `irq_agg_q[0]` (`E12.2`); synchronous ICG-gated `picorv32` reset (`E15` — requires `ebreak` parking!) | Validate **every** BIO program with Lean 4 `checkBioWords = true` & `checkBioRefinableWords = true`, use `bio_park()` (`bio.c`), enforce single-writer FIFO/event discipline, and avoid `irq_edge` on `irq[1..3]`. |
| **12** | **VexRiscv (`AuditCaveats`)** | 4 confirmed silicon caveats: `NoAesMemStall`, `NoIoAtomics`, `TlbSingleHitDiscipline` (`SFENCE.VMA` before overlapping remaps), `SiliconCsrSemantics` (`MPRV`/`SUM`, RO-CSR no-trap, PTE A/D ignored, 1-bit addressless LR/SC not cleared on trap, `b_resp` errors unobservable) | Discharged statically for bare-metal/driver code (no AMO on IO, no AES-in-MEM stalls, standard `SFENCE.VMA`). |

---

# Part 3: Lean 4 Formal Verification Stack (`Quartz/Bao1x`)

> **Location (READ-ONLY):** `/usr/local/google/home/andreser/kraken/leanqbe/main/LeanQbe/T/Examples/Quartz/Bao1x/`
> **Axiom Hygiene:** Every Tier-0 headline theorem in this stack is kernel-checked strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero `bv_decide`, zero custom axioms, zero `unsafe`).

## 3.1 Architecture, Flip-Flop Census & Axiom Hygiene (`<= std3`)

The verification stack covers **both** taped-out Baochip-1x compute fabrics totaling **`23,397` physical flip-flops** across two gate-level silicon Equivalence Checking (CEC) pipelines:

| Subsystem | Quartz Top Module | Physical FFs | Clock Domains | Cut Macros | Top-Level Verified Certificates |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **Main SoC (`cram_axi` + `VexRiscvAxi4`)** | `qBaochip1xSiliconWrap` (`Baochip1x.lean`) | **`11,548`** (`10,300` func + `1,248` `aclk↓` ATPG) | **5:** `aclk↑` (8853), `aon↑` (1362), `aclk↓` (1248), `tck↑` (84), `tck↓` (1) | **18** SRAMs (`16` cache + `2` mailbox, `ChipRams18`) | `Baochip1xSiliconCorrectness`, `Bao1xEndToEnd` (9 thms), `SiliconDatasheetTheorems` (11 thms), `LiveWholeChip.Live.baochip1x_silicon_verified` |
| **BIO Coprocessor (`bio_bdma`, 4× `PicoRV32`)** | `qBioBdma` / `BioBdmaClosedLoop` (`BioBdma.lean`) | **`11,849`** | **4:** `aclk↑` (8900), `aclk↓` (128), `pclk↑` (2491), `hclk↑` (330) | **4** `bioram1kx32` (closed in `BioBdmaClosedLoop`) + **1** `peri_axi2ahb` | `BioMachine` (`BioIsa.*`), `CoreRefinesBioMachine`, `Programs.ProgramSummary` (4 L5 firmware suites), `FiveCoreSummary` (`23,397`-FF dual-silicon transfer!) |

---

## 3.2 SoC Address & Interrupt Map (`Arch.Soc.AddrMap`)

- **File:** `LeanQbe/T/Examples/Quartz/Bao1x/Arch/Soc/AddrMap.lean`
- **Namespace:** `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap`
- **Key Definitions:**
  - AXI4 crossbar apertures (`1 → 3`):
    - `axiM0Base := 0x4000_0000#32`, `axiM0End := 0x5FFF_FFFF#32` (`axiM0Bits := 29`) — external peripherals (`p_axi_*`, UDMA, IOX, BIO, USB)
    - `axiM2Base := 0x6000_0000#32`, `axiM2End := 0x7FFF_FFFF#32` (`axiM2Bits := 29`) — RRAM, Main SRAM, XIP
    - `axiM1Base := 0xE000_0000#32`, `axiM1End := 0xEFFF_FFFF#32` (`axiM1Bits := 28`) — CSR bridge (`adapter1`)
  - Quartz combinational decoders: `decodeCrossbarAperture`, `isIoRangeHi3`, `isIoRange` (`PA[31:28] ∈ {4,5} ∪ {A..F}`), `isCsrBridgeWordAddr` (`PA[31:18] == 0x3800#14`).
  - CSR bridge: `csrBridgeBaseAddr := 0xE000_0000#32`, `csrBridgeEndAddr := 0xE003_FFFF#32`, `csrBankByteStride := 0x1000`, `numCsrBanks := 29`, named bank IDs `bankD11cTime := 0 .. bankCramsocTimer := 28` (note `bankIrqArray10..19 := 6..15`, `bankIrqArray2..9 := 16..23`, matching `irq.c`!).
  - CPU IRQ pins: `cpuIrqPinMask := 0x40FF_FFFF#32`, `cpuIrqTicktimer := 20`, `cpuIrqSusres := 21`, `cpuIrqMailbox := 22`, `cpuIrqMbClient := 23`, `cpuIrqCramsocTimer := 30`.
  - Sanity theorem: `addrMap_constants_sanity`.

---

## 3.3 BIO Hardware Schema (`Bio.Arch.BioBdmaTypes`, 11,849 FF)

- **File:** `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Arch/BioBdmaTypes.lean`
- **Namespace:** `LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes`
- **Key Quartz Structs (`quartz_struct!`, zero padding, exact bit widths):**
  - `BioClockTicks` (`4` bits): `tick_aclk`, `tick_pclk`, `tick_hclk`, `tick_aclk_neg` (helpers: `allActive`, `allZero`, `aclkOnly`, `pclkOnly`, `hclkOnly`, `aclkNegOnly`).
  - `BioBdmaState` (**`11,849` FF**, `bioBdmaState_size`, `bioBdmaState_noPadding`, `bioBdmaState_wf`, `bioBdma_exact_11849_flops`):
    - `cores : QVec PicoRv32State 4` (`4,808` FF = `4 × 1,202`)
    - `fifos : QVec RegFifoState 4` (`1,196` FF = `4 × 299`)
    - `dividers : QVec PioDividerState 4` (`104` FF = `4 × 26`, silicon-matched per E14)
    - `ctlActionAckCdc : CdcBlindedState` (`9` FF)
    - `imemWrappers : QVec ImemRamState 4` (`128` FF `aclk↓`)
    - `sfrBank : BioSfrBankState` (`2,278` FF `pclk↑`)
    - `prvAxil` (`5` FF), `axilDemux` (`619` FF), `memCdc` (`330` FF), `periCdc` (`330` FF), `perCoreGlue` (`768` FF), `sharedAclkGlue` (`981` FF), `pclkGlue` (`181` FF), `cdcL2pBank` (`112` FF).
  - I/O & Cut Schemas: `BioBdmaFuncIn` (`1,034` bits, includes `bio_gpio_pi : BitVec 32`, `dmareq : BitVec 192`, `apbs`, `apbs_imem`, `apbs_fifo`, `axim_rsp`, `ahbm`, `imem_rb_q`, `bridge_cut`), `BioBdmaIn` (`1,038` bits), `BioBdmaSiliconWrapIn` (`1,039` bits adding `test_se`), `BioBdmaOut` (`1,297` bits = `797` external PO + `500` cut PO, `bioBdmaOut_po_census`).

---

## 3.4 BIO Instruction-Level ISA Specification (`Bio.Verify.BioIsa.*`)

- **Umbrella Import:** `LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine`
- **Additional Utility Imports:** `BioIsa.Asm`, `BioIsa.Clean`, `BioIsa.Theorems`, `BioIsa.KrakenBridge`
- **Namespace:** `LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa` (alias `abbrev BioMachine := BioSystem`)

### Core State & System Types (`State.lean`, `Memory.lean`, `System.lean`)

| Type / Function | Exact Definition / Fields | Semantics |
| :--- | :--- | :--- |
| `CoreId`, `FifoId` | `abbrev := Fin 4` | Cores `0..3`, FIFOs `0..3` (`x16..x19`) |
| `BioRegs` | `X1..X15 : BitVec 32` (`X2 := 0xFFF#32`) | `x0` structurally absent (`0#32`); `.get`, `.set`, `.toRegFile`, `.ofRegFile` |
| `BioCoreState` | `pc`, `regs : BioRegs`, `gpioMask := 0xFFFF_FFFF#32`, `eventMask := 0#32`, `trapped : Bool`, `pendingWb : Option PendingWb` | `.dbgPc`, `.reset` (preserves `X1, X3..X15`) |
| `BioFifo` | `entries : List (BitVec 32)`, `lastRead : BitVec 32` | Capacity **`bioFifoDepth := 9`** (E8); `.level`, `.readable`, `.writable`, `.peek`, `.push`, `.pop`, `.clear` |
| `WordMem n` | `entries : List (BitVec n × BitVec 32)` | `Imem := WordMem 10` (4 KiB), `ExtMem := WordMem 30`; `.readWord`, `.writeWord`, `.writeMasked`, `.loadWords` |
| `FilterConfig` | `r0..r3 : FilterRange`, `memGutter`, `periGutter`, `disableFilterMem`, `disableFilterPeri` | Exact E11 routing (`routeAddr`, `filterAllows` checks `disableFilterMem` for BOTH mem & peri; `0x4000_0000/29` AHB, `0x6000_0000/29` AXI, unmapped `DECERR`) |
| `GpioState` | `out`, `dir`, `outSnapped`, `dirSnapped`, `rawInPins`, `inSnapped`, `outInvert`, `oeInvert`, `inInvert`, `snapOut/Which`, `snapIn/Which` | `.visibleInPins`, `.padOut`, `.padOe`, `.withOut`, `.withDir` |
| `BioSharedState` | `fifos : Vec4 BioFifo`, `gpio : GpioState`, `eventBits : BitVec 24`, `fifoEvents : FifoEventConfig`, `imems : Vec4 Imem`, `extMem : ExtMem`, `filter : FilterConfig`, `irqCfg : IrqConfig` | `.aggregatedEvents : BitVec 32 := evalFifoEventBits ++ eventBits` |
| `BioSystem` (`BioMachine`) | `cores : Vec4 BioCoreState`, `coreEnabled : Vec4 Bool`, `quantumEpoch : Vec4 Nat`, `shared : BioSharedState` | `BioSystem.init`, `hostReadFlevel`, `hostPeekFifo`, `hostReadEvents`, `hostReadDbg`, `hostReadImem`, `hostIrqAgg` |
| `HostAction` | `.setCoreCtrl en restart`, `.writeImem`, `.loadImem`, `.pushFifo`, `.popFifo`, `.clearFifos`, `.setEvents`, `.clearEvents`, `.configFifoEvents`, `.configFilter`, `.configGpio`, `.configIrq`, `.writeExtWord` | Host APB mutations via `applyHostAction` |
| `BioEvent` | `.coreStep cid clkCount`, `.quantumTick mask clkCounts`, `.pinChange rawPins`, `.dmaReqSet mask`, `.host act` | Interleaving events driving `stepSystem`, `runTrace`, and inductive reachability `BioSystemSteps (evs : List BioEvent) (s0 s1 : BioSystem) : Prop` |

### Execution Layers, Assembler & 3-Tier Static Errata Checkers (`Decode.lean`, `Step.lean`, `Clean.lean`, `Asm.lean`)
- **Layer A (`stepCore`):** Exact RTL semantics delegating RV32I+Zmmul+C datapath to `Kraken.RISCV.Operation.interp Config.rv32imc` (`execBioDatapathOp`), plus two-phase device blocking (`.stepped`, `.blocked reason`, `.blockedWriteback reason`, `.trapped`) and all RTL errata `E1`–`E8` (`readBioReg`, `applyDeviceWrite`, `checkReadBlock`, `checkWriteBlock`).
- **Layer B (`stepCoreCleanOp`):** Errata-free clean single-op view using strictly architectural operands (`opSrcRegs`, `opArchRd`). Proven identical to Layer A via **`stepCore_eq_clean_of_wellFormed`**, plus clean idiom lemmas (`stepCoreCleanOp_mv_deviceWrite`, `stepCoreCleanOp_waitQuantum_block/release`, `stepCoreCleanOp_mv_popFifo_empty/ok`, `stepCoreCleanOp_mv_pushFifo_ok`, `stepCoreCleanOp_jal_x0`).
- **Assembler (`BioIsa.Asm`):**
  - Named device aliases: `bioFifo0..3` (`x16..x19`), `bioQuantum` (`x20`), `bioGpio` (`x21`), `bioGpioSet` (`x22`), `bioGpioClrN` (`x23`), `bioGpdirSet` (`x24`), `bioGpdirClr` (`x25`), `bioGpioMask` (`x26`), `bioEvMask` (`x27`), `bioEvSet` (`x28`), `bioEvClr` (`x29`), `bioEvWait` (`x30`), `bioClkId` (`x31`).
  - Inline RV32 assembly via `Kraken.RISCV.Parser`: `⸨prog| ... ⸩` → `bioAssembleWords prog (baseAddr := 0#32)` / `bioAssembleWords!` → `bioWordsToBytes`.
- **3-Tier Kernel-Decidable Errata Checkers (`checkBio*`, `isPureRv32eBioInstr ⟹ bioWellFormedInstr ⟹ bioRefinableInstr`):**
  1. **Tier 1 (`checkBioRefinableWords` / `bioRefinableInstr`):** Hardware refinement precondition — excludes `E2`/`E9.2c` (`quanta_rd`), `E4` (`FENCE rd≠x0`), `E5` (`MUL*` reading FIFO/`x30`), `E9.2a` (dual distinct FIFO reads), `E9.2b` (FIFO+`x30`).
  2. **Tier 2 (`checkBioWords` / `bioWellFormedInstr`):** Tier 1 + excludes `E1` (`LUI`/`AUIPC` phantom `x16..x19`/`x30`), `E3` (`raddr2` FIFO clobber), `E4` (`FENCE` phantom operands). Enables Layer-A = Layer-B (`stepCore_eq_clean_of_wellFormed`).
  3. **Tier 3 (`checkBioPureRv32eWords` / `isPureRv32eBioInstr`):** Tier 2 + registers strictly in `x0..x15`. Enables 1-lemma `KrakenBridge` lifting!

### `KrakenBridge` (`Bio/Verify/BioIsa/KrakenBridge.lean`)
Lifts ANY terminating `Kraken.RISCV.Eventually (byteStep1 Config.rv32imc/rv32im img baseAddr)` proof (including QBE/LeanQBE-compiled RV32E+Zmmul compute kernels!) into `BioMachine` while framing all BIO device state and off-`dmem` memory:
- **Coupling predicate:** `BioKrakenRel cid img baseAddr core shared ks` (couples `pc`, `x0..x15`, `dmem` via `bioMemAgrees` + `BioNoAliasDom`, and immutable code via `bioCodeMatchesImage` + `codeDisj`).
- **Static purity cert:** `BioImagePureRv32e img baseAddr` (mixed 16/32-bit `.rv32imc`) or `BioImagePureRv32e32 img baseAddr` (4-byte-aligned `.rv32im`).
- **Key theorems:**
  - `stepCore_simulates_byteStep1` / `stepCore_env_irrelevant_of_pureRv32e`
  - `bioCore_runs_of_kraken_eventually_anyEnv` (and `_rv32im_eventually_anyEnv`): yields `∃ n core' shared' ks'` with `∀ envs, envs.length = n → bioCoreRunEnvs cid core₀ shared₀ envs = (core', shared')`, `BioCoreSteps cid n ...`, `BioKrakenRel ...`, `bioOffDmemPreserved`, and exact equality of `gpioMask`, `eventMask`, `fifos`, `gpio`, `eventBits`, `fifoEvents`, `filter`, `irqCfg`, and other cores' `imems`!

---

## 3.5 BIO Layer-L5 Verified Firmware Proof Patterns (`Bio.Verify.Programs.*`)

- **Umbrella:** `LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgramSummary`
- **Shared Helpers (`ProgCommon.lean`):** `fetch_local_word`, `stepCore_eq_clean_of_word`, `stepCoreCleanOp_jal_x0`, `bioSystemSteps_of_runTrace`, `bioSystemSteps_append`, `vec4_set_get_self`, `vec4_set_set_same`.
- **Four Canonical Verified Suites (all proven `<= std3`):**
  1. **`GpioPulseProg.lean`** — Quantum-paced GPIO square-wave (`mv x26, a0; mv x24, a0; loop: mv x22, a0; mv x20, zero; mv x23, zero; mv x20, zero; j loop`):
     - Pattern: Define `⸨prog| ...⸩` → `gpioPulseWords := bioAssembleWords! ...` → prove `gpioPulseProg_wellFormed` by `⟨rfl, rfl, rfl, rfl⟩` → prove per-PC step lemmas via `stepCore_eq_clean_of_word` + `stepCoreCleanOp_*` → prove blocking (`gpioPulseProg_blocks_without_quantum`) → prove loop invariant `GpioLoopInv` by induction on `n : Nat` (`gpioPulseProg_n_quanta_spec`) → concrete witness (`gpioPulseProg_nonvacuous_witness`).
  2. **`FifoPipelineProg.lean`** — 2-core FIFO producer-consumer stream (`Core 0`: `x16 → a*x+b → x17`; `Core 1`: `x17 → y^^^c → x18`):
     - Pattern: Combines Layer-B device-register steps (`x16..x18`) with **`KrakenBridge`** lifting of the pure `MUL`+`ADD` slice (`fifoPipeCore0_compute_via_kraken` using `bioCore_runs_of_kraken_eventually`), proving single-word, bounded-batch (`≤ bioFifoDepth = 9`), and **arbitrary-length unbounded streaming** (`fifoPipeline_stream_spec`, zero drops/duplicates) + `FifoPipeFrame`.
  3. **`EventSyncProg.lean`** — Cross-core barrier & event handshake (`x27`/`x28`/`x29`/`x30`/`x16`), proving pre-signal blocking across arbitrary polls and exact payload delivery for symbolic `v : BitVec 32`, `e : Fin 24`.
  4. **`BdmaFilterProg.lean`** — Parameterized BDMA filtered store/load isolation on `0x6000_0000/29` AXI & `0x4000_0000/29` AHB, proving allowed updates, disallowed gutter redirection (E11), and unmapped `DECERR` isolation.

---

## 3.6 5-Core AMBA Bus & Dual-Silicon Composition (`Verify.FiveCore.*`)

- **Umbrella:** `LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSummary`
- **Namespace:** `LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore`
- **Conservative Asynchronous AMBA Bus (`AmbaBus.lean`):**
  - Explicit 6-item hardware assumption ledger **`Bao1xBusAssumptions`**:
    - `A1 ClockOK`: free-running sync `aclk`/`pclk`, `f_aclk ≥ 2 * f_pclk`, stable CGU
    - `A2 DaricFabricFaithful`: 1:1 non-merging/dropping Daric `p_axi → apbper[4..12]`
    - `A3 SoleBioHost`: other masters quiescent on BIO pages `0x5012_4000..0x5012_CFFF` & Vex mailbox
    - `A4 BioResetOK`: `reset_n` held low `≥ 4 aclk` and `≥ 3 pclk` before first access (`bioram1kx32`, `pclkSnap`, `imemLatch` remain **arbitrary/adversarial**!)
    - `A5 BioFirstEnableBenign` (E15): newly enabled core unstalled & side-effect-free pre-`a_restart`
    - `A6 BioProgramDiscipline`: Tier-1 `bioRefinableInstr` + `NoExt` + single-writer FIFO/event freedom
  - Models posted writes with per-address FIFO (`wq : List (Nat × BusOp)`, `CanCommit`), loads overtaking posted writes, stale `pclkSnap` CDC reads, and stale `imemLatch` single-read returns (`imem_double_read_exact` proves double-read eliminates unreset `imemLatch`!).
  - Exact BIO physical map proven in `M0`: `HW_BIO_BDMA_BASE = 0x5012_4000#32`, `HW_BIO_IMEM_BASE cid = 0x5012_5000 + 0x1000*cid`, `HW_BIO_FIFO_BASE p = 0x5012_9000 + 0x1000*p`, `bioM0Addr_in_m0`.
- **Coupled 5-Core Execution (`FiveCoreSpec.lean` & `FiveCoreSummary.lean`):**
  - `FiveCoreState := MmioState 32 × AmbaBusState × BioSystem` — routes `IsBioM0Addr` accesses from `Kraken.RISCV.MmioByteStep` directly into `AmbaBusStep`, interleaved with `.busTau` (`commitOp`, `finishRestart`, `refreshPclkSnap`, `bioStep`).
  - **Sound VexRiscv→BIO startup protocol** (verified against adversarial dirty SRAM/latches):
    1. `SW SFR_CTRL, 0` (per-address FIFO orders disable before later enable)
    2. Poll `(SFR_EVENT_STATUS & mask) == 0` (flushes arbitrary unreset `pclkSnap`)
    3. Load all IMEM words via double-read / write-if-diff / double-read-verify (`imem_load_verify_sound`)
    4. `SW SFR_CTRL, 0x0FF` (`en=0xF, restart=0xF`) + poll `event[1]` READY (causally proves `finishRestart` completed!)
    5. Push seed to `SFR_TXF0`, poll `event[0]` DONE, single `LW` from `SFR_RXF0`.
  - **Headline theorems:** `fiveCore_demo_nonvacuous`, `fiveCore_bus_and_firmware_certified`, `fiveCore_boot0_jumpTo_all5Cores_endToEnd`, `fiveCore_dual_silicon_transfer` (jointly transfers across **`11,548` FF VexRiscv + `11,849` FF BIO = `23,397` FF**!).

---

## 3.7 Main-Chip End-to-End Proofs & Silicon Datasheet Theorems (`EndToEnd`, `SiliconDatasheetTheorems`, `AuditCaveats`)

### A. TCB-Free End-to-End VexRiscv Silicon Proofs (`Verify/EndToEnd/Bao1xEndToEnd.lean`)
- **Namespace:** `LeanQbe.T.Examples.Quartz.Bao1x.Verify.EndToEnd`
- **TCB Firewall:** Enforced at compile time (`TCB_FIREWALL_OK`) — **zero** `Kraken.*` or LeanQBE compiler/IL/isel/assembler constants appear in the exported theorem types!
- **Public Layout & Execution Predicates:**
  - `rv32NopPad16` (16-byte fetch-prefetch pad after image in M2 SRAM)
  - `Bao1xCodeLayout img baseAddr ra` (`InM2Aperture`, 4-byte aligned, `ra` outside `img`)
  - `Bao1xStackLayout sp0 stackBytes` (16-byte aligned ILP32 stack in M2)
  - `Bao1xArrayLayout arrPtr sp0 stackBytes xs` (array in M2 disjoint from stack)
  - `Bao1xVexCoreRun` (3-clock `VexCoreBusStep`), `Bao1xQuartzChipRun` (5-clock 11,548-FF `QuartzChipClosedRun` + `ChipM2FabricCoupled`), `Bao1xSiliconNetlistRun` (synthesized gate-level `SiliconChipClosedRun` via `BijectiveRMap` + `SiliconStepEquiv`).
- **9 Exported Theorem Shapes:**
  - `bao1x{VexCore,Quartz,Silicon}_runs_{addMul32,sumArray32}_correct`
  - `bao1xSilicon_runs_{addMul32,sumArray32}_of_cert` (1-line corollaries taking `hCert : Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit`)
  - `bao1x_endToEnd_nonvacuity_witness` (live 41-cycle `addMul32(6, 7, 0) = 42` execution).

### B. Turnkey Silicon Datasheet & 2-Trace Hyperproperty Theorems (`Verify/SiliconDatasheetTheorems.lean` + `Baochip1xCorrectnessSpec.lean`)
- **Namespace:** `LeanQbe.T.Examples.Quartz.Bao1x.Verify.SiliconDatasheetTheorems` & `...Verify.CorrectnessSpec`
- **Master Certificate:** `Baochip1xSiliconCorrectness tcbProp siliconStep rmap invBit`
  - Exposes `SiliconFunctionalPins` (7 zero ties + shared clock/trim equalities), `SiliconOut` (`2,319`-bit connected POs), `multiClockChip18Equiv`, and **`Baochip1xSiliconCorrectness.transfer_hyperproperty`** (transfers ANY `I`-indexed `n`-trace property/hyperproperty from `(qBaochip1xSiliconWrap ⊗ ChipRams18)` to `(siliconStep ⊗ ChipRams18)`) plus generic 1-trace invariant lifter **`transfer_state_inv_silicon`**.
- **11 Turnkey Silicon Theorems (immediately instantiable on `LiveWholeChip.Live.baochip1x_silicon_verified`):**
  1. `silicon_two_trace_atpg_noninterference` (1,248 `aclk↓` ATPG flops cannot influence 2,319-bit POs or 10,300 functional flops)
  2. `silicon_two_trace_coreuser_hamming_separation` (distinct `CoreUser` IDs → Hamming distance ≥ 2 on physical `coreuserVex[7:0]`)
  3. `silicon_coreuser_sticky_lock_on_silicon` (`fdreCosim` sticky lock freezes 8-entry CAM)
  4. `silicon_jtag_debug_idle_isolation` (412-FF JTAG/Debug noninterference)
  5. `silicon_axi_adapters_invariants` (`adapter0` M0 & `adapter1` M1 AXI→AXI-Lite invariants)
  6. `silicon_csr_bridge_hwInv_and_aw_ar_mutex` (`CsrBridgeHwInv`, `¬(awReady ∧ arReady)`, always `OKAY`)
  7. `silicon_mailbox_fifo_abort_invariants_and_no_rdw` (unconditional Zero-RDW on physical Mailbox SRAMs)
  8. `silicon_ticktimer_lockout_and_alarm_spec` (exact TickTimer alarm & lockout on silicon)
  9. `silicon_idleSleep_sleepReq_and_timeout_inv` (exact `sleepReq` pin & `activeTimeout ≤ 64`)
  10. `silicon_cramsocTimer_and_d11ctime_spec` (exact `Timer0` & `D11CTIME` countdown/reload/heartbeat on silicon)
  11. `silicon_irqArray_w1c_and_irq_spec` (exact W1C pending-clear & `eventMgrIrqOut` across all 20 `irqarray0..19` banks on silicon!).
- **M-Mode MMIO Bridge (`Verify/KrakenRefines/MMode/MmioFabricBridge.lean`):**
  - Defines `InM0Addr (0x4000_0000..0x5FFF_FFFF)` and `InM1CsrAddr (0xE000_0000..0xE003_FFFF)` with `AdapterRdIdleInv`, `AdapterWrIdleInv`, `CsrBridgeIdleInv`, and cycle-accurate M0/M1 round-trip proofs (`CoreMModeRefines.lean`, `Bao1xBoot0SiliconRefines.lean`) connecting `Kraken.RISCV.MmioByteStep` directly to `qBaochip1xSiliconWrap`!

---

## 3.8 Actionable Blueprint for Writing New Machine-Checked Baochip-1x Driver Proofs

Because `/usr/local/google/home/andreser/kraken/leanqbe/main` is **read-only**, new e-reader driver proofs should either live in a separate Lean 4 project depending on `LeanQbe` (as a Lake path dependency) or model pure driver logic against the exact exported interfaces below:

### Pattern 1 — Verified BIO Coprocessor Driver (e.g., E-Ink SPI Engine / Frontlight Quantum PWM / SD-SPI Engine)
```lean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs.ProgCommon
import Kraken.RISCV.Parser

open Kraken.RISCV Kraken.RISCV.Parser
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

-- 1. Write BIO driver program in inline RV32E+Zmmul assembly:
def myBioDriverProg : Kraken.RISCV.Program := ⸨prog|
  ...
⸩
noncomputable def myBioDriverWords : List (BitVec 32) := bioAssembleWords! myBioDriverProg

-- 2. Kernel-check assembly + zero E1..E16 static errata + hardware refinement readiness:
theorem myBioDriver_wellFormed :
    (bioAssembleWords myBioDriverProg).isSome = true ∧
    checkBioWords myBioDriverWords = true ∧
    checkBioRefinableWords myBioDriverWords = true := ⟨rfl, rfl, rfl⟩

-- 3. Prove behavioral spec over `BioSystemSteps` (and lift pure x0..x15 compute kernels via
--    `bioCore_runs_of_kraken_eventually_anyEnv`), framing unrelated GPIOs/FIFOs/events/cores!
-- 4. Guard strictly `<= std3`:
--    #guard_msgs (whitespace := lax) in #print axioms myBioDriver_spec
```

### Pattern 2 — Verified VexRiscv M-Mode Driver (e.g., UDMA SPI/I2C, Corigine UDC Ring Invariants, BIO Host Driver)
- **For pure M2-SRAM compute / ring-buffer / descriptor-packing kernels** (e.g., Corigine UDC TRB ring wrap + cycle-bit toggle + IFRAM bounds safety, EPD framebuffer dithering/LUT packing, CW2017 voltage math, perceptual frontlight gamma LUT):
  - Compile RV32IM machine code to a `ByteArray` and prove functional correctness + callee-saved/stack/buffer framing directly on `Kraken.RISCV.byteStep1 Config.rv32im`, then lift through the exact `Bao1xEndToEnd` pipeline (`Bao1xVexCoreRun` → `Bao1xQuartzChipRun` → `Bao1xSiliconNetlistRun` / `Baochip1xSiliconCorrectness`), guaranteeing zero `Kraken` TCB leakage in the exported statement!
- **For MMIO peripheral drivers** (VexRiscv writing `M0` registers in `0x5010_0000..0x5020_5000` and `M1` CSRs in `0xE000_0000..0xE003_FFFF`):
  - Model peripheral state transitions on top of `Kraken.RISCV.MmioByteStep` (following `Verify/FiveCore/AmbaBus.lean` + `Verify/FiveCore/FiveCoreSpec.lean`!), proving:
    1. **Address safety (anti-brick theorem):** every emitted MMIO load/store address `a` strictly avoids `0x4000_0000..0x4000_FFFF` (RRC), `0x6000_0000..0x6005_FFFF` (`boot0/1`), and `0x603D_A000..0x603F_FFFF` (one-way counters / security RRAM)!
    2. **DMA buffer placement safety:** every `UDMA_*_SADDR`, `UDC_DCBAPLO`, `UDC_ERSTBALO`, `UDC_ERDPLO`, and TRB `dw0` pointer lies strictly in `[0x5000_0000, 0x5001_F000) ∪ [0x5002_0000, 0x5004_0000)` (IFRAM0 excluding `boot1` UART TX page, or IFRAM1)!
    3. **Protocol safety:** e.g., `SPI_CMD_EOT` always sets `evt = 0` (`bit 0 = 0`), `clkdiv >= 2` ($\le 25\text{ MHz}$), `INTCR` allocates `≤ 8` lines, `UDC` ring invariants (`DCS`/`PCS`/`CCS` cycle-bit consistency, `LINK` TRB termination, `MAX_BURST = 15`, `TD_SIZE = 1`, `ISP = 0` on bulk OUT), and BIO `AmbaBusStep` double-read IMEM verification (`imem_load_verify_sound`)!
    4. **Hardware CSR/IRQ composition:** discharge `TickTimer`, `Timer0`, and `IRQARRAY0..19` W1C assumptions directly via `SiliconDatasheetTheorems.{silicon_ticktimer_lockout_and_alarm_spec, silicon_cramsocTimer_and_d11ctime_spec, silicon_irqArray_w1c_and_irq_spec}`!
