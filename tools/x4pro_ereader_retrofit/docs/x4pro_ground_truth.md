# XTEink X4 Pro & FreeInk SDK — Hardware, Electrical & Driver Ground Truth

**Target project:** `baochip_ttihp27a_ereader_pcb`
**Primary authoritative sources inspected verbatim:**
- `Free-Ink/freeink-sdk` (`main` branch): `docs/xteink-x4pro-support.md`, `docs/xteink-x4c-support.md`, `docs/display-driver-references.md`, `docs/grayscale-capabilities.md`, `libs/hardware/BoardConfig/include/BoardConfig.h`, `libs/hardware/XteinkDetect/src/XteinkDetect.cpp`, `libs/display/FreeInkDisplay/src/bus/EpdBus.{h,cpp}`, `FreeInkDisplay.cpp`, `Ssd1677Driver.{h,cpp}`, `Ssd1677Luts.h`, `Uc8179Driver.{h,cpp}`, `Uc8279X4Driver.{h,cpp}`, `Uc8279Driver.cpp`, `UcVcom.cpp`, `X4ProTextAaLuts.h`, `X4ProImageLuts.h`, `UltraChipDirectGrayLuts.h`, `InputManager.{h,cpp}`, `BatteryMonitor.cpp`, `Rtc.cpp`, `FrontlightManager.cpp`, `SDCardManager.cpp`, `SdmmcBlockDevice.{h,cpp}`, `UsbMassStorage.cpp`, `PowerManager.cpp`.
- `crosspoint-reader/crosspoint-reader` (`develop` branch): `platformio.ini`, `lib/hal/HalPowerManager.cpp`, `HalGPIO.cpp`, `HalStorage.cpp`, `HalDisplay.cpp`, `HalFrontlight.cpp`.
- `serialx/eink-qemu` (`main` branch): `hw/xtensa/esp32s3.c` (`x4pro_board_init`), `hw/input/gt911.c`, `hw/misc/cw2017.c`, `hw/rtc/bm8563.c`, `EINK-QEMU.md`.
- **Official primary datasheets & schematics inspected directly (rendered & text-extracted):**
  - Good Display `GDEY0426T82` / `GDEQ0426T82` 4.26" 800×480 EPD Datasheet (Rev 03, 24 pp.)
  - Solomon Systech `SSD1677` Datasheet (Rev 1.0, Nov 2018, Section 13 Application Circuit & Table 13-1)
  - Good Display `GDEY075T7` (UC8179) Datasheet (Section 5 Pin Assignment & Section 11 Reference Circuit)
  - Good Display `DESPI-C02` Universal 24-pin EPD Adapter Schematic (`despi-c02_sch_v1-0.pdf`, Rev 1.0, 2018-07-06)
  - Adafruit `MagTag 2.9in Rev D` Eagle schematic netlist (independent 3rd-party cross-check of 24-pin EPD boost circuit).

---

## 1. Platform Overview & Model Disambiguation

> **CRITICAL WARNING:** Do **not** confuse the **XTEink X4 Pro** (`FREEINK_DEVICE_X4PRO`, ESP32-S3) with the older **XTEink X4** (`FREEINK_DEVICE_X4`, ESP32-C3) or the **XTEink X4 Classic / X4C** (`FREEINK_DEVICE_X4CLASSIC`, ESP32-S3 without touch/frontlight). Many web summaries and CircuitPython guides describe the ESP32-C3 X4 (which uses SPI SD, ADC resistor-ladder buttons, no touch, no frontlight, no fuel gauge, no RTC).

| Feature | XTEink X4 (Original) | XTEink X4 Classic (X4C) | **XTEink X4 Pro (Ground Truth)** |
|---|---|---|---|
| MCU | ESP32-C3 (16 MB flash, no PSRAM) | ESP32-S3 (16 MB flash, 8 MB octal PSRAM) | **ESP32-S3 (`dio_opi`, 16 MB flash, 8 MB octal PSRAM)** |
| Display Glass | 4.26" 800×480 B/W (`GDEQ0426T82`) | 4.28" 800×480 B/W | **4.28" 800×480 B/W (`SE0428NQW02-MWS-A0` / `GDEY0426T82`-class, ~219 PPI)** |
| Panel Controllers (batch-dependent) | SSD1677 / UC8179 / UC8279 | SSD1677 / UC8179 / UC8279 | **SSD1677, UC8179, or UC8279** (auto-probed at boot on same 24-pin FPC) |
| Capacitive Touch | None | None | **Goodix GT911** (I2C `0x5D`/`0x14`) + capacitive **Home** key |
| Frontlight | None | None | **Dual-channel Warm/Cool PWM** (`GPIO8` cool, `GPIO9` warm, 25 kHz 10-bit) |
| Physical Buttons | 6-key ADC ladder + Power GPIO3 | 7 discrete active-low GPIOs | **3 discrete active-low GPIOs** (`GPIO0` Left/Up, `GPIO7` Right/Down, `GPIO3` Power) + GT911 Home |
| Storage | microSD over shared SPI | microSD 1-bit SDMMC (`GPIO6` PWR_EN) | **microSD 1-bit SDMMC** (`CLK=41, CMD=42, D0=40`, `GPIO5` active-LOW EN, 40 MHz) |
| Battery / Gauge | ~650 mAh + ADC divider | LiPo + CW2017 (`0x63`) + STAT `GPIO21` | **1100 mAh LiPo + CW2017 (`0x63`) + charger STAT `GPIO21` (active-HIGH)** |
| RTC / IMU | None | BM8563 (`0x51`) + QMI8658 (`0x6B`) | **BM8563 (`0x51`)**, no IMU |
| USB Interface | USB-C (direct) | Magnetic 4-pin pogo / USB-OTG | **Magnetic 4-pin pogo (`VBUS, D−, D+, GND`)** → ESP32-S3 native USB (`GPIO19/20`), USB-MSC capable |

---

## 2. Mechanical Envelope, FPC Connectors & Physical Hardware

### 2.1 Enclosure & Internal PCB Constraints
- **Outer dimensions:** **`111.0 × 69.0 × 5.95 mm`**, mass **`72 g`**.
- **Battery:** **`1100 mAh`** 1S 3.7 V nominal / 4.20 V max LiPo pouch cell.
- **Display module markings (X4 Pro teardowns / spares):**
  - Glass / matrix assembly: **`SE0428NQW02-MWS-A0`** (4.28-inch 800×480 reflective electrophoretic glass + frontlight/touch stack).
  - Display FPC ribbon: **`SE0428NQW01-FPC-B`** (24-pin, 0.5 mm pitch SPI COG FPC).
  - Drop-in reference equivalent (`GDEY0426T82` / `GDEQ0426T82`, verified from Good Display mechanical drawing Rev 03, p. 5):
    - **TFT Outline Dimension (OD):** `105.33 ± 0.1 mm (H) × 62.37 ± 0.1 mm (V) × 0.926 ± 0.1 mm (D)` (0.50 mm TFT glass + 0.17 mm FPL + 0.256 mm PS; excludes 0.065 mm protective film).
    - **Active Area (AA):** `92.80 × 55.68 mm` (`800 × 480` square pixels, `0.116 × 0.116 mm` pitch, 219 PPI).
    - **Border / FPL / PS:** Border `94.0 × 56.88 mm`, FPL `98.43 ± 0.2 × 58.37 ± 0.2 mm`, PS `100.83 ± 0.2 × 60.77 ± 0.2 mm`.
    - **24-pin 0.5 mm FPC geometry:** Width `12.5 ± 0.1 mm`, pin span `P0.5 × (24 - 1) = 11.5 ± 0.05 mm`, pad width `0.35 ± 0.03 mm`, exposed contact length `3.55 ± 0.3 mm`, PI stiffener length `4.0 ± 0.3 mm`, FPC+PI thickness **`0.30 ± 0.03 mm`** (standard 0.5 mm bottom/top-contact ZIF thickness), FPC tail length `24.85 ± 0.3 mm` from COG edge (`23.5 ± 0.2 mm` past glass edge), exit offset `17.84 ± 0.3 mm` from top edge along the 105.33 mm side.
- **PCB cavity budget inside `111 × 69 × 5.95 mm`:**
  - XY clear cavity inside housing walls (~1.5–2.0 mm perimeter): **`~105–107 mm × 63–65 mm`**.
  - Z-stack budget (`5.95 mm` total): front cover glass + GT911 touch sensor + frontlight lightguide + EPD glass (`~1.6–2.0 mm`) + rear housing wall (`~0.8–1.0 mm`) leaves **`~2.9–3.5 mm`** internal Z-height shared between the mainboard PCB (typically `0.6–0.8 mm` FR-4 + ≤1.8 mm low-profile SMT components, e.g., shielded inductors ≤1.5 mm height like NR3015) and the 1100 mAh LiPo pouch (side-by-side or L-shaped PCB cutaway so battery thickness ~2.5–3.0 mm does not stack on top of tall IC/connector areas).
- **Bezel viewable insets (`BoardConfig::XTEINK_X4_PRO.viewableInsets`):** `{top=9, right=7, bottom=3, left=7}` px (in portrait frame; `7 px` side inset empirically tuned on X4 Pro bezel).

### 2.2 Connector Inventory
1. **24-pin 0.5 mm ZIF FPC — E-Paper Display (`SE0428NQW01-FPC-B` / `GDEY0426T82`):** Full pinout and mandatory external boost circuit in [Section 4](#4-24-pin-05-mm-epd-fpc-pinout--mandatory-mainboard-boost-circuit).
2. **6-pin 0.5 mm ZIF FPC — GT911 Capacitive Touch + Capacitive Home Key:**
   - Signals: `VDD (2.8–3.3 V)`, `GND`, `SCL`, `SDA`, `INT`, `RST` (6 signals).
   - **Important mechanical warning:** 6-pin 0.5 mm GT911 flex cables do **not** follow one universal pin order across panel vendors. Two common industry pinouts exist:
     - *Variant A (common 4.3"–7" modules):* `1=RST, 2=VDD, 3=GND, 4=INT, 5=SDA, 6=SCL`
     - *Variant B (alternate modules):* `1=GND, 2=SDA, 3=SCL, 4=VDD, 5=INT, 6=RST`
   - Always buzz out / confirm the exact 6-pin FPC order against the procured `SE0428NQW02` touch flex (or add a 6-pin 0Ω mux/jumper header on rev A!).
   - Supply: gated 3.3 V rail enabled by `GPIO2` (active-LOW P-MOSFET high-side switch fed from `GPIO1` master rail). Decouple `VDD` with `0.1 µF + 1 µF` close to ZIF.
3. **Frontlight LED FPC (Dual-Channel Warm/Cool):**
   - Separate ribbon/connector from the lightguide LED bar (teardowns note a dedicated frontlight FPC on the X4 Pro; physically carries Common Anode + Cool Cathode + Warm Cathode, or 2 independent Anode/Cathode strings). Driven via 25 kHz 10-bit PWM (`GPIO8` cool, `GPIO9` warm). See [Section 10](#10-frontlight-driver-frontlightmanagercpp).
4. **4-Pin Magnetic Pogo Connector (USB 2.0 Power + Data):**
   - Standard XTEink X4 Pro pogo pinout (left to right across the 4-pad magnetic strip):
     - **Pin 1:** `VBUS` (+5 V charging/USB power)
     - **Pin 2:** `D−` (ESP32-S3 `GPIO19`, 90 Ω differential pair)
     - **Pin 3:** `D+` (ESP32-S3 `GPIO20`, 90 Ω differential pair)
     - **Pin 4:** `GND`
   - Community teardowns note magnetic alignment polarity and compatibility with 7.62 mm-pitch 4-pin magnetic pogo cables (e.g., Seeed T1000E-style), though polarity must be verified before mating third-party cables. For a custom PCB, either replicate the 4-pin magnetic pogo pads or provide a low-profile mid-mount USB-C receptacle (with 5.1 kΩ `CC1`/`CC2` pulldowns + ESD protection on D+/D−/VBUS).
5. **microSD Push-Push Slot:** Side-mounted, 1-bit SDMMC (`CLK`, `CMD`, `DAT0`, `VDD` switched via active-LOW `GPIO5` P-MOSFET, `GND`). Leave `DAT1/2/3` pulled up or unused in 1-bit mode (`DAT3/CD` must not be driven low during CMD0).
6. **Physical Tactile Switches (3 total):** Side page-turn buttons (`Left/Up = GPIO0`, `Right/Down = GPIO7`) and `Power = GPIO3`. All momentary SPST to `GND` (active-LOW, internal pull-up; add ESD diodes + RC debounce/100 nF optional). **Boot-strap caveat:** `GPIO0` is ESP32-S3's ROM download-mode strap; fine as a user button so long as it is not held during power-on reset (on a custom SoC, verify the target SoC's own boot-strap pins).

---

## 3. Verbatim `BoardConfig::XTEINK_X4_PRO` Hardware Definition

### 3.1 Complete Hardware-Confirmed GPIO & Bus Map

Extracted verbatim from `Free-Ink/freeink-sdk/libs/hardware/BoardConfig/include/BoardConfig.h` (lines 1950–2069) and `docs/xteink-x4pro-support.md`:

| ESP32-S3 GPIO | Subsystem | Signal Name | Direction / Mode | Active Polarity / Notes |
|---:|---|---|---|---|
| **GPIO0** | Buttons | `BTN_UP` (Left nav) | `INPUT_PULLUP` | Active-LOW (`0` = pressed). **ESP32-S3 boot-strap pin.** |
| **GPIO1** | Power Rail | `power.latch0` (Master peripheral rail) | `OUTPUT` | **Active-HIGH.** Asserted first in `holdPowerRails()`. Required for EPD, SD, and GT911 touch rail. Held HIGH through deep sleep on X4 Pro (`HalPowerManager.cpp`) to keep board latched. |
| **GPIO2** | Touch Power | `touch.powerEnable` | `OUTPUT` | **Active-LOW** (`powerEnableActiveHigh = false`). `LOW` = GT911 ON (requires `GPIO1=HIGH`); `HIGH` = OFF (held HIGH in deep sleep). |
| **GPIO3** | Buttons / Wake | `BTN_POWER` | `INPUT_PULLUP` | Active-LOW (`powerActiveHigh = false`). RTC GPIO — armed as `ESP_EXT1_WAKEUP_ANY_LOW` deep-sleep wake source. |
| **GPIO4** | Touch (GT911) | `TOUCH_RST` | `OUTPUT` | Active-LOW reset pulse (`10 ms LOW → HIGH`). |
| **GPIO5** | SD Power | `sd.powerEnable` | `OUTPUT` | **Active-LOW** (`powerActiveHigh = false`). Pulsed `HIGH 80 ms → LOW 120 ms` per mount attempt and held **LOW** during SDMMC operation. Held `HIGH` in deep sleep. |
| **GPIO6** | Display (EPD) | `EPD_BUSY` | `INPUT` | **SSD1677:** Active-HIGH (`1`=busy, `0`=idle). **UC8179 / UC8279:** Active-LOW (`BUSY_N`, `0`=busy, `1`=idle). |
| **GPIO7** | Buttons | `BTN_DOWN` (Right nav) | `INPUT_PULLUP` | Active-LOW (`0` = pressed). NOT a display enable! |
| **GPIO8** | Frontlight | `FL_COOL` (white) | LEDC PWM `OUTPUT` | **Active-HIGH**, `25 kHz`, `10-bit` (OEM LEDC ch4; SDK ch0). Parked `LOW` + `gpio_hold_en` in deep sleep. |
| **GPIO9** | Frontlight | `FL_WARM` (amber) | LEDC PWM `OUTPUT` | **Active-HIGH**, `25 kHz`, `10-bit` (OEM LEDC ch5; SDK ch1). Parked `LOW` + `gpio_hold_en` in deep sleep. |
| **GPIO10** | Touch (GT911) | `TOUCH_INT` | Bi-dir (`OUTPUT` at reset, `INPUT` / `INPUT_PULLUP` run) | Active-LOW IRQ (`irqActiveLow = true`). Strapped `LOW` during `RST` rising edge to select I2C `0x5D` (`HIGH` → `0x14`). |
| **GPIO11** | Display (EPD) | `EPD_MOSI` (`SDA`) | SPI MOSI / half-duplex I/O | Write-only hardware SPI (`16 MHz`, Mode 0); bit-banged bi-dir SDA for UC81xx `0x70/0x71/0xA2/0x81` reads. |
| **GPIO12** | Display (EPD) | `EPD_SCLK` (`SCL`) | SPI SCLK | `16 MHz` (`XTEINK_DISPLAY_SPI_HZ = 16000000`, 80 MHz APB / 5). Older OEM used 5 MHz. |
| **GPIO13** | Display (EPD) | `EPD_CS` (`CS#`) | `OUTPUT` | Active-LOW chip select. |
| **GPIO14** | Display (EPD) | `EPD_RST` (`RES#`) | `OUTPUT` | Active-LOW reset (`10 ms`). Held `HIGH` via `gpio_hold_en` in deep sleep (panel rail remains up on X4 Pro). |
| **GPIO18** | Display (EPD) | `EPD_DC` (`D/C#`) | `OUTPUT` | `LOW` = command, `HIGH` = data. |
| **GPIO19** | USB OTG | `USB_D−` | Native USB PHY | Do not repurpose. Shared between USB Serial/JTAG and TinyUSB MSC. |
| **GPIO20** | USB OTG | `USB_D+` | Native USB PHY | Do not repurpose. (Never run C3 `XteinkDetect` I2C probe on S3!) |
| **GPIO21** | Charger | `batteryChargeStatus` (`STAT`) | `INPUT` (no pull!) | **Active-HIGH** (`batteryChargeStatusActiveHigh = true`), push-pull driven `HIGH` while charging. |
| **GPIO38** | Shared I2C Bus 0 | `I2C_SCL` (`Wire`) | Open-drain `400 kHz` | Shared by BM8563 (`0x51`), GT911 (`0x5D`/`0x14`), CW2017 (`0x63`). |
| **GPIO39** | Shared I2C Bus 0 | `I2C_SDA` (`Wire`) | Open-drain `400 kHz` | Shared by BM8563 (`0x51`), GT911 (`0x5D`/`0x14`), CW2017 (`0x63`). |
| **GPIO40** | Storage (SDMMC) | `SDMMC_DAT0` | SDMMC Slot 1 (1-bit) | `40 MHz`, internal pull-up. Floated (`INPUT`, no pull) on `SDCardManager::shutdown()`. |
| **GPIO41** | Storage (SDMMC) | `SDMMC_CLK` | SDMMC Slot 1 (1-bit) | `40 MHz`, internal pull-up. Floated on shutdown. |
| **GPIO42** | Storage (SDMMC) | `SDMMC_CMD` | SDMMC Slot 1 (1-bit) | `40 MHz`, internal pull-up. Floated on shutdown. |
| *Unassigned* | Battery ADC / VBUS | `batteryAdc`, `usbDetect` | `PIN_UNASSIGNED (-1)` | Voltage/SoC come from CW2017; charging comes from `GPIO21`. No separate VBUS detect GPIO confirmed. |

### 3.2 Shared I2C Bus 0 Device Map (`SDA=GPIO39, SCL=GPIO38, 400 kHz`)

| 7-bit I2C Addr | IC | Role | Power Domain | Confirmed Notes |
|---|---|---|---|---|
| **`0x51`** | **BM8563** (PCF8563-compatible) | Real-Time Clock | Always-on (VBAT/3V3) | Responds even when touch rail (`GPIO2`) is OFF. |
| **`0x5D`** (alt **`0x14`**) | **Goodix GT911** | Capacitive Touch + Home Key | **Switched (`GPIO1=HIGH` AND `GPIO2=LOW`)** | Silent (NACK) until `GPIO2` is driven LOW and reset dance executes. |
| **`0x63`** | **CellWise CW2017** | 1S Li-ion Fuel Gauge | Always-on (VBAT) | **Not** a display PMIC! Needs 80-byte BATINFO profile in `0x10..0x5F`. |

### 3.3 Verbatim `BoardConfig::XTEINK_X4_PRO` Struct (`BoardConfig.h:1950–2069`)

```cpp
constexpr uint32_t XTEINK_DISPLAY_SPI_HZ = 16000000u;  // 80 MHz APB / 5

constexpr BoardProfile XTEINK_X4_PRO = {
    Board::XteinkX4Pro,
    "xteink_x4_pro",
    InputStyle::DigitalButtons,
    DisplayController::SSD1677,   // Boot default; XteinkDetect promotes to UC8179/UC8279
    800, 480,
    {12, 11, 13, 18, 14, 6, PIN_UNASSIGNED}, // DisplayPins: {sclk, mosi, cs, dc, rst, busy, powerEnable}
    XTEINK_DISPLAY_SPI_HZ,                   // 16 MHz
    {41, 40, 42, 45, 5, true, 0, false},     // SdPins: powerEnable=5, powerActiveHigh=false (SPI pins unused)
    {PIN_UNASSIGNED, PIN_UNASSIGNED, PIN_UNASSIGNED, PIN_UNASSIGNED, 0, 7, 3, false}, // InputPins: up=0, down=7, power=3 (active-LOW)
    PIN_UNASSIGNED,                          // batteryAdc
    21,                                      // batteryChargeStatus (GPIO21)
    2.0f,                                    // batteryDividerMultiplier (unused)
    PIN_UNASSIGNED,                          // usbDetect
    {TouchController::Gt911, 39, 38, 10, 4, 0x5D, 0, 799, 0, 479,
     false, 0x14, true, true, 2, true, false, true, true, false},
     // sda=39, scl=38, irq=10, rst=4, addr=0x5D, rawX=0..799, rawY=0..479, synthConfirm=false,
     // altAddr=0x14, irqActiveLow=true, gt911CoordsAtByte0=true, powerEnable=2,
     // swapXY=true, flipX=false, flipY=true (confirmed by corner-tap!), hasHomeKey=true, powerEnableActiveHigh=false
    {8, 25000, 10, true, 9},                 // FrontlightConfig: cool=8, 25kHz, 10-bit, activeHigh=true, warm=9
    NO_AUDIO,
    NO_LEDS,
    NO_FLIP,                                 // Native 800x480 landscape scan
    {41, 42, 40, PIN_UNASSIGNED, PIN_UNASSIGNED, PIN_UNASSIGNED, 1}, // SdmmcPins: 1-bit
    {39, 38, 400000, 0x63, 0, 0, GaugeType::Cw2017},                 // BatteryGaugeConfig
    NO_MIC,
    {39, 38, 400000, 0x51, 0, 0, 0, RtcType::Pcf8563, ImuType::None},// SensorsConfig
    1.2f,                                    // uiScale
    {1},                                     // PowerConfig: latch0=GPIO1
    0,                                       // displayControllerVariant (filled by XteinkDetect)
    {9, 7, 3, 7},                            // ViewableInsets {top, right, bottom, left}
    true                                     // batteryChargeStatusActiveHigh
};
```

*Auto-enabled compile flags for `-DFREEINK_DEVICE_X4PRO=1`:* `FREEINK_DRIVER_SSD1677`, `FREEINK_DRIVER_UC8179`, `FREEINK_DRIVER_UC8279_X4`, `FREEINK_CAP_TOUCH`, `FREEINK_TOUCH_GT911`, `FREEINK_CAP_FRONTLIGHT`, `FREEINK_CAP_WARMLIGHT`, `FREEINK_BATTERY_I2C_GAUGE`, `FREEINK_CAP_RTC`, `FREEINK_SD_SDMMC` (consumer must also pass `-DUSE_BLOCK_DEVICE_INTERFACE=1`, `-DBOARD_HAS_PSRAM`, and optionally `-DFREEINK_CAP_USB_MSC=1` / `-DFREEINK_GT911_INT_WAKE=1`).

### 3.4 Stock 16 MB Dual-OTA Partition Table (Reference)
| Label | Type | Offset | Size | Notes |
|---|---|---|---|---|
| `nvs` | `data/nvs` | `0x009000` | `0x005000` | Contains `hw_calib/screenType` (diagnostics only) |
| `otadata` | `data/ota` | `0x00E000` | `0x002000` | Stock boots `app1` |
| `app0` | `app/ota_0` | `0x010000` | `0x7E0000` | Legacy `ESP32S3_X4_TL` (different pins — ignore!) |
| `app1` | `app/ota_1` | `0x7F0000` | `0x7E0000` | Active `ESP32S3_X4_TL_SSD1677` / `XTEink X4 Pro` |
| `spiffs` | `data/spiffs` | `0xFD0000` | `0x014000` | |
| `coredump` | `data/coredump` | `0xFE4000` | `0x01C000` | |

---

## 4. 24-Pin 0.5 mm EPD FPC Pinout & Mandatory Mainboard Boost Circuit

> **CRITICAL PCB DESIGN REQUIREMENT:** Raw 24-pin 0.5 mm COG SPI e-paper panels (`GDEY0426T82`, `GDEQ0426T82`, `SE0428NQW01-FPC-B`, UC8179/UC8279 panels) integrate the timing controller, RAM, source/gate drivers, and boost *control logic* on-glass, **NOT** the discrete power-switching components or high-voltage reservoir capacitors! The mainboard **MUST** implement the external inductive boost + inverting charge-pump circuit (`L1`, `Q1`, `D1–D3`, `R_ESE`, `R_GDR`, and all HV decoupling capacitors `C_VGH/VGL/VSH1/VSH2/VSL/VCOM/VDD`) directly adjacent to the 24-pin 0.5 mm ZIF connector. Without it, the panel cannot generate `+20 V / -20 V` (`VGH/VGL`) or `+15 V / -15 V` (`VSH/VSL`) and will never develop an image.

### 4.1 Verified 24-Pin 0.5 mm FPC Pinout (Side-by-Side Primary Datasheets)

Verified verbatim against **Good Display `GDEY0426T82` / `GDEQ0426T82` (SSD1677, p. 6 & p. 11)**, **Solomon Systech `SSD1677` (Fig. 13-1, p. 45)**, **Good Display `GDEY075T7` (UC8179, p. 8 & p. 40)**, and **Good Display `DESPI-C02` Rev 1.0 schematic**:

| Pin | GDEY0426T82 / SSD1677 | GDEY075T7 / UC8179 | DESPI-C02 (Universal) | Type | Mainboard Connection & Required Passives |
|---:|---|---|---|---|---|
| **1** | `NC` | `NC` | `NC` | — | **Leave open (do not tie to GND or other NC pins)** |
| **2** | **`GDR`** | **`GDR`** | **`GDR`** | O | Gate of external boost N-MOSFET `Q1` + pull-down `R1` (`1 MΩ` GDEY0426T82/GDEY075T7; `10 kΩ` DESPI-C02) to `GND` |
| **3** | **`RESE`** | **`RESE`** | **`RESE`** | I | Source of `Q1` + current-sense resistor `R_ESE` to `GND` (**`2.2 Ω 1%`** for SSD1677; **`0.47 Ω 1%`** for UC8179/UC8279!) |
| **4** | `NC` | `NC` | `VGL` | — / C | Leave open for SSD1677/UC8179 (DESPI-C02 places optional `4.7 µF/25V` to GND for legacy IL0373 panels — leave **DNP** pad if universal) |
| **5** | **`VSH2`** | **`VSHR`** | `VGH` | C | **`4.7 µF / 25 V`** X5R/X7R capacitor to `GND` (positive source rail 2 / red) |
| **6** | `NC` (`TSCL`) | `TSCL` | `TSCL` | O / NC | External I2C temp sensor clock — leave open (internal temp sensor `0x18=0x80` used) |
| **7** | `NC` (`TSDA`) | `TSDA` | `TSDA` | I/O / NC | External I2C temp sensor data — leave open |
| **8** | **`BS1`** | **`BS1`** | **`BS`** | I | Tie to **`GND`** for **4-wire SPI** (`HIGH` = 3-wire SPI; DESPI-C02 ties via `3 Ω` to GND, direct GND tie on GDEY0426T82/GDEY075T7) |
| **9** | **`BUSY`** | **`BUSY`** (`BUSY_N`) | **`BUSY`** | O | To MCU `EPD_BUSY` (`GPIO6`). **SSD1677: Active-HIGH**; **UC8179/UC8279: Active-LOW** |
| **10** | **`RES#`** | **`RES`** | **`RES`** | I | To MCU `EPD_RST` (`GPIO14`), Active-LOW. (DESPI-C02 adds optional `10 kΩ` pull-up to `3.3V`) |
| **11** | **`D/C#`** | **`D/C`** | **`D/C`** | I | To MCU `EPD_DC` (`GPIO18`), `LOW`=cmd / `HIGH`=data |
| **12** | **`CS#`** | **`CS`** | **`CS`** | I | To MCU `EPD_CS` (`GPIO13`), Active-LOW |
| **13** | **`SCL`** | **`SCL`** | **`SCLK`** | I | To MCU `EPD_SCLK` (`GPIO12`), SPI Mode 0, up to 20 MHz write / 2.5 MHz read |
| **14** | **`SDA`** | **`SDA`** | **`SDI`** | I/O | To MCU `EPD_MOSI` (`GPIO11`), half-duplex readback on UC81xx! |
| **15** | **`VDDIO`** | **`VDDIO`** | **`VDDIO`** | P | **`3.3 V`** (tied to `VCI`). *SSD1677/GDEY0426T82 spec: `2.2 V – 3.6 V`, `VIH >= 0.8·VDDIO` (`2.64 V @ 3.3 V`)!* |
| **16** | **`VCI`** | **`VCI`** | **`VCI`** | P | **`3.3 V`** main panel power (`2.2–3.6 V`). Decouple with **`1 µF / 25 V`** (`C6`) to `GND` close to pin 16 (+ `4.7 µF/25V` at `L1` input) |
| **17** | **`VSS`** | **`VSS`** | **`VSS`** | P | **`GND`** (plus connector mechanical shield tabs to GND) |
| **18** | **`VDD`** | **`VDD`** | **`VDD`** | C | Internal `1.8 V` core regulator output (`1.7–1.9 V`). **`1 µF / 25 V`** (or `>= 6.3 V`) X5R/X7R to `GND`. **NEVER connect to 3.3 V!** |
| **19** | **`VPP`** | **`VPP`** (`OVPP`) | **`VPP`** | P | OTP programming power (`7.5 V`). **Leave open (NC) in normal operation!** |
| **20** | **`VSH1`** | **`VSH1`** | **`VSH`** | C | **`4.7 µF / 25 V`** X5R/X7R to `GND` (positive source rail, typ `+15 V`) |
| **21** | **`VGH`** (`PREVGH`) | **`VGH`** (`PREVGH`) | **`PREVGH`** | P / C | **Boost positive HV input (`~+20 V`)!** Connect directly to **`D3` Cathode** + **`4.7 µF / 25 V`** (`C5`) to `GND` |
| **22** | **`VSL`** | **`VSL`** | **`VSL`** | C | **`4.7 µF / 25 V`** X5R/X7R to `GND` (negative source rail, typ `-15 V`) |
| **23** | **`VGL`** (`PREVGL`) | **`VGL`** (`PREVGL`) | **`PREVGL`** | P / C | **Charge-pump negative HV input (`~-20 V`)!** Connect directly to **`D1` Anode** + **`4.7 µF / 25 V`** (`C11`) to `GND` |
| **24** | **`VCOM`** | **`VCOM`** | **`VCOM`** | C | **`1 µF / 25 V` X7R** (`1 µF / 50 V` on DESPI-C02) to `GND` (common plane, typ `-2.0 V`) |

> **Key verification note:** `GDEY0426T82` (SSD1677) and `GDEY075T7` (UC8179) are **100% pin-for-pin identical across all 24 pins**! The **only** circuit differences between SSD1677 and UC8179 reference schematics are **`R_ESE`** (`2.2 Ω` vs `0.47 Ω`) and **`L1`** (`47 µH` vs `10 µH`).

### 4.2 Exact External Boost & Negative Charge-Pump Schematic (Verified Netlist)

```text
                                         D1 (MBR0530)
                                    +--------|<--------+-------> PREVGL (FPC Pin 23, ~-20V)
                                    |     K      A     |            |
                                    |  (node CP_NEG)   |          [C11] 4.7uF/25V
                                    |                  |            |
                                 [C3] 4.7uF/25V      D2 (MBR0530)  GND
                                    |             A -->|K--- GND
                                    |
  3.3V (VCI) ---+---[ L1 ]----------+--------|>--------+-------> PREVGH (FPC Pin 21, ~+20V)
                |   47uH (SSD)      |     A  D3   K    |            |
                |   10uH (UC)    (node SW)  (MBR0530)  |          [C5] 4.7uF/25V
              [C4]                  |                  |            |
            4.7uF/25V             +-+ D                |           GND
                |                 |                    |
               GND    GDR (Pin 2)-+G  Q1 (Si1308EDL /  |
                           |      |       Si1304BDL)   |
                         [R1]     +-+ S                |
                          1M        |                  |
                           |        +-----> RESE (FPC Pin 3)
                          GND       |
                                  [R2 = R_ESE]
                                   2.2 Ohm 1% (SSD1677)
                                   0.47 Ohm 1% (UC8179/UC8279)
                                    |
                                   GND
```

**How the negative rail works (verify diode polarities carefully!):**
- `D3` (to `PREVGH` / Pin 21): **Anode** = `SW`, **Cathode** = `PREVGH`. Standard boost rectifier (+20 V).
- `C3` (flying cap): Connected between `SW` and `CP_NEG`.
- `D2` (clamp to GND): **Anode** = `CP_NEG`, **Cathode** = `GND`. When `SW` flies to `+20 V`, `D2` clamps `CP_NEG` to `+Vf` (~0.35 V), charging `C3` to `~+20 V`.
- `D1` (to `PREVGL` / Pin 23): **Anode** = `PREVGL`, **Cathode** = `CP_NEG`. When `Q1` pulls `SW` to `0 V`, `CP_NEG` is driven to `-20 V`, pulling charge out of `C11` through `D1` so `PREVGL` charges to `~-20 V`.
- *(Cross-checked verbatim against GDEY0426T82 Fig. 8.2, SSD1677 Fig. 13-1, GDEY075T7 Sec. 11, DESPI-C02 v1.0, and Adafruit MagTag Rev D Eagle XML netlist!)*

### 4.3 Verified Reference BOM Comparison & Dual-Controller PCB Recommendation

| Ref | Good Display `GDEY0426T82` (SSD1677) | Solomon `SSD1677` Table 13-1 | Good Display `GDEY075T7` (UC8179) | Good Display `DESPI-C02` (Universal) | Recommended PCB Choice (Baochip / X4 Pro) |
|---|---|---|---|---|---|
| **`L1`** | **`47 µH`**, `Io ≥ 500 mA` (`NR3015`, 3×3×1.5 mm) | **`47 µH`** (`CDRH2D18/LDNP-470NC`) | **`10 µH`**, `1 A` | **`10 µH`**, `1 A` | **`47 µH`** (`NR3015` / `Isat ≥ 500 mA`) for dedicated SSD1677 (`GDEY0426T82`), or **`10 µH 1 A`** (`NR3015`) if using DESPI-C02 universal topology for SSD+UC panels (verify startup with `0x0C` soft-start). |
| **`Q1`** | **`Si1308EDL`** (`Vds ≥ 30V`, `Vgs(th) ≤ 1.5V`, `Rds(on) ≤ 400 mΩ`) | **`Si1304BDL`** | **`Si1308EDL`** | **`Si1308EDL`** | **`Si1308EDL`** (SC-70-3) or **`Si1304BDL`** / **`IRLML0100`** / **`DMG2302U`** (`Vds ≥ 30V, Vgs(th) ≤ 1.5V, Rds(on) ≤ 400 mΩ`) |
| **`D1–D3`** | **`MBR0530`** (`VR ≥ 30V`, `Io ≥ 500mA`, `Vf ≤ 430mV`) | **`MBR0530`** | **`MBR0530`** | **`MBR0530`** | **`MBR0530`** or **`B5819W`** / **`MBR0540`** (30–40 V, ≥0.5 A Schottky, SOD-123) |
| **`R2` (`R_ESE`)** | **`2.2 Ω`**, `1%`, `0603/0805`, `≥0.05 W` | **`2.2 Ω`**, `1%`, `0805` | **`0.47 Ω`**, `1%`, `0603/0805` | Switchable **`0.47 Ω`** (UC) / **`3 Ω`** (SSD) | **Place 2-position solder jumper / dual-0603 footprint (`2.2 Ω 1%` default for SSD1677, `0.47 Ω 1%` option for UC8179/UC8279)!** |
| **`R1` (`GDR` PD)** | **`1 MΩ`**, `1%`, `0603` | *(omitted)* | **`1 MΩ`**, `0603` | **`10 kΩ`** | **`100 kΩ – 1 MΩ`** (`0603`) to prevent floating gate during MCU reset |
| **`C_VGH, C_VGL, C_CP, C_VCI_IN, C_VSH1, C_VSH2, C_VSL`** | **`4.7 µF / 25 V`** (×7 caps: `C2,C3,C4,C5,C9,C10,C11`), `0603/0805`, X5R/X7R | **`4.7 µF / 25 V`** (×6 caps `C2–C7`), `0805`, X5R/X7R | **`4.7 µF / 25 V`** (×7 caps) | **`4.7 µF / 25 V`** (×6–7 caps) | **`4.7 µF / 25 V` (or 35–50 V)** X5R/X7R **`0805`** (use 0805 for lower DC-bias derating at ±20 V!) |
| **`C_VCOM`** | **`1 µF / 25 V`**, `0603/0805`, X5R/X7R | **`1 µF / 25 V`**, `0805`, **X7R** | **`1 µF / 25 V`** | **`1 µF / 50 V`** | **`1 µF / 25–50 V` X7R `0603/0805`** |
| **`C_VCI, C_VDD`** | **`1 µF / 25 V`** (×2 caps `C6,C7`) | **`1 µF / 6 V`** (×2 caps `C0,C1`), `0603` | **`1 µF / 25 V`** (×2 caps) | **`1 µF / 50 V`** (×2 caps) | **`1 µF / 16–25 V` X7R `0603`** |
| **`P1` (ZIF)** | **24-pin, 0.5 mm pitch** ZIF FPC socket | 24-pin, 0.5 mm ZIF | 24-pin, 0.5 mm ZIF | 24-pin, 0.5 mm ZIF | Verify **bottom-contact vs top-contact** mating orientation against panel FPC fold direction! |

### 4.4 Panel Electrical & SPI Timing Ground Truth (`GDEY0426T82` pp. 7–9)
- **Supply:** `VCI = 2.2–3.6 V` (typ `3.3 V`), `VDDIO = VCI`, `VIH ≥ 0.8·VDDIO`, `VIL ≤ 0.2·VDDIO`, `VOH ≥ 0.9·VDDIO`, `VOL ≤ 0.1·VDDIO`.
- **Internal regulated rails (typ @ 25°C):** `VGH = +20.0 V (±0.5 V)`, `VGL = -20.0 V (±0.5 V)`, `VSH = +15 V`, `VSL = -15 V`, `VCOM = -2.0 V`.
- **Current draw (`VCI=3.3V`):** Operating typ **`8.0 mA`** (`26.4 mW`), Sleep (DC/DC off, RAM retain) **`40 µA`** typ / `70 µA` max, Deep Sleep (`0x10=0x03`, VDD off) **`2 µA`** typ / `6 µA` max.
- **SPI AC Timing (`VDDIO=2.2–3.7V`):**
  - **Write mode:** `fSCL_max = 20 MHz` (`tSCLCYC ≥ 50 ns`, `tSCLHIGH/LOW ≥ 25 ns`, `tCSSU ≥ 20 ns`, `tCSHLD ≥ 20 ns`, `tCSHIGH ≥ 100 ns`, `tSISU ≥ 10 ns`, `tSIHLD ≥ 40 ns`).
  - **Read mode (half-duplex on SDA):** `fSCL_max = 2.5 MHz` (`tSCLHIGH/LOW ≥ 180 ns`, `tCSSU ≥ 100 ns`, `tCSHLD ≥ 50 ns`, `tCSHIGH ≥ 250 ns`, `tSOSU ≈ 50 ns`).
- **PCB Layout Rules:** Keep the switching loop `C4 → L1 → Q1 → R_ESE → GND` and `SW → D3/C3 → D1/D2 → C5/C11` ultra-compact directly next to pins `2–3` and `20–24` of `P1`. Use solid ground return under the boost stage, keep `SW` away from `I2C (SDA/SCL)`, `GT911`, and `SDMMC` traces, and use ≥25 V X7R/X5R 0805 capacitors on ±20 V rails so capacitance doesn't collapse under DC bias.

---

## 5. Display Bus & Multi-Controller Runtime Auto-Detection

### 5.1 `EpdBus.cpp` Specifications
- **SPI Config:** `SPISettings(spiHz, MSBFIRST, SPI_MODE0)`.
  - X4 Pro default: **`16 MHz`** (`XTEINK_DISPLAY_SPI_HZ = 16000000`, `80 MHz APB / 5`). Older stock X4 Pro firmware used `5 MHz`.
  - Write-only hardware SPI (`spiMiso = -1`). Half-duplex readback (`readHalfDuplex`) calls `SPI.end()`, bit-bangs 8 command bits with `DC=LOW, CS=LOW` (`2 µs` half-period ≈ `250 kHz`), switches `MOSI` to `INPUT_PULLUP` with `DC=HIGH`, clocks `len` bytes sampling `MOSI` while `SCLK=HIGH`, de-asserts `CS=HIGH`, and calls `SPI.begin()` again.
- **Hardware Reset (`EpdBus::reset(extraSettleMs)`):**
  - `RST = HIGH`, `delay(10)` → `RST = LOW`, `delay(10)` → `RST = HIGH`, `delay(10)` → if `extraSettleMs > 0`, `delay(extraSettleMs)`.
  - **SSD1677:** `extraSettleMs = 0` (10/10/10 ms).
  - **UC8179 & UC8279:** `extraSettleMs = 50` (10/10/60 ms total post-low settle).
- **BUSY Polarities (`BusyPolarity` enum):**
  - `ActiveHigh` (**SSD1677**): busy while `BUSY == HIGH`; `waitBusy()` polls `1 ms` (timeout `30 s`). `waitRefreshComplete()` gives a `20 ms` grace loop (polling `200 µs` or armed `CHANGE` ISR) before sleeping on `BUSY == LOW`.
  - `UcIdleHigh` (**UC8179 / UC8279 X4 Pro**): busy while `BUSY_N == LOW`; `waitBusy()` executes `delay(1)` (1 RTOS tick) then polls until `BUSY_N == HIGH` with **no fixed timeout** (issuing commands while `BUSY_N == LOW` drops plane/LUT writes). `waitRefreshComplete()` delegates directly to level-based `waitBusy(UcIdleHigh)`.
  - *(Other boards: `ActiveLow` = ED2208, `X3TwoPhase` = UC8253, `ActiveLowReady` = SSD2677.)*

### 5.2 Boot Auto-Detection (`XteinkDetect::applyXteinkDisplayController()`)
Run **before** `FreeInkDisplay::begin()`. Determines whether the attached 24-pin 800×480 panel is **SSD1677** (default), **UC8179**, or **UC8279**. OEM NVS `hw_calib/screenType` (`1/0x0B`=UC8179, `2/0x0C`=UC8279, `3`=SSD1677) is **logged for diagnostics only** and never trusted.

**Exact Bit-Banged Probe Sequence (`XteinkDetect.cpp:41–368`):**
- Bit-bang clock half-period `epdClockDelay() = 1 µs` (~`500 kHz`).
- `epdCmdRead(cmd, out, len)`: `MOSI=OUTPUT`, `DC=LOW`, `CS=LOW`, shift out 8-bit `cmd` MSB-first (clock `HIGH→LOW`), `DC=HIGH`, `MOSI=INPUT_PULLUP`, clock in `len` bytes sampling `MOSI` while `SCLK=LOW` then pulsing `SCLK HIGH→LOW`, `CS=HIGH`, `MOSI=OUTPUT`.
- **Pass 1 (fast screen):** release deep-sleep hold (`gpio_hold_dis(rst)`), `RST HIGH 2 ms → LOW 1 ms → HIGH`, `delay(30)`, read 1 byte of **`FLG (0x71)`**, read 5 bytes of **`VER (0x70)`**.
- **`delay(2)`.**
- **Pass 2 (confirm):** `rstLowMs = 50 ms` if Pass 1 matched UC81xx OR matched a stock panel ID (otherwise `1 ms`), `delay(30)`, read `FLG (0x71)` + 5 bytes of `VER (0x70)`.
- **Decision Criteria:**
  1. **Standard UC81xx signature:** Both passes have `flg != 0x00 && flg != 0xFF && (flg & 0x01) == 0x01` (bit 0 `BUSY_N` idle), `ver[0..4]` is **non-uniform** (not all 5 bytes identical — rules out floating `00` or `FF`), AND `memcmp(ver1, ver2, 5) == 0`. *(Field example: X4 Pro UC8179 returned `VER = 00 00 01 FF FF`, `FLG = 0x13`.)*
  2. **Stock-ID match (no FLG required):** `ver1 == ver2`, `ver[0] == 0x00`, `ver[1] == 0x00`, and `ver[2]` is in the stock panel table below.
  3. **Blank-VER fallback (UC8279d with `VER = FF FF FF FF FF` and `flgDriven`):** Read 49 bytes via **`RMTP (0xA2)`** (1 dummy byte + 48 bytes `MTP[0x000..0x02F]`). Confirmed if `mtp[0] == 0xA5` (programmed MTP refresh key) OR non-uniform 48-byte dump repeats byte-for-byte on a second `0xA2` read.
  4. **Otherwise:** SSD1677 does not respond to `0x70`/`0x71` (floating `0xFF`/`0x00`), so probe returns `PrimaryAssumed` and keeps **`DisplayController::SSD1677`**.
- Release all probe pins (`CS = INPUT_PULLUP`, `SCLK/MOSI/DC/RST = INPUT`) after probing.

**VER Byte 2 (`LUT_VER`) Controller Dispatch Table (`XteinkDetect.cpp:129–132, 531–551`):**

| `VER[2]` (`LUT_VER`) | Panel Batch | Selected Driver | Notes |
|---|---|---|---|
| `0x01` | QY 4.28" | **`UC8179`** (`Uc8179Driver`) | Confirmed field unit (`VER = 00 00 01 FF FF`, `FLG = 0x13`) |
| `0x40` | BOE 4.28" | **`UC8179`** (`Uc8179Driver`) | Xteink Nov 2026 spec; OTP B/W waveforms |
| `0x02`, `0x03` | QY 4.28" | **`UC8279`** (`Uc8279X4Driver`) | Uses `kXtfAa02` AA bank, `kX4ProImage` packet |
| `0x41`, `0x42` | BOE 4.28" D / E | **`UC8279`** (`Uc8279X4Driver`) | Uses ZHX AA bank (`kXtfAa68`) |
| `0x67` | UC8279 OTP-only | **`UC8279`** (`Uc8279X4Driver`) | No overlay AA; X4 Pro uses `kX4ProImage` for images |
| `0x68`, `0x69` | ZHX 4.28" / 4.42" | **`UC8279`** (`Uc8279X4Driver`) | Uses `kXtfAa68` AA bank, `kX4ProImage` packet |
| *(Any other confirmed UC81xx)* | Unlisted UltraChip | **`UC8179`** (`Uc8179Driver`) | Fallback for confirmed UC81xx |
| *(No UC81xx response)* | Original X4 Pro batch | **`SSD1677`** (`Ssd1677Driver`) | Default (`GDEQ0426T82` / `GDEY0426T82` class) |

---

## 6. Display Driver Specifications (Verbatim Commands & Sequences)

### 6.1 SSD1677 Driver (`Ssd1677Driver.cpp`)
- **Geometry:** `800 × 480` landscape (`100` bytes/row, `48,000` bytes/plane; 1 bpp MSB-first, `1 = white`, `0 = black`).
- **BUSY:** `BusyPolarity::ActiveHigh` (`HIGH = busy`, `LOW = idle`).
- **SPI:** `16 MHz`, Mode 0, MSBFIRST.

#### Command Table
| Hex | Command | Payload / Purpose |
|---|---|---|
| `0x01` | `DRIVER_OUTPUT_CONTROL` | 3 B: `[(H-1)&0xFF, (H-1)>>8, scan]` → `0xDF, 0x01, 0x02` (`MUX=480`, `SM=1` interlaced, `TB=0`; OR `0x01` for `mirrorY`) |
| `0x03` | `GATE_VOLTAGE` (`VGH`) | 1 B (custom LUT tail byte 105: `0x17`) |
| `0x04` | `SOURCE_VOLTAGE` (`VSH1/VSH2/VSL`) | 3 B (custom LUT tail bytes 106–108: `0x41, 0xA8, 0x32`) |
| `0x0C` | `BOOSTER_SOFT_START` | 5 B: `0xAE, 0xC7, 0xC3, 0xC0, 0x80` |
| `0x10` | `DEEP_SLEEP` | 1 B: **`0x03`** (Mode 2, discards RAM; `0x01` retains RAM) |
| `0x11` | `DATA_ENTRY_MODE` | 1 B: **`0x01`** (X-inc, Y-dec; `0x00` for `mirrorX`) |
| `0x12` | `SOFT_RESET` | 0 B — **MUST follow with fixed `delay(10)` then `waitBusy()`** |
| `0x18` | `TEMP_SENSOR_CONTROL` | 1 B: **`0x80`** (internal temperature sensor) |
| `0x1A` | `WRITE_TEMP` | 1 B: **`0x5A`** (forced temp for HALF refresh) |
| `0x20` | `MASTER_ACTIVATION` | 0 B — triggers display update / power sequence |
| `0x21` | `DISPLAY_UPDATE_CTRL1` | 1 B: **`0x00`** (`CTRL1_NORMAL`, differential Fast/Gray) or **`0x40`** (`CTRL1_BYPASS_RED`, Full/Half) |
| `0x22` | `DISPLAY_UPDATE_CTRL2` | 1 B: Sequence control (see table below) |
| `0x24` | `WRITE_RAM_BW` | `48,000` B — **NEW** B/W plane (or Grayscale LSB) |
| `0x26` | `WRITE_RAM_RED` | `48,000` B — **OLD** differential baseline plane (or Grayscale MSB) |
| `0x2C` | `WRITE_VCOM` | 1 B (custom LUT tail byte 109: `0x30` gray / `0x08` or `0x28` text AA) |
| `0x32` | `WRITE_LUT` | `105` B (50 B VS + 50 B TP/RP + 5 B frame rate) |
| `0x3C` | `BORDER_WAVEFORM` | 1 B: `0x80` (init/VCOM hold/sleep) or **`0xC0`** (X4 Pro Full/Half/Fast/Gray active border) |
| `0x44` | `SET_RAM_X_RANGE` | 4 B: `[xStart_L, xStart_H, xEnd_L, xEnd_H]` (pixel coords `0..799`, NOT bytes!) |
| `0x45` | `SET_RAM_Y_RANGE` | 4 B: `[yHi_L, yHi_H, yLo_L, yLo_H]` (Y-decrementing: `479..0`) |
| `0x46` | `AUTO_WRITE_BW_RAM` | 1 B: `0xF7` (auto-fill white) + `waitBusy()` |
| `0x47` | `AUTO_WRITE_RED_RAM` | 1 B: `0xF7` (auto-fill white) + `waitBusy()` |
| `0x4E` | `SET_RAM_X_COUNTER` | 2 B: `[xStart_L, xStart_H]` |
| `0x4F` | `SET_RAM_Y_COUNTER` | 2 B: `[yHi_L, yHi_H]` |

#### Boot Init Sequence (`Ssd1677Driver::initController`)
1. `bus.reset()` (`HIGH 10ms → LOW 10ms → HIGH 10ms`)
2. `0x12` (`SOFT_RESET`) → **`delay(10)`** (mandatory fixed wait before BUSY rises) → `waitBusy()`
3. `0x18` ← `0x80` (internal temp sensor)
4. `0x0C` ← `0xAE, 0xC7, 0xC3, 0xC0, 0x80` (booster soft-start)
5. `0x01` ← `0xDF, 0x01, 0x02` (480 gates, SM=1, TB=0)
6. `0x3C` ← `0x80` (border waveform)
7. `setRamArea(0, 0, 800, 480)`: `0x11 ← 0x01`; `0x44 ← 00 00 1F 03`; `0x45 ← DF 01 00 00`; `0x4E ← 00 00`; `0x4F ← DF 01` *(note: gates are physically inverted, so window `(x, y, w, h)` maps `y' = 480 - y - h` and writes `y'+h-1` down to `y'`)*
8. `0x46 ← 0xF7` → `waitBusy()`; `0x47 ← 0xF7` → `waitBusy()`

#### Refresh & Power Control Modes (`0x21` / `0x22` / `0x3C`)
| Mode | `0x3C` Border | `0x1A` Temp | `0x21` CTRL1 | `0x22` CTRL2 | RAM Writes | Behavior / Duration |
|---|---|---|---|---|---|---|
| **Full (GC)** | `0xC0` | *(sensor)* | `0x40` (BYPASS_RED) | **`0xF7`** | `0x24 = fb`, `0x26 = fb` | Full OTP clean, self-powers off (`~1800 ms`) |
| **Half (Fast Clean)** | `0xC0` | **`0x5A`** | `0x40` (BYPASS_RED) | **`0xD7`** | `0x24 = fb`, `0x26 = fb` | Warmed single-pass clean, self-powers off |
| **Fast (Partial/DU)** | `0xC0` | *(sensor)* | `0x00` (NORMAL) | **`0xFC`** *(or `0x1C` opt-in)* | `0x24 = new`, `0x26 = old` | Differential DU (`~500 ms`); `0xFC` leaves analog ON (requires explicit `powerOffController` on `turnOff`). *Older X4 Pro FW used `0xC7`.* |
| **Stock Page Turn (`turnRefresh`)** | `0xC0` | — | `0x00` | `0xB8`/`0xF8` → zero 10 B LUT0 → **`0xCC`** | `0x24 = new & ~old`, `0x26 = old & ~new` | Drives only changed pixels; held pixels get zero drive (prevents charge buildup) |
| **Grayscale Overlay / Factory Absolute** | `0xC0` | — | `0x00` | **`0xCC`** (`+0x03` if `turnOff`) | 110 B LUT (`0x32/0x03/0x04/0x2C`), `0x24=LSB`, `0x26=MSB` (complemented in Absolute mode!) | `lut_grayscale` (overlay) or `lut_factory_quality` (50-frame absolute, `FR=0x22`, `VCOM=0x30`). Measured levels: **`[0, 89, 204, 255]`**. |
| **One-Pass Text AA** | `0xC0` | — | `0x00` | `0xC0` (powerOn) → **`0xCC`** | `kTextSsd1677Normal/First/Periodic/Clean` (110 B) | Stock 26120902 4-waveform reader policy |
| **Power-On** | — | — | — | **`0xC0`** (`0x20` + waitBusy) | — | `CLOCK_ON | ANALOG_ON` |
| **Power-Off** | **`0x80`** | — | — | **`0x03`** (`0x20` + `delay(200)` + waitBusy) | — | `ANALOG_OFF | CLOCK_OFF` |
| **Deep Sleep** | `0x80` | — | — | `powerOffController()` then `0x10 ← 0x03` | — | Mode 2 (RAM discarded; hardware reset required to wake) |

---

### 6.2 UC8179 Driver (`Uc8179Driver.cpp`)
- **Geometry:** Visible `800 × 480`, **addressed `800 × 600` (`tresHeight = 600`)** — every plane write streams 480 visible rows **bottom-up (`y = 479 → 0`)** followed by **120 rows of `0xFF` (white) padding** in a single CS-low burst!
- **BUSY:** `BusyPolarity::UcIdleHigh` (`LOW = busy`, `HIGH = idle`).
- **SPI:** `16 MHz`, Mode 0, MSBFIRST.

#### Command Table & S3 Stock (`X4 Pro`) Init Sequence
| Hex | Command | X4 Pro (`_s3Stock = true`) Value | Notes |
|---|---|---|---|
| `0x00` | `PSR` (Panel Setting) | Init/Custom-LUT: **`0x3F, 0x48`** (`REG=1`); OTP B/W: **`0x1F, 0x48`** (`REG=0`) | `0x3F = 0x3B | SHL` (KW mode, SHL=1). *(Non-S3 default `psr1=0x0A`.)* |
| `0x02` | `POF` (Power Off) | 0 B + `waitBusy()` | |
| `0x03` | `PFS` (Power Off Seq) | **`0x00`** (S3 stock; default `0x20`) | Re-asserted on Fast refresh |
| `0x04` | `PON` (Power On) | 0 B + `waitBusy()` | Follow with `0x82` VCOM_DC write |
| `0x06` | `BTST` (Booster Soft Start) | **`0x25, 0x25, 0x3C, 0x25`** | 4 bytes |
| `0x07` | `DSLP` (Deep Sleep) | **`0xA5`** (after `POF`) | Check code `0xA5` |
| `0x10` | `DTM1` (OLD plane / AA plane0) | `60,000` B (`800×600/8`, 120 pad rows `0xFF`) | Synced to displayed frame in `displayFinish()` |
| `0x12` | `DRF` (Display Refresh) | 0 B + confirm `BUSY_N` drops (`≤50 ms`) + `waitRefreshComplete()` | |
| `0x13` | `DTM2` (NEW plane / AA plane1) | `60,000` B (`800×600/8`, 120 pad rows `0xFF`) | |
| `0x20..0x24` | `LUTC / LUTWW / LUTKW / LUTWK / LUTKK` | **`42` bytes each** (`GRAY_LUT_LEN = 42`) | Used only when `PSR REG=1` (AA, pre-BW, text AA, direct gray) |
| `0x30` | `PLL` (Frame Rate) | **`0x06`** (`50 Hz`; `0x05` = `40 Hz` for slow image gray) | Written during S3 stock init |
| `0x50` | `CDI` (VCOM & Data Interval) | **2 bytes:** Active **`0x29, 0x07`**, Idle **`0xA9, 0x07`** | Restored to `0xA9, 0x07` after every B/W `DRF` |
| `0x61` | `TRES` (Resolution) | **`0x03, 0x20, 0x02, 0x58`** (`800 × 600` BE) | Required for OTP 600-gate timing |
| `0x65` | `GSST` (Gate/Source Start) | **`0x00, 0x00, 0x00, 0x00`** | 4 zero bytes |
| `0x80` / `0x81` / `0x82` | `AMV` / `VV` / `VDCS` | `0x80←0x11` (~9.4 s auto-measure) → half-duplex read `0x81`; `0x82` ← **`0x14`** (fallback or NVS 3-sample median) | Written after `PON` |
| `0x90` / `0x91` / `0x92` | `PTL` / `PTIN` / `PTOUT` | `PTL`: 9 B `[xS_H, xS_L, xE_H, xE_L|7, yS_H, yS_L, yE_H, yE_L, 0x01]` | Fast B/W issues `PTIN` (no `0x90` needed on UC8179) → `DRF` → `PTOUT` |
| `0xE0` | `CCSET` | **`0x02`** | Written per refresh |
| `0xE1` | `GATE_SCAN` | **`0x02`** | Written at init & Fast refresh |
| `0xE3` | `PWS` (Power Save) | **`0x22`** | VCOM 2 lines, source 2×660 ns |
| `0xE5` | `TSSET` (Forced Temp) | Full: **`0x1E`**, Fast/Partial: **`0x5A`** | **Critical:** `0x5A` selects short DU OTP frame count |

#### Refresh Flows (`Uc8179Driver`)
- **Init:** `bus.reset(50)` → `PSR(3F,48)` → `TRES(03 20 02 58)` → `GSST(00 00 00 00)` → `PFS(00)` → `PLL(06)` → `BTST(25 25 3C 25)` → `E1(02)` → `E3(22)`.
- **Full/Half (OTP GC):** `DTM2 ← fb`, `DTM1 ← fill(0xFF, 600×100)` → `CDI(29,07)` → `CCSET(02)` → `TSSET(1E)` → `PSR(1F,48)` (`REG=0`) → `PON` (+ `VDCS 0x14`) → `DRF` → wait `BUSY_N=HIGH` → `CDI(A9,07)` → `DTM1 ← fb` (sync OLD plane) → optional `POF`.
- **Fast (OTP DU / Reader Turn):** `DTM2 ← fb` (OLD plane already in `DTM1`) → `CDI(29,07)` → `CCSET(02)` → `TSSET(5A)` → `PSR(1F,48)` (or `3F,48` + `kGrayPreBwMid` with no-drive held-black `0x24` for reader turns) → `PFS(00)` → `E1(02)` → `PON` → `PTIN (0x91)` → `DRF` → wait `BUSY_N=HIGH` → `PTOUT (0x92)` → `CDI(A9,07)` → `DTM1 ← fb`.
- **Grayscale / AA:** Uses 5×42-byte tables (`kGrayLuts` with shortened `kDarkGrayLut` on `0x23`), absolute selectors `DTM1 = base | maskLsb`, `DTM2 = plane0 ^ maskMsb`, `PSR=0x3F`, `CDI=0x29,07`, leaves panel powered (`_isScreenOn=true`), restores `DTM1=DTM2=base`. Subsequent Fast B/W uses non-flashing `kGrayPreBwMid` (`PTIN + PTL(800×480)`). Measured gray levels: **`[0, 60, 179, 255]`**.

---

### 6.3 UC8279 Driver — X4 Pro 800×480 (`Uc8279X4Driver.cpp`) vs X3 (`Uc8279Driver.cpp`)

> **CRITICAL DISTINCTION:** `Uc8279Driver.cpp` is for the **X3** (`792×528` blank-MTP UC8279d). The **X4 Pro** UC8279 batches (`VER[2] ∈ {0x02, 0x03, 0x41, 0x42, 0x67, 0x68, 0x69}`) use **`Uc8279X4Driver.cpp`**, which has **six critical protocol differences** from UC8179:

1. **`PSR` MUST be rewritten AFTER `PON` (between `PON` and `DRF`):** `PON (0x04)` reloads MTP defaults and wipes an earlier `PSR` write! S3 stock uses `PSR = 0x37, 0x48` (`REG=1`, `SHL=1`) or `0x17, 0x48` (`REG=0` OTP B/W).
2. **Single-byte `CDI (0x50)`:** **1 byte only** (not 2 bytes like UC8179!): **`0x97`** for Full/GC and every AA pass; **`0xD7`** for Fast/Partial and normal text AA.
3. **`120`-gate visible offset (`gateOffset = 120` in 600-gate scan, forward row order):** `streamPlane()` emits **`120` rows of `0xFF`** → **`480` visible rows in forward order (`y = 0 → 479`)** → `0` trailing rows (`120 + 480 = 600` total gates, `60,000` bytes).
4. **Mandatory `PTL (0x90)` window with `PTIN (0x91)`:** Issuing `PTIN` without `PTL` causes UC8279 to scan `~443 ms` and develop **nothing**! Window Y coordinates MUST include `+120` gate offset (`yStart = 120 + yTop`, `yEnd = 120 + yBot`, 9 bytes `[xS_H, xS_L&0xF8, xE_H, xE_L|7, yS_H, yS_L, yE_H, yE_L, 0x01]`).
5. **`PLL (0x30)` & `PWR/BTST`:** Init sends `PSR(37,48)` → `TRES(03 20 02 58)` → `GSST(00 00 00 00)` → `PFS(00)` → `PLL(0x09)` (S3 stock; default `0x0E`; omitted on X4C) → `E1(02)`. `PWR`/`BTST` stay panel-MTP programmed (not written at init).
6. **49-byte AA LUTs + Bitwise-Inverted AA Planes:**
   - AA LUTs (`0x20..0x24`) are **49 bytes** each (`kXtfAa02` for QY `0x02/0x03`, `kXtfAa68` for ZHX `0x68/0x69` & BOE `0x41/0x42`), and AA planes are streamed **bitwise-inverted (`~b`)**.
   - Pre-BW transition (`kXtfPreBwMid`) uses **42-byte** tables (`0x20..0x24`) with `PTIN + PTL(+120 offset)` + `CDI=0xD7`.
   - Image quality pass (`kX4ProImage`, 254 B for `0x02/0x03/0x67..0x69`): 9-byte header (`PLL=byte0`, `0x01←0x17 + bytes[1..4]`, `0x2A←bytes[6..8]`, `VDCS 0x82←byte5`) + 5×49 B LUTs written in swapped register order `{0x20, 0x21, 0x23, 0x22, 0x24}`. Measured gray levels: **`[0, 43, 125, 255]`**.
   - One-pass text AA sends `0x2A ← 00 00 00`, 5×49 B LUTs (`kTextUc8279Normal/First/Periodic/Clean`), and `0x11` (`DSP` Data Stop) after each `DTM1`/`DTM2` upload.

*(X3 `Uc8279Driver.cpp` summary for contrast: `792×528` = 99 B/row, blank MTP requiring full `kUc8279X3_Init` script with explicit `PWR`/`VDCS`, Y-flipped `sendPlaneFlipped`, `0x11 DSP` after every plane, `PTIN + PTL(792×528)` required on every refresh, 42 B B/W GC/DU + 49 B XTH4/XTF_AA banks.)*

---

## 7. Capacitive Touch & Input Subsystem (`InputManager.cpp`)

### 7.1 GT911 Power-Up, Reset & I2C Address-Strap Sequence (`beginGt911`)
1. **Power Rail Enable (CRITICAL):** Ensure `GPIO1` (`power.latch0`) is `HIGH`. Then release sleep hold on `GPIO2`, set `OUTPUT`, drive **`LOW`** (`powerEnableActiveHigh = false`), and **`delay(50)`**. *(With `GPIO2=HIGH` or `GPIO1=LOW`, the GT911 is unpowered and never ACKs.)*
2. **I2C Init:** `Wire.begin(SDA=39, SCL=38, 400000)`, `Wire.setTimeOut(10)`.
3. **Exact Reset + INT Address-Strap Dance (`resetWithIntLevel(level)`):**
   - `INT (GPIO10) = OUTPUT`, `RST (GPIO4) = OUTPUT`
   - Drive `RST = LOW`, `INT = level` (`LOW` selects **`0x5D`**; `HIGH` selects **`0x14`**)
   - **`delay(10)`** ms
   - Drive `RST = HIGH` (INT latched on RST rising edge)
   - **`delay(10)`** ms
   - Re-write `INT = level`
   - **`delay(50)`** ms (allows GT911 internal config self-load — too-short delays leave config registers zeroed and panel dead!)
   - Set `INT = INPUT` (float)
   - **`delay(50)`** ms
4. **Probe Sequence:** Run `resetWithIntLevel(LOW)` → probe `0x5D`, then `0x14`. If neither ACKs, run `resetWithIntLevel(HIGH)` → probe `0x5D`, then `0x14`.
5. **No Host Config Upload:** The X4 Pro GT911 self-loads its calibrated config from internal flash on reset.

### 7.2 GT911 Register Map (16-bit Big-Endian Register Addresses)

| Register | Size | R/W | Description |
|---|---:|---|---|
| `0x8040` | 1 B | R/W | Command (`0x00`=read coords, `0x05`=sleep) |
| `0x8047..0x80FE` | 184 B | R/W | Configuration table (`0x8047`=Config_Version, `0x8048..0x8049`=X_Max LE `480`, `0x804A..0x804B`=Y_Max LE `800`, `0x804C`=Touch_Number `5`) |
| **`0x804D`** | 1 B | R/W | **`Module_Switch1`**: bits `[1:0]` = INT trigger mode (`0x00`=rising edge, `0x01`=falling edge, **`0x02`=low-level hold**, `0x03`=high-level hold) |
| **`0x80FF`** | 1 B | R/W | **`Config_Chksum`**: 8-bit two's-complement checksum (`(uint8_t)(sum(0x8047..0x80FE) + reg[0x80FF]) == 0`) |
| **`0x8100`** | 1 B | R/W | **`Config_Fresh`**: write `0x01` to apply config table; GT911 clears to `0x00` once consumed |
| **`0x8140..0x8143`** | 4 B | R | **Product ID**: ASCII `"911\0"` (`0x39, 0x31, 0x31, 0x00`); `0x8144..0x8145`=FW ver, `0x8146..0x8147`=X_res, `0x8148..0x8149`=Y_res |
| **`0x814E`** | 1 B | R/W | **Buffer Status**: `bit 7 (0x80)` = buffer ready; **`bit 4 (0x10)` = `HaveKey` (capacitive Home key down)**; `bits [3:0]` = contact count (`0..5`). **Host MUST write `0x00` after every read** to clear status and release INT! |
| **`0x814F` / `0x8150`** | `N × 8 B` | R | Contact records (up to `MAX_TOUCH_CONTACTS = 4` read in one burst). **X4 Pro sets `gt911CoordsAtByte0 = true`**, reading from **`0x8150`**: `[0..1]=X (u16 LE)`, `[2..3]=Y (u16 LE)`, `[4..5]=Size (u16 LE)`, `[6..7]=reserved`. *(Standard datasheet offset `0x814F` puts Track ID at byte 0 and X at byte 1.)* |

### 7.3 Coordinate Transform & Capacitive Home Key
- **Physical mount:** Digitizer is mounted **portrait** (`rawX = 0..479`, `rawY = 0..799`) over the `800 × 480` landscape EPD frame.
- **Hardware-confirmed transform (`BoardConfig.h:2018–2022`):**
  1. `swapXY = true`: `sx = rawY` (`0..799`), `sy = rawX` (`0..479`)
  2. Clamp/map to `rawMinX..rawMaxX = 0..799`, `rawMinY..rawMaxY = 0..479`
  3. `flipX = false`, **`flipY = true`**: `y = 479 - sy`
- **Capacitive Home Key (`status & 0x10`):**
  - Press edge sets `touchHomeKeyEvent` and latches `touchHomeKeyDownAt`.
  - Long-press threshold: **`HOME_KEY_LONG_PRESS_MS = 700 ms`** — evaluated **before** the `status & 0x80` ready gate because a motionless hold stops emitting fresh frames!
  - Release before 700 ms emits `touchHomeKeyTapEvent`.

### 7.4 `FREEINK_GT911_INT_WAKE` Config Patch Protocol (`gt911ConfigureIntWake`)
Edge-mode INT pulses are missed during light sleep (clock-gated edge detector). When `FREEINK_GT911_INT_WAKE=1`:
1. Verify `t.irqActiveLow == true`.
2. Read all `185` bytes (`0x8047..0x80FF`) in `64`-byte chunks; verify 8-bit sum `== 0`.
3. Check `cfg[0x804D - 0x8047] & 0x03`: if already `0x02` (low-level hold), skip write.
4. Otherwise patch `Module_Switch1` bits `[1:0] = 0x02`, set `Config_Version (0x8047) = 0x00`, recompute checksum `-(sum - old_ver - old_sw1 + patched)`, write `0x8047` (1 B), `0x804D` (1 B), and `0x80FF..0x8100 = {chksum, 0x01}` (2 B).
5. Poll `0x8100` (`Config_Fresh`) every `10 ms` up to `10` tries (`100 ms`) until it clears to `0x00`.
6. Read back `0x804D` to confirm `(val & 0x03) == 0x02`.
7. Set `GPIO10 (INT)` to **`INPUT_PULLUP`** and clear `0x814E = 0x00` (up to `3` retries, `2 ms` apart). If `0x814E` becomes unreachable on I2C, `gt911StatusFault` withdraws INT as a wake source until a clear succeeds.

### 7.5 Physical Buttons (`InputStyle::DigitalButtons`)
- `GPIO0` (Up/Left), `GPIO7` (Down/Right), `GPIO3` (Power): all `INPUT_PULLUP`, active-LOW.
- **Note:** The OEM firmware dump contains a vestigial 4-threshold ADC ladder matcher (BACK≈3580 / OK≈2728 / UP≈1514 / DOWN≈0 on inferred GPIO10) — **disproven on hardware and unwired on X4 Pro.**

---

## 8. Battery Fuel Gauge & Charge Status (`BatteryMonitor.cpp`)

### 8.1 CellWise CW2017 (`0x63` on `Wire` `SDA=39, SCL=38, 400 kHz`)

| Reg | Name | Meaning |
|---|---|---|
| `0x00` | `VERSION` | `0xA0` during startup; running engine satisfies **`(version & 0xFD) == 0x0D`** (`0x0D` or `0x0F`) |
| `0x02` | `VCELL_H` | Upper 6 bits of 14-bit big-endian cell voltage (`hi & 0x3F`) |
| `0x03` | `VCELL_L` | Lower 8 bits of 14-bit cell voltage |
| `0x04` | `SOC` | Integer state-of-charge (`0..100` %); reads `0` until valid BATINFO is loaded |
| `0x05` | `SOC_FRAC` | Fractional 1/256 % (unused by SDK) |
| `0x06` | `TEMP` | Internal temperature (`-40°C + reg/2`, unused by SDK) |
| `0x08` | `MODE` | `0x00` = `NORMAL`, `0x30` = `RESTART`, `0xF0` = `DEFAULT` (sleep + POR) |
| `0x0B` | `SOC_ALERT` | Bit 7 (`0x80`) = `UPDATE_FLAG` (profile loaded) |
| `0x10..0x5F` | `BATINFO` | **80-byte** cell characterization profile |

- **Cell Voltage Conversion Formula (exact OEM):**
  ```cpp
  uint16_t raw14 = ((uint16_t)(hi & 0x3F) << 8) | lo;
  uint16_t mV    = (raw14 * 5 + 8) >> 4;   // 5/16 = 0.3125 mV/LSB, rounded
  ```
- **Boot Init & Soft-Reset Sequence (`cw2017EnsureProfile`):**
  1. Read `MODE (0x08)` and `VERSION (0x00)`.
  2. Check `SOC_ALERT (0x0B) & 0x80` AND compare all 80 bytes at `0x10..0x5F` against `CW2017_BATINFO`.
  3. If flag clear or any byte mismatches: write all 80 bytes (`0x10..0x5F`), write `0x0B = 0x80`, **`delay(20)`**, set `restartRequired = true`.
  4. If `restartRequired` (or `MODE != 0x00` or `!cw2017VersionIsRunning(version)` or `SOC > 100`):
     - **Soft-Reset (`cw2017Reset`):** Write `0x08 = 0xF0` → **`delay(20)`** → write `0x08 = 0x30` → **`delay(20)`** → write `0x08 = 0x00` → **`delay(20)`**.
     - **Wait Ready (`cw2017WaitUntilReady`):** Poll `0x00` every `20 ms` up to `50` times (`1 s`) until `(ver & 0xFD) == 0x0D`; then poll `0x04` every `100 ms` up to `30` times (`3 s`) until `SOC <= 100`.
  5. Retry cooldown on I2C error: `CW2017_INIT_RETRY_MS = 1000 ms`.

- **Verbatim X4 Pro 80-Byte `CW2017_BATINFO` Profile (app1 DROM `0x3c5d8d00`, `BatteryMonitor.cpp:294–299`):**
  ```cpp
  constexpr uint8_t CW2017_BATINFO[80] = {
      0x50, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xaa, 0xbf, 0xb5, 0xb4, 0xa4, 0x9c, 0xeb, 0xe2,
      0xdf, 0xe5, 0xca, 0xa0, 0x8a, 0x62, 0x53, 0x48, 0x40, 0x3a, 0x32, 0xb1, 0xae, 0xda, 0xb5, 0xff,
      0xff, 0xff, 0xe8, 0xdb, 0xd9, 0xd6, 0xd4, 0xd2, 0xd0, 0xcb, 0xc3, 0xbc, 0x9e, 0x87, 0x7b, 0x71,
      0x72, 0x7c, 0x8c, 0xa3, 0xb7, 0xc8, 0xa5, 0x4f, 0x00, 0x00, 0xab, 0x02, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x64, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x23};
  ```

### 8.2 Charge Detection (`GPIO21`)
- The CW2017 has **no current register**, and there is **no I2C charger IC** on the X4 Pro bus (uses a standalone linear/buck LiPo charger IC).
- Charging status is read from **`GPIO21` (`batteryChargeStatus = 21`, `batteryChargeStatusActiveHigh = true`)**, configured **`INPUT` (NO internal pull-up!)** — push-pull driven **`HIGH` while charging**. *(Never enable `INPUT_PULLUP` on an active-high STAT pin or a tri-stated charger fakes "charging".)*

---

## 9. Real-Time Clock — BM8563 / PCF8563 (`Rtc.cpp`)

- **I2C Address:** **`0x51`** on shared `Wire` (`SDA=39, SCL=38, 400 kHz`), battery/always-on backed.
- **Register Map (`0x00..0x0F`, auto-incrementing, BCD):**
  - `0x00`: `Control_status_1` (probed 3× with `10 ms` delay in `Rtc::begin()`)
  - `0x01`: `Control_status_2`
  - `0x02`: `VL_seconds` — **bit 7 (`0x80`) = `VL` (Voltage Low / oscillator stopped)**; bits `[6:0]` = BCD seconds (`00–59`). If `VL == 1`, `Rtc::now()` returns `false` (time untrustworthy). Writing `0x02` with bit 7 = `0` clears `VL`.
  - `0x03`: `Minutes` (BCD `& 0x7F`, `00–59`)
  - `0x04`: `Hours` (BCD `& 0x3F`, `00–23`)
  - `0x05`: `Days` (BCD `& 0x3F`, `01–31`)
  - `0x06`: `Weekdays` (`& 0x07`, `0–6`)
  - `0x07`: `Century_months` — **bit 7 (`0x80`) = `Century`** (`1 → 1900 + yy`, `0 → 2000 + yy`); bits `[4:0]` = BCD month (`01–12`)
  - `0x08`: `Years` (BCD `00–99`)
  - `0x09..0x0C`: Minute/Hour/Day/Weekday Alarms (unused by SDK)
  - **`0x0D`**: `CLKOUT_control` — **`Rtc::begin()` writes `0x00` (`PCF8563_CLKOUT_DISABLED`)** to shut off the 32.768 kHz CLKOUT pin and save power!
  - `0x0E..0x0F`: `Timer_control`, `Timer` (unused by SDK)
- **PCB note:** Requires a `32.768 kHz` watch crystal (`CL = 12.5 pF` typ) + load caps on `OSCI/OSCO` and direct connection to `VBAT` (via small Schottky ORing diode or battery-backed 3.3 V LDO) so time survives sleep/power-off.

---

## 10. Frontlight Driver (`FrontlightManager.cpp`)

### 10.1 X4 Pro PWM Configuration
- **`FrontlightConfig{gpio = 8, pwmFrequency = 25000, pwmResolutionBits = 10, activeHigh = true, gpioWarm = 9}`**
  - **Cool / White channel:** `GPIO8` (OEM LEDC ch4; SDK `LEDC_CH_COOL = 0`).
  - **Warm channel:** `GPIO9` (OEM LEDC ch5; SDK `LEDC_CH_WARM = 1`).
  - **Frequency / Resolution:** **`25 kHz`**, **`10-bit`** (`full = 1023`), **active-HIGH** (`0 = off`, `1023 = 100%`). *(Early X4 Pro bring-up dump used 10 kHz; stock 7.0.8 uses 25 kHz / 10-bit. Note: under `FREEINK_FRONTLIGHT_LS` light-sleep keep-alive mode, ESP32-S3 clocks LEDC from `RC_FAST ≈ 17.5 MHz`, which caps 10-bit PWM at `≤ 17 kHz`, e.g., `10 kHz`!)*

### 10.2 Perceptual Gamma Formula & Warm/Cool Mixing
- **Gamma 1.6554 LUT (`GAMMA_TABLE[101]`):**
  $$\text{GAMMA\_TABLE}[p] = \operatorname{round}\!\left(65535 \cdot \left(\frac{p}{100}\right)^{1.6554}\right), \quad \gamma = \frac{\ln(2 \cdot 1023)}{\ln(100)} \approx 1.6554$$
  Chosen specifically so that on a 10-bit (`0..1023`) timer, `1%` (`GAMMA_TABLE[1] = 32`) rounds up to **exactly `1` LSB** and every `1%` step yields a distinct duty!
  ```cpp
  uint32_t totalDuty = (full * GAMMA_TABLE[pct] + 32767u) / 65535u;
  if (pct > 0 && totalDuty == 0) totalDuty = 1u;
  ```
  *(Alternative 8-bit `setBrightnessLevel(1..255)`: `totalDuty = 1 + ((level-1)^2 * (full-1)) / (254*254)`.)*
- **Constant-Brightness Warm/Cool Split (computed AFTER converting to PWM precision):**
  ```cpp
  uint32_t warmDuty = (totalDuty * _warmPercent + 50u) / 100u;
  uint32_t coolDuty = totalDuty - warmDuty;
  ```
  Preserves `coolDuty + warmDuty == totalDuty` even at `1%` brightness.

### 10.3 Boost-EN Floor & Kick-Start Pulse (for Boost LED Driver Topologies)
- On boards where PWM gates a boost converter's `EN` pin (rather than dimming a linear sink or a PWM-dimming boost), an on-time shorter than boost soft-start produces zero light. `FrontlightManager` supports `minHoldPermille` and `minStartPermille`:
  1. `holdFloor = (full * minHoldPermille + 500) / 1000`; remap `(0, full]` onto `[holdFloor, full]`.
  2. `startFloor = (full * minStartPermille + 500) / 1000`; when turning on from `_lastTotalDuty == 0` into `0 < totalDuty < startFloor`, drive `startFloor` (split warm/cool) for **`delay(30)` ms** (kick-start pulse) before dropping to `totalDuty`.
- **X4 Pro Hardware Topology Implication:** `XTEINK_X4_PRO` sets `minStartPermille = 0, minHoldPermille = 0` and drives **`25 kHz` PWM down to 1 LSB (`~39 ns` pulse!)**.
  - On our custom PCB: use either **(A)** dual low-side N-MOSFET / constant-current LED sink channels (if LEDs are parallel 1S `Vf ≈ 2.8–3.0 V` powered from 3.3 V / VBAT via current-limiting resistors or linear current sinks like PT4107 / SGM31323), OR **(B)** a dedicated **dual-channel boost LED driver** whose PWM dim pin supports ≥25 kHz down to <0.1% duty (e.g., TPS61165 / AW9967 / RT9293B / MP3302 per string if LEDs are 2S–6S series `Vf ≈ 6–18 V`), OR **(C)** an I2C dual-channel LED driver (like TI LM3630A at `0x36`/`0x38` already supported in `FrontlightManager`). **Check the procured frontlight FPC LED series/parallel string count (`Vf`) before finalizing boost vs low-side sink!**

### 10.4 Deep-Sleep Pin Parking (`prepareForDeepSleep()` / `park()` / `releaseOnWake()`)
- Because `GPIO1` stays HIGH through deep sleep on X4 Pro, the frontlight driver remains powered and floating/KEEP_ALIVE LEDC pads cause mA-level leakage.
- On sleep entry: release `RC_FAST` keep-alive (`updateLsKeepAlive(false)`), detach LEDC (`ledc_stop`/`ledcDetach`), `gpio_hold_dis`, set `OUTPUT` to inactive level (**`LOW`** for active-HIGH), and latch with **`gpio_hold_en`**.
- On wake: **unconditionally** call `gpio_hold_dis` on both `GPIO8` and `GPIO9` before re-attaching LEDC (holds survive wake reset).

---

## 11. Storage (`SDCardManager` + `SdmmcBlockDevice`) & USB Mass Storage (`UsbMassStorage`)

### 11.1 Native 1-Bit SDMMC (`SdmmcBlockDevice.cpp`)
- **Wiring:** Slot 1, 1-bit width: `CLK = GPIO41`, `CMD = GPIO42`, `DAT0 = GPIO40`, `SDMMC_SLOT_FLAG_INTERNAL_PULLUP`. **`GPIO5`** = active-LOW power/data-path gate (`powerActiveHigh = false`).
- **Clock:** `SDMMC_FREQ_HIGHSPEED` (**`40 MHz`**).
- **DMA Bounce Buffer:** `4 KiB` (`kSectorSize = 512`, `kMaxTransferSectors = 8`, allocated via `heap_caps_malloc(4096, MALLOC_CAP_DMA | MALLOC_CAP_8BIT)`) because SdFat caches may live in PSRAM or unaligned addresses.
- **Exact 4-Attempt Power-Cycle Mount Sequence (`SdmmcBlockDevice::begin`):**
  1. `gpio_hold_dis` on bus pins (`41, 42, 40`) and `GPIO5`; `sdmmc_host_init()` + `sdmmc_host_init_slot()`.
  2. Loop `attempt = 0..3`:
     - Drive `GPIO5 = HIGH` (OFF) → **`delay(80)`** ms
     - Drive `GPIO5 = LOW` (ON) → **`delay(120)`** ms (**leave `GPIO5 LOW` permanently while mounted!** Driving it HIGH breaks every subsequent read with `ESP_ERR_TIMEOUT / 0x107`.)
     - Run `sdmmc_card_init(&host, card)`; if failed with `csd.capacity == 0`, retry.
     - **Prove real block I/O:** Run `sdmmc_read_sectors(card, _dmaBuffer, 0, 1)`; only succeed if sector-0 read returns `ESP_OK`!
- **Shutdown & Anti-Backfeed Pad Isolation (`SDCardManager::shutdown`):**
  - `syncFilesystem()` (`root.openRoot` → `root.sync()` → `root.close()`) → `_vol.end()` → `_dev->end()` (`sdmmc_host_deinit()`).
  - Explicitly set `CLK (41)`, `CMD (42)`, `DAT0 (40)` to **`GPIO_MODE_INPUT` with BOTH pull-up and pull-down DISABLED** (`gpio_pullup_dis` + `gpio_pulldown_dis`)! Without this, the idle-HIGH bus lines back-feed the card's VDD net to 3.3 V even while `GPIO5` is gated OFF (`HIGH`) in deep sleep!
- **SPI Fallback Path (`SDCardManager.cpp:167–325`, when `!FREEINK_SD_SDMMC`):**
  - Uses `SdFat` (`SdSpiConfig(cs, SHARED_SPI, spiHz)` at `40 MHz` default) on dedicated `HSPI` (`separateSpi=true`) or shared `SPI`. Deselects display CS if sharing SCLK. Asserts `sd.powerEnable` (`delay 10 ms`, or `80 ms` on OnePage). *Note: X4 Pro's bundled SD/socket ignores SPI CMD0; on a custom Baochip PCB without SDMMC, wire standard 4-wire SPI (`CLK/CMD→MOSI/DAT0→MISO/DAT3→CS`) with external 10–47 kΩ pull-ups on `CMD/DAT0/DAT3` and test standard microSD cards in SPI mode.*

### 11.2 USB Mass Storage (`UsbMassStorage.cpp`, `-DFREEINK_CAP_USB_MSC=1`)
- **Sector size:** `kBlockSize = 512` bytes, backed by `FsBlockDeviceInterface*` (works on both SDMMC and SPI SdFat via `USE_BLOCK_DEVICE_INTERFACE=1`).
- **TinyUSB / Arduino `USBMSC` Config:**
  - `vendorID("FreeInk")`, `productID("SD Card")`, `productRevision("1.0")`, `mediaPresent(true)`, `isWritable(true)`.
  - Callbacks guarded by `std::mutex gIoMutex` + `std::atomic<bool> gAccepting`:
    - `mscRead(lba, offset, buf, len)`: aligned multi-sector fast path → `dev->readSectors()`; unaligned path → sector-by-sector bounce via `gSectorScratch[512]`.
    - `mscWrite(lba, offset, buf, len)`: aligned → `dev->writeSectors()`; unaligned → read-modify-write via `gSectorScratch[512]`; followed by one checked `dev->syncDevice()` per USB write buffer.
    - `mscStartStop(power_cond, start, load_eject)`: on `load_eject && !start`, calls `dev->syncDevice()`, sets `gAccepting = false`, marks state `Ejected`.
- **Mount / Eject Lifecycle:**
  1. `SDCardManager::detachFilesystemForRawAccess()`: calls `syncFilesystem()` + `_vol.end()` while keeping the low-level card session alive, returns `FsBlockDeviceInterface*`.
  2. `UsbMassStorage::begin(dev)`: configures `gMsc.begin(sectors, 512)` (once per process; capacity changes require reboot), starts `USB.begin()`, enters `WaitingForHost` → `Connected` → `Accessed` (via `tud_mounted()`).
  3. On exit or `Ejected`/`Disconnected`: `UsbMassStorage::end()` sets `gAccepting = false`, calls `tud_disconnect()`, locks `gIoMutex` (drains in-flight I/O), calls `dev->syncDevice()`, resets to `Idle`. CrossPoint normally switches USB PHY from Serial/JTAG to OTG only for USB Transfer mode and reboots back to Serial/JTAG on exit (or remounts via `SDCardManager::begin()`, which tears down `_dev->end()` first).

---

## 12. Power Management & Deep-Sleep Sequencing (`PowerManager.cpp` + `HalPowerManager.cpp`)

Order of operations entering deep sleep on X4 Pro (critical to prevent mA-level drain or bricked wakeups):
1. **Frontlight off & parked:** `Frontlight.setOn(false)` → `FrontlightManager::prepareForDeepSleep()` / `park()` drives `GPIO8/9 = LOW` + `gpio_hold_en`.
2. **Display deep sleep (while rail is still ON!):** `FreeInkDisplay::deepSleep()` sends `0x3C=0x80, 0x22=0x03, 0x20` + `0x10=0x03` (SSD1677) or `POF (0x02)` + `DSLP (0x07, 0xA5)` (UC8179/UC8279).
3. **SD graceful unmount & pad float:** `SDCardManager::shutdown()` syncs FAT, stops SDMMC host, floats `GPIO40/41/42` (no pull-ups!) to stop VDD back-feeding.
4. **Power Latch Hold (`HalPowerManager.cpp:113–133`):** Hold **`GPIO1` (`power.latch0`) `HIGH`** with `gpio_hold_en` so `esp_sleep_config_gpio_isolate()` does not drop the master latch when USB/pogo power is unplugged!
5. **Peripheral Rail Shutdown (`PowerManager::powerDownRailsForSleep()`):**
   - `EPD_RST (GPIO14)` held **`HIGH`** via `gpio_hold_en` (because panel rail stays powered via `GPIO1` — prevents UC8179 from drifting out of DSLP! *Conversely, on a PCB with a separately switched EPD rail, hold `EPD_RST LOW` to avoid back-powering through the RESET ESD diode!*).
   - `SD_PWR_EN (GPIO5)` held **`HIGH`** (OFF, active-LOW) via `gpio_hold_en`.
   - `TOUCH_PWR_EN (GPIO2)` held **`HIGH`** (OFF, active-LOW) via `gpio_hold_en`.
6. **Wake Source & Sleep Entry (`PowerManager::deepSleepUntilPowerButton()`):**
   - Wait for `GPIO3 (Power)` release (`HIGH`).
   - Arm `ESP_EXT1_WAKEUP_ANY_LOW` on `1ULL << 3` with `ESP_PD_DOMAIN_RTC_PERIPH = ON` and `rtc_gpio_pullup_en(GPIO3)`.
   - Call `esp_sleep_config_gpio_isolate()` → `gpio_deep_sleep_hold_en()` → `esp_deep_sleep_start()`.
7. **Wake-Up Rule:** Every driver (`holdPowerRails`, `EpdBus`, `XteinkDetect`, `FrontlightManager`, `InputManager`, `SdmmcBlockDevice`) **MUST call `gpio_hold_dis()` unconditionally** before driving any pin held across deep sleep, because pad holds survive wake reset!

---

## 13. Key Design Takeaways for Custom Baochip / TT-IHP-27A Mainboard PCB

1. **Voltage Domain Match (`3.3 V`):** All X4 Pro peripherals (EPD `VCI/VDDIO 2.2–3.6V`, GT911 `2.8–3.3V`, microSD `3.3V`, BM8563, CW2017) use **3.3 V logic**. If the Baochip / TT-IHP-27A pad ring uses 3.3 V I/Os, peripherals connect directly; if any domain is 1.8 V, level-translate SPI, I2C, SD, and control lines!
2. **Mandatory On-Board EPD Boost Circuit:** Include the exact 24-pin 0.5 mm ZIF + `L1/Q1/D1–D3/R_ESE/C_VGH/VGL/VSH1/VSH2/VSL/VCOM/VDD` circuit from [Section 4](#4-24-pin-05-mm-epd-fpc-pinout--mandatory-mainboard-boost-circuit), with a **solder-jumper/dual footprint on `R_ESE` (`2.2 Ω 1%` SSD1677 vs `0.47 Ω 1%` UC8179/UC8279)** so the PCB supports all three X4 Pro display batches AND off-the-shelf Good Display `GDEY0426T82` / `GDEQ0426T82` panels.
3. **Half-Duplex SPI Readback on `EPD_MOSI`:** Even if hardware SPI is write-only, route `EPD_MOSI (SDA)` to a GPIO-capable pin so firmware can bit-bang `0x70 VER` / `0x71 FLG` / `0xA2 RMTP` / `0x81 VCOM` reads at boot to auto-detect SSD1677 vs UC8179 vs UC8279.
4. **High-Side Power Gating + Anti-Backfeed:** Replicate the active-LOW P-MOSFET switches for GT911 touch (`GPIO2`-equivalent) and microSD (`GPIO5`-equivalent) with pull-up resistors to V3V3 on their gates so they default OFF during reset, plus a clean `VBAT → 3.3 V` low-Iq LDO/buck + standalone LiPo charger IC with push-pull/open-drain `STAT` and `VBUS` detect, plus CW2017 (`0x63`) + BM8563 (`0x51`) on the shared 400 kHz I2C bus (`4.7 kΩ` pull-ups to 3.3 V).
5. **Verify 6-Pin Touch & Frontlight FPC Pinouts Before Tape-Out:** Buzz out the exact 6-pin GT911 FPC order and frontlight LED string forward voltage (`Vf`) on the physical `SE0428NQW02` display assembly prior to locking Rev A footprints.
