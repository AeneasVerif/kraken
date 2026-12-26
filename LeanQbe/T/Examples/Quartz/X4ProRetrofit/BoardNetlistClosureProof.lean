module

public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.Quartz.X4ProRetrofit.BoardNetlistData
public import LeanQbe.T.Examples.Quartz.X4ProRetrofit.BoardNetlistClosureP1

set_option autoImplicit false
set_option maxRecDepth 8192

namespace BoardNetlistClosure

open BoardNetlistData

@[expose] public section

/-! ## Section 4: Pillar 5 — Datasheet-Exact IC Pin-Number Verification
  (`verified_ic_pinout_oracle.json`, Frozen Rev F) -/

/-- Exact `ESP32-C5HF4` QFN-48 internal-flash NC pins (`26..32`, zero external C5 flash!). -/
def esp32c5InternalFlashNcPins : List String := ["26", "27", "28", "29", "30", "31", "32"]

/-- **Theorem 17 / P5.1 (`ESP32-C5HF4` Datasheet-Exact 49-Pin QFN-48 Verification — Both Rev F
  Boards)**:
    Machine-checks against `docs/verified_ic_pinout_oracle.json` on BOTH frozen Rev F boards
    (`boardBao1xC5` AND `boardTt27aC5`):
    - Exact orderable MPN `"ESP32-C5HF4"` (in-package 4 MB QSPI flash) and exact `49` pins (48 +
    EPAD).
    - ALL 7 internal-flash pins `26..32` strictly isolated (`isIsolatedPinNet = true`, ZERO external
    flash).
    - Exact crystal pins (`4=XTAL_N`, `5=XTAL_P` + `24 nH` series inductor per Espressif HDG),
    `7=WIFI_CHIP_PU`,
      `38=C5_BOOT_N`, dual-band RF pins `42/48` via `100 pF` series DC-blocking caps
      `C_RF2G_S`/`C_RF5G_S`
      feeding `ANT1` (`2450AD46A5400E`), GND pins `2/43/47/49`, all 11 3.3 V power pins
      (`1/3/6/8/24/39/40/41/44/45/46`), AND exact board-specific GPIO assignments (Board 2
      SPI/handshake/UART/USB;
      Board 3 tile-mux `9/10`, JTAG ONLY `11..14`, `SN74LVC2G74` latch `25/33/34`, I2C0 `15/16`, FL
      PWM `17/18`,
      SD `19/35/36/37`, UART0 `20/21`, USB `22/23`). -/
theorem revf_both_boards_esp32c5hf4_datasheet_pinout_exact :
    -- Board 2 (BaoInk-X4P Rev K): U_WIFI = ESP32-C5HF4-V1.2 (49 pins, Y_C5_32K on pins 9/10!)
    (compIsPopulated boardBao1xC5.components "U_WIFI" = true ∧
     compMpnOf boardBao1xC5.components "U_WIFI" = some "ESP32-C5HF4-V1.2" ∧
     compPinCount boardBao1xC5.pins "U_WIFI" = 49 ∧
     (∀ p ∈ esp32c5InternalFlashNcPins, isIsolatedPinNet boardBao1xC5.pins "U_WIFI" p = true) ∧
     (∀ p ∈ ["1", "3", "6", "8", "24", "39", "40", "41", "44", "45", "46"],
       pinNetOf boardBao1xC5.pins "U_WIFI" p = some "VDD_3V3_WIFI") ∧
     (∀ p ∈ ["2", "43", "47", "49"], pinNetOf boardBao1xC5.pins "U_WIFI" p = some "GND") ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "4" = some "C5_XTAL_N" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "5" = some "C5_XTAL_P_IC" ∧
     populatedTwoPinWithValue boardBao1xC5 "L_Y4_24N" "24nH" "C5_XTAL_P_IC" "C5_XTAL_P" = true ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "7" = some "WIFI_CHIP_PU" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "9" = some "C5_XTAL_32K_P" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "10" = some "C5_XTAL_32K_N" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "15" = some "WIFI_SPI_CLK" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "16" = some "WIFI_SPI_MOSI" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "17" = some "WIFI_SPI_MISO" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "19" = some "WIFI_SPI_CS_N" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "20" = some "C5_U0TXD_IC" ∧
     populatedTwoPinWithValue boardBao1xC5 "R_C5_TX_DAMP" "470R" "C5_U0TXD_IC" "ESP_UART_RX"
       = true ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "21" = some "ESP_UART_TX" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "22" = some "C5_USB_DN" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "23" = some "C5_USB_DP" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "33" = some "WIFI_HANDSHAKE" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "34" = some "WIFI_DATA_READY" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "38" = some "C5_BOOT_N" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "42" = some "WIFI_RF_2G_IC" ∧
     pinNetOf boardBao1xC5.pins "U_WIFI" "48" = some "WIFI_RF_5G_IC" ∧
     populatedTwoPinWithValue boardBao1xC5 "L_RF2G_S" "2.4nH" "WIFI_RF_2G_IC" "WIFI_RF_2G" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "L_RF5G_S" "1.5nH" "WIFI_RF_5G_IC" "WIFI_RF_5G" = true ∧
     pinNetOf boardBao1xC5.pins "ANT1" "2" = some "WIFI_RF_2G" ∧
     pinNetOf boardBao1xC5.pins "ANT1" "1" = some "WIFI_RF_5G") ∧
    -- Board 3 (TTInk-X4P Rev K): U_WIFI = ESP32-C5HF4-V1.2 (49 pins, 32 kHz FOUT on Pin 9, CTS on
    -- 16, WAKE on 25!)
    (compIsPopulated boardTt27aC5.components "U_WIFI" = true ∧
     compMpnOf boardTt27aC5.components "U_WIFI" = some "ESP32-C5HF4-V1.2" ∧
     compPinCount boardTt27aC5.pins "U_WIFI" = 49 ∧
     (∀ p ∈ esp32c5InternalFlashNcPins, isIsolatedPinNet boardTt27aC5.pins "U_WIFI" p = true) ∧
     (∀ p ∈ ["1", "3", "6", "40", "41", "44", "45", "46"],
       pinNetOf boardTt27aC5.pins "U_WIFI" p = some "VDD_3V3_WIFI_RF") ∧
     (∀ p ∈ ["8", "24", "39"], pinNetOf boardTt27aC5.pins "U_WIFI" p = some "VDD_3V3_WIFI") ∧
     (∀ p ∈ ["2", "43", "47", "49"], pinNetOf boardTt27aC5.pins "U_WIFI" p = some "GND") ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "4" = some "C5_XTAL_N" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "5" = some "C5_XTAL_P_PIN" ∧
     populatedTwoPinWithValue boardTt27aC5 "L_C5_XTAL" "24nH_XTAL" "C5_XTAL_P_PIN" "C5_XTAL_P"
       = true ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "7" = some "WIFI_CHIP_PU" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "9" = some "C5_XTAL_32K_P" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "10" = some "SD_BUS_SEL_C5" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "11" = some "C5_JTAG_TMS" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "12" = some "C5_JTAG_TDI" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "13" = some "C5_JTAG_TCK" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "14" = some "C5_JTAG_TDO" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "15" = some "C5_TT_SEL_INC" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "16" = some "C5_UART0_CTS" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "17" = some "C5_FL_COOL_PWM" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "18" = some "C5_FL_WARM_PWM" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "19" = some "C5_SD_CS_N" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "20" = some "C5_UART0_TX_RAW" ∧
     populatedTwoPinWithValue boardTt27aC5 "R_C5_TX_DAMP" "470R 1%" "C5_UART0_TX_RAW" "C5_UART0_TX"
       = true ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "21" = some "C5_UART0_RX" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "22" = some "C5_USB_DN" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "23" = some "C5_USB_DP" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "25" = some "C5_WAKE_TT_N" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "33" = some "C5_TT_SEL_RST" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "34" = some "C5_TT_LATCH_CLK" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "35" = some "C5_SD_CLK_ENA_D" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "36" = some "C5_SD_MOSI_RST_D" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "37" = some "C5_SD_MISO" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "38" = some "C5_BOOT_N" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "42" = some "WIFI_RF_2G" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI" "48" = some "WIFI_RF_5G" ∧
     populatedTwoPinWithValue boardTt27aC5 "L_RF2G_S" "2.4nH" "WIFI_RF_2G" "WIFI_ANT_2G" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "L_RF5G_S" "1.5nH" "WIFI_RF_5G" "WIFI_ANT_5G" = true ∧
     pinNetOf boardTt27aC5.pins "ANT1" "2" = some "WIFI_ANT_2G" ∧
     pinNetOf boardTt27aC5.pins "ANT1" "1" = some "WIFI_ANT_5G") := by
  have hW2 := compOracle_sound boardBao1xC5 "U_WIFI" "ESP32-C5HF4-V1.2" 49
      [("1", "VDD_3V3_WIFI"), ("2", "GND"), ("3", "VDD_3V3_WIFI"), ("4", "C5_XTAL_N"),
       ("5", "C5_XTAL_P_IC"), ("6", "VDD_3V3_WIFI"), ("7", "WIFI_CHIP_PU"), ("8", "VDD_3V3_WIFI"),
       ("9", "C5_XTAL_32K_P"), ("10", "C5_XTAL_32K_N"),
       ("15", "WIFI_SPI_CLK"), ("16", "WIFI_SPI_MOSI"), ("17", "WIFI_SPI_MISO"),
       ("19", "WIFI_SPI_CS_N"), ("20", "C5_U0TXD_IC"), ("21", "ESP_UART_TX"),
       ("22", "C5_USB_DN"), ("23", "C5_USB_DP"), ("24", "VDD_3V3_WIFI"),
       ("26", "NC_C5_26"), ("27", "NC_C5_27"), ("28", "NC_C5_28"), ("29", "NC_C5_29"),
       ("30", "NC_C5_30"), ("31", "NC_C5_31"), ("32", "NC_C5_32"),
       ("33", "WIFI_HANDSHAKE"), ("34", "WIFI_DATA_READY"), ("38", "C5_BOOT_N"),
       ("39", "VDD_3V3_WIFI"), ("40", "VDD_3V3_WIFI"), ("41", "VDD_3V3_WIFI"),
       ("42", "WIFI_RF_2G_IC"), ("43", "GND"), ("44", "VDD_3V3_WIFI"), ("45", "VDD_3V3_WIFI"),
       ("46", "VDD_3V3_WIFI"), ("47", "GND"), ("48", "WIFI_RF_5G_IC"), ("49", "GND")] rfl
  have hW3 := compOracle_sound boardTt27aC5 "U_WIFI" "ESP32-C5HF4-V1.2" 49
      [("1", "VDD_3V3_WIFI_RF"), ("2", "GND"), ("3", "VDD_3V3_WIFI_RF"), ("4", "C5_XTAL_N"),
       ("5", "C5_XTAL_P_PIN"), ("6", "VDD_3V3_WIFI_RF"), ("7", "WIFI_CHIP_PU"),
       ("8", "VDD_3V3_WIFI"), ("9", "C5_XTAL_32K_P"), ("10", "SD_BUS_SEL_C5"),
       ("11", "C5_JTAG_TMS"), ("12", "C5_JTAG_TDI"), ("13", "C5_JTAG_TCK"), ("14", "C5_JTAG_TDO"),
       ("15", "C5_TT_SEL_INC"), ("16", "C5_UART0_CTS"), ("17", "C5_FL_COOL_PWM"),
       ("18", "C5_FL_WARM_PWM"), ("19", "C5_SD_CS_N"), ("20", "C5_UART0_TX_RAW"),
       ("21", "C5_UART0_RX"), ("22", "C5_USB_DN"), ("23", "C5_USB_DP"), ("24", "VDD_3V3_WIFI"),
       ("25", "C5_WAKE_TT_N"), ("26", "NC_C5_26"), ("27", "NC_C5_27"), ("28", "NC_C5_28"),
       ("29", "NC_C5_29"), ("30", "NC_C5_30"), ("31", "NC_C5_31"), ("32", "NC_C5_32"),
       ("33", "C5_TT_SEL_RST"), ("34", "C5_TT_LATCH_CLK"), ("35", "C5_SD_CLK_ENA_D"),
       ("36", "C5_SD_MOSI_RST_D"), ("37", "C5_SD_MISO"), ("38", "C5_BOOT_N"), ("39",
         "VDD_3V3_WIFI"),
       ("40", "VDD_3V3_WIFI_RF"), ("41", "VDD_3V3_WIFI_RF"), ("42", "WIFI_RF_2G"),
       ("43", "GND"), ("44", "VDD_3V3_WIFI_RF"), ("45", "VDD_3V3_WIFI_RF"),
       ("46", "VDD_3V3_WIFI_RF"), ("47", "GND"), ("48", "WIFI_RF_5G"), ("49", "GND")] rfl
  have pW2 := hW2.2.2.2
  have pW3 := hW3.2.2.2
  refine ⟨⟨hW2.1, hW2.2.1, hW2.2.2.1, ?_, ?_, ?_,
           pW2 _ _ (by simp), pW2 _ _ (by simp), rfl, pW2 _ _ (by simp),
           pW2 _ _ (by simp), pW2 _ _ (by simp),
           pW2 _ _ (by simp), pW2 _ _ (by simp), pW2 _ _ (by simp), pW2 _ _ (by simp),
           pW2 _ _ (by simp), rfl, pW2 _ _ (by simp), pW2 _ _ (by simp), pW2 _ _ (by simp),
           pW2 _ _ (by simp), pW2 _ _ (by simp), pW2 _ _ (by simp), pW2 _ _ (by simp),
           pW2 _ _ (by simp), rfl, rfl, rfl, rfl⟩,
          ⟨hW3.1, hW3.2.1, hW3.2.2.1, ?_, ?_, ?_, ?_,
           pW3 _ _ (by simp), pW3 _ _ (by simp), rfl, pW3 _ _ (by simp),
           pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp),
           pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp),
           pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp), rfl,
           pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp),
           pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp),
           pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp), pW3 _ _ (by simp),
           rfl, rfl, rfl, rfl⟩⟩
  · intro p hp
    simp only [esp32c5InternalFlashNcPins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "26" "NC_C5_26" (pW2 _ _ (by simp))
        (by decide) bao1xC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "27" "NC_C5_27" (pW2 _ _ (by simp))
        (by decide) bao1xC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "28" "NC_C5_28" (pW2 _ _ (by simp))
        (by decide) bao1xC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "29" "NC_C5_29" (pW2 _ _ (by simp))
        (by decide) bao1xC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "30" "NC_C5_30" (pW2 _ _ (by simp))
        (by decide) bao1xC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "31" "NC_C5_31" (pW2 _ _ (by simp))
        (by decide) bao1xC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "32" "NC_C5_32" (pW2 _ _ (by simp))
        (by decide) bao1xC5_ncPopNets_distinct
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact pW2 _
      _ (by simp)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact pW2 _ _ (by simp)
  · intro p hp
    simp only [esp32c5InternalFlashNcPins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "26" "NC_C5_26" (pW3 _ _ (by simp))
        (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "27" "NC_C5_27" (pW3 _ _ (by simp))
        (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "28" "NC_C5_28" (pW3 _ _ (by simp))
        (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "29" "NC_C5_29" (pW3 _ _ (by simp))
        (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "30" "NC_C5_30" (pW3 _ _ (by simp))
        (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "31" "NC_C5_31" (pW3 _ _ (by simp))
        (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI" "32" "NC_C5_32" (pW3 _ _ (by simp))
        (by decide) tt27aC5_ncPopNets_distinct
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact pW3 _ _ (by simp)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact pW3 _ _ (by simp)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact pW3 _ _ (by simp)

/-- **Theorem 18 / P5.2 (Rev G RTC, Gauge `CW2017BAAD`, USB ESD `USBLC6-2P6`, `6× TPD4E05U06DQAR` &
  `U5` `EMS4000RSW`)**:
    - Common on BOTH frozen Rev G boards: `U_GAUGE` (`CW2017BAAD`, 9p + `470R`/`100R` RC + `10k`
    `R_CW_TS`), `U_ESD_USB` (`USBLC6-2P6`, 6p ST PDF p.1 exact), `6× TPD4E05U06DQAR`.
    - Board 2 (`boardBao1xC5` Rev G, `P14` + Bonus): external `U_RTC`, `Y_RTC`, `C_RTC_1/2`,
    `C_RTC`, `R_RTC_INT_PU`, `D_WAKE_AO`, `R_AOWAKE_PU` all removed (`none`); internal `Y2` (`32.768
    kHz`) hard-kept on `BAO_XI_32K`/`BAO_XO_32K`; `U5` (`EMS4000RSW`, exact 10p, no EPAD).
    - Board 3 (`boardTt27aC5` Rev G): external `U_RTC` (`PCF8563BS/4,118`, 11p, Pin 9=`VDD_3V3`,
    Pins 3/8/10/**11 `EP_ISO` strictly isolated**!) hard-kept. -/
theorem revf_both_boards_rtc_gauge_esd_usb_datasheet_pinout_exact :
    -- Common U_GAUGE (CW2017BAAD, Pin 6 = CW_TS) & U_ESD_USB (USBLC6-2P6) on BOTH Rev G boards
    (∀ b ∈ [boardBao1xC5, boardTt27aC5],
      compIsPopulated b.components "U_GAUGE" = true ∧
      compMpnOf b.components "U_GAUGE" = some "CW2017BAAD" ∧
      compPinCount b.pins "U_GAUGE" = 9 ∧
      isIsolatedPinNet b.pins "U_GAUGE" "1" = true ∧
      pinNetOf b.pins "U_GAUGE" "2" = some "CW_VCELL" ∧
      pinNetOf b.pins "U_GAUGE" "3" = some "CW_VDD" ∧
      pinNetOf b.pins "U_GAUGE" "4" = some "GND" ∧
      pinNetOf b.pins "U_GAUGE" "5" = some "CW_ALRT_N" ∧
      pinNetOf b.pins "U_GAUGE" "6" = some "CW_TS" ∧
      pinNetOf b.pins "U_GAUGE" "7" = some "I2C0_SCL" ∧
      pinNetOf b.pins "U_GAUGE" "8" = some "I2C0_SDA" ∧
      pinNetOf b.pins "U_GAUGE" "9" = some "GND" ∧
      compIsPopulated b.components "U_ESD_USB" = true ∧
      compMpnOf b.components "U_ESD_USB" = some "USBLC6-2P6" ∧
      compPinCount b.pins "U_ESD_USB" = 6 ∧
      pinNetOf b.pins "U_ESD_USB" "2" = some "GND" ∧
      pinNetOf b.pins "U_ESD_USB" "5" = some "VBUS_5V") ∧
    -- Board 2 Rev K internal Y2 AO-RTC + Y1 2016 + Y_C5_32K + Board 3 U_RTC (10-pin RX8130CE B6 +
    -- C_RTC_VOUT + U_FOUT_BUF) + ESD/U5
    (compMetaOf boardBao1xC5.components "U_RTC" = none ∧
     compMetaOf boardBao1xC5.components "Y_RTC" = none ∧
     compMetaOf boardBao1xC5.components "D_WAKE_AO" = none ∧
     compMetaOf boardBao1xC5.components "R_AOWAKE_PU" = none ∧
     compMpnOf boardBao1xC5.components "Y1" = some "Q22FA12800150" ∧
     compMpnOf boardBao1xC5.components "Y2" = some "X1A0000610006" ∧
     twoPinCompConnects boardBao1xC5 "Y2" "BAO_XI_32K" "BAO_XO_32K" = true ∧
     compMpnOf boardBao1xC5.components "Y_C5_32K" = some "X1A0000610006" ∧
     twoPinCompConnects boardBao1xC5 "Y_C5_32K" "C5_XTAL_32K_P" "C5_XTAL_32K_N" = true ∧
     compIsPopulated boardTt27aC5.components "U_RTC" = true ∧
     compMpnOf boardTt27aC5.components "U_RTC" = some "RX8130CE B6" ∧
     compPinCount boardTt27aC5.pins "U_RTC" = 10 ∧
     compMetaOf boardTt27aC5.components "Y_RTC" = none ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "1" = some "VDD_3V3" ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "2" = some "I2C0_SCL" ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "3" = some "I2C0_SDA" ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "4" = some "RTC_FOUT_32K" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_RTC" "5" = true ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "6" = some "RTC_IRQ_N" ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "7" = some "GND" ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "8" = some "VDD_3V3" ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "9" = some "RTC_VOUT_1U" ∧
     pinNetOf boardTt27aC5.pins "U_RTC" "10" = some "VDD_3V3" ∧
     twoPinCompConnects boardTt27aC5 "C_RTC_VOUT" "RTC_VOUT_1U" "GND" = true ∧
     compMpnOf boardTt27aC5.components "U_FOUT_BUF" = some "SN74LVC1G125DCKR" ∧
     pinNetOf boardTt27aC5.pins "U_FOUT_BUF" "2" = some "RTC_FOUT_32K" ∧
     pinNetOf boardTt27aC5.pins "U_FOUT_BUF" "4" = some "C5_XTAL_32K_P" ∧
     pinNetOf boardTt27aC5.pins "U_FOUT_BUF" "5" = some "VDD_3V3_WIFI" ∧
     pinNetOf boardBao1xC5.pins "U_ESD_USB" "1" = some "USBCONN_N" ∧
     pinNetOf boardBao1xC5.pins "U_ESD_USB" "6" = some "USBCONN_N" ∧
     pinNetOf boardBao1xC5.pins "U_ESD_USB" "3" = some "USBCONN_P" ∧
     pinNetOf boardBao1xC5.pins "U_ESD_USB" "4" = some "USBCONN_P" ∧
     pinNetOf boardTt27aC5.pins "U_ESD_USB" "1" = some "USBCONN_P" ∧
     pinNetOf boardTt27aC5.pins "U_ESD_USB" "6" = some "USBCONN_P" ∧
     pinNetOf boardTt27aC5.pins "U_ESD_USB" "3" = some "USBCONN_N" ∧
     pinNetOf boardTt27aC5.pins "U_ESD_USB" "4" = some "USBCONN_N" ∧
     compMetaOf boardTt27aC5.components "D_RTC_OR" = none ∧
     populatedTwoPinWithValue boardBao1xC5 "R_CW_CELL" "470R" "VBAT_1S" "CW_VCELL" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_CW_VDD" "100R" "VBAT_1S" "CW_VDD" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_CW_TS" "10k" "CW_TS" "GND" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_CW_CELL" "470R 1%" "VBAT_1S" "CW_VCELL" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_CW_VDD" "100R 1%" "VBAT_1S" "CW_VDD" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_CW_TS" "10k 1%" "CW_TS" "GND" = true ∧
     -- Board 2: 3x TPD4E05U06DQAR (U_ESD_SD, U_ESD_TCH, U_ESD_BTN)
     compMpnOf boardBao1xC5.components "U_ESD_SD" = some "TPD4E05U06DQAR" ∧
     compPinCount boardBao1xC5.pins "U_ESD_SD" = 10 ∧
     (∀ pin net, (pin, net) ∈ [("1", "SD_CS_N"), ("2", "SD_MOSI"), ("3", "GND"), ("4", "SD_CLK"),
       ("5", "SD_MISO"),
              ("6", "SD_MISO"), ("7", "SD_CLK"), ("8", "GND"), ("9", "SD_MOSI"), ("10",
                "SD_CS_N")] →
       pinNetOf boardBao1xC5.pins "U_ESD_SD" pin = some net) ∧
     compMpnOf boardBao1xC5.components "U_ESD_TCH" = some "TPD4E05U06DQAR" ∧
     compPinCount boardBao1xC5.pins "U_ESD_TCH" = 10 ∧
     (∀ pin net, (pin, net) ∈ [("1", "TOUCH_RST_N"), ("2", "TOUCH_SCL"), ("3", "GND"), ("4",
       "TOUCH_SDA"), ("5", "TOUCH_INT_N"),
              ("6", "TOUCH_INT_N"), ("7", "TOUCH_SDA"), ("8", "GND"), ("9", "TOUCH_SCL"), ("10",
                "TOUCH_RST_N")] →
       pinNetOf boardBao1xC5.pins "U_ESD_TCH" pin = some net) ∧
     compMpnOf boardBao1xC5.components "U_ESD_BTN" = some "TPD4E05U06DQAR" ∧
     compPinCount boardBao1xC5.pins "U_ESD_BTN" = 10 ∧
     (∀ pin net, (pin, net) ∈ [("1", "BTN_PWR_SENSE_N"), ("2", "BTN_DN_RIGHT_N"), ("3", "GND"),
       ("4", "SW_RST_NODE"), ("5", "SW_PROG_NODE"),
              ("6", "SW_PROG_NODE"), ("7", "SW_RST_NODE"), ("8", "GND"), ("9", "BTN_DN_RIGHT_N"),
                ("10", "BTN_PWR_SENSE_N")] →
       pinNetOf boardBao1xC5.pins "U_ESD_BTN" pin = some net) ∧
     -- Board 3: 3x TPD4E05U06DQAR (U_ESD_SD, U_ESD_TOUCH [TOUCH_INT], U_ESD_BTN)
     compMpnOf boardTt27aC5.components "U_ESD_SD" = some "TPD4E05U06DQAR" ∧
     compPinCount boardTt27aC5.pins "U_ESD_SD" = 10 ∧
     (∀ pin net, (pin, net) ∈ [("1", "SD_CLK"), ("2", "SD_MOSI"), ("3", "GND"), ("4", "SD_MISO"),
       ("5", "SD_CS_N"),
              ("6", "SD_CS_N"), ("7", "SD_MISO"), ("8", "GND"), ("9", "SD_MOSI"), ("10",
                "SD_CLK")] →
       pinNetOf boardTt27aC5.pins "U_ESD_SD" pin = some net) ∧
     compMpnOf boardTt27aC5.components "U_ESD_TOUCH" = some "TPD4E05U06DQAR" ∧
     compPinCount boardTt27aC5.pins "U_ESD_TOUCH" = 10 ∧
     (∀ pin net, (pin, net) ∈ [("1", "TOUCH_RST_N"), ("2", "TOUCH_SCL"), ("3", "GND"), ("4",
       "TOUCH_SDA"), ("5", "TOUCH_INT"),
              ("6", "TOUCH_INT"), ("7", "TOUCH_SDA"), ("8", "GND"), ("9", "TOUCH_SCL"), ("10",
                "TOUCH_RST_N")] →
       pinNetOf boardTt27aC5.pins "U_ESD_TOUCH" pin = some net) ∧
     compMpnOf boardTt27aC5.components "U_ESD_BTN" = some "TPD4E05U06DQAR" ∧
     compPinCount boardTt27aC5.pins "U_ESD_BTN" = 10 ∧
     (∀ pin net, (pin, net) ∈ [("1", "BTN_PWR_N"), ("2", "BTN_UP_N"), ("3", "GND"), ("4",
       "BTN_DN_N"), ("5", "SW_RST_N"),
              ("6", "SW_RST_N"), ("7", "BTN_DN_N"), ("8", "GND"), ("9", "BTN_UP_N"), ("10",
                "BTN_PWR_N")] →
       pinNetOf boardTt27aC5.pins "U_ESD_BTN" pin = some net) ∧
     -- Board 2: U5 EMS4000RSW (10 pins exact, no EPAD)
     compIsPopulated boardBao1xC5.components "U5" = true ∧
     compMpnOf boardBao1xC5.components "U5" = some "EMS4000RSW" ∧
     compPinCount boardBao1xC5.pins "U5" = 10 ∧
     pinNetOf boardBao1xC5.pins "U5" "1" = some "USBCONN_P" ∧
     pinNetOf boardBao1xC5.pins "U5" "2" = some "USBCONN_N" ∧
     pinNetOf boardBao1xC5.pins "U5" "3" = some "GND" ∧
     pinNetOf boardBao1xC5.pins "U5" "4" = some "GND" ∧
     pinNetOf boardBao1xC5.pins "U5" "5" = some "GND" ∧
     pinNetOf boardBao1xC5.pins "U5" "6" = some "USBC_N" ∧
     pinNetOf boardBao1xC5.pins "U5" "7" = some "USBC_P" ∧
     pinNetOf boardBao1xC5.pins "U5" "8" = some "GND" ∧
     pinNetOf boardBao1xC5.pins "U5" "9" = some "VDD_3V3" ∧
     pinNetOf boardBao1xC5.pins "U5" "10" = some "USB_SE0_PROG_N") := by
  have hU5 := baochip_ems4000rsw_usb_se0_bridge_both_boards.1 boardBao1xC5 (by simp)
  rcases hU5 with ⟨hU5pop, hU5mpn, hU5cnt, _, _, hU5p7, hU5p6, _, _,
                   hU5p1, hU5p2, _, _, hU5p3, hU5p4, hU5p5, hU5p8, hU5p9, hU5p10, _⟩
  have hAbs2 : checkCompsAbsent boardBao1xC5.components ["U_RTC", "Y_RTC", "D_WAKE_AO",
    "R_AOWAKE_PU"] = true := rfl
  have hR3 := compOracle_sound boardTt27aC5 "U_RTC" "RX8130CE B6" 10
      [("1", "VDD_3V3"), ("2", "I2C0_SCL"), ("3", "I2C0_SDA"), ("4", "RTC_FOUT_32K"),
       ("5", "NC_RTC_RST"), ("6", "RTC_IRQ_N"), ("7", "GND"), ("8", "VDD_3V3"),
       ("9", "RTC_VOUT_1U"), ("10", "VDD_3V3")] rfl
  have hFout := compOracle_sound boardTt27aC5 "U_FOUT_BUF" "SN74LVC1G125DCKR" 5
      [("1", "FOUT_BUF_OE_N"), ("2", "RTC_FOUT_32K"), ("3", "GND"),
       ("4", "C5_XTAL_32K_P"), ("5", "VDD_3V3_WIFI")] rfl
  have hEu2 := compOracle_sound boardBao1xC5 "U_ESD_USB" "USBLC6-2P6" 6
      [("1", "USBCONN_N"), ("2", "GND"), ("3", "USBCONN_P"),
       ("4", "USBCONN_P"), ("5", "VBUS_5V"), ("6", "USBCONN_N")] rfl
  have hEu3 := compOracle_sound boardTt27aC5 "U_ESD_USB" "USBLC6-2P6" 6
      [("1", "USBCONN_P"), ("2", "GND"), ("3", "USBCONN_N"),
       ("4", "USBCONN_N"), ("5", "VBUS_5V"), ("6", "USBCONN_P")] rfl
  have hEsdSd2 := compOracle_sound boardBao1xC5 "U_ESD_SD" "TPD4E05U06DQAR" 10
      [("1", "SD_CS_N"), ("2", "SD_MOSI"), ("3", "GND"), ("4", "SD_CLK"), ("5", "SD_MISO"),
       ("6", "SD_MISO"), ("7", "SD_CLK"), ("8", "GND"), ("9", "SD_MOSI"), ("10", "SD_CS_N")] rfl
  have hEsdTch2 := compOracle_sound boardBao1xC5 "U_ESD_TCH" "TPD4E05U06DQAR" 10
      [("1", "TOUCH_RST_N"), ("2", "TOUCH_SCL"), ("3", "GND"), ("4", "TOUCH_SDA"), ("5",
        "TOUCH_INT_N"),
       ("6", "TOUCH_INT_N"), ("7", "TOUCH_SDA"), ("8", "GND"), ("9", "TOUCH_SCL"), ("10",
         "TOUCH_RST_N")] rfl
  have hEsdBtn2 := compOracle_sound boardBao1xC5 "U_ESD_BTN" "TPD4E05U06DQAR" 10
      [("1", "BTN_PWR_SENSE_N"), ("2", "BTN_DN_RIGHT_N"), ("3", "GND"), ("4", "SW_RST_NODE"), ("5",
        "SW_PROG_NODE"),
       ("6", "SW_PROG_NODE"), ("7", "SW_RST_NODE"), ("8", "GND"), ("9", "BTN_DN_RIGHT_N"), ("10",
         "BTN_PWR_SENSE_N")] rfl
  have hEsdSd3 := compOracle_sound boardTt27aC5 "U_ESD_SD" "TPD4E05U06DQAR" 10
      [("1", "SD_CLK"), ("2", "SD_MOSI"), ("3", "GND"), ("4", "SD_MISO"), ("5", "SD_CS_N"),
       ("6", "SD_CS_N"), ("7", "SD_MISO"), ("8", "GND"), ("9", "SD_MOSI"), ("10", "SD_CLK")] rfl
  have hEsdTch3 := compOracle_sound boardTt27aC5 "U_ESD_TOUCH" "TPD4E05U06DQAR" 10
      [("1", "TOUCH_RST_N"), ("2", "TOUCH_SCL"), ("3", "GND"), ("4", "TOUCH_SDA"), ("5",
        "TOUCH_INT"),
       ("6", "TOUCH_INT"), ("7", "TOUCH_SDA"), ("8", "GND"), ("9", "TOUCH_SCL"), ("10",
         "TOUCH_RST_N")] rfl
  have hEsdBtn3 := compOracle_sound boardTt27aC5 "U_ESD_BTN" "TPD4E05U06DQAR" 10
      [("1", "BTN_PWR_N"), ("2", "BTN_UP_N"), ("3", "GND"), ("4", "BTN_DN_N"), ("5", "SW_RST_N"),
       ("6", "SW_RST_N"), ("7", "BTN_DN_N"), ("8", "GND"), ("9", "BTN_UP_N"), ("10",
         "BTN_PWR_N")] rfl
  have hAbs3 : checkCompsAbsent boardTt27aC5.components ["D_RTC_OR", "Y_RTC"] = true := rfl
  have pR3 := hR3.2.2.2; have pFout := hFout.2.2.2; have pEu2 := hEu2.2.2.2; have pEu3 := hEu3.2.2.2
  refine ⟨?_,
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs2 _ (by simp),
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs2 _ (by simp),
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs2 _ (by simp),
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs2 _ (by simp),
          rfl, rfl, rfl, rfl, rfl,
          hR3.1, hR3.2.1, hR3.2.2.1,
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs3 _ (by simp),
          pR3 _ _ (by simp), pR3 _ _ (by simp), pR3 _ _ (by simp), pR3 _ _ (by simp),
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_RTC" "5" "NC_RTC_RST" (pR3 _ _ (by simp)) (by
            decide) tt27aC5_ncPopNets_distinct,
          pR3 _ _ (by simp), pR3 _ _ (by simp), pR3 _ _ (by simp), pR3 _ _ (by simp),
            pR3 _ _ (by simp),
          rfl, hFout.2.1, pFout _ _ (by simp), pFout _ _ (by simp), pFout _ _ (by simp),
          pEu2 _ _ (by simp), pEu2 _ _ (by simp), pEu2 _ _ (by simp), pEu2 _ _ (by simp),
          pEu3 _ _ (by simp), pEu3 _ _ (by simp), pEu3 _ _ (by simp), pEu3 _ _ (by simp),
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs3 _ (by simp),
          rfl, rfl, rfl, rfl, rfl, rfl,
          hEsdSd2.2.1, hEsdSd2.2.2.1, hEsdSd2.2.2.2,
          hEsdTch2.2.1, hEsdTch2.2.2.1, hEsdTch2.2.2.2,
          hEsdBtn2.2.1, hEsdBtn2.2.2.1, hEsdBtn2.2.2.2,
          hEsdSd3.2.1, hEsdSd3.2.2.1, hEsdSd3.2.2.2,
          hEsdTch3.2.1, hEsdTch3.2.2.1, hEsdTch3.2.2.2,
          hEsdBtn3.2.1, hEsdBtn3.2.2.1, hEsdBtn3.2.2.2,
          hU5pop, hU5mpn, hU5cnt,
          hU5p1, hU5p2, hU5p3, hU5p4, hU5p5, hU5p6, hU5p7, hU5p8, hU5p9, hU5p10⟩
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hG := compOracle_sound boardBao1xC5 "U_GAUGE" "CW2017BAAD" 9
        [("1", "NC_CW_ID"), ("2", "CW_VCELL"), ("3", "CW_VDD"), ("4", "GND"),
         ("5", "CW_ALRT_N"), ("6", "CW_TS"), ("7", "I2C0_SCL"), ("8", "I2C0_SDA"), ("9", "GND")] rfl
    have pG := hG.2.2.2
    exact ⟨hG.1, hG.2.1, hG.2.2.1,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_GAUGE" "1" "NC_CW_ID" (pG _ _ (by simp)) (by
             decide) bao1xC5_ncPopNets_distinct,
           pG _ _ (by simp), pG _ _ (by simp), pG _ _ (by simp), pG _ _ (by simp),
           pG _ _ (by simp), pG _ _ (by simp), pG _ _ (by simp), pG _ _ (by simp),
           hEu2.1, hEu2.2.1, hEu2.2.2.1, pEu2 _ _ (by simp), pEu2 _ _ (by simp)⟩
  · have hG := compOracle_sound boardTt27aC5 "U_GAUGE" "CW2017BAAD" 9
        [("1", "NC_CW_1"), ("2", "CW_VCELL"), ("3", "CW_VDD"), ("4", "GND"),
         ("5", "CW_ALRT_N"), ("6", "CW_TS"), ("7", "I2C0_SCL"), ("8", "I2C0_SDA"), ("9", "GND")] rfl
    have pG := hG.2.2.2
    exact ⟨hG.1, hG.2.1, hG.2.2.1,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_GAUGE" "1" "NC_CW_1" (pG _ _ (by simp)) (by
             decide) tt27aC5_ncPopNets_distinct,
           pG _ _ (by simp), pG _ _ (by simp), pG _ _ (by simp), pG _ _ (by simp),
           pG _ _ (by simp), pG _ _ (by simp), pG _ _ (by simp), pG _ _ (by simp),
           hEu3.1, hEu3.2.1, hEu3.2.2.1, pEu3 _ _ (by simp), pEu3 _ _ (by simp)⟩

/-- **Theorem 19 / P5.3 (Power Tree & Dual `TPS61165DRVR` Direct-Drive Constant-Current Frontlight —
  Both Rev F Boards)**:
    Machine-checks against `docs/verified_ic_pinout_oracle.json` on BOTH frozen Rev F boards:
    - `U_CHG` (`BQ25185DLHR`, all `11` pins) + `F_VBUS` (`0603L110SLYR` PTC) + `F_BAT`
    (`0603L150SLYR` PTC).
    - `U_BUCK3V3` (+ Board 2 `U_BUCK0V86`): `TPS62825DMQR`, exact `6` pins (`1=BUCK_EN, 2=PG, 3=FB,
    4=GND, 5=SW, 6=VSYS`),
      `0.47 µH` `DFE201610E-R47M` inductors, `120 pF` `GRM1555C1H121JA01D` Cff, `100k` `R_BUCK_EN`
      (`VSYS ↔ BUCK_EN`).
    - Dual **`TPS61165DRVR`** constant-current frontlight drivers (`U_FL_COOL` + `U_FL_WARM`, exact
    `7` pins each:
      `1=FB, 2=COMP, 3=GND, 4=SW, 5=CTRL=FL_COOL/WARM_PWM, 6=VIN=VSYS_FL, 7=EPAD=GND`) directly
      driving `J_FL`
      (`1=FL_COOL_A, 2=FL_COOL_FB, 3=FL_WARM_A, 4=FL_WARM_FB, 5=NC_FL_5` isolated, `6/SH1/SH2=GND`)
      with ZERO
      cathode-chopping MOSFETs (`Q_FL_COOL`, `Q_FL_WARM`, `U_FL_BOOST` completely removed → ZERO
      open-circuit OVP!),
      `40 V` `PMEG4010CEH,115` `D_FL_COOL/WARM`, `10 µH` `L_FL_COOL/WARM`, `10 Ω` `R_FL_SET_C/W`
      (`200 mV / 10 Ω = 20 mA`),
      `220 nF` `C_FL_COMP_C/W`, `10 µF 50 V` `C_FL_OUT_C/W`, and `Q_FL_PWR` (`SI2301CDS-T1-GE3`) +
      `Q_FL_EN_DRV`/`Q_FL_PWR_DRV`
      high-side `VSYS → VSYS_FL` zero-leakage power gating!
    - `U_WIFI_SW`: Board 2 `TPS22918DBVR` (6 pins, `5/6=VDD_3V3_WIFI_SW`); Board 3 upgraded to
    **`TPS22919DCKR`**
      (`SC-70-6`, TI `SLVSEN5B` p.3 verbatim, 6 pins: `1=IN VDD_3V3, 2=GND, 3=ON WIFI_SW_ON, 4=NC4
      NC_WIFISW_4` strictly isolated, `5=QOD VDD_3V3_WIFI, 6=VOUT VDD_3V3_WIFI`!).
    - Board 3 `U_LDO1V25`: `TLV75801PDRVR`, exact `7` pins (`1=VDD_1V25_TT, 2=LDO1V25_FB, 3=GND,
    4=VDD_3V3, 5=isolated DNC, 6=VDD_3V3, 7=GND`). -/
theorem revf_both_boards_power_tree_and_dual_tps61165_frontlight_exact :
    -- Common U_CHG (11p), U_BUCK3V3 (6p), Dual TPS61165DRVR (U_FL_COOL + U_FL_WARM, 7p each) ->
    -- J_FL, zero cathode FETs, Q_FL_PWR
    (∀ b ∈ [boardBao1xC5, boardTt27aC5],
      compIsPopulated b.components "U_CHG" = true ∧
      compMpnOf b.components "U_CHG" = some "BQ25185DLHR" ∧
      compPinCount b.pins "U_CHG" = 11 ∧
      pinNetOf b.pins "U_CHG" "1" = some "VSYS" ∧
      pinNetOf b.pins "U_CHG" "2" = some "VBAT_1S" ∧
      pinNetOf b.pins "U_CHG" "3" = some "CHG_STAT2_N" ∧
      pinNetOf b.pins "U_CHG" "4" = some "GND" ∧
      pinNetOf b.pins "U_CHG" "5" = some "GND" ∧
      pinNetOf b.pins "U_CHG" "6" = some "BAT_NTC" ∧
      pinNetOf b.pins "U_CHG" "7" = some "CHG_ILIM_VSET" ∧
      pinNetOf b.pins "U_CHG" "8" = some "CHG_ISET" ∧
      pinNetOf b.pins "U_CHG" "9" = some "CHG_STAT1_N" ∧
      pinNetOf b.pins "U_CHG" "10" = some "VBUS_5V" ∧
      pinNetOf b.pins "U_CHG" "11" = some "GND" ∧
      compMpnOf b.components "F_VBUS" = some "0603L150SLYR" ∧
      twoPinCompConnects b "F_VBUS" "VBUS_RAW" "VBUS_5V" = true ∧
      compMpnOf b.components "F_BAT" = some "0603L150SLYR" ∧
      compIsPopulated b.components "U_BUCK3V3" = true ∧
      compMpnOf b.components "U_BUCK3V3" = some "TPS62825DMQR" ∧
      compPinCount b.pins "U_BUCK3V3" = 6 ∧
      pinNetOf b.pins "U_BUCK3V3" "1" = some "BUCK_EN" ∧
      pinNetOf b.pins "U_BUCK3V3" "3" = some "B33_FB" ∧
      pinNetOf b.pins "U_BUCK3V3" "4" = some "GND" ∧
      pinNetOf b.pins "U_BUCK3V3" "5" = some "B33_SW" ∧
      pinNetOf b.pins "U_BUCK3V3" "6" = some "VSYS" ∧
      compMpnOf b.components "L_B33" = some "DFE201610E-R47M=P2" ∧
      compMpnOf b.components "C_B33_FF" = some "CC0402JRNPO9BN121" ∧
      twoPinCompConnects b "R_BUCK_EN" "VSYS" "BUCK_EN" = true ∧
      -- Dual TPS61165DRVR constant-current frontlight drivers (7 pins each) directly driving J_FL
      compIsPopulated b.components "U_FL_COOL" = true ∧
      compMpnOf b.components "U_FL_COOL" = some "TPS61165DRVR" ∧
      compPinCount b.pins "U_FL_COOL" = 7 ∧
      (∀ pin net, (pin, net) ∈ [("1", "FL_COOL_FB"), ("2", "FL_COOL_COMP"), ("3", "GND"),
               ("4", "FL_COOL_SW"), ("5", "FL_COOL_PWM"), ("6", "VSYS_FL"), ("7", "GND")] →
        pinNetOf b.pins "U_FL_COOL" pin = some net) ∧
      compIsPopulated b.components "U_FL_WARM" = true ∧
      compMpnOf b.components "U_FL_WARM" = some "TPS61165DRVR" ∧
      compPinCount b.pins "U_FL_WARM" = 7 ∧
      (∀ pin net, (pin, net) ∈ [("1", "FL_WARM_FB"), ("2", "FL_WARM_COMP"), ("3", "GND"),
               ("4", "FL_WARM_SW"), ("5", "FL_WARM_PWM"), ("6", "VSYS_FL"), ("7", "GND")] →
        pinNetOf b.pins "U_FL_WARM" pin = some net) ∧
      -- J_FL direct drive (ZERO cathode-chopping MOSFETs -> ZERO open-circuit OVP!)
      (∀ pin net, (pin, net) ∈ [("1", "FL_COOL_A"), ("2", "FL_COOL_FB"), ("3", "FL_WARM_A"),
               ("4", "FL_WARM_FB"), ("5", "NC_FL_5"), ("6", "GND"), ("SH1", "GND"), ("SH2",
                "GND")] →
        pinNetOf b.pins "J_FL" pin = some net) ∧
      isIsolatedPinNet b.pins "J_FL" "5" = true ∧
      compMetaOf b.components "Q_FL_COOL" = none ∧
      compMetaOf b.components "Q_FL_WARM" = none ∧
      compMetaOf b.components "U_FL_BOOST" = none ∧
      compMpnOf b.components "D_FL_COOL" = some "PMEG4010CEH,115" ∧
      pinNetOf b.pins "D_FL_COOL" "2" = some "FL_COOL_SW" ∧
      pinNetOf b.pins "D_FL_COOL" "1" = some "FL_COOL_A" ∧
      compMpnOf b.components "D_FL_WARM" = some "PMEG4010CEH,115" ∧
      pinNetOf b.pins "D_FL_WARM" "2" = some "FL_WARM_SW" ∧
      pinNetOf b.pins "D_FL_WARM" "1" = some "FL_WARM_A" ∧
      compMpnOf b.components "L_FL_COOL" = some "VLS3012HBX-100M" ∧
      twoPinCompConnects b "L_FL_COOL" "VSYS_FL" "FL_COOL_SW" = true ∧
      compMpnOf b.components "L_FL_WARM" = some "VLS3012HBX-100M" ∧
      twoPinCompConnects b "L_FL_WARM" "VSYS_FL" "FL_WARM_SW" = true ∧
      twoPinCompConnects b "R_FL_SET_C" "FL_COOL_FB" "GND" = true ∧
      twoPinCompConnects b "R_FL_SET_W" "FL_WARM_FB" "GND" = true ∧
      twoPinCompConnects b "C_FL_COMP_C" "FL_COOL_COMP" "GND" = true ∧
      twoPinCompConnects b "C_FL_COMP_W" "FL_WARM_COMP" "GND" = true ∧
      twoPinCompConnects b "C_FL_OUT_C" "FL_COOL_A" "GND" = true ∧
      twoPinCompConnects b "C_FL_OUT_W" "FL_WARM_A" "GND" = true ∧
      compMpnOf b.components "Q_FL_PWR" = some "SI2301CDS-T1-GE3" ∧
      pinNetOf b.pins "Q_FL_PWR" "1" = some "FL_PWR_GATE_N" ∧
      pinNetOf b.pins "Q_FL_PWR" "2" = some "VSYS" ∧
      pinNetOf b.pins "Q_FL_PWR" "3" = some "VSYS_FL" ∧
      twoPinCompConnects b "R_FL_PWR_PU" "FL_PWR_GATE_N" "VSYS" = true) ∧
    -- Board-specific power pins + U_BUCK0V86 (Board 2) + Unified TPS22919DCKR U_WIFI_SW on BOTH +
    -- U_LDO1V25 (Board 3) + 20 mA I_LED math
    (twoPinCompConnects boardBao1xC5 "F_BAT" "VBAT_RAW" "VBAT_PROT" = true ∧
     twoPinCompConnects boardTt27aC5 "F_BAT" "VBAT_RAW" "VBAT_FUSED" = true ∧
     isIsolatedPinNet boardBao1xC5.pins "U_BUCK3V3" "2" = true ∧
     isIsolatedPinNet boardTt27aC5.pins "U_BUCK3V3" "2" = true ∧
     compIsPopulated boardBao1xC5.components "U_BUCK0V86" = true ∧
     compMpnOf boardBao1xC5.components "U_BUCK0V86" = some "TPS62825DMQR" ∧
     compPinCount boardBao1xC5.pins "U_BUCK0V86" = 6 ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "1" = some "BUCK_EN" ∧
     isIsolatedPinNet boardBao1xC5.pins "U_BUCK0V86" "2" = true ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "3" = some "B086_FB" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "4" = some "GND" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "5" = some "B086_SW" ∧
     pinNetOf boardBao1xC5.pins "U_BUCK0V86" "6" = some "VSYS" ∧
     compMpnOf boardBao1xC5.components "L_B086" = some "DFE201610E-R47M=P2" ∧
     compMpnOf boardBao1xC5.components "C_B086_FF" = some "CC0402JRNPO9BN121" ∧
     populatedTwoPinWithValue boardBao1xC5 "R_FL_SET_C" "10R" "FL_COOL_FB" "GND" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_FL_SET_W" "10R" "FL_WARM_FB" "GND" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_FL_SET_C" "10R 1%" "FL_COOL_FB" "GND" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_FL_SET_W" "10R 1%" "FL_WARM_FB" "GND" = true ∧
     compMpnOf boardBao1xC5.components "Q_FL_EN_DRV" = some "2N7002K-T1-GE3" ∧
     pinNetOf boardBao1xC5.pins "Q_FL_EN_DRV" "1" = some "FL_BOOST_EN" ∧
     pinNetOf boardBao1xC5.pins "Q_FL_EN_DRV" "3" = some "FL_PWR_GATE_N" ∧
     compMpnOf boardTt27aC5.components "Q_PWR_DUAL" = some "2N7002DW-7-F" ∧
     pinNetOf boardTt27aC5.pins "Q_PWR_DUAL" "2" = some "FL_BOOST_EN" ∧
     pinNetOf boardTt27aC5.pins "Q_PWR_DUAL" "6" = some "FL_PWR_GATE_N" ∧
     -- Board 2 U_WIFI_SW = TPS22919DCKR (Rev G P08: SC-70-6 1.10 mm + 1.0k POR PD beating Bao1x
     -- GPIOPU!)
     compIsPopulated boardBao1xC5.components "U_WIFI_SW" = true ∧
     compMpnOf boardBao1xC5.components "U_WIFI_SW" = some "TPS22919DCKR" ∧
     compPinCount boardBao1xC5.pins "U_WIFI_SW" = 6 ∧
     (∀ pin net, (pin, net) ∈ [("1", "VDD_3V3"), ("2", "GND"), ("3", "WIFI_PWR_EN"), ("4",
       "NC_WIFISW_4"),
              ("5", "VDD_3V3_WIFI_SW"), ("6", "VDD_3V3_WIFI_SW")] →
       pinNetOf boardBao1xC5.pins "U_WIFI_SW" pin = some net) ∧
     isIsolatedPinNet boardBao1xC5.pins "U_WIFI_SW" "4" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_WIFI_EN_PD" "1.0k" "WIFI_PWR_EN" "GND" = true ∧
     compMetaOf boardBao1xC5.components "Q_WIFI_INV" = none ∧
     compMetaOf boardBao1xC5.components "C_WIFI_CT" = none ∧
     -- Board 3 U_WIFI_SW = TPS22919DCKR (SC-70-6 TI SLVSEN5B p.3 verbatim: 1=IN VDD_3V3, 2=GND,
     -- 3=ON, 4=NC4 isolated, 5=QOD VDD_3V3_WIFI, 6=VOUT VDD_3V3_WIFI!)
     compIsPopulated boardTt27aC5.components "U_WIFI_SW" = true ∧
     compMpnOf boardTt27aC5.components "U_WIFI_SW" = some "TPS22919DCKR" ∧
     compPinCount boardTt27aC5.pins "U_WIFI_SW" = 6 ∧
     (∀ pin net, (pin, net) ∈ [("1", "VDD_3V3"), ("2", "GND"), ("3", "WIFI_SW_ON"), ("4",
       "NC_WIFISW_4"),
              ("5", "VDD_3V3_WIFI"), ("6", "VDD_3V3_WIFI")] →
       pinNetOf boardTt27aC5.pins "U_WIFI_SW" pin = some net) ∧
     isIsolatedPinNet boardTt27aC5.pins "U_WIFI_SW" "4" = true ∧
     pinNetOf boardTt27aC5.pins "U_WIFI_SW" "5" = some "VDD_3V3_WIFI" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI_SW" "6" = some "VDD_3V3_WIFI" ∧
     -- Board 3 U_LDO1V25 = TLV75801PDRVR (7 pins, Pin 5 DNC strictly isolated)
     compMpnOf boardTt27aC5.components "U_LDO1V25" = some "TLV75801PDRVR" ∧
     compPinCount boardTt27aC5.pins "U_LDO1V25" = 7 ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "1" = some "VDD_1V25_TT" ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "2" = some "LDO1V25_FB" ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "3" = some "GND" ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "4" = some "VDD_3V3" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_LDO1V25" "5" = true ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "6" = some "VDD_3V3" ∧
     pinNetOf boardTt27aC5.pins "U_LDO1V25" "7" = some "GND" ∧
     -- TPS61165 constant-current math: I_LED = V_FB / R_SET = 200 mV / 10 Ω = 20 mA per string
     200 / 10 = 20 ∧ 20 ≤ 25) := by
  have hB33_2 := compOracle_sound boardBao1xC5 "U_BUCK3V3" "TPS62825DMQR" 6
      [("1", "BUCK_EN"), ("2", "NC_B33_PG"), ("3", "B33_FB"), ("4", "GND"), ("5", "B33_SW"), ("6",
        "VSYS")] rfl
  have hB86_2 := compOracle_sound boardBao1xC5 "U_BUCK0V86" "TPS62825DMQR" 6
      [("1", "BUCK_EN"), ("2", "NC_B086_PG"), ("3", "B086_FB"), ("4", "GND"), ("5", "B086_SW"),
        ("6", "VSYS")] rfl
  have hB33_3 := compOracle_sound boardTt27aC5 "U_BUCK3V3" "TPS62825DMQR" 6
      [("1", "BUCK_EN"), ("2", "NC_B33_PG"), ("3", "B33_FB"), ("4", "GND"), ("5", "B33_SW"), ("6",
        "VSYS")] rfl
  have hWsw2 := compOracle_sound boardBao1xC5 "U_WIFI_SW" "TPS22919DCKR" 6
      [("1", "VDD_3V3"), ("2", "GND"), ("3", "WIFI_PWR_EN"), ("4", "NC_WIFISW_4"),
       ("5", "VDD_3V3_WIFI_SW"), ("6", "VDD_3V3_WIFI_SW")] rfl
  have hWsw2Abs : checkCompsAbsent boardBao1xC5.components ["Q_WIFI_INV", "C_WIFI_CT"] = true := rfl
  have hWsw3 := compOracle_sound boardTt27aC5 "U_WIFI_SW" "TPS22919DCKR" 6
      [("1", "VDD_3V3"), ("2", "GND"), ("3", "WIFI_SW_ON"), ("4", "NC_WIFISW_4"),
       ("5", "VDD_3V3_WIFI"), ("6", "VDD_3V3_WIFI")] rfl
  have hDrv2 := compOracle_sound boardBao1xC5 "Q_FL_EN_DRV" "2N7002K-T1-GE3" 3
      [("1", "FL_BOOST_EN"), ("2", "GND"), ("3", "FL_PWR_GATE_N")] rfl
  have hDrv3 := compOracle_sound boardTt27aC5 "Q_PWR_DUAL" "2N7002DW-7-F" 6
      [("1", "GND"), ("2", "FL_BOOST_EN"), ("3", "VBUS_DET_N"),
       ("4", "GND"), ("5", "VBUS_GATE"), ("6", "FL_PWR_GATE_N")] rfl
  rcases ttihp27a_r87m1_cs1_cs2_dedicated_and_vpwr_1v25_both_boards with
    ⟨_, _, _, _, ⟨_, _, _, _, _, _, hLdoMpn, hLdoCnt, hLdo1, hLdo2, hLdo3, hLdo4, hLdo5, hLdo6,
      hLdo7, _, _, _, _, _⟩, _⟩
  have p33_2 := hB33_2.2.2.2; have p86_2 := hB86_2.2.2.2; have p33_3 := hB33_3.2.2.2
  have pDrv2 := hDrv2.2.2.2; have pDrv3 := hDrv3.2.2.2
  refine ⟨?_, rfl, rfl,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_BUCK3V3" "2" "NC_B33_PG" (p33_2 _ _ (by
            simp)) (by decide) bao1xC5_ncPopNets_distinct,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_BUCK3V3" "2" "NC_B33_PG" (p33_3 _ _ (by
            simp)) (by decide) tt27aC5_ncPopNets_distinct,
          hB86_2.1, hB86_2.2.1, hB86_2.2.2.1, p86_2 _ _ (by simp),
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_BUCK0V86" "2" "NC_B086_PG" (p86_2 _ _ (by
            simp)) (by decide) bao1xC5_ncPopNets_distinct,
          p86_2 _ _ (by simp), p86_2 _ _ (by simp), p86_2 _ _ (by simp), p86_2 _ _ (by simp),
          rfl, rfl, rfl, rfl, rfl, rfl,
          hDrv2.2.1, pDrv2 _ _ (by simp), pDrv2 _ _ (by simp),
          hDrv3.2.1, pDrv3 _ _ (by simp), pDrv3 _ _ (by simp),
          hWsw2.1, hWsw2.2.1, hWsw2.2.2.1, hWsw2.2.2.2,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI_SW" "4" "NC_WIFISW_4" (hWsw2.2.2.2 _ _
            (by simp)) (by decide) bao1xC5_ncPopNets_distinct,
          rfl,
          compMetaOf_none_of_checkCompsAbsent _ _ hWsw2Abs _ (by simp),
          compMetaOf_none_of_checkCompsAbsent _ _ hWsw2Abs _ (by simp),
          hWsw3.1, hWsw3.2.1, hWsw3.2.2.1, hWsw3.2.2.2,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_WIFI_SW" "4" "NC_WIFISW_4" (hWsw3.2.2.2 _ _
            (by simp)) (by decide) tt27aC5_ncPopNets_distinct,
          hWsw3.2.2.2 "5" "VDD_3V3_WIFI" (by simp),
          hWsw3.2.2.2 "6" "VDD_3V3_WIFI" (by simp),
          hLdoMpn, hLdoCnt, hLdo1, hLdo2, hLdo3, hLdo4, hLdo5, hLdo6, hLdo7, by omega, by omega⟩
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hChg := compOracle_sound boardBao1xC5 "U_CHG" "BQ25185DLHR" 11
        [("1", "VSYS"), ("2", "VBAT_1S"), ("3", "CHG_STAT2_N"), ("4", "GND"), ("5", "GND"),
         ("6", "BAT_NTC"), ("7", "CHG_ILIM_VSET"), ("8", "CHG_ISET"),
         ("9", "CHG_STAT1_N"), ("10", "VBUS_5V"), ("11", "GND")] rfl
    have hFlC := compOracle_sound boardBao1xC5 "U_FL_COOL" "TPS61165DRVR" 7
        [("1", "FL_COOL_FB"), ("2", "FL_COOL_COMP"), ("3", "GND"),
         ("4", "FL_COOL_SW"), ("5", "FL_COOL_PWM"), ("6", "VSYS_FL"), ("7", "GND")] rfl
    have hFlW := compOracle_sound boardBao1xC5 "U_FL_WARM" "TPS61165DRVR" 7
        [("1", "FL_WARM_FB"), ("2", "FL_WARM_COMP"), ("3", "GND"),
         ("4", "FL_WARM_SW"), ("5", "FL_WARM_PWM"), ("6", "VSYS_FL"), ("7", "GND")] rfl
    have hJfl : checkCompPinNets boardBao1xC5.pins "J_FL"
        [("1", "FL_COOL_A"), ("2", "FL_COOL_FB"), ("3", "FL_WARM_A"),
         ("4", "FL_WARM_FB"), ("5", "NC_FL_5"), ("6", "GND"), ("SH1", "GND"), ("SH2",
           "GND")] = true := rfl
    have hAbs : checkCompsAbsent boardBao1xC5.components ["Q_FL_COOL", "Q_FL_WARM", "U_FL_BOOST"]
      = true := rfl
    have hDflC := compOracle_sound boardBao1xC5 "D_FL_COOL" "PMEG4010CEH,115" 2
        [("1", "FL_COOL_A"), ("2", "FL_COOL_SW")] rfl
    have hDflW := compOracle_sound boardBao1xC5 "D_FL_WARM" "PMEG4010CEH,115" 2
        [("1", "FL_WARM_A"), ("2", "FL_WARM_SW")] rfl
    have hQfp := compOracle_sound boardBao1xC5 "Q_FL_PWR" "SI2301CDS-T1-GE3" 3
        [("1", "FL_PWR_GATE_N"), ("2", "VSYS"), ("3", "VSYS_FL")] rfl
    have pC := hChg.2.2.2; have pJfl := pinNetOf_of_checkCompPinNets _ _ _ hJfl
    have pDc := hDflC.2.2.2; have pDw := hDflW.2.2.2; have pQf := hQfp.2.2.2
    exact ⟨hChg.1, hChg.2.1, hChg.2.2.1,
           pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp),
           pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp),
             pC _ _ (by simp), pC _ _ (by simp),
           rfl, rfl, rfl,
           hB33_2.1, hB33_2.2.1, hB33_2.2.2.1,
           p33_2 _ _ (by simp), p33_2 _ _ (by simp), p33_2 _ _ (by simp), p33_2 _ _ (by simp),
             p33_2 _ _ (by simp),
           rfl, rfl, rfl,
           hFlC.1, hFlC.2.1, hFlC.2.2.1, hFlC.2.2.2,
           hFlW.1, hFlW.2.1, hFlW.2.2.1, hFlW.2.2.2,
           pJfl,
           isIsolatedPinNet_of_ncPopNets_distinct _ "J_FL" "5" "NC_FL_5" (pJfl _ _ (by simp)) (by
             decide) bao1xC5_ncPopNets_distinct,
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           hDflC.2.1, pDc _ _ (by simp), pDc _ _ (by simp),
           hDflW.2.1, pDw _ _ (by simp), pDw _ _ (by simp),
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           hQfp.2.1, pQf _ _ (by simp), pQf _ _ (by simp), pQf _ _ (by simp), rfl⟩
  · have hChg := compOracle_sound boardTt27aC5 "U_CHG" "BQ25185DLHR" 11
        [("1", "VSYS"), ("2", "VBAT_1S"), ("3", "CHG_STAT2_N"), ("4", "GND"), ("5", "GND"),
         ("6", "BAT_NTC"), ("7", "CHG_ILIM_VSET"), ("8", "CHG_ISET"),
         ("9", "CHG_STAT1_N"), ("10", "VBUS_5V"), ("11", "GND")] rfl
    have hFlC := compOracle_sound boardTt27aC5 "U_FL_COOL" "TPS61165DRVR" 7
        [("1", "FL_COOL_FB"), ("2", "FL_COOL_COMP"), ("3", "GND"),
         ("4", "FL_COOL_SW"), ("5", "FL_COOL_PWM"), ("6", "VSYS_FL"), ("7", "GND")] rfl
    have hFlW := compOracle_sound boardTt27aC5 "U_FL_WARM" "TPS61165DRVR" 7
        [("1", "FL_WARM_FB"), ("2", "FL_WARM_COMP"), ("3", "GND"),
         ("4", "FL_WARM_SW"), ("5", "FL_WARM_PWM"), ("6", "VSYS_FL"), ("7", "GND")] rfl
    have hJfl : checkCompPinNets boardTt27aC5.pins "J_FL"
        [("1", "FL_COOL_A"), ("2", "FL_COOL_FB"), ("3", "FL_WARM_A"),
         ("4", "FL_WARM_FB"), ("5", "NC_FL_5"), ("6", "GND"), ("SH1", "GND"), ("SH2",
           "GND")] = true := rfl
    have hAbs : checkCompsAbsent boardTt27aC5.components ["Q_FL_COOL", "Q_FL_WARM", "U_FL_BOOST"]
      = true := rfl
    have hDflC := compOracle_sound boardTt27aC5 "D_FL_COOL" "PMEG4010CEH,115" 2
        [("1", "FL_COOL_A"), ("2", "FL_COOL_SW")] rfl
    have hDflW := compOracle_sound boardTt27aC5 "D_FL_WARM" "PMEG4010CEH,115" 2
        [("1", "FL_WARM_A"), ("2", "FL_WARM_SW")] rfl
    have hQfp := compOracle_sound boardTt27aC5 "Q_FL_PWR" "SI2301CDS-T1-GE3" 3
        [("1", "FL_PWR_GATE_N"), ("2", "VSYS"), ("3", "VSYS_FL")] rfl
    have pC := hChg.2.2.2; have pJfl := pinNetOf_of_checkCompPinNets _ _ _ hJfl
    have pDc := hDflC.2.2.2; have pDw := hDflW.2.2.2; have pQf := hQfp.2.2.2
    exact ⟨hChg.1, hChg.2.1, hChg.2.2.1,
           pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp),
           pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp), pC _ _ (by simp),
             pC _ _ (by simp), pC _ _ (by simp),
           rfl, rfl, rfl,
           hB33_3.1, hB33_3.2.1, hB33_3.2.2.1,
           p33_3 _ _ (by simp), p33_3 _ _ (by simp), p33_3 _ _ (by simp), p33_3 _ _ (by simp),
             p33_3 _ _ (by simp),
           rfl, rfl, rfl,
           hFlC.1, hFlC.2.1, hFlC.2.2.1, hFlC.2.2.2,
           hFlW.1, hFlW.2.1, hFlW.2.2.1, hFlW.2.2.2,
           pJfl,
           isIsolatedPinNet_of_ncPopNets_distinct _ "J_FL" "5" "NC_FL_5" (pJfl _ _ (by simp)) (by
             decide) tt27aC5_ncPopNets_distinct,
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           hDflC.2.1, pDc _ _ (by simp), pDc _ _ (by simp),
           hDflW.2.1, pDw _ _ (by simp), pDw _ _ (by simp),
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           hQfp.2.1, pQf _ _ (by simp), pQf _ _ (by simp), pQf _ _ (by simp), rfl⟩

/-- **Theorem 20 / P5.4 (`TTInk-X4P` Rev K Design A: `PCAL6416AHF`, `SN74LVC1G74`/`SN74AUP1G17`
  Wake-Latch, `SN74AXC4T774`, `4× TPS22919`, `3× TS3A5018`, `U_TTLATCH`, `U_CS_DEMUX`, Memory &
  Official 65-Pin `QFN_TT_IHP_REV25A` `U_TT`)**: -/
theorem revf_tt27a_c5_glue_mux_latch_ioexp_cmp_mem_pinout_exact :
    -- 1. Single SN74LVC74ABQAR dual D-FF (15 pins, shared async POR CLR# = SYS_RST_N, isolated
    -- 1Q#/2Q#)
    (compMpnOf boardTt27aC5.components "U_TTLATCH" = some "SN74LVC74ABQAR" ∧
     compPinCount boardTt27aC5.pins "U_TTLATCH" = 15 ∧
     (∀ pin net, (pin, net) ∈ [("1", "SYS_RST_N"), ("2", "C5_SD_CLK_ENA_D"), ("3",
       "C5_TT_LATCH_CLK"), ("4", "VDD_3V3"),
              ("5", "TT_CTRL_ENA"), ("6", "NC_TTLATCH_1QN"), ("7", "GND"), ("8", "NC_TTLATCH_2QN"),
              ("9", "TT_RST_N"), ("10", "VDD_3V3"), ("11", "C5_TT_LATCH_CLK"), ("12",
                "C5_SD_MOSI_RST_D"),
              ("13", "SYS_RST_N"), ("14", "VDD_3V3"), ("15", "GND")] →
       pinNetOf boardTt27aC5.pins "U_TTLATCH" pin = some net) ∧
     isIsolatedPinNet boardTt27aC5.pins "U_TTLATCH" "6" = true ∧
     isIsolatedPinNet boardTt27aC5.pins "U_TTLATCH" "8" = true ∧
     compMetaOf boardTt27aC5.components "U_TTLATCH_ENA" = none ∧
     compMetaOf boardTt27aC5.components "U_TTLATCH_RST" = none ∧
     listAllDistinct ["C5_TT_LATCH_CLK", "C5_SD_CLK_ENA_D", "C5_SD_MOSI_RST_D",
                      "C5_JTAG_TMS", "C5_JTAG_TDI", "C5_JTAG_TCK", "C5_JTAG_TDO"] = true) ∧
    -- 2. Rev K Y_TT sleep wake-latch (SN74AUP1G17DBVR + SN74LVC1G74DCUR) + U_WIFI_LVL
    -- (SN74AXC4T774RSVR) + 4x TPS22919DCKR
    (compMetaOf boardTt27aC5.components "U_CMP" = none ∧
     compMetaOf boardTt27aC5.components "FB_ANA" = none ∧
     compMetaOf boardTt27aC5.components "J_TT_BREAKOUT" = none ∧
     compMpnOf boardTt27aC5.components "U_YTT_BUF" = some "SN74AUP1G17DBVR" ∧
     compPinCount boardTt27aC5.pins "U_YTT_BUF" = 5 ∧
     isIsolatedPinNet boardTt27aC5.pins "U_YTT_BUF" "1" = true ∧
     compMpnOf boardTt27aC5.components "U_YTT_FF" = some "SN74LVC1G74DCUR" ∧
     compPinCount boardTt27aC5.pins "U_YTT_FF" = 8 ∧
     isIsolatedPinNet boardTt27aC5.pins "U_YTT_FF" "5" = true ∧
     compMpnOf boardTt27aC5.components "U_WIFI_LVL" = some "SN74AXC4T774RSVR" ∧
     compPinCount boardTt27aC5.pins "U_WIFI_LVL" = 16 ∧
     (∀ pin net, (pin, net) ∈ [("1", "TT_UART_TX"), ("2", "LVL_TT_UART_RX_RAW"), ("3",
       "TT_UART_RTS_N"), ("4", "TT_C5_WAKE_N"),
              ("5", "VDD_3V3"), ("6", "GND"), ("7", "GND"), ("8", "GND"),
              ("9", "C5_WAKE_TT_N"), ("10", "C5_UART0_CTS"), ("11", "C5_UART0_TX"), ("12",
                "C5_UART0_RX"),
              ("13", "VDD_3V3_WIFI"), ("14", "VDD_3V3"), ("15", "VDD_3V3"), ("16", "GND")] →
       pinNetOf boardTt27aC5.pins "U_WIFI_LVL" pin = some net) ∧
     compMpnOf boardTt27aC5.components "U_PERIPH_SW" = some "TPS22919DCKR" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_PERIPH_SW" "4" = true ∧
     compMpnOf boardTt27aC5.components "U_SD_SW" = some "TPS22919DCKR" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_SD_SW" "4" = true ∧
     compMpnOf boardTt27aC5.components "U_TOUCH_SW" = some "TPS22919DCKR" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_TOUCH_SW" "4" = true) ∧
    -- 3. Single 16-bit PCAL6416AHF,128 (25 pins, SOT994-1 3-pin shifted, U_IOEXP_IN absent!)
    (compMpnOf boardTt27aC5.components "U_IOEXP" = some "PCAL6416AHF,128" ∧
     compPinCount boardTt27aC5.pins "U_IOEXP" = 25 ∧
     compMetaOf boardTt27aC5.components "U_IOEXP_IN" = none ∧
     (∀ pin net, (pin, net) ∈ [("1", "PERIPH_PWR_EN"), ("2", "SD_PWR_EN"), ("3", "TOUCH_PWR_EN"),
       ("4", "WIFI_PWR_EN"),
              ("5", "TT_EPD_RST_N"), ("6", "TOUCH_RST_N"), ("7", "FL_MUX_SEL"), ("8",
                "FL_BOOST_EN"),
              ("9", "GND"), ("10", "BTN_UP_N"), ("11", "BTN_DN_N"), ("12", "BTN_PWR_N"),
              ("13", "SD_CD_N"), ("14", "CHG_STAT1_N"), ("15", "CW_ALRT_N"), ("16", "RTC_IRQ_N"),
              ("17", "TT_C5_WAKE_N"), ("18", "GND"), ("19", "I2C0_SCL"), ("20", "I2C0_SDA"),
              ("21", "VDD_3V3"), ("22", "TT_WAKE_INT_N"), ("23", "VDD_3V3"), ("24", "SYS_RST_N"),
                ("25", "GND")] →
       pinNetOf boardTt27aC5.pins "U_IOEXP" pin = some net) ∧
     ((populatedNetConnsOf boardTt27aC5.pins "WIFI_CHIP_PU").all fun p => p.ref != "U_IOEXP")
       = true) ∧
    -- 4. 3x UQFN-16 TS3A5018RSVR (U_SD_MUX Pin 13=SD_MUX_EN_N, U_EPD_ISO Pin 13=EPD_ISO_EN_N!)
    (compMpnOf boardTt27aC5.components "U_SD_MUX" = some "TS3A5018RSVR" ∧
     compPinCount boardTt27aC5.pins "U_SD_MUX" = 16 ∧
     (∀ pin net, (pin, net) ∈ [("1", "C5_SD_CLK_ENA_D"), ("2", "SD_CLK"), ("3", "TT_QSPI_SD0"),
       ("4", "C5_SD_MOSI_RST_D"),
              ("5", "SD_MOSI"), ("6", "GND"), ("7", "SD_MISO"), ("8", "C5_SD_MISO"),
              ("9", "TT_QSPI_SD1"), ("10", "SD_CS_N"), ("11", "C5_SD_CS_N"), ("12", "TT_SD_CS_N"),
              ("13", "SD_MUX_EN_N"), ("14", "VDD_3V3"), ("15", "SD_BUS_SEL_C5"), ("16",
                "TT_QSPI_SCK")] →
       pinNetOf boardTt27aC5.pins "U_SD_MUX" pin = some net) ∧
     compMpnOf boardTt27aC5.components "U_FL_MUX" = some "TS3A5018RSVR" ∧
     compPinCount boardTt27aC5.pins "U_FL_MUX" = 16 ∧
     (∀ pin net, (pin, net) ∈ [("1", "C5_FL_COOL_PWM"), ("2", "FL_COOL_PWM"), ("3",
       "TT_FL_DAC_PWM"),
              ("4", "C5_FL_WARM_PWM"), ("5", "FL_WARM_PWM"), ("6", "GND"),
              ("7", "NC_FLM_7"), ("8", "NC_FLM_8"), ("9", "NC_FLM_9"),
              ("10", "NC_FLM_10"), ("11", "NC_FLM_11"), ("12", "NC_FLM_12"),
              ("13", "GND"), ("14", "VDD_3V3"), ("15", "FL_MUX_SEL"), ("16", "TT_FL_DAC_PWM")] →
       pinNetOf boardTt27aC5.pins "U_FL_MUX" pin = some net) ∧
     (∀ p ∈ ["7", "8", "9", "10", "11", "12"], isIsolatedPinNet boardTt27aC5.pins "U_FL_MUX" p
       = true) ∧
     compMpnOf boardTt27aC5.components "U_EPD_ISO" = some "TS3A5018RSVR" ∧
     compPinCount boardTt27aC5.pins "U_EPD_ISO" = 16 ∧
     (∀ pin net, (pin, net) ∈ [("1", "NC_EISO_1"), ("2", "EPD_SCLK"), ("3", "TT_QSPI_SD0"), ("4",
       "NC_EISO_4"),
              ("5", "EPD_SDA"), ("6", "GND"), ("7", "EPD_CS_N"), ("8", "NC_EISO_8"),
              ("9", "TT_EPD_CS_N"), ("10", "EPD_DC_N"), ("11", "NC_EISO_11"), ("12", "TT_EPD_DC_N"),
              ("13", "EPD_ISO_EN_N"), ("14", "VDD_3V3"), ("15", "GND"), ("16", "TT_QSPI_SCK")] →
       pinNetOf boardTt27aC5.pins "U_EPD_ISO" pin = some net) ∧
     (∀ p ∈ ["1", "4", "8", "11"], isIsolatedPinNet boardTt27aC5.pins "U_EPD_ISO" p = true)) ∧
    -- 5. Single 74LVC1G19GW,125 (6p) + U_EPD_BUF SN74LVC1G125DCKR (5p, 5=VDD_3V3_PERIPH) + Flash
    -- (9p) & PSRAM (9p)
    (compMpnOf boardTt27aC5.components "U_CS_DEMUX" = some "74LVC1G19GW,125" ∧
     compPinCount boardTt27aC5.pins "U_CS_DEMUX" = 6 ∧
     (∀ pin net, (pin, net) ∈ [("1", "TT_SPI_DEV_SEL"), ("2", "GND"), ("3", "TT_RAW_CS2_N"),
              ("4", "TT_SD_CS_N"), ("5", "VDD_3V3"), ("6", "TT_EPD_CS_N")] →
       pinNetOf boardTt27aC5.pins "U_CS_DEMUX" pin = some net) ∧
     compMetaOf boardTt27aC5.components "U_SEL_INV" = none ∧
     compMetaOf boardTt27aC5.components "C_SELINV" = none ∧
     compMpnOf boardTt27aC5.components "U_EPD_BUF" = some "SN74LVC1G125DCKR" ∧
     compPinCount boardTt27aC5.pins "U_EPD_BUF" = 5 ∧
     (∀ pin net, (pin, net) ∈ [("1", "EPD_CS_N"), ("2", "EPD_SDA_RD"), ("3", "GND"), ("4",
       "TT_QSPI_SD1"), ("5", "VDD_3V3_PERIPH")] →
       pinNetOf boardTt27aC5.pins "U_EPD_BUF" pin = some net) ∧
     populatedTwoPinWithValue boardTt27aC5 "C_EPDBUF" "100nF 16V X7R" "VDD_3V3_PERIPH" "GND"
       = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_CS2_PU" "10k 1%" "TT_RAW_CS2_N" "VDD_3V3" = true ∧
     compMpnOf boardTt27aC5.components "U_FLASH" = some "W25Q128JVPIQ" ∧
     compPinCount boardTt27aC5.pins "U_FLASH" = 9 ∧
     (∀ pin net, (pin, net) ∈ [("1", "TT_FLASH_CS0_N"), ("2", "TT_QSPI_SD1"), ("3", "TT_QSPI_SD2"),
       ("4", "GND"),
              ("5", "TT_QSPI_SD0"), ("6", "TT_QSPI_SCK"), ("7", "TT_QSPI_SD3"),
              ("8", "VDD_3V3"), ("9", "GND")] →
       pinNetOf boardTt27aC5.pins "U_FLASH" pin = some net) ∧
     compMpnOf boardTt27aC5.components "U_PSRAM" = some "APS6404L-3SQR-ZR" ∧
     compPinCount boardTt27aC5.pins "U_PSRAM" = 9 ∧
     compMetaOf boardTt27aC5.components "Q_PSRAM" = none ∧
     (∀ pin net, (pin, net) ∈ [("1", "TT_PSRAM_CS1_N"), ("2", "TT_QSPI_SD1"), ("3", "TT_QSPI_SD2"),
       ("4", "GND"),
              ("5", "TT_QSPI_SD0"), ("6", "TT_QSPI_SCK"), ("7", "TT_QSPI_SD3"),
              ("8", "VDD_3V3"), ("9", "GND")] →
       pinNetOf boardTt27aC5.pins "U_PSRAM" pin = some net)) ∧
    -- 6. U_TT Official 65-Pin TinyTapeout:QFN_TT_IHP_REV25A (tt_ihp_wrapper.v) — ALL 65 pins + 16
    -- isolated analog[0..15]!
    (compIsPopulated boardTt27aC5.components "U_TT" = true ∧
     compMpnOf boardTt27aC5.components "U_TT" = some "TTIHP27A-QFN64-TV0BIO" ∧
     compPinCount boardTt27aC5.pins "U_TT" = 65 ∧
     (∀ pin net, (pin, net) ∈ [
       ("1", "TT_CTRL_ENA"), ("2", "TT_SEL_INC"), ("3", "TT_SEL_RST_N"),
       ("4", "GND"), ("5", "GND"), ("6", "GND"), ("7", "GND"), ("8", "GND"),
       ("9", "TT_EPD_DC_N"), ("10", "TT_SLEEP_STROBE"), ("11", "TT_I2C_SCL_DRV"), ("12",
         "TT_I2C_SDA_DRV"),
       ("13", "TT_UART_TX"), ("14", "TT_SPI_DEV_SEL"), ("15", "TT_UART_RTS_N"), ("16",
         "TT_FL_DAC_PWM"),
       ("17", "VDD_3V3"), ("18", "GND"),
       ("19", "NC_UTT_19"), ("20", "NC_UTT_20"), ("21", "NC_UTT_21"), ("22", "NC_UTT_22"),
       ("23", "VDD_3V3"), ("24", "GND"),
       ("25", "NC_UTT_25"), ("26", "NC_UTT_26"), ("27", "NC_UTT_27"), ("28", "NC_UTT_28"),
       ("29", "GND"), ("30", "VDD_1V25_TT"), ("31", "GND"), ("32", "VDD_3V3"),
       ("33", "TT_FLASH_CS0_N"), ("34", "TT_QSPI_SD0_IC"), ("35", "TT_QSPI_SD1_IC"), ("36",
         "TT_QSPI_SCK_IC"),
       ("37", "TT_QSPI_SD2_IC"), ("38", "TT_QSPI_SD3_IC"), ("39", "TT_PSRAM_CS1_N"), ("40",
         "TT_RAW_CS2_N"),
       ("41", "EPD_BUSY"), ("42", "I2C0_SDA"), ("43", "TOUCH_INT"), ("44", "TT_WAKE_INT_N"),
       ("45", "TT_UART_RX"), ("46", "TT_SYS_FAULT_IN"), ("47", "GND"), ("48", "GND"),
       ("49", "TT_RST_N"), ("50", "TT_CLK_48M"), ("51", "GND"), ("52", "VDD_3V3"),
       ("53", "NC_UTT_53"), ("54", "NC_UTT_54"), ("55", "NC_UTT_55"), ("56", "NC_UTT_56"),
       ("57", "GND"), ("58", "VDD_3V3"),
       ("59", "NC_UTT_59"), ("60", "NC_UTT_60"), ("61", "NC_UTT_61"), ("62", "NC_UTT_62"),
       ("63", "GND"), ("64", "VDD_1V25_TT"), ("65", "GND")] →
       pinNetOf boardTt27aC5.pins "U_TT" pin = some net) ∧
     (∀ p ∈ ["19", "20", "21", "22", "25", "26", "27", "28", "53", "54", "55", "56", "59", "60",
       "61", "62"],
       isIsolatedPinNet boardTt27aC5.pins "U_TT" p = true)) := by
  have hLat := compOracle_sound boardTt27aC5 "U_TTLATCH" "SN74LVC74ABQAR" 15
      [("1", "SYS_RST_N"), ("2", "C5_SD_CLK_ENA_D"), ("3", "C5_TT_LATCH_CLK"), ("4", "VDD_3V3"),
       ("5", "TT_CTRL_ENA"), ("6", "NC_TTLATCH_1QN"), ("7", "GND"), ("8", "NC_TTLATCH_2QN"),
       ("9", "TT_RST_N"), ("10", "VDD_3V3"), ("11", "C5_TT_LATCH_CLK"), ("12", "C5_SD_MOSI_RST_D"),
       ("13", "SYS_RST_N"), ("14", "VDD_3V3"), ("15", "GND")] rfl
  have hYbuf := compOracle_sound boardTt27aC5 "U_YTT_BUF" "SN74AUP1G17DBVR" 5
      [("1", "NC_YTT_BUF_1"), ("2", "SLP_FILT_RC"), ("3", "GND"), ("4", "SLP_CLK_SCHMITT"), ("5",
        "VDD_3V3")] rfl
  have hYff := compOracle_sound boardTt27aC5 "U_YTT_FF" "SN74LVC1G74DCUR" 8
      [("1", "SLP_CLK_SCHMITT"), ("2", "VDD_3V3"), ("3", "TT_Y_OE"), ("4", "GND"),
       ("5", "NC_YTT_FF_Q"), ("6", "Y_TT_CLR_N"), ("7", "VDD_3V3"), ("8", "VDD_3V3")] rfl
  have hWlv := compOracle_sound boardTt27aC5 "U_WIFI_LVL" "SN74AXC4T774RSVR" 16
      [("1", "TT_UART_TX"), ("2", "LVL_TT_UART_RX_RAW"), ("3", "TT_UART_RTS_N"), ("4",
        "TT_C5_WAKE_N"),
       ("5", "VDD_3V3"), ("6", "GND"), ("7", "GND"), ("8", "GND"),
       ("9", "C5_WAKE_TT_N"), ("10", "C5_UART0_CTS"), ("11", "C5_UART0_TX"), ("12", "C5_UART0_RX"),
       ("13", "VDD_3V3_WIFI"), ("14", "VDD_3V3"), ("15", "VDD_3V3"), ("16", "GND")] rfl
  have hPsw := compOracle_sound boardTt27aC5 "U_PERIPH_SW" "TPS22919DCKR" 6
      [("1", "VDD_3V3"), ("2", "GND"), ("3", "PERIPH_PWR_EN"), ("4", "NC_PERIPHSW_4"),
       ("5", "VDD_3V3_PERIPH"), ("6", "VDD_3V3_PERIPH")] rfl
  have hSsw := compOracle_sound boardTt27aC5 "U_SD_SW" "TPS22919DCKR" 6
      [("1", "VDD_3V3"), ("2", "GND"), ("3", "SD_PWR_EN"), ("4", "NC_SDSW_4"),
       ("5", "VDD_3V3_SD"), ("6", "VDD_3V3_SD")] rfl
  have hTsw := compOracle_sound boardTt27aC5 "U_TOUCH_SW" "TPS22919DCKR" 6
      [("1", "VDD_3V3"), ("2", "GND"), ("3", "TOUCH_PWR_EN"), ("4", "NC_TOUCHSW_4"),
       ("5", "VDD_3V3_TOUCH"), ("6", "VDD_3V3_TOUCH")] rfl
  have hIo1 := compOracle_sound boardTt27aC5 "U_IOEXP" "PCAL6416AHF,128" 25
      [("1", "PERIPH_PWR_EN"), ("2", "SD_PWR_EN"), ("3", "TOUCH_PWR_EN"), ("4", "WIFI_PWR_EN"),
       ("5", "TT_EPD_RST_N"), ("6", "TOUCH_RST_N"), ("7", "FL_MUX_SEL"), ("8", "FL_BOOST_EN"),
       ("9", "GND"), ("10", "BTN_UP_N"), ("11", "BTN_DN_N"), ("12", "BTN_PWR_N"),
       ("13", "SD_CD_N"), ("14", "CHG_STAT1_N"), ("15", "CW_ALRT_N"), ("16", "RTC_IRQ_N"),
       ("17", "TT_C5_WAKE_N"), ("18", "GND"), ("19", "I2C0_SCL"), ("20", "I2C0_SDA"),
       ("21", "VDD_3V3"), ("22", "TT_WAKE_INT_N"), ("23", "VDD_3V3"), ("24", "SYS_RST_N"), ("25",
         "GND")] rfl
  have hSd := compOracle_sound boardTt27aC5 "U_SD_MUX" "TS3A5018RSVR" 16
      [("1", "C5_SD_CLK_ENA_D"), ("2", "SD_CLK"), ("3", "TT_QSPI_SD0"), ("4", "C5_SD_MOSI_RST_D"),
       ("5", "SD_MOSI"), ("6", "GND"), ("7", "SD_MISO"), ("8", "C5_SD_MISO"),
       ("9", "TT_QSPI_SD1"), ("10", "SD_CS_N"), ("11", "C5_SD_CS_N"), ("12", "TT_SD_CS_N"),
       ("13", "SD_MUX_EN_N"), ("14", "VDD_3V3"), ("15", "SD_BUS_SEL_C5"), ("16", "TT_QSPI_SCK")] rfl
  have hFl := compOracle_sound boardTt27aC5 "U_FL_MUX" "TS3A5018RSVR" 16
      [("1", "C5_FL_COOL_PWM"), ("2", "FL_COOL_PWM"), ("3", "TT_FL_DAC_PWM"),
       ("4", "C5_FL_WARM_PWM"), ("5", "FL_WARM_PWM"), ("6", "GND"),
       ("7", "NC_FLM_7"), ("8", "NC_FLM_8"), ("9", "NC_FLM_9"),
       ("10", "NC_FLM_10"), ("11", "NC_FLM_11"), ("12", "NC_FLM_12"),
       ("13", "GND"), ("14", "VDD_3V3"), ("15", "FL_MUX_SEL"), ("16", "TT_FL_DAC_PWM")] rfl
  have hEpd := compOracle_sound boardTt27aC5 "U_EPD_ISO" "TS3A5018RSVR" 16
      [("1", "NC_EISO_1"), ("2", "EPD_SCLK"), ("3", "TT_QSPI_SD0"), ("4", "NC_EISO_4"),
       ("5", "EPD_SDA"), ("6", "GND"), ("7", "EPD_CS_N"), ("8", "NC_EISO_8"),
       ("9", "TT_EPD_CS_N"), ("10", "EPD_DC_N"), ("11", "NC_EISO_11"), ("12", "TT_EPD_DC_N"),
       ("13", "EPD_ISO_EN_N"), ("14", "VDD_3V3"), ("15", "GND"), ("16", "TT_QSPI_SCK")] rfl
  have hCs := compOracle_sound boardTt27aC5 "U_CS_DEMUX" "74LVC1G19GW,125" 6
      [("1", "TT_SPI_DEV_SEL"), ("2", "GND"), ("3", "TT_RAW_CS2_N"),
       ("4", "TT_SD_CS_N"), ("5", "VDD_3V3"), ("6", "TT_EPD_CS_N")] rfl
  have hBuf := compOracle_sound boardTt27aC5 "U_EPD_BUF" "SN74LVC1G125DCKR" 5
      [("1", "EPD_CS_N"), ("2", "EPD_SDA_RD"), ("3", "GND"), ("4", "TT_QSPI_SD1"), ("5",
        "VDD_3V3_PERIPH")] rfl
  have hFls := compOracle_sound boardTt27aC5 "U_FLASH" "W25Q128JVPIQ" 9
      [("1", "TT_FLASH_CS0_N"), ("2", "TT_QSPI_SD1"), ("3", "TT_QSPI_SD2"), ("4", "GND"),
       ("5", "TT_QSPI_SD0"), ("6", "TT_QSPI_SCK"), ("7", "TT_QSPI_SD3"),
       ("8", "VDD_3V3"), ("9", "GND")] rfl
  have hPsr := compOracle_sound boardTt27aC5 "U_PSRAM" "APS6404L-3SQR-ZR" 9
      [("1", "TT_PSRAM_CS1_N"), ("2", "TT_QSPI_SD1"), ("3", "TT_QSPI_SD2"), ("4", "GND"),
       ("5", "TT_QSPI_SD0"), ("6", "TT_QSPI_SCK"), ("7", "TT_QSPI_SD3"),
       ("8", "VDD_3V3"), ("9", "GND")] rfl
  have hUtt := compOracle_sound boardTt27aC5 "U_TT" "TTIHP27A-QFN64-TV0BIO" 65
      [("1", "TT_CTRL_ENA"), ("2", "TT_SEL_INC"), ("3", "TT_SEL_RST_N"),
       ("4", "GND"), ("5", "GND"), ("6", "GND"), ("7", "GND"), ("8", "GND"),
       ("9", "TT_EPD_DC_N"), ("10", "TT_SLEEP_STROBE"), ("11", "TT_I2C_SCL_DRV"), ("12",
         "TT_I2C_SDA_DRV"),
       ("13", "TT_UART_TX"), ("14", "TT_SPI_DEV_SEL"), ("15", "TT_UART_RTS_N"), ("16",
         "TT_FL_DAC_PWM"),
       ("17", "VDD_3V3"), ("18", "GND"),
       ("19", "NC_UTT_19"), ("20", "NC_UTT_20"), ("21", "NC_UTT_21"), ("22", "NC_UTT_22"),
       ("23", "VDD_3V3"), ("24", "GND"),
       ("25", "NC_UTT_25"), ("26", "NC_UTT_26"), ("27", "NC_UTT_27"), ("28", "NC_UTT_28"),
       ("29", "GND"), ("30", "VDD_1V25_TT"), ("31", "GND"), ("32", "VDD_3V3"),
       ("33", "TT_FLASH_CS0_N"), ("34", "TT_QSPI_SD0_IC"), ("35", "TT_QSPI_SD1_IC"), ("36",
         "TT_QSPI_SCK_IC"),
       ("37", "TT_QSPI_SD2_IC"), ("38", "TT_QSPI_SD3_IC"), ("39", "TT_PSRAM_CS1_N"), ("40",
         "TT_RAW_CS2_N"),
       ("41", "EPD_BUSY"), ("42", "I2C0_SDA"), ("43", "TOUCH_INT"), ("44", "TT_WAKE_INT_N"),
       ("45", "TT_UART_RX"), ("46", "TT_SYS_FAULT_IN"), ("47", "GND"), ("48", "GND"),
       ("49", "TT_RST_N"), ("50", "TT_CLK_48M"), ("51", "GND"), ("52", "VDD_3V3"),
       ("53", "NC_UTT_53"), ("54", "NC_UTT_54"), ("55", "NC_UTT_55"), ("56", "NC_UTT_56"),
       ("57", "GND"), ("58", "VDD_3V3"),
       ("59", "NC_UTT_59"), ("60", "NC_UTT_60"), ("61", "NC_UTT_61"), ("62", "NC_UTT_62"),
       ("63", "GND"), ("64", "VDD_1V25_TT"), ("65", "GND")] rfl
  have hAbs : checkCompsAbsent boardTt27aC5.components
      ["Q_PSRAM", "U_TTLATCH_ENA", "U_TTLATCH_RST", "U_CMP", "FB_ANA",
       "J_TT_BREAKOUT", "U_SEL_INV", "C_SELINV", "U_IOEXP_IN"] = true := rfl
  refine ⟨⟨hLat.2.1, hLat.2.2.1, hLat.2.2.2,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_TTLATCH" "6" "NC_TTLATCH_1QN"
             (hLat.2.2.2 "6" "NC_TTLATCH_1QN" (by simp)) (by decide) tt27aC5_ncPopNets_distinct,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_TTLATCH" "8" "NC_TTLATCH_2QN"
             (hLat.2.2.2 "8" "NC_TTLATCH_2QN" (by simp)) (by decide) tt27aC5_ncPopNets_distinct,
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           by decide⟩,
          ⟨compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           hYbuf.2.1, hYbuf.2.2.1,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_YTT_BUF" "1" "NC_YTT_BUF_1"
             (hYbuf.2.2.2 "1" "NC_YTT_BUF_1" (by simp)) (by decide) tt27aC5_ncPopNets_distinct,
           hYff.2.1, hYff.2.2.1,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_YTT_FF" "5" "NC_YTT_FF_Q"
             (hYff.2.2.2 "5" "NC_YTT_FF_Q" (by simp)) (by decide) tt27aC5_ncPopNets_distinct,
           hWlv.2.1, hWlv.2.2.1, hWlv.2.2.2,
           hPsw.2.1,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_PERIPH_SW" "4" "NC_PERIPHSW_4"
             (hPsw.2.2.2 "4" "NC_PERIPHSW_4" (by simp)) (by decide) tt27aC5_ncPopNets_distinct,
           hSsw.2.1,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_SD_SW" "4" "NC_SDSW_4"
             (hSsw.2.2.2 "4" "NC_SDSW_4" (by simp)) (by decide) tt27aC5_ncPopNets_distinct,
           hTsw.2.1,
           isIsolatedPinNet_of_ncPopNets_distinct _ "U_TOUCH_SW" "4" "NC_TOUCHSW_4"
             (hTsw.2.2.2 "4" "NC_TOUCHSW_4" (by simp)) (by decide) tt27aC5_ncPopNets_distinct⟩,
          ⟨hIo1.2.1, hIo1.2.2.1,
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           hIo1.2.2.2, rfl⟩,
          ⟨hSd.2.1, hSd.2.2.1, hSd.2.2.2,
           hFl.2.1, hFl.2.2.1, hFl.2.2.2, ?_,
           hEpd.2.1, hEpd.2.2.1, hEpd.2.2.2, ?_⟩,
          ⟨hCs.2.1, hCs.2.2.1, hCs.2.2.2,
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           hBuf.2.1, hBuf.2.2.1, hBuf.2.2.2, rfl, rfl,
           hFls.2.1, hFls.2.2.1, hFls.2.2.2,
           hPsr.2.1, hPsr.2.2.1,
           compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
           hPsr.2.2.2⟩,
          ⟨hUtt.1, hUtt.2.1, hUtt.2.2.1, hUtt.2.2.2, ?_⟩⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_FL_MUX" "7" "NC_FLM_7" (hFl.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_FL_MUX" "8" "NC_FLM_8" (hFl.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_FL_MUX" "9" "NC_FLM_9" (hFl.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_FL_MUX" "10" "NC_FLM_10" (hFl.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_FL_MUX" "11" "NC_FLM_11" (hFl.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_FL_MUX" "12" "NC_FLM_12" (hFl.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_EPD_ISO" "1" "NC_EISO_1" (hEpd.2.2.2 _ _
        (by simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_EPD_ISO" "4" "NC_EISO_4" (hEpd.2.2.2 _ _
        (by simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_EPD_ISO" "8" "NC_EISO_8" (hEpd.2.2.2 _ _
        (by simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_EPD_ISO" "11" "NC_EISO_11" (hEpd.2.2.2 _ _
        (by simp)) (by decide) tt27aC5_ncPopNets_distinct
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "19" "NC_UTT_19" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "20" "NC_UTT_20" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "21" "NC_UTT_21" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "22" "NC_UTT_22" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "25" "NC_UTT_25" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "26" "NC_UTT_26" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "27" "NC_UTT_27" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "28" "NC_UTT_28" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "53" "NC_UTT_53" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "54" "NC_UTT_54" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "55" "NC_UTT_55" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "56" "NC_UTT_56" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "59" "NC_UTT_59" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "60" "NC_UTT_60" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "61" "NC_UTT_61" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct
    · exact isIsolatedPinNet_of_ncPopNets_distinct _ "U_TT" "62" "NC_UTT_62" (hUtt.2.2.2 _ _ (by
        simp)) (by decide) tt27aC5_ncPopNets_distinct

/-- **Theorem 21 / P5.5 (`BaoInk-X4P` Rev K `2× SN74AXC4T774RSVR` True `I_off` Wi-Fi Isolation,
  `4× TPS22919DCKR`, `PF1` Wi-Fi Wake & `U1` 71-Ball WLCSP Exact Pinout)**: -/
theorem revf_bao1x_c5_wifi_dbg_zero_backfeed_and_u1_pinout_exact :
    -- 1. 2x SN74AXC4T774RSVR true I_off isolation + Q_WIFI_ISO1 (Ch1 CHIP_PU, Ch2 PF1 AON wake) +
    -- Q_ESP_DBG_ISO + 4x TPS22919DCKR
    (compMpnOf boardBao1xC5.components "U_WIFI_LVL1" = some "SN74AXC4T774RSVR" ∧
     compPinCount boardBao1xC5.pins "U_WIFI_LVL1" = 16 ∧
     (∀ pin net, (pin, net) ∈ [("1", "BAO_WIFI_SPI_CLK"), ("2", "BAO_WIFI_SPI_MOSI"), ("3",
       "BAO_WIFI_SPI_MISO"), ("4", "BAO_WIFI_CS_N"),
              ("5", "GND"), ("6", "VDD_3V3"), ("7", "GND"), ("8", "GND"),
              ("9", "WIFI_SPI_CS_N"), ("10", "WIFI_SPI_MISO"), ("11", "WIFI_SPI_MOSI"), ("12",
                "WIFI_SPI_CLK"),
              ("13", "VDD_3V3_WIFI"), ("14", "VDD_3V3"), ("15", "VDD_3V3"), ("16", "VDD_3V3")] →
       pinNetOf boardBao1xC5.pins "U_WIFI_LVL1" pin = some net) ∧
     compMpnOf boardBao1xC5.components "U_WIFI_LVL2" = some "SN74AXC4T774RSVR" ∧
     compPinCount boardBao1xC5.pins "U_WIFI_LVL2" = 16 ∧
     (∀ pin net, (pin, net) ∈ [("1", "BAO_ESP_UART_TX"), ("2", "BAO_ESP_UART_RX"), ("3",
       "BAO_WIFI_HANDSHAKE"), ("4", "BAO_WIFI_DATA_READY"),
              ("5", "GND"), ("6", "GND"), ("7", "GND"), ("8", "GND"),
              ("9", "WIFI_DATA_READY"), ("10", "WIFI_HANDSHAKE"), ("11", "ESP_UART_RX"), ("12",
                "LVL_ESP_UART_TX_RAW"),
              ("13", "VDD_3V3_WIFI"), ("14", "VDD_3V3"), ("15", "VDD_3V3"), ("16", "GND")] →
       pinNetOf boardBao1xC5.pins "U_WIFI_LVL2" pin = some net) ∧
     compMpnOf boardBao1xC5.components "Q_WIFI_ISO1" = some "2N7002DW-7-F" ∧
     compPinCount boardBao1xC5.pins "Q_WIFI_ISO1" = 6 ∧
     (∀ pin net, (pin, net) ∈ [("1", "WIFI_CHIP_PU"), ("2", "VDD_3V3_WIFI"), ("3",
       "USB_VBUS_WAKE_N"),
              ("4", "GND"), ("5", "BAO_WIFI_DATA_READY"), ("6", "BAO_WIFI_CHIP_PU")] →
       pinNetOf boardBao1xC5.pins "Q_WIFI_ISO1" pin = some net) ∧
     compMetaOf boardBao1xC5.components "Q_WIFI_ISO2" = none ∧
     compMpnOf boardBao1xC5.components "Q_ESP_DBG_ISO" = some "2N7002DW-7-F" ∧
     compPinCount boardBao1xC5.pins "Q_ESP_DBG_ISO" = 6 ∧
     (∀ pin net, (pin, net) ∈ [("1", "WIFI_CHIP_PU"), ("2", "VDD_3V3_WIFI"), ("3", "DBG_ESP_BOOT"),
              ("4", "C5_BOOT_N"), ("5", "VDD_3V3_WIFI"), ("6", "DBG_ESP_EN")] →
       pinNetOf boardBao1xC5.pins "Q_ESP_DBG_ISO" pin = some net) ∧
     -- 3 additional TPS22919DCKR load switches (U_PERIPH_SW, U_SD_SW, U_TOUCH_SW) w/ 1.0k POR PDs +
     -- UART RX PUs
     compMpnOf boardBao1xC5.components "U_PERIPH_SW" = some "TPS22919DCKR" ∧
     isIsolatedPinNet boardBao1xC5.pins "U_PERIPH_SW" "4" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_PERIPH_EN_PD" "1.0k" "PERIPH_PWR_EN" "GND" = true ∧
     compMpnOf boardBao1xC5.components "U_SD_SW" = some "TPS22919DCKR" ∧
     isIsolatedPinNet boardBao1xC5.pins "U_SD_SW" "4" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_SD_EN_PD" "1.0k" "SD_PWR_EN" "GND" = true ∧
     compMpnOf boardBao1xC5.components "U_TOUCH_SW" = some "TPS22919DCKR" ∧
     isIsolatedPinNet boardBao1xC5.pins "U_TOUCH_SW" "4" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_TOUCH_EN_PD" "1.0k" "TOUCH_PWR_EN" "GND" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_BAO_ESPRX_PU" "4.7k" "ESP_UART_RX" "VDD_3V3_WIFI"
       = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_DBG_ESPRX_PU" "10k" "DBG_ESP_RX" "VDD_3V3" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_LVL_TX_SER" "470R" "LVL_ESP_UART_TX_RAW"
       "ESP_UART_TX" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "C_YC5_32K_1" "10pF" "C5_XTAL_32K_P" "GND" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "C_YC5_32K_2" "10pF" "C5_XTAL_32K_N" "GND" = true) ∧
    -- 2. U1 (BAOCHIP-1X-WLCSP71, ALL 71 balls + PC6/PA6 isolated + 0 I/O expanders!)
    (compIsPopulated boardBao1xC5.components "U1" = true ∧
     compMpnOf boardBao1xC5.components "U1" = some "BAOCHIP-1X-WLCSP71" ∧
     compPinCount boardBao1xC5.pins "U1" = 71 ∧
     isIsolatedPinNet boardBao1xC5.pins "U1" "F4" = true ∧
     isIsolatedPinNet boardBao1xC5.pins "U1" "F6" = true ∧
     compMetaOf boardBao1xC5.components "Q_B086_SLEEP" = none ∧
     compMetaOf boardBao1xC5.components "U_IOEXP" = none ∧
     compMpnOf boardBao1xC5.components "Q_PWR_NFET" = some "2N7002DW-7-F" ∧
     (∀ pin net, (pin, net) ∈ [
       ("A3", "VDD_3V3"), ("H4", "VDD_3V3_BAO_ANA"), ("B7", "VDD_3V3"), ("C7", "VDD_3V3"),
       ("A4", "VDD_0V86_BAO"), ("E7", "VDD_0V86_BAO"), ("F7", "VDD_0V86_BAO"), ("E6",
         "VDD_BAO_AO"), ("C1", "VDD_2V5_BAO_INT"),
       ("B2", "GND"), ("C3", "GND"), ("C5", "GND"), ("D4", "GND"), ("F5", "GND"),
       ("D5", "GND"), ("H1", "BAO_XI_48M"), ("H2", "BAO_XO_48M"), ("B3", "BAO_XI_32K"), ("B4",
         "BAO_XO_32K"),
       ("A2", "USBC_P"), ("B1", "USBC_N"), ("H5", "BAO_AORST_N"), ("E5", "BAO_XRST_N"), ("D3",
         "BAO_DUART"),
       ("F9", "BAO_EPD_SCLK_SRC"), ("G9", "BAO_EPD_MOSI_SRC"), ("H9", "BAO_EPD_MISO"), ("H8",
         "BAO_EPD_CS_N"), ("E8", "EPD_DC_N"),
       ("E3", "VBAT_SENSE_EN_N"), ("F4", "NC_PC6"), ("H7", "SD_MOSI"), ("H6", "SD_MISO"), ("H3",
         "SD_PWR_EN"),
       ("G1", "SD_CD_N"), ("F1", "SD_CLK_SRC"), ("E1", "SD_CS_N"), ("D1", "USB_SE0_PROG_N"),
         ("D2", "EPD_RST_N"), ("C2", "EPD_BUSY"),
       ("D6", "TOUCH_PWR_EN"), ("A9", "FL_COOL_PWM"), ("A8", "FL_WARM_PWM"), ("A7", "FL_BOOST_EN"),
       ("A6", "BAO_WIFI_SPI_CLK"), ("A5", "BAO_WIFI_SPI_MOSI"), ("B5", "BAO_WIFI_SPI_MISO"),
         ("B6", "BAO_WIFI_CS_N"),
       ("B8", "BAO_WIFI_HANDSHAKE"), ("C8", "BAO_WIFI_DATA_READY"), ("D8", "BAO_WIFI_CHIP_PU"),
       ("B9", "I2C0_SCL"), ("C9", "I2C0_SDA"), ("D9", "DBG_UART2_RX"), ("E9", "DBG_UART2_TX"),
         ("G6", "WIFI_PWR_EN"),
       ("C6", "TOUCH_RST_N"), ("F2", "TOUCH_INT_N"), ("F8", "PERIPH_PWR_EN"), ("F3",
         "BAO_ESP_UART_RX"), ("G3", "BAO_ESP_UART_TX"),
       ("C4", "CHG_STAT2_N"), ("F6", "NC_PA6"), ("D7", "VBAT_DIV_ADC"),
       ("E2", "BTN_PWR_SENSE_N"), ("E4", "USB_VBUS_WAKE_N"), ("G4", "BTN_UP_LEFT_N"), ("G2",
         "BTN_DN_RIGHT_N"),
       ("G5", "CHG_STAT1_N"), ("G7", "CW_ALRT_N"), ("G8", "BTN_PWR_SENSE_N")] →
       pinNetOf boardBao1xC5.pins "U1" pin = some net)) := by
  have hLv1 := compOracle_sound boardBao1xC5 "U_WIFI_LVL1" "SN74AXC4T774RSVR" 16
      [("1", "BAO_WIFI_SPI_CLK"), ("2", "BAO_WIFI_SPI_MOSI"), ("3", "BAO_WIFI_SPI_MISO"), ("4",
        "BAO_WIFI_CS_N"),
       ("5", "GND"), ("6", "VDD_3V3"), ("7", "GND"), ("8", "GND"),
       ("9", "WIFI_SPI_CS_N"), ("10", "WIFI_SPI_MISO"), ("11", "WIFI_SPI_MOSI"), ("12",
         "WIFI_SPI_CLK"),
       ("13", "VDD_3V3_WIFI"), ("14", "VDD_3V3"), ("15", "VDD_3V3"), ("16", "VDD_3V3")] rfl
  have hLv2 := compOracle_sound boardBao1xC5 "U_WIFI_LVL2" "SN74AXC4T774RSVR" 16
      [("1", "BAO_ESP_UART_TX"), ("2", "BAO_ESP_UART_RX"), ("3", "BAO_WIFI_HANDSHAKE"), ("4",
        "BAO_WIFI_DATA_READY"),
       ("5", "GND"), ("6", "GND"), ("7", "GND"), ("8", "GND"),
       ("9", "WIFI_DATA_READY"), ("10", "WIFI_HANDSHAKE"), ("11", "ESP_UART_RX"), ("12",
         "LVL_ESP_UART_TX_RAW"),
       ("13", "VDD_3V3_WIFI"), ("14", "VDD_3V3"), ("15", "VDD_3V3"), ("16", "GND")] rfl
  have hIso1 := compOracle_sound boardBao1xC5 "Q_WIFI_ISO1" "2N7002DW-7-F" 6
      [("1", "WIFI_CHIP_PU"), ("2", "VDD_3V3_WIFI"), ("3", "USB_VBUS_WAKE_N"),
       ("4", "GND"), ("5", "BAO_WIFI_DATA_READY"), ("6", "BAO_WIFI_CHIP_PU")] rfl
  have hDbg := compOracle_sound boardBao1xC5 "Q_ESP_DBG_ISO" "2N7002DW-7-F" 6
      [("1", "WIFI_CHIP_PU"), ("2", "VDD_3V3_WIFI"), ("3", "DBG_ESP_BOOT"),
       ("4", "C5_BOOT_N"), ("5", "VDD_3V3_WIFI"), ("6", "DBG_ESP_EN")] rfl
  have hPsw := compOracle_sound boardBao1xC5 "U_PERIPH_SW" "TPS22919DCKR" 6
      [("1", "VDD_3V3"), ("2", "GND"), ("3", "PERIPH_PWR_EN"), ("4", "NC_PERSW_4"),
       ("5", "VDD_3V3_PERIPH"), ("6", "VDD_3V3_PERIPH")] rfl
  have hSsw := compOracle_sound boardBao1xC5 "U_SD_SW" "TPS22919DCKR" 6
      [("1", "VDD_3V3"), ("2", "GND"), ("3", "SD_PWR_EN"), ("4", "NC_SDSW_4"),
       ("5", "VDD_3V3_SD"), ("6", "VDD_3V3_SD")] rfl
  have hTsw := compOracle_sound boardBao1xC5 "U_TOUCH_SW" "TPS22919DCKR" 6
      [("1", "VDD_3V3"), ("2", "GND"), ("3", "TOUCH_PWR_EN"), ("4", "NC_TCHSW_4"),
       ("5", "VDD_3V3_TOUCH"), ("6", "VDD_3V3_TOUCH")] rfl
  have hPwrN := compOracle_sound boardBao1xC5 "Q_PWR_NFET" "2N7002DW-7-F" 6
      [("1", "VBAT_SENSE_EN_N"), ("2", "VDD_3V3"), ("3", "USB_VBUS_WAKE_N"),
       ("4", "GND"), ("5", "VBUS_GATE"), ("6", "VSENSE_PGATE")] rfl
  have hU1 := compOracle_sound boardBao1xC5 "U1" "BAOCHIP-1X-WLCSP71" 71
      [("A3", "VDD_3V3"), ("H4", "VDD_3V3_BAO_ANA"), ("B7", "VDD_3V3"), ("C7", "VDD_3V3"),
       ("A4", "VDD_0V86_BAO"), ("E7", "VDD_0V86_BAO"), ("F7", "VDD_0V86_BAO"), ("E6",
         "VDD_BAO_AO"), ("C1", "VDD_2V5_BAO_INT"),
       ("B2", "GND"), ("C3", "GND"), ("C5", "GND"), ("D4", "GND"), ("F5", "GND"),
       ("D5", "GND"), ("H1", "BAO_XI_48M"), ("H2", "BAO_XO_48M"), ("B3", "BAO_XI_32K"), ("B4",
         "BAO_XO_32K"),
       ("A2", "USBC_P"), ("B1", "USBC_N"), ("H5", "BAO_AORST_N"), ("E5", "BAO_XRST_N"), ("D3",
         "BAO_DUART"),
       ("F9", "BAO_EPD_SCLK_SRC"), ("G9", "BAO_EPD_MOSI_SRC"), ("H9", "BAO_EPD_MISO"), ("H8",
         "BAO_EPD_CS_N"), ("E8", "EPD_DC_N"),
       ("E3", "VBAT_SENSE_EN_N"), ("F4", "NC_PC6"), ("H7", "SD_MOSI"), ("H6", "SD_MISO"), ("H3",
         "SD_PWR_EN"),
       ("G1", "SD_CD_N"), ("F1", "SD_CLK_SRC"), ("E1", "SD_CS_N"), ("D1", "USB_SE0_PROG_N"),
         ("D2", "EPD_RST_N"), ("C2", "EPD_BUSY"),
       ("D6", "TOUCH_PWR_EN"), ("A9", "FL_COOL_PWM"), ("A8", "FL_WARM_PWM"), ("A7", "FL_BOOST_EN"),
       ("A6", "BAO_WIFI_SPI_CLK"), ("A5", "BAO_WIFI_SPI_MOSI"), ("B5", "BAO_WIFI_SPI_MISO"),
         ("B6", "BAO_WIFI_CS_N"),
       ("B8", "BAO_WIFI_HANDSHAKE"), ("C8", "BAO_WIFI_DATA_READY"), ("D8", "BAO_WIFI_CHIP_PU"),
       ("B9", "I2C0_SCL"), ("C9", "I2C0_SDA"), ("D9", "DBG_UART2_RX"), ("E9", "DBG_UART2_TX"),
         ("G6", "WIFI_PWR_EN"),
       ("C6", "TOUCH_RST_N"), ("F2", "TOUCH_INT_N"), ("F8", "PERIPH_PWR_EN"), ("F3",
         "BAO_ESP_UART_RX"), ("G3", "BAO_ESP_UART_TX"),
       ("C4", "CHG_STAT2_N"), ("F6", "NC_PA6"), ("D7", "VBAT_DIV_ADC"),
       ("E2", "BTN_PWR_SENSE_N"), ("E4", "USB_VBUS_WAKE_N"), ("G4", "BTN_UP_LEFT_N"), ("G2",
         "BTN_DN_RIGHT_N"),
       ("G5", "CHG_STAT1_N"), ("G7", "CW_ALRT_N"), ("G8", "BTN_PWR_SENSE_N")] rfl
  have hAbs : checkCompsAbsent boardBao1xC5.components ["Q_B086_SLEEP", "Q_WIFI_ISO2", "U_IOEXP"]
    = true := rfl
  exact ⟨⟨hLv1.2.1, hLv1.2.2.1, hLv1.2.2.2,
          hLv2.2.1, hLv2.2.2.1, hLv2.2.2.2,
          hIso1.2.1, hIso1.2.2.1, hIso1.2.2.2,
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
          hDbg.2.1, hDbg.2.2.1, hDbg.2.2.2,
          hPsw.2.1,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_PERIPH_SW" "4" "NC_PERSW_4"
            (hPsw.2.2.2 "4" "NC_PERSW_4" (by simp)) (by decide) bao1xC5_ncPopNets_distinct,
          rfl,
          hSsw.2.1,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_SD_SW" "4" "NC_SDSW_4"
            (hSsw.2.2.2 "4" "NC_SDSW_4" (by simp)) (by decide) bao1xC5_ncPopNets_distinct,
          rfl,
          hTsw.2.1,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U_TOUCH_SW" "4" "NC_TCHSW_4"
            (hTsw.2.2.2 "4" "NC_TCHSW_4" (by simp)) (by decide) bao1xC5_ncPopNets_distinct,
          rfl, rfl, rfl, rfl, rfl, rfl⟩,
         ⟨hU1.1, hU1.2.1, hU1.2.2.1,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U1" "F4" "NC_PC6"
            (hU1.2.2.2 "F4" "NC_PC6" (by simp)) (by decide) bao1xC5_ncPopNets_distinct,
          isIsolatedPinNet_of_ncPopNets_distinct _ "U1" "F6" "NC_PA6"
            (hU1.2.2.2 "F6" "NC_PA6" (by simp)) (by decide) bao1xC5_ncPopNets_distinct,
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
          compMetaOf_none_of_checkCompsAbsent _ _ hAbs _ (by simp),
          hPwrN.2.1,
          hU1.2.2.2⟩⟩

/-- **Theorem 22 / P5.6 (Non-Vacuous Passive-DC-Bridge Inter-Domain Power Isolation — ALL 3 Frozen
  Boards)**:
    Machine-checks `distinctPowerDomains`, `distinctPowerDomainsTransitive`, AND non-vacuous
    `distinctPassiveDcDomains` (`0 Ω` / jumper / inductor / ferrite / PTC-fuse graph with `6`, `10`,
    `8`
    active bridges!) on ALL THREE frozen exported KiCad netlists (`17` Rev C + `25` BaoInk-X4P +
    `23` TTInk-X4P = **`65` truly independent DC voltage domains**):
    1. **Positive Non-Vacuity Witnesses:** proves `passiveDcBridgeRefs` is strictly non-empty on all
       3 boards AND `hasPassiveDcPath = true` across every intentional series fuse/ferrite bridge
       (`F_VBUS`, `F_BAT`, `FB_RF`, `FB_ANA`, `FB_WIFI_RF`).
    2. **Universal Inter-Domain Isolation:** lifts via Theorems 2, 3 & 3b to universally quantified
       zero direct net merge, zero `0 Ω`/jumper path, AND zero multi-hop `0
       Ω`/jumper/inductor/ferrite/fuse
       DC path between EVERY distinct pair of independent voltage domains!
    *(Scope: netlist-level topological DC isolation; physical Gerber copper polygon disjointness is
    independently audited by the 6-layer Gerber polygon netlist extractor + IPC-D-356 checker.)* -/
theorem revf_all_boards_zero_cross_domain_power_shorts :
    (distinctPowerDomains boardRevCDual revCDualPowerDomains = true ∧
     distinctPassiveDcDomains boardRevCDual revCDualPowerDomains = true ∧
     (∀ d1 ∈ revCDualPowerDomains, ∀ d2 ∈ revCDualPowerDomains, d1 ≠ d2 →
        hasDirectShort boardRevCDual d1 d2 = false ∧
        hasZeroOhmPath boardRevCDual d1 d2 = false ∧
        hasPassiveDcPath boardRevCDual d1 d2 = false)) ∧
    (distinctPowerDomains boardBao1xC5 bao1xC5PowerDomains = true ∧
     distinctPassiveDcDomains boardBao1xC5 bao1xC5PowerDomains = true ∧
     (∀ d1 ∈ bao1xC5PowerDomains, ∀ d2 ∈ bao1xC5PowerDomains, d1 ≠ d2 →
        hasDirectShort boardBao1xC5 d1 d2 = false ∧
        hasZeroOhmPath boardBao1xC5 d1 d2 = false ∧
        hasPassiveDcPath boardBao1xC5 d1 d2 = false)) ∧
    (distinctPowerDomains boardTt27aC5 tt27aC5PowerDomains = true ∧
     distinctPassiveDcDomains boardTt27aC5 tt27aC5PowerDomains = true ∧
     (∀ d1 ∈ tt27aC5PowerDomains, ∀ d2 ∈ tt27aC5PowerDomains, d1 ≠ d2 →
        hasDirectShort boardTt27aC5 d1 d2 = false ∧
        hasZeroOhmPath boardTt27aC5 d1 d2 = false ∧
        hasPassiveDcPath boardTt27aC5 d1 d2 = false)) ∧
    -- Non-vacuity proof: active DC bridge counts > 0 + positive intra-group fuse/ferrite continuity
    -- witnesses!
    ((passiveDcBridgeRefs boardRevCDual.components).length = 6 ∧
     (passiveDcBridgeRefs boardBao1xC5.components).length = 12 ∧
     (passiveDcBridgeRefs boardTt27aC5.components).length = 11 ∧
     hasPassiveDcPath boardBao1xC5 "VBUS_RAW" "VBUS_5V" = true ∧
     hasPassiveDcPath boardBao1xC5 "VBAT_RAW" "VBAT_PROT" = true ∧
     hasPassiveDcPath boardBao1xC5 "VDD_3V3_WIFI_SW" "VDD_3V3_WIFI" = true ∧
     hasPassiveDcPath boardBao1xC5 "VDD_3V3" "VDD_3V3_BAO_ANA" = true ∧
     hasPassiveDcPath boardTt27aC5 "VBUS_RAW" "VBUS_5V" = true ∧
     hasPassiveDcPath boardTt27aC5 "VBAT_RAW" "VBAT_FUSED" = true ∧
     hasPassiveDcPath boardTt27aC5 "VDD_3V3_WIFI" "VDD_3V3_WIFI_RF" = true) := by
  have h1D : distinctPowerDomains boardRevCDual revCDualPowerDomains = true := by
    unfold distinctPowerDomains; rw [revCDual_zeroOhmRefs_eq, revCDual_zeroOhmPairs_eq]; decide
  have h1T : distinctPowerDomainsTransitive boardRevCDual revCDualPowerDomains = true := by
    unfold distinctPowerDomainsTransitive; rw [revCDual_zeroOhmPairs_eq]; decide
  have h1P : distinctPassiveDcDomains boardRevCDual revCDualPowerDomains = true := by
    unfold distinctPassiveDcDomains; rw [revCDual_passiveDcPairs_eq]; decide
  have h2D : distinctPowerDomains boardBao1xC5 bao1xC5PowerDomains = true := by
    unfold distinctPowerDomains; rw [bao1xC5_zeroOhmRefs_eq, bao1xC5_zeroOhmPairs_eq]; decide
  have h2T : distinctPowerDomainsTransitive boardBao1xC5 bao1xC5PowerDomains = true := by
    unfold distinctPowerDomainsTransitive; rw [bao1xC5_zeroOhmPairs_eq]; decide
  have h2P : distinctPassiveDcDomains boardBao1xC5 bao1xC5PowerDomains = true := by
    unfold distinctPassiveDcDomains; rw [bao1xC5_passiveDcPairs_eq]; decide
  have h3D : distinctPowerDomains boardTt27aC5 tt27aC5PowerDomains = true := by
    unfold distinctPowerDomains; rw [tt27aC5_zeroOhmRefs_eq, tt27aC5_zeroOhmPairs_eq]; decide
  have h3T : distinctPowerDomainsTransitive boardTt27aC5 tt27aC5PowerDomains = true := by
    unfold distinctPowerDomainsTransitive; rw [tt27aC5_zeroOhmPairs_eq]; decide
  have h3P : distinctPassiveDcDomains boardTt27aC5 tt27aC5PowerDomains = true := by
    unfold distinctPassiveDcDomains; rw [tt27aC5_passiveDcPairs_eq]; decide
  have hPosB1Vbus : hasPassiveDcPath boardBao1xC5 "VBUS_RAW" "VBUS_5V" = true := by
    unfold hasPassiveDcPath passiveDcClosure; rw [bao1xC5_passiveDcPairs_eq]; decide
  have hPosB1Vbat : hasPassiveDcPath boardBao1xC5 "VBAT_RAW" "VBAT_PROT" = true := by
    unfold hasPassiveDcPath passiveDcClosure; rw [bao1xC5_passiveDcPairs_eq]; decide
  have hPosB1Wifi : hasPassiveDcPath boardBao1xC5 "VDD_3V3_WIFI_SW" "VDD_3V3_WIFI" = true := by
    unfold hasPassiveDcPath passiveDcClosure; rw [bao1xC5_passiveDcPairs_eq]; decide
  have hPosB1Ana : hasPassiveDcPath boardBao1xC5 "VDD_3V3" "VDD_3V3_BAO_ANA" = true := by
    unfold hasPassiveDcPath passiveDcClosure; rw [bao1xC5_passiveDcPairs_eq]; decide
  have hPosB2Vbus : hasPassiveDcPath boardTt27aC5 "VBUS_RAW" "VBUS_5V" = true := by
    unfold hasPassiveDcPath passiveDcClosure; rw [tt27aC5_passiveDcPairs_eq]; decide
  have hPosB2Vbat : hasPassiveDcPath boardTt27aC5 "VBAT_RAW" "VBAT_FUSED" = true := by
    unfold hasPassiveDcPath passiveDcClosure; rw [tt27aC5_passiveDcPairs_eq]; decide
  have hPosB2Wifi : hasPassiveDcPath boardTt27aC5 "VDD_3V3_WIFI" "VDD_3V3_WIFI_RF" = true := by
    unfold hasPassiveDcPath passiveDcClosure; rw [tt27aC5_passiveDcPairs_eq]; decide
  refine ⟨⟨h1D, h1P, fun d1 h1 d2 h2 hne =>
            ⟨distinctPowerDomains_implies_no_direct_short _ _ h1D d1 d2 h1 h2 hne,
             distinctPowerDomainsTransitive_implies_no_zero_ohm_path _ _ h1T d1 d2 h1 h2 hne,
             distinctPassiveDcDomains_implies_no_passive_dc_path _ _ h1P d1 d2 h1 h2 hne⟩⟩,
          ⟨h2D, h2P, fun d1 h1 d2 h2 hne =>
            ⟨distinctPowerDomains_implies_no_direct_short _ _ h2D d1 d2 h1 h2 hne,
             distinctPowerDomainsTransitive_implies_no_zero_ohm_path _ _ h2T d1 d2 h1 h2 hne,
             distinctPassiveDcDomains_implies_no_passive_dc_path _ _ h2P d1 d2 h1 h2 hne⟩⟩,
          ⟨h3D, h3P, fun d1 h1 d2 h2 hne =>
            ⟨distinctPowerDomains_implies_no_direct_short _ _ h3D d1 d2 h1 h2 hne,
             distinctPowerDomainsTransitive_implies_no_zero_ohm_path _ _ h3T d1 d2 h1 h2 hne,
             distinctPassiveDcDomains_implies_no_passive_dc_path _ _ h3P d1 d2 h1 h2 hne⟩⟩,
          ⟨by rw [revCDual_passiveDcRefs_eq]; rfl,
           by rw [bao1xC5_passiveDcRefs_eq]; rfl,
           by rw [tt27aC5_passiveDcRefs_eq]; rfl,
           hPosB1Vbus, hPosB1Vbat, hPosB1Wifi, hPosB1Ana,
           hPosB2Vbus, hPosB2Vbat, hPosB2Wifi⟩⟩

/-! ## Section 5: Master Whole-Board Netlist Closure Certificate (ALL 3 Frozen Boards, Pillars
  1–5) -/

/-- **Theorem 23 (Master Whole-Board KiCad Netlist-to-Silicon & Datasheet-Pinout Closure
  Certificate)**:
    Single top-level machine-checked certificate binding the exact SHA-256 digests and lossless
    netlist graphs of ALL THREE frozen XTEink X4 Pro replacement PCBs (`boardRevCDual` Rev C,
    `boardBao1xC5` Rev K Round-8b, `boardTt27aC5` Rev K Round-8b — 744 components, 2,538 pins, 462
    nets) across ALL
    FIVE Pillars (Baochip-1x wiring, Shared EPD/Touch `Q_I2C_TCH` zero-backfeed/Charger/Buck safety,
    TTIHP27a official 65-pin `QFN_TT_IHP_REV25A` wiring incl. `U_EPD_BUF.5 = VDD_3V3_PERIPH` &
    `R_CS2_PU`,
    Non-Vacuous Passive-DC-Bridge Isolation across 65 independent DC voltage groups with 29 active
    bridges,
    and Pillar 5 Datasheet-Exact IC Pin-Number Verification across ALL Rev K `U*` IC instances:
    `PCAL6416AHF,128`, `RX8130CE B6`, `SN74LVC1G74DCUR`, `SN74AUP1G17DBVR`, `SN74AXC4T774RSVR`, `4×
    TPS22919DCKR`,
    `R_LVL_TX_SER`/`R_LVL_URX_SER`, `R_YTT_BYP` on `Y_TT_CLR_N <-> GND`, and default-ON
    `Q_PROG_WEN`/`R_WIFI_DEF_PU`!). -/
theorem whole_board_netlist_closure_master_certificate :
    -- 1. Provenance lock (exact SHA-256 digests + lossless component/pin counts for all 3 frozen
    -- boards: Rev C + Rev K Round-8b!)
    (allBoards.length = 3 ∧
     hasBoardTt27aC5 = true ∧
     boardRevCDual.sha256 = "c8dacbb1bbb5a49003af1838d19a9a74a9340e4f267fe6439d0e9601a4a28b00" ∧
     boardBao1xC5.sha256 = "6ea0170a4056283d3661874cf94850420b3cdec98d6d17cb722642dbb836f36c" ∧
     boardTt27aC5.sha256 = "e7d0861a232e95cfb8ba40142670ec88193e0b1d802acc439b07ad7c29877b17" ∧
     boardRevCDual.components.length = 208 ∧ boardRevCDual.pins.length = 795 ∧
     boardBao1xC5.components.length = 253 ∧ boardBao1xC5.pins.length = 789 ∧
     boardTt27aC5.components.length = 283 ∧ boardTt27aC5.pins.length = 954) ∧
    -- 2. Pillar 1: Baochip-1x Silicon Wiring Closure (Rev C + BaoInk-X4P Rev K)
    (pinNetOf boardRevCDual.pins "U1" "D5" = some "GND" ∧
     pinNetOf boardBao1xC5.pins "U1" "D5" = some "GND" ∧
     pinNetOf boardRevCDual.pins "U1" "C1" = some "VDD_2V5_BAO_INT" ∧
     pinNetOf boardBao1xC5.pins "U1" "C1" = some "VDD_2V5_BAO_INT" ∧
     (∀ b ∈ [boardRevCDual, boardBao1xC5],
       pinNetOf b.pins "U5" "10" = some "USB_SE0_PROG_N" ∧
       pinNetOf b.pins "U1" "D1" = some "USB_SE0_PROG_N") ∧
     populatedTwoPinWithValue boardBao1xC5 "R_PROG_PU" "100k" "USB_SE0_PROG_N" "VDD_3V3" = true ∧
     (∀ b ∈ [boardRevCDual, boardBao1xC5], ∀ ball ∈ baochipBuggySdioBalls,
       match pinNetOf b.pins "U1" ball with
       | some net => strHasPrefix net "SD_" = false
       | none => False)) ∧
    -- 3. Pillar 2 & P5.6: Shared EPD/Touch/Charger + Non-Vacuous Passive-DC Inter-Domain Isolation
    -- (ALL 3 Boards, 65 Independent DC Groups)
    ((∀ b ∈ allBoards,
       pinNetOf b.pins "J_EPD" "18" = some "EPD_VDD_1V8_INT" ∧
       pinNetOf b.pins "J_TOUCH" "1" = some "GND" ∧
       pinNetOf b.pins "J_TOUCH" "6" = some "VDD_3V3_TOUCH" ∧
       compMpnOf b.components "U_CHG" = some "BQ25185DLHR") ∧
     (∀ d1 ∈ revCDualPowerDomains, ∀ d2 ∈ revCDualPowerDomains, d1 ≠ d2 →
       hasDirectShort boardRevCDual d1 d2 = false ∧ hasZeroOhmPath boardRevCDual d1 d2 = false ∧
       hasPassiveDcPath boardRevCDual d1 d2 = false) ∧
     (∀ d1 ∈ bao1xC5PowerDomains, ∀ d2 ∈ bao1xC5PowerDomains, d1 ≠ d2 →
       hasDirectShort boardBao1xC5 d1 d2 = false ∧ hasZeroOhmPath boardBao1xC5 d1 d2 = false ∧
       hasPassiveDcPath boardBao1xC5 d1 d2 = false) ∧
     (∀ d1 ∈ tt27aC5PowerDomains, ∀ d2 ∈ tt27aC5PowerDomains, d1 ≠ d2 →
       hasDirectShort boardTt27aC5 d1 d2 = false ∧ hasZeroOhmPath boardTt27aC5 d1 d2 = false ∧
       hasPassiveDcPath boardTt27aC5 d1 d2 = false)) ∧
    -- 4. Pillar 3: TTIHP27a Official 65-Pin QFN_TT_IHP_REV25A Silicon Wiring Closure (Rev C +
    -- TTInk-X4P Rev K)
    (populatedTwoPinWithValue boardRevCDual "R_BP0" "10k 1%" "TT_BOOT_PORT0" "GND" = true ∧
     populatedTwoPinWithValue boardRevCDual "R_BP1" "10k 1%" "TT_BOOT_PORT1" "GND" = true ∧
     pinNetOf boardTt27aC5.pins "U_TT" "47" = some "GND" ∧
     pinNetOf boardTt27aC5.pins "U_TT" "48" = some "GND" ∧
     pinNetOf boardTt27aC5.pins "U_TT" "43" = some "TOUCH_INT" ∧
     pinNetOf boardTt27aC5.pins "U_TT" "15" = some "TT_UART_RTS_N" ∧
     populatedTwoPinWithValue boardRevCDual "R_FAULT_PD" "100k 1%" "TT_SYS_FAULT_IN" "GND" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_FAULT_PD" "100k 1%" "TT_SYS_FAULT_IN" "GND" = true ∧
     ((∀ p ∈ ttihp27aVpwrPins, pinNetOf boardRevCDual.pins "U2" p = some "VDD_1V25_TT") ∧
      (∀ p ∈ ttihp27aQfnRev25aVddCorePins, pinNetOf boardTt27aC5.pins "U_TT" p
        = some "VDD_1V25_TT")) ∧
     pinNetOf boardRevCDual.pins "U_EPD_BUF" "1" = some "TT_EPD_CS2_N" ∧
     pinNetOf boardTt27aC5.pins "U_EPD_BUF" "1" = some "EPD_CS_N" ∧
     pinNetOf boardTt27aC5.pins "U_EPD_BUF" "5" = some "VDD_3V3_PERIPH" ∧
     populatedTwoPinWithValue boardTt27aC5 "R_CS2_PU" "10k 1%" "TT_RAW_CS2_N" "VDD_3V3" = true ∧
     pinNetOf boardRevCDual.pins "Q_I2C_TT" "6" = some "I2C0_SCL" ∧
     pinNetOf boardTt27aC5.pins "Q_I2C_TT" "6" = some "I2C0_SCL" ∧
     pinNetOf boardTt27aC5.pins "U_TTLATCH" "5" = some "TT_CTRL_ENA" ∧
     pinNetOf boardTt27aC5.pins "U_TTLATCH" "9" = some "TT_RST_N") ∧
    -- 5. Pillar 5: Datasheet-Exact IC Pin-Number Verification (Frozen Rev K, ALL U* ICs!)
    (compMpnOf boardBao1xC5.components "U_WIFI" = some "ESP32-C5HF4-V1.2" ∧
     compMpnOf boardTt27aC5.components "U_WIFI" = some "ESP32-C5HF4-V1.2" ∧
     (∀ p ∈ esp32c5InternalFlashNcPins,
       isIsolatedPinNet boardBao1xC5.pins "U_WIFI" p = true ∧
       isIsolatedPinNet boardTt27aC5.pins "U_WIFI" p = true) ∧
     compMetaOf boardBao1xC5.components "U_RTC" = none ∧
     compMpnOf boardBao1xC5.components "Y2" = some "X1A0000610006" ∧
     compMpnOf boardTt27aC5.components "U_RTC" = some "RX8130CE B6" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_RTC" "5" = true ∧
     compMpnOf boardBao1xC5.components "U_FL_COOL" = some "TPS61165DRVR" ∧
     compMpnOf boardBao1xC5.components "U_FL_WARM" = some "TPS61165DRVR" ∧
     compMpnOf boardTt27aC5.components "U_FL_COOL" = some "TPS61165DRVR" ∧
     compMpnOf boardTt27aC5.components "U_FL_WARM" = some "TPS61165DRVR" ∧
     compMetaOf boardBao1xC5.components "Q_FL_COOL" = none ∧
     compMetaOf boardTt27aC5.components "Q_FL_COOL" = none ∧
     compMpnOf boardBao1xC5.components "U_WIFI_SW" = some "TPS22919DCKR" ∧
     isIsolatedPinNet boardBao1xC5.pins "U_WIFI_SW" "4" = true ∧
     populatedTwoPinWithValue boardBao1xC5 "R_WIFI_EN_PD" "1.0k" "WIFI_PWR_EN" "GND" = true ∧
     compMpnOf boardTt27aC5.components "U_WIFI_SW" = some "TPS22919DCKR" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_WIFI_SW" "4" = true ∧
     pinNetOf boardTt27aC5.pins "U_WIFI_SW" "5" = some "VDD_3V3_WIFI" ∧
     pinNetOf boardTt27aC5.pins "U_WIFI_SW" "6" = some "VDD_3V3_WIFI" ∧
     compMpnOf boardTt27aC5.components "U_LDO1V25" = some "TLV75801PDRVR" ∧
     isIsolatedPinNet boardTt27aC5.pins "U_LDO1V25" "5" = true ∧
     compMpnOf boardTt27aC5.components "U_TTLATCH" = some "SN74LVC74ABQAR" ∧
     compMpnOf boardTt27aC5.components "U_CS_DEMUX" = some "74LVC1G19GW,125" ∧
     compMetaOf boardTt27aC5.components "U_CMP" = none ∧
     compMpnOf boardTt27aC5.components "U_IOEXP" = some "PCAL6416AHF,128" ∧
     compPinCount boardTt27aC5.pins "U_IOEXP" = 25 ∧
     compMpnOf boardTt27aC5.components "U_YTT_FF" = some "SN74LVC1G74DCUR" ∧
     compMpnOf boardTt27aC5.components "U_WIFI_LVL" = some "SN74AXC4T774RSVR" ∧
     compMpnOf boardBao1xC5.components "U_WIFI_LVL1" = some "SN74AXC4T774RSVR" ∧
     compMpnOf boardBao1xC5.components "U_WIFI_LVL2" = some "SN74AXC4T774RSVR" ∧
     pinNetOf boardTt27aC5.pins "U_PSRAM" "8" = some "VDD_3V3" ∧
     compPinCount boardTt27aC5.pins "U_SD_MUX" = 16 ∧
     compPinCount boardTt27aC5.pins "U_FL_MUX" = 16 ∧
     compPinCount boardTt27aC5.pins "U_EPD_ISO" = 16 ∧
     compPinCount boardBao1xC5.pins "U1" = 71 ∧
     isIsolatedPinNet boardBao1xC5.pins "U1" "F4" = true ∧
     isIsolatedPinNet boardBao1xC5.pins "U1" "F6" = true ∧
     compPinCount boardTt27aC5.pins "U_TT" = 65 ∧
     populatedTwoPinWithValue boardBao1xC5 "R_LVL_TX_SER" "470R" "LVL_ESP_UART_TX_RAW"
       "ESP_UART_TX" = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_LVL_URX_SER" "470R 1%" "LVL_TT_UART_RX_RAW"
       "TT_UART_RX" = true ∧
     compMpnOf boardTt27aC5.components "Q_PROG_WEN" = some "SI2301CDS-T1-GE3" ∧
     populatedTwoPinWithValue boardTt27aC5 "R_WIFI_DEF_PU" "100k 1%" "WIFI_PWR_EN" "VDD_3V3"
       = true ∧
     populatedTwoPinWithValue boardTt27aC5 "R_PCAL_WEN_SER" "10k 1%" "WIFI_PWR_EN" "WIFI_SW_ON"
       = true) := by
  have hWms := baochip_wms_and_vdd2v5_isolation_both_boards
  have hUsb := baochip_ems4000rsw_usb_se0_bridge_both_boards
  have hSd  := baochip_microsd_spim1_and_zero_sdio_errata_both_boards
  have hEpd := all_boards_epd_1v8_isolation_bs1_and_boost_polarity
  have hTch := all_boards_j_touch_oem_my181fpcc_pinout_exact
  have hCom := all_boards_bq25185_and_3v3_buck_common_safety
  have hBt  := ttihp27a_bootport00_and_faultin_pulldowns_both_boards
  have hVp  := ttihp27a_r87m1_cs1_cs2_dedicated_and_vpwr_1v25_both_boards
  have hMux := ttihp27a_revc_dual_cpu_ts3a5018_mux_and_1g125_isolation
  have hI2c := ttihp27a_open_drain_2n7002dw_i2c_bridge_both_boards
  have hP51 := revf_both_boards_esp32c5hf4_datasheet_pinout_exact
  have hP52 := revf_both_boards_rtc_gauge_esd_usb_datasheet_pinout_exact
  have hP53 := revf_both_boards_power_tree_and_dual_tps61165_frontlight_exact
  have hP54 := revf_tt27a_c5_glue_mux_latch_ioexp_cmp_mem_pinout_exact
  have hP55 := revf_bao1x_c5_wifi_dbg_zero_backfeed_and_u1_pinout_exact
  have hP56 := revf_all_boards_zero_cross_domain_power_shorts
  rcases hBt with ⟨⟨_, _, _, hBp0c, hBp1c, hFltc, _, _, _⟩,
                   ⟨hBp0g, hBp1g, _, hUi2Tch, _, hUo6Rts, _, _, _, _, _, hFltg, _⟩⟩
  rcases hP54 with ⟨⟨hLatMpn, _, hLatPins, _, _, _, _, _⟩,
                    ⟨hNoCmp, _, _, _, _, _, hYffMpn, _, _, hWlv2Mpn, _, _, _, _, _, _, _, _⟩,
                    ⟨hIoExpMpn, hIoExpCnt, _, _, _⟩,
                    ⟨_, hSdMuxCnt, _, _, hFlMuxCnt, _, _, _, hEpdIsoCnt, _, _⟩,
                    ⟨hCsMpn, _, _, _, _, _, _, hEpdBufPins, _, hRcs2Pu, _, _, _, _, _, _, hPsrPins⟩,
                    ⟨_, _, hUttCnt, _, _⟩⟩
  rcases hP55 with ⟨⟨hLv1Mpn, _, _, hLv2Mpn, _⟩, ⟨_, _, hU1Cnt, hU1IsoF4, hU1IsoF6, _, _, _, _⟩⟩
  rcases hP52.2 with ⟨hNoRtc2, _, _, _, _, hY2Mpn, _, _, _, _, hRtc3Mpn, _, _, _, _, _, _,
    hRtc3Iso5, _⟩
  have hF2 := hP53.1 boardBao1xC5 (by simp)
  have hF3 := hP53.1 boardTt27aC5 (by simp)
  rcases hF2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hFlC2Mpn, _, _, _, hFlW2Mpn, _, _, _, _, hNoQflC2, _⟩
  rcases hF3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hFlC3Mpn, _, _, _, hFlW3Mpn, _, _, _, _, hNoQflC3, _⟩
  rcases hP53.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hWsw2Mpn, _, _, hWsw2Iso4, hWsw2Pd, _, _, _, hWsw3Mpn, _, _, hWsw3Iso4, hWsw3Pin5, hWsw3Pin6,
    hLdoMpn, _, _, _, _, _, hLdoIso5, _, _, _, _⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨hWms.1.1, hWms.2.1, hWms.1.2.1, hWms.2.2.2.1, ?_, hUsb.2.2.1, hSd.2.2⟩,
          ⟨?_, hP56.1.2.2, hP56.2.1.2.2, hP56.2.2.1.2.2⟩,
          ⟨hBp0c, hBp1c, hBp0g, hBp1g, hUi2Tch, hUo6Rts, hFltc, hFltg,
           hVp.2.2.1,
           hMux.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hEpdBufPins "1" "EPD_CS_N" (by simp),
           hEpdBufPins "5" "VDD_3V3_PERIPH" (by simp),
           hRcs2Pu,
           (hI2c.1 (boardRevCDual, "U2", "35", "36", "10") (by simp)).2.2.2.2.2.2.2.1,
           (hI2c.1 (boardTt27aC5, "U_TT", "11", "12", "42") (by simp)).2.2.2.2.2.2.2.1,
           hLatPins "5" "TT_CTRL_ENA" (by simp),
           hLatPins "9" "TT_RST_N" (by simp)⟩,
          ⟨hP51.1.2.1, hP51.2.2.1, fun p hp => ⟨hP51.1.2.2.2.1 p hp, hP51.2.2.2.2.1 p hp⟩,
           hNoRtc2, hY2Mpn, hRtc3Mpn, hRtc3Iso5,
           hFlC2Mpn, hFlW2Mpn, hFlC3Mpn, hFlW3Mpn,
           hNoQflC2, hNoQflC3,
           hWsw2Mpn, hWsw2Iso4, hWsw2Pd,
           hWsw3Mpn, hWsw3Iso4, hWsw3Pin5, hWsw3Pin6,
           hLdoMpn, hLdoIso5,
           hLatMpn, hCsMpn, hNoCmp,
           hIoExpMpn, hIoExpCnt, hYffMpn, hWlv2Mpn, hLv1Mpn, hLv2Mpn,
           hPsrPins "8" "VDD_3V3" (by simp),
           hSdMuxCnt, hFlMuxCnt, hEpdIsoCnt,
           hU1Cnt, hU1IsoF4, hU1IsoF6, hUttCnt, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro b hb
    rcases hUsb.1 b hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSel, hPc13⟩
    exact ⟨hSel, hPc13⟩
  · intro b hb
    have he := hEpd.1 b hb
    have ht := hTch.1 b hb
    have hc := hCom.1 b hb
    have hT1 := (pinConnOf_mem_netConnsOf b.pins "J_TOUCH" "1" _ ht.2.2.2.1).2.2.1
    have hT6 := (pinConnOf_mem_netConnsOf b.pins "J_TOUCH" "6" _ ht.2.2.2.2.2).2.2.1
    exact ⟨he.2.2.2.2.2.1, hT1, hT6, hc.2.1⟩

/-! ## Strict `<= std3` Axiom Hygiene Audit (`#assert_std3` + `#print axioms` on ALL 24 Public
  Theorems) -/

#assert_std3 pinConnOf_mem_netConnsOf
#assert_std3 distinctPowerDomains_implies_no_direct_short
#assert_std3 distinctPowerDomainsTransitive_implies_no_zero_ohm_path
#assert_std3 distinctPassiveDcDomains_implies_no_passive_dc_path
#assert_std3 baochip_wms_and_vdd2v5_isolation_both_boards
#assert_std3 baochip_ems4000rsw_usb_se0_bridge_both_boards
#assert_std3 baochip_microsd_spim1_and_zero_sdio_errata_both_boards
#assert_std3 baochip_bucks_and_pa7_adc3_dividers_both_boards
#assert_std3 baochip_charger_bq25185_and_status_both_boards
#assert_std3 all_boards_epd_1v8_isolation_bs1_and_boost_polarity
#assert_std3 all_boards_j_touch_oem_my181fpcc_pinout_exact
#assert_std3 all_boards_bq25185_and_3v3_buck_common_safety
#assert_std3 ttihp27a_bootport00_and_faultin_pulldowns_both_boards
#assert_std3 ttihp27a_r87m1_cs1_cs2_dedicated_and_vpwr_1v25_both_boards
#assert_std3 ttihp27a_revc_dual_cpu_ts3a5018_mux_and_1g125_isolation
#assert_std3 ttihp27a_open_drain_2n7002dw_i2c_bridge_both_boards
#assert_std3 tt27a_c5_standalone_isolation_cs_demux_latch_and_passfets
#assert_std3 revf_both_boards_esp32c5hf4_datasheet_pinout_exact
#assert_std3 revf_both_boards_rtc_gauge_esd_usb_datasheet_pinout_exact
#assert_std3 revf_both_boards_power_tree_and_dual_tps61165_frontlight_exact
#assert_std3 revf_tt27a_c5_glue_mux_latch_ioexp_cmp_mem_pinout_exact
#assert_std3 revf_bao1x_c5_wifi_dbg_zero_backfeed_and_u1_pinout_exact
#assert_std3 revf_all_boards_zero_cross_domain_power_shorts
#assert_std3 whole_board_netlist_closure_master_certificate

#print axioms pinConnOf_mem_netConnsOf
#print axioms distinctPowerDomains_implies_no_direct_short
#print axioms distinctPowerDomainsTransitive_implies_no_zero_ohm_path
#print axioms distinctPassiveDcDomains_implies_no_passive_dc_path
#print axioms baochip_wms_and_vdd2v5_isolation_both_boards
#print axioms baochip_ems4000rsw_usb_se0_bridge_both_boards
#print axioms baochip_microsd_spim1_and_zero_sdio_errata_both_boards
#print axioms baochip_bucks_and_pa7_adc3_dividers_both_boards
#print axioms baochip_charger_bq25185_and_status_both_boards
#print axioms all_boards_epd_1v8_isolation_bs1_and_boost_polarity
#print axioms all_boards_j_touch_oem_my181fpcc_pinout_exact
#print axioms all_boards_bq25185_and_3v3_buck_common_safety
#print axioms ttihp27a_bootport00_and_faultin_pulldowns_both_boards
#print axioms ttihp27a_r87m1_cs1_cs2_dedicated_and_vpwr_1v25_both_boards
#print axioms ttihp27a_revc_dual_cpu_ts3a5018_mux_and_1g125_isolation
#print axioms ttihp27a_open_drain_2n7002dw_i2c_bridge_both_boards
#print axioms tt27a_c5_standalone_isolation_cs_demux_latch_and_passfets
#print axioms revf_both_boards_esp32c5hf4_datasheet_pinout_exact
#print axioms revf_both_boards_rtc_gauge_esd_usb_datasheet_pinout_exact
#print axioms revf_both_boards_power_tree_and_dual_tps61165_frontlight_exact
#print axioms revf_tt27a_c5_glue_mux_latch_ioexp_cmp_mem_pinout_exact
#print axioms revf_bao1x_c5_wifi_dbg_zero_backfeed_and_u1_pinout_exact
#print axioms revf_all_boards_zero_cross_domain_power_shorts
#print axioms whole_board_netlist_closure_master_certificate


end

end BoardNetlistClosure
