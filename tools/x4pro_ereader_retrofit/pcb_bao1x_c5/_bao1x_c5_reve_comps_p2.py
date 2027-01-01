from _bao1x_c5_reve_pins import *

def _populate_build_bao1x_c5_reve_components_p2(comps, anchored, add, add_cap):
    add_cap("C_Y1_1",       "15pF_50V",  "BAO_XI_48M",      "GND", 1.8,  37.6, 15.6, "Baochip-1x SoC", "Rev K K7 48MHz Epson Q22FA12800150 XTAL load cap (15pF C1548 BASIC -> 15/2+3=10.5pF ~ 10pF)")
    add_cap("C_Y1_2",       "15pF_50V",  "BAO_XO_48M",      "GND", 1.8,  37.6, 14.4, "Baochip-1x SoC", "Rev K K7 48MHz Epson Q22FA12800150 XTAL load cap (15pF C1548 BASIC -> 15/2+3=10.5pF ~ 10pF)")
    add_cap("C_Y2_1",       "10pF_50V",  "BAO_XI_32K",      "GND", 1.8,  33.6, 27.8, "Baochip-1x SoC", "R1R8-L4 32.768kHz XTAL load cap (10pF CL05C100JB5NNNC C32949 BASIC -> CL_eff=10/2+2.0pF=7.0pF exact for X1A0000610006)")
    add_cap("C_Y2_2",       "10pF_50V",  "BAO_XO_32K",      "GND", 1.8,  37.8, 27.8, "Baochip-1x SoC", "R1R8-L4 32.768kHz XTAL load cap (10pF CL05C100JB5NNNC C32949 BASIC -> CL_eff=10/2+2.0pF=7.0pF exact for X1A0000610006)")
    add_cap("C_BAO_VDDAO",  "1uF_25V",   "VDD_BAO_AO",      "GND", 0.86, 35.6, 29.6, "Baochip-1x SoC", "U1.E6 standalone VDDAO bypass (1.0uF 25V C52923 BASIC)")
    add_cap("C_BAO_2V5",    "2.2uF_6V3", "VDD_2V5_BAO_INT", "GND", 2.55, 29.6, 16.0, "Baochip-1x SoC", "U1.C1 internal 2.5V LDO bypass")
    add_cap("C_BAO_3V3_1",  "4.7uF_10V", "VDD_3V3",         "GND", 3.32, 30.2, 27.6, "Baochip-1x SoC", "U1.A3 V3.3IN bulk bypass (10V C23733 BASIC, 3.01x derated)")
    add_cap("C_BAO_3V3_2",  "1uF_25V",   "VDD_3V3_BAO_ANA", "GND", 3.32, 39.4, 19.6, "Baochip-1x SoC", "U1.H4 V3.3RR filtered analog bulk bypass (1.0uF 25V C52923 BASIC)")
    add_cap("C_BAO_ANA_HF", "100nF_16V", "VDD_3V3_BAO_ANA", "GND", 3.32, 39.4, 21.8, "Baochip-1x SoC", "U1.H4 V3.3RR filtered analog HF bypass")
    add_cap("C_BAO_3V3_3",  "100nF_16V", "VDD_3V3",         "GND", 3.32, 31.8, 27.6, "Baochip-1x SoC", "U1.B7/C7 VDDIO HF bypass")
    add_cap("C_BAO_0V86_1", "2.2uF_6V3", "VDD_0V86_BAO",    "GND", 0.86, 31.8, 29.2, "Baochip-1x SoC", "U1.A4/E7/F7 VDD.85 bulk bypass")
    add_cap("C_BAO_0V86_2", "100nF_16V", "VDD_0V86_BAO",    "GND", 0.86, 33.6, 29.2, "Baochip-1x SoC", "U1.E7/F7 VDD.85 HF bypass")
    add_cap("C_RST",        "1uF_25V",   "BAO_AORST_N",     "GND", 3.32, 37.8, 26.4, "Baochip-1x SoC", "AORSTn 10ms RC POR delay (1.0uF 25V C52923 BASIC)")
    add_cap("C_XRST",       "100nF_16V", "BAO_XRST_N",      "GND", 3.32, 39.6, 26.4, "Baochip-1x SoC", "U1.E5 XRSTn noise/ESD filter cap")
    add_cap("C_VBAT_ADC",   "10nF_50V",  "VBAT_DIV_ADC",    "GND", 0.90, 41.2, 30.0, "Power Tree",     "ADC3 anti-aliasing cap right beside Q_VSENSE/U_CHG (Req=79.6k, tau=0.80ms)")

    # ESP32-C5HF4-V1.2 48 MHz Crystal (Y4) + 32.768 kHz iTWT Crystal (Y_C5_32K), CHIP_PU, TPS22919, SN74AXC4T774 VCCA/VCCB & Pin-Adjacent Decoupling (<=1.68-3.63mm of U_WIFI supply pins, R1-M02!)
    add_cap("C_Y4_1",        "15pF_50V",  "C5_XTAL_P",       "GND", 1.8,  24.6,  18.8, "Wi-Fi/BLE (ESP32-C5)", "48MHz Epson Q22FA12800150 XTAL load cap (15pF C1548 BASIC -> 15/2+3=10.5pF ~ 10pF)")
    add_cap("C_Y4_2",        "15pF_50V",  "C5_XTAL_N",       "GND", 1.8,  26.2,  17.4, "Wi-Fi/BLE (ESP32-C5)", "48MHz Epson Q22FA12800150 XTAL load cap (15pF C1548 BASIC -> 15/2+3=10.5pF ~ 10pF)")
    add_cap("C_YC5_32K_1",   "10pF_50V",  "C5_XTAL_32K_P",   "GND", 1.8,  26.0,  17.4, "Wi-Fi/BLE (ESP32-C5)", "Rev K K3 / R1R8-L4 32.768kHz Epson X1A0000610006 iTWT XTAL load cap (10pF CL05C100JB5NNNC C32949 -> CL_eff=7.0pF exact)")
    add_cap("C_YC5_32K_2",   "10pF_50V",  "C5_XTAL_32K_N",   "GND", 1.8,  28.0,  19.0, "Wi-Fi/BLE (ESP32-C5)", "Rev K K3 / R1R8-L4 32.768kHz Epson X1A0000610006 iTWT XTAL load cap (10pF CL05C100JB5NNNC C32949 -> CL_eff=7.0pF exact)")
    add_cap("C_WIFI_PU",     "1uF_25V",   "WIFI_CHIP_PU",    "GND", 3.32, 26.2,  15.6, "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 CHIP_PU 10k/1uF RC reset delay (tH>=3ms, 25V C52923 BASIC)")
    add_cap("C_WIFI_RF_BLK", "10uF_10V",  "VDD_3V3_WIFI",    "GND", 3.32, 23.30,  7.40,"Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDA1..8 RF/PA burst bulk cap (3.12mm from Pin 24, post 1.5A BLM15PD121)", anch=True)
    add_cap("C_WIFI_1",      "1uF_25V",   "VDD_3V3_WIFI",    "GND", 3.32, 21.45,  7.95,"Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDA/VDDPST local 1.0uF 25V C52923 BASIC bypass (3.65mm from supply pins)", anch=True)
    add_cap("C_WIFI_RF_1",   "100nF_16V", "VDD_3V3_WIFI",    "GND", 3.32, 16.58, 13.38,"Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDA1..5/VDDPST3 pin-adjacent 100nF HF bypass (1.68mm from Pin 44/45!)", anch=True)
    add_cap("C_WIFI_RF_2",   "100nF_16V", "VDD_3V3_WIFI",    "GND", 3.32, 24.65, 17.25,"Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDA6..8/VDDPST1 pin-adjacent 100nF HF bypass (3.32mm from Pin 8!)", anch=True)
    add_cap("C_WIFI_PST",    "1uF_25V",   "VDD_3V3_WIFI",    "GND", 3.32, 25.95, 13.55,"Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDPST2 (Pin 24) pin-adjacent 1.0uF 25V C52923 BASIC bypass (3.63mm from Pin 24!)", anch=True)
    add_cap("C_WIFI_SW",     "10uF_10V",  "VDD_3V3_WIFI_SW", "GND", 3.32, 23.65,  2.35,"Wi-Fi/BLE (ESP32-C5)", "TPS22919 VOUT local bulk cap (pre FB_RF)")
    add_cap("C_WLVL1_A",     "100nF_16V", "VDD_3V3",         "GND", 3.32, 31.2,  14.8, "Wi-Fi/BLE (ESP32-C5)", "Rev K K4 U_WIFI_LVL1 SN74AXC4T774RSVR Pin 14 VCCA local 100nF bypass")
    add_cap("C_WLVL1_B",     "100nF_16V", "VDD_3V3_WIFI",    "GND", 3.32, 29.0,  14.8, "Wi-Fi/BLE (ESP32-C5)", "Rev K K4 U_WIFI_LVL1 SN74AXC4T774RSVR Pin 13 VCCB local 100nF bypass")
    add_cap("C_WLVL2_A",     "100nF_16V", "VDD_3V3",         "GND", 3.32, 37.6,  12.8, "Wi-Fi/BLE (ESP32-C5)", "Rev K K4 U_WIFI_LVL2 SN74AXC4T774RSVR Pin 14 VCCA local 100nF bypass")
    add_cap("C_WLVL2_B",     "100nF_16V", "VDD_3V3_WIFI",    "GND", 3.32, 39.2,  12.8, "Wi-Fi/BLE (ESP32-C5)", "Rev K K4 U_WIFI_LVL2 SN74AXC4T774RSVR Pin 13 VCCB local 100nF bypass")

    # Genuine 3-Element 0402 C-L-C RF Pi-Matching Networks immediately adjacent to U_WIFI.42 (ANT_2G) & U_WIFI.48 (ANT_5G) (R1-H05!)
    # Planar non-crossing topology: 2G upper/inner -> ANT1.2 (4.80, 4.60), 5G lower/outer -> ANT1.1 (3.60, 5.80), unconditional 0 courtyard overlaps!
    add_cap("C_RF2G_SH1", "1.5pF_50V", "WIFI_RF_2G_IC", "GND", 3.32, 16.58, 10.95, "Wi-Fi/BLE (ESP32-C5)", "2.4GHz C-L-C Pi-Match chip-side 1.5pF C0G shunt (GRM1555C1H1R5BA01D C76957, DNP default)", dnp=True, anch=True)
    add(CompDef(
        ref="L_RF2G_S", value="2.4nH", footprint="0402",
        mpn="LQG15HS2N4S02D", lcsc="C97997", x=15.30, y=12.10, rot=135.0, layer="F.Cu",
        height_mm=0.55, body_w=1.2, body_h=0.7, category="ind", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_current_a=0.85, tolerance="±0.3nH", unit_usd=0.03,
        notes="Murata LQG15HS2N4S02D 2.4nH +/-0.3nH SRF>=6GHz 0402 RF series inductor for 2.4GHz C-L-C Pi-Match (C97997, Espressif HDG §1.3.6)",
        pins=_p2("WIFI_RF_2G_IC", "WIFI_RF_2G"),
    ), anch=True)
    add_cap("C_RF2G_SH2", "1.5pF_50V", "WIFI_RF_2G",    "GND", 3.32, 14.55, 13.70, "Wi-Fi/BLE (ESP32-C5)", "2.4GHz C-L-C Pi-Match antenna-side 1.5pF C0G shunt (GRM1555C1H1R5BA01D C76957, DNP default)", dnp=True, anch=True)
    add_cap("C_RF5G_SH1", "0.5pF_50V", "WIFI_RF_5G_IC", "GND", 3.32, 16.30, 16.43, "Wi-Fi/BLE (ESP32-C5)", "5GHz C-L-C Pi-Match chip-side 0.5pF C0G shunt (GRM1555C1HR50BA01D C77179, DNP default)", dnp=True, anch=True)
    add(CompDef(
        ref="L_RF5G_S", value="1.5nH", footprint="0402",
        mpn="LQG15HS1N5S02D", lcsc="C77106", x=16.35, y=14.90, rot=135.0, layer="F.Cu",
        height_mm=0.55, body_w=1.2, body_h=0.7, category="ind", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_current_a=1.00, tolerance="±0.3nH", unit_usd=0.03,
        notes="Murata LQG15HS1N5S02D 1.5nH +/-0.3nH SRF>=6GHz 0402 RF series inductor for 5GHz C-L-C Pi-Match (C77106, Espressif HDG §1.3.6)",
        pins=_p2("WIFI_RF_5G_IC", "WIFI_RF_5G"),
    ), anch=True)
    add_cap("C_RF5G_SH2", "0.5pF_50V", "WIFI_RF_5G",    "GND", 3.32, 14.20, 15.80, "Wi-Fi/BLE (ESP32-C5)", "5GHz C-L-C Pi-Match antenna-side 0.5pF C0G shunt (GRM1555C1HR50BA01D C77179, DNP default)", dnp=True, anch=True)

    # USB, I2C Sensors, microSD, Touch (Rev G P14: C_RTC_1, C_RTC_2 [DNP], C_RTC removed!)
    add_cap("C_U5",         "100nF_16V", "VDD_3V3",        "GND", 3.32, 37.4, 32.0, "USB & Pogo",        "EMS4000RSW VDD bypass")
    add_cap("C_CW_VDD",     "1uF_25V",   "CW_VDD",         "GND", 4.35, 45.4, 32.3, "I2C Sensors",       "CW2017 Pin 3 VDD RC filter cap (25V X5R C52923 BASIC, 5.7x derated)")
    add_cap("C_CW_CELL",    "1uF_25V",   "CW_VCELL",       "GND", 4.35, 45.4, 33.7, "I2C Sensors",       "CW2017 Pin 2 VCELL RC filter cap (25V X5R C52923 BASIC, 5.7x derated)")
    add_cap("C_SD_1",       "10uF_10V",  "VDD_3V3_SD",     "GND", 3.32, 39.6, 11.4, "Storage (microSD)", "microSD VDD bulk cap (reinvested U_RTC space!)")
    add_cap("C_SD_2",       "100nF_16V", "VDD_3V3_SD",     "GND", 3.32, 39.6,  9.6, "Storage (microSD)", "microSD VDD HF bypass")
    add_cap("C_TOUCH_1",    "1uF_25V",   "VDD_3V3_TOUCH",  "GND", 3.32, 22.0, 22.8, "Touch (GT911)",     "GT911 low-ESL 0402 1.0uF 25V C52923 BASIC VDD bypass")

    # Power Tree: BQ25185 (4.8uF <= 10uF VBUS!) & Dual TPS62825 Bucks (TI Eq. 5 120pF C_FF + 2x 22uF 25V 0805 C45783!)
    add_cap("C_CHG_IN",     "4.7uF_16V", "VBUS_5V",        "GND", 5.00, 44.2, 33.4, "Power Tree", "BQ25185 IN cap (total VBUS C=4.8uF <= 10uF USB 2.0 inrush compliant!)")
    add_cap("C_VBUS_HF",    "100nF_16V", "VBUS_5V",        "GND", 5.00, 44.6, 31.8, "Power Tree", "VBUS HF bypass (total VBUS C=4.8uF <= 10uF)")
    add_cap("C_VSYS",       "10uF_25V",  "VSYS",           "GND", 4.58, 43.6, 28.4, "Power Tree", "BQ25185 PowerPath VSYS bulk cap (25V, 5.5x derated)")
    add_cap("C_VBAT",       "4.7uF_16V", "VBAT_1S",        "GND", 4.35, 48.6, 33.0, "Power Tree", "BQ25185 BAT bypass (16V, 3.7x derated; leaves U_CHG east 2.5mm splay wide open!)")
    add_cap("C_B33_IN",     "10uF_25V",  "VSYS",           "GND", 4.58, 46.8, 16.0, "Power Tree", "U_BUCK3V3 VIN bulk cap (25V)")
    add_cap("C_B33_OUT1",   "22uF_25V",  "VDD_3V3",        "GND", 3.32, 41.8, 15.6, "Power Tree", "VDD_3V3 22uF 25V 0805 CL21A226MAQNNNE (C45783, 7.5x derated, 15.8uF eff #1)")
    add_cap("C_B33_OUT2",   "22uF_25V",  "VDD_3V3",        "GND", 3.32, 44.6, 15.6, "Power Tree", "VDD_3V3 22uF 25V 0805 CL21A226MAQNNNE (C45783, 7.5x derated, 15.8uF eff #2 -> 31.7uF total!)")
    add_cap("C_B33_FF",     "120pF_50V", "VDD_3V3",        "B33_FB", 3.32, 46.6, 17.6, "Power Tree", "3.318V TPS62825 TI Eq. 5 mandatory 120pF 50V C0G feedforward cap (C106996)")
    add_cap("C_B086_IN",    "10uF_25V",  "VSYS",           "GND", 4.58, 47.0, 26.2, "Power Tree", "U_BUCK0V86 VIN bulk cap (25V)")
    add_cap("C_B086_OUT",   "22uF_6V3",  "VDD_0V86_BAO",   "GND", 0.86, 40.4, 21.2, "Power Tree", "VDD_0V86_BAO 22uF 0603 C59461 low-ESR output bulk cap (7.3x derated, 17.6uF eff >= 10uF)")
    add_cap("C_B086_FF",    "120pF_50V", "VDD_0V86_BAO",   "B086_FB",0.86, 45.6, 21.0, "Power Tree", "0.8592V TPS62825 TI Eq. 5 mandatory 120pF 50V C0G feedforward cap (C106996)")

    # Dual TPS61165DRVR Constant-Current Frontlight Caps (0603 4.7uF 16V C19666 VIN + 50V 0805 C440198 VOUT + 0.22uF C16772 COMP!)
    add_cap("C_FL_IN_C",    "4.7uF_16V", "VSYS_FL",        "GND",          4.58,  3.8, 37.6, "Frontlight", "U_FL_COOL VIN bulk cap (0603 4.7uF 16V X5R C19666, 3.5x derated)")
    add_cap("C_FL_OUT_C",   "10uF_50V",  "FL_COOL_A",      "GND",         18.50,  5.6, 38.6, "Frontlight", "U_FL_COOL 50V output cap (0805 50V X5R C440198, >38V OVP, 2.6uF eff)")
    add_cap("C_FL_COMP_C",  "220nF_16V", "FL_COOL_COMP",   "GND",          3.00,  5.2, 32.6, "Frontlight", "U_FL_COOL TPS61165 COMP loop compensation cap (0.22uF 16V X7R C16772 BASIC)")
    add_cap("C_FL_IN_W",    "4.7uF_16V", "VSYS_FL",        "GND",          4.58, 22.0, 30.8, "Frontlight", "U_FL_WARM VIN bulk cap (0603 4.7uF 16V X5R C19666, 3.5x derated)")
    add_cap("C_FL_OUT_W",   "10uF_50V",  "FL_WARM_A",      "GND",         18.50, 26.4, 28.4, "Frontlight", "U_FL_WARM 50V output cap (0805 50V X5R C440198, >38V OVP, 2.6uF eff)")
    add_cap("C_FL_COMP_W",  "220nF_16V", "FL_WARM_COMP",   "GND",          3.00, 26.6, 23.0, "Frontlight", "U_FL_WARM TPS61165 COMP loop compensation cap (0.22uF 16V X7R C16772 BASIC)")

    # EPD +/-20V HV Reservoir Caps (C_EPD_VDD1V8 / C_EPD_VCI / C_EPD_VCOM right north of J_EPD y_crtyd=38.55!)
    epd_caps = [
        ("C_EPD_CFLY",   "10uF_50V",  "EPD_SW",         "EPD_CP_NEG", 20.0, 33.4, 31.4, "EPD flying charge-pump cap (50V X5R 0805)"),
        ("C_EPD_VGH",    "10uF_50V",  "EPD_VGH",        "GND",        20.0, 27.0, 30.6, "+20V VGH reservoir cap (50V X5R 0805)"),
        ("C_EPD_VGL",    "10uF_50V",  "EPD_VGL",        "GND",        20.0, 30.2, 31.4, "-20V VGL reservoir cap (50V X5R 0805)"),
        ("C_EPD_VSH1",   "10uF_50V",  "EPD_VSH1",       "GND",        15.0, 22.0, 36.6, "+15V VSH1 reservoir cap (50V X5R 0805)"),
        ("C_EPD_VSH2",   "10uF_50V",  "EPD_VSH2",       "GND",        15.0, 36.2, 36.4, "VSH2 reservoir cap (50V X5R 0805)"),
        ("C_EPD_VSL",    "10uF_50V",  "EPD_VSL",        "GND",        15.0, 33.0, 36.4, "-15V VSL reservoir cap (50V X5R 0805)"),
        ("C_EPD_VIN",    "4.7uF_16V", "VDD_3V3_PERIPH", "GND",         3.32,21.6, 33.8, "EPD boost inductor input bulk cap"),
        ("C_EPD_VCOM",   "1uF_50V",   "EPD_VCOM",       "GND",         3.0, 32.0, 37.6, "EPD VCOM (-2V) reservoir cap (50V X5R 0603)"),
        ("C_EPD_VCI",    "1uF_25V",   "VDD_3V3_PERIPH", "GND",         3.32,27.0, 37.8, "EPD VCI/VDDIO decoupling (1.0uF 25V C52923 BASIC)"),
        ("C_EPD_VDD1V8", "1uF_25V",   "EPD_VDD_1V8_INT","GND",         1.8, 29.2, 37.8, "J_EPD.18 isolated 1.8V internal reg bypass (1.0uF 25V C52923 BASIC, GND ONLY!)"),
    ]
    for ref, key, n1, n2, wv, x, y, note in epd_caps:
        add_cap(ref, key, n1, n2, wv, x, y, "EPD Display & Boost", note)

    # -------------------------------------------------------------------------
    # 9. RESISTORS: 0603 SENSE ON F.Cu; ALL 0402 ON B.Cu (<= 0.40 mm MAX!)
    #    100% live-verified UNI-ROYAL JLCPCB Basic / high-stock 1% MPNs & LCSC!
    # -------------------------------------------------------------------------
    RES_CATALOG = {
        "0R":      ("0R",     "0402", "0402WGF0000TCE",   "C17168",  0.40, 0.0625, "1%"),
        "10R":     ("10R",    "0402", "0402WGF100JTCE",   "C25077",  0.40, 0.0625, "1%"),
        "27R":     ("27R",    "0402", "0402WGF270JTCE",   "C25100",  0.40, 0.0625, "1%"),
        "100R":    ("100R",   "0402", "0402WGF1000TCE",   "C25076",  0.40, 0.0625, "1%"),
        "470R":    ("470R",   "0402", "0402WGF4700TCE",   "C25117",  0.40, 0.0625, "1%"),
        "1.0k":    ("1.0k",   "0402", "0402WGF1001TCE",   "C11702",  0.40, 0.0625, "1%"),
        "2.2k":    ("2.2k",   "0402", "0402WGF2201TCE",   "C25879",  0.40, 0.0625, "1%"),
        "3.3k":    ("3.3k",   "0402", "0402WGF3301TCE",   "C25890",  0.40, 0.0625, "1%"),
        "4.7k":    ("4.7k",   "0402", "0402WGF4701TCE",   "C25900",  0.40, 0.0625, "1%"),
        "5.1k":    ("5.1k",   "0402", "0402WGF5101TCE",   "C25905",  0.40, 0.0625, "1%"),
        "10k":     ("10k",    "0402", "0402WGF1002TCE",   "C25744",  0.40, 0.0625, "1%"),
        "33.0k":   ("33.0k",  "0402", "0402WGF3302TCE",   "C25779",  0.40, 0.0625, "1%"),
        "43.2k":   ("43.2k",  "0402", "0402WGF4322TCE",   "C25894",  0.40, 0.0625, "1%"),
        "47k":     ("47k",    "0402", "0402WGF4702TCE",   "C25792",  0.40, 0.0625, "1%"),
        "100k":    ("100k",   "0402", "0402WGF1003TCE",   "C25741",  0.40, 0.0625, "1%"),
        "390k":    ("390k",   "0402", "0402WGF3903TCE",   "C25782",  0.40, 0.0625, "1%"),
        "453k":    ("453k",   "0402", "0402WGF4533TCE",   "C27009",  0.40, 0.0625, "1%"),
        "1.0M":    ("1.0M",   "0402", "0402WGF1004TCE",   "C26083",  0.40, 0.0625, "1%"),
        "4.7M":    ("4.7M",   "0402", "0402WGF4704TCE",   "C474132", 0.40, 0.0625, "1%"),
        "2.2R_06": ("2.2R",   "0603", "0603WAF220KT5E",   "C22939",  0.55, 0.25,   "1%"),
        "0.47R_06":("0.47R",  "0603", "RL0603FR-070R47L", "",        0.55, 0.25,   "1%"),
    }

    # ALL 0402 resistors neatly placed on B.Cu (<= 0.40 mm max -> Z_WC = 5.800 mm, +0.150 mm WC margin!)
    # Frees 25 crowded F.Cu spots -> ZERO wild 14mm F.Cu cap/FET drifts!
    def add_res(ref: str, key: str, n1: str, n2: str, x: float, y: float, sub: str, note: str, lay: str = "B.Cu", dnp: bool = False):
        val, pkg, mpn, lcsc, h, pw, tol = RES_CATALOG[key]
        bw, bh = (1.8, 1.0) if pkg == "0603" else (1.2, 0.7)
        eff_lay = "F.Cu" if pkg == "0603" else "B.Cu"
        add(CompDef(
            ref=ref, value=val, footprint=pkg, mpn=mpn, lcsc=lcsc,
            x=x, y=y, layer=eff_lay, height_mm=h, body_w=bw, body_h=bh,
            category="res", subsystem=sub, dnp=dnp, rated_v=50.0, working_v=5.0,
            rated_power_w=pw, tolerance=tol, unit_usd=0.01, notes=note,
            pins=_p2(n1, n2),
        ))

    # Single 0603 EPD boost sense resistor on F.Cu (Rev G P16: JP_RESE & R_ESE_UC removed; keeps B.Cu <= 0.40 mm!)
    add_res("R_ESE_SSD", "2.2R_06",  "EPD_RESE",    "GND", 25.4, 36.2, "EPD Display & Boost", "Direct OEM 2.2R 0.25W SSD1677 sense resistor EPD_RESE <-> GND (Rev G P16)", lay="F.Cu")

    # Pull-up / pull-down resistor banks paired at 1.05 mm Y-pitch on B.Cu (0402 crtyd_h=1.00 mm -> +0.05 mm courtyard gap + shared plane via!)
    add_res("R_Y1",           "4.7M", "BAO_XI_48M",        "BAO_XO_48M",      35.1, 15.6, "Baochip-1x SoC", "48MHz crystal parallel bias", lay="B.Cu")
    # Rev G P03: R_WMS_0R removed (U1.D5 WMS tied directly to GND!)
    add_res("R_RST_PU",       "10k",  "BAO_AORST_N",       "VDD_3V3",         37.6, 26.8, "Baochip-1x SoC", "AORSTn 10ms POR pull-up", lay="B.Cu")
    add_res("R_XRST_PU",      "10k",  "BAO_XRST_N",        "VDD_3V3",         37.6, 27.85,"Baochip-1x SoC", "U1.E5 XRSTn pull-up (shares VDD_3V3 via w/ R_RST_PU!)", lay="B.Cu")
    add_res("R_RST_LIM",      "100R", "BAO_AORST_N",       "SW_RST_NODE",     39.4, 26.8, "Baochip-1x SoC", "SW_RST current-limit resistor", lay="B.Cu")
    # Place R_DBG_RX_PU & R_DBG_ESPRX_PU directly beside J_DBG.1 (23.06, 29.36) so they SHARE a VDD_3V3 via!
    add_res("R_DBG_RX_PU",    "100k", "DBG_UART2_RX",      "VDD_3V3",         23.0, 27.6, "Debug & Mech",   "UART2 RX idle pull-up right beside J_DBG.1 (B.Cu 0.40mm max)", lay="B.Cu")
    add_res("R_DBG_ESPRX_PU", "10k",  "DBG_ESP_RX",        "VDD_3V3",         23.0, 26.55,"Debug & Mech",   "10k drain-side PU on J_DBG.8 DBG_ESP_RX (VOL=0.32V across 470R R_C5_TX_DAMP, shares VDD_3V3 via!)", lay="B.Cu")
    # 3x 27R Series Terminations + 1k EPD Half-Duplex Readback + 470R ESP32-C5 U0TXD Damping + 4.7k SN74AXC4T774 Pull-Ups (Rev K K4 Sec 7.3.9!)
    add_res("R_TERM_EPDSCLK", "27R",  "BAO_EPD_SCLK_SRC",   "BAO_EPD_SCLK",    29.0, 31.6, "EPD Display & Boost",  "27R series termination on EPD SCLK", lay="B.Cu")
    add_res("R_TERM_EPDSDA",  "27R",  "BAO_EPD_MOSI_SRC",   "BAO_EPD_MOSI",    30.6, 31.6, "EPD Display & Boost",  "27R series termination on EPD MOSI", lay="B.Cu")
    add_res("R_EPD_RD",       "1.0k", "BAO_EPD_MOSI",       "BAO_EPD_MISO",    32.2, 31.6, "EPD Display & Boost",  "1k half-duplex EPD SDA->MISO readback", lay="B.Cu")
    add_res("R_TERM_SDCLK",   "27R",  "SD_CLK_SRC",         "SD_CLK",          35.4, 15.0, "Storage (microSD)",    "27R series termination on microSD CLK", lay="B.Cu")
    add_res("R_C5_TX_DAMP",   "470R", "C5_U0TXD_IC",        "ESP_UART_RX",         25.4, 12.0, "Wi-Fi/BLE (ESP32-C5)", "470R (C25117) series harmonic damping on ESP32-C5 U0TXD (Pin 20 -> U_WIFI_LVL2.11 B2) per Espressif HDG §1.3", lay="B.Cu")
    add_res("R_LVL_TX_SER",   "470R", "LVL_ESP_UART_TX_RAW","ESP_UART_TX",         26.8, 13.4, "Wi-Fi/BLE (ESP32-C5)", "Round-8b R2K8-M3 470R (C25117, 0 new BOM lines) series isolation at U_WIFI_LVL2.12 B1 -> ESP_UART_TX eliminating J_DBG.7 UART push-pull contention", lay="B.Cu")
    add_res("R_BAO_ESPRX_PU", "4.7k", "ESP_UART_RX",        "VDD_3V3_WIFI",        27.8, 13.6, "Wi-Fi/BLE (ESP32-C5)", "Round-8b R2K8-M2 4.7k (C25900) pull-up on U_WIFI_LVL2.11 B2 ESP_UART_RX to VDD_3V3_WIFI (0.00uA deep-sleep drain; A2 drives PA3 push-pull HIGH when Wi-Fi ON)", lay="B.Cu")
    add_res("R_WIFI_DR_PD",   "100k", "BAO_WIFI_DATA_READY","GND",             30.2, 28.8, "Wi-Fi/BLE (ESP32-C5)", "Rev K K6 100k (C25741) pull-down holding Q_WIFI_ISO1.5 G2 at 0.00V / 0.0uA when U_WIFI_LVL2 is I_off Hi-Z", lay="B.Cu")

    # POR-Beating Pull-Downs (beat Baochip POR GPIOPU=0xFFFF ~16k cold!):
    #   - 4x MANDATORY 1.0 kOhm (C11702) on all 4x TPS22919DCKR ON pins (V_ON <= 0.198V < 0.35V V_IL_max at cold POR — Rev K K5!)
    #   - 2.2 kOhm on PB1/PB2 (FL_COOL_PWM/FL_WARM_PWM) & 3.3 kOhm on PB3/PA0/PA1
    add_res("R_PERIPH_EN_PD", "1.0k", "PERIPH_PWR_EN",      "GND", 39.2, 25.4, "Power Tree",           "Rev K K5 1.0k (C11702) POR-beating PD on PA2 PERIPH_PWR_EN -> U_PERIPH_SW.3 ON (<=0.198V < 0.35V V_IL_max!)", lay="B.Cu")
    add_res("R_SD_EN_PD",     "1.0k", "SD_PWR_EN",          "GND", 38.6,  8.0, "Storage (microSD)",    "Rev K K5 1.0k (C11702) POR-beating PD on PC9 SD_PWR_EN -> U_SD_SW.3 ON (<=0.198V < 0.35V V_IL_max!)", lay="B.Cu")
    add_res("R_TOUCH_EN_PD",  "1.0k", "TOUCH_PWR_EN",       "GND", 24.2, 23.0, "Touch (GT911)",        "Rev K K5 1.0k (C11702) POR-beating PD on PB0 TOUCH_PWR_EN -> U_TOUCH_SW.3 ON (<=0.198V < 0.35V V_IL_max!)", lay="B.Cu")
    add_res("R_FLC_PD",       "2.2k", "FL_COOL_PWM",        "GND",  4.2, 32.4, "Frontlight",     "2.2k PD on PB1 (0.283V < 0.40V V_CTRLl at POR; clear of U_FL_COOL EPAD thermal via!)", lay="B.Cu")
    add_res("R_FLW_PD",       "2.2k", "FL_WARM_PWM",        "GND", 23.8, 25.4, "Frontlight",     "2.2k PD on PB2 (0.283V < 0.40V V_CTRLl at POR!)", lay="B.Cu")
    add_res("R_FL_EN_PD",     "3.3k", "FL_BOOST_EN",        "GND", 48.2, 21.4, "Frontlight",     "3.3k PD on PB3 keeps Q_FL_PWR OFF at POR", lay="B.Cu")
    add_res("R_TCH_RST_PD",   "3.3k", "TOUCH_RST_N",        "GND", 16.4, 20.0, "Touch (GT911)",  "3.3k PD on PA0 holds GT911 in reset at POR", lay="B.Cu")
    add_res("R_TCH_INT_PD",   "3.3k", "TOUCH_INT_N",        "GND", 16.4, 21.05,"Touch (GT911)",  "3.3k PD on PA1 (shares GND via w/ R_TCH_RST_PD!)", lay="B.Cu")

    # Dual TPS61165DRVR Constant-Current Sense Resistors (200 mV / 10 Ohm = 20.0 mA, 4 mW!) & PB3 High-Side Gate PU
    add_res("R_FL_SET_C",     "10R",  "FL_COOL_FB",         "GND",  4.2, 33.45,"Frontlight",     "10R 1% Cool LED current-sense (200mV/10R=20mA regulated, 4mW; clear of U_FL_COOL EPAD thermal via!)", lay="B.Cu")
    add_res("R_FL_SET_W",     "10R",  "FL_WARM_FB",         "GND", 23.8, 26.45,"Frontlight",     "10R 1% Warm LED current-sense (200mV/10R=20mA regulated, 4mW — REV2-H02)", lay="B.Cu")
    add_res("R_FL_PWR_PU",    "100k", "FL_PWR_GATE_N",      "VSYS",48.2, 24.4, "Frontlight",     "Q_FL_PWR gate pull-up to VSYS (0.01uA sleep draw when PB3=LOW!)", lay="B.Cu")

    # EPD Control (Rev G P03: R_BS1_0R removed — J_EPD.8 BS1 tied directly to GND!)
    add_res("R_GDR",          "1.0M", "EPD_GDR",           "GND",             28.8, 38.4, "EPD Display & Boost", "GDR gate pull-down", lay="B.Cu")
    add_res("R_EPD_RST_PU",   "10k",  "EPD_RST_N",         "VDD_3V3_PERIPH",  28.6, 39.6, "EPD Display & Boost", "EPD RES# pull-up", lay="B.Cu")
    add_res("R_EPD_CS_PU",    "10k",  "BAO_EPD_CS_N",      "VDD_3V3_PERIPH",  30.6, 39.6, "EPD Display & Boost", "EPD CS# pull-up", lay="B.Cu")

    # VBAT Level-Shifted Divider on EAST side right beside Q_VSENSE & U_CHG (-55mm VBAT_1S wire length!)
    add_res("R_VSENSE_PU",    "100k", "VBAT_SENSE_EN_N",   "VDD_3V3",         38.6, 29.8, "Power Tree", "PC5 active-LOW VBAT sense disable PU", lay="B.Cu")
    add_res("R_VSENSE_HPU",   "100k", "VSENSE_PGATE",      "VBAT_1S",         40.4, 29.8, "Power Tree", "Q_VSENSE gate pull-up to 4.35V VBAT (0 uA OFF!)", lay="B.Cu")
    add_res("R_VBAT_TOP",     "390k", "VBAT_SW_DIV",       "VBAT_DIV_ADC",    40.4, 31.0, "Power Tree", "VBAT->ADC3 top (4.35V->0.888V <= 1.0V)", lay="B.Cu")
    add_res("R_VBAT_BOT",     "100k", "VBAT_DIV_ADC",      "GND",             40.4, 32.05,"Power Tree", "VBAT->ADC3 bottom (3.00V->0.612V)", lay="B.Cu")

    # USB CC, SE0, VBUS Detect, BQ25185 Config & Dual TPS62825 Dividers
    add_res("R_CC1",          "5.1k", "USB_CC1",           "GND",             43.4, 35.6, "USB & Pogo", "USB-C UFP CC1 Rd", lay="B.Cu")
    add_res("R_CC2",          "5.1k", "USB_CC2",           "GND",             43.4, 36.65,"USB & Pogo", "USB-C UFP CC2 Rd (shares GND via w/ R_CC1!)", lay="B.Cu")
    add_res("R_PROG_PU",      "100k", "USB_SE0_PROG_N",    "VDD_3V3",         37.4, 33.4, "USB & Pogo", "EMS4000RSW SEL=HIGH normal USB pull-up to VDD_3V3 (REV2-C04, matches Dabao v3c & open-drain PC13!)", lay="B.Cu")
    add_res("R_PROG_LIM",     "1.0k", "USB_SE0_PROG_N",    "SW_PROG_NODE",    56.4, 36.6, "USB & Pogo", "1.0k SW_PROG series current-limit protection resistor (R3-R2-HIGH-03b)", lay="B.Cu")
    add_res("R_VBUS_1",       "47k",  "VBUS_5V",           "VBUS_GATE",       40.6, 29.8, "Power Tree", "VBUS detect divider top 47k (VGS=3.40V >> 2.5V VGS_th_max per R1-L04!)", lay="B.Cu")
    add_res("R_VBUS_2",       "100k", "VBUS_GATE",         "GND",             40.6, 30.85,"Power Tree", "VBUS detect divider bottom 100k", lay="B.Cu")
    add_res("R_VBUS_PU",      "100k", "USB_VBUS_WAKE_N",   "VDD_3V3",         40.6, 27.6, "Power Tree", "PF1 USB_VBUS_WAKE_N pull-up", lay="B.Cu")

    add_res("R_ILIM_VSET",    "33.0k","CHG_ILIM_VSET",     "GND",             42.8, 28.4, "Power Tree", "BQ25185 exact 33.0k -> 4.35V HV-LiPo / 1100mA ILIM (C25779)", lay="B.Cu")
    add_res("R_ISET",         "1.0k", "CHG_ISET",          "GND",             42.8, 29.5, "Power Tree", "BQ25185 1.0k (C11702) -> 300mA (shares GND via w/ R_ILIM_VSET!)", lay="B.Cu")
    # Rev G P02: R_TS_BIAS [DNP] removed (TW 236257 has built-in 10k NTC)!
    add_res("R_CHG_STAT1_PU", "10k",  "CHG_STAT1_N",       "VDD_3V3",         48.6, 26.8, "Power Tree", "BQ25185 STAT1 open-drain 10k pull-up (TI Table 4-1 1-20k, R1-L01; PF4 INPUT ONLY)", lay="B.Cu")
    add_res("R_CHG_STAT2_PU", "10k",  "CHG_STAT2_N",       "VDD_3V3",         48.6, 27.85,"Power Tree", "BQ25185 STAT2 open-drain 10k pull-up (TI Table 4-1 1-20k, R1-L01; shares VDD_3V3 via!)", lay="B.Cu")

    add_res("R_B33_TOP",      "453k", "VDD_3V3",           "B33_FB",          47.4, 17.6, "Power Tree", "TPS62825 0.6*(1+453/100)=3.318V (+/-1% full temp)", lay="B.Cu")
    add_res("R_B33_BOT",      "100k", "B33_FB",            "GND",             47.4, 18.65,"Power Tree", "3.318V buck FB bottom", lay="B.Cu")
    add_res("R_B086_TOP",     "43.2k","VDD_0V86_BAO",      "B086_FB",         45.6, 21.2, "Power Tree", "TPS62825 0.6*(1+43.2/100)=0.8592V Kelvin remote sense (C25894)", lay="B.Cu")
    add_res("R_B086_BOT",     "100k", "B086_FB",           "GND",             47.2, 21.2, "Power Tree", "0.8592V buck FB bottom", lay="B.Cu")
    add_res("R_BUCK_EN",      "100k", "VSYS",              "BUCK_EN",         47.2, 23.2, "Power Tree", "Shared BUCK_EN pull-up to VSYS for U_BUCK3V3 & U_BUCK0V86 (REV2-C03 / R3-R2-CRIT-01)", lay="B.Cu")

    # I2C Sensors (CW2017 dual RC 100R & 470R + TS 10k + shared I2C pull-ups on B.Cu; Rev G P14: R_RTC_INT_PU removed!)
    add_res("R_CW_VDD",       "100R", "VBAT_1S",           "CW_VDD",          45.6, 35.0, "I2C Sensors", "CW2017 Fig 1 VDD RC filter (100R to VBAT+)", lay="B.Cu")
    add_res("R_CW_CELL",      "470R", "VBAT_1S",           "CW_VCELL",        45.6, 36.1, "I2C Sensors", "CW2017 Fig 1 VCELL RC filter (470R to VBAT+)", lay="B.Cu")
    add_res("R_CW_TS",        "10k",  "CW_TS",             "GND",             48.4, 35.8, "I2C Sensors", "CW2017 Pin 6 TS 10k to GND", lay="B.Cu")
    add_res("R_CW_ALRT_PU",   "100k", "CW_ALRT_N",         "VDD_3V3",         44.4, 37.5, "I2C Sensors", "CW2017 INT_N open-drain PU (PF5 INPUT ONLY)", lay="B.Cu")
    add_res("R_I2C_SCL",      "2.2k", "I2C0_SCL",          "VDD_3V3",         40.4, 15.2, "I2C Sensors", "400kHz I2C0_SCL pull-up", lay="B.Cu")
    add_res("R_I2C_SDA",      "2.2k", "I2C0_SDA",          "VDD_3V3",         40.4, 16.3, "I2C Sensors", "400kHz I2C0_SDA pull-up (shares VDD_3V3 via!)", lay="B.Cu")

    # microSD, Touch, Buttons & ESP32-C5 Pull-Ups (clean >= 1.05 mm Y-pitch for 0 courtyard overlaps; R_SD_PU/R_SD_DIS/R_TOUCH_PU/R_PERIPH_PU eliminated by 4x TPS22919DCKR QOD!)
    add_res("R_SD_CD_PU",     "47k",  "SD_CD_N",           "VDD_3V3",         34.4, 10.3, "Storage (microSD)", "SD CD# pull-up to VDD_3V3", lay="B.Cu")
    add_res("R_SD_CS_PU",     "47k",  "SD_CS_N",           "VDD_3V3_SD",      28.4,  9.2, "Storage (microSD)", "SD CS# pull-up", lay="B.Cu")
    add_res("R_SD_MOSI_PU",   "47k",  "SD_MOSI",           "VDD_3V3_SD",      30.4,  9.2, "Storage (microSD)", "SD MOSI pull-up", lay="B.Cu")
    add_res("R_SD_MISO_PU",   "47k",  "SD_MISO",           "VDD_3V3_SD",      32.4,  9.2, "Storage (microSD)", "SD MISO pull-up", lay="B.Cu")
    add_res("R_SD_DAT1_PU",   "47k",  "SD_DAT1",           "VDD_3V3_SD",      32.4,  8.0, "Storage (microSD)", "SD DAT1 47k pull-up to VDD_3V3_SD in SPI mode (R1-L07)", lay="B.Cu")
    add_res("R_SD_DAT2_PU",   "47k",  "SD_DAT2",           "VDD_3V3_SD",      28.4,  8.0, "Storage (microSD)", "SD DAT2 47k pull-up to VDD_3V3_SD in SPI mode (R1-L07)", lay="B.Cu")
    add_res("R_TCH_SCL_PU",   "4.7k", "TOUCH_SCL",         "VDD_3V3_TOUCH",   19.2, 22.0, "Touch (GT911)",     "GT911 isolated TOUCH_SCL 4.7k pull-up to VDD_3V3_TOUCH (0V when U_TOUCH_SW OFF, R1-M01)", lay="B.Cu")
    add_res("R_TCH_SDA_PU",   "4.7k", "TOUCH_SDA",         "VDD_3V3_TOUCH",   19.2, 23.1, "Touch (GT911)",     "GT911 isolated TOUCH_SDA 4.7k pull-up to VDD_3V3_TOUCH (0V when U_TOUCH_SW OFF, R1-M01)", lay="B.Cu")
    # Rev G P14: R_AOWAKE_PU removed (BTN_PWR_SENSE_N pulled up by R_BTN_PWR_PU directly drives U1 PF0 AO_WAKE_N & PF6!)
    # Keep ALL button pull-ups to VDD_3V3 strictly on CENTRAL ISLAND paired at >= 1.1 mm -> share 1 VDD_3V3 via!
    add_res("R_BTN_PWR_PU",   "100k", "BTN_PWR_SENSE_N",   "VDD_3V3",         48.4, 15.4, "Buttons & Wake",    "SW_PWR pull-up (direct U1 PF0 AO_WAKE_N & PF6; solid In3 VDD_3V3)", lay="B.Cu")
    add_res("R_BTN_DN_PU",    "100k", "BTN_DN_RIGHT_N",    "VDD_3V3",         48.4, 16.5, "Buttons & Wake",    "SW_DN_RIGHT pull-up (shares VDD_3V3 via w/ R_BTN_PWR_PU!)", lay="B.Cu")
    add_res("R_BTN_UP_PU",    "100k", "BTN_UP_LEFT_N",     "VDD_3V3",         14.4, 20.6, "Buttons & Wake",    "SW_UP_LEFT pull-up (central island -> solid In3 VDD_3V3)", lay="B.Cu")

    # Rev K K4/K5: MANDATORY 1.0 kOhm R_WIFI_EN_PD (C11702) + 4.7 kOhm SN74AXC4T774 B-side pull-ups (Sec 7.3.9 <=7k rule!)
    add_res("R_WIFI_EN_PD",   "1.0k", "WIFI_PWR_EN",       "GND",             23.2,  6.2, "Wi-Fi/BLE (ESP32-C5)", "Rev K K5 1.0k (C11702) POR-beating PD on PB15 WIFI_PWR_EN -> U_WIFI_SW.3 ON (<=0.198V < 0.35V V_IL_max @ 16k cold GPIOPU!)", lay="B.Cu")
    add_res("R_WIFI_PU",      "10k",  "WIFI_CHIP_PU",      "VDD_3V3_WIFI",    32.6, 14.8, "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 CHIP_PU 10k/1uF RC pull-up", lay="B.Cu")
    add_res("R_WIFI_PU_PD",   "100k", "BAO_WIFI_CHIP_PU",  "GND",             31.6, 28.8, "Wi-Fi/BLE (ESP32-C5)", "Baochip PB10 WIFI_CHIP_PU idle pull-down when isolated", lay="B.Cu")
    add_res("R_WIFI_CS_PU",   "4.7k", "WIFI_SPI_CS_N",     "VDD_3V3_WIFI",    25.8, 17.2, "Wi-Fi/BLE (ESP32-C5)", "Rev K K4 4.7k (C25900) pull-up on U_WIFI_LVL1.9 B4 WIFI_SPI_CS_N to VDD_3V3_WIFI (TI SN74AXC4T774 Sec 7.3.9)", lay="B.Cu")
    add_res("R_C5_IO28_PU",   "10k",  "C5_BOOT_N",         "VDD_3V3_WIFI",    15.8, 16.4, "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 GPIO28 SPI-boot pull-up (J_DBG.10 via Q_ESP_DBG_ISO)", lay="B.Cu")
    add_res("R_ESP_TX_PU",    "4.7k", "ESP_UART_TX",       "VDD_3V3_WIFI",    25.8, 13.4, "Wi-Fi/BLE (ESP32-C5)", "Rev K K4 4.7k (C25900) pull-up on ESP_UART_TX (U_WIFI.21 U0RXD, post 470R R_LVL_TX_SER from U_WIFI_LVL2.12 B1, TI SN74AXC4T774 Sec 7.3.9)", lay="B.Cu")

    # -------------------------------------------------------------------------
    # 10. REV G B.Cu ATE TEST POINTS (24 TOTAL: 16 POWER RAILS + 7 BRING-UP SIGNALS + 1 SCOPE GND)
    #     - Rev G P06 (-7 TPs): Removed high-speed stub TPs (TP_SD_CLK, TP_WIFI_CLK, TP_EPD_CS, TP_EPD_BUSY)
    #       and duplicate TP_GND2/3/4; retained TP_GND1 adjacent to TP_EPD_VCOM, ALL 16 power rails,
    #       TP_EPD_1V8, TP_C5_USB_DP/DN, and bring-up ATE signals!
    #     - 0% paste (paste_exempt=True), >= 2.05 mm pitch, >= 1.55 mm probe clearance!
    # -------------------------------------------------------------------------
    tp_specs = [
        # Paired analog TPs + adjacent scope GND clip TP_GND1
        ("TP_EPD_VCOM",  "EPD_VCOM",          31.6, 36.2, True,  "EPD VCOM (-2V) analog TP"),
        ("TP_GND1",      "GND",               33.95,36.2, True,  "Dedicated scope GND clip #1 (paired 2.35mm from TP_EPD_VCOM, >=1.35mm e2e!)"),
        ("TP_VBAT_ADC",  "VBAT_DIV_ADC",      39.8, 34.4, True,  "PA7 ADC3 battery sense analog TP (beside Q_VSENSE!)"),
        # All 15 remaining Power Rail TPs (16 power rails total with TP_EPD_VCOM!)
        ("TP_VBUS",      "VBUS_5V",           39.2, 41.2, False, "Power rail TP: VBUS 5.0V (post F_VBUS)"),
        ("TP_VBAT",      "VBAT_1S",           57.0, 41.2, False, "Power rail TP: VBAT_1S 3.0-4.35V (post F_BAT & Q_BAT_REV)"),
        ("TP_VSYS",      "VSYS",              41.6, 28.0, False, "Power rail TP: VSYS PowerPath (3.8-4.575V)"),
        ("TP_3V3",       "VDD_3V3",           41.6, 17.0, False, "Power rail TP: VDD_3V3 3.318V (+/-1%)"),
        ("TP_0V86",      "VDD_0V86_BAO",      39.6, 23.6, False, "Power rail TP: VDD_0V86_BAO 0.8592V (+/-1%)"),
        ("TP_2V5",       "VDD_2V5_BAO_INT",   28.6, 17.4, False, "Power rail TP: Baochip internal 2.55V LDO (probe ONLY)"),
        ("TP_3V3_PER",   "VDD_3V3_PERIPH",    35.8, 29.8, False, "Power rail TP: VDD_3V3_PERIPH gated EPD+Touch"),
        ("TP_3V3_SD",    "VDD_3V3_SD",        39.6,  6.4, False, "Power rail TP: VDD_3V3_SD gated microSD"),
        ("TP_3V3_TCH",   "VDD_3V3_TOUCH",     22.2, 23.2, False, "Power rail TP: VDD_3V3_TOUCH gated GT911"),
        ("TP_3V3_WF",    "VDD_3V3_WIFI",      27.0,  6.2, False, "Power rail TP: VDD_3V3_WIFI gated ESP32-C5"),
        ("TP_FL_AN",     "FL_COOL_A",          5.8, 40.4, False, "Power rail TP: Frontlight Cool TPS61165 constant-current anode"),
        ("TP_FL_WARM",   "FL_WARM_A",         24.4, 29.8, False, "Power rail TP: Frontlight Warm TPS61165 constant-current anode"),
        ("TP_EPD_VGH",   "EPD_VGH",           27.2, 36.2, False, "Power rail TP: EPD +20V VGH"),
        ("TP_EPD_VGL",   "EPD_VGL",           29.4, 36.2, False, "Power rail TP: EPD -20V VGL"),
        ("TP_EPD_1V8",   "EPD_VDD_1V8_INT",   25.0, 36.2, False, "Power rail TP: J_EPD.18 isolated 1.8V internal reg (Gate G0!)"),
        # 6 Bring-Up Signal TPs (7 signal TPs total with TP_VBAT_ADC!; high-speed SPI/EPD stub TPs removed per Rev G P06!)
        ("TP_I2C_SCL",   "I2C0_SCL",          37.2, 13.4, False, "Signal TP: Shared 400kHz I2C0_SCL"),
        ("TP_I2C_SDA",   "I2C0_SDA",          37.2, 15.6, False, "Signal TP: Shared 400kHz I2C0_SDA"),
        ("TP_SE0",       "USB_SE0_PROG_N",    36.8, 36.4, False, "Signal TP: PC13 USB SE0 / Bootloader"),
        ("TP_PERIPH_EN", "PERIPH_PWR_EN",     37.6, 29.2, False, "Signal TP: PA2 PERIPH_PWR_EN (U_PERIPH_SW.3 ON)"),
        ("TP_C5_USB_DN", "C5_USB_DN",         27.0,  8.6, False, "Signal TP: ESP32-C5 GPIO13 USB_D-"),
        ("TP_C5_USB_DP", "C5_USB_DP",         29.4,  8.6, False, "Signal TP: ESP32-C5 GPIO14 USB_D+"),
    ]
    for tref, tnet, tx, ty, tanch, tnote in tp_specs:
        add(CompDef(
            ref=tref, value=tnet, footprint="TestPoint_D1.0mm", mpn="TP-1MM-ENIG", lcsc="",
            x=tx, y=ty, layer="B.Cu", height_mm=0.035, body_w=1.0, body_h=1.0,
            category="tp", subsystem="Debug & Mech", paste_exempt=True, notes=tnote,
            pins=[PinDef("1", "TP", tnet, "passive")],
        ), anch=tanch)

    legalize_reve_placements(comps, anchored)
