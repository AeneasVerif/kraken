from _tt27a_c5_reve_pins import *

def _populate_build_tt27a_c5_reve_components_p2(anchored, add, comps):
    add(CompDef(
        ref="U_SD_MUX", value="TS3A5018RSVR", footprint="UQFN-16_1.8x2.6mm_P0.4mm",
        mpn="TS3A5018RSVR", lcsc="C201641", x=39.3, y=10.2, layer="F.Cu",
        height_mm=0.55, body_w=1.80, body_h=2.60, category="ic",
        subsystem="Storage (microSD)", unit_usd=0.62,
        notes="4-ch SD SPI mux on F.Cu (LCSC C201641; exact UQFN-16 RSV0016A: 6=GND, 13=SD_MUX_EN_N, 14=VDD_3V3, 15=SD_BUS_SEL_C5)",
        pins=ts3a5018_rsv(
            no1="C5_SD_CLK_ENA_D", com1="SD_CLK",  nc2="TT_QSPI_SD0", no2="C5_SD_MOSI_RST_D", com2="SD_MOSI",
            com3="SD_MISO",        no3="C5_SD_MISO", nc3="TT_QSPI_SD1", com4="SD_CS_N", no4="C5_SD_CS_N", nc4="TT_SD_CS_N",
            en_n="SD_MUX_EN_N", vplus="VDD_3V3", sel_in="SD_BUS_SEL_C5", nc1="TT_QSPI_SCK",
        ),
    ), is_anchored=True)

    add(CompDef(
        ref="U_FL_MUX", value="TS3A5018RSVR", footprint="UQFN-16_1.8x2.6mm_P0.4mm",
        mpn="TS3A5018RSVR", lcsc="C201641", x=22.0, y=23.6, layer="F.Cu",
        height_mm=0.55, body_w=1.80, body_h=2.60, category="ic",
        subsystem="Frontlight", unit_usd=0.62,
        notes="Frontlight PWM mux on F.Cu (LCSC C201641) controlled by PCAL6416A P0_6 (0=TTIHP27a default -> zero Wi-Fi wake flicker!)",
        pins=ts3a5018_rsv(
            no1="C5_FL_COOL_PWM", com1="FL_COOL_PWM", nc2="TT_FL_DAC_PWM", no2="C5_FL_WARM_PWM", com2="FL_WARM_PWM",
            com3="NC_FLM_7", no3="NC_FLM_8", nc3="NC_FLM_9", com4="NC_FLM_10", no4="NC_FLM_11", nc4="NC_FLM_12",
            en_n="GND", vplus="VDD_3V3", sel_in="FL_MUX_SEL", nc1="TT_FL_DAC_PWM",
        ),
    ), is_anchored=True)

    add(CompDef(
        ref="U_EPD_ISO", value="TS3A5018RSVR", footprint="UQFN-16_1.8x2.6mm_P0.4mm",
        mpn="TS3A5018RSVR", lcsc="C201641", x=28.3, y=28.4, layer="F.Cu",
        height_mm=0.55, body_w=1.80, body_h=2.60, category="ic",
        subsystem="EPD Bus Mux", unit_usd=0.62,
        notes="EPD SPI anti-backfeed isolator on F.Cu (LCSC C201641; exact RSV0016A: EN#=EPD_ISO_EN_N disconnects EPD in sleep)",
        pins=ts3a5018_rsv(
            no1="NC_EISO_1", com1="EPD_SCLK", nc2="TT_QSPI_SD0", no2="NC_EISO_4", com2="EPD_SDA",
            com3="EPD_CS_N", no3="NC_EISO_8", nc3="TT_EPD_CS_N", com4="EPD_DC_N", no4="NC_EISO_11", nc4="TT_EPD_DC_N",
            en_n="EPD_ISO_EN_N", vplus="VDD_3V3", sel_in="GND", nc1="TT_QSPI_SCK",
        ),
    ), is_anchored=True)

    # U_EPD_BUF: R1-C02 — TI SN74LVC1G125DCKR SC-70-5 (0.65mm pitch, LCSC C7833, 1.10mm) on F.Cu with Pin 5 (VCC) = VDD_3V3_PERIPH!
    # When VDD_3V3_PERIPH = 0V (sleep/cold boot), Ioff partial-power-down spec guarantees Y (TT_QSPI_SD1) is high-Z (<= +/-10uA), eliminating XIP contention!
    add(CompDef(
        ref="U_EPD_BUF", value="SN74LVC1G125DCKR", footprint="SC-70-5",
        mpn="SN74LVC1G125DCKR", lcsc="C7833", x=31.95, y=30.8, rot=180.0, layer="F.Cu",
        height_mm=1.10, body_w=1.40, body_h=2.15, category="ic",
        subsystem="EPD Bus Mux", unit_usd=0.18,
        notes="TI SN74LVC1G125DCKR SC-70-5 (LCSC C7833) on F.Cu: Pin 5 VCC=VDD_3V3_PERIPH (Ioff Hi-Z when rail=0V -> 0 TT_QSPI_SD1 contention!) + C_EPDBUF <1.5mm",
        pins=[
            PinDef("1", "OE#", "EPD_CS_N",       "input"),
            PinDef("2", "A",   "EPD_SDA_RD",     "input"),
            PinDef("3", "GND", "GND",            "power_in"),
            PinDef("4", "Y",   "TT_QSPI_SD1",    "tri_state"),
            PinDef("5", "VCC", "VDD_3V3_PERIPH", "power_in"),
        ],
    ), is_anchored=True)

    # 3x TPD4E05U06DQAR (USON-10, 0.55mm on F.Cu, LCSC C138714)
    add(CompDef(
        ref="U_ESD_SD", value="TPD4E05U06DQAR", footprint="USON-10_2.5x1.0mm_P0.5mm",
        mpn="TPD4E05U06DQAR", lcsc="C138714", x=39.4, y=6.4, layer="F.Cu",
        height_mm=0.55, body_w=2.8, body_h=1.6, category="diode",
        subsystem="Storage (microSD)", rated_v=5.5, unit_usd=0.28,
        notes="4-ch flow-through ESD array on F.Cu protecting microSD CLK/MOSI/MISO/CS# (LCSC C138714)",
        pins=tpd4e05_flow("SD_CLK", "SD_MOSI", "SD_MISO", "SD_CS_N"),
    ), is_anchored=True)

    add(CompDef(
        ref="U_ESD_TOUCH", value="TPD4E05U06DQAR", footprint="USON-10_2.5x1.0mm_P0.5mm",
        mpn="TPD4E05U06DQAR", lcsc="C138714", x=22.2, y=20.4, layer="F.Cu",
        height_mm=0.55, body_w=2.8, body_h=1.6, category="diode",
        subsystem="Touch (GT911)", rated_v=5.5, unit_usd=0.28,
        notes="4-ch flow-through ESD array on F.Cu right beside J_TOUCH protecting RST/TOUCH_SCL/TOUCH_SDA/TOUCH_INT (LCSC C138714 — R1-M01)",
        pins=tpd4e05_flow("TOUCH_RST_N", "TOUCH_SCL", "TOUCH_SDA", "TOUCH_INT"),
    ), is_anchored=True)

    add(CompDef(
        ref="U_ESD_BTN", value="TPD4E05U06DQAR", footprint="USON-10_2.5x1.0mm_P0.5mm",
        mpn="TPD4E05U06DQAR", lcsc="C138714", x=60.6, y=16.8, rot=90.0, layer="F.Cu",
        height_mm=0.55, body_w=2.8, body_h=1.6, category="diode",
        subsystem="Buttons & Wake", rated_v=5.5, unit_usd=0.28,
        notes="4-ch flow-through ESD array on F.Cu protecting all 4 perimeter tactile switches (LCSC C138714)",
        pins=tpd4e05_flow("BTN_PWR_N", "BTN_UP_N", "BTN_DN_N", "SW_RST_N"),
    ), is_anchored=True)

    # Ferrite Bead (0402, 0.55mm on F.Cu to keep B.Cu <= 0.40mm, LIVE-VERIFIED LCSC C76891 1.5A; Rev G P12 removed FB_ANA!)
    add(CompDef(
        ref="FB_WIFI_RF", value="120R_1.5A_FB", footprint="0402",
        mpn="BLM15PD121SN1D", lcsc="C76891", x=18.8, y=10.6, layer="F.Cu",
        height_mm=0.55, body_w=1.2, body_h=0.7, category="ind",
        subsystem="Wi-Fi/BLE (ESP32-C5)", rated_current_a=1.5, unit_usd=0.05,
        notes="Murata BLM15PD121SN1D 1.5A <=0.095 Ohm DCR RF power bead (on F.Cu for B.Cu<=0.40mm)",
        pins=p2("VDD_3V3_WIFI", "VDD_3V3_WIFI_RF"),
    ))

    # -------------------------------------------------------------------------
    # 9. PASSIVES (ALL MLCCs STRICTLY INSIDE MLCC_SAFE_POLY, 1:1 UNIQUE LCSC!)
    # -------------------------------------------------------------------------
    # 9A. TTIHP27a Clock, QSPI 22R, Boot Straps (0R POP + 10k DNP!), Latches, Decap
    passives: List[CompDef] = [
        _make_res("R_TT_CLK",      "22R",  "TT_CLK_RAW",     "TT_CLK_48M",    38.8, 15.6, "B.Cu", "TTIHP27a ASIC", "22R damping on 48MHz quartz SPXO right at North u_clk Pin 50 (0.40mm on B.Cu)"),
        _make_res("R_TT_CLK_PD",   "100k", "TT_CLK_48M",     "GND",           38.8, 14.6, "B.Cu", "TTIHP27a ASIC", "Rev K S1/K2 100k PD parks TT_CLK_48M cleanly at 0V when Y_TT is in ST#=0 Hi-Z shutdown"),
        _make_res("R_YTT_BYP",     "0R",   "Y_TT_CLR_N",     "GND",           55.0, 25.2, "B.Cu", "TTIHP27a ASIC", "Rev K K2 DNP 0-Ohm contention-free Day-1 bring-up bypass pad from Y_TT_CLR_N (U_YTT_FF.6 CLR#) to GND (forces Q#=TT_Y_OE=VDD_3V3 with 0 push-pull contention — R1R8-M3/R2K8-M4/R3-M1)", dnp=True),
        _make_res("R_SLP_PD",      "453k", "TT_SLEEP_STROBE","GND",           30.5, 22.2, "B.Cu", "TTIHP27a ASIC", "Rev K K2 453k PD (0402WGF4533TCE C27009, 7.32 uA held HIGH in sleep) on TT_SLEEP_STROBE (U_TT.10 uo_out[1])"),
        _make_res("R_SLP_FILT",    "10k",  "TT_SLEEP_STROBE","SLP_FILT_RC",   55.6, 20.1, "B.Cu", "TTIHP27a ASIC", "Rev K K2 10k + 100pF (1.0 us) glitch filter resistor right at U_YTT_BUF.2 A"),
        _make_cap("C_SLP_FILT",    "100p_50_0402", "SLP_FILT_RC", "GND", 3.32, 57.5, 23.0, "F.Cu", "TTIHP27a ASIC", "Rev K K2 100pF C0G glitch filter cap (tau = 1.0 us) right at U_YTT_BUF.2 A"),
        _make_res("R_YTT_CLR_PU",  "100k", "Y_TT_CLR_N",     "VDD_3V3",       55.0, 24.0, "B.Cu", "TTIHP27a ASIC", "Rev K K2 100k pull-up on U_YTT_FF.6 CLR# (driven LOW by D_YTT_CLR on SYS_RST_N or TT_WAKE_INT_N)"),
        _make_cap("C_YTT_BUF",     "100n_16_0402", "VDD_3V3","GND", 3.32,     57.5, 16.5, "F.Cu", "TTIHP27a ASIC", "Rev K K2 U_YTT_BUF (SN74AUP1G17DBVR) Pin 5 VCC 100nF local decoupling"),
        _make_cap("C_YTT_FF",      "100n_16_0402", "VDD_3V3","GND", 3.32,     55.8, 16.5, "F.Cu", "TTIHP27a ASIC", "Rev K K2 U_YTT_FF (SN74LVC1G74DCUR) Pin 8 VCC 100nF local decoupling"),
        _make_cap("C_YTT_1",  "1u_10_0402_lp", "VDD_3V3", "GND", 3.32, 35.6, 14.8, "B.Cu", "TTIHP27a ASIC", "Y_TT VCC 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_YTT_2",  "10n_50_0402",  "VDD_3V3", "GND", 3.32, 35.2, 15.6, "F.Cu", "TTIHP27a ASIC", "Y_TT VCC 10nF VHF bypass"),

        # 22R QSPI series termination placed directly adjacent to East uio[1..5] Pins 34..38!
        _make_res("R_QSPI_SD0", "22R", "TT_QSPI_SD0_IC", "TT_QSPI_SD0", 43.2, 24.8, "B.Cu", "TTIHP27a ASIC", "22R QSPI SD0 damping adjacent to East uio[1] Pin 34"),
        _make_res("R_QSPI_SD1", "22R", "TT_QSPI_SD1_IC", "TT_QSPI_SD1", 43.2, 23.8, "B.Cu", "TTIHP27a ASIC", "22R QSPI SD1 damping adjacent to East uio[2] Pin 35"),
        _make_res("R_QSPI_SCK", "22R", "TT_QSPI_SCK_IC", "TT_QSPI_SCK", 43.2, 22.8, "B.Cu", "TTIHP27a ASIC", "22R QSPI SCK damping adjacent to East uio[3] Pin 36"),
        _make_res("R_QSPI_SD2", "22R", "TT_QSPI_SD2_IC", "TT_QSPI_SD2", 43.2, 21.8, "B.Cu", "TTIHP27a ASIC", "22R QSPI SD2 damping adjacent to East uio[4] Pin 37"),
        _make_res("R_QSPI_SD3", "22R", "TT_QSPI_SD3_IC", "TT_QSPI_SD3", 43.2, 20.8, "B.Cu", "TTIHP27a ASIC", "22R QSPI SD3 damping adjacent to East uio[5] Pin 38"),

        # Boot port 00 strapped directly to GND in copper on East U_TT pins 47 & 48 (ui[6..7])
        _make_res("R_FAULT_PD",   "100k", "TT_SYS_FAULT_IN", "GND",     43.2, 18.6, "B.Cu", "TTIHP27a ASIC", "Mandatory 100k PD on East ui[5] Pin 46 SafeGuard faultIn"),
        _make_res("R_BIO9_PD",    "100k", "TT_SPI_DEV_SEL",  "GND",     31.0, 23.8, "B.Cu", "TTIHP27a ASIC", "100k PD on West uo[5] Pin 14 BIO-9 SPI_DEV_SEL -> default 0 = EPD"),

        # Unified 1.0ms SYS_RST_N POR RC (100k + 10nF) resetting U_TTLATCH (1CLR#/2CLR#), U_IOEXP (PCAL6416A.24) & D_YTT_CLR.1!
        _make_res("R_SYS_RST_PU",   "100k", "SYS_RST_N",          "VDD_3V3", 31.8, 14.8, "B.Cu", "TTIHP27a ASIC", "Unified 1.0ms SYS_RST_N POR pull-up (100k + 10nF -> U_TTLATCH + PCAL6416A + D_YTT_CLR)"),
        _make_cap("C_SYS_RST",      "10n_50_0402", "SYS_RST_N",   "GND", 3.32, 31.8, 16.4, "F.Cu", "TTIHP27a ASIC", "Unified 1.0ms SYS_RST_N POR RC cap (guaranteed (0,0) latch state & Y_TT running on attach)"),
        _make_res("R_LATCH_ENA_PD", "100k", "C5_SD_CLK_ENA_D",    "GND",     28.0, 15.0, "B.Cu", "TTIHP27a ASIC", "U_TTLATCH 1D (C5 GPIO25) pull-down when C5 OFF"),
        _make_res("R_LATCH_RST_PD", "100k", "C5_SD_MOSI_RST_D",   "GND",     28.0, 16.0, "B.Cu", "TTIHP27a ASIC", "U_TTLATCH 2D (C5 GPIO26) pull-down when C5 OFF"),
        _make_res("R_LATCH_CLK_PD", "100k", "C5_TT_LATCH_CLK",    "GND",     28.0, 17.0, "B.Cu", "TTIHP27a ASIC", "Shared U_TTLATCH 1CLK/2CLK pull-down (0 false edges when C5 OFF)"),
        _make_res("R_TT_SELRST_PU", "10k",  "TT_SEL_RST_N",       "VDD_3V3", 25.0,  7.5, "B.Cu", "TTIHP27a ASIC", "10k PU on TT_SEL_RST_N right at Q_SEL_RST (fast <0.5us rise fixing R3-LOW-01)"),
        _make_res("R_C5_SRST_PD",   "100k", "C5_TT_SEL_RST",      "GND",     21.6,  8.6, "B.Cu", "TTIHP27a ASIC", "Q_SEL_RST gate PD (C5 GPIO23) right between U_WIFI.33 & Q_SEL_RST -> OFF when C5 OFF"),
        _make_res("R_TT_SINC_ISO",  "1k",   "C5_TT_SEL_INC",      "TT_SEL_INC", 29.4, 13.0, "B.Cu", "TTIHP27a ASIC", "1k series isolation on TT_SEL_INC (C5 GPIO6 -> U_TT.2)"),
        _make_res("R_TT_SINC_PD",   "100k", "TT_SEL_INC",         "GND",     29.4, 14.0, "B.Cu", "TTIHP27a ASIC", "Keeps TT_SEL_INC LOW when C5 OFF"),
        _make_res("R_TT_SCL_PD",    "100k", "TT_I2C_SCL_DRV",     "GND",     30.2, 24.4, "B.Cu", "TTIHP27a ASIC", "Q_I2C_TT SCL gate PD -> Hi-Z in reset"),
        _make_res("R_TT_SDA_PD",    "100k", "TT_I2C_SDA_DRV",     "GND",     30.2, 25.4, "B.Cu", "TTIHP27a ASIC", "Q_I2C_TT SDA gate PD -> Hi-Z in reset"),
        _make_res("R_LVL_URX_SER",  "470R", "LVL_TT_UART_RX_RAW", "TT_UART_RX", 28.0, 24.4, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "470R series isolation between U_WIFI_LVL.2 A2 (LVL_TT_UART_RX_RAW) and TT_UART_RX / J_DBG.3 eliminating debug UART driver contention (R2K8-M3/R1R8-L5)"),
        _make_res("R_CS2_PU",       "10k",  "TT_RAW_CS2_N",       "VDD_3V3", 30.5, 22.8, "B.Cu", "TTIHP27a ASIC", "10k pull-up on TT_RAW_CS2_N (U_CS_DEMUX.3 E# / U_TT.40 uio[7]) keeping U_CS_DEMUX disabled in reset (R1-M03)"),

        # TTIHP27a QFN_TT_IHP_REV25A Local Decoupling:
        # Local 100 nF F.Cu HF caps + 1.0 uF LP 0.33 mm B.Cu bulk right near North/South VDD_Core (30, 64) & VDD_IO / VAA_Analog (17, 23, 32, 52, 58)!
        _make_cap("C_TT_1V25_N", "100n_16_0402",  "VDD_1V25_TT",   "GND", 1.25, 33.8, 15.8, "F.Cu", "TTIHP27a ASIC", "U_TT North VDD_Core Pin 64 local 100nF F.Cu HF bypass"),
        _make_cap("C_TT_1V25_S", "100n_16_0402",  "VDD_1V25_TT",   "GND", 1.25, 41.6, 26.8, "F.Cu", "TTIHP27a ASIC", "U_TT South VDD_Core Pin 30 local 100nF F.Cu HF bypass"),
        _make_cap("C_TT_VAA_N",  "100n_16_0402",  "VDD_3V3",       "GND", 3.32, 37.5, 15.8, "F.Cu", "TTIHP27a ASIC", "U_TT North VAA_Analog Pin 58 / VDD_IO Pin 52 local 100nF F.Cu HF bypass"),
        _make_cap("C_TT_VAA_S",  "100n_16_0402",  "VDD_3V3",       "GND", 3.32, 34.0, 26.8, "F.Cu", "TTIHP27a ASIC", "U_TT South VAA_Analog Pin 23 / VDD_IO Pin 17 local 100nF F.Cu HF bypass"),
        _make_cap("C_TT_1V25_1", "1u_10_0402_lp", "VDD_1V25_TT",   "GND", 1.25, 33.8, 15.6, "B.Cu", "TTIHP27a ASIC", "U_TT North VDD_Core Pin 64 local 1.0uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_TT_1V25_2", "1u_10_0402_lp", "VDD_1V25_TT",   "GND", 1.25, 43.2, 17.6, "B.Cu", "TTIHP27a ASIC", "U_TT VDD_Core 1.25V 1uF 10V LP 0.33mm B.Cu bypass #2"),
        _make_cap("C_TT_1V25_3", "1u_10_0402_lp", "VDD_1V25_TT",   "GND", 1.25, 40.4, 27.0, "B.Cu", "TTIHP27a ASIC", "U_TT South VDD_Core Pin 30 local 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_TT_3V3_1",  "1u_10_0402_lp", "VDD_3V3",       "GND", 3.32, 37.2, 15.6, "B.Cu", "TTIHP27a ASIC", "U_TT North VAA_Analog Pin 58 / VDD_IO Pin 52 1uF 10V LP 0.33mm B.Cu bulk"),
        _make_cap("C_TT_3V3_2",  "1u_10_0402_lp", "VDD_3V3",       "GND", 3.32, 33.6, 26.8, "B.Cu", "TTIHP27a ASIC", "U_TT South VDD_IO Pin 17 / VAA_Analog Pin 23 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_TT_3V3_3",  "1u_10_0402_lp", "VDD_3V3",       "GND", 3.32, 41.8, 27.0, "B.Cu", "TTIHP27a ASIC", "U_TT South VDD_IO Pin 32 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_FLASH",     "1u_10_0402_lp", "VDD_3V3",       "GND", 3.32, 37.4, 30.4, "B.Cu", "TTIHP27a ASIC", "U_FLASH VCC 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_PSRAM",     "1u_10_0402_lp", "VDD_3V3",       "GND", 3.32, 31.8, 28.0, "B.Cu", "TTIHP27a ASIC", "Rev G P05: U_PSRAM single low-profile 0.33mm B.Cu 1.0uF 10V X5R bypass directly under U_PSRAM.8 (Ceff=0.38uF >= 0.1uF spec, C_PSRAM_BLK removed!)"),
        _make_cap("C_CSDEMUX",   "1u_10_0402_lp", "VDD_3V3",       "GND", 3.32, 30.5, 21.4, "B.Cu", "TTIHP27a ASIC", "U_CS_DEMUX (SN74LVC1G19DCKR) VCC 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_LATCH",     "100n_16_0402", "VDD_3V3",       "GND", 3.32, 30.4, 14.8, "F.Cu", "TTIHP27a ASIC", "Rev G Missed Win #1: U_TTLATCH (SN74LVC74ABQAR) Pin 14 VCC 100nF F.Cu bypass (<2.5mm)"),

        # Rev G P01+P02+P12: Entire qAdcAssist backup ADC front-end & dead-end qDacPwm10 analog RC filter REMOVED!

        # 9C. EPD Boost & Isolated 1.8V Passives (ALL HV caps 10uF 50V 0805 C440198 on F.Cu!; Rev G P03/P05/P16 cleaned!)
        _make_res("R_GDR",       "1M",       "EPD_GDR",      "GND",            22.2, 34.4, "B.Cu", "EPD Display & Boost", "GDR pull-down"),
        _make_res("R_ESE_SSD",   "2R2_0603", "EPD_RESE",     "GND",            21.8, 35.2, "F.Cu", "EPD Display & Boost", "Rev G P16: Direct 2.2R 1% 0603 SSD1677 sense resistor EPD_RESE <-> GND (JP_RESE & R_ESE_UC removed!)"),
        _make_res("R_EPD_RD",    "1k",       "EPD_SDA",      "EPD_SDA_RD",     29.5, 31.0, "B.Cu", "EPD Bus Mux",         "Half-duplex EPD SDA readback resistor"),
        _make_res("R_EPD_RST_PU","10k",      "EPD_RST_N",    "VDD_3V3_PERIPH", 25.0, 32.2, "B.Cu", "EPD Display & Boost", "EPD RES# pull-up to switched VDD_3V3_PERIPH"),
        _make_res("R_EPD_CS_PU", "10k",      "EPD_CS_N",     "VDD_3V3_PERIPH", 25.0, 33.2, "B.Cu", "EPD Display & Boost", "EPD CS# pull-up to switched VDD_3V3_PERIPH"),
        _make_cap("C_EPD_ISO",   "1u_10_0402_lp", "VDD_3V3",        "GND", 3.32, 27.6, 28.8, "B.Cu", "EPD Bus Mux",         "U_EPD_ISO VCC 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_EPDBUF",    "100n_16_0402",  "VDD_3V3_PERIPH", "GND", 3.32, 31.3, 32.65, "F.Cu", "EPD Bus Mux",        "Dedicated local 100nF bypass on U_EPD_BUF.5 switched VDD_3V3_PERIPH (<2.2mm, Ioff Hi-Z in sleep — R1-C02)"),
        _make_cap("C_EPD_CFLY",  "10u_50_0805",  "EPD_SW", "EPD_CP_NEG",  20.0, 29.0, 24.75, "F.Cu", "EPD Display & Boost", "Flying charge-pump cap (10uF 50V 0805 C440198 >=2.5x)"),
        _make_cap("C_EPD_VGH",   "10u_50_0805",  "EPD_VGH",        "GND", 20.0, 25.0, 21.6, "F.Cu", "EPD Display & Boost", "+20V VGH reservoir (10uF 50V 0805 C440198 >=2.5x)"),
        _make_cap("C_EPD_VGL",   "10u_50_0805",  "EPD_VGL",        "GND", 20.0, 27.0, 22.3, "F.Cu", "EPD Display & Boost", "-20V VGL reservoir (10uF 50V 0805 C440198 >=2.5x)"),
        _make_cap("C_EPD_VSH1",  "1u_50_0603",   "EPD_VSH1",       "GND", 15.0, 21.2, 26.9, "F.Cu", "EPD Display & Boost", "+15V VSH1 cap (1.0uF 50V 0603 C15849, 3.33x Vmargin per SSD1677 ref schematic)"),
        _make_cap("C_EPD_VSH2",  "1u_50_0603",   "EPD_VSH2",       "GND", 15.0, 22.8, 26.9, "F.Cu", "EPD Display & Boost", "+15V VSH2 cap (1.0uF 50V 0603 C15849, 3.33x Vmargin per SSD1677 ref schematic)"),
        _make_cap("C_EPD_VSL",   "1u_50_0603",   "EPD_VSL",        "GND", 15.0, 25.2, 29.1, "F.Cu", "EPD Display & Boost", "-15V VSL cap (1.0uF 50V 0603 C15849, 3.33x Vmargin per SSD1677 ref schematic)"),
        _make_cap("C_EPD_VIN",   "1u_10_0402_lp", "VDD_3V3_PERIPH", "GND", 3.32, 24.6, 33.8, "B.Cu", "EPD Display & Boost", "EPD boost input 1.0uF 10V LP 0.33mm B.Cu bypass right under L_EPD (+C_EPD_VCI 1uF)"),
        _make_cap("C_EPD_VCOM",  "1u_50_0603",   "EPD_VCOM",       "GND",  5.0, 43.75, 22.5, "F.Cu", "EPD Display & Boost", "EPD VCOM reservoir cap (1uF 50V 0603)"),
        _make_cap("C_EPD_VCI",   "1u_10_0402_lp", "VDD_3V3_PERIPH", "GND", 3.32, 30.2, 35.8, "B.Cu", "EPD Display & Boost", "EPD VCI/VDDIO 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_cap("C_EPD_VDD1V8","1u_10_0402_lp", "EPD_VDD_1V8_INT","GND", 1.80, 28.8, 35.8, "B.Cu", "EPD Display & Boost", "CRITICAL: J_EPD.18 isolated 1.8V LDO 1uF 10V LP 0.33mm B.Cu cap to GND ONLY!"),

        # 9D. Peripherals: GT911 (47k R_TOUCH_IPD 0x5D PD on direct U_TT.43 ui[2] + isolated TOUCH_SCL/SDA via Q_I2C_TCH!), Frontlight 18.5V, RX8130CE, CW2017, PCAL6416A, microSD
        _make_res("R_TOUCH_EN_PD","100k", "TOUCH_PWR_EN",   "GND",            16.5, 16.0, "B.Cu", "Touch (GT911)", "Rev K K5 U_TOUCH_SW (TPS22919DCKR) 100k POR pulldown"),
        _make_res("R_TOUCH_RPD",  "100k", "TOUCH_RST_N",    "GND",            17.8, 16.0, "B.Cu", "Touch (GT911)", "GT911 RST# PD when rail OFF"),
        _make_res("R_TOUCH_IPD",  "47k",  "TOUCH_INT",      "GND",            19.2, 16.0, "B.Cu", "Touch (GT911)", "Rev K S1/K6 47k PD on direct U_TT.43 ui[2] straps GT911 to 0x5D & holds 0.00V when VDD_3V3_TOUCH=0V!"),
        _make_res("R_TCH_SCL_PU", "4k7",  "TOUCH_SCL",      "VDD_3V3_TOUCH",  18.2, 19.6, "B.Cu", "Touch (GT911)", "4.7k pull-up on isolated TOUCH_SCL to switched VDD_3V3_TOUCH (0.0uA back-feed — R1-M01)"),
        _make_res("R_TCH_SDA_PU", "4k7",  "TOUCH_SDA",      "VDD_3V3_TOUCH",  19.8, 19.6, "B.Cu", "Touch (GT911)", "4.7k pull-up on isolated TOUCH_SDA to switched VDD_3V3_TOUCH (0.0uA back-feed — R1-M01)"),
        _make_cap("C_TOUCH_1",    "1u_10_0402_lp", "VDD_3V3_TOUCH", "GND", 3.32, 15.2, 17.6, "B.Cu", "Touch (GT911)", "GT911 VDD 1uF 10V LP 0.33mm B.Cu bypass"),

        # Dual TPS61165DRVR Constant-Current Frontlight Passives (REV2-H02: 10R FB -> 20mA regulated, 4mW!)
        _make_res("R_FL_SET_C",   "10R",  "FL_COOL_FB",    "GND",          3.0, 35.4, "B.Cu", "Frontlight", "10R 1% Cool LED current-sense (200mV/10R=20mA regulated, 4mW — REV2-H02)"),
        _make_res("R_FL_SET_W",   "10R",  "FL_WARM_FB",    "GND",         18.2, 36.8, "B.Cu", "Frontlight", "10R 1% Warm LED current-sense (200mV/10R=20mA regulated, 4mW — REV2-H02)"),
        _make_res("R_FL_PWR_PU",  "100k", "FL_PWR_GATE_N", "VSYS",        45.6, 23.2, "B.Cu", "Frontlight", "Q_FL_PWR gate pull-up to VSYS (0.01uA sleep when FL_BOOST_EN=0!)"),
        _make_res("R_FL_EN_PD",   "100k", "FL_BOOST_EN",   "GND",         45.6, 25.4, "B.Cu", "Frontlight", "Frontlight Q_FL_PWR_DRV EN pull-down (defaults OFF at POR)"),
        _make_res("R_FLC_PD",     "100k", "FL_COOL_PWM",   "GND",          3.0, 34.0, "B.Cu", "Frontlight", "U_FL_COOL CTRL PWM pull-down"),
        _make_res("R_FLW_PD",     "100k", "FL_WARM_PWM",   "GND",         18.2, 35.6, "B.Cu", "Frontlight", "U_FL_WARM CTRL PWM pull-down"),
        _make_cap("C_FL_MUX",     "1u_10_0402_lp", "VDD_3V3", "GND", 3.32, 23.4, 24.4, "B.Cu", "Frontlight", "U_FL_MUX VCC 1uF 10V LP 0.33mm B.Cu bypass"),
        _make_res("R_FLMUX_PD",   "100k", "FL_MUX_SEL",    "GND",         23.4, 25.4, "B.Cu", "Frontlight", "Defaults FL_MUX_SEL=0 -> TTIHP27a owns FL (no Wi-Fi wake flicker!)"),

        # I2C Sensors: Epson RX8130CE B6 (1.0uF C_RTC_VOUT on Pin 9 ONLY + 100nF C_RTC_DEC + U_FOUT_BUF), CW2017BAAD, PCAL6416AHF
        _make_cap("C_RTC_VOUT",  "1u_10_0402_lp", "RTC_VOUT_1U", "GND", 3.32, 32.5, 14.3, "B.Cu", "I2C Sensors", "CRITICAL Rev K K3: RX8130CE Pin 9 VOUT internal switched regulator 1.0uF smoothing cap to GND ONLY!"),
        _make_cap("C_RTC_DEC",   "100n_16_0402",  "VDD_3V3",     "GND", 3.32, 29.0, 14.3, "F.Cu", "I2C Sensors", "Rev K K3 RX8130CE B6 local 100nF VDD/VIO decoupling"),
        _make_res("R_RTC_IRQ",   "10k",  "RTC_IRQ_N",     "VDD_3V3",     43.0, 13.6, "B.Cu", "I2C Sensors", "Rev K K3 RX8130CE Pin 6 open-drain /IRQ pull-up (-> PCAL6416A P1_6)"),
        _make_res("R_FOUT_OE",   "0R",   "FOUT_BUF_OE_N", "GND",         27.8, 21.0, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "Rev K K3 0-Ohm OE# enable strap on U_FOUT_BUF.1 (I_off Hi-Z when VDD_3V3_WIFI=0V)"),
        _make_cap("C_FOUT_BUF",  "100n_16_0402", "VDD_3V3_WIFI", "GND", 3.32, 29.5, 24.4, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "Rev K K3 U_FOUT_BUF Pin 5 switched VDD_3V3_WIFI 100nF local decoupling"),
        _make_res("R_CW_VDD",    "100R", "VBAT_1S",     "CW_VDD",  46.8, 16.0, "B.Cu", "I2C Sensors", "CW2017 Fig 1 VDD 100R RC from VBAT+"),
        _make_cap("C_CW_VDD",    "1u_10_0402_lp", "CW_VDD",  "GND", 4.35, 46.8, 17.0, "B.Cu", "I2C Sensors", "CW2017 Fig 1 VDD 1.0uF 10V LP 0.33mm B.Cu bypass"),
        _make_res("R_CW_CELL",   "470R", "VBAT_1S",     "CW_VCELL",48.2, 16.0, "B.Cu", "I2C Sensors", "CW2017 Fig 1 VCELL 470R RC from VBAT+"),
        _make_cap("C_CW_CELL",   "1u_10_0402_lp", "CW_VCELL","GND", 4.35, 48.2, 17.0, "B.Cu", "I2C Sensors", "CW2017 Fig 1 VCELL 1.0uF 10V LP 0.33mm B.Cu bypass"),
        _make_res("R_CW_TS",     "10k",  "CW_TS",       "GND",     48.4, 18.0, "B.Cu", "I2C Sensors", "CW2017 Pin 6 TS 10k pull-down to GND per cw2017.pdf (R5 NEW-MED-03)"),
        _make_res("R_CW_ALRT",   "10k",  "CW_ALRT_N",   "VDD_3V3", 46.8, 19.6, "B.Cu", "I2C Sensors", "CW2017 open-drain INT_N pull-up (-> PCAL6416A P1_5)"),
        _make_res("R_I2C_SCL",   "2k2",  "I2C0_SCL",    "VDD_3V3", 33.0, 15.0, "B.Cu", "I2C Sensors", "Single-master 400kHz I2C0_SCL pull-up"),
        _make_res("R_I2C_SDA",   "2k2",  "I2C0_SDA",    "VDD_3V3", 33.0, 16.0, "B.Cu", "I2C Sensors", "Single-master 400kHz I2C0_SDA pull-up"),
        _make_cap("C_IOEXP_DEC", "100n_16_0402", "VDD_3V3", "GND", 3.32, 47.4, 13.0, "F.Cu", "I2C Sensors", "Rev K K1 PCAL6416AHF Pins 21/23 VDD local 100nF F.Cu HF decoupling"),
        _make_cap("C_IOEXP_1",   "1u_10_0402_lp","VDD_3V3", "GND", 3.32, 43.85, 12.6, "B.Cu", "I2C Sensors", "Rev K K1 PCAL6416AHF 1.0uF 10V LP 0.33mm B.Cu decoupling"),

        # microSD & U_SD_MUX (R_SD_DIS deleted since TPS22919DCKR integrates 24R typ QOD; SD_CD_N uses PCAL6416A internal 100k PU!)
        _make_res("R_SD_EN_PD",   "100k", "SD_PWR_EN",     "GND",        36.0,  5.0, "B.Cu", "Storage (microSD)", "Rev K K5 U_SD_SW (TPS22919DCKR) 100k POR pulldown"),
        _make_res("R_SDMUX_EN_PU","100k", "SD_MUX_EN_N",   "VDD_3V3",    36.0,  6.0, "B.Cu", "Storage (microSD)", "Rev K K5 U_SD_MUX.13 EN# pull-up (inverted from SD_PWR_EN by Q_MUX_EN_INV Ch2)"),
        _make_res("R_SD_CS_PU",   "47k",  "SD_CS_N",       "VDD_3V3_SD", 27.6,  5.0, "B.Cu", "Storage (microSD)", "SD CS# SPI pull-up"),
        _make_res("R_SD_MOSI_P",  "47k",  "SD_MOSI",       "VDD_3V3_SD", 27.6,  6.0, "B.Cu", "Storage (microSD)", "SD MOSI pull-up"),
        _make_res("R_SD_MISO_P",  "47k",  "SD_MISO",       "VDD_3V3_SD", 27.6,  7.0, "B.Cu", "Storage (microSD)", "SD MISO pull-up"),
        _make_res("R_SD_DAT1_PU", "47k",  "SD_DAT1",       "VDD_3V3_SD", 35.0,  3.8, "B.Cu", "Storage (microSD)", "47k pull-up on J_SD DAT1 (Pin 8) to VDD_3V3_SD preventing floating input current in SPI mode (R1-L07)"),
        _make_res("R_SD_DAT2_PU", "47k",  "SD_DAT2",       "VDD_3V3_SD", 27.6,  3.8, "B.Cu", "Storage (microSD)", "47k pull-up on J_SD DAT2 (Pin 1) to VDD_3V3_SD preventing floating input current in SPI mode (R1-L07)"),
        _make_res("R_SDMUX_PD",   "100k", "SD_BUS_SEL_C5", "GND",        33.6, 13.0, "B.Cu", "Storage (microSD)", "Defaults SD_BUS_SEL_C5=0 (U_WIFI.10 GPIO1) -> TTIHP27a owns SD"),
        _make_cap("C_SD_1",       "1u_10_0402_lp", "VDD_3V3_SD", "GND", 3.32, 34.0,  7.4, "B.Cu", "Storage (microSD)", "microSD 1.0uF 10V LP 0.33mm B.Cu bulk (+1uF C_SD_2)"),
        _make_cap("C_SD_2",       "1u_10_0402_lp", "VDD_3V3_SD", "GND", 3.32, 34.4,  6.2, "B.Cu", "Storage (microSD)", "microSD 1uF 10V LP 0.33mm B.Cu HF bypass"),
        _make_cap("C_SD_MUX",     "1u_10_0402_lp", "VDD_3V3",    "GND", 3.32, 39.2, 10.6, "B.Cu", "Storage (microSD)", "U_SD_MUX VCC 1uF 10V LP 0.33mm B.Cu bypass"),

        # 9E. ESP32-C5HF4 Dual-Feed 3-Element CLC Pi-Matching, 48MHz XTAL, Boot, SN74AXC4T774 1Mbps UART+Flow+Wake, USB 22R, Cold-Boot RC
        _make_cap("C_YC5_1",    "15p_50_0402",  "C5_XTAL_P",   "GND",         3.32, 20.2,  9.4, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "48MHz XTAL CL=10pF load cap 1 (15pF C0G C1548 BASIC, 2.8mm from Y_C5)"),
        _make_cap("C_YC5_2",    "15p_50_0402",  "C5_XTAL_N",   "GND",         3.32, 20.6,  7.2, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "48MHz XTAL CL=10pF load cap 2 (15pF C0G C1548 BASIC, 3.1mm from Y_C5)"),
        # Boot/UART/Wake pull-ups & U_WIFI_LVL dual-supply decoupling on ESP32-C5HF4 side
        _make_res("R_C5_BOOT",    "10k",  "C5_BOOT_N",       "VDD_3V3_WIFI", 21.0, 12.2, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "GPIO28 normal SPI boot pull-up (isolated via D_PROG_CC BAT54XV2T1G!)"),
        _make_res("R_C5_WAKE_B_PU","4k7", "C5_WAKE_TT_N",    "VDD_3V3_WIFI", 22.4, 12.2, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "Rev K K4/K6 4.7k pull-up on U_WIFI.25 GPIO15 (C5_WAKE_TT_N -> U_WIFI_LVL.9 B4)"),
        _make_res("R_C5_URX_P",   "4k7",  "C5_UART0_RX",     "VDD_3V3_WIFI", 25.2, 12.2, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "4.7k pull-up on C5 UART0 RX (U_WIFI_LVL.12 B1)"),
        _make_res("R_C5_UTX_P",   "4k7",  "C5_UART0_TX",     "VDD_3V3_WIFI", 25.2, 13.2, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "4.7k pull-up on C5 UART0 TX (U_WIFI_LVL.11 B2 w/ 470R R_C5_TX_DAMP)"),
        _make_res("R_C5_TX_DAMP", "470R", "C5_UART0_TX_RAW", "C5_UART0_TX",  26.8, 13.8, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "470R series harmonic damping resistor on ESP32-C5 U0TXD per Espressif HDG Sec 1.3 (R1-M02)"),
        _make_cap("C_WIFILVL_A",  "100n_16_0402", "VDD_3V3",      "GND", 3.32, 29.6, 13.6, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "Rev K K4 U_WIFI_LVL (SN74AXC4T774RSVR) Pin 14 VCCA local 100nF decoupling"),
        _make_cap("C_WIFILVL_B",  "100n_16_0402", "VDD_3V3_WIFI", "GND", 3.32, 27.6, 13.2, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "Rev K K4 U_WIFI_LVL (SN74AXC4T774RSVR) Pin 13 VCCB local 100nF decoupling"),
        # Bulletproof Default-ON WIFI_PWR_EN (100k PU) + 10k Series Isolation + Q_PROG_WEN SW_PROG Force-ON + CHIP_PU RC (10k + 1.0uF!)
        _make_res("R_WIFI_DEF_PU",  "100k", "WIFI_PWR_EN",  "VDD_3V3",      46.75, 10.5, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "Round-8b 100k default-ON pull-up on WIFI_PWR_EN (U_IOEXP.4 P0_3 -> V(WIFI_SW_ON)=2.75V at POR & SW_RST; 33.18 uA when P0_3=0 in sleep — R1R8-H1/R2K8-H2)", rot=90.0),
        _make_res("R_PCAL_WEN_SER", "10k",  "WIFI_PWR_EN",  "WIFI_SW_ON",   43.25,  9.75, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "Round-8b 10k series isolation between WIFI_PWR_EN (U_IOEXP.4) and WIFI_SW_ON (U_WIFI_SW.3 ON & Q_PROG_WEN.3 Drain; <=332 uA during SW_PROG force-ON)"),
        _make_res("R_SW_PROG_PU",   "10k",  "SW_PROG_N",    "VDD_3V3",      57.0, 11.75, "B.Cu", "Buttons & Wake", "10k pull-up on SW_PROG_N holding Q_PROG_WEN Gate at V_GS=0.00V OFF when SW_PROG is released (0.00 uA sleep)", rot=90.0),
        _make_res("R_WIFI_PU",    "10k",  "WIFI_CHIP_PU",  "VDD_3V3_WIFI",20.2, 13.8, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 CHIP_PU 10k pull-up"),
        _make_cap("C_WIFI_PU",    "1u_10_0402_lp", "WIFI_CHIP_PU","GND",  3.32, 22.8, 18.8, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 CHIP_PU 1.0uF 10V LP 0.33mm B.Cu RC (<2.3mm from Pin 7 per datasheet p.31)"),
        # ESP32-C5 Pin-Adjacent Digital & RF-filtered Decoupling (<= 3.0 mm from U_WIFI supply pins!) + 10uF F.Cu Bulk (< 3.5 mm — R1-M02!)
        _make_cap("C_WIFI_BLK", "10u_10_0603",   "VDD_3V3_WIFI",    "GND", 3.32, 26.75, 13.75, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 local 10uF 10V X5R 0603 TX burst bulk cap on F.Cu (<3.5mm from U_WIFI — R1-M02)"),
        _make_cap("C_WIFI_1",   "1u_10_0402_lp", "VDD_3V3_WIFI",    "GND", 3.32, 21.8, 19.2, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDPST1 Pin 8 1.0uF 10V LP 0.33mm B.Cu bypass (<=2.4mm from U_WIFI.8 — R1-M02)"),
        _make_cap("C_WIFI_2",   "1u_10_0402_lp", "VDD_3V3_WIFI",    "GND", 3.32, 24.8, 10.1, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDPST2 Pin 24 1.0uF 10V LP 0.33mm B.Cu bypass (<=1.8mm from U_WIFI.24 — R1-M02)"),
        _make_cap("C_WIFI_3",   "1u_10_0402_lp", "VDD_3V3_WIFI",    "GND", 3.32, 17.2, 10.6, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDPST3 Pin 39 1.0uF 10V LP 0.33mm B.Cu bypass (<=2.4mm from U_WIFI.39 — R1-M02)"),
        _make_cap("C_WIFI_RF1", "1u_10_0402_lp", "VDD_3V3_WIFI_RF", "GND", 3.32, 16.2, 11.5, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDA1/2 Pin 40-41 1.0uF 10V LP 0.33mm B.Cu bypass (<=2.7mm from U_WIFI.40 — R1-M02)"),
        _make_cap("C_WIFI_RF2", "1u_10_0402_lp", "VDD_3V3_WIFI_RF", "GND", 3.32, 15.9, 15.0, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDA3/4/5 Pin 44-46 1.0uF 10V LP 0.33mm B.Cu bypass (<=2.6mm from U_WIFI.45 — R1-M02)"),
        _make_cap("C_WIFI_RF3", "1u_10_0402_lp", "VDD_3V3_WIFI_RF", "GND", 3.32, 20.1, 19.2, "B.Cu", "Wi-Fi/BLE (ESP32-C5)", "ESP32-C5 VDDA6/7/8 Pin 1/3/6 1.0uF 10V LP 0.33mm B.Cu bypass (<=2.4mm from U_WIFI.3 — R1-M02)"),

        # 9F. Power Tree: USB CC, VBUS det (47k/100k -> V_GS=3.40V!), BQ25185 (33k/1k, 10k STAT1/2!), TPS62825, TLV75801, Wake/Buttons
        _make_res("R_CC1",       "5k1",  "USB_CC1",      "GND",     41.6, 36.8, "B.Cu", "USB & Pogo", "USB-C UFP CC1 Rd"),
        _make_res("R_CC2",       "5k1",  "USB_CC2",      "GND",     43.0, 36.8, "B.Cu", "USB & Pogo", "USB-C UFP CC2 Rd"),
        _make_res("R_VBUS_1",    "47k",  "VBUS_5V",      "VBUS_GATE",46.5, 34.6, "B.Cu", "Power Tree", "VBUS detect divider top 47k -> V_GS=3.40V at VBUS=5.0V (R1-L04)"),
        _make_res("R_VBUS_2",    "100k", "VBUS_GATE",    "GND",     46.5, 35.6, "B.Cu", "Power Tree", "VBUS detect divider bot"),
        _make_res("R_VBUS_PU",   "100k", "VBUS_DET_N",   "VDD_3V3", 45.2, 35.6, "B.Cu", "Power Tree", "VBUS_DET_N pull-up"),
        # BQ25185DLHR exact Rev K configuration (10k STAT1/2 open-drain pull-ups — R1-L01!)
        _make_res("R_ILIM_VSET", "33k",  "CHG_ILIM_VSET","GND",     47.5, 21.0, "B.Cu", "Power Tree", "BQ25185 exact 33.0k -> 4.35V VBATREG & 1100mA ILIM"),
        _make_res("R_ISET",      "1k",   "CHG_ISET",     "GND",     47.5, 22.0, "B.Cu", "Power Tree", "BQ25185 1.0k -> 300mA cool fast-charge (Tj<=82C sealed!)"),
        _make_res("R_CHG_PU1",   "10k",  "CHG_STAT1_N",  "VDD_3V3", 46.0, 21.0, "B.Cu", "Power Tree", "BQ25185 STAT1 10k open-drain pull-up (R1-L01)"),
        _make_res("R_CHG_PU2",   "10k",  "CHG_STAT2_N",  "VDD_3V3", 46.0, 22.0, "B.Cu", "Power Tree", "BQ25185 STAT2 10k open-drain pull-up (R1-L01)"),
        _make_cap("C_CHG_IN",    "4u7_10_0402",  "VBUS_5V", "GND", 5.00, 45.5, 23.9, "F.Cu", "Power Tree", "BQ25185 IN 4.7uF 10V 0402 C23733 (2.0x Vmargin, Ceff=1.27uF >= 1.0uF, total VBUS=4.8uF <= 10uF USB spec)"),
        _make_cap("C_VBUS_HF",   "1u_10_0402_lp", "VBUS_5V", "GND", 5.00, 45.4, 24.8, "B.Cu", "Power Tree", "VBUS HF 1uF 10V LP 0.33mm B.Cu bypass (2.0x Vmargin; total VBUS=5.7uF <= 10uF USB spec)"),
        _make_cap("C_VSYS",      "10u_25_0603",  "VSYS",    "GND", 4.58, 45.6, 22.6, "F.Cu", "Power Tree", "BQ25185 PowerPath VSYS 10uF 25V bulk (5.5x margin, 90deg east canyon beside U_CHG)"),
        _make_cap("C_VBAT",      "4u7_10_0402",  "VBAT_1S", "GND", 4.35, 59.5, 23.0, "F.Cu", "Power Tree", "BQ25185 BAT 4.7uF 10V 0402 C23733 bypass on right wing VBAT_1S bus (2.3x Vmargin, Ceff=1.43uF)"),
        # TPS62825DMQR 3.318V Buck (453k / 100k + TI Eq. 5 mandatory 120pF Cff [REV2-C06] + BUCK_EN RC + 2x 22uF 25V 0805; R_B33_PG removed per Rev G!)
        _make_res("R_B33_TOP",   "453k", "VDD_3V3",   "B33_FB",     47.5, 26.0, "B.Cu", "Power Tree", "TPS62825 453k FB top -> 3.318V +/-1.0%"),
        _make_res("R_B33_BOT",   "100k", "B33_FB",    "GND",        47.5, 27.0, "B.Cu", "Power Tree", "TPS62825 100k FB bottom"),
        _make_cap("C_B33_FF",    "120p_50_0402", "VDD_3V3", "B33_FB", 3.32, 46.8, 25.0, "F.Cu", "Power Tree", "TPS62825 TI Eq. 5 mandatory 120pF 50V C0G feedforward cap (REV2-C06!)"),
        _make_res("R_BUCK_EN",   "100k", "VSYS",      "BUCK_EN",    49.0, 26.0, "B.Cu", "Power Tree", "TPS62825 EN pull-up to VSYS"),
        _make_cap("C_BUCK_EN",   "100n_16_0402", "BUCK_EN", "GND",  4.58, 50.4, 28.0, "F.Cu", "Power Tree", "TPS62825 EN soft-start RC cap (REV1-M04!)"),
        _make_cap("C_B33_IN",    "10u_25_0603",  "VSYS",    "GND",  4.58, 45.6, 25.7, "F.Cu", "Power Tree", "TPS62825 VIN 10uF 25V bulk right beside U_BUCK3V3 (90deg east canyon)"),
        _make_cap("C_B33_OUT1",  "22u_25_0805",  "VDD_3V3", "GND",  3.32, 43.7, 25.8, "F.Cu", "Power Tree", "VDD_3V3 22uF 25V 0805 bulk #1 right beside L_B33/U_BUCK3V3 (Ceff=15.8uF, honest 1.45mm max!)"),
        _make_cap("C_B33_OUT2",  "22u_25_0805",  "VDD_3V3", "GND",  3.32, 54.25, 21.20, "F.Cu", "Power Tree", "VDD_3V3 22uF 25V 0805 bulk #2 on right wing (Ceff=15.8uF -> 31.7uF total >= 10uF!)"),
        # TLV75801PDRVR 1.250V LDO (127k / 100k + 10pF Cff + 4.7uF IN/OUT relocated <2.5mm from U_LDO1V25 Pins 1 & 6!)
        _make_res("R_LDO_TOP",   "127k", "VDD_1V25_TT","LDO1V25_FB", 44.0, 17.6, "B.Cu", "Power Tree", "TLV75801 127k FB top -> 0.55*(1+127/100)=1.2485V +/-1%"),
        _make_res("R_LDO_BOT",   "100k", "LDO1V25_FB", "GND",        44.0, 18.6, "B.Cu", "Power Tree", "TLV75801 100k FB bottom"),
        _make_cap("C_LDO_FF",    "10p_50_0402", "VDD_1V25_TT", "LDO1V25_FB", 1.25, 43.4, 20.2, "F.Cu", "Power Tree", "TLV75801 10pF C0G feed-forward cap (<2.5mm from U_LDO1V25.1/2)"),
        _make_cap("C_LDO_IN",    "4u7_10_0402", "VDD_3V3",     "GND", 3.32, 46.0, 16.0, "F.Cu", "Power Tree", "TLV75801 IN 4.7uF ceramic relocated <2.5mm from U_LDO1V25.6 (Rev G P05)"),
        _make_cap("C_LDO_OUT",   "4u7_10_0402", "VDD_1V25_TT", "GND", 1.25, 44.0, 16.0, "F.Cu", "Power Tree", "TLV75801 OUT 4.7uF ceramic relocated <2.5mm from U_LDO1V25.1 (+4.7uF C_TT_1V25_1; Rev G P05)"),
        # Peripheral rail POR PD, U_EPD_ISO EN# PU, PCAL6416A INT# PU (10k!) & SW_RST pull-up (buttons use PCAL6416A internal 100k pull-ups per K1!)
        _make_res("R_PERIPH_EN_PD", "100k", "PERIPH_PWR_EN", "GND",     38.0, 32.0, "B.Cu", "Power Tree", "Rev K K5 U_PERIPH_SW (TPS22919DCKR) 100k POR pulldown"),
        _make_res("R_EPDISO_EN_PU", "100k", "EPD_ISO_EN_N",  "VDD_3V3", 39.5, 32.0, "B.Cu", "EPD Bus Mux", "Rev K K5 U_EPD_ISO.13 EN# pull-up (inverted from PERIPH_PWR_EN by Q_MUX_EN_INV Ch1)"),
        _make_res("R_TTWAKE_PU",    "10k",  "TT_WAKE_INT_N", "VDD_3V3", 44.0, 12.6, "B.Cu", "Buttons & Wake", "Rev K K1 10k pull-up on PCAL6416AHF Pin 22 INT# (TT_WAKE_INT_N)"),
        _make_res("R_SW_RST_P",     "10k",  "SW_RST_N",      "VDD_3V3", 57.2, 30.8, "B.Cu", "Buttons & Wake", "SW_RST pull-up"),
    ]
    for p in passives:
        add(p, is_anchored=False)

    # Anchored Genuine 3-Element 0402 C-L-C RF Pi-Matching Networks immediately at U_WIFI Pins 42 (2.4G) & 48 (5G) (R1-H05!)
    # Inline 0/90-deg microwave layout with 2.40 mm separation (y=13.75 vs y=16.15 -> >=0.45mm CPWG separation + RF_CPWG_GND pour & stitch vias between feeds!)
    c_rf2g_sh1 = _make_cap("C_RF2G_SH1", "1p5_50_0402_dnp", "WIFI_RF_2G",  "GND",         3.32, 16.70, 13.27, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "2.4GHz CLC Pi-Match chip-side 1.5pF C0G shunt (Murata GRM1555C1H1R5BA01D C76957, DNP default — R1-H05)", dnp=True)
    c_rf2g_sh2 = _make_cap("C_RF2G_SH2", "1p5_50_0402_dnp", "WIFI_ANT_2G", "GND",         3.32, 13.90, 14.30, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "2.4GHz CLC Pi-Match antenna-side 1.5pF C0G shunt (Murata GRM1555C1H1R5BA01D C76957, DNP default — R1-H05)", dnp=True)
    c_rf5g_sh1 = _make_cap("C_RF5G_SH1", "0p5_50_0402_dnp", "WIFI_RF_5G",  "GND",         3.32, 17.30, 16.65, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "5GHz CLC Pi-Match chip-side 0.5pF C0G shunt (Murata GRM1555C1HR50BA01D C77179, DNP default — R1-H05)", dnp=True)
    c_rf5g_sh2 = _make_cap("C_RF5G_SH2", "0p5_50_0402_dnp", "WIFI_ANT_5G", "GND",         3.32, 14.40, 16.65, "F.Cu", "Wi-Fi/BLE (ESP32-C5)", "5GHz CLC Pi-Match antenna-side 0.5pF C0G shunt (Murata GRM1555C1HR50BA01D C77179, DNP default — R1-H05)", dnp=True)
    c_rf2g_sh1.rot = 90.0   # Pin 1 (WIFI_RF_2G) faces SOUTH onto y=13.75 2G line; Pin 2 (GND) faces NORTH!
    c_rf2g_sh2.rot = 270.0  # Pin 1 (WIFI_ANT_2G) faces NORTH onto y=13.75 2G line; Pin 2 (GND) faces SOUTH!
    c_rf5g_sh1.rot = 270.0  # Pin 1 (WIFI_RF_5G) faces NORTH onto y=16.15 5G line; Pin 2 (GND) faces SOUTH (+0.11mm crtyd gap to J_TOUCH & U_WIFI)!
    c_rf5g_sh2.rot = 270.0  # Pin 1 (WIFI_ANT_5G) faces NORTH onto y=16.15 5G line; Pin 2 (GND) faces SOUTH!
    add(c_rf2g_sh1, is_anchored=True)
    add(CompDef(
        ref="L_RF2G_S", value="2.4nH", footprint="0402",
        mpn="LQG15HS2N4S02D", lcsc="C97997", x=15.30, y=13.75, rot=180.0, layer="F.Cu",
        height_mm=0.55, body_w=1.0, body_h=0.5, category="ind",
        subsystem="Wi-Fi/BLE (ESP32-C5)", rated_current_a=0.85, unit_usd=0.03,
        notes="Murata LQG15HS2N4S02D (C97997) 2.4nH +/-0.3nH SRF>=6GHz 2.4GHz CLC Pi-Match series inductor -> 50R CPWG -> ANT1.2 (R1-H05)",
        pins=p2("WIFI_RF_2G", "WIFI_ANT_2G"),
    ), is_anchored=True)
    add(c_rf2g_sh2, is_anchored=True)
    add(c_rf5g_sh1, is_anchored=True)
    add(CompDef(
        ref="L_RF5G_S", value="1.5nH", footprint="0402",
        mpn="LQG15HS1N5S02D", lcsc="C77106", x=15.85, y=16.15, rot=180.0, layer="F.Cu",
        height_mm=0.55, body_w=1.0, body_h=0.5, category="ind",
        subsystem="Wi-Fi/BLE (ESP32-C5)", rated_current_a=1.00, unit_usd=0.03,
        notes="Murata LQG15HS1N5S02D (C77106) 1.5nH +/-0.3nH SRF>=6GHz 5GHz CLC Pi-Match series inductor -> 50R CPWG -> ANT1.1 (R1-H05)",
        pins=p2("WIFI_RF_5G", "WIFI_ANT_5G"),
    ), is_anchored=True)
    add(c_rf5g_sh2, is_anchored=True)

    # Anchored USB 2.0 HS 22R series termination resistors directly north of U_ESD_USB (rot=90 -> zero-via USBCONN_P/N & +0.225 mm IPC-7351B gap!)
    add(_make_res("R_USB_DN", "22R", "USBCONN_N", "C5_USB_DN", 41.9, 30.1, "F.Cu", "USB & Pogo", "22R USB 2.0 D- series termination (straight flow-through from U_ESD_USB)", rot=90.0), is_anchored=True)
    add(_make_res("R_USB_DP", "22R", "USBCONN_P", "C5_USB_DP", 42.9, 30.1, "F.Cu", "USB & Pogo", "22R USB 2.0 D+ series termination (straight flow-through from U_ESD_USB)", rot=90.0), is_anchored=True)

    # -------------------------------------------------------------------------
    # 10. ALWAYS-ON DEBUG HEADERS + COMPLETE 29-TP B.Cu ATE GRID (0% PASTE!)
    # -------------------------------------------------------------------------
    # J_DBG: Always-on 6-pin debug pad strip (0% paste)
    add(CompDef(
        ref="J_DBG", value="TT_UART_DBG_6P", footprint="PinHeader_1x06",
        mpn="ENIG-PAD-1X06", lcsc="", x=35.4, y=34.2, layer="B.Cu",
        height_mm=0.05, body_w=7.6, body_h=1.4, category="conn",
        subsystem="Debug & Mech", paste_exempt=True,
        notes="Always-on TTIHP27a debug header (0% paste): 1=VDD_3V3, 2=TX, 3=RX, 4=RST_N, 5=ENA, 6=GND",
        pins=[
            PinDef("1", "VDD_3V3", "VDD_3V3",     "passive"),
            PinDef("2", "TX",      "TT_UART_TX",  "passive"),
            PinDef("3", "RX",      "TT_UART_RX",  "passive"),
            PinDef("4", "RST_N",   "TT_RST_N",    "passive"),
            PinDef("5", "ENA",     "TT_CTRL_ENA", "passive"),
            PinDef("6", "GND",     "GND",         "passive"),
        ],
    ), is_anchored=True)

    # J_C5_JTAG: ESP32-C5 6-pin JTAG debug strip (0% paste, outside GT911_COF_LANDING!)
    add(CompDef(
        ref="J_C5_JTAG", value="C5_JTAG_6P", footprint="PinHeader_1x06",
        mpn="ENIG-PAD-1X06", lcsc="", x=24.6, y=34.2, layer="B.Cu",
        height_mm=0.05, body_w=7.6, body_h=1.4, category="conn",
        subsystem="Debug & Mech", paste_exempt=True,
        notes="ESP32-C5 dedicated JTAG header (GPIO2..5 JTAG ONLY, Pin 1 = switched VDD_3V3_WIFI target VREF sense while J_DBG.1 is always-on VDD_3V3; 0% paste)",
        pins=[
            PinDef("1", "VREF_WF", "VDD_3V3_WIFI", "passive"),
            PinDef("2", "TMS",     "C5_JTAG_TMS",  "passive"),
            PinDef("3", "TDI",     "C5_JTAG_TDI",  "passive"),
            PinDef("4", "TCK",     "C5_JTAG_TCK",  "passive"),
            PinDef("5", "TDO",     "C5_JTAG_TDO",  "passive"),
            PinDef("6", "GND",     "GND",          "passive"),
        ],
    ), is_anchored=True)

    # Complete 21-point B.Cu ATE Test Point Suite (>= 2.0 mm pitch, >= 1.50 mm non-TP clearance, 0% paste!)
    # Rev G P01/P06/P12: Removed TP_DAC_ANA, TP_GND_DAC, TP_ADC_IN, TP_GND_ADC, TP_GND_VCOM, TP_TT_CLK, TP_TT_CS0, TP_TT_CS2, TP_EPD_BUSY!
    # Preserves TP_GND_3V3, TP_EPD_1V8, TP_EPD_VCOM & ALL power-rail / bring-up ATE TPs!
    tp_specs = [
        # --- Scope Probe GND Clip + Paired PSU/Analog Targets ---
        ("TP_EPD_VCOM", "EPD_VCOM",        34.0, 41.8, True,  "EPD VCOM analog TP"),
        ("TP_3V3",      "VDD_3V3",         48.0, 27.0, True,  "Main 3.318V buck rail TP"),
        ("TP_GND_3V3",  "GND",             50.4, 27.0, True,  "Scope GND adjacent to TP_3V3 (2.4mm c2c / 1.4mm e2e >= 1.25mm — R1-L11)"),
        # --- Critical Gate G0 & Power Rail TPs ---
        ("TP_EPD_1V8",  "EPD_VDD_1V8_INT", 25.0, 37.8, False, "CRITICAL Gate G0: isolated J_EPD.18 1.8V LDO TP"),
        ("TP_1V25",     "VDD_1V25_TT",     45.0, 14.0, False, "TTIHP27a 1.250V core VPWR TP"),
        ("TP_VBUS",     "VBUS_5V",         44.8, 38.2, False, "VBUS 5V post-fuse TP"),
        ("TP_VBAT",     "VBAT_1S",         56.0, 39.2, False, "VBAT 4.35V HV-LiPo post-RPP TP"),
        ("TP_VSYS",     "VSYS",            51.8, 28.0, False, "BQ25185 PowerPath VSYS TP"),
        ("TP_3V3_PER",  "VDD_3V3_PERIPH",  39.4, 38.2, False, "Switched EPD/Touch 3.3V rail TP"),
        ("TP_3V3_WF",   "VDD_3V3_WIFI",    18.2,  9.2, False, "Switched ESP32-C5 3.3V rail TP"),
        ("TP_FL_AN",    "FL_COOL_A",        6.4, 41.2, False, "Cool TPS61165 constant-current frontlight anode TP"),
        ("TP_FL_WARM",  "FL_WARM_A",       19.4, 39.6, False, "Warm TPS61165 constant-current frontlight anode TP"),
        ("TP_EPD_VGH",  "EPD_VGH",         27.4, 37.8, False, "EPD +20V VGH TP"),
        ("TP_EPD_VGL",  "EPD_VGL",         29.8, 37.8, False, "EPD -20V VGL TP"),
        # --- Bring-Up & Cold-Boot Signal TPs ---
        ("TP_TT_ENA",   "TT_CTRL_ENA",     25.0,  9.2, False, "S4-VULN-1 latched TT_CTRL_ENA TP"),
        ("TP_TT_RST",   "TT_RST_N",        27.4,  9.2, False, "S4-VULN-1 latched TT_RST_N TP"),
        ("TP_TT_SINC",  "TT_SEL_INC",      29.8,  9.2, False, "TTIHP27a tile-mux SEL_INC TP"),
        ("TP_I2C_SCL",  "I2C0_SCL",        34.6, 11.4, False, "Shared 400kHz I2C0_SCL TP"),
        ("TP_I2C_SDA",  "I2C0_SDA",        36.8,  8.8, False, "Shared 400kHz I2C0_SDA TP"),
        ("TP_PERIPH_EN","PERIPH_PWR_EN",   42.2, 34.4, False, "PCAL6416AHF P0_0 PERIPH_PWR_EN rail enable TP"),
        ("TP_WIFI_SW_ON","WIFI_SW_ON",     22.6,  5.8, False, "U_WIFI_SW.3 ON (WIFI_SW_ON) default-ON / SW_PROG force-ON rail enable TP (R2K8-H2)"),
        ("TP_WAKE",     "TT_WAKE_INT_N",   21.2, 24.4, False, "Wired-OR TT_WAKE_INT_N wake TP"),
    ]
    for tref, tnet, tx, ty, tanch, tnote in tp_specs:
        add(CompDef(
            ref=tref, value=tnet, footprint="TestPoint_D1.0mm",
            mpn="TP-1MM-NOPASTE", lcsc="", x=tx, y=ty, layer="B.Cu",
            height_mm=0.05, body_w=1.0, body_h=1.0, category="tp",
            subsystem="Debug & Mech", paste_exempt=True, notes=tnote,
            pins=[PinDef("1", "TP", tnet, "passive")],
        ), is_anchored=tanch)
