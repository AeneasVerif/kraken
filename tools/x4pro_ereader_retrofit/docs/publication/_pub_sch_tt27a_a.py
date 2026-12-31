from _pub_sch_core import *
from _pub_sch_bao1x import TT27A_SHEET_TITLES, draw_arch_block, draw_arrow

TT27A_SHEET_MAP = {
    # Sheet 2: TTIHP27a ASIC + QSPI Flash/PSRAM + U_TTLATCH + U_CS_DEMUX + Rev K K2 Y_TT Clock-Gate
    **{r: 2 for r in [
        "U_TT", "Y_TT", "U_FLASH", "U_TTLATCH", "U_CS_DEMUX", "U_YTT_BUF", "U_YTT_FF", "D_YTT_CLR",
        "Q_I2C_TT", "Q_SEL_RST", "U_PSRAM", "RN_QSPI_PU",
        "R_TT_CLK", "R_TT_CLK_PD", "R_YTT_BYP", "R_SLP_PD", "R_SLP_FILT", "C_SLP_FILT",
        "R_YTT_CLR_PU", "C_YTT_BUF", "C_YTT_FF", "C_YTT_1", "C_YTT_2",
        "R_QSPI_SD0", "R_QSPI_SD1", "R_QSPI_SCK", "R_QSPI_SD2", "R_QSPI_SD3",
        "R_FAULT_PD", "R_BIO9_PD", "R_SYS_RST_PU", "C_SYS_RST",
        "R_LATCH_ENA_PD", "R_LATCH_RST_PD", "R_LATCH_CLK_PD",
        "R_TT_SELRST_PU", "R_C5_SRST_PD", "R_TT_SINC_ISO", "R_TT_SINC_PD",
        "R_TT_SCL_PD", "R_TT_SDA_PD", "R_CS2_PU",
        "C_TT_1V25_N", "C_TT_1V25_S", "C_TT_VAA_N", "C_TT_VAA_S",
        "C_TT_1V25_1", "C_TT_1V25_2", "C_TT_1V25_3",
        "C_TT_3V3_1", "C_TT_3V3_2", "C_TT_3V3_3",
        "C_FLASH", "C_PSRAM", "C_CSDEMUX", "C_LATCH",
    ]},
    # Sheet 3: Power Tree + 4x TPS22919 Switches (incl. Round-8b default-ON Wi-Fi SW & Q_PROG_WEN)
    **{r: 3 for r in [
        "J_BAT", "F_VBUS", "D_TVS_VBUS", "F_BAT", "Q_BAT_RPP", "D_TVS_BAT",
        "U_CHG", "U_BUCK3V3", "L_B33", "U_LDO1V25", "U_PERIPH_SW",
        "Q_PWR_DUAL", "Q_MUX_EN_INV",
        "R_VBUS_1", "R_VBUS_2", "R_VBUS_PU", "R_ILIM_VSET", "R_ISET", "R_CHG_PU1", "R_CHG_PU2",
        "C_CHG_IN", "C_VBUS_HF", "C_VSYS", "C_VBAT",
        "R_B33_TOP", "R_B33_BOT", "C_B33_FF", "R_BUCK_EN", "C_BUCK_EN",
        "C_B33_IN", "C_B33_OUT1", "C_B33_OUT2",
        "R_LDO_TOP", "R_LDO_BOT", "C_LDO_FF", "C_LDO_IN", "C_LDO_OUT",
        "R_PERIPH_EN_PD",
        "U_SD_SW", "R_SD_EN_PD", "U_TOUCH_SW", "R_TOUCH_EN_PD",
        "U_WIFI_SW", "R_WIFI_DEF_PU", "R_PCAL_WEN_SER", "Q_PROG_WEN",
    ]},
    # Sheet 4: ESP32-C5 + Y_C5 + U_FOUT_BUF + U_WIFI_LVL + RF Pi-Match + ANT1
    **{r: 4 for r in [
        "ANT1", "U_WIFI", "Y_C5", "L_C5_XTAL", "U_FOUT_BUF", "U_WIFI_LVL", "FB_WIFI_RF",
        "R_LVL_URX_SER", "R_FOUT_OE", "C_FOUT_BUF",
        "C_YC5_1", "C_YC5_2", "R_C5_BOOT", "R_C5_WAKE_B_PU",
        "R_C5_URX_P", "R_C5_UTX_P", "R_C5_TX_DAMP",
        "C_WIFILVL_A", "C_WIFILVL_B", "R_WIFI_PU", "C_WIFI_PU",
        "C_WIFI_BLK", "C_WIFI_1", "C_WIFI_2", "C_WIFI_3",
        "C_WIFI_RF1", "C_WIFI_RF2", "C_WIFI_RF3",
        "C_RF2G_SH1", "L_RF2G_S", "C_RF2G_SH2", "C_RF5G_SH1", "L_RF5G_S", "C_RF5G_SH2",
    ]},
    # Sheet 5: EPD Bus Mux + J_EPD + +/-20V Boost/Charge Pump + Frontlight + U_FL_MUX
    **{r: 5 for r in [
        "U_EPD_ISO", "U_EPD_BUF", "R_EPD_RD", "C_EPD_ISO", "C_EPDBUF", "R_EPDISO_EN_PU",
        "J_EPD", "L_EPD", "Q_EPD", "D_EPD3", "D_EPD2", "D_EPD1", "Q_EPD_RST",
        "R_GDR", "R_ESE_SSD", "R_EPD_RST_PU", "R_EPD_CS_PU",
        "C_EPD_CFLY", "C_EPD_VGH", "C_EPD_VGL", "C_EPD_VSH1", "C_EPD_VSH2", "C_EPD_VSL",
        "C_EPD_VIN", "C_EPD_VCOM", "C_EPD_VCI", "C_EPD_VDD1V8",
        "J_FL", "U_FL_COOL", "L_FL_COOL", "D_FL_COOL", "C_FL_IN_C", "C_FL_OUT_C", "C_FL_COMP_C",
        "U_FL_WARM", "L_FL_WARM", "D_FL_WARM", "C_FL_IN_W", "C_FL_OUT_W", "C_FL_COMP_W",
        "Q_FL_PWR", "U_FL_MUX", "R_FL_SET_C", "R_FL_SET_W", "R_FL_PWR_PU",
        "R_FL_EN_PD", "R_FLC_PD", "R_FLW_PD", "C_FL_MUX", "R_FLMUX_PD",
    ]},
    # Sheet 6: Touch + microSD + U_SD_MUX + USB-C Pogo
    **{r: 6 for r in [
        "J_TOUCH", "Q_I2C_TCH", "U_ESD_TOUCH",
        "R_TOUCH_RPD", "R_TOUCH_IPD", "R_TCH_SCL_PU", "R_TCH_SDA_PU", "C_TOUCH_1",
        "J_SD", "U_SD_MUX", "U_ESD_SD", "R_SDMUX_EN_PU",
        "R_SD_CS_PU", "R_SD_MOSI_P", "R_SD_MISO_P", "R_SD_DAT1_PU", "R_SD_DAT2_PU",
        "R_SDMUX_PD", "C_SD_1", "C_SD_2", "C_SD_MUX",
        "J_POGO_FPC", "U_ESD_USB", "R_CC1", "R_CC2", "R_USB_DN", "R_USB_DP",
    ]},
    # Sheet 7: Always-On I2C Sensors (PCAL6416A + RX8130CE + CW2017)
    **{r: 7 for r in [
        "U_RTC", "U_GAUGE", "U_IOEXP",
        "C_RTC_VOUT", "C_RTC_DEC", "R_RTC_IRQ",
        "R_CW_VDD", "C_CW_VDD", "R_CW_CELL", "C_CW_CELL", "R_CW_TS", "R_CW_ALRT",
        "R_I2C_SCL", "R_I2C_SDA", "C_IOEXP_DEC", "C_IOEXP_1",
    ]},
    # Sheet 8: User Buttons, Wake/Reset OR-ing, Dual Debug Headers, Test Points, Mechanical
    **{r: 8 for r in [
        "SW_PWR", "SW_DN_RIGHT", "SW_RST", "SW_UP_LEFT", "SW_PROG",
        "D_PROG_CC", "D_RST_OR1", "D_RST_OR2", "D_WAKE_VBUS", "D_ESD_PROG",
        "U_ESD_BTN", "R_SW_PROG_PU", "R_TTWAKE_PU", "R_SW_RST_P",
        "H1", "H2", "H3", "H4",
        "FID_F1", "FID_F2", "FID_F3", "FID_B1", "FID_B2", "FID_B3",
        "J_DBG", "J_C5_JTAG",
        "TP_EPD_VCOM", "TP_3V3", "TP_GND_3V3", "TP_EPD_1V8", "TP_1V25", "TP_VBUS",
        "TP_VBAT", "TP_VSYS", "TP_3V3_PER", "TP_3V3_WF", "TP_FL_AN", "TP_FL_WARM",
        "TP_EPD_VGH", "TP_EPD_VGL", "TP_TT_ENA", "TP_TT_RST", "TP_TT_SINC",
        "TP_I2C_SCL", "TP_I2C_SDA", "TP_PERIPH_EN", "TP_WIFI_SW_ON", "TP_WAKE",
    ]},
}


def render_tt27a_sheet1(ctx, pdf):
    fig, ax = new_sheet(ctx, 1, TT27A_SHEET_TITLES[0])

    # Top Zone: Hierarchical Power Tree & Signal Architecture
    draw_zone(ax, 0.62, 4.95, 15.76, 5.10, "SYSTEM ARCHITECTURE & POWER DISTRIBUTION TREE (TTINK-X4P REV K)", accent=C_NAVY)

    draw_arch_block(ax, 0.85, 8.35, 2.30, 1.32, "USB-C POGO & BATTERY", [
        "J_POGO_FPC: VBUS 5V, D+/D- -> C5",
        "F_VBUS 1.5A PTC + SMF7.5A TVS",
        "J_BAT: 1S HV-LiPo 4.35V 1100mAh",
        "F_BAT 1.5A + Q_BAT_RPP SI2301",
        "U_GAUGE CW2017BAAD (I2C 0x63)",
    ], fc="#FEF2F2", ec=C_WIRE_PWR, title_fc=C_WIRE_PWR)

    draw_arch_block(ax, 3.65, 8.35, 2.40, 1.32, "U_CHG: BQ25185DLHR (SH 3)", [
        "4.35V HV-LiPo Linear Charger",
        "Dynamic Power Path (VSYS 3.0-4.5V)",
        "I_CHG=500mA (1.0k), 1.1A ILIM (33k)",
        "Bat-Only Iq = 4.0 uA",
        "VBUS_DET_N -> D_WAKE_VBUS Wake",
    ], fc="#FEF2F2", ec=C_WIRE_PWR, title_fc=C_WIRE_PWR)

    draw_arch_block(ax, 6.55, 8.35, 2.55, 1.32, "3.3V BUCK + 1.25V LDO (SH 3)", [
        "U_BUCK3V3: TPS62825 (VSYS -> 3.3V)",
        "  0.47uH, 453k/100k, PSM Iq = 4 uA",
        "U_LDO1V25: TLV75801P (3.3V->1.250V)",
        "  127k/100k + 10pF FF, Iq ~30.5 uA",
        "Always-On ASIC Core & IO Rails",
    ], fc="#FEF2F2", ec=C_WIRE_PWR, title_fc=C_WIRE_PWR)

    draw_arch_block(ax, 9.60, 8.35, 3.10, 1.32, "4x TPS22919DCKR LOAD SWITCHES (SH 3)", [
        "U_PERIPH_SW (P0_0) -> VDD_3V3_PERIPH",
        "U_SD_SW (P0_1) -> VDD_3V3_SD (microSD)",
        "U_TOUCH_SW (P0_2) -> VDD_3V3_TOUCH",
        "U_WIFI_SW (P0_3): Round-8b Default-ON",
        "  100k PU + 10k Ser + Q_PROG_WEN Override",
    ], fc="#FFF7ED", ec="#C2410C", title_fc="#C2410C")

    draw_arch_block(ax, 13.15, 8.35, 3.00, 1.32, "HV BOOST & FRONTLIGHT (SH 5)", [
        "EPD +/-20V: L_EPD 47uH + AO3422",
        "U_EPD_ISO (TS3A5018) + U_EPD_BUF",
        "Dual TPS61165DRVR + U_FL_MUX",
        "Q_FL_PWR SI2301 High-Side Gate",
        "Dual-Master PWM (TT DAC or C5 PWM)",
    ], fc="#FFFBEB", ec="#B45309", title_fc="#B45309")

    draw_arrow(ax, 3.15, 9.02, 3.65, 9.02, C_WIRE_PWR, "VBUS/VBAT", (0, 0.12))
    draw_arrow(ax, 6.05, 9.02, 6.55, 9.02, C_WIRE_PWR, "VSYS", (0, 0.12))
    draw_arrow(ax, 9.10, 9.02, 9.60, 9.02, C_WIRE_PWR, "3.3V", (0, 0.12))
    draw_arrow(ax, 6.05, 8.55, 13.15, 8.55, C_WIRE_PWR, "", (0, 0), lw=0.8)

    # Bottom row inside architecture zone
    draw_arch_block(ax, 0.85, 5.20, 3.35, 2.45, "U_TT: TTIHP27a 4x2 QFN-64 (SH 2)", [
        "Custom RV32E/TinyTapeout ASIC (1.25V Core)",
        "QSPI (22R): W25Q128 16MB + APS6404L 8MB",
        "U_CS_DEMUX (74LVC1G19): EPD vs microSD",
        "U_TTLATCH (SN74LVC74A): ENA & RST_N",
        "Rev K K2 Deadlock-Free Y_TT Clock-Gate:",
        "  U_YTT_BUF (AUP1G17) + U_YTT_FF (1G74)",
        "  D_YTT_CLR (BAT54AW) + R_YTT_BYP [DNP]",
        "Clock-Stopped Sleep Leakage: 3.5 uA!",
    ], fc="#FFFDF5", ec=C_NAVY, title_fc=C_NAVY)

    draw_arch_block(ax, 4.95, 5.20, 2.65, 2.45, "Ioff BRIDGE & I2C AON (SH 4, 7)", [
        "U_WIFI_LVL (SN74AXC4T774RSVR):",
        "  1Mbps UART TX/RX + RTS# + WAKE#",
        "  R_LVL_URX_SER 470R + R_C5_TX_DAMP",
        "U_IOEXP (PCAL6416AHF, 0x20, 25p):",
        "  Power Rails, Buttons, IRQ -> WAKE#",
        "U_RTC (Epson RX8130CE B6, 0x32):",
        "  Pin 9 VOUT -> 1.0uF ONLY, 32k FOUT",
    ], fc="#EFF6FF", ec="#1D4ED8", title_fc="#1D4ED8")

    draw_arch_block(ax, 8.35, 5.20, 3.35, 2.45, "U_WIFI: ESP32-C5HF4-V1.2 (SH 4)", [
        "Dual-Band Wi-Fi 6 (2.4 & 5 GHz) + BLE 5",
        "USB-C Native JTAG/Download (J_POGO_FPC)",
        "Y_C5: 48 MHz + L_C5_XTAL (24nH)",
        "U_FOUT_BUF (74LVC1G125 on WIFI 3V3):",
        "  Buffers RX8130CE 32.768 kHz -> C5",
        "RF 50R CPWG C-L-C Pi-Match -> ANT1",
        "Dual-Master microSD & Frontlight Mux",
    ], fc="#F5F3FF", ec="#6D28D9", title_fc="#6D28D9")

    draw_arch_block(ax, 12.45, 5.20, 3.70, 2.45, "PERIPHERALS, MUXES & DEBUG (SH 5-8)", [
        "J_EPD (24p) + U_EPD_ISO + U_EPD_BUF",
        "J_FL (6p) + Dual TPS61165 + U_FL_MUX",
        "J_TOUCH (6p GT911) + Q_I2C_TCH 0V Iso",
        "J_SD + U_SD_MUX (TT or C5 Master)",
        "5x Buttons + Schottky Wake/Reset OR-ing",
        "J_DBG (TT 6p UART) + J_C5_JTAG (C5 6p)",
        "22x Test Points, 4x M1.4 PTH, 6x Fiducials",
    ], fc="#F0FDF4", ec="#15803D", title_fc="#15803D")

    draw_arrow(ax, 4.20, 6.45, 4.95, 6.45, C_WIRE_BUS, "UART/I2C", (0, 0.14), bi=True)
    draw_arrow(ax, 7.60, 6.45, 8.35, 6.45, C_WIRE_BUS, "Ioff+32k", (0, 0.14), bi=True)
    draw_arrow(ax, 11.70, 6.45, 12.45, 6.45, C_WIRE_SIG, "SD/FL/DBG", (0, 0.14), bi=True)
    draw_wire(ax, [(2.50, 5.20), (2.50, 5.04), (14.30, 5.04), (14.30, 5.20)], color=C_WIRE_SIG, lw=1.0)
    draw_net_label(ax, 8.40, 5.05, "QSPI Shared Bus (Flash/PSRAM/EPD/SD) · 400kHz I2C0 · TT_WAKE_INT_N", color=C_WIRE_SIG, va="bottom", fs=4.9, bold=True)

    # Bottom-Left: Deep Sleep Budget Table (live from thermal_power_budget.json)
    sb = ctx.tpb.get("sleep_current_budget_ua", {})
    om = ctx.tpb.get("system_operating_modes", {})
    k2 = om.get("deep_sleep_k2_ytt_gated", {})
    draw_zone(ax, 0.62, 0.62, 5.70, 4.15, "REV K K2 DEEP SLEEP CURRENT BUDGET (1100 mAh)", accent=C_WIRE_PWR)
    sleep_rows = [
        ["U_PSRAM APS6404L (Always-On 3.3V)", f"{sb.get('U_PSRAM_APS6404L_always_on_VDD_3V3', 100.0):.2f} µA"],
        ["U_LDO1V25 TLV75801P + 127k/100k Div", f"{sb.get('U_LDO1V25_TLV75801_typ_plus_div', 30.5):.2f} µA"],
        ["U_BUCK3V3 TPS62825 PSM + FB Divider", f"{sb.get('U_BUCK3V3_TPS62825_PSM_iq', 4.0) + sb.get('R_B33_FB_divider_453k_100k_uA', 6.0):.2f} µA"],
        ["U_CHG BQ25185DLHR (Bat-Only)", f"{sb.get('U_CHG_BQ25185_bat_only', 4.0):.2f} µA"],
        ["U_TT Clock-Stopped Core & IO Leakage", f"{sb.get('U_TT_clock_stopped_core_and_io_leakage', 3.5):.2f} µA"],
        ["Y_TT SG-210STF (ST#=LOW Shutdown)", f"{sb.get('Y_TT_SG210STF_48MHz_STn_LOW_shutdown', 2.5):.2f} µA"],
        ["3x TS3A5018 Muxes + Logic + AUP1G17/1G74", f"{sb.get('U_MUX_3x_TS3A5018RSVR', 4.2) + sb.get('U_YTT_FF_1G74_plus_U_YTT_BUF_AUP1G17', 1.0) + sb.get('U_TTLATCH_SN74LVC74A_plus_1G19_logic', 1.5):.2f} µA"],
        ["RX8130CE RTC + PCAL6416A + CW2017", f"{sb.get('U_RTC_RX8130CE_32kHz_timekeeping_FOUT_off', 1.5) + sb.get('U_IOEXP_PCAL6416AHF_latched_standby', 1.0) + sb.get('U_GAUGE_CW2017BAAD_sleep', 0.6):.2f} µA"],
        ["SN74AXC4T774 Ioff + W25Q128 DPD + SW/FL", f"{sb.get('U_WIFI_LVL_SN74AXC4T774_Vccb_0V_Ioff', 1.0) + sb.get('U_FLASH_W25Q128_DPD', 1.0) + sb.get('U_SW_4x_TPS22919DCKR_off_leakage', 0.4) + sb.get('U_FL_dual_TPS61165_highside_gated_Q_FL_PWR', 0.01):.2f} µA"],
        ["TVS/Schottky + Buck PSM Loss", f"{sb.get('D_TVS_BAT_PESD5V0S1BA_plus_Schottky_rev', 0.89) + sb.get('TPS62825_PSM_conversion_overhead_3v8_to_3v32', 6.20):.2f} µA"],
        ["R_WIFI_DEF_PU (100k held low)", f"{sb.get('R_WIFI_DEF_PU_100k_held_low_uA', 33.18):.2f} µA"],
        ["R_SLP_PD (453k held high)", f"{sb.get('R_SLP_PD_held_high_uA', 7.32):.2f} µA"],
        [f"TOTAL K2 DEEP SLEEP ({k2.get('est_runtime_days_1100mah', 217.9):.1f} Days!)", f"{sb.get('total_deep_sleep_k2_ytt_gated_ua', k2.get('vbat_ua', 210.30)):.2f} µA"],
        ["Wi-Fi 6 iTWT Push Standby (62.8 Days)", f"{om.get('wifi6_itwt_push_standby_32khz', {}).get('vbat_ua', 730.3):.1f} µA"],
    ]
    draw_table(ax, 0.78, 4.46, [4.05, 1.32], ["Subsystem / Contributor", "VBAT Draw"], sleep_rows, row_h=0.245, hdr_h=0.24, fs=4.8, col_aligns=["left", "right"])

    # Bottom-Middle: 9-Sheet Index Table
    draw_zone(ax, 6.50, 0.62, 5.05, 4.15, "SCHEMATIC SHEET INDEX (9 SHEETS)", accent=C_NAVY)
    idx_rows = []
    for i, st in enumerate(TT27A_SHEET_TITLES, 1):
        cnt = sum(1 for s in ctx.sheet_map.values() if s == i)
        idx_rows.append([f"SH {i}", st, str(cnt) if cnt > 0 else "Ref"])
    draw_table(ax, 6.62, 4.46, [0.46, 3.88, 0.46], ["Sheet", "Drawing Title", "Parts"], idx_rows, row_h=0.33, hdr_h=0.26, fs=4.0, col_aligns=["center", "left", "center"])

    # Bottom-Right above Title Block: Board & Operating Modes Summary
    bmeta = ctx.netlist["board"]
    draw_note_box(
        ax, 11.72, 1.85, 4.66, 2.92,
        "PCB STACKUP & SYSTEM OPERATING MODES",
        [
            f"Board: {bmeta.get('width_mm')} x {bmeta.get('height_mm')} mm · {bmeta.get('stackup_code')} ({bmeta.get('stackup_nominal_mm')} mm)",
            f"Components: {len(ctx.phys_comps)} Physical Parts · {sum(len(c['pins']) for c in ctx.phys_comps.values())} Pins · {len(ctx.netlist['nets'])} Nets",
            f"K2 Deep Sleep (Y_TT Gated): {k2.get('vbat_ua', 210.3):.1f} uA ({k2.get('est_runtime_days_1100mah', 217.9):.1f} days)",
            f"Wi-Fi 6 iTWT Standby (32kHz FOUT): {om.get('wifi6_itwt_push_standby_32khz',{}).get('vbat_ua',730.3):.1f} uA (62.8 days)",
            f"Day-1 Bringup (R_YTT_BYP 48MHz): {om.get('day1_bringup_r_ytt_byp_48mhz',{}).get('vbat_ma',1.95):.2f} mA (23.5 days)",
            f"Active Reading (TT Only): {om.get('active_reading_tt_only',{}).get('vbat_ma',23.1):.1f} mA (47.6 hrs)",
            f"Active Reading + 50% Frontlight: {om.get('active_reading_with_frontlight_50pct',{}).get('vbat_ma',76.6):.1f} mA (14.4 hrs)",
            f"Wi-Fi Sync Active (C5 TX): {om.get('wifi_sync_c5_active',{}).get('vbat_ma',356.6):.1f} mA (3.08 hrs)",
            "ANT1 Keepout: 3.06 mm Plane Clearance · 50Ω CPWG Verified",
        ],
        style="info",
    )

    pdf.savefig(fig)
    plt.close(fig)


def render_tt27a_sheet2(ctx, pdf):
    fig, ax = new_sheet(ctx, 2, TT27A_SHEET_TITLES[1])
    utt = ctx.comp("U_TT")
    up = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in utt["pins"]}

    # ZONE A (Left): U_TT Unit A (Control, Power, Clocks, QSPI & Analog NC — 49 pins)
    draw_zone(ax, 0.62, 2.30, 5.10, 7.72, "U_TTA: TTIHP27a ASIC CORE, POWER, QSPI & ANALOG NC", accent=C_NAVY)
    utta_left = [
        "1", "2", "3", "4", "5", "6", "7", "8", None,
        "49", "50", None,
        "30", "64", "17", "32", "52", "23", "58", None,
        "18", "24", "29", "31", "51", "57", "63", "65",
    ]
    utta_right = [
        "33", "34", "35", "36", "37", "38", "39", "40", None,
        "19", "20", "21", "22", "25", "26", "27", "28",
        "53", "54", "55", "56", "59", "60", "61", "62",
    ]
    c_tta = draw_ic(
        ctx, ax, 2.15, 2.50, 1.90, 7.02, "U_TT", "TTIHP27a_TV0Bio", "QFN-64+EP (49/65p)",
        left_pins=[up[k] if k else None for k in utta_left],
        right_pins=[up[k] if k else None for k in utta_right],
        unit_tag="A", pin_fs=4.2, num_fs=3.9,
    )
    for k in utta_left:
        if k is None:
            continue
        if k in ("3", "2"):
            # Wire pin 3 CTRL_SEL_RST_N & pin 2 CTRL_SEL_INC via clean flags (R_TT_SELRST_PU/Q_SEL_RST right nearby)
            terminate_pin(ctx, ax, c_tta[k][0], c_tta[k][1], up[k][2], 2, side="LEFT", stub=0.08, fs=4.0)
        else:
            terminate_pin(ctx, ax, c_tta[k][0], c_tta[k][1], up[k][2], 2, side="LEFT", stub=0.08, fs=4.0)

    # Right pins of U_TTA: QSPI series 22R resistors on 34..38, R_CS2_PU on 40, Analog 19..62 NC!
    qspi_res = {"34": ("R_QSPI_SD0", "TT_QSPI_SD0"), "35": ("R_QSPI_SD1", "TT_QSPI_SD1"),
                "36": ("R_QSPI_SCK", "TT_QSPI_SCK"), "37": ("R_QSPI_SD2", "TT_QSPI_SD2"),
                "38": ("R_QSPI_SD3", "TT_QSPI_SD3")}
    for k in utta_right:
        if k is None:
            continue
        if k in qspi_res:
            rref, outnet = qspi_res[k]
            pk = c_tta[k]
            r1, r2 = draw_resistor(ctx, ax, pk[0] + 0.36, pk[1], rref, orient="H", length=0.34, label_pos="TOP_ONLY", fs=3.8)
            draw_wire(ax, [pk, r1], color=C_WIRE_BUS, lw=0.8)
            draw_flag(ax, r2[0], r2[1], outnet, dest_sheets=ctx.dest_sheets(outnet, 2), side="RIGHT", stub=0.06, fs=3.9)
        elif k == "40":
            pk = c_tta[k]
            draw_wire(ax, [pk, (pk[0] + 0.32, pk[1])], color=C_WIRE_SIG, lw=0.8)
            draw_pull_res(ctx, ax, pk[0] + 0.32, pk[1], "R_CS2_PU", "VDD_3V3", direction="DOWN", fs=3.8)
            draw_flag(ax, pk[0] + 0.32, pk[1], "TT_RAW_CS2_N", dest_sheets=[], side="RIGHT", stub=0.10, fs=3.9)
        else:
            terminate_pin(ctx, ax, c_tta[k][0], c_tta[k][1], up[k][2], 2, side="RIGHT", stub=0.08, fs=4.0)

    # ZONE B (Top-Center): U_TT Unit B (uo[0..7] & ui[0..7], 16 pins) + Q_I2C_TT + Q_SEL_RST
    draw_zone(ax, 5.88, 6.20, 4.95, 3.82, "U_TTB: DIGITAL I/O (uo0-7, ui0-7) & OPEN-DRAIN I2C", accent=C_NAVY)
    uttb_left = ["41", "42", "43", "44", "45", "46", "47", "48"]
    uttb_right = ["9", "10", "11", "12", "13", "14", "15", "16"]
    c_ttb = draw_ic(
        ctx, ax, 7.45, 7.35, 1.55, 2.30, "U_TT", "TTIHP27a IO", "ui/uo (16/65p)",
        left_pins=[up[k] for k in uttb_left],
        right_pins=[up[k] for k in uttb_right],
        unit_tag="B", pin_fs=4.4, num_fs=4.1,
    )
    for k in uttb_left:
        terminate_pin(ctx, ax, c_ttb[k][0], c_ttb[k][1], up[k][2], 2, side="LEFT", stub=0.08, fs=4.0)
    for k in uttb_right:
        terminate_pin(ctx, ax, c_ttb[k][0], c_ttb[k][1], up[k][2], 2, side="RIGHT", stub=0.08, fs=4.0)

    # Below U_TTB inside Zone B: Q_I2C_TT + neat 4-resistor pull-down strip (incl. R_FAULT_PD!)
    draw_dual_fet(ctx, ax, 6.50, 6.32, "Q_I2C_TT", 2, w=1.12, h=0.76)
    for i, (rref, netn) in enumerate([
        ("R_TT_SCL_PD", "TT_SCL_D"),
        ("R_TT_SDA_PD", "TT_SDA_D"),
        ("R_BIO9_PD", "SPI_DEV"),
        ("R_FAULT_PD", "SYS_FLT"),
    ]):
        rx = 8.42 + i * 0.62
        p1, p2 = draw_resistor(ctx, ax, rx, 6.68, rref, orient="V", length=0.25, label_pos="RIGHT", fs=3.5)
        draw_net_label(ax, p1[0], p1[1] + 0.02, netn, color=C_WIRE_SIG, va="bottom", fs=3.4)
        draw_gnd(ax, p2[0], p2[1], stub=0.04)

    # ZONE C (Middle-Center): QSPI Flash (W25Q128) <-> Shared QSPI Bus <-> PSRAM (APS6404L), RN_QSPI_PU, U_CS_DEMUX & U_TTLATCH
    draw_zone(ax, 5.88, 2.30, 4.95, 3.76, "QSPI MEMORY (W25Q128 + APS6404L), CS DEMUX & LATCH", accent="#1D4ED8")

    # U_FLASH on LEFT (signals on RIGHT) facing U_PSRAM on RIGHT (signals on LEFT) — ZERO overlap & shared QSPI bus!
    ufl = ctx.comp("U_FLASH")
    flp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ufl["pins"]}
    c_fl = draw_ic(
        ctx, ax, 6.45, 4.48, 1.15, 1.28, "U_FLASH", "W25Q128", "16MB QSPI",
        left_pins=[flp["8"], flp["1"], flp["4"], flp["9"]],
        right_pins=[flp["6"], flp["5"], flp["2"], flp["3"], flp["7"]],
        pin_fs=4.0, num_fs=3.8,
    )
    draw_pwr(ax, c_fl["8"][0], c_fl["8"][1], "3V3", stub=0.08, direction="LEFT", fs=3.9)
    terminate_pin(ctx, ax, c_fl["1"][0], c_fl["1"][1], flp["1"][2], 2, side="LEFT", stub=0.05, fs=3.6)
    draw_gnd(ax, c_fl["4"][0], c_fl["4"][1], stub=0.07, direction="LEFT")
    draw_gnd(ax, c_fl["9"][0], c_fl["9"][1], stub=0.07, direction="LEFT")

    ups = ctx.comp("U_PSRAM")
    psp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ups["pins"]}
    c_ps = draw_ic(
        ctx, ax, 9.15, 4.48, 1.15, 1.28, "U_PSRAM", "APS6404L", "8MB QSPI",
        left_pins=[psp["6"], psp["5"], psp["2"], psp["3"], psp["7"]],
        right_pins=[psp["8"], psp["1"], psp["4"], psp["9"]],
        pin_fs=4.0, num_fs=3.8,
    )
    draw_pwr(ax, c_ps["8"][0], c_ps["8"][1], "3V3", stub=0.08, direction="RIGHT", fs=3.9)
    terminate_pin(ctx, ax, c_ps["1"][0], c_ps["1"][1], psp["1"][2], 2, side="RIGHT", stub=0.05, fs=3.6)
    draw_gnd(ax, c_ps["4"][0], c_ps["4"][1], stub=0.07, direction="RIGHT")
    draw_gnd(ax, c_ps["9"][0], c_ps["9"][1], stub=0.07, direction="RIGHT")

    # Wire shared 5-wire QSPI bus straight across between U_FLASH & U_PSRAM!
    for pn, lbl in (("6", "QSPI_SCK"), ("5", "QSPI_SD0"), ("2", "QSPI_SD1"), ("3", "QSPI_SD2"), ("7", "QSPI_SD3")):
        pa, pb = c_fl[pn], c_ps[pn]
        draw_wire(ax, [pa, pb], color=C_WIRE_BUS, lw=0.9)
        draw_net_label(ax, (pa[0] + pb[0]) / 2, pa[1] + 0.02, lbl, color=C_WIRE_BUS, fs=3.7, bold=True)

    # Lower half of Zone C: RN_QSPI_PU (left), U_CS_DEMUX (middle-left), U_TTLATCH (far-right with crisp clearance!)
    rn = ctx.comp("RN_QSPI_PU")
    rnp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in rn["pins"]}
    c_rn = draw_ic(
        ctx, ax, 6.32, 2.52, 0.56, 1.10, "RN_QSPI_PU", "4x10k", "",
        left_pins=[rnp["1"], rnp["2"], rnp["3"], rnp["4"]],
        right_pins=[rnp["8"], rnp["7"], rnp["6"], rnp["5"]],
        fill="#F8FAFC", pin_fs=3.6, num_fs=3.5, tick=0.10,
    )
    for pn, sn in (("1", "CS0#"), ("2", "CS1#"), ("3", "SD2"), ("4", "SD3")):
        draw_net_label(ax, c_rn[pn][0] - 0.02, c_rn[pn][1], sn, color=C_WIRE_SIG, ha="right", va="center", fs=3.6)
    for pn in ("8", "7", "6", "5"):
        draw_pwr(ax, c_rn[pn][0], c_rn[pn][1], "3V3", stub=0.05, direction="RIGHT", fs=3.5)

    ucs = ctx.comp("U_CS_DEMUX")
    csp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ucs["pins"]}
    c_cs = draw_ic(
        ctx, ax, 7.62, 2.55, 0.72, 1.12, "U_CS_DEMUX", "74LVC1G19", "",
        left_pins=[csp["1"], csp["3"], csp["2"]],
        right_pins=[csp["5"], csp["6"], csp["4"]],
        pin_fs=3.8, num_fs=3.6, tick=0.10,
    )
    draw_net_label(ax, c_cs["1"][0] - 0.03, c_cs["1"][1], "DEV_SEL", color=C_WIRE_SIG, ha="right", va="center", fs=3.5)
    draw_net_label(ax, c_cs["3"][0] - 0.03, c_cs["3"][1], "RAW_CS2#", color=C_WIRE_SIG, ha="right", va="center", fs=3.5)
    draw_gnd(ax, c_cs["2"][0], c_cs["2"][1], stub=0.06, direction="LEFT")
    draw_pwr(ax, c_cs["5"][0], c_cs["5"][1], "3V3", stub=0.06, direction="RIGHT", fs=3.6)
    draw_net_label(ax, c_cs["6"][0] + 0.03, c_cs["6"][1], "EPD_CS#[5]", color=C_WIRE_SIG, ha="left", va="center", fs=3.5)
    draw_net_label(ax, c_cs["4"][0] + 0.03, c_cs["4"][1], "SD_CS#[6]", color=C_WIRE_SIG, ha="left", va="center", fs=3.5)

    ul = ctx.comp("U_TTLATCH")
    ulp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ul["pins"]}
    c_ul = draw_ic(
        ctx, ax, 9.52, 2.42, 0.92, 1.72, "U_TTLATCH", "74LVC74A", "ENA/RST#",
        left_pins=[ulp["2"], ulp["12"], ulp["3"], ulp["11"], ulp["1"], ulp["13"], ulp["7"], ulp["15"]],
        right_pins=[ulp["14"], ulp["4"], ulp["10"], ulp["5"], ulp["9"], ulp["6"], ulp["8"]],
        pin_fs=3.6, num_fs=3.4, tick=0.10,
    )
    l_short = {"2": "C5_ENA_D", "12": "C5_RST_D", "3": "LATCH_CLK", "11": "LATCH_CLK", "1": "SYS_RST#", "13": "SYS_RST#"}
    for pn in ("2", "12", "3", "11", "1", "13"):
        draw_net_label(ax, c_ul[pn][0] - 0.03, c_ul[pn][1], l_short[pn], color=C_WIRE_SIG, ha="right", va="center", fs=3.4)
    for pn in ("7", "15"):
        draw_gnd(ax, c_ul[pn][0], c_ul[pn][1], stub=0.05, direction="LEFT")
    for pn in ("14", "4", "10"):
        draw_pwr(ax, c_ul[pn][0], c_ul[pn][1], "3V3", stub=0.05, direction="RIGHT", fs=3.5)
    draw_net_label(ax, c_ul["5"][0] + 0.03, c_ul["5"][1], "TT_ENA[8]", color=C_WIRE_SIG, ha="left", va="center", fs=3.5)
    draw_net_label(ax, c_ul["9"][0] + 0.03, c_ul["9"][1], "TT_RST#[8]", color=C_WIRE_SIG, ha="left", va="center", fs=3.5)
    draw_nc(ax, c_ul["6"][0], c_ul["6"][1])
    draw_nc(ax, c_ul["8"][0], c_ul["8"][1])

    # ZONE D (Right): REV K K2 DEADLOCK-FREE Y_TT SLEEP CLOCK-GATE + SEL_RST/LATCH PDs
    draw_zone(ax, 11.00, 1.85, 5.38, 8.18, "REV K K2 DEADLOCK-FREE Y_TT SLEEP CLOCK-GATE (210 uA)", accent="#B45309")

    # Orthogonal chain: TT_SLEEP_STROBE -> R_SLP_PD (453k) + R_SLP_FILT (10k) + C_SLP_FILT (100pF)
    # -> U_YTT_BUF (SN74AUP1G17DBVR) -> U_YTT_FF (SN74LVC1G74DCUR) -> Y_TT (SG-210STF) -> R_TT_CLK (22R) + R_TT_CLK_PD -> TT_CLK_48M
    sy = 8.95
    draw_flag(ax, 11.95, sy, "TT_SLEEP_STROBE", dest_sheets=[], side="LEFT", stub=0.05, fs=4.1)
    draw_pull_res(ctx, ax, 12.10, sy, "R_SLP_PD", "GND", direction="DOWN", fs=3.9)
    rsf1, rsf2 = draw_resistor(ctx, ax, 12.55, sy, "R_SLP_FILT", orient="H", length=0.38, label_pos="TOP", fs=4.0)
    draw_wire(ax, [(11.95, sy), rsf1], color=C_WIRE_SIG, lw=0.85)
    rc_x = 12.92
    draw_wire(ax, [rsf2, (rc_x, sy)], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, rc_x, sy, C_WIRE_SIG)
    csf1, csf2 = draw_capacitor(ctx, ax, rc_x, sy - 0.36, "C_SLP_FILT", orient="V", length=0.28, label_pos="LEFT", fs=3.9)
    draw_wire(ax, [(rc_x, sy), csf1], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, csf2[0], csf2[1], stub=0.06)

    # U_YTT_BUF (SN74AUP1G17DBVR)
    ubuf = ctx.comp("U_YTT_BUF")
    bp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ubuf["pins"]}
    c_buf = draw_ic(
        ctx, ax, 13.30, 8.38, 1.10, 1.05, "U_YTT_BUF", "AUP1G17", "Schmitt",
        left_pins=[bp["2"], bp["1"], bp["3"]],
        right_pins=[bp["5"], bp["4"]],
        pin_fs=4.2, num_fs=4.0,
    )
    draw_wire(ax, [(rc_x, sy), (rc_x, c_buf["2"][1]), c_buf["2"]], color=C_WIRE_SIG, lw=0.85)
    draw_nc(ax, c_buf["1"][0], c_buf["1"][1])
    draw_gnd(ax, c_buf["3"][0], c_buf["3"][1], stub=0.08, direction="LEFT")
    draw_pwr(ax, c_buf["5"][0], c_buf["5"][1], "VDD_3V3", stub=0.10, direction="RIGHT", fs=4.3)

    # U_YTT_FF (SN74LVC1G74DCUR) shifted right so D_YTT_CLR + R_YTT_CLR_PU + R_YTT_BYP sit in wide-open space!
    uff = ctx.comp("U_YTT_FF")
    fp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uff["pins"]}
    c_ff = draw_ic(
        ctx, ax, 13.15, 6.45, 1.18, 1.40, "U_YTT_FF", "74LVC1G74", "K2 Latch",
        left_pins=[fp["1"], fp["2"], fp["6"], fp["7"]],
        right_pins=[fp["8"], fp["3"], fp["5"], fp["4"]],
        pin_fs=4.1, num_fs=3.8, tick=0.12,
    )
    draw_wire(ax, [c_buf["4"], (c_buf["4"][0] + 0.14, c_buf["4"][1]), (c_buf["4"][0] + 0.14, 8.05),
                   (c_ff["1"][0] - 0.12, 8.05), (c_ff["1"][0] - 0.12, c_ff["1"][1]), c_ff["1"]], color=C_WIRE_SIG, lw=0.9)
    draw_net_label(ax, 13.75, 8.08, "SLP_CLK_SCHMITT", color=C_WIRE_SIG, fs=3.8)
    draw_pwr(ax, c_ff["2"][0], c_ff["2"][1], "3V3", stub=0.08, direction="LEFT", fs=3.9)
    draw_pwr(ax, c_ff["7"][0], c_ff["7"][1], "3V3", stub=0.08, direction="LEFT", fs=3.9)
    draw_pwr(ax, c_ff["8"][0], c_ff["8"][1], "3V3", stub=0.08, direction="RIGHT", fs=3.9)
    draw_nc(ax, c_ff["5"][0], c_ff["5"][1])
    draw_gnd(ax, c_ff["4"][0], c_ff["4"][1], stub=0.07, direction="RIGHT")

    # D_YTT_CLR (BAT54AW) + R_YTT_CLR_PU (100k) + R_YTT_BYP (0R DNP) cleanly spaced!
    dytt = ctx.comp("D_YTT_CLR")
    dyp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in dytt["pins"]}
    c_dy = draw_ic(
        ctx, ax, 11.45, 6.45, 0.72, 0.90, "D_YTT_CLR", "BAT54AW", "",
        left_pins=[dyp["1"], dyp["2"]],
        right_pins=[dyp["3"]],
        pin_fs=3.9, num_fs=3.7, tick=0.10,
    )
    draw_net_label(ax, c_dy["1"][0] - 0.03, c_dy["1"][1], "SYS_RST#", color=C_WIRE_SIG, ha="right", va="center", fs=3.6)
    draw_net_label(ax, c_dy["2"][0] - 0.03, c_dy["2"][1], "WAKE_INT#", color=C_WIRE_SIG, ha="right", va="center", fs=3.6)
    clrx = 12.50
    clry = c_ff["6"][1]
    draw_wire(ax, [c_dy["3"], (clrx, c_dy["3"][1]), (clrx, clry), c_ff["6"]], color=C_WIRE_SIG, lw=0.9)
    draw_junc(ax, clrx, clry, C_WIRE_SIG)
    rpu1, rpu2 = draw_resistor(ctx, ax, clrx, clry + 0.34, "R_YTT_CLR_PU", orient="V", length=0.26, label_pos="LEFT", fs=3.6)
    draw_wire(ax, [(clrx, clry), rpu2], color=C_WIRE_SIG, lw=0.8)
    draw_pwr(ax, rpu1[0], rpu1[1], "3V3", stub=0.06, direction="UP", fs=3.7)
    rb1, rb2 = draw_resistor(ctx, ax, clrx, clry - 0.34, "R_YTT_BYP", orient="V", length=0.26, label_pos="LEFT", fs=3.6)
    draw_wire(ax, [(clrx, clry), rb1], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, rb2[0], rb2[1], stub=0.05)

    # Y_TT (SG-210STF) wired to U_YTT_FF Q# -> R_TT_CLK + R_TT_CLK_PD routed LEFT-UNDER Y_TT (well inside right border!)
    ytt = ctx.comp("Y_TT")
    ytp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ytt["pins"]}
    c_ytt = draw_ic(
        ctx, ax, 14.92, 6.55, 1.02, 1.12, "Y_TT", "SG-210STF", "48MHz",
        left_pins=[ytp["1"], ytp["2"]],
        right_pins=[ytp["4"], ytp["3"]],
        pin_fs=4.1, num_fs=3.8, tick=0.10,
    )
    draw_wire(ax, [c_ff["3"], (c_ff["3"][0] + 0.14, c_ff["3"][1]), (c_ff["3"][0] + 0.14, c_ytt["1"][1]), c_ytt["1"]], color=C_WIRE_SIG, lw=0.95)
    draw_net_label(ax, 14.62, c_ytt["1"][1] + 0.05, "TT_Y_OE", color=C_WIRE_SIG, fs=3.8, bold=True)
    draw_gnd(ax, c_ytt["2"][0], c_ytt["2"][1], stub=0.07, direction="LEFT")
    draw_pwr(ax, c_ytt["4"][0], c_ytt["4"][1], "3V3", stub=0.08, direction="RIGHT", fs=3.9)
    pout = c_ytt["3"]
    rc1, rc2 = draw_resistor(ctx, ax, 15.10, 5.92, "R_TT_CLK", orient="H", length=0.36, label_pos="TOP", fs=3.9)
    draw_wire(ax, [pout, (pout[0] + 0.14, pout[1]), (pout[0] + 0.14, 5.92), rc2], color=C_WIRE_SIG, lw=0.85)
    draw_wire(ax, [rc1, (rc1[0] - 0.15, rc1[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, rc1[0] - 0.15, rc1[1], C_WIRE_SIG)
    rpd1, rpd2 = draw_resistor(ctx, ax, rc1[0] - 0.15, rc1[1] - 0.30, "R_TT_CLK_PD", orient="V", length=0.24, label_pos="RIGHT", fs=3.7)
    draw_wire(ax, [(rc1[0] - 0.15, rc1[1]), rpd1], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, rpd2[0], rpd2[1], stub=0.05)
    draw_flag(ax, rc1[0] - 0.15, rc1[1], "TT_CLK_48M", dest_sheets=[], side="LEFT", stub=0.06, fs=3.9)

    # Lower half of Zone D: Q_SEL_RST + SYS_RST RC + Latch/Ctrl Pull-downs + Y_TT Decoupling
    qsr = draw_mosfet(ctx, ax, 11.75, 4.75, "Q_SEL_RST", kind="NMOS", orient="V", fs=4.1)
    draw_gnd(ax, qsr["S"][0], qsr["S"][1], stub=0.06)
    draw_wire(ax, [qsr["D"], (qsr["D"][0], qsr["D"][1] + 0.12)], color=C_WIRE_SIG, lw=0.8)
    draw_pull_res(ctx, ax, qsr["D"][0], qsr["D"][1] + 0.12, "R_TT_SELRST_PU", "VDD_3V3", direction="UP", fs=3.8)
    draw_net_label(ax, qsr["D"][0] + 0.06, qsr["D"][1] + 0.12, "TT_SEL_RST_N", color=C_WIRE_SIG, ha="left", fs=3.8)
    draw_wire(ax, [qsr["G"], (qsr["G"][0] - 0.18, qsr["G"][1])], color=C_WIRE_SIG, lw=0.8)
    draw_pull_res(ctx, ax, qsr["G"][0] - 0.18, qsr["G"][1], "R_C5_SRST_PD", "GND", direction="DOWN", fs=3.8)
    draw_flag(ax, qsr["G"][0] - 0.18, qsr["G"][1], "C5_TT_SEL_RST", dest_sheets=ctx.dest_sheets("C5_TT_SEL_RST", 2), side="LEFT", stub=0.05, fs=3.8)

    # R_TT_SINC_ISO (1k series) + R_TT_SINC_PD (100k)
    si1, si2 = draw_resistor(ctx, ax, 13.75, 5.05, "R_TT_SINC_ISO", orient="H", length=0.38, label_pos="TOP", fs=3.9)
    draw_flag(ax, si1[0], si1[1], "C5_TT_SEL_INC", dest_sheets=ctx.dest_sheets("C5_TT_SEL_INC", 2), side="LEFT", stub=0.06, fs=3.8)
    draw_pull_res(ctx, ax, si2[0] + 0.10, si2[1], "R_TT_SINC_PD", "GND", direction="DOWN", fs=3.8)
    draw_wire(ax, [si2, (si2[0] + 0.10, si2[1])], color=C_WIRE_SIG, lw=0.8)
    draw_flag(ax, si2[0] + 0.10, si2[1], "TT_SEL_INC", dest_sheets=ctx.dest_sheets("TT_SEL_INC", 2), side="RIGHT", stub=0.06, fs=3.8)

    # SYS_RST_N RC (R_SYS_RST_PU + C_SYS_RST) shifted up clear of K2 Decoupling bank!
    srx, sry = 11.70, 3.55
    draw_pull_res(ctx, ax, srx, sry, "R_SYS_RST_PU", "VDD_3V3", direction="UP", fs=3.8)
    cs1, cs2 = draw_capacitor(ctx, ax, srx + 0.45, sry - 0.28, "C_SYS_RST", orient="V", length=0.24, label_pos="RIGHT", fs=3.8)
    draw_wire(ax, [(srx, sry), (cs1[0], sry), cs1], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, cs2[0], cs2[1], stub=0.05)
    draw_net_label(ax, srx + 0.22, sry + 0.03, "SYS_RST_N", color=C_WIRE_SIG, fs=3.8, bold=True)

    for i, (rref, netn) in enumerate([
        ("R_LATCH_ENA_PD", "C5_SD_CLK_ENA_D"),
        ("R_LATCH_RST_PD", "C5_SD_MOSI_RST_D"),
        ("R_LATCH_CLK_PD", "C5_TT_LATCH_CLK"),
    ]):
        rx = 13.45 + i * 0.95
        p1, p2 = draw_resistor(ctx, ax, rx, 3.55, rref, orient="V", length=0.26, label_pos="RIGHT", fs=3.7)
        draw_net_label(ax, p1[0], p1[1] + 0.03, netn[:13], color=C_WIRE_SIG, va="bottom", fs=3.5)
        draw_gnd(ax, p2[0], p2[1], stub=0.05)

    # K2 Clock-Gate Decoupling Bank inside Zone D bottom
    draw_decoupling_bank(ctx, ax, 11.45, 2.28, "VDD_3V3", ["C_YTT_BUF", "C_YTT_FF", "C_YTT_1", "C_YTT_2"], spacing=1.08, title="K2 Clock-Gate & Y_TT Decoupling")

    # BOTTOM-LEFT ZONE (y=0.62..2.18): TTIHP27a 1.25V Core & 3.3V IO/Memory Decoupling Banks
    draw_zone(ax, 0.62, 0.62, 10.22, 1.56, "TTIHP27a 1.25V CORE, 3.3V IO/VAA & QSPI MEMORY DECOUPLING BANKS", accent=C_WIRE_PWR)
    draw_decoupling_bank(ctx, ax, 0.95, 1.24, "VDD_1V25_TT", ["C_TT_1V25_N", "C_TT_1V25_S", "C_TT_1V25_1", "C_TT_1V25_2", "C_TT_1V25_3"], spacing=0.86, title="1.25V Core")
    draw_decoupling_bank(ctx, ax, 5.45, 1.24, "VDD_3V3", ["C_TT_VAA_N", "C_TT_VAA_S", "C_TT_3V3_1", "C_TT_3V3_2", "C_TT_3V3_3", "C_FLASH", "C_PSRAM", "C_CSDEMUX", "C_LATCH"], spacing=0.58, title="3.3V IO/VAA/Flash/PSRAM/Logic")

    pdf.savefig(fig)
    plt.close(fig)


def render_tt27a_sheet3(ctx, pdf):
    fig, ax = new_sheet(ctx, 3, TT27A_SHEET_TITLES[2])

    # ZONE A (Top-Left): VBUS/VBAT Input Protection & BQ25185DLHR Charger
    draw_zone(ax, 0.62, 5.45, 7.60, 4.58, "POWER INPUT PROTECTION & BQ25185DLHR 4.35V HV-LiPo CHARGER", accent=C_WIRE_PWR)
    vbus_y = 9.15
    draw_flag(ax, 1.48, vbus_y, "VBUS_RAW", dest_sheets=ctx.dest_sheets("VBUS_RAW", 3), side="LEFT", stub=0.06, fs=4.6)
    fv1, fv2 = draw_fuse(ctx, ax, 1.85, vbus_y, "F_VBUS", length=0.46, fs=4.6)
    draw_wire(ax, [(1.48, vbus_y), fv1], color=C_WIRE_PWR, lw=1.05)
    draw_wire(ax, [fv2, (4.30, vbus_y)], color=C_WIRE_PWR, lw=1.05)
    draw_net_label(ax, 2.75, vbus_y + 0.08, "VBUS_5V", color=C_WIRE_PWR, fs=4.8, bold=True)
    for vx, comp_fn, ref, lp in (
        (2.45, "tvs", "D_TVS_VBUS", "LEFT"),
        (3.05, "cap", "C_CHG_IN", "RIGHT"),
        (3.65, "cap", "C_VBUS_HF", "RIGHT"),
    ):
        draw_junc(ax, vx, vbus_y, C_WIRE_PWR)
        if comp_fn == "tvs":
            da, dk = draw_diode(ctx, ax, vx, vbus_y - 0.42, ref, orient="U", kind="tvs", length=0.38, label_pos=lp, fs=4.3)
            draw_wire(ax, [(vx, vbus_y), dk], color=C_WIRE_PWR, lw=0.85)
            draw_gnd(ax, da[0], da[1], stub=0.07)
        else:
            c1, c2 = draw_capacitor(ctx, ax, vx, vbus_y - 0.42, ref, orient="V", length=0.34, label_pos=lp, fs=4.3)
            draw_wire(ax, [(vx, vbus_y), c1], color=C_WIRE_PWR, lw=0.85)
            draw_gnd(ax, c2[0], c2[1], stub=0.07)

    # J_BAT + F_BAT + Q_BAT_RPP + D_TVS_BAT + C_VBAT
    jbat = ctx.comp("J_BAT")
    jbp = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in jbat["pins"]}
    c_jbat = draw_ic(ctx, ax, 0.80, 6.20, 0.92, 1.30, "J_BAT", "BAT 3P", "1S HV-LiPo",
                     right_pins=[jbp["1"], jbp["2"], jbp["3"]], fill=C_CONN_FILL, pin_fs=4.7)
    draw_gnd(ax, c_jbat["3"][0], c_jbat["3"][1], stub=0.12, direction="RIGHT")
    fb_p1, fb_p2 = draw_fuse(ctx, ax, 2.15, c_jbat["1"][1], "F_BAT", length=0.42, fs=4.5)
    draw_wire(ax, [c_jbat["1"], fb_p1], color=C_WIRE_PWR, lw=1.05)
    qrpp = draw_mosfet(ctx, ax, 2.95, c_jbat["1"][1] - 0.05, "Q_BAT_RPP", kind="PMOS", orient="H_PMOS", fs=4.3)
    draw_wire(ax, [fb_p2, (fb_p2[0] + 0.08, fb_p2[1]), (fb_p2[0] + 0.08, c_jbat["1"][1] - 0.42), (qrpp["D"][0], c_jbat["1"][1] - 0.42), qrpp["D"]], color=C_WIRE_PWR, lw=0.95)
    draw_gnd(ax, qrpp["G"][0], qrpp["G"][1], stub=0.08)
    vb_y = 7.72
    draw_wire(ax, [qrpp["S"], (qrpp["S"][0] - 0.06, qrpp["S"][1]), (qrpp["S"][0] - 0.06, vb_y), (4.30, vb_y)], color=C_WIRE_PWR, lw=1.05)
    draw_net_label(ax, 3.45, vb_y + 0.06, "VBAT_1S", color=C_WIRE_PWR, fs=4.7, bold=True)
    dtb_a, dtb_k = draw_diode(ctx, ax, 3.45, 6.45, "D_TVS_BAT", orient="U", kind="tvs", length=0.34, label_pos="LEFT", fs=4.2)
    draw_wire(ax, [(3.45, vb_y), dtb_k], color=C_WIRE_PWR, lw=0.8)
    draw_junc(ax, 3.45, vb_y, C_WIRE_PWR)
    draw_gnd(ax, dtb_a[0], dtb_a[1], stub=0.06)
    cvb1, cvb2 = draw_capacitor(ctx, ax, 3.92, 6.45, "C_VBAT", orient="V", length=0.32, label_pos="RIGHT", fs=4.1)
    draw_wire(ax, [(3.92, vb_y), cvb1], color=C_WIRE_PWR, lw=0.8)
    draw_junc(ax, 3.92, vb_y, C_WIRE_PWR)
    draw_gnd(ax, cvb2[0], cvb2[1], stub=0.06)

    # U_CHG
    uchg = ctx.comp("U_CHG")
    ucp = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in uchg["pins"]}
    c_chg = draw_ic(
        ctx, ax, 4.46, 6.10, 1.55, 3.35, "U_CHG", "BQ25185DLHR", "4.35V Charger",
        left_pins=[ucp["10"], None, ucp["2"], ucp["6"], ucp["4"], ucp["5"]],
        right_pins=[ucp["1"], None, ucp["9"], ucp["3"], ucp["7"], ucp["8"], ucp["11"]],
        pin_fs=4.9, num_fs=4.5,
    )
    draw_wire(ax, [(4.30, vbus_y), c_chg["10"]], color=C_WIRE_PWR, lw=1.05)
    draw_wire(ax, [(4.30, vb_y), (4.30, c_chg["2"][1]), c_chg["2"]], color=C_WIRE_PWR, lw=1.05)
    draw_wire(ax, [c_jbat["2"], (2.00, c_jbat["2"][1]), (2.00, 5.72), (4.20, 5.72), (4.20, c_chg["6"][1]), c_chg["6"]], color=C_WIRE_SIG, lw=0.8)
    draw_net_label(ax, 3.10, 5.74, "BAT_NTC", color=C_WIRE_SIG, fs=4.4)
    draw_gnd(ax, c_chg["4"][0], c_chg["4"][1], stub=0.10, direction="LEFT")
    draw_gnd(ax, c_chg["5"][0], c_chg["5"][1], stub=0.10, direction="LEFT")
    sys_p = c_chg["1"]
    draw_wire(ax, [sys_p, (sys_p[0] + 1.35, sys_p[1])], color=C_WIRE_PWR, lw=1.15)
    draw_pwr(ax, sys_p[0] + 1.35, sys_p[1], "VSYS", stub=0.14, direction="RIGHT", fs=5.0)
    csys1, csys2 = draw_capacitor(ctx, ax, sys_p[0] + 1.05, sys_p[1] - 0.36, "C_VSYS", orient="V", length=0.30, label_pos="RIGHT", fs=4.2)
    draw_junc(ax, sys_p[0] + 1.05, sys_p[1], C_WIRE_PWR)
    draw_wire(ax, [(sys_p[0] + 1.05, sys_p[1]), csys1], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, csys2[0], csys2[1], stub=0.06)
    for pn, rpu, joff in (("9", "R_CHG_PU1", 0.34), ("3", "R_CHG_PU2", 0.92)):
        sp = c_chg[pn]
        jx = sp[0] + joff
        draw_wire(ax, [sp, (jx, sp[1])], color=C_WIRE_SIG, lw=0.85)
        draw_junc(ax, jx, sp[1], C_WIRE_SIG)
        rp1, rp2 = draw_resistor(ctx, ax, jx, sp[1] + 0.28, rpu, orient="V", length=0.28, label_pos="RIGHT", fs=4.0)
        draw_wire(ax, [(jx, sp[1]), rp2], color=C_WIRE_SIG, lw=0.8)
        draw_pwr(ax, rp1[0], rp1[1], "VDD_3V3", stub=0.08, direction="UP", fs=4.2)
        draw_flag(ax, jx, sp[1], ucp[pn][2], dest_sheets=ctx.dest_sheets(ucp[pn][2], 3), side="RIGHT", stub=0.10, fs=4.3)
    for pn, rset, offx in (("7", "R_ILIM_VSET", 0.38), ("8", "R_ISET", 1.15)):
        rp = c_chg[pn]
        rx = rp[0] + offx
        draw_wire(ax, [rp, (rx, rp[1])], color=C_WIRE_SIG, lw=0.8)
        p1, p2 = draw_resistor(ctx, ax, rx, rp[1] - 0.32, rset, orient="V", length=0.34, label_pos="RIGHT", fs=4.3)
        draw_wire(ax, [(rx, rp[1]), p1], color=C_WIRE_SIG, lw=0.8)
        draw_gnd(ax, p2[0], p2[1], stub=0.06)
    draw_gnd(ax, c_chg["11"][0], c_chg["11"][1], stub=0.10, direction="RIGHT")

    # ZONE B (Top-Right): U_BUCK3V3 (TPS62825) + U_LDO1V25 (TLV75801PDRVR 1.250V)
    draw_zone(ax, 8.42, 5.45, 7.96, 4.58, "3.3V BUCK (TPS62825DMQR) & 1.250V ASIC CORE LDO (TLV75801P)", accent=C_WIRE_PWR)

    # U_BUCK3V3 (top half of Zone B)
    ub = ctx.comp("U_BUCK3V3")
    ubp = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in ub["pins"]}
    cb = draw_ic(ctx, ax, 9.95, 8.20, 1.35, 1.25, "U_BUCK3V3", "TPS62825DMQR", "3.3V 2A Buck",
                 left_pins=[ubp["6"], ubp["1"], ubp["4"]], right_pins=[ubp["5"], ubp["3"], ubp["2"]], pin_fs=4.8)
    vx, vy = cb["6"]
    draw_wire(ax, [(vx, vy), (vx - 0.38, vy)], color=C_WIRE_PWR, lw=1.0)
    draw_junc(ax, vx - 0.38, vy, C_WIRE_PWR)
    draw_pwr(ax, vx - 0.38, vy, "VSYS", stub=0.14, direction="UP", fs=4.8)
    ci1, ci2 = draw_capacitor(ctx, ax, vx - 0.38, vy - 0.34, "C_B33_IN", orient="V", length=0.30, label_pos="LEFT", fs=4.2)
    draw_wire(ax, [(vx - 0.38, vy), ci1], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, ci2[0], ci2[1], stub=0.06)
    # BUCK_EN RC (R_BUCK_EN + C_BUCK_EN)
    ex, ey = cb["1"]
    enx = ex - 0.88
    draw_wire(ax, [(ex, ey), (enx, ey)], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, enx, ey, C_WIRE_SIG)
    re1, re2 = draw_resistor(ctx, ax, enx, ey + 0.30, "R_BUCK_EN", orient="V", length=0.30, label_pos="LEFT", fs=4.1)
    draw_wire(ax, [(enx, ey), re2], color=C_WIRE_SIG, lw=0.8)
    draw_pwr(ax, re1[0], re1[1], "VSYS", stub=0.09, direction="UP", fs=4.5)
    ce1, ce2 = draw_capacitor(ctx, ax, enx, ey - 0.30, "C_BUCK_EN", orient="V", length=0.26, label_pos="LEFT", fs=4.0)
    draw_wire(ax, [(enx, ey), ce1], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, ce2[0], ce2[1], stub=0.06)
    draw_gnd(ax, cb["4"][0], cb["4"][1], stub=0.10, direction="LEFT")
    draw_nc(ax, cb["2"][0], cb["2"][1])
    # SW -> L_B33 -> VDD_3V3 + Output caps + Feedback Divider + C_B33_FF
    swx, swy = cb["5"]
    lp1, lp2 = draw_inductor(ctx, ax, swx + 0.42, swy, "L_B33", orient="H", length=0.46, fs=4.5)
    draw_wire(ax, [(swx, swy), lp1], color=C_WIRE_PWR, lw=1.05)
    out_x = lp2[0] + 0.25
    fb_x = out_x + 1.38
    draw_wire(ax, [lp2, (fb_x + 0.72, swy)], color=C_WIRE_PWR, lw=1.10)
    draw_pwr(ax, fb_x + 0.72, swy, "VDD_3V3", stub=0.14, direction="RIGHT", fs=4.8)
    for i, coref in enumerate(["C_B33_OUT1", "C_B33_OUT2"]):
        cx = out_x + i * 0.55
        co1, co2 = draw_capacitor(ctx, ax, cx, swy - 0.36, coref, orient="V", length=0.30, label_pos="LEFT" if i == 0 else "RIGHT", fs=4.1)
        draw_junc(ax, cx, swy, C_WIRE_PWR)
        draw_wire(ax, [(cx, swy), co1], color=C_WIRE_PWR, lw=0.85)
        draw_gnd(ax, co2[0], co2[1], stub=0.06)
    fbx, fby = cb["3"]
    rt1, rt2 = draw_resistor(ctx, ax, fb_x, (swy + fby) / 2, "R_B33_TOP", orient="V", length=0.32, label_pos="LEFT", fs=4.1)
    draw_junc(ax, fb_x, swy, C_WIRE_PWR)
    draw_wire(ax, [(fb_x, swy), rt1], color=C_WIRE_PWR, lw=0.85)
    draw_wire(ax, [rt2, (fb_x, fby), (fbx, fby)], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, fb_x, fby, C_WIRE_SIG)
    cff_x = fb_x + 0.56
    cf1, cf2 = draw_capacitor(ctx, ax, cff_x, (swy + fby) / 2, "C_B33_FF", orient="V", length=0.28, label_pos="RIGHT", fs=4.1)
    draw_junc(ax, cff_x, swy, C_WIRE_PWR)
    draw_wire(ax, [(cff_x, swy), cf1], color=C_WIRE_PWR, lw=0.8)
    draw_wire(ax, [cf2, (cff_x, fby), (fb_x, fby)], color=C_WIRE_SIG, lw=0.8)
    rb1, rb2 = draw_resistor(ctx, ax, fb_x, fby - 0.32, "R_B33_BOT", orient="V", length=0.30, label_pos="RIGHT", fs=4.1)
    draw_wire(ax, [(fb_x, fby), rb1], color=C_WIRE_SIG, lw=0.85)
    draw_gnd(ax, rb2[0], rb2[1], stub=0.06)

    # U_LDO1V25 (TLV75801PDRVR 1.250V, bottom half of Zone B)
    uldo = ctx.comp("U_LDO1V25")
    ldp = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in uldo["pins"]}
    cl = draw_ic(ctx, ax, 9.95, 5.95, 1.35, 1.40, "U_LDO1V25", "TLV75801P", "1.250V Core",
                 left_pins=[ldp["6"], ldp["4"], ldp["3"], ldp["7"]],
                 right_pins=[ldp["1"], ldp["2"], ldp["5"]], pin_fs=4.8)
    # Tie IN & EN to VDD_3V3 + C_LDO_IN
    lx, ly = cl["6"]
    draw_wire(ax, [(lx, ly), (lx - 0.36, ly), (lx - 0.36, cl["4"][1]), cl["4"]], color=C_WIRE_PWR, lw=1.0)
    draw_junc(ax, lx - 0.36, ly, C_WIRE_PWR)
    draw_pwr(ax, lx - 0.36, ly, "VDD_3V3", stub=0.14, direction="UP", fs=4.7)
    cli1, cli2 = draw_capacitor(ctx, ax, lx - 0.72, ly - 0.34, "C_LDO_IN", orient="V", length=0.28, label_pos="LEFT", fs=4.1)
    draw_wire(ax, [(lx - 0.36, ly), (lx - 0.72, ly), cli1], color=C_WIRE_PWR, lw=0.8)
    draw_gnd(ax, cli2[0], cli2[1], stub=0.06)
    draw_gnd(ax, cl["3"][0], cl["3"][1], stub=0.10, direction="LEFT")
    draw_gnd(ax, cl["7"][0], cl["7"][1], stub=0.10, direction="LEFT")
    draw_nc(ax, cl["5"][0], cl["5"][1])
    # OUT -> C_LDO_OUT + R_LDO_TOP/BOT + C_LDO_FF -> VDD_1V25_TT
    ox, oy = cl["1"]
    lfb_x = ox + 1.15
    draw_wire(ax, [(ox, oy), (lfb_x + 0.85, oy)], color=C_WIRE_PWR, lw=1.1)
    draw_pwr(ax, lfb_x + 0.85, oy, "VDD_1V25_TT", stub=0.16, direction="RIGHT", fs=5.0)
    clo1, clo2 = draw_capacitor(ctx, ax, ox + 0.42, oy - 0.36, "C_LDO_OUT", orient="V", length=0.28, label_pos="LEFT", fs=4.1)
    draw_junc(ax, ox + 0.42, oy, C_WIRE_PWR)
    draw_wire(ax, [(ox + 0.42, oy), clo1], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, clo2[0], clo2[1], stub=0.06)
    lfbx, lfby = cl["2"]
    lrt1, lrt2 = draw_resistor(ctx, ax, lfb_x, (oy + lfby) / 2, "R_LDO_TOP", orient="V", length=0.30, label_pos="LEFT", fs=4.1)
    draw_junc(ax, lfb_x, oy, C_WIRE_PWR)
    draw_wire(ax, [(lfb_x, oy), lrt1], color=C_WIRE_PWR, lw=0.85)
    draw_wire(ax, [lrt2, (lfb_x, lfby), (lfbx, lfby)], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, lfb_x, lfby, C_WIRE_SIG)
    lcf_x = lfb_x + 0.56
    lcf1, lcf2 = draw_capacitor(ctx, ax, lcf_x, (oy + lfby) / 2, "C_LDO_FF", orient="V", length=0.26, label_pos="RIGHT", fs=4.1)
    draw_junc(ax, lcf_x, oy, C_WIRE_PWR)
    draw_wire(ax, [(lcf_x, oy), lcf1], color=C_WIRE_PWR, lw=0.8)
    draw_wire(ax, [lcf2, (lcf_x, lfby), (lfb_x, lfby)], color=C_WIRE_SIG, lw=0.8)
    lrb1, lrb2 = draw_resistor(ctx, ax, lfb_x, lfby - 0.32, "R_LDO_BOT", orient="V", length=0.28, label_pos="RIGHT", fs=4.1)
    draw_wire(ax, [(lfb_x, lfby), lrb1], color=C_WIRE_SIG, lw=0.85)
    draw_gnd(ax, lrb2[0], lrb2[1], stub=0.06)

    # ZONE C (Bottom-Left): 4x TPS22919DCKR Switched Load Switches (incl. Round-8b Wi-Fi Default-ON + Q_PROG_WEN!)
    draw_zone(ax, 0.62, 0.62, 10.65, 4.65, "4x TPS22919DCKR LOAD SWITCHES (INCL. ROUND-8b DEFAULT-ON WI-FI SW + SW_PROG OVERRIDE)", accent="#C2410C")
    draw_tps22919(ctx, ax, 2.00, 3.85, "U_PERIPH_SW", "R_PERIPH_EN_PD", 3)
    draw_tps22919(ctx, ax, 5.20, 3.85, "U_SD_SW", "R_SD_EN_PD", 3)
    draw_tps22919(ctx, ax, 2.00, 1.50, "U_TOUCH_SW", "R_TOUCH_EN_PD", 3)

    # U_WIFI_SW with Round-8b Default-ON: R_WIFI_DEF_PU (100k -> VDD_3V3 on WIFI_PWR_EN) -> R_PCAL_WEN_SER (10k) -> WIFI_SW_ON <- Q_PROG_WEN (SI2301CDS, G=SW_PROG_N, S=VDD_3V3)
    c_wsw = draw_tps22919(ctx, ax, 8.65, 1.65, "U_WIFI_SW", None, 3, extra_pd=False)
    on_p = c_wsw["3"]
    won_x = on_p[0] - 0.55
    draw_wire(ax, [on_p, (won_x, on_p[1])], color=C_WIRE_SIG, lw=0.95)
    draw_junc(ax, won_x, on_p[1], C_WIRE_SIG)
    draw_net_label(ax, (on_p[0] + won_x) / 2, on_p[1] - 0.06, "WIFI_SW_ON", color=C_WIRE_SIG, va="top", fs=4.2, bold=True)
    # R_PCAL_WEN_SER (10k series) left of WIFI_SW_ON
    rser1, rser2 = draw_resistor(ctx, ax, won_x - 0.45, on_p[1], "R_PCAL_WEN_SER", orient="H", length=0.40, label_pos="BOT_ONLY", fs=4.1)
    draw_wire(ax, [rser2, (won_x, on_p[1])], color=C_WIRE_SIG, lw=0.85)
    wpen_x = rser1[0] - 0.25
    draw_wire(ax, [(wpen_x, on_p[1]), rser1], color=C_WIRE_SIG, lw=0.85)
    draw_pull_res(ctx, ax, wpen_x, on_p[1], "R_WIFI_DEF_PU", "VDD_3V3", direction="UP", fs=4.1)
    draw_flag(ax, wpen_x, on_p[1], "WIFI_PWR_EN", dest_sheets=ctx.dest_sheets("WIFI_PWR_EN", 3), side="LEFT", stub=0.10, fs=4.3)
    # Q_PROG_WEN (SI2301CDS PMOS) above WIFI_SW_ON: S=VDD_3V3, D=WIFI_SW_ON, G=SW_PROG_N
    qpw = draw_mosfet(ctx, ax, won_x - 0.05, on_p[1] + 1.15, "Q_PROG_WEN", kind="PMOS", orient="V", fs=4.3)
    draw_pwr(ax, qpw["S"][0], qpw["S"][1], "VDD_3V3", stub=0.12, direction="UP", fs=4.5)
    draw_wire(ax, [qpw["D"], (won_x, on_p[1])], color=C_WIRE_SIG, lw=0.9)
    draw_flag(ax, qpw["G"][0], qpw["G"][1], "SW_PROG_N", dest_sheets=ctx.dest_sheets("SW_PROG_N", 3), side="LEFT", stub=0.14, fs=4.3)

    # ZONE D (Bottom-Right above Title Block): Q_PWR_DUAL (VBUS_DET + FL Gate) & Q_MUX_EN_INV (EPD/SD Mux Enable Inverters)
    draw_zone(ax, 11.45, 1.85, 4.93, 3.42, "VBUS DETECT & MUX ENABLE INVERTERS", accent=C_NAVY)
    draw_dual_fet(ctx, ax, 13.30, 3.75, "Q_PWR_DUAL", 3, w=1.25, h=0.88)
    draw_dual_fet(ctx, ax, 13.30, 2.20, "Q_MUX_EN_INV", 3, w=1.25, h=0.88)
    # VBUS divider R_VBUS_1, R_VBUS_2, R_VBUS_PU on left of Zone D
    rv1a, rv1b = draw_resistor(ctx, ax, 11.82, 4.42, "R_VBUS_1", orient="V", length=0.30, label_pos="RIGHT", fs=4.0)
    draw_pwr(ax, rv1a[0], rv1a[1], "VBUS_5V", stub=0.08, direction="UP", fs=4.3)
    rv2a, rv2b = draw_resistor(ctx, ax, 11.82, 3.92, "R_VBUS_2", orient="V", length=0.30, label_pos="RIGHT", fs=4.0)
    draw_wire(ax, [rv1b, rv2a], color=C_WIRE_SIG, lw=0.8)
    draw_net_label(ax, 11.82, (rv1b[1] + rv2a[1]) / 2, "VBUS_GATE", color=C_WIRE_SIG, ha="left", va="center", fs=3.9)
    draw_gnd(ax, rv2b[0], rv2b[1], stub=0.06)
    rvp1, rvp2 = draw_resistor(ctx, ax, 11.82, 2.75, "R_VBUS_PU", orient="V", length=0.30, label_pos="RIGHT", fs=4.0)
    draw_pwr(ax, rvp1[0], rvp1[1], "VDD_3V3", stub=0.08, direction="UP", fs=4.3)
    draw_net_label(ax, rvp2[0], rvp2[1] - 0.03, "VBUS_DET_N", color=C_WIRE_SIG, va="top", fs=3.9)

    pdf.savefig(fig)
    plt.close(fig)


def render_tt27a_sheet4(ctx, pdf):
    fig, ax = new_sheet(ctx, 4, TT27A_SHEET_TITLES[3])

    # ZONE A (Left): U_WIFI_LVL (SN74AXC4T774RSVR Ioff Bridge) + U_FOUT_BUF (SN74LVC1G125DCKR)
    draw_zone(ax, 0.62, 0.62, 5.15, 9.40, "U_WIFI_LVL (SN74AXC4T774 Ioff) & U_FOUT_BUF (32kHz)", accent="#1D4ED8")

    # U_WIFI_LVL
    ulvl = ctx.comp("U_WIFI_LVL")
    lp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ulvl["pins"]}
    c_lvl = draw_ic(
        ctx, ax, 2.25, 6.20, 1.50, 3.15, "U_WIFI_LVL", "SN74AXC4T774", "UART/WAKE Ioff",
        left_pins=[lp["14"], lp["1"], lp["2"], lp["3"], lp["4"], lp["15"], lp["16"], lp["5"], lp["6"], lp["7"], lp["8"]],
        right_pins=[lp["13"], lp["12"], lp["11"], lp["10"], lp["9"]],
        pin_fs=4.6, num_fs=4.3,
    )
    # VCCA + C_WIFILVL_A cleanly above-left clear of A1!
    va = c_lvl["14"]
    draw_wire(ax, [va, (va[0] - 0.50, va[1])], color=C_WIRE_PWR, lw=0.9)
    draw_junc(ax, va[0] - 0.50, va[1], C_WIRE_PWR)
    draw_pwr(ax, va[0] - 0.50, va[1], "VDD_3V3", stub=0.10, direction="LEFT", fs=4.4)
    ca1, ca2 = draw_capacitor(ctx, ax, va[0] - 0.50, va[1] + 0.28, "C_WIFILVL_A", orient="V", length=0.24, label_pos="LEFT", fs=3.9)
    draw_wire(ax, [(va[0] - 0.50, va[1]), ca2], color=C_WIRE_PWR, lw=0.75)
    draw_gnd(ax, ca1[0], ca1[1], stub=0.05, direction="RIGHT")

    # VCCB + C_WIFILVL_B cleanly above-right clear of B1!
    vb = c_lvl["13"]
    draw_wire(ax, [vb, (vb[0] + 0.50, vb[1])], color=C_WIRE_PWR, lw=0.9)
    draw_junc(ax, vb[0] + 0.50, vb[1], C_WIRE_PWR)
    draw_pwr(ax, vb[0] + 0.50, vb[1], "VDD_3V3_WIFI", stub=0.10, direction="RIGHT", fs=4.4)
    cb1, cb2 = draw_capacitor(ctx, ax, vb[0] + 0.50, vb[1] + 0.28, "C_WIFILVL_B", orient="V", length=0.24, label_pos="RIGHT", fs=3.9)
    draw_wire(ax, [(vb[0] + 0.50, vb[1]), cb2], color=C_WIRE_PWR, lw=0.75)
    draw_gnd(ax, cb1[0], cb1[1], stub=0.05, direction="LEFT")

    # A2 -> R_LVL_URX_SER (470R) -> TT_UART_RX
    a2 = c_lvl["2"]
    rur1, rur2 = draw_resistor(ctx, ax, a2[0] - 0.44, a2[1], "R_LVL_URX_SER", orient="H", length=0.38, label_pos="TOP_ONLY", fs=4.0)
    draw_wire(ax, [a2, rur2], color=C_WIRE_SIG, lw=0.85)
    draw_flag(ax, rur1[0], rur1[1], "TT_UART_RX", dest_sheets=ctx.dest_sheets("TT_UART_RX", 4), side="LEFT", stub=0.06, fs=4.2)

    for pn in ("1", "3", "4", "15", "16", "5", "6", "7", "8"):
        terminate_pin(ctx, ax, c_lvl[pn][0], c_lvl[pn][1], lp[pn][2], 4, side="LEFT", stub=0.08, fs=4.2)

    # B1 (C5_UART0_RX) + R_C5_URX_P, B2 (C5_UART0_TX) + R_C5_UTX_P, B3 (CTS), B4 (C5_WAKE_TT_N) + R_C5_WAKE_B_PU (compact & clear!)
    for pn, rpu in (("12", "R_C5_URX_P"), ("11", "R_C5_UTX_P"), ("9", "R_C5_WAKE_B_PU")):
        bp = c_lvl[pn]
        jx = bp[0] + 0.26
        draw_wire(ax, [bp, (jx, bp[1])], color=C_WIRE_SIG, lw=0.85)
        draw_junc(ax, jx, bp[1], C_WIRE_SIG)
        rp1, rp2 = draw_resistor(ctx, ax, jx, bp[1] + 0.24, rpu, orient="V", length=0.22, label_pos="RIGHT", fs=3.8)
        draw_wire(ax, [(jx, bp[1]), rp2], color=C_WIRE_SIG, lw=0.75)
        draw_pwr(ax, rp1[0], rp1[1], "VDD_3V3_WIFI", stub=0.05, direction="UP", fs=3.8)
        draw_flag(ax, jx, bp[1], lp[pn][2], dest_sheets=[], side="RIGHT", stub=0.08, fs=4.1)
    terminate_pin(ctx, ax, c_lvl["10"][0], c_lvl["10"][1], lp["10"][2], 4, side="RIGHT", stub=0.10, fs=4.2)

    # U_FOUT_BUF (SN74LVC1G125DCKR on VDD_3V3_WIFI!) in lower half of Zone A
    ufb = ctx.comp("U_FOUT_BUF")
    fbp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ufb["pins"]}
    c_fb = draw_ic(
        ctx, ax, 2.25, 3.05, 1.45, 1.40, "U_FOUT_BUF", "74LVC1G125", "32kHz Ioff Buf",
        left_pins=[fbp["2"], fbp["1"], fbp["3"]],
        right_pins=[fbp["5"], fbp["4"]],
        pin_fs=4.6, num_fs=4.3,
    )
    terminate_pin(ctx, ax, c_fb["2"][0], c_fb["2"][1], fbp["2"][2], 4, side="LEFT", stub=0.10, fs=4.4)
    # Pin 1 OE# -> R_FOUT_OE (0R) -> GND
    oe1, oe2 = draw_resistor(ctx, ax, c_fb["1"][0] - 0.42, c_fb["1"][1], "R_FOUT_OE", orient="H", length=0.38, label_pos="TOP", fs=4.1)
    draw_wire(ax, [c_fb["1"], oe2], color=C_WIRE_SIG, lw=0.85)
    draw_gnd(ax, oe1[0], oe1[1], stub=0.08, direction="LEFT")
    draw_gnd(ax, c_fb["3"][0], c_fb["3"][1], stub=0.10, direction="LEFT")
    # Pin 5 VCC = VDD_3V3_WIFI + C_FOUT_BUF
    vf = c_fb["5"]
    draw_wire(ax, [vf, (vf[0] + 0.30, vf[1])], color=C_WIRE_PWR, lw=0.95)
    draw_pwr(ax, vf[0] + 0.30, vf[1], "VDD_3V3_WIFI", stub=0.12, direction="RIGHT", fs=4.5)
    cfb1, cfb2 = draw_capacitor(ctx, ax, vf[0] + 0.30, vf[1] - 0.32, "C_FOUT_BUF", orient="V", length=0.26, label_pos="RIGHT", fs=4.0)
    draw_junc(ax, vf[0] + 0.30, vf[1], C_WIRE_PWR)
    draw_wire(ax, [(vf[0] + 0.30, vf[1]), cfb1], color=C_WIRE_PWR, lw=0.8)
    draw_gnd(ax, cfb2[0], cfb2[1], stub=0.05)
    draw_flag(ax, c_fb["4"][0], c_fb["4"][1], "C5_XTAL_32K_P", dest_sheets=[], side="RIGHT", stub=0.12, fs=4.4)

    draw_note_box(
        ax, 0.80, 0.82, 4.78, 1.85,
        "U_FOUT_BUF & SN74AXC4T774 ISOLATION NOTES",
        [
            "• U_FOUT_BUF (SN74LVC1G125) powered from VDD_3V3_WIFI provides",
            "  Ioff Hi-Z isolation between RX8130CE 32.768 kHz FOUT (always-on)",
            "  and ESP32-C5 XTAL_32K_P when Wi-Fi is gated OFF.",
            "• U_WIFI_LVL (SN74AXC4T774) isolates 1.0 Mbps UART TX/RX, CTS,",
            "  and WAKE# with 0 uA backfeed and 1.0 uA total Ioff leakage.",
            "• R_LVL_URX_SER (470R) allows J_DBG to override TT_UART_RX safely.",
        ],
        style="info",
    )

    # ZONE B (Center): U_WIFI (ESP32-C5HF4-V1.2, 49p) + Y_C5 + L_C5_XTAL + FB_WIFI_RF + Decoupling
    draw_zone(ax, 5.95, 0.62, 5.60, 9.40, "U_WIFI: ESP32-C5HF4-V1.2 (QFN-48) + 48MHz XTAL + RF POWER", accent="#6D28D9")
    uw = ctx.comp("U_WIFI")
    uwp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uw["pins"]}

    uw_left = [
        "1", "3", "6", "40", "41", "44", "45", "46", None,
        "8", "24", "39", None, None,
        "7", None, "4", "5", None, "9", "10", None,
        "2", "43", "47", "49",
    ]
    uw_right = [
        "48", "42", None,
        "11", "12", "13", "14", "15", "16", "17", "18", "19", "20", "21",
        "22", "23", "25", "33", "34", "35", "36", "37", "38",
        None, "26", "27", "28", "29", "30", "31", "32",
    ]
    c_uw = draw_ic(
        ctx, ax, 7.75, 2.40, 1.92, 7.25, "U_WIFI", "ESP32-C5HF4-V1.2", "QFN-48 (49p)",
        left_pins=[uwp[k] if k else None for k in uw_left],
        right_pins=[uwp[k] if k else None for k in uw_right],
        pin_fs=4.3, num_fs=4.0,
    )
    # RF VDDA bus -> FB_WIFI_RF -> VDD_3V3_WIFI
    rf_pins = ["1", "3", "6", "40", "41", "44", "45", "46"]
    bx_rf = c_uw["1"][0] - 0.16
    draw_wire(ax, [(bx_rf, c_uw["1"][1]), (bx_rf, c_uw["46"][1])], color=C_WIRE_PWR, lw=1.05)
    for k in rf_pins:
        draw_wire(ax, [c_uw[k], (bx_rf, c_uw[k][1])], color=C_WIRE_PWR, lw=0.8)
        draw_junc(ax, bx_rf, c_uw[k][1], C_WIRE_PWR)
    fb1, fb2 = draw_inductor(ctx, ax, bx_rf - 0.54, c_uw["1"][1], "FB_WIFI_RF", orient="H", length=0.44, is_ferrite=True, fs=4.2)
    draw_wire(ax, [fb2, (bx_rf, c_uw["1"][1])], color=C_WIRE_PWR, lw=1.0)
    draw_pwr(ax, fb1[0], fb1[1], "VDD_3V3_WIFI", stub=0.10, direction="LEFT", fs=4.4)
    draw_net_label(ax, bx_rf - 0.06, c_uw["1"][1] + 0.14, "VDD_3V3_WIFI_RF", color=C_WIRE_PWR, fs=4.2, bold=True)

    for k in ("8", "24", "39"):
        draw_pwr(ax, c_uw[k][0], c_uw[k][1], "VDD_3V3_WIFI", stub=0.14, direction="LEFT", fs=4.2)
    for k in ("2", "43", "47", "49"):
        draw_gnd(ax, c_uw[k][0], c_uw[k][1], stub=0.10, direction="LEFT")

    # CHIP_PU (7) + R_WIFI_PU + C_WIFI_PU
    p7 = c_uw["7"]
    j7 = (p7[0] - 0.42, p7[1])
    draw_wire(ax, [p7, j7], color=C_WIRE_SIG, lw=0.85)
    draw_pull_res(ctx, ax, j7[0], j7[1], "R_WIFI_PU", "VDD_3V3_WIFI", direction="UP", fs=4.0)
    c7a, c7b = draw_capacitor(ctx, ax, j7[0] - 0.42, j7[1] - 0.28, "C_WIFI_PU", orient="V", length=0.26, label_pos="LEFT", fs=3.9)
    draw_wire(ax, [j7, (c7a[0], j7[1]), c7a], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, c7b[0], c7b[1], stub=0.05)
    draw_flag(ax, c7a[0], j7[1], "WIFI_CHIP_PU", dest_sheets=ctx.dest_sheets("WIFI_CHIP_PU", 4), side="LEFT", stub=0.06, fs=4.1)

    # Y_C5 (48MHz) + L_C5_XTAL (24nH) + C_YC5_1/2 on pins 4,5
    p4, p5 = c_uw["4"], c_uw["5"]
    ly1, ly2 = draw_inductor(ctx, ax, p5[0] - 0.36, p5[1], "L_C5_XTAL", orient="H", length=0.38, fs=3.9)
    draw_wire(ax, [p5, ly2], color=C_WIRE_SIG, lw=0.8)
    ycp1, ycp2 = draw_xtal(ctx, ax, p5[0] - 0.98, (p4[1] + p5[1]) / 2, "Y_C5", fs=4.2)
    draw_wire(ax, [ly1, (ycp2[0] + 0.08, ly1[1]), (ycp2[0] + 0.08, ycp2[1]), ycp2], color=C_WIRE_SIG, lw=0.8)
    draw_wire(ax, [p4, (ycp1[0] - 0.08, p4[1]), (ycp1[0] - 0.08, ycp1[1]), ycp1], color=C_WIRE_SIG, lw=0.8)
    cya, cyb = draw_capacitor(ctx, ax, ycp1[0] - 0.08, ycp1[1] - 0.42, "C_YC5_2", orient="V", length=0.24, label_pos="LEFT", fs=3.8)
    draw_wire(ax, [(ycp1[0] - 0.08, ycp1[1]), cya], color=C_WIRE_SIG, lw=0.75)
    draw_junc(ax, ycp1[0] - 0.08, ycp1[1], C_WIRE_SIG)
    draw_gnd(ax, cyb[0], cyb[1], stub=0.05)
    cyc, cyd = draw_capacitor(ctx, ax, ycp2[0] + 0.08, ycp2[1] - 0.42, "C_YC5_1", orient="V", length=0.24, label_pos="RIGHT", fs=3.8)
    draw_wire(ax, [(ycp2[0] + 0.08, ycp2[1]), cyc], color=C_WIRE_SIG, lw=0.75)
    draw_junc(ax, ycp2[0] + 0.08, ycp2[1], C_WIRE_SIG)
    draw_gnd(ax, cyd[0], cyd[1], stub=0.05)

    for k in ("9", "10"):
        terminate_pin(ctx, ax, c_uw[k][0], c_uw[k][1], uwp[k][2], 4, side="LEFT", stub=0.08, fs=4.1)

    # Right pins of U_WIFI
    for k in uw_right:
        if k is None or k in ("48", "42", "20", "38"):
            continue
        terminate_pin(ctx, ax, c_uw[k][0], c_uw[k][1], uwp[k][2], 4, side="RIGHT", stub=0.08, fs=4.0)
    # Pin 20 -> R_C5_TX_DAMP (470R) -> C5_UART0_TX
    p20 = c_uw["20"]
    rd1, rd2 = draw_resistor(ctx, ax, p20[0] + 0.44, p20[1], "R_C5_TX_DAMP", orient="H", length=0.38, label_pos="TOP_ONLY", fs=3.9)
    draw_wire(ax, [p20, rd1], color=C_WIRE_SIG, lw=0.85)
    draw_flag(ax, rd2[0], rd2[1], "C5_UART0_TX", dest_sheets=[], side="RIGHT", stub=0.08, fs=4.0)
    # Pin 38 -> R_C5_BOOT (10k PU) -> C5_BOOT_N (placed cleanly BELOW pin 38 into open NC space!)
    p38 = c_uw["38"]
    draw_wire(ax, [p38, (p38[0] + 0.25, p38[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, p38[0] + 0.25, p38[1], C_WIRE_SIG)
    rb1, rb2 = draw_resistor(ctx, ax, p38[0] + 0.65, p38[1] - 0.34, "R_C5_BOOT", orient="V", length=0.24, label_pos="RIGHT", fs=3.8)
    draw_wire(ax, [(p38[0] + 0.25, p38[1]), (p38[0] + 0.25, rb1[1] + 0.04), (rb1[0], rb1[1] + 0.04), rb1], color=C_WIRE_SIG, lw=0.75)
    draw_pwr(ax, rb2[0], rb2[1], "VDD_3V3_WIFI", stub=0.06, direction="DOWN", fs=3.8)
    draw_flag(ax, p38[0] + 0.25, p38[1], "C5_BOOT_N", dest_sheets=ctx.dest_sheets("C5_BOOT_N", 4), side="RIGHT", stub=0.10, fs=4.0)

    # Decoupling Banks at bottom of Zone B (VDD_3V3_WIFI & VDD_3V3_WIFI_RF)
    draw_decoupling_bank(ctx, ax, 6.25, 1.25, "VDD_3V3_WIFI", ["C_WIFI_BLK", "C_WIFI_1", "C_WIFI_2", "C_WIFI_3"], spacing=0.66, title="VDD_3V3_WIFI")
    draw_decoupling_bank(ctx, ax, 9.10, 1.25, "VDD_3V3_WIFI_RF", ["C_WIFI_RF1", "C_WIFI_RF2", "C_WIFI_RF3"], spacing=0.72, title="VDD_3V3_WIFI_RF")

    # ZONE C (Right): 50-Ohm CPWG C-L-C RF Pi-Match & ANT1
    draw_zone(ax, 11.75, 5.20, 4.63, 4.82, "50Ω CPWG RF C-L-C PI-MATCH & ANT1", accent=C_WIRE_RF)
    c_ant = draw_antenna(ctx, ax, 14.55, 7.60, "ANT1")

    for pin_u, rf_y, sh1, lind, sh2, ant_pin, band in (
        ("48", c_ant["1"][1], "C_RF5G_SH1", "L_RF5G_S", "C_RF5G_SH2", "1", "5 GHz 50Ω CPWG"),
        ("42", 6.45, "C_RF2G_SH1", "L_RF2G_S", "C_RF2G_SH2", "2", "2.4 GHz 50Ω CPWG"),
    ):
        pu = c_uw[pin_u]
        bx = 12.15 if pin_u == "48" else 12.00
        draw_wire(ax, [pu, (bx, pu[1]), (bx, rf_y), (12.55, rf_y)], color=C_WIRE_RF, lw=1.15)
        draw_junc(ax, 12.55, rf_y, C_WIRE_RF)
        sa, sb = draw_capacitor(ctx, ax, 12.55, rf_y - 0.36, sh1, orient="V", length=0.30, label_pos="LEFT", fs=4.0)
        draw_wire(ax, [(12.55, rf_y), sa], color=C_WIRE_RF, lw=0.85)
        draw_gnd(ax, sb[0], sb[1], stub=0.06)
        la, lb = draw_inductor(ctx, ax, 13.20, rf_y, lind, orient="H", length=0.46, fs=4.4)
        draw_wire(ax, [(12.55, rf_y), la], color=C_WIRE_RF, lw=1.15)
        if ant_pin == "1":
            draw_wire(ax, [lb, c_ant["1"]], color=C_WIRE_RF, lw=1.15)
        else:
            draw_wire(ax, [lb, (14.20, rf_y), (14.20, c_ant["2"][1]), c_ant["2"]], color=C_WIRE_RF, lw=1.15)
        draw_junc(ax, 13.85, rf_y, C_WIRE_RF)
        sc, sd = draw_capacitor(ctx, ax, 13.85, rf_y - 0.36, sh2, orient="V", length=0.30, label_pos="RIGHT", fs=4.0)
        draw_wire(ax, [(13.85, rf_y), sc], color=C_WIRE_RF, lw=0.85)
        draw_gnd(ax, sd[0], sd[1], stub=0.06)
        draw_net_label(ax, 13.20, rf_y + 0.34, band, color=C_WIRE_RF, fs=4.5, bold=True)

    draw_note_box(
        ax, 11.75, 1.85, 4.63, 3.10,
        "ESP32-C5 DUAL-BAND RF & BOOT NOTES",
        [
            "1. USB-C D+/D- on J_POGO_FPC routes directly to ESP32-C5",
            "   GPIO13/14 (via 22R R_USB_DN/DP) for native flashing & JTAG.",
            "2. Holding SW_PROG pulls SW_PROG_N LOW -> Q_PROG_WEN forces",
            "   U_WIFI_SW ON and D_PROG_CC pulls GPIO28 (C5_BOOT_N) LOW.",
            "3. FB_WIFI_RF (120R 1.5A) separates noisy digital VDDPST from",
            "   analog RF VDDA1..8 (VDD_3V3_WIFI_RF) with 3x 1.0uF bypass.",
            "4. ANT1 (2450AD46A5400001E) has 3.06 mm verified plane clearance.",
            "5. DNP shunt pads C_RF2G_SH1/2 & C_RF5G_SH1/2 allow VNA tuning.",
        ],
        style="info",
    )

    pdf.savefig(fig)
    plt.close(fig)



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
