from _pub_sch_core import *

BAO1X_SHEET_MAP = {
    # Sheet 2: Baochip-1x SoC + Clocks + U5 USB SE0
    **{r: 2 for r in [
        "U1", "Y1", "Y2", "FB_ANA", "C_Y1_1", "C_Y1_2", "C_Y2_1", "C_Y2_2",
        "C_BAO_VDDAO", "C_BAO_2V5", "C_BAO_3V3_1", "C_BAO_3V3_2", "C_BAO_ANA_HF",
        "C_BAO_3V3_3", "C_BAO_0V86_1", "C_BAO_0V86_2", "C_RST", "C_XRST",
        "R_Y1", "R_RST_PU", "R_XRST_PU", "R_RST_LIM",
        "U5", "C_U5", "R_PROG_PU", "R_PROG_LIM",
    ]},
    # Sheet 3: Power Input, Charger, Dual Bucks, 4x TPS22919 Switches, VSENSE/VBUS, CW2017 Fuel Gauge
    **{r: 3 for r in [
        "J_BAT", "U_CHG", "U_BUCK3V3", "U_BUCK0V86",
        "U_PERIPH_SW", "U_SD_SW", "U_TOUCH_SW", "U_WIFI_SW",
        "R_PERIPH_EN_PD", "R_SD_EN_PD", "R_TOUCH_EN_PD", "R_WIFI_EN_PD", "C_WIFI_SW",
        "F_VBUS", "D_TVS_VBUS", "F_BAT", "Q_BAT_REV", "D_TVS_BAT",
        "L_B33", "L_B086", "Q_PWR_NFET", "Q_VSENSE", "C_VBAT_ADC",
        "C_CHG_IN", "C_VBUS_HF", "C_VSYS", "C_VBAT",
        "C_B33_IN", "C_B33_OUT1", "C_B33_OUT2", "C_B33_FF",
        "C_B086_IN", "C_B086_OUT", "C_B086_FF",
        "R_VSENSE_PU", "R_VSENSE_HPU", "R_VBAT_TOP", "R_VBAT_BOT",
        "R_VBUS_1", "R_VBUS_2", "R_VBUS_PU", "R_ILIM_VSET", "R_ISET",
        "R_CHG_STAT1_PU", "R_CHG_STAT2_PU", "R_B33_TOP", "R_B33_BOT",
        "R_B086_TOP", "R_B086_BOT", "R_BUCK_EN",
        "U_GAUGE", "C_CW_VDD", "C_CW_CELL", "R_CW_VDD", "R_CW_CELL",
        "R_CW_TS", "R_CW_ALRT_PU", "R_I2C_SCL", "R_I2C_SDA",
    ]},
    # Sheet 4: ESP32-C5 + RF + 2x SN74AXC4T774 Ioff Bridge + Isolation FETs
    **{r: 4 for r in [
        "U_WIFI", "ANT1", "U_WIFI_LVL1", "U_WIFI_LVL2",
        "Q_ESP_UART_ISO", "Q_ESP_DBG_ISO", "Q_WIFI_ISO1",
        "Y_C5_32K", "Y4", "L_Y4_24N", "FB_RF",
        "C_Y4_1", "C_Y4_2", "C_YC5_32K_1", "C_YC5_32K_2",
        "C_WIFI_PU", "C_WIFI_RF_BLK", "C_WIFI_1", "C_WIFI_RF_1", "C_WIFI_RF_2", "C_WIFI_PST",
        "C_WLVL1_A", "C_WLVL1_B", "C_WLVL2_A", "C_WLVL2_B",
        "C_RF2G_SH1", "L_RF2G_S", "C_RF2G_SH2", "C_RF5G_SH1", "L_RF5G_S", "C_RF5G_SH2",
        "R_C5_TX_DAMP", "R_LVL_TX_SER", "R_BAO_ESPRX_PU", "R_WIFI_DR_PD",
        "R_WIFI_PU", "R_WIFI_PU_PD", "R_WIFI_CS_PU", "R_C5_IO28_PU", "R_ESP_TX_PU",
    ]},
    # Sheet 5: EPD Display + Boost/Charge Pump + Dual TPS61165 Frontlight
    **{r: 5 for r in [
        "J_EPD", "L_EPD", "D_EPD3", "D_EPD2", "D_EPD1", "Q_EPD",
        "C_EPD_CFLY", "C_EPD_VGH", "C_EPD_VGL", "C_EPD_VSH1", "C_EPD_VSH2", "C_EPD_VSL",
        "C_EPD_VIN", "C_EPD_VCOM", "C_EPD_VCI", "C_EPD_VDD1V8",
        "R_ESE_SSD", "R_TERM_EPDSCLK", "R_TERM_EPDSDA", "R_EPD_RD",
        "R_GDR", "R_EPD_RST_PU", "R_EPD_CS_PU",
        "J_FL", "U_FL_COOL", "U_FL_WARM", "L_FL_COOL", "L_FL_WARM",
        "D_FL_COOL", "D_FL_WARM", "Q_FL_PWR", "Q_FL_EN_DRV",
        "C_FL_IN_C", "C_FL_OUT_C", "C_FL_COMP_C", "C_FL_IN_W", "C_FL_OUT_W", "C_FL_COMP_W",
        "R_FLC_PD", "R_FLW_PD", "R_FL_EN_PD", "R_FL_SET_C", "R_FL_SET_W", "R_FL_PWR_PU",
    ]},
    # Sheet 6: Touch + microSD + USB-C Pogo
    **{r: 6 for r in [
        "J_TOUCH", "U_ESD_TCH", "Q_I2C_TCH", "C_TOUCH_1",
        "R_TCH_RST_PD", "R_TCH_INT_PD", "R_TCH_SCL_PU", "R_TCH_SDA_PU",
        "J_SD", "U_ESD_SD", "D_ESD_SDCD", "C_SD_1", "C_SD_2",
        "R_TERM_SDCLK", "R_SD_CD_PU", "R_SD_CS_PU", "R_SD_MOSI_PU",
        "R_SD_MISO_PU", "R_SD_DAT1_PU", "R_SD_DAT2_PU",
        "J_POGO_FPC", "U_ESD_USB", "R_CC1", "R_CC2",
    ]},
    # Sheet 7: Buttons, ESD, Debug Header, Test Points, Mechanical
    **{r: 7 for r in [
        "SW_PWR", "SW_DN_RIGHT", "SW_RST", "SW_UP_LEFT", "SW_PROG",
        "U_ESD_BTN", "D_ESD_UP", "R_BTN_PWR_PU", "R_BTN_DN_PU", "R_BTN_UP_PU",
        "J_DBG", "R_DBG_RX_PU", "R_DBG_ESPRX_PU",
        "H1", "H2", "H3", "H4",
        "FID_F1", "FID_F2", "FID_F3", "FID_B1", "FID_B2", "FID_B3",
        "TP_EPD_VCOM", "TP_GND1", "TP_VBAT_ADC", "TP_VBUS", "TP_VBAT", "TP_VSYS",
        "TP_3V3", "TP_0V86", "TP_2V5", "TP_3V3_PER", "TP_3V3_SD", "TP_3V3_TCH",
        "TP_3V3_WF", "TP_FL_AN", "TP_FL_WARM", "TP_EPD_VGH", "TP_EPD_VGL",
        "TP_EPD_1V8", "TP_I2C_SCL", "TP_I2C_SDA", "TP_SE0", "TP_PERIPH_EN",
        "TP_C5_USB_DN", "TP_C5_USB_DP",
    ]},
}


def draw_arch_block(ax, x, y, w, h, title, lines, fc="#EFF6FF", ec=C_NAVY, title_fc=C_NAVY):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.02,rounding_size=0.06", fc=fc, ec=ec, lw=1.05, zorder=5))
    ax.add_patch(Rectangle((x, y + h - 0.24), w, 0.24, fc=title_fc, ec=ec, lw=0.6, zorder=6))
    ax.text(x + w / 2, y + h - 0.12, title, ha="center", va="center", fontsize=5.8, fontweight="bold", color="#FFFFFF", zorder=7)
    ty = y + h - 0.36
    dy = min(0.145, (h - 0.32) / max(1, len(lines)))
    for ln in lines:
        ax.text(x + 0.08, ty, ln, ha="left", va="center", fontsize=4.9, color=C_DARK, zorder=7)
        ty -= dy


def draw_arrow(ax, x0, y0, x1, y1, color=C_NAVY, label="", label_off=(0, 0.06), lw=1.05, bi=False):
    style = "<|-|>" if bi else "-|>"
    ax.annotate(
        "", xy=(x1, y1), xytext=(x0, y0),
        arrowprops=dict(arrowstyle=style, color=color, lw=lw, mutation_scale=8.5, shrinkA=0, shrinkB=0),
        zorder=9,
    )
    if label:
        mx, my = (x0 + x1) / 2 + label_off[0], (y0 + y1) / 2 + label_off[1]
        ax.text(mx, my, label, ha="center", va="center", fontsize=4.7, fontweight="bold", color=color,
                bbox=dict(fc="#FFFFFF", ec="none", pad=0.3, alpha=0.9), zorder=11)


def render_bao1x_sheet1(ctx, pdf):
    fig, ax = new_sheet(ctx, 1, BAO1X_SHEET_TITLES[0])

    # Top Zone: Hierarchical Power Tree & Signal Architecture
    draw_zone(ax, 0.62, 4.95, 15.76, 5.10, "SYSTEM ARCHITECTURE & POWER DISTRIBUTION TREE (BAOINK-X4P REV K)", accent=C_NAVY)

    # Power Chain (Left -> Center-Top)
    draw_arch_block(ax, 0.85, 8.35, 2.30, 1.32, "USB-C POGO & BATTERY", [
        "J_POGO_FPC: VBUS 5V, D+/D-, CC1/2",
        "F_VBUS 1.5A PTC + SMF7.5A TVS",
        "J_BAT: 1S HV-LiPo 4.35V 1100mAh",
        "F_BAT 1.5A + Q_BAT_REV SI2301 RPP",
        "U_GAUGE CW2017BAAD (I2C 0x63)",
    ], fc="#FEF2F2", ec=C_WIRE_PWR, title_fc=C_WIRE_PWR)

    draw_arch_block(ax, 3.65, 8.35, 2.40, 1.32, "U_CHG: BQ25185DLHR (SH 3)", [
        "4.35V HV-LiPo Linear Charger",
        "Dynamic Power Path (VSYS 3.0-4.5V)",
        "I_CHG=500mA (R_ISET 1.0k), 1.1A ILIM",
        "Ship/Bat-only Iq = 4.0 uA",
        "STAT1/STAT2 -> PF4 / PA5",
    ], fc="#FEF2F2", ec=C_WIRE_PWR, title_fc=C_WIRE_PWR)

    draw_arch_block(ax, 6.55, 8.35, 2.55, 1.32, "DUAL BUCKS: 2x TPS62825 (SH 3)", [
        "U_BUCK3V3: VSYS -> VDD_3V3 (2A)",
        "  0.47uH, 453k/100k, PSM Iq = 4 uA",
        "U_BUCK0V86: VSYS -> VDD_0V86_BAO",
        "  0.859V Core, 43.2k/100k, PSM 4 uA",
        "Always-On Core/IO Power Rails",
    ], fc="#FEF2F2", ec=C_WIRE_PWR, title_fc=C_WIRE_PWR)

    draw_arch_block(ax, 9.60, 8.35, 3.10, 1.32, "4x TPS22919DCKR LOAD SWITCHES (SH 3)", [
        "U_PERIPH_SW (PA2) -> VDD_3V3_PERIPH (EPD)",
        "U_SD_SW (PC9) -> VDD_3V3_SD (microSD)",
        "U_TOUCH_SW (PB0) -> VDD_3V3_TOUCH (GT911)",
        "U_WIFI_SW (PB15) -> VDD_3V3_WIFI_SW (C5)",
        "4x 1.0k POR Pull-Downs (0.00 uA sleep)",
    ], fc="#FFF7ED", ec="#C2410C", title_fc="#C2410C")

    draw_arch_block(ax, 13.15, 8.35, 3.00, 1.32, "HV BOOST & FRONTLIGHT (SH 5)", [
        "EPD +/-20V: L_EPD 47uH + AO3422",
        "  +20V VGH & -20V VGL Charge Pump",
        "Dual TPS61165DRVR (Cool + Warm)",
        "Q_FL_PWR SI2301 High-Side VSYS Gate",
        "10R ISET -> 20mA/ch PWM Dimming",
    ], fc="#FFFBEB", ec="#B45309", title_fc="#B45309")

    draw_arrow(ax, 3.15, 9.02, 3.65, 9.02, C_WIRE_PWR, "VBUS/VBAT", (0, 0.12))
    draw_arrow(ax, 6.05, 9.02, 6.55, 9.02, C_WIRE_PWR, "VSYS", (0, 0.12))
    draw_arrow(ax, 9.10, 9.02, 9.60, 9.02, C_WIRE_PWR, "3.3V", (0, 0.12))
    draw_arrow(ax, 6.05, 8.55, 13.15, 8.55, C_WIRE_PWR, "", (0, 0), lw=0.8)

    # Core SoC + Co-Processor + Peripherals (Bottom row inside architecture zone)
    draw_arch_block(ax, 0.85, 5.20, 3.25, 2.45, "U1: BAOCHIP-1X WLCSP-71 (SH 2)", [
        "RV32IMAC + BIO Coprocessor (0.86V Core)",
        "Y1: 48.000 MHz (10ppm) + Y2: 32.768 kHz",
        "FB_ANA 600R -> VDD_3V3_BAO_ANA",
        "USB 2.0 via U5 EMS4000RSW SE0 Switch",
        "SPI EPD (PC0-4), SPI microSD (PC7-12)",
        "I2C0 400kHz (PB11/12): Gauge + Touch",
        "Wi-Fi SPI (PB4-7), UART (PA3/4), Wake PF0-6",
        "Dabao PowerDown + Y2 AON RTC = 500 uA",
    ], fc="#FFFDF5", ec=C_NAVY, title_fc=C_NAVY)

    draw_arch_block(ax, 4.95, 5.20, 2.75, 2.45, "2x SN74AXC4T774 Ioff BRIDGE (SH 4)", [
        "Zero-Backfeed VCCA=3V3 / VCCB=WIFI",
        "U_WIFI_LVL1: 4-Wire SPI (CLK/MOSI/MISO/CS)",
        "U_WIFI_LVL2: 1Mbps UART TX/RX + HS + DR",
        "R_LVL_TX_SER 470R + R_C5_TX_DAMP 470R",
        "Q_WIFI_ISO1: CHIP_PU Iso + PF1 Wake",
        "Q_ESP_UART_ISO / Q_ESP_DBG_ISO (J_DBG)",
        "VCCB=0V -> True Hi-Z Ioff (1.0 uA total)",
    ], fc="#EFF6FF", ec="#1D4ED8", title_fc="#1D4ED8")

    draw_arch_block(ax, 8.55, 5.20, 3.25, 2.45, "U_WIFI: ESP32-C5HF4-V1.2 (SH 4)", [
        "Dual-Band Wi-Fi 6 (2.4 & 5 GHz) + BLE 5",
        "4MB In-Package Flash (QFN-48, 49 pins)",
        "Y4: 48 MHz + L_Y4_24N | Y_C5_32K: 32.768kHz",
        "FB_RF 120R 1.5A -> VDD_3V3_WIFI",
        "RF 50R CPWG C-L-C Pi-Match (2.4nH / 1.5nH)",
        "ANT1: Johanson 2450AD46A5400001E",
        "ANT1 Plane Keepout: 3.06 mm verified",
    ], fc="#F5F3FF", ec="#6D28D9", title_fc="#6D28D9")

    draw_arch_block(ax, 12.60, 5.20, 3.55, 2.45, "PERIPHERALS, I/O & UI (SH 5-7)", [
        "J_EPD: 24p FPC E-Paper (SPI + 27R Term)",
        "J_FL: 6p FPC Dual Cool/Warm Frontlight",
        "J_TOUCH: 6p FPC GT911 + Q_I2C_TCH 0V Iso",
        "J_SD: DM3NW-SF-PEJ microSD + TPD4E05U06",
        "5x EVQP7A01P Buttons + ESD Protection",
        "J_DBG: 10p AON Debug (DUART + UART2 + C5)",
        "24x Test Points, 4x M1.4 PTH, 6x Fiducials",
    ], fc="#F0FDF4", ec="#15803D", title_fc="#15803D")

    draw_arrow(ax, 4.10, 6.45, 4.95, 6.45, C_WIRE_BUS, "SPI+UART", (0, 0.14), bi=True)
    draw_arrow(ax, 7.70, 6.45, 8.55, 6.45, C_WIRE_BUS, "Ioff Iso", (0, 0.14), bi=True)
    draw_arrow(ax, 11.80, 6.45, 12.60, 6.45, C_WIRE_SIG, "C5/DBG", (0, 0.14), bi=True)
    # Baochip -> Peripherals bus arrow along bottom
    draw_wire(ax, [(2.50, 5.20), (2.50, 5.04), (14.35, 5.04), (14.35, 5.20)], color=C_WIRE_SIG, lw=1.0)
    draw_net_label(ax, 8.40, 5.05, "EPD SPI · microSD SPI · I2C0 400kHz · FL PWM · Buttons/Wake", color=C_WIRE_SIG, va="bottom", fs=4.9, bold=True)

    # Bottom-Left: Deep Sleep Power Budget Table (live from thermal_power_budget.json)
    ds = ctx.tpb.get("power_modes_ma", {}).get("deep_sleep_uA", {})
    draw_zone(ax, 0.62, 0.62, 5.70, 4.15, "DEEP SLEEP CURRENT BUDGET (1100 mAh HV-LiPo)", accent=C_WIRE_PWR)
    sleep_rows = [
        ["Baochip-1x PowerDown + Y2 32kHz RTC", f"{ds.get('Baochip1x_Dabao_PowerDown_PMU_PDAR_with_Y2_AO_RTC', 500.0):.2f} µA"],
        ["BQ25185DLHR Charger (Bat-Only Mode)", f"{ds.get('BQ25185DLHR_bat_only', 4.0):.2f} µA"],
        ["TPS62825DMQR 3.3V Buck (PSM Iq)", f"{ds.get('TPS62825DMQR_3V3_PSM', 4.0):.2f} µA"],
        ["TPS62825DMQR 0.86V Core Buck (PSM Iq)", f"{ds.get('TPS62825DMQR_0V86_PSM_ON_BUCK_EN', 4.0):.2f} µA"],
        ["CW2017BAAD Fuel Gauge (Sleep)", f"{ds.get('CW2017BAAD_sleep', 0.6):.2f} µA"],
        ["4x TPS22919DCKR Switches (Gated OFF)", f"{ds.get('4x_TPS22919DCKR_PERIPH_SD_TOUCH_WIFI_gated_off', 0.4):.2f} µA"],
        ["4x 1.0kΩ POR PDs (PA2/PC9/PB0/PB15=0V)", f"{ds.get('4x_R_EN_PD_1k0_all_rails_off_PA2_PC9_PB0_PB15_0V', 0.0):.2f} µA"],
        ["2x SN74AXC4T774 Ioff (VCCB=0V Hi-Z)", f"{ds.get('2x_SN74AXC4T774RSVR_Ioff_VCCB_0V_and_71k_PD_at_0V', 1.0):.2f} µA"],
        ["PESD5V0S1BA + Q_VSENSE + Q_FL_PWR Off", "0.07 µA"],
        ["Pull-Ups & Leakage Design Margin", f"{ds.get('pullups_and_leakage_margin', 5.68):.2f} µA"],
        ["TOTAL DEEP SLEEP (88.2 Days Standby)", f"{ds.get('total_deep_sleep_uA', 519.75):.2f} µA"],
        ["Target Budget / Headroom Margin", f"{ds.get('target_budget_uA', 600.0):.0f} µA (+{ds.get('margin_uA', 80.25):.2f} µA)"],
    ]
    draw_table(ax, 0.78, 4.46, [4.05, 1.32], ["Subsystem / Contributor", "Current"], sleep_rows, row_h=0.28, hdr_h=0.26, fs=5.0, col_aligns=["left", "right"])

    # Bottom-Middle: Sheet Index Table (x=6.52..11.45)
    draw_zone(ax, 6.50, 0.62, 5.05, 4.15, "SCHEMATIC SHEET INDEX (8 SHEETS)", accent=C_NAVY)
    idx_rows = []
    for i, st in enumerate(BAO1X_SHEET_TITLES, 1):
        cnt = sum(1 for s in ctx.sheet_map.values() if s == i)
        cnt_str = str(cnt) if cnt > 0 else "Ref"
        idx_rows.append([f"SH {i}", st, cnt_str])
    draw_table(ax, 6.62, 4.46, [0.46, 3.88, 0.46], ["Sheet", "Drawing Title", "Parts"], idx_rows, row_h=0.36, hdr_h=0.26, fs=4.1, col_aligns=["center", "left", "center"])

    # Bottom-Right above Title Block: Board Mechanical & Stackup Spec (x=11.72..16.38, y=1.80..4.77)
    z = ctx.tpb.get("z_stack_mm", {})
    bmeta = ctx.netlist["board"]
    draw_note_box(
        ax, 11.72, 1.85, 4.66, 2.92,
        "PCB MECHANICAL, STACKUP & Z-HEIGHT BUDGET",
        [
            f"Board Outline: {bmeta.get('width_mm')} x {bmeta.get('height_mm')} mm (Custom E-Reader Contour)",
            f"Stackup: {bmeta.get('stackup_code')} ({bmeta.get('stackup_nominal_mm')} mm nom / 0.8 mm)",
            f"Component Count: {len(ctx.phys_comps)} Physical Parts · {sum(len(c['pins']) for c in ctx.phys_comps.values())} Pins · {len(ctx.netlist['nets'])} Nets",
            f"F.Cu Tallest: {z.get('fcu_tallest', 'C_B33_OUT1 (1.45 mm)')}",
            f"B.Cu Tallest: {z.get('bcu_tallest', 'R_Y1 (0.40 mm)')}",
            f"Worst-Case Z-Stack: {z.get('z_wc_mm', 5.80)} mm vs {z.get('enclosure_limit_mm', 5.95)} mm Limit (+{z.get('wc_margin_mm', 0.15)} mm)",
            f"Battery: {ctx.tpb.get('battery',{}).get('model','TW 236257')} 1S HV-LiPo 4.35V 1100 mAh (4.18 Wh)",
            "RF Keepout: ANT1 3.06 mm Plane Clearance · 50Ω CPWG",
            "Wi-Fi 6 iTWT Active Push Standby: 4.19 mA (10.9 days)",
        ],
        style="info",
    )

    pdf.savefig(fig)
    plt.close(fig)


def render_bao1x_sheet2(ctx, pdf):
    fig, ax = new_sheet(ctx, 2, BAO1X_SHEET_TITLES[1])
    u1 = ctx.comp("U1")
    u1_by_num = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in u1["pins"]}

    # Verify exact 3-way split of ALL 71 balls of U1
    u1a_left = ["A3", "H4", "B7", "C7", "A4", "E7", "F7", "E6", "C1", "B2", "C3", "C5", "D4", "F5", "D5"]
    u1a_right = ["H1", "H2", None, "B3", "B4", None, "A2", "B1", None, "H5", "E5", "D3"]

    u1b_left = ["F9", "G9", "H9", "H8", "E8", "D2", "C2", None, "H7", "H6", "F1", "E1", "G1", "H3"]
    u1b_right = ["C6", "F2", "F8", "F3", "G3", "C4", "F6", "D7", None, "E3", "F4", "D1"]

    u1c_left = ["A6", "A5", "B5", "B6", "B8", "C8", "D8", "G6", None, "D6", "A9", "A8", "A7"]
    u1c_right = ["B9", "C9", "D9", "E9", None, "E2", "E4", "G4", "G2", "G5", "G7", "G8"]

    # Zone A (Left): U1A Power, Clocks, USB, Reset + Y1/Y2/FB_ANA/U5
    draw_zone(ax, 0.62, 2.35, 6.90, 7.68, "U1A: BAOCHIP-1X POWER, CLOCKS, RESET & USB SE0", accent=C_NAVY)

    lp_a = [u1_by_num[k] if k else None for k in u1a_left]
    rp_a = [u1_by_num[k] if k else None for k in u1a_right]
    c_u1a = draw_ic(ctx, ax, 2.15, 5.25, 1.85, 4.30, "U1", "BAOCHIP-1X", "WLCSP-71 (Power/Clk)",
                    left_pins=lp_a, right_pins=rp_a, unit_tag="A", pin_fs=4.9, num_fs=4.5)

    # Terminate U1A left pins cleanly (power + FB_ANA + GND)
    for k in u1a_left:
        if k is None:
            continue
        px, py = c_u1a[k]
        pnet = u1_by_num[k][2]
        if k == "H4":
            # Wire V3.3RR -> FB_ANA -> VDD_3V3
            fb2, fb1 = draw_inductor(ctx, ax, px - 0.55, py, "FB_ANA", orient="H", length=0.46, is_ferrite=True, fs=4.5)
            draw_wire(ax, [(px, py), fb1], color=C_WIRE_PWR, lw=0.95)
            draw_pwr(ax, fb2[0], fb2[1], "VDD_3V3", stub=0.14, direction="LEFT", fs=4.7)
            draw_net_label(ax, (px + fb1[0]) / 2, py + 0.04, "ANA", color=C_WIRE_PWR, fs=4.2)
        elif is_gnd(pnet):
            draw_gnd(ax, px, py, stub=0.12, direction="LEFT")
        else:
            draw_pwr(ax, px, py, pnet, stub=0.14, direction="LEFT", fs=4.6)

    # Wire Y1 (48 MHz) + R_Y1 + C_Y1_1/2 directly to H1/H2!
    x48i = c_u1a["H1"]
    x48o = c_u1a["H2"]
    y1_cx = x48i[0] + 1.35
    y1_cy = (x48i[1] + x48o[1]) / 2
    yp1, yp2 = draw_xtal(ctx, ax, y1_cx, y1_cy, "Y1", fs=4.7)
    # R_Y1 parallel across Y1
    ry1, ry2 = draw_resistor(ctx, ax, y1_cx, y1_cy + 0.42, "R_Y1", orient="H", length=0.44, label_pos="TOP_ONLY", fs=4.4)
    # Connect H1 -> left side of Y1, R_Y1, C_Y1_1
    lx1 = yp1[0] - 0.25
    rx1 = yp2[0] + 0.25
    draw_wire(ax, [x48i, (lx1, x48i[1]), (lx1, y1_cy), yp1], color=C_WIRE_SIG, lw=0.85)
    draw_wire(ax, [(lx1, y1_cy), (lx1, ry1[1]), ry1], color=C_WIRE_SIG, lw=0.8)
    draw_junc(ax, lx1, y1_cy, C_WIRE_SIG)
    draw_wire(ax, [x48o, (x48o[0] + 0.28, x48o[1]), (x48o[0] + 0.28, y1_cy - 0.50), (rx1, y1_cy - 0.50), (rx1, y1_cy), yp2], color=C_WIRE_SIG, lw=0.85)
    draw_wire(ax, [(rx1, y1_cy), (rx1, ry2[1]), ry2], color=C_WIRE_SIG, lw=0.8)
    draw_junc(ax, rx1, y1_cy, C_WIRE_SIG)
    # Load caps C_Y1_1, C_Y1_2
    cy1a, cy1b = draw_capacitor(ctx, ax, lx1, y1_cy - 0.72, "C_Y1_1", orient="V", length=0.30, label_pos="LEFT", fs=4.3)
    draw_wire(ax, [(lx1, y1_cy), cy1a], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, cy1b[0], cy1b[1], stub=0.07)
    cy2a, cy2b = draw_capacitor(ctx, ax, rx1, y1_cy - 0.72, "C_Y1_2", orient="V", length=0.30, label_pos="RIGHT", fs=4.3)
    draw_wire(ax, [(rx1, y1_cy - 0.50), cy2a], color=C_WIRE_SIG, lw=0.8)
    draw_junc(ax, rx1, y1_cy - 0.50, C_WIRE_SIG)
    draw_gnd(ax, cy2b[0], cy2b[1], stub=0.07)

    # Wire Y2 (32.768 kHz) + C_Y2_1/2 directly to B3/B4!
    x32i = c_u1a["B3"]
    x32o = c_u1a["B4"]
    y2_cx = x32i[0] + 1.55
    y2_cy = (x32i[1] + x32o[1]) / 2
    y2p1, y2p2 = draw_xtal(ctx, ax, y2_cx, y2_cy, "Y2", fs=4.7)
    lx2 = y2p1[0] - 0.22
    rx2 = y2p2[0] + 0.22
    draw_wire(ax, [x32i, (lx2, x32i[1]), (lx2, y2_cy), y2p1], color=C_WIRE_SIG, lw=0.85)
    draw_wire(ax, [x32o, (x32o[0] + 0.28, x32o[1]), (x32o[0] + 0.28, y2_cy - 0.36), (rx2, y2_cy - 0.36), (rx2, y2_cy), y2p2], color=C_WIRE_SIG, lw=0.85)
    c32a, c32b = draw_capacitor(ctx, ax, lx2, y2_cy - 0.58, "C_Y2_1", orient="V", length=0.28, label_pos="LEFT", fs=4.3)
    draw_wire(ax, [(lx2, y2_cy), c32a], color=C_WIRE_SIG, lw=0.8)
    draw_junc(ax, lx2, y2_cy, C_WIRE_SIG)
    draw_gnd(ax, c32b[0], c32b[1], stub=0.06)
    c32c, c32d = draw_capacitor(ctx, ax, rx2, y2_cy - 0.58, "C_Y2_2", orient="V", length=0.28, label_pos="RIGHT", fs=4.3)
    draw_wire(ax, [(rx2, y2_cy - 0.36), c32c], color=C_WIRE_SIG, lw=0.8)
    draw_junc(ax, rx2, y2_cy - 0.36, C_WIRE_SIG)
    draw_gnd(ax, c32d[0], c32d[1], stub=0.06)

    # USB D+/D- -> Flag to U5 right below!
    for k in ("A2", "B1"):
        terminate_pin(ctx, ax, c_u1a[k][0], c_u1a[k][1], u1_by_num[k][2], 2, side="RIGHT", stub=0.14, fs=4.7)

    # AORSTn (H5) wired to R_RST_PU, C_RST, R_RST_LIM -> SW_RST_NODE (shifted right clear of USBC_N!)
    ax_r = c_u1a["H5"]
    r_j1 = (ax_r[0] + 1.05, ax_r[1])
    r_j2 = (ax_r[0] + 1.62, ax_r[1])
    draw_wire(ax, [ax_r, r_j2], color=C_WIRE_SIG, lw=0.85)
    draw_pull_res(ctx, ax, r_j1[0], r_j1[1], "R_RST_PU", "VDD_3V3", direction="UP", fs=4.2)
    cr1, cr2 = draw_capacitor(ctx, ax, r_j2[0], r_j2[1] + 0.34, "C_RST", orient="V", length=0.26, label_pos="RIGHT", fs=4.1)
    draw_junc(ax, r_j2[0], r_j2[1], C_WIRE_SIG)
    draw_wire(ax, [r_j2, cr2], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, cr1[0], cr1[1], stub=0.06, direction="RIGHT")
    rl1, rl2 = draw_resistor(ctx, ax, r_j2[0] + 0.44, r_j2[1], "R_RST_LIM", orient="H", length=0.40, label_pos="TOP", fs=4.2)
    draw_wire(ax, [r_j2, rl1], color=C_WIRE_SIG, lw=0.85)
    draw_flag(ax, rl2[0], rl2[1], "SW_RST_NODE", dest_sheets=ctx.dest_sheets("SW_RST_NODE", 2), side="RIGHT", stub=0.08, fs=4.3)

    # XRSTn (E5) wired to R_XRST_PU + C_XRST
    xr = c_u1a["E5"]
    xr_j = (xr[0] + 1.15, xr[1])
    draw_wire(ax, [xr, xr_j], color=C_WIRE_SIG, lw=0.85)
    cx1, cx2 = draw_capacitor(ctx, ax, xr_j[0], xr_j[1] - 0.30, "C_XRST", orient="V", length=0.26, label_pos="RIGHT", fs=4.1)
    draw_junc(ax, xr_j[0], xr_j[1], C_WIRE_SIG)
    draw_wire(ax, [xr_j, cx1], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, cx2[0], cx2[1], stub=0.06)
    rxp1, rxp2 = draw_resistor(ctx, ax, xr_j[0] + 0.46, xr_j[1], "R_XRST_PU", orient="H", length=0.40, label_pos="TOP", fs=4.2)
    draw_wire(ax, [xr_j, rxp1], color=C_WIRE_SIG, lw=0.8)
    draw_pwr(ax, rxp2[0], rxp2[1], "VDD_3V3", stub=0.10, direction="RIGHT", fs=4.4)

    # DUART (D3)
    terminate_pin(ctx, ax, c_u1a["D3"][0], c_u1a["D3"][1], u1_by_num["D3"][2], 2, side="RIGHT", stub=0.14, fs=4.7)

    # U5 (EMS4000RSW USB SE0 Switch) in bottom-left of Zone A
    u5 = ctx.comp("U5")
    u5p = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in u5["pins"]}
    c_u5 = draw_ic(
        ctx, ax, 2.25, 2.75, 1.55, 1.65, "U5", "EMS4000RSW", "USB SE0 Mux",
        left_pins=[u5p["1"], u5p["2"], u5p["9"], u5p["8"], u5p["3"]],
        right_pins=[u5p["7"], u5p["6"], u5p["10"], u5p["5"], u5p["4"]],
        pin_fs=4.8, num_fs=4.5,
    )
    for pn in ("1", "2"):
        terminate_pin(ctx, ax, c_u5[pn][0], c_u5[pn][1], u5p[pn][2], 2, side="LEFT", stub=0.12, fs=4.6)
    # U5 VDD + C_U5 (well left of EN#!)
    u5v = c_u5["9"]
    draw_wire(ax, [u5v, (u5v[0] - 0.65, u5v[1])], color=C_WIRE_PWR, lw=0.9)
    draw_junc(ax, u5v[0] - 0.65, u5v[1], C_WIRE_PWR)
    draw_pwr(ax, u5v[0] - 0.65, u5v[1], "VDD_3V3", stub=0.14, direction="LEFT", fs=4.6)
    cu5a, cu5b = draw_capacitor(ctx, ax, u5v[0] - 0.65, u5v[1] - 0.34, "C_U5", orient="V", length=0.28, label_pos="LEFT", fs=4.2)
    draw_wire(ax, [(u5v[0] - 0.65, u5v[1]), cu5a], color=C_WIRE_PWR, lw=0.8)
    draw_gnd(ax, cu5b[0], cu5b[1], stub=0.06)
    draw_gnd(ax, c_u5["8"][0], c_u5["8"][1], stub=0.10, direction="LEFT")
    draw_gnd(ax, c_u5["3"][0], c_u5["3"][1], stub=0.10, direction="LEFT")
    for pn in ("7", "6"):
        terminate_pin(ctx, ax, c_u5[pn][0], c_u5[pn][1], u5p[pn][2], 2, side="RIGHT", stub=0.12, fs=4.6)
    for pn in ("5", "4"):
        draw_gnd(ax, c_u5[pn][0], c_u5[pn][1], stub=0.10, direction="RIGHT")
    # U5 pin 10 SEL = USB_SE0_PROG_N -> R_PROG_PU (shifted past USBC_P/N flags!) + R_PROG_LIM -> SW_PROG_NODE
    s10 = c_u5["10"]
    sj = (s10[0] + 1.10, s10[1])
    draw_wire(ax, [s10, sj], color=C_WIRE_SIG, lw=0.85)
    draw_pull_res(ctx, ax, sj[0], sj[1], "R_PROG_PU", "VDD_3V3", direction="UP", fs=4.2)
    rp1, rp2 = draw_resistor(ctx, ax, sj[0] + 0.48, sj[1], "R_PROG_LIM", orient="H", length=0.40, label_pos="TOP", fs=4.2)
    draw_wire(ax, [sj, rp1], color=C_WIRE_SIG, lw=0.85)
    draw_flag(ax, rp2[0], rp2[1], "SW_PROG_NODE", dest_sheets=ctx.dest_sheets("SW_PROG_NODE", 2), side="RIGHT", stub=0.08, fs=4.4)
    draw_net_label(ax, s10[0] + 0.52, s10[1] - 0.05, "USB_SE0_PROG_N", color=C_WIRE_SIG, va="top", fs=4.2)

    # Bottom-Left Decoupling Bank (y=0.62..2.22)
    draw_zone(ax, 0.62, 0.62, 10.90, 1.58, "BAOCHIP-1X CORE, ANALOG & I/O DECOUPLING CAPACITOR BANK", accent=C_WIRE_PWR)
    draw_decoupling_bank(ctx, ax, 1.15, 1.26, "VDD_3V3", ["C_BAO_3V3_1", "C_BAO_3V3_3"], spacing=1.05, title="3.3V Digital IO")
    draw_decoupling_bank(ctx, ax, 3.65, 1.26, "VDD_3V3_BAO_ANA", ["C_BAO_3V3_2", "C_BAO_ANA_HF"], spacing=1.15, title="3.3V Analog (Post-FB)")
    draw_decoupling_bank(ctx, ax, 6.25, 1.26, "VDD_0V86_BAO", ["C_BAO_0V86_1", "C_BAO_0V86_2"], spacing=1.15, title="0.86V Core")
    draw_decoupling_bank(ctx, ax, 8.75, 1.26, "VDD_2V5_BAO_INT", ["C_BAO_2V5"], spacing=1.0, title="2.5V Int")
    draw_decoupling_bank(ctx, ax, 10.20, 1.26, "VDD_BAO_AO", ["C_BAO_VDDAO"], spacing=1.0, title="AON LDO")

    # Zone B (Middle-Right): U1B EPD, microSD, Touch, ADC & Power Control
    draw_zone(ax, 7.72, 2.35, 4.22, 7.68, "U1B: EPD, microSD, TOUCH & PA0-PA7", accent=C_NAVY)
    lp_b = [u1_by_num[k] if k else None for k in u1b_left]
    rp_b = [u1_by_num[k] if k else None for k in u1b_right]
    c_u1b = draw_ic(ctx, ax, 9.15, 2.85, 1.38, 6.75, "U1", "BAOCHIP-1X", "GPIO PC/PA",
                    left_pins=lp_b, right_pins=rp_b, unit_tag="B", pin_fs=4.9, num_fs=4.5)
    for k in u1b_left:
        if k:
            terminate_pin(ctx, ax, c_u1b[k][0], c_u1b[k][1], u1_by_num[k][2], 2, side="LEFT", stub=0.10, fs=4.5)
    for k in u1b_right:
        if k:
            terminate_pin(ctx, ax, c_u1b[k][0], c_u1b[k][1], u1_by_num[k][2], 2, side="RIGHT", stub=0.10, fs=4.5)

    # Zone C (Far Right): U1C Wi-Fi SPI, Frontlight PWM, I2C0, Debug UART, Wake PF0-PF6
    draw_zone(ax, 12.14, 2.35, 4.24, 7.68, "U1C: WI-FI SPI, I2C0, UART & WAKE PF0-6", accent=C_NAVY)
    lp_c = [u1_by_num[k] if k else None for k in u1c_left]
    rp_c = [u1_by_num[k] if k else None for k in u1c_right]
    c_u1c = draw_ic(ctx, ax, 13.55, 2.85, 1.38, 6.75, "U1", "BAOCHIP-1X", "GPIO PB/PF",
                    left_pins=lp_c, right_pins=rp_c, unit_tag="C", pin_fs=4.9, num_fs=4.5)
    for k in u1c_left:
        if k:
            terminate_pin(ctx, ax, c_u1c[k][0], c_u1c[k][1], u1_by_num[k][2], 2, side="LEFT", stub=0.10, fs=4.5)
    for k in u1c_right:
        if k:
            terminate_pin(ctx, ax, c_u1c[k][0], c_u1c[k][1], u1_by_num[k][2], 2, side="RIGHT", stub=0.10, fs=4.5)

    pdf.savefig(fig)
    plt.close(fig)


def render_bao1x_sheet3(ctx, pdf):
    fig, ax = new_sheet(ctx, 3, BAO1X_SHEET_TITLES[2])

    # ZONE A (Top-Left): VBUS/VBAT Input Protection & BQ25185DLHR Charger
    draw_zone(ax, 0.62, 5.45, 7.60, 4.58, "POWER INPUT PROTECTION & BQ25185DLHR 4.35V HV-LiPo CHARGER", accent=C_WIRE_PWR)

    # VBUS input chain: VBUS_RAW -> F_VBUS -> VBUS_5V (+ D_TVS_VBUS, C_CHG_IN, C_VBUS_HF) -> U_CHG IN
    vbus_y = 9.15
    draw_flag(ax, 1.48, vbus_y, "VBUS_RAW", dest_sheets=ctx.dest_sheets("VBUS_RAW", 3), side="LEFT", stub=0.06, fs=4.6)
    fv1, fv2 = draw_fuse(ctx, ax, 1.85, vbus_y, "F_VBUS", length=0.46, fs=4.6)
    draw_wire(ax, [(1.48, vbus_y), fv1], color=C_WIRE_PWR, lw=1.05)

    # VBUS_5V bus to U_CHG Pin 10
    v5_x1, v5_x2, v5_x3 = 2.45, 3.05, 3.65
    draw_wire(ax, [fv2, (4.30, vbus_y)], color=C_WIRE_PWR, lw=1.05)
    draw_net_label(ax, 2.75, vbus_y + 0.08, "VBUS_5V", color=C_WIRE_PWR, fs=4.8, bold=True)
    # D_TVS_VBUS, C_CHG_IN, C_VBUS_HF to GND
    da, dk = draw_diode(ctx, ax, v5_x1, vbus_y - 0.42, "D_TVS_VBUS", orient="U", kind="tvs", length=0.38, label_pos="LEFT", fs=4.3)
    draw_junc(ax, v5_x1, vbus_y, C_WIRE_PWR)
    draw_wire(ax, [(v5_x1, vbus_y), dk], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, da[0], da[1], stub=0.07)

    c1a, c1b = draw_capacitor(ctx, ax, v5_x2, vbus_y - 0.42, "C_CHG_IN", orient="V", length=0.34, label_pos="RIGHT", fs=4.3)
    draw_junc(ax, v5_x2, vbus_y, C_WIRE_PWR)
    draw_wire(ax, [(v5_x2, vbus_y), c1a], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, c1b[0], c1b[1], stub=0.07)

    c2a, c2b = draw_capacitor(ctx, ax, v5_x3, vbus_y - 0.42, "C_VBUS_HF", orient="V", length=0.34, label_pos="RIGHT", fs=4.3)
    draw_junc(ax, v5_x3, vbus_y, C_WIRE_PWR)
    draw_wire(ax, [(v5_x3, vbus_y), c2a], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, c2b[0], c2b[1], stub=0.07)

    # J_BAT + F_BAT + Q_BAT_REV (SI2301CDS RPP) + D_TVS_BAT + C_VBAT
    jbat = ctx.comp("J_BAT")
    jbp = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in jbat["pins"]}
    c_jbat = draw_ic(ctx, ax, 0.80, 6.20, 0.92, 1.30, "J_BAT", "BAT 3P", "1S HV-LiPo",
                     right_pins=[jbp["1"], jbp["2"], jbp["3"]], fill=C_CONN_FILL, pin_fs=4.7)
    draw_gnd(ax, c_jbat["3"][0], c_jbat["3"][1], stub=0.12, direction="RIGHT")
    # VBAT_RAW -> F_BAT -> Q_BAT_REV (D=VBAT_PROT, S=VBAT_1S, G=GND) -> VBAT_1S
    fb_p1, fb_p2 = draw_fuse(ctx, ax, 2.15, c_jbat["1"][1], "F_BAT", length=0.42, fs=4.5)
    draw_wire(ax, [c_jbat["1"], fb_p1], color=C_WIRE_PWR, lw=1.05)
    qrev = draw_mosfet(ctx, ax, 2.95, c_jbat["1"][1] - 0.05, "Q_BAT_REV", kind="PMOS", orient="H_PMOS", fs=4.3)
    draw_wire(ax, [fb_p2, (fb_p2[0] + 0.08, fb_p2[1]), (fb_p2[0] + 0.08, c_jbat["1"][1] - 0.42), (qrev["D"][0], c_jbat["1"][1] - 0.42), qrev["D"]], color=C_WIRE_PWR, lw=0.95)
    draw_gnd(ax, qrev["G"][0], qrev["G"][1], stub=0.08)
    vb_y = 7.72
    draw_wire(ax, [qrev["S"], (qrev["S"][0] - 0.06, qrev["S"][1]), (qrev["S"][0] - 0.06, vb_y), (4.30, vb_y)], color=C_WIRE_PWR, lw=1.05)
    draw_net_label(ax, 3.45, vb_y + 0.06, "VBAT_1S", color=C_WIRE_PWR, fs=4.7, bold=True)
    # D_TVS_BAT & C_VBAT cleanly spaced below vb_y
    dtb_a, dtb_k = draw_diode(ctx, ax, 3.45, 6.45, "D_TVS_BAT", orient="U", kind="tvs", length=0.34, label_pos="LEFT", fs=4.2)
    draw_wire(ax, [(3.45, vb_y), dtb_k], color=C_WIRE_PWR, lw=0.8)
    draw_junc(ax, 3.45, vb_y, C_WIRE_PWR)
    draw_gnd(ax, dtb_a[0], dtb_a[1], stub=0.06)
    cvb1, cvb2 = draw_capacitor(ctx, ax, 3.92, 6.45, "C_VBAT", orient="V", length=0.32, label_pos="RIGHT", fs=4.1)
    draw_wire(ax, [(3.92, vb_y), cvb1], color=C_WIRE_PWR, lw=0.8)
    draw_junc(ax, 3.92, vb_y, C_WIRE_PWR)
    draw_gnd(ax, cvb2[0], cvb2[1], stub=0.06)

    # U_CHG (BQ25185DLHR)
    uchg = ctx.comp("U_CHG")
    ucp = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in uchg["pins"]}
    c_chg = draw_ic(
        ctx, ax, 4.46, 6.10, 1.55, 3.35, "U_CHG", "BQ25185DLHR", "4.35V Charger",
        left_pins=[ucp["10"], None, ucp["2"], ucp["6"], ucp["4"], ucp["5"]],
        right_pins=[ucp["1"], None, ucp["9"], ucp["3"], ucp["7"], ucp["8"], ucp["11"]],
        pin_fs=4.9, num_fs=4.5,
    )
    # Connect IN (10), BAT (2), TS/MR (6), /CE (4), GND (5)
    draw_wire(ax, [(4.30, vbus_y), c_chg["10"]], color=C_WIRE_PWR, lw=1.05)
    draw_wire(ax, [(4.30, vb_y), (4.30, c_chg["2"][1]), c_chg["2"]], color=C_WIRE_PWR, lw=1.05)
    draw_wire(ax, [c_jbat["2"], (2.00, c_jbat["2"][1]), (2.00, 5.72), (4.20, 5.72), (4.20, c_chg["6"][1]), c_chg["6"]], color=C_WIRE_SIG, lw=0.8)
    draw_net_label(ax, 3.10, 5.74, "BAT_NTC", color=C_WIRE_SIG, fs=4.4)
    draw_gnd(ax, c_chg["4"][0], c_chg["4"][1], stub=0.10, direction="LEFT")
    draw_gnd(ax, c_chg["5"][0], c_chg["5"][1], stub=0.10, direction="LEFT")

    # Right side of U_CHG: SYS (1) + C_VSYS (shifted right clear of STAT1 PU!), STAT1/2 staggered!
    sys_p = c_chg["1"]
    draw_wire(ax, [sys_p, (sys_p[0] + 1.35, sys_p[1])], color=C_WIRE_PWR, lw=1.15)
    draw_pwr(ax, sys_p[0] + 1.35, sys_p[1], "VSYS", stub=0.14, direction="RIGHT", fs=5.0)
    csys1, csys2 = draw_capacitor(ctx, ax, sys_p[0] + 1.05, sys_p[1] - 0.36, "C_VSYS", orient="V", length=0.30, label_pos="RIGHT", fs=4.2)
    draw_junc(ax, sys_p[0] + 1.05, sys_p[1], C_WIRE_PWR)
    draw_wire(ax, [(sys_p[0] + 1.05, sys_p[1]), csys1], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, csys2[0], csys2[1], stub=0.06)

    for pn, rpu, joff in (("9", "R_CHG_STAT1_PU", 0.34), ("3", "R_CHG_STAT2_PU", 0.92)):
        sp = c_chg[pn]
        jx = sp[0] + joff
        draw_wire(ax, [sp, (jx, sp[1])], color=C_WIRE_SIG, lw=0.85)
        draw_junc(ax, jx, sp[1], C_WIRE_SIG)
        rp1, rp2 = draw_resistor(ctx, ax, jx, sp[1] + 0.28, rpu, orient="V", length=0.28, label_pos="RIGHT", fs=4.0)
        draw_wire(ax, [(jx, sp[1]), rp2], color=C_WIRE_SIG, lw=0.8)
        draw_pwr(ax, rp1[0], rp1[1], "VDD_3V3", stub=0.08, direction="UP", fs=4.2)
        ds = ctx.dest_sheets(ucp[pn][2], 3)
        draw_flag(ax, jx, sp[1], ucp[pn][2], dest_sheets=ds, side="RIGHT", stub=0.10, fs=4.3)

    for pn, rset, offx in (("7", "R_ILIM_VSET", 0.38), ("8", "R_ISET", 1.15)):
        rp = c_chg[pn]
        rx = rp[0] + offx
        draw_wire(ax, [rp, (rx, rp[1])], color=C_WIRE_SIG, lw=0.8)
        p1, p2 = draw_resistor(ctx, ax, rx, rp[1] - 0.32, rset, orient="V", length=0.34, label_pos="RIGHT", fs=4.3)
        draw_wire(ax, [(rx, rp[1]), p1], color=C_WIRE_SIG, lw=0.8)
        draw_gnd(ax, p2[0], p2[1], stub=0.06)
    draw_gnd(ax, c_chg["11"][0], c_chg["11"][1], stub=0.10, direction="RIGHT")

    # ZONE B (Top-Right): Dual Synchronous Bucks (U_BUCK3V3 & U_BUCK0V86)
    draw_zone(ax, 8.42, 5.45, 7.96, 4.58, "DUAL SYNCHRONOUS BUCK CONVERTERS (2x TPS62825DMQR, PSM 4 uA)", accent=C_WIRE_PWR)

    def draw_tps62825_block(bx, by, u_ref, l_ref, cin_ref, cout_refs, rtop, rbot, cff, vout_name, en_res=None):
        ub = ctx.comp(u_ref)
        ubp = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in ub["pins"]}
        cc = draw_ic(
            ctx, ax, bx, by, 1.35, 1.25, u_ref, "TPS62825DMQR", vout_name,
            left_pins=[ubp["6"], ubp["1"], ubp["4"]],
            right_pins=[ubp["5"], ubp["3"], ubp["2"]],
            pin_fs=4.8, num_fs=4.5,
        )
        # VIN + C_IN
        vx, vy = cc["6"]
        cx_in = vx - 0.38
        draw_wire(ax, [(vx, vy), (cx_in, vy)], color=C_WIRE_PWR, lw=1.0)
        draw_junc(ax, cx_in, vy, C_WIRE_PWR)
        draw_pwr(ax, cx_in, vy, "VSYS", stub=0.14, direction="UP", fs=4.8)
        ci1, ci2 = draw_capacitor(ctx, ax, cx_in, vy - 0.34, cin_ref, orient="V", length=0.30, label_pos="LEFT", fs=4.3)
        draw_wire(ax, [(cx_in, vy), ci1], color=C_WIRE_PWR, lw=0.85)
        draw_gnd(ax, ci2[0], ci2[1], stub=0.07)

        # EN
        ex, ey = cc["1"]
        if en_res:
            draw_wire(ax, [(ex, ey), (ex - 0.98, ey)], color=C_WIRE_SIG, lw=0.85)
            re1, re2 = draw_resistor(ctx, ax, ex - 0.98, ey + 0.30, en_res, orient="V", length=0.30, label_pos="LEFT", fs=4.2)
            draw_wire(ax, [(ex - 0.98, ey), re2], color=C_WIRE_SIG, lw=0.8)
            draw_pwr(ax, re1[0], re1[1], "VSYS", stub=0.09, direction="UP", fs=4.5)
            draw_net_label(ax, ex - 0.56, ey - 0.04, "BUCK_EN", color=C_WIRE_SIG, va="top", fs=4.2)
        else:
            draw_flag(ax, ex, ey, "BUCK_EN", dest_sheets=[], side="LEFT", stub=0.12, fs=4.5)

        draw_gnd(ax, cc["4"][0], cc["4"][1], stub=0.10, direction="LEFT")
        draw_nc(ax, cc["2"][0], cc["2"][1])

        # SW -> L -> VOUT rail -> Output caps + Feedback Divider + C_FF (generous horizontal clearance!)
        swx, swy = cc["5"]
        lp1, lp2 = draw_inductor(ctx, ax, swx + 0.42, swy, l_ref, orient="H", length=0.46, fs=4.5)
        draw_wire(ax, [(swx, swy), lp1], color=C_WIRE_PWR, lw=1.05)
        out_x = lp2[0] + 0.25
        fb_x = out_x + 1.38
        draw_wire(ax, [lp2, (fb_x + 0.72, swy)], color=C_WIRE_PWR, lw=1.10)
        draw_pwr(ax, fb_x + 0.72, swy, vout_name, stub=0.14, direction="RIGHT", fs=4.8)

        # Output Caps
        for i, coref in enumerate(cout_refs):
            cx = out_x + i * 0.55
            co1, co2 = draw_capacitor(ctx, ax, cx, swy - 0.38, coref, orient="V", length=0.30, label_pos="LEFT" if i == 0 else "RIGHT", fs=4.1)
            draw_junc(ax, cx, swy, C_WIRE_PWR)
            draw_wire(ax, [(cx, swy), co1], color=C_WIRE_PWR, lw=0.85)
            draw_gnd(ax, co2[0], co2[1], stub=0.06)

        # Feedback Divider: R_TOP (swy -> fb_y) + C_FF parallel + R_BOT (fb_y -> GND)
        fbx, fby = cc["3"]
        rt1, rt2 = draw_resistor(ctx, ax, fb_x, (swy + fby) / 2, rtop, orient="V", length=0.34, label_pos="LEFT", fs=4.2)
        draw_junc(ax, fb_x, swy, C_WIRE_PWR)
        draw_wire(ax, [(fb_x, swy), rt1], color=C_WIRE_PWR, lw=0.85)
        draw_wire(ax, [rt2, (fb_x, fby), (fbx, fby)], color=C_WIRE_SIG, lw=0.85)
        draw_junc(ax, fb_x, fby, C_WIRE_SIG)

        # C_FF parallel to R_TOP
        cff_x = fb_x + 0.56
        cf1, cf2 = draw_capacitor(ctx, ax, cff_x, (swy + fby) / 2, cff, orient="V", length=0.30, label_pos="RIGHT", fs=4.2)
        draw_junc(ax, cff_x, swy, C_WIRE_PWR)
        draw_wire(ax, [(cff_x, swy), cf1], color=C_WIRE_PWR, lw=0.8)
        draw_wire(ax, [cf2, (cff_x, fby), (fb_x, fby)], color=C_WIRE_SIG, lw=0.8)

        # R_BOT to GND
        rb1, rb2 = draw_resistor(ctx, ax, fb_x, fby - 0.34, rbot, orient="V", length=0.32, label_pos="RIGHT", fs=4.2)
        draw_wire(ax, [(fb_x, fby), rb1], color=C_WIRE_SIG, lw=0.85)
        draw_gnd(ax, rb2[0], rb2[1], stub=0.07)

    draw_tps62825_block(9.85, 8.20, "U_BUCK3V3", "L_B33", "C_B33_IN", ["C_B33_OUT1", "C_B33_OUT2"], "R_B33_TOP", "R_B33_BOT", "C_B33_FF", "VDD_3V3", en_res="R_BUCK_EN")
    draw_tps62825_block(9.85, 6.05, "U_BUCK0V86", "L_B086", "C_B086_IN", ["C_B086_OUT"], "R_B086_TOP", "R_B086_BOT", "C_B086_FF", "VDD_0V86_BAO", en_res=None)

    # ZONE C (Bottom-Left): 4x TPS22919DCKR Switched 3.3V Load Switches
    draw_zone(ax, 0.62, 0.62, 6.60, 4.65, "4x TPS22919DCKR SWITCHED 3.3V LOAD SWITCHES (1.0 kΩ POR PDs)", accent="#C2410C")
    draw_tps22919(ctx, ax, 1.95, 3.85, "U_PERIPH_SW", "R_PERIPH_EN_PD", 3, "TPS22919DCKR")
    draw_tps22919(ctx, ax, 5.20, 3.85, "U_SD_SW", "R_SD_EN_PD", 3, "TPS22919DCKR")
    draw_tps22919(ctx, ax, 1.95, 1.60, "U_TOUCH_SW", "R_TOUCH_EN_PD", 3, "TPS22919DCKR")
    c_wsw = draw_tps22919(ctx, ax, 5.20, 1.60, "U_WIFI_SW", "R_WIFI_EN_PD", 3, "TPS22919DCKR")
    # C_WIFI_SW on VDD_3V3_WIFI_SW output
    cw_x = c_wsw["6"][0] + 0.14
    cw_y = c_wsw["6"][1]
    cw1, cw2 = draw_capacitor(ctx, ax, cw_x + 0.24, cw_y - 0.56, "C_WIFI_SW", orient="V", length=0.30, label_pos="RIGHT", fs=4.3)
    draw_wire(ax, [(cw_x, cw_y), (cw_x + 0.24, cw_y), cw1], color=C_WIRE_PWR, lw=0.8)
    draw_gnd(ax, cw2[0], cw2[1], stub=0.06)

    # ZONE D (Bottom-Middle): VBAT ADC Sense & VBUS Wake + CW2017BAAD Fuel Gauge & I2C0 Pull-Ups
    draw_zone(ax, 7.42, 1.85, 8.96, 3.42, "VBAT SENSE, VBUS WAKE & CW2017BAAD FUEL GAUGE (I2C0 0x63)", accent=C_NAVY)

    # VBAT Sense & VBUS Wake (Left half of Zone D)
    draw_dual_fet(ctx, ax, 8.80, 3.70, "Q_PWR_NFET", 3, w=1.35, h=0.92, label_nets=True)
    # VBUS voltage divider R_VBUS_1 (VBUS_5V -> VBUS_GATE) + R_VBUS_2 (VBUS_GATE -> GND) + R_VBUS_PU (USB_VBUS_WAKE_N -> VDD_3V3)
    rv1a, rv1b = draw_resistor(ctx, ax, 7.82, 4.42, "R_VBUS_1", orient="V", length=0.32, label_pos="RIGHT", fs=4.2)
    draw_pwr(ax, rv1a[0], rv1a[1], "VBUS_5V", stub=0.09, direction="UP", fs=4.5)
    rv2a, rv2b = draw_resistor(ctx, ax, 7.82, 3.92, "R_VBUS_2", orient="V", length=0.32, label_pos="RIGHT", fs=4.2)
    draw_wire(ax, [rv1b, rv2a], color=C_WIRE_SIG, lw=0.8)
    draw_net_label(ax, 7.82, (rv1b[1] + rv2a[1]) / 2, "VBUS_GATE", color=C_WIRE_SIG, ha="left", va="center", fs=4.2)
    draw_gnd(ax, rv2b[0], rv2b[1], stub=0.07)

    # R_VBUS_PU + R_VSENSE_PU + R_VSENSE_HPU
    for rx, ry, rref, rail, netn in (
        (11.15, 4.42, "R_VBUS_PU", "VDD_3V3", "USB_VBUS_WAKE_N"),
        (11.15, 3.65, "R_VSENSE_PU", "VDD_3V3", "VBAT_SENSE_EN_N"),
        (7.82, 2.75, "R_VSENSE_HPU", "VBAT_1S", "VSENSE_PGATE"),
    ):
        rp1, rp2 = draw_resistor(ctx, ax, rx, ry, rref, orient="V", length=0.30, label_pos="RIGHT", fs=4.2)
        draw_pwr(ax, rp1[0], rp1[1], rail, stub=0.08, direction="UP", fs=4.4)
        draw_net_label(ax, rp2[0], rp2[1] - 0.03, netn, color=C_WIRE_SIG, va="top", fs=4.1)

    # Q_VSENSE (PMOS) + R_VBAT_TOP + R_VBAT_BOT + C_VBAT_ADC
    qvs = draw_mosfet(ctx, ax, 9.15, 2.58, "Q_VSENSE", kind="PMOS", orient="H_PMOS", fs=4.4)
    draw_pwr(ax, qvs["S"][0], qvs["S"][1], "VBAT_1S", stub=0.14, direction="LEFT", fs=4.5)
    draw_net_label(ax, qvs["G"][0], qvs["G"][1] - 0.05, "VSENSE_PGATE", color=C_WIRE_SIG, va="top", fs=4.2)
    rt_a, rt_b = draw_resistor(ctx, ax, 9.95, qvs["D"][1], "R_VBAT_TOP", orient="H", length=0.42, label_pos="TOP", fs=4.3)
    draw_wire(ax, [qvs["D"], rt_a], color=C_WIRE_PWR, lw=0.9)
    adc_j = (rt_b[0] + 0.25, rt_b[1])
    draw_wire(ax, [rt_b, adc_j], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, adc_j[0], adc_j[1], C_WIRE_SIG)
    rb_a, rb_b = draw_resistor(ctx, ax, adc_j[0], adc_j[1] - 0.35, "R_VBAT_BOT", orient="V", length=0.30, label_pos="LEFT", fs=4.2)
    draw_wire(ax, [adc_j, rb_a], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, rb_b[0], rb_b[1], stub=0.06)
    ca1, ca2 = draw_capacitor(ctx, ax, adc_j[0] + 0.48, adc_j[1] - 0.35, "C_VBAT_ADC", orient="V", length=0.28, label_pos="RIGHT", fs=4.2)
    draw_wire(ax, [adc_j, (ca1[0], adc_j[1]), ca1], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, ca2[0], ca2[1], stub=0.06)
    draw_flag(ax, ca1[0], adc_j[1], "VBAT_DIV_ADC", dest_sheets=ctx.dest_sheets("VBAT_DIV_ADC", 3), side="RIGHT", stub=0.12, fs=4.4)

    # U_GAUGE (CW2017BAAD, Right half of Zone D — shifted left so flags stay well inside frame!)
    ug = ctx.comp("U_GAUGE")
    ugp = {str(p["number"]): (str(p["number"]), p["name"], p["net"]) for p in ug["pins"]}
    c_ug = draw_ic(
        ctx, ax, 13.05, 2.25, 1.38, 2.55, "U_GAUGE", "CW2017BAAD", "I2C 0x63",
        left_pins=[ugp["3"], ugp["2"], ugp["6"], ugp["4"], ugp["1"]],
        right_pins=[ugp["7"], ugp["8"], ugp["5"], ugp["9"]],
        pin_fs=4.7, num_fs=4.4,
    )
    # VDD RC filter & VCELL RC filter (staggered cleanly so C_CW_CELL never touches R_CW_TS)
    for pn, rref, cref, joff in (("3", "R_CW_VDD", "C_CW_VDD", 0.34), ("2", "R_CW_CELL", "C_CW_CELL", 0.52)):
        px, py = c_ug[pn]
        jx = px - joff
        draw_wire(ax, [(px, py), (jx, py)], color=C_WIRE_PWR, lw=0.85)
        draw_junc(ax, jx, py, C_WIRE_PWR)
        cc1, cc2 = draw_capacitor(ctx, ax, jx, py - 0.22, cref, orient="V", length=0.22, label_pos="RIGHT", fs=3.8)
        draw_wire(ax, [(jx, py), cc1], color=C_WIRE_PWR, lw=0.75)
        draw_gnd(ax, cc2[0], cc2[1], stub=0.04)
        rr1, rr2 = draw_resistor(ctx, ax, jx - 0.36, py, rref, orient="H", length=0.34, label_pos="TOP", fs=3.9)
        draw_wire(ax, [rr2, (jx, py)], color=C_WIRE_PWR, lw=0.85)
        draw_pwr(ax, rr1[0], rr1[1], "VBAT_1S", stub=0.08, direction="LEFT", fs=4.2)

    # TS -> R_CW_TS -> GND
    ts_p = c_ug["6"]
    rts1, rts2 = draw_resistor(ctx, ax, ts_p[0] - 0.34, ts_p[1], "R_CW_TS", orient="H", length=0.34, label_pos="TOP", fs=4.0)
    draw_wire(ax, [ts_p, rts2], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, rts1[0], rts1[1], stub=0.07, direction="LEFT")
    draw_gnd(ax, c_ug["4"][0], c_ug["4"][1], stub=0.10, direction="LEFT")
    draw_nc(ax, c_ug["1"][0], c_ug["1"][1])
    draw_gnd(ax, c_ug["9"][0], c_ug["9"][1], stub=0.10, direction="RIGHT")

    # SCL, SDA, INT_N + Pull-ups R_I2C_SCL, R_I2C_SDA, R_CW_ALRT_PU (compact & inside border!)
    for pn, rpu, xoff in (("7", "R_I2C_SCL", 0.25), ("8", "R_I2C_SDA", 0.25), ("5", "R_CW_ALRT_PU", 0.25)):
        sp = c_ug[pn]
        jx = sp[0] + xoff
        draw_wire(ax, [sp, (jx, sp[1])], color=C_WIRE_SIG, lw=0.85)
        draw_junc(ax, jx, sp[1], C_WIRE_SIG)
        rp1, rp2 = draw_resistor(ctx, ax, jx, sp[1] + 0.24, rpu, orient="V", length=0.24, label_pos="RIGHT", fs=3.8)
        draw_wire(ax, [(jx, sp[1]), rp2], color=C_WIRE_SIG, lw=0.75)
        draw_pwr(ax, rp1[0], rp1[1], "VDD_3V3", stub=0.07, direction="UP", fs=4.0)
        ds = ctx.dest_sheets(ugp[pn][2], 3)
        draw_flag(ax, jx, sp[1], ugp[pn][2], dest_sheets=ds, side="RIGHT", stub=0.08, fs=4.1)

    pdf.savefig(fig)
    plt.close(fig)


def render_bao1x_sheet4(ctx, pdf):
    fig, ax = new_sheet(ctx, 4, BAO1X_SHEET_TITLES[3])

    # ZONE A (Left): 2x SN74AXC4T774RSVR Ioff Isolation Bridge + Q_WIFI_ISO1 / Q_ESP_*
    draw_zone(ax, 0.62, 0.62, 5.20, 9.40, "2x SN74AXC4T774 Ioff BRIDGE & DEBUG ISOLATION", accent="#1D4ED8")

    def draw_axc4t(bx, by, ref, sub, ca_ref, cb_ref):
        ic = ctx.comp(ref)
        p = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ic["pins"]}
        lp = [p["14"], p["1"], p["2"], p["3"], p["4"], p["15"], p["16"], p["5"], p["6"], p["7"], p["8"]]
        rp = [p["13"], p["12"], p["11"], p["10"], p["9"]]
        cc = draw_ic(ctx, ax, bx, by, 1.45, 2.22, ref, "SN74AXC4T774", sub, left_pins=lp, right_pins=rp, pin_fs=4.4, num_fs=4.1)
        # VCCA + C_A neatly above-left clear of A1 flag!
        va = cc["14"]
        draw_wire(ax, [va, (va[0] - 0.55, va[1])], color=C_WIRE_PWR, lw=0.9)
        draw_junc(ax, va[0] - 0.55, va[1], C_WIRE_PWR)
        draw_pwr(ax, va[0] - 0.55, va[1], "VDD_3V3", stub=0.10, direction="LEFT", fs=4.3)
        c1, c2 = draw_capacitor(ctx, ax, va[0] - 0.55, va[1] + 0.24, ca_ref, orient="V", length=0.22, label_pos="LEFT", fs=3.8)
        draw_wire(ax, [(va[0] - 0.55, va[1]), c2], color=C_WIRE_PWR, lw=0.75)
        draw_gnd(ax, c1[0], c1[1], stub=0.05, direction="RIGHT")

        # VCCB + C_B neatly above-right clear of B1 flag!
        vb = cc["13"]
        draw_wire(ax, [vb, (vb[0] + 0.55, vb[1])], color=C_WIRE_PWR, lw=0.9)
        draw_junc(ax, vb[0] + 0.55, vb[1], C_WIRE_PWR)
        draw_pwr(ax, vb[0] + 0.55, vb[1], "VDD_3V3_WIFI", stub=0.10, direction="RIGHT", fs=4.3)
        c3, c4 = draw_capacitor(ctx, ax, vb[0] + 0.55, vb[1] + 0.24, cb_ref, orient="V", length=0.22, label_pos="RIGHT", fs=3.8)
        draw_wire(ax, [(vb[0] + 0.55, vb[1]), c4], color=C_WIRE_PWR, lw=0.75)
        draw_gnd(ax, c3[0], c3[1], stub=0.05, direction="LEFT")

        for pn in ("1", "2", "3", "4", "15", "16", "5", "6", "7", "8"):
            terminate_pin(ctx, ax, cc[pn][0], cc[pn][1], p[pn][2], 4, side="LEFT", stub=0.08, fs=4.1)
        return cc, p

    # U_WIFI_LVL1 (SPI)
    c_l1, p_l1 = draw_axc4t(2.25, 7.22, "U_WIFI_LVL1", "SPI Bridge", "C_WLVL1_A", "C_WLVL1_B")
    for pn in ("12", "11", "10"):
        terminate_pin(ctx, ax, c_l1[pn][0], c_l1[pn][1], p_l1[pn][2], 4, side="RIGHT", stub=0.10, fs=4.2)
    # B4 = WIFI_SPI_CS_N + R_WIFI_CS_PU (staggered past WIFI_SPI_MISO flag!)
    cs_p = c_l1["9"]
    draw_wire(ax, [cs_p, (cs_p[0] + 1.15, cs_p[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, cs_p[0] + 1.15, cs_p[1], C_WIRE_SIG)
    rcs1, rcs2 = draw_resistor(ctx, ax, cs_p[0] + 1.15, cs_p[1] + 0.24, "R_WIFI_CS_PU", orient="V", length=0.22, label_pos="RIGHT", fs=3.8)
    draw_wire(ax, [(cs_p[0] + 1.15, cs_p[1]), rcs2], color=C_WIRE_SIG, lw=0.75)
    draw_pwr(ax, rcs1[0], rcs1[1], "VDD_3V3_WIFI", stub=0.05, direction="UP", fs=3.8)
    draw_flag(ax, cs_p[0] + 0.14, cs_p[1], "WIFI_SPI_CS_N", dest_sheets=[], side="RIGHT", stub=0.04, fs=4.1)

    # U_WIFI_LVL2 (UART + Handshake + DataReady)
    c_l2, p_l2 = draw_axc4t(2.25, 4.35, "U_WIFI_LVL2", "UART/Ctrl", "C_WLVL2_A", "C_WLVL2_B")
    # R_WIFI_DR_PD cleanly placed at x=0.95 below A4 flag!
    rdr1, rdr2 = draw_resistor(ctx, ax, 0.96, 4.75, "R_WIFI_DR_PD", orient="V", length=0.26, label_pos="RIGHT", fs=3.9)
    draw_net_label(ax, rdr1[0], rdr1[1] + 0.03, "BAO_WIFI_DR", color=C_WIRE_SIG, va="bottom", fs=3.8)
    draw_gnd(ax, rdr2[0], rdr2[1], stub=0.05)

    # B1 -> R_LVL_TX_SER (470R) -> ESP_UART_TX (+ R_ESP_TX_PU staggered cleanly right of C_WLVL2_B!)
    b1 = c_l2["12"]
    rtx1, rtx2 = draw_resistor(ctx, ax, b1[0] + 0.36, b1[1], "R_LVL_TX_SER", orient="H", length=0.34, label_pos="TOP_ONLY", fs=3.8)
    draw_wire(ax, [b1, rtx1], color=C_WIRE_SIG, lw=0.85)
    draw_wire(ax, [rtx2, (rtx2[0] + 0.72, rtx2[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, rtx2[0] + 0.72, rtx2[1], C_WIRE_SIG)
    ret1, ret2 = draw_resistor(ctx, ax, rtx2[0] + 0.72, rtx2[1] + 0.24, "R_ESP_TX_PU", orient="V", length=0.22, label_pos="RIGHT", fs=3.7)
    draw_wire(ax, [(rtx2[0] + 0.72, rtx2[1]), ret2], color=C_WIRE_SIG, lw=0.75)
    draw_pwr(ax, ret1[0], ret1[1], "VDD_3V3_WIFI", stub=0.05, direction="UP", fs=3.7)
    draw_flag(ax, rtx2[0] + 0.06, rtx2[1], "ESP_UART_TX", dest_sheets=[], side="RIGHT", stub=0.04, fs=4.0)

    # B2 = ESP_UART_RX (+ R_BAO_ESPRX_PU placed neatly at b2[0]+1.22 past ESP_UART_RX flag!)
    b2 = c_l2["11"]
    draw_wire(ax, [b2, (b2[0] + 1.22, b2[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, b2[0] + 1.22, b2[1], C_WIRE_SIG)
    rer1, rer2 = draw_resistor(ctx, ax, b2[0] + 1.22, b2[1] + 0.22, "R_BAO_ESPRX_PU", orient="V", length=0.22, label_pos="RIGHT", fs=3.7)
    draw_wire(ax, [(b2[0] + 1.22, b2[1]), rer2], color=C_WIRE_SIG, lw=0.75)
    draw_pwr(ax, rer1[0], rer1[1], "VDD_3V3_WIFI", stub=0.05, direction="UP", fs=3.7)
    draw_flag(ax, b2[0] + 0.14, b2[1], "ESP_UART_RX", dest_sheets=[], side="RIGHT", stub=0.04, fs=4.0)
    for pn in ("10", "9"):
        terminate_pin(ctx, ax, c_l2[pn][0], c_l2[pn][1], p_l2[pn][2], 4, side="RIGHT", stub=0.10, fs=4.2)

    # Bottom of Zone A: 3x Isolation Dual-FETs with generous vertical spacing!
    draw_dual_fet(ctx, ax, 2.35, 3.05, "Q_WIFI_ISO1", 4, w=1.22, h=0.82)
    draw_dual_fet(ctx, ax, 2.35, 1.92, "Q_ESP_UART_ISO", 4, w=1.22, h=0.82)
    draw_dual_fet(ctx, ax, 2.35, 0.78, "Q_ESP_DBG_ISO", 4, w=1.22, h=0.82)
    # R_WIFI_PU_PD cleanly placed at bottom-right of Zone A clear of flags
    rwp1, rwp2 = draw_resistor(ctx, ax, 5.25, 1.45, "R_WIFI_PU_PD", orient="V", length=0.28, label_pos="LEFT", fs=4.0)
    draw_net_label(ax, rwp1[0], rwp1[1] + 0.03, "BAO_WIFI_CHIP_PU", color=C_WIRE_SIG, va="bottom", fs=3.9)
    draw_gnd(ax, rwp2[0], rwp2[1], stub=0.05)

    # ZONE B (Center): U_WIFI (ESP32-C5HF4-V1.2, all 49 pins) + Clocks Y4/Y_C5_32K + FB_RF + Decoupling
    draw_zone(ax, 6.00, 0.62, 5.55, 9.40, "U_WIFI: ESP32-C5HF4-V1.2 (QFN-48) + CLOCKS + RF POWER", accent="#6D28D9")
    uw = ctx.comp("U_WIFI")
    uwp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uw["pins"]}

    uw_left = [
        "1", "3", "6", "40", "41", "44", "45", "46", "8", "24", "39",
        None, "7", None, "4", "5", None, "9", "10",
        None, "2", "43", "47", "49",
    ]
    uw_right = [
        "48", "42", None,
        "15", "16", "17", "19", "20", "21", "33", "34", "38", "22", "23",
        None, "11", "12", "13", "14", "18", "25", "26", "27", "28", "29", "30", "31", "32", "35", "36", "37",
    ]
    c_uw = draw_ic(
        ctx, ax, 7.75, 2.30, 1.90, 7.35, "U_WIFI", "ESP32-C5HF4-V1.2", "QFN-48 (49p)",
        left_pins=[uwp[k] if k else None for k in uw_left],
        right_pins=[uwp[k] if k else None for k in uw_right],
        pin_fs=4.4, num_fs=4.1,
    )
    # Power & GND on left of U_WIFI
    pwr_pins_uw = ["1", "3", "6", "40", "41", "44", "45", "46", "8", "24", "39"]
    bus_x = c_uw["1"][0] - 0.16
    draw_wire(ax, [(bus_x, c_uw["1"][1]), (bus_x, c_uw["39"][1])], color=C_WIRE_PWR, lw=1.05)
    for k in pwr_pins_uw:
        draw_wire(ax, [c_uw[k], (bus_x, c_uw[k][1])], color=C_WIRE_PWR, lw=0.85)
        draw_junc(ax, bus_x, c_uw[k][1], C_WIRE_PWR)
    # FB_RF feeding VDD_3V3_WIFI from VDD_3V3_WIFI_SW
    fb1, fb2 = draw_inductor(ctx, ax, bus_x - 0.55, c_uw["1"][1], "FB_RF", orient="H", length=0.44, is_ferrite=True, fs=4.3)
    draw_wire(ax, [fb2, (bus_x, c_uw["1"][1])], color=C_WIRE_PWR, lw=1.0)
    draw_pwr(ax, fb1[0], fb1[1], "VDD_3V3_WIFI_SW", stub=0.10, direction="LEFT", fs=4.4)
    draw_net_label(ax, bus_x - 0.10, c_uw["1"][1] + 0.16, "VDD_3V3_WIFI", color=C_WIRE_PWR, fs=4.5, bold=True)

    # GND pins 2,43,47,49
    for k in ("2", "43", "47", "49"):
        draw_gnd(ax, c_uw[k][0], c_uw[k][1], stub=0.10, direction="LEFT")

    # CHIP_PU (pin 7) -> R_WIFI_PU + C_WIFI_PU
    p7 = c_uw["7"]
    j7 = (p7[0] - 0.42, p7[1])
    draw_wire(ax, [p7, j7], color=C_WIRE_SIG, lw=0.85)
    draw_pull_res(ctx, ax, j7[0], j7[1], "R_WIFI_PU", "VDD_3V3_WIFI", direction="UP", fs=4.1)
    c7a, c7b = draw_capacitor(ctx, ax, j7[0] - 0.44, j7[1] - 0.28, "C_WIFI_PU", orient="V", length=0.26, label_pos="LEFT", fs=4.0)
    draw_wire(ax, [j7, (c7a[0], j7[1]), c7a], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, c7b[0], c7b[1], stub=0.05)
    draw_flag(ax, c7a[0], j7[1], "WIFI_CHIP_PU", dest_sheets=[], side="LEFT", stub=0.08, fs=4.2)

    # Y4 (48 MHz) + L_Y4_24N (24nH) + C_Y4_1/2 on pins 4,5
    p4, p5 = c_uw["4"], c_uw["5"]
    ly1, ly2 = draw_inductor(ctx, ax, p5[0] - 0.36, p5[1], "L_Y4_24N", orient="H", length=0.38, fs=4.0)
    draw_wire(ax, [p5, ly2], color=C_WIRE_SIG, lw=0.8)
    y4p1, y4p2 = draw_xtal(ctx, ax, p5[0] - 0.98, (p4[1] + p5[1]) / 2, "Y4", fs=4.3)
    draw_wire(ax, [ly1, (y4p2[0] + 0.08, ly1[1]), (y4p2[0] + 0.08, y4p2[1]), y4p2], color=C_WIRE_SIG, lw=0.8)
    draw_wire(ax, [p4, (y4p1[0] - 0.08, p4[1]), (y4p1[0] - 0.08, y4p1[1]), y4p1], color=C_WIRE_SIG, lw=0.8)
    cy4a, cy4b = draw_capacitor(ctx, ax, y4p1[0] - 0.08, y4p1[1] - 0.42, "C_Y4_2", orient="V", length=0.24, label_pos="LEFT", fs=3.9)
    draw_wire(ax, [(y4p1[0] - 0.08, y4p1[1]), cy4a], color=C_WIRE_SIG, lw=0.75)
    draw_junc(ax, y4p1[0] - 0.08, y4p1[1], C_WIRE_SIG)
    draw_gnd(ax, cy4b[0], cy4b[1], stub=0.05)
    cy4c, cy4d = draw_capacitor(ctx, ax, y4p2[0] + 0.08, y4p2[1] - 0.42, "C_Y4_1", orient="V", length=0.24, label_pos="RIGHT", fs=3.9)
    draw_wire(ax, [(y4p2[0] + 0.08, y4p2[1]), cy4c], color=C_WIRE_SIG, lw=0.75)
    draw_junc(ax, y4p2[0] + 0.08, y4p2[1], C_WIRE_SIG)
    draw_gnd(ax, cy4d[0], cy4d[1], stub=0.05)

    # Y_C5_32K + C_YC5_32K_1/2 on pins 9,10
    p9, p10 = c_uw["9"], c_uw["10"]
    yc_x, yc_y = p9[0] - 0.90, (p9[1] + p10[1]) / 2
    ycp1, ycp2 = draw_xtal(ctx, ax, yc_x, yc_y, "Y_C5_32K", fs=4.2)
    draw_wire(ax, [p9, (ycp2[0] + 0.10, p9[1]), (ycp2[0] + 0.10, yc_y), ycp2], color=C_WIRE_SIG, lw=0.8)
    draw_wire(ax, [p10, (ycp1[0] - 0.10, p10[1]), (ycp1[0] - 0.10, yc_y), ycp1], color=C_WIRE_SIG, lw=0.8)
    c3a, c3b = draw_capacitor(ctx, ax, ycp1[0] - 0.10, yc_y - 0.42, "C_YC5_32K_2", orient="V", length=0.24, label_pos="LEFT", fs=3.8)
    draw_wire(ax, [(ycp1[0] - 0.10, yc_y), c3a], color=C_WIRE_SIG, lw=0.75)
    draw_junc(ax, ycp1[0] - 0.10, yc_y, C_WIRE_SIG)
    draw_gnd(ax, c3b[0], c3b[1], stub=0.05)
    c3c, c3d = draw_capacitor(ctx, ax, ycp2[0] + 0.10, yc_y - 0.42, "C_YC5_32K_1", orient="V", length=0.24, label_pos="RIGHT", fs=3.8)
    draw_wire(ax, [(ycp2[0] + 0.10, yc_y), c3c], color=C_WIRE_SIG, lw=0.75)
    draw_junc(ax, ycp2[0] + 0.10, yc_y, C_WIRE_SIG)
    draw_gnd(ax, c3d[0], c3d[1], stub=0.05)

    # Right pins of U_WIFI (except 48, 42 which wire straight into RF pi-match, 20 -> R_C5_TX_DAMP, 38 -> R_C5_IO28_PU)
    for k in uw_right:
        if k is None or k in ("48", "42", "20", "38"):
            continue
        terminate_pin(ctx, ax, c_uw[k][0], c_uw[k][1], uwp[k][2], 4, side="RIGHT", stub=0.10, fs=4.2)

    # Pin 20 U0TXD -> R_C5_TX_DAMP (470R) -> ESP_UART_RX
    p20 = c_uw["20"]
    rd1, rd2 = draw_resistor(ctx, ax, p20[0] + 0.44, p20[1], "R_C5_TX_DAMP", orient="H", length=0.40, label_pos="TOP_ONLY", fs=4.0)
    draw_wire(ax, [p20, rd1], color=C_WIRE_SIG, lw=0.85)
    draw_flag(ax, rd2[0], rd2[1], "ESP_UART_RX", dest_sheets=[], side="RIGHT", stub=0.08, fs=4.2)

    # Pin 38 GPIO28 BOOT -> R_C5_IO28_PU -> VDD_3V3_WIFI (placed cleanly right past flags!)
    p38 = c_uw["38"]
    draw_wire(ax, [p38, (p38[0] + 1.05, p38[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, p38[0] + 1.05, p38[1], C_WIRE_SIG)
    r38a, r38b = draw_resistor(ctx, ax, p38[0] + 1.05, p38[1] + 0.24, "R_C5_IO28_PU", orient="V", length=0.22, label_pos="RIGHT", fs=3.8)
    draw_wire(ax, [(p38[0] + 1.05, p38[1]), r38b], color=C_WIRE_SIG, lw=0.75)
    draw_pwr(ax, r38a[0], r38a[1], "VDD_3V3_WIFI", stub=0.06, direction="UP", fs=3.9)
    draw_flag(ax, p38[0] + 0.10, p38[1], "C5_BOOT_N", dest_sheets=[], side="RIGHT", stub=0.04, fs=4.1)

    # ESP32-C5 Decoupling Bank at bottom of Zone B
    draw_decoupling_bank(
        ctx, ax, 6.45, 1.25, "VDD_3V3_WIFI",
        ["C_WIFI_RF_BLK", "C_WIFI_1", "C_WIFI_RF_1", "C_WIFI_RF_2", "C_WIFI_PST"],
        spacing=0.92, title="ESP32-C5 VDDA / VDDPST Decoupling",
    )

    # ZONE C (Right): 50-Ohm CPWG C-L-C RF Pi-Match & Dual-Feed Antenna ANT1
    draw_zone(ax, 11.75, 5.20, 4.63, 4.82, "50Ω CPWG RF C-L-C PI-MATCH & ANT1", accent=C_WIRE_RF)
    c_ant = draw_antenna(ctx, ax, 14.55, 7.60, "ANT1")

    # 5 GHz Pi-Match: U_WIFI pin 48 -> C_RF5G_SH1 (DNP) -> L_RF5G_S (1.5nH) -> C_RF5G_SH2 (DNP) -> ANT1 pin 1
    p48 = c_uw["48"]
    rf5_y = c_ant["1"][1]
    draw_wire(ax, [p48, (12.15, p48[1]), (12.15, rf5_y), (12.55, rf5_y)], color=C_WIRE_RF, lw=1.15)
    draw_junc(ax, 12.55, rf5_y, C_WIRE_RF)
    s5a, s5b = draw_capacitor(ctx, ax, 12.55, rf5_y - 0.36, "C_RF5G_SH1", orient="V", length=0.30, label_pos="LEFT", fs=4.0)
    draw_wire(ax, [(12.55, rf5_y), s5a], color=C_WIRE_RF, lw=0.85)
    draw_gnd(ax, s5b[0], s5b[1], stub=0.06)
    l5a, l5b = draw_inductor(ctx, ax, 13.20, rf5_y, "L_RF5G_S", orient="H", length=0.46, fs=4.4)
    draw_wire(ax, [(12.55, rf5_y), l5a], color=C_WIRE_RF, lw=1.15)
    draw_wire(ax, [l5b, c_ant["1"]], color=C_WIRE_RF, lw=1.15)
    draw_junc(ax, 13.85, rf5_y, C_WIRE_RF)
    s5c, s5d = draw_capacitor(ctx, ax, 13.85, rf5_y - 0.36, "C_RF5G_SH2", orient="V", length=0.30, label_pos="RIGHT", fs=4.0)
    draw_wire(ax, [(13.85, rf5_y), s5c], color=C_WIRE_RF, lw=0.85)
    draw_gnd(ax, s5d[0], s5d[1], stub=0.06)
    draw_net_label(ax, 13.20, rf5_y + 0.34, "5 GHz 50Ω CPWG", color=C_WIRE_RF, fs=4.5, bold=True)

    # 2.4 GHz Pi-Match: U_WIFI pin 42 -> C_RF2G_SH1 (DNP) -> L_RF2G_S (2.4nH) -> C_RF2G_SH2 (DNP) -> ANT1 pin 2
    p42 = c_uw["42"]
    rf2_y = 6.45
    draw_wire(ax, [p42, (12.00, p42[1]), (12.00, rf2_y), (12.55, rf2_y)], color=C_WIRE_RF, lw=1.15)
    draw_junc(ax, 12.55, rf2_y, C_WIRE_RF)
    s2a, s2b = draw_capacitor(ctx, ax, 12.55, rf2_y - 0.36, "C_RF2G_SH1", orient="V", length=0.30, label_pos="LEFT", fs=4.0)
    draw_wire(ax, [(12.55, rf2_y), s2a], color=C_WIRE_RF, lw=0.85)
    draw_gnd(ax, s2b[0], s2b[1], stub=0.06)
    l2a, l2b = draw_inductor(ctx, ax, 13.20, rf2_y, "L_RF2G_S", orient="H", length=0.46, fs=4.4)
    draw_wire(ax, [(12.55, rf2_y), l2a], color=C_WIRE_RF, lw=1.15)
    draw_wire(ax, [l2b, (14.20, rf2_y), (14.20, c_ant["2"][1]), c_ant["2"]], color=C_WIRE_RF, lw=1.15)
    draw_junc(ax, 13.85, rf2_y, C_WIRE_RF)
    s2c, s2d = draw_capacitor(ctx, ax, 13.85, rf2_y - 0.36, "C_RF2G_SH2", orient="V", length=0.30, label_pos="RIGHT", fs=4.0)
    draw_wire(ax, [(13.85, rf2_y), s2c], color=C_WIRE_RF, lw=0.85)
    draw_gnd(ax, s2d[0], s2d[1], stub=0.06)
    draw_net_label(ax, 13.20, rf2_y + 0.34, "2.4 GHz 50Ω CPWG", color=C_WIRE_RF, fs=4.5, bold=True)

    # RF Design Note above Title Block
    draw_note_box(
        ax, 11.75, 1.85, 4.63, 3.10,
        "WI-FI 6 RF & ZERO-BACKFEED ISOLATION NOTES",
        [
            "1. 2x SN74AXC4T774RSVR provide true Ioff Hi-Z isolation when",
            "   U_WIFI_SW gates VDD_3V3_WIFI = 0V in deep sleep (1.0 uA).",
            "2. R_LVL_TX_SER (470R) & R_C5_TX_DAMP (470R) prevent UART",
            "   bus contention when J_DBG drives ESP_TX/RX externally.",
            "3. R_BAO_ESPRX_PU (4.7k) sits on VCCB (VDD_3V3_WIFI) so it",
            "   draws 0.00 uA during deep sleep when Wi-Fi is gated OFF.",
            "4. Q_WIFI_ISO1 isolates CHIP_PU and drives active-low PF1",
            "   wake interrupt when ESP32-C5 asserts WIFI_DATA_READY.",
            "5. ANT1 (2450AD46A5400001E) maintains >=3.06 mm copper",
            "   plane keepout on all 6 layers; pins 3 & 4 float NC.",
            "6. Y_C5_32K (10 pF load) cuts ESP32-C5 module's own iTWT draw",
            "   to ~350 uA (4.19 mA board total incl. 3.32 mA in 1.0 kOhm",
            "   R_WIFI_EN_PD when U_WIFI_SW is ON; itemized on Sheet 1).",
        ],
        style="info",
    )

    pdf.savefig(fig)
    plt.close(fig)


def render_bao1x_sheet5(ctx, pdf):
    fig, ax = new_sheet(ctx, 5, BAO1X_SHEET_TITLES[4])

    # ZONE A (Left): J_EPD (24p FPC) + SPI Termination + EPD Reservoir Capacitors
    draw_zone(ax, 0.62, 0.62, 5.25, 9.40, "J_EPD: 24-PIN E-PAPER FPC, SPI TERMINATION & CAPS", accent=C_NAVY)
    jepd = ctx.comp("J_EPD")
    ep = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jepd["pins"]}

    c_epd = draw_ic(
        ctx, ax, 2.55, 2.35, 1.55, 7.25, "J_EPD", "FH34SRJ-24S", "24p 0.5mm FPC",
        left_pins=[ep[str(i)] for i in range(1, 15)],
        right_pins=[ep[str(i)] for i in range(15, 25)] + [ep["SH1"], ep["SH2"]],
        fill=C_CONN_FILL, pin_fs=4.6, num_fs=4.3,
    )

    # Left pins of J_EPD
    for pn in ("1", "4", "6", "7"):
        draw_nc(ax, c_epd[pn][0], c_epd[pn][1])
    draw_gnd(ax, c_epd["8"][0], c_epd["8"][1], stub=0.10, direction="LEFT")
    for pn in ("2", "3", "5", "9", "11"):
        terminate_pin(ctx, ax, c_epd[pn][0], c_epd[pn][1], ep[pn][2], 5, side="LEFT", stub=0.10, fs=4.3)
    # Pin 10 RES# + R_EPD_RST_PU (shifted left past EPD_BUSY flag!)
    p10 = c_epd["10"]
    draw_wire(ax, [p10, (p10[0] - 1.05, p10[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, p10[0] - 1.05, p10[1], C_WIRE_SIG)
    rr1, rr2 = draw_resistor(ctx, ax, p10[0] - 1.05, p10[1] + 0.24, "R_EPD_RST_PU", orient="V", length=0.24, label_pos="LEFT", fs=3.8)
    draw_wire(ax, [(p10[0] - 1.05, p10[1]), rr2], color=C_WIRE_SIG, lw=0.75)
    draw_pwr(ax, rr1[0], rr1[1], "VDD_3V3_PERIPH", stub=0.06, direction="UP", fs=3.9)
    draw_flag(ax, p10[0] - 1.05, p10[1], "EPD_RST_N", dest_sheets=ctx.dest_sheets("EPD_RST_N", 5), side="LEFT", stub=0.06, fs=4.1)
    # Pin 12 CS# + R_EPD_CS_PU (shifted left past EPD_DC_N flag!)
    p12 = c_epd["12"]
    draw_wire(ax, [p12, (p12[0] - 1.05, p12[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, p12[0] - 1.05, p12[1], C_WIRE_SIG)
    rc1, rc2 = draw_resistor(ctx, ax, p12[0] - 1.05, p12[1] + 0.24, "R_EPD_CS_PU", orient="V", length=0.24, label_pos="LEFT", fs=3.8)
    draw_wire(ax, [(p12[0] - 1.05, p12[1]), rc2], color=C_WIRE_SIG, lw=0.75)
    draw_pwr(ax, rc1[0], rc1[1], "VDD_3V3_PERIPH", stub=0.06, direction="UP", fs=3.9)
    draw_flag(ax, p12[0] - 1.05, p12[1], "BAO_EPD_CS_N", dest_sheets=ctx.dest_sheets("BAO_EPD_CS_N", 5), side="LEFT", stub=0.06, fs=4.1)
    # Pin 13 SCL <- R_TERM_EPDSCLK <- BAO_EPD_SCLK_SRC
    p13 = c_epd["13"]
    rs1, rs2 = draw_resistor(ctx, ax, p13[0] - 0.45, p13[1], "R_TERM_EPDSCLK", orient="H", length=0.40, label_pos="TOP_ONLY", fs=4.0)
    draw_wire(ax, [p13, rs2], color=C_WIRE_SIG, lw=0.85)
    draw_flag(ax, rs1[0], rs1[1], "BAO_EPD_SCLK_SRC", dest_sheets=ctx.dest_sheets("BAO_EPD_SCLK_SRC", 5), side="LEFT", stub=0.08, fs=4.2)
    # Pin 14 SDA <- R_TERM_EPDSDA <- BAO_EPD_MOSI_SRC, plus R_EPD_RD -> BAO_EPD_MISO
    p14 = c_epd["14"]
    jx14 = p14[0] - 0.22
    draw_wire(ax, [p14, (jx14, p14[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, jx14, p14[1], C_WIRE_SIG)
    rm1, rm2 = draw_resistor(ctx, ax, jx14 - 0.36, p14[1], "R_TERM_EPDSDA", orient="H", length=0.38, label_pos="TOP_ONLY", fs=4.0)
    draw_wire(ax, [(jx14, p14[1]), rm2], color=C_WIRE_SIG, lw=0.85)
    draw_flag(ax, rm1[0], rm1[1], "BAO_EPD_MOSI_SRC", dest_sheets=ctx.dest_sheets("BAO_EPD_MOSI_SRC", 5), side="LEFT", stub=0.08, fs=4.2)
    rrd1, rrd2 = draw_resistor(ctx, ax, jx14 - 0.36, p14[1] - 0.46, "R_EPD_RD", orient="H", length=0.38, label_pos="BOT_ONLY", fs=4.0)
    draw_wire(ax, [(jx14, p14[1]), (jx14, rrd2[1]), rrd2], color=C_WIRE_SIG, lw=0.8)
    draw_flag(ax, rrd1[0], rrd1[1], "BAO_EPD_MISO", dest_sheets=ctx.dest_sheets("BAO_EPD_MISO", 5), side="LEFT", stub=0.08, fs=4.2)

    # Right pins of J_EPD
    for pn in ("15", "16", "18", "20", "21", "22", "23", "24"):
        terminate_pin(ctx, ax, c_epd[pn][0], c_epd[pn][1], ep[pn][2], 5, side="RIGHT", stub=0.12, fs=4.3)
    draw_nc(ax, c_epd["19"][0], c_epd["19"][1])
    for pn in ("17", "SH1", "SH2"):
        draw_gnd(ax, c_epd[pn][0], c_epd[pn][1], stub=0.10, direction="RIGHT")

    # EPD Reservoir Capacitor Bank along bottom of Zone A
    epd_caps = [
        ("C_EPD_VCI", "VDD_3V3_PERIPH"), ("C_EPD_VDD1V8", "EPD_VDD_1V8_INT"),
        ("C_EPD_VSH1", "EPD_VSH1"), ("C_EPD_VSH2", "EPD_VSH2"),
        ("C_EPD_VSL", "EPD_VSL"), ("C_EPD_VCOM", "EPD_VCOM"),
    ]
    for i, (cref, rname) in enumerate(epd_caps):
        cx = 1.00 + i * 0.84
        cy = 1.25
        cp1, cp2 = draw_capacitor(ctx, ax, cx, cy, cref, orient="V", length=0.30, label_pos="RIGHT", fs=3.9)
        draw_pwr(ax, cp1[0], cp1[1], rname, stub=0.10, direction="UP", fs=4.0)
        draw_gnd(ax, cp2[0], cp2[1], stub=0.07)

    # ZONE B (Top-Middle): +/-20V EPD Boost & Inverting Charge Pump
    draw_zone(ax, 6.08, 6.35, 5.15, 3.68, "EPD +/-20V BOOST & INVERTING CHARGE PUMP", accent=C_WIRE_PWR)
    # L_EPD from VDD_3V3_PERIPH -> EPD_SW, C_EPD_VIN on input
    vin_x, sw_y = 6.75, 8.75
    draw_pwr(ax, vin_x, sw_y, "VDD_3V3_PERIPH", stub=0.16, direction="UP", fs=4.7)
    cv1, cv2 = draw_capacitor(ctx, ax, vin_x, sw_y - 0.42, "C_EPD_VIN", orient="V", length=0.32, label_pos="LEFT", fs=4.2)
    draw_junc(ax, vin_x, sw_y, C_WIRE_PWR)
    draw_wire(ax, [(vin_x, sw_y), cv1], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, cv2[0], cv2[1], stub=0.07)
    le1, le2 = draw_inductor(ctx, ax, 7.45, sw_y, "L_EPD", orient="H", length=0.48, fs=4.6)
    draw_wire(ax, [(vin_x, sw_y), le1], color=C_WIRE_PWR, lw=1.05)

    sw_x = 8.05
    draw_wire(ax, [le2, (sw_x, sw_y)], color=C_WIRE_PWR, lw=1.05)
    draw_junc(ax, sw_x, sw_y, C_WIRE_PWR)
    draw_net_label(ax, sw_x, sw_y + 0.14, "EPD_SW", color=C_WIRE_PWR, fs=4.4, bold=True)

    # Q_EPD (NMOS AO3422) below EPD_SW + R_GDR + R_ESE_SSD
    qepd = draw_mosfet(ctx, ax, sw_x - 0.05, 7.75, "Q_EPD", kind="NMOS", orient="V", fs=4.5)
    draw_wire(ax, [(sw_x, sw_y), qepd["D"]], color=C_WIRE_PWR, lw=1.0)
    # Gate -> EPD_GDR + R_GDR to GND
    gx, gy = qepd["G"]
    draw_wire(ax, [(gx, gy), (gx - 0.35, gy)], color=C_WIRE_SIG, lw=0.85)
    draw_pull_res(ctx, ax, gx - 0.35, gy, "R_GDR", "GND", direction="DOWN", fs=4.1)
    draw_flag(ax, gx - 0.35, gy, "EPD_GDR", dest_sheets=[], side="LEFT", stub=0.08, fs=4.3)
    # Source -> EPD_RESE + R_ESE_SSD (2.2R) to GND (flag on RIGHT, clear of R_GDR!)
    sx, sy = qepd["S"]
    re1, re2 = draw_resistor(ctx, ax, sx, sy - 0.34, "R_ESE_SSD", orient="V", length=0.32, label_pos="LEFT", fs=4.2)
    draw_wire(ax, [(sx, sy), re1], color=C_WIRE_PWR, lw=0.9)
    draw_junc(ax, sx, sy - 0.06, C_WIRE_SIG)
    draw_flag(ax, sx, sy - 0.06, "EPD_RESE", dest_sheets=[], side="RIGHT", stub=0.14, fs=4.3)
    draw_gnd(ax, re2[0], re2[1], stub=0.06)

    # Positive VGH branch: D_EPD3 -> EPD_VGH + C_EPD_VGH
    d3a, d3k = draw_diode(ctx, ax, 8.85, sw_y, "D_EPD3", orient="R", kind="schottky", length=0.44, fs=4.4)
    draw_wire(ax, [(sw_x, sw_y), d3a], color=C_WIRE_PWR, lw=1.0)
    vgh_x = 9.75
    draw_wire(ax, [d3k, (vgh_x + 0.35, sw_y)], color=C_WIRE_PWR, lw=1.05)
    draw_pwr(ax, vgh_x + 0.35, sw_y, "EPD_VGH", stub=0.14, direction="RIGHT", fs=4.8)
    cgh1, cgh2 = draw_capacitor(ctx, ax, vgh_x, sw_y - 0.40, "C_EPD_VGH", orient="V", length=0.32, label_pos="RIGHT", fs=4.2)
    draw_junc(ax, vgh_x, sw_y, C_WIRE_PWR)
    draw_wire(ax, [(vgh_x, sw_y), cgh1], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, cgh2[0], cgh2[1], stub=0.06)

    # Negative VGL charge pump branch: C_EPD_CFLY -> EPD_CP_NEG -> D_EPD2 (to GND) & D_EPD1 (to EPD_VGL + C_EPD_VGL)
    cf_y = 7.45
    cf1, cf2 = draw_capacitor(ctx, ax, 8.95, cf_y, "C_EPD_CFLY", orient="H", length=0.44, fs=4.3)
    draw_wire(ax, [(sw_x, sw_y), (sw_x + 0.30, sw_y), (sw_x + 0.30, cf_y), cf1], color=C_WIRE_PWR, lw=0.95)
    cp_x = 9.55
    draw_wire(ax, [cf2, (cp_x, cf_y)], color=C_WIRE_PWR, lw=0.95)
    draw_junc(ax, cp_x, cf_y, C_WIRE_PWR)
    # D_EPD2: 1:K=GND, 2:A=EPD_CP_NEG (Anode at cp_x, Cathode to GND -> orient='U' or 'D')
    d2a, d2k = draw_diode(ctx, ax, cp_x, cf_y + 0.42, "D_EPD2", orient="U", kind="schottky", length=0.36, label_pos="LEFT", fs=4.1)
    draw_wire(ax, [(cp_x, cf_y), d2a], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, d2k[0], d2k[1], stub=0.05, direction="RIGHT")
    # D_EPD1: 1:K=EPD_CP_NEG, 2:A=EPD_VGL (Anode at VGL, Cathode at cp_x -> orient='L')
    d1a, d1k = draw_diode(ctx, ax, cp_x + 0.48, cf_y, "D_EPD1", orient="L", kind="schottky", length=0.42, fs=4.2)
    draw_wire(ax, [(cp_x, cf_y), d1k], color=C_WIRE_PWR, lw=0.95)
    vgl_x = d1a[0] + 0.25
    draw_wire(ax, [d1a, (vgl_x + 0.12, cf_y)], color=C_WIRE_PWR, lw=1.0)
    draw_pwr(ax, vgl_x + 0.12, cf_y, "EPD_VGL", stub=0.10, direction="RIGHT", fs=4.7)
    cgl1, cgl2 = draw_capacitor(ctx, ax, vgl_x, cf_y - 0.42, "C_EPD_VGL", orient="V", length=0.32, label_pos="RIGHT", fs=4.1)
    draw_junc(ax, vgl_x, cf_y, C_WIRE_PWR)
    draw_wire(ax, [(vgl_x, cf_y), cgl1], color=C_WIRE_PWR, lw=0.85)
    draw_gnd(ax, cgl2[0], cgl2[1], stub=0.06)

    # ZONE C (Bottom-Middle): High-Side Frontlight Power Gate (Q_FL_PWR + Q_FL_EN_DRV)
    draw_zone(ax, 6.08, 2.30, 5.15, 3.85, "FRONTLIGHT HIGH-SIDE POWER GATE (0.01 uA OFF)", accent="#B45309")
    qflp = draw_mosfet(ctx, ax, 8.65, 5.15, "Q_FL_PWR", kind="PMOS", orient="H_PMOS", fs=4.6)
    draw_pwr(ax, qflp["S"][0], qflp["S"][1], "VSYS", stub=0.22, direction="LEFT", fs=4.9)
    draw_pwr(ax, qflp["D"][0], qflp["D"][1], "VSYS_FL", stub=0.22, direction="RIGHT", fs=4.9)
    # R_FL_PWR_PU between Gate and VSYS
    gx, gy = qflp["G"]
    draw_junc(ax, gx, gy, C_WIRE_SIG)
    rpu1, rpu2 = draw_resistor(ctx, ax, gx - 0.52, gy, "R_FL_PWR_PU", orient="H", length=0.42, label_pos="TOP", fs=4.3)
    draw_wire(ax, [(gx, gy), rpu2], color=C_WIRE_SIG, lw=0.85)
    draw_pwr(ax, rpu1[0], rpu1[1], "VSYS", stub=0.14, direction="LEFT", fs=4.6)
    # Q_FL_EN_DRV (2N7002K) pulling FL_PWR_GATE_N low when FL_BOOST_EN=HIGH
    qdrv = draw_mosfet(ctx, ax, gx - 0.05, 3.70, "Q_FL_EN_DRV", kind="NMOS", orient="V", fs=4.6)
    draw_wire(ax, [(gx, gy), qdrv["D"]], color=C_WIRE_SIG, lw=0.85)
    draw_net_label(ax, gx + 0.06, (gy + qdrv["D"][1]) / 2, "FL_PWR_GATE_N", color=C_WIRE_SIG, ha="left", va="center", fs=4.2)
    draw_gnd(ax, qdrv["S"][0], qdrv["S"][1], stub=0.10)
    dgx, dgy = qdrv["G"]
    draw_wire(ax, [(dgx, dgy), (dgx - 0.45, dgy)], color=C_WIRE_SIG, lw=0.85)
    draw_pull_res(ctx, ax, dgx - 0.45, dgy, "R_FL_EN_PD", "GND", direction="DOWN", fs=4.2)
    draw_flag(ax, dgx - 0.45, dgy, "FL_BOOST_EN", dest_sheets=ctx.dest_sheets("FL_BOOST_EN", 5), side="LEFT", stub=0.12, fs=4.5)

    draw_note_box(
        ax, 6.08, 0.62, 5.15, 1.50,
        "EPD & FRONTLIGHT DESIGN NOTES",
        [
            "• High-side SI2301CDS Q_FL_PWR removes VSYS from both TPS61165",
            "  drivers during sleep -> 0.01 uA leakage vs 2x 1 uA shutdown Iq.",
            "• R_FL_SET_C/W = 10R sets I_LED = 200 mV / 10R = 20 mA max/ch.",
            "• 27R series termination on EPD SCLK/SDA + 1.0k R_EPD_RD readback.",
        ],
        style="info",
    )

    # ZONE D (Right): Dual TPS61165DRVR (Cool & Warm) -> J_FL
    draw_zone(ax, 11.42, 1.85, 4.96, 8.18, "DUAL FRONTLIGHT BOOST (2x TPS61165) -> J_FL", accent="#B45309")
    an_c, fb_c = draw_tps61165_channel(
        ctx, ax, 12.60, 7.95, "U_FL_COOL", "L_FL_COOL", "D_FL_COOL",
        "C_FL_IN_C", "C_FL_OUT_C", "C_FL_COMP_C", "R_FL_SET_C", "R_FLC_PD", 5, "COOL WHITE",
    )
    an_w, fb_w = draw_tps61165_channel(
        ctx, ax, 12.60, 5.15, "U_FL_WARM", "L_FL_WARM", "D_FL_WARM",
        "C_FL_IN_W", "C_FL_OUT_W", "C_FL_COMP_W", "R_FL_SET_W", "R_FLW_PD", 5, "WARM AMBER",
    )
    # J_FL Connector at bottom-right of Zone D
    jfl = ctx.comp("J_FL")
    flp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jfl["pins"]}
    c_jfl = draw_ic(
        ctx, ax, 13.70, 2.20, 1.45, 1.95, "J_FL", "FH34SRJ-6S", "6p 0.5mm FPC",
        left_pins=[flp["1"], flp["2"], flp["3"], flp["4"]],
        right_pins=[flp["5"], flp["6"], flp["SH1"], flp["SH2"]],
        fill=C_CONN_FILL, pin_fs=4.7, num_fs=4.4,
    )
    # Connect outputs via crisp net flags (plus routed short stubs so no tangled cross-overs)
    draw_flag(ax, an_c[0], an_c[1], "FL_COOL_A", dest_sheets=ctx.dest_sheets("FL_COOL_A", 5), side="RIGHT", stub=0.08, fs=4.3)
    draw_flag(ax, fb_c[0], fb_c[1], "FL_COOL_FB", dest_sheets=[], side="RIGHT", stub=0.08, fs=4.3)
    draw_flag(ax, an_w[0], an_w[1], "FL_WARM_A", dest_sheets=ctx.dest_sheets("FL_WARM_A", 5), side="RIGHT", stub=0.08, fs=4.3)
    draw_flag(ax, fb_w[0], fb_w[1], "FL_WARM_FB", dest_sheets=[], side="RIGHT", stub=0.08, fs=4.3)
    for pn in ("1", "2", "3", "4"):
        terminate_pin(ctx, ax, c_jfl[pn][0], c_jfl[pn][1], flp[pn][2], 5, side="LEFT", stub=0.10, force_flag=True, fs=4.4)
    draw_nc(ax, c_jfl["5"][0], c_jfl["5"][1])
    for pn in ("6", "SH1", "SH2"):
        draw_gnd(ax, c_jfl[pn][0], c_jfl[pn][1], stub=0.10, direction="RIGHT")

    pdf.savefig(fig)
    plt.close(fig)


def render_bao1x_sheet6(ctx, pdf):
    fig, ax = new_sheet(ctx, 6, BAO1X_SHEET_TITLES[5])

    # ZONE A (Top-Left): Capacitive Touch (GT911) + Q_I2C_TCH + U_ESD_TCH
    draw_zone(ax, 0.62, 5.20, 7.60, 4.82, "CAPACITIVE TOUCH (GT911) + Q_I2C_TCH 0V ISOLATOR", accent=C_NAVY)

    # Q_I2C_TCH (2N7002DW) shifted left clear of U_ESD_TCH!
    draw_dual_fet(ctx, ax, 1.55, 8.20, "Q_I2C_TCH", 6, w=1.22, h=0.92)
    # Touch pull-ups/downs
    for i, (rref, rail, netn, d) in enumerate([
        ("R_TCH_SCL_PU", "VDD_3V3_TOUCH", "TOUCH_SCL", "UP"),
        ("R_TCH_SDA_PU", "VDD_3V3_TOUCH", "TOUCH_SDA", "UP"),
        ("R_TCH_RST_PD", "GND", "TOUCH_RST_N", "DOWN"),
        ("R_TCH_INT_PD", "GND", "TOUCH_INT_N", "DOWN"),
    ]):
        rx = 1.20 + i * 1.15
        ry = 6.35
        p1, p2 = draw_resistor(ctx, ax, rx, ry, rref, orient="V", length=0.34, label_pos="RIGHT", fs=4.2)
        if d == "UP":
            draw_pwr(ax, p1[0], p1[1], rail, stub=0.10, direction="UP", fs=4.3)
            draw_net_label(ax, p2[0], p2[1] - 0.04, netn, color=C_WIRE_SIG, va="top", fs=4.2)
        else:
            draw_net_label(ax, p1[0], p1[1] + 0.04, netn, color=C_WIRE_SIG, va="bottom", fs=4.2)
            draw_gnd(ax, p2[0], p2[1], stub=0.07)

    # U_ESD_TCH (TPD4E05U06) shifted right for crisp clearance!
    uesdt = ctx.comp("U_ESD_TCH")
    etp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uesdt["pins"]}
    c_esdt = draw_ic(
        ctx, ax, 4.70, 7.65, 1.08, 1.85, "U_ESD_TCH", "TPD4E05U06", "4-Ch ESD",
        left_pins=[etp["1"], etp["2"], etp["3"], etp["4"], etp["5"]],
        right_pins=[etp["10"], etp["9"], etp["8"], etp["7"], etp["6"]],
        pin_fs=4.2, num_fs=4.0,
    )
    for pn in ("1", "2", "4", "5"):
        terminate_pin(ctx, ax, c_esdt[pn][0], c_esdt[pn][1], etp[pn][2], 6, side="LEFT", stub=0.06, fs=4.0)
    draw_gnd(ax, c_esdt["3"][0], c_esdt["3"][1], stub=0.08, direction="LEFT")
    draw_gnd(ax, c_esdt["8"][0], c_esdt["8"][1], stub=0.08, direction="RIGHT")

    # J_TOUCH (6p FPC + 2 shields) + C_TOUCH_1 cleanly below-left!
    jtch = ctx.comp("J_TOUCH")
    tp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jtch["pins"]}
    c_jt = draw_ic(
        ctx, ax, 6.50, 6.65, 1.25, 2.55, "J_TOUCH", "FH34SRJ-6S", "GT911 Touch",
        left_pins=[tp["6"], tp["2"], tp["3"], tp["4"], tp["5"], tp["1"]],
        right_pins=[tp["SH1"], tp["SH2"]],
        fill=C_CONN_FILL, pin_fs=4.6, num_fs=4.3,
    )
    for esd_pn, j_pn in (("10", "2"), ("9", "3"), ("7", "4"), ("6", "5")):
        p_a = c_esdt[esd_pn]
        p_b = c_jt[j_pn]
        mx = (p_a[0] + p_b[0]) / 2
        draw_wire(ax, [p_a, (mx, p_a[1]), (mx, p_b[1]), p_b], color=C_WIRE_SIG, lw=0.85)
    # J_TOUCH VDD + C_TOUCH_1 neatly above-right at x=6.05, y=6.35 (zero wire overlap!)
    draw_pwr(ax, c_jt["6"][0], c_jt["6"][1], "VDD_3V3_TOUCH", stub=0.14, direction="UP", fs=4.4)
    ct1, ct2 = draw_capacitor(ctx, ax, 6.00, 6.00, "C_TOUCH_1", orient="V", length=0.30, label_pos="RIGHT", fs=4.1)
    draw_pwr(ax, ct1[0], ct1[1], "VDD_3V3_TOUCH", stub=0.09, direction="UP", fs=4.2)
    draw_gnd(ax, ct2[0], ct2[1], stub=0.06)
    draw_gnd(ax, c_jt["1"][0], c_jt["1"][1], stub=0.10, direction="LEFT")
    draw_gnd(ax, c_jt["SH1"][0], c_jt["SH1"][1], stub=0.10, direction="RIGHT")
    draw_gnd(ax, c_jt["SH2"][0], c_jt["SH2"][1], stub=0.10, direction="RIGHT")

    # ZONE B (Bottom-Left): USB-C Pogo Interface (J_POGO_FPC + U_ESD_USB + R_CC1/R_CC2)
    draw_zone(ax, 0.62, 0.62, 7.60, 4.38, "USB-C POGO FPC INTERFACE (J_POGO_FPC) & USBLC6-2P6 ESD", accent="#1D4ED8")
    jpogo = ctx.comp("J_POGO_FPC")
    pp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jpogo["pins"]}
    c_jp = draw_ic(
        ctx, ax, 1.25, 1.35, 1.45, 3.05, "J_POGO_FPC", "FH34SRJ-8S", "8p Pogo FPC",
        right_pins=[pp["1"], pp["2"], pp["4"], pp["3"], pp["7"], pp["8"], pp["5"], pp["6"], pp["SH1"], pp["SH2"]],
        fill=C_CONN_FILL, pin_fs=4.7, num_fs=4.4,
    )
    # VBUS1/2 tied -> VBUS_RAW
    v1, v2 = c_jp["1"], c_jp["2"]
    draw_wire(ax, [v1, (v1[0] + 0.25, v1[1]), (v1[0] + 0.25, v2[1]), v2], color=C_WIRE_PWR, lw=1.05)
    draw_junc(ax, v1[0] + 0.25, v1[1], C_WIRE_PWR)
    draw_flag(ax, v1[0] + 0.25, v1[1], "VBUS_RAW", dest_sheets=ctx.dest_sheets("VBUS_RAW", 6), side="RIGHT", stub=0.18, fs=4.7)
    # GND pins
    for pn in ("5", "6", "SH1", "SH2"):
        draw_gnd(ax, c_jp[pn][0], c_jp[pn][1], stub=0.10, direction="RIGHT")
    # CC1/CC2 -> R_CC1/R_CC2 (5.1k) -> GND
    for pn, rref, xoff in (("7", "R_CC1", 0.55), ("8", "R_CC2", 1.35)):
        cp = c_jp[pn]
        draw_wire(ax, [cp, (cp[0] + xoff, cp[1])], color=C_WIRE_SIG, lw=0.85)
        r1, r2 = draw_resistor(ctx, ax, cp[0] + xoff, cp[1] - 0.34, rref, orient="V", length=0.32, label_pos="RIGHT", fs=4.2)
        draw_wire(ax, [(cp[0] + xoff, cp[1]), r1], color=C_WIRE_SIG, lw=0.85)
        draw_gnd(ax, r2[0], r2[1], stub=0.06)

    # U_ESD_USB (USBLC6-2P6) wired directly to USBDP/USBDN
    uesdu = ctx.comp("U_ESD_USB")
    eup = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uesdu["pins"]}
    c_eu = draw_ic(
        ctx, ax, 5.05, 2.55, 1.30, 1.55, "U_ESD_USB", "USBLC6-2P6", "USB 2.0 ESD",
        left_pins=[eup["3"], eup["1"], eup["2"]],
        right_pins=[eup["4"], eup["6"], eup["5"]],
        pin_fs=4.6, num_fs=4.3,
    )
    draw_wire(ax, [c_jp["4"], (c_jp["4"][0] + 0.65, c_jp["4"][1]), (c_jp["4"][0] + 0.65, c_eu["3"][1]), c_eu["3"]], color=C_WIRE_BUS, lw=0.95)
    draw_wire(ax, [c_jp["3"], (c_jp["3"][0] + 0.45, c_jp["3"][1]), (c_jp["3"][0] + 0.45, c_eu["1"][1]), c_eu["1"]], color=C_WIRE_BUS, lw=0.95)
    draw_net_label(ax, 3.85, c_eu["3"][1] + 0.05, "USBCONN_P", color=C_WIRE_BUS, fs=4.4)
    draw_net_label(ax, 3.85, c_eu["1"][1] - 0.06, "USBCONN_N", color=C_WIRE_BUS, va="top", fs=4.4)
    draw_gnd(ax, c_eu["2"][0], c_eu["2"][1], stub=0.10, direction="LEFT")
    draw_flag(ax, c_eu["4"][0], c_eu["4"][1], "USBCONN_P", dest_sheets=ctx.dest_sheets("USBCONN_P", 6), side="RIGHT", stub=0.14, fs=4.6)
    draw_flag(ax, c_eu["6"][0], c_eu["6"][1], "USBCONN_N", dest_sheets=ctx.dest_sheets("USBCONN_N", 6), side="RIGHT", stub=0.14, fs=4.6)
    draw_pwr(ax, c_eu["5"][0], c_eu["5"][1], "VBUS_5V", stub=0.14, direction="RIGHT", fs=4.6)

    # ZONE C (Right): microSD Storage (J_SD + U_ESD_SD + D_ESD_SDCD + Pull-ups + R_TERM_SDCLK)
    draw_zone(ax, 8.42, 1.85, 7.96, 8.18, "microSD STORAGE (J_SD DM3NW-SF-PEJ) + TPD4E05U06 ESD", accent="#15803D")

    # U_ESD_SD on left
    uesds = ctx.comp("U_ESD_SD")
    esp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uesds["pins"]}
    c_esds = draw_ic(
        ctx, ax, 10.15, 6.25, 1.25, 2.35, "U_ESD_SD", "TPD4E05U06", "SPI ESD",
        left_pins=[esp["1"], esp["2"], esp["4"], esp["5"], esp["3"]],
        right_pins=[esp["10"], esp["9"], esp["7"], esp["6"], esp["8"]],
        pin_fs=4.5, num_fs=4.2,
    )
    for pn in ("1", "2", "5"):
        terminate_pin(ctx, ax, c_esds[pn][0], c_esds[pn][1], esp[pn][2], 6, side="LEFT", stub=0.10, fs=4.4)
    # Pin 4 = SD_CLK <- R_TERM_SDCLK (27R) <- SD_CLK_SRC
    p4s = c_esds["4"]
    rck1, rck2 = draw_resistor(ctx, ax, p4s[0] - 0.45, p4s[1], "R_TERM_SDCLK", orient="H", length=0.40, label_pos="TOP_ONLY", fs=4.1)
    draw_wire(ax, [p4s, rck2], color=C_WIRE_SIG, lw=0.85)
    draw_flag(ax, rck1[0], rck1[1], "SD_CLK_SRC", dest_sheets=ctx.dest_sheets("SD_CLK_SRC", 6), side="LEFT", stub=0.08, fs=4.3)
    draw_gnd(ax, c_esds["3"][0], c_esds["3"][1], stub=0.08, direction="LEFT")
    draw_gnd(ax, c_esds["8"][0], c_esds["8"][1], stub=0.08, direction="RIGHT")

    # J_SD (14p) on right
    jsd = ctx.comp("J_SD")
    sdp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jsd["pins"]}
    c_jsd = draw_ic(
        ctx, ax, 13.70, 5.20, 1.55, 4.10, "J_SD", "DM3NW-SF-PEJ", "microSD Push-Push",
        left_pins=[sdp["4"], sdp["2"], sdp["3"], sdp["5"], sdp["7"], sdp["8"], sdp["1"], sdp["9"], sdp["6"], sdp["10"]],
        right_pins=[sdp["SH1"], sdp["SH2"], sdp["SH3"], sdp["SH4"]],
        fill=C_CONN_FILL, pin_fs=4.7, num_fs=4.4,
    )
    # Wire U_ESD_SD right pass-through directly into J_SD pins 2,3,5,7!
    for epn, jpn in (("10", "2"), ("9", "3"), ("7", "5"), ("6", "7")):
        pa, pb = c_esds[epn], c_jsd[jpn]
        mx = (pa[0] + pb[0]) / 2 + (0.15 if epn in ("10", "9") else -0.15)
        draw_wire(ax, [pa, (mx, pa[1]), (mx, pb[1]), pb], color=C_WIRE_SIG, lw=0.88)

    draw_pwr(ax, c_jsd["4"][0], c_jsd["4"][1], "VDD_3V3_SD", stub=0.20, direction="LEFT", fs=4.7)
    for pn in ("8", "1"):
        terminate_pin(ctx, ax, c_jsd[pn][0], c_jsd[pn][1], sdp[pn][2], 6, side="LEFT", stub=0.14, fs=4.4)
    # CD_SW_A (pin 9) -> D_ESD_SDCD + R_SD_CD_PU -> SD_CD_N (shifted well left clear of VSS & DAT2!)
    p9sd = c_jsd["9"]
    jx9 = p9sd[0] - 1.15
    draw_wire(ax, [p9sd, (jx9 - 0.65, p9sd[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, jx9, p9sd[1], C_WIRE_SIG)
    dsda, dsdk = draw_diode(ctx, ax, jx9, p9sd[1] - 0.42, "D_ESD_SDCD", orient="U", kind="tvs", length=0.32, label_pos="LEFT", fs=4.0)
    draw_wire(ax, [(jx9, p9sd[1]), dsdk], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, dsda[0], dsda[1], stub=0.06)
    draw_pull_res(ctx, ax, jx9 - 0.65, p9sd[1], "R_SD_CD_PU", "VDD_3V3", direction="UP", fs=4.0)
    draw_flag(ax, jx9 - 0.65, p9sd[1], "SD_CD_N", dest_sheets=ctx.dest_sheets("SD_CD_N", 6), side="LEFT", stub=0.08, fs=4.3)

    for pn in ("6", "10"):
        draw_gnd(ax, c_jsd[pn][0], c_jsd[pn][1], stub=0.10, direction="LEFT")
    for pn in ("SH1", "SH2", "SH3", "SH4"):
        draw_gnd(ax, c_jsd[pn][0], c_jsd[pn][1], stub=0.10, direction="RIGHT")

    # microSD Pull-Up Bank (5x 47k on VDD_3V3_SD) & Decoupling Bank (C_SD_1, C_SD_2) at bottom of Zone C
    sd_pus = [
        ("R_SD_CS_PU", "SD_CS_N"), ("R_SD_MOSI_PU", "SD_MOSI"), ("R_SD_MISO_PU", "SD_MISO"),
        ("R_SD_DAT1_PU", "SD_DAT1"), ("R_SD_DAT2_PU", "SD_DAT2"),
    ]
    for i, (rref, netn) in enumerate(sd_pus):
        rx = 8.90 + i * 0.95
        ry = 3.15
        p1, p2 = draw_resistor(ctx, ax, rx, ry, rref, orient="V", length=0.34, label_pos="RIGHT", fs=4.1)
        draw_pwr(ax, p1[0], p1[1], "VDD_3V3_SD", stub=0.10, direction="UP", fs=4.2)
        draw_net_label(ax, p2[0], p2[1] - 0.04, netn, color=C_WIRE_SIG, va="top", fs=4.1)

    draw_decoupling_bank(ctx, ax, 14.15, 3.15, "VDD_3V3_SD", ["C_SD_1", "C_SD_2"], spacing=1.00, title="microSD VDD Decoupling")

    draw_note_box(
        ax, 8.58, 1.96, 7.64, 0.58,
        "microSD CARD-DETECT SWITCH POLARITY (J_SD)",
        [
            "• Hirose DM3NW-SF-PEJ Normally-Closed (NC) switch: 1 = card inserted, 0 = empty slot.",
            "• Pin 9 (CD_SW_A -> SD_CD_N) shorts to GND (Pin 10 CD_SW_B) when empty; opens HIGH via R_SD_CD_PU (47k) on insert.",
        ],
        style="info",
    )

    pdf.savefig(fig)
    plt.close(fig)


def render_bao1x_sheet7(ctx, pdf):
    fig, ax = new_sheet(ctx, 7, BAO1X_SHEET_TITLES[6])

    # ZONE A (Left): 5x Tactile Buttons (EVQP7A01P) + Pull-ups + ESD
    draw_zone(ax, 0.62, 4.35, 7.60, 5.68, "USER TACTILE BUTTONS (5x EVQP7A01P), PULL-UPS & ESD", accent=C_NAVY)

    btns = [
        ("SW_PWR", "BTN_PWR_SENSE_N", "R_BTN_PWR_PU", None),
        ("SW_DN_RIGHT", "BTN_DN_RIGHT_N", "R_BTN_DN_PU", None),
        ("SW_UP_LEFT", "BTN_UP_LEFT_N", "R_BTN_UP_PU", "D_ESD_UP"),
        ("SW_RST", "SW_RST_NODE", None, None),
        ("SW_PROG", "SW_PROG_NODE", None, None),
    ]
    for i, (sw, netn, rpu, desd) in enumerate(btns):
        by = 9.20 - i * 0.96
        p1, p2 = draw_switch(ctx, ax, 1.55, by, sw, fs=4.8)
        draw_gnd(ax, p2[0], p2[1], stub=0.14, direction="RIGHT")
        # Wire left side -> pull-up / ESD -> flag
        sx = p1[0] - 0.15
        draw_wire(ax, [p1, (sx, by)], color=C_WIRE_SIG, lw=0.85)
        if rpu:
            # Put pull-up to the right-top of a horizontal bus going right? Better: place switch on right, wire left!
            pass
        # Actually wire cleanly to the right past GND or wire left cleanly:
        # Let's draw a clean wire going RIGHT above/below switch? No — even cleaner: put switch at x=3.10, GND on right, signal on left!
    # Wait — let's re-do that cleanly with switch at x=3.35! (Remove the half-loop above before running — we haven't run it yet!)
    plt.close(fig)

    fig, ax = new_sheet(ctx, 7, BAO1X_SHEET_TITLES[6])
    draw_zone(ax, 0.62, 4.35, 7.60, 5.68, "USER TACTILE BUTTONS (5x EVQP7A01P), PULL-UPS & ESD", accent=C_NAVY)
    for i, (sw, netn, rpu, desd) in enumerate(btns):
        by = 8.95 - i * 0.94
        p1, p2 = draw_switch(ctx, ax, 3.65, by, sw, fs=4.8)
        draw_gnd(ax, p2[0], p2[1], stub=0.16, direction="RIGHT")
        jx = 2.65
        draw_wire(ax, [(jx, by), p1], color=C_WIRE_SIG, lw=0.9)
        if rpu:
            draw_pull_res(ctx, ax, jx, by, rpu, "VDD_3V3", direction="UP", fs=4.0)
        if desd:
            da, dk = draw_diode(ctx, ax, jx + 0.42, by - 0.34, desd, orient="U", kind="tvs", length=0.28, label_pos="RIGHT", fs=3.9)
            draw_junc(ax, jx + 0.42, by, C_WIRE_SIG)
            draw_wire(ax, [(jx + 0.42, by), dk], color=C_WIRE_SIG, lw=0.8)
            draw_gnd(ax, da[0], da[1], stub=0.05)
        draw_flag(ax, jx, by, netn, dest_sheets=ctx.dest_sheets(netn, 7), side="LEFT", stub=0.14, fs=4.5)

    # U_ESD_BTN (TPD4E05U06) on right side of Zone A
    uesdb = ctx.comp("U_ESD_BTN")
    ebp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uesdb["pins"]}
    c_eb = draw_ic(
        ctx, ax, 5.95, 6.40, 1.25, 2.50, "U_ESD_BTN", "TPD4E05U06", "Button ESD",
        left_pins=[ebp["1"], ebp["2"], ebp["3"], ebp["4"], ebp["5"]],
        right_pins=[ebp["10"], ebp["9"], ebp["8"], ebp["7"], ebp["6"]],
        pin_fs=4.4, num_fs=4.2,
    )
    for pn in ("1", "2", "4", "5"):
        terminate_pin(ctx, ax, c_eb[pn][0], c_eb[pn][1], ebp[pn][2], 7, side="LEFT", stub=0.08, fs=4.2)
    draw_gnd(ax, c_eb["3"][0], c_eb["3"][1], stub=0.08, direction="LEFT")
    draw_gnd(ax, c_eb["8"][0], c_eb["8"][1], stub=0.08, direction="RIGHT")
    for pn in ("10", "9", "7", "6"):
        draw_net_label(ax, c_eb[pn][0] + 0.05, c_eb[pn][1], "FT", color=C_MUTED, ha="left", va="center", fs=4.0)

    # ZONE B (Top-Right): 10-Pin AON Debug Header (J_DBG) + Pull-ups
    draw_zone(ax, 8.42, 6.20, 7.96, 3.83, "10-PIN ALWAYS-ON DEBUG HEADER (J_DBG) & UART PULL-UPS", accent=C_NAVY)
    jdbg = ctx.comp("J_DBG")
    dp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jdbg["pins"]}
    c_jdbg = draw_ic(
        ctx, ax, 11.40, 6.65, 1.85, 2.85, "J_DBG", "DBG_2x5_AON", "2x5 1.27mm",
        left_pins=[dp["1"], dp["3"], dp["5"], dp["7"], dp["9"]],
        right_pins=[dp["2"], dp["4"], dp["6"], dp["8"], dp["10"]],
        fill=C_CONN_FILL, pin_fs=4.9, num_fs=4.5,
    )
    draw_pwr(ax, c_jdbg["1"][0], c_jdbg["1"][1], "VDD_3V3", stub=0.16, direction="LEFT", fs=4.7)
    draw_gnd(ax, c_jdbg["2"][0], c_jdbg["2"][1], stub=0.14, direction="RIGHT")
    for pn in ("3", "5", "7", "9"):
        terminate_pin(ctx, ax, c_jdbg[pn][0], c_jdbg[pn][1], dp[pn][2], 7, side="LEFT", stub=0.14, fs=4.6)
    for pn in ("6", "10"):
        terminate_pin(ctx, ax, c_jdbg[pn][0], c_jdbg[pn][1], dp[pn][2], 7, side="RIGHT", stub=0.14, fs=4.6)
    # Pin 4 UART2_RX + R_DBG_RX_PU, Pin 8 ESP_RX + R_DBG_ESPRX_PU (staggered past BAO_AORST_N!)
    for pn, rref, joff in (("4", "R_DBG_RX_PU", 0.42), ("8", "R_DBG_ESPRX_PU", 1.15)):
        sp = c_jdbg[pn]
        jx = sp[0] + joff
        draw_wire(ax, [sp, (jx, sp[1])], color=C_WIRE_SIG, lw=0.85)
        draw_pull_res(ctx, ax, jx, sp[1], rref, "VDD_3V3", direction="UP", fs=4.1)
        draw_flag(ax, jx, sp[1], dp[pn][2], dest_sheets=ctx.dest_sheets(dp[pn][2], 7), side="RIGHT", stub=0.10, fs=4.4)

    # ZONE C (Bottom-Left): Mechanical Mounting Holes (H1..H4) & Optical Fiducials (FID_*)
    draw_zone(ax, 0.62, 0.62, 7.60, 3.50, "MECHANICAL MOUNTING HOLES (4x M1.4 PTH -> GND) & FIDUCIALS", accent=C_SLATE)
    for i, mh in enumerate(["H1", "H2", "H3", "H4"]):
        ctx.mark_comp(mh)
        mx = 1.45 + i * 1.65
        my = 3.10
        ax.add_patch(Circle((mx, my), 0.16, fc="#E2E8F0", ec=C_NAVY, lw=1.1, zorder=8))
        ax.add_patch(Circle((mx, my), 0.08, fc="#FFFFFF", ec=C_NAVY, lw=0.8, zorder=9))
        ax.text(mx, my + 0.21, mh, ha="center", va="bottom", fontsize=5.2, fontweight="bold", color=C_NAVY)
        ax.text(mx, my - 0.22, "M1.4 PTH", ha="center", va="top", fontsize=4.3, color=C_SLATE)
        draw_wire(ax, [(mx + 0.16, my), (mx + 0.36, my)], color=C_GND_SYM, lw=0.9)
        draw_gnd(ax, mx + 0.36, my, stub=0.12, direction="DOWN")

    fids = ["FID_F1", "FID_F2", "FID_F3", "FID_B1", "FID_B2", "FID_B3"]
    for i, fd in enumerate(fids):
        ctx.mark_comp(fd)
        fx = 1.25 + i * 1.15
        fy = 1.40
        ax.add_patch(Circle((fx, fy), 0.14, fill=False, ec=C_SLATE, lw=0.8, ls="--", zorder=8))
        ax.add_patch(Circle((fx, fy), 0.055, fc="#D97706", ec=C_NAVY, lw=0.7, zorder=9))
        ax.text(fx, fy + 0.19, fd, ha="center", va="bottom", fontsize=4.8, fontweight="bold", color=C_NAVY)
        ax.text(fx, fy - 0.18, "1.0mm Optical", ha="center", va="top", fontsize=4.0, color=C_MUTED)

    # ZONE D (Bottom-Right above Title Block): Complete 24x Test Point Assignment Table
    draw_zone(ax, 8.42, 1.85, 7.96, 4.15, "COMPLETE TEST POINT ASSIGNMENT TABLE (24x PROBE PADS)", accent=C_NAVY)
    tps = sorted([c for c in ctx.phys_comps.values() if c["category"] == "tp"], key=lambda x: x["ref"])
    for c in tps:
        ctx.mark_comp(c["ref"])
    half = (len(tps) + 1) // 2
    tp_l = [[c["ref"], c["pins"][0]["net"], f"SH {','.join(str(s) for s in ctx.net_sheets.get(c['pins'][0]['net'], [7]))}"] for c in tps[:half]]
    tp_r = [[c["ref"], c["pins"][0]["net"], f"SH {','.join(str(s) for s in ctx.net_sheets.get(c['pins'][0]['net'], [7]))}"] for c in tps[half:]]
    draw_table(ax, 8.60, 5.68, [1.15, 1.75, 0.80], ["TP Ref", "Connected Net", "Sheets"], tp_l, row_h=0.265, hdr_h=0.25, fs=4.7, col_aligns=["left", "left", "center"])
    draw_table(ax, 12.50, 5.68, [1.15, 1.75, 0.80], ["TP Ref", "Connected Net", "Sheets"], tp_r, row_h=0.265, hdr_h=0.25, fs=4.7, col_aligns=["left", "left", "center"])

    pdf.savefig(fig)
    plt.close(fig)


def generate_bao1x_pdf(base_dir, out_pdf):
    ctx = BoardContext(os.path.join(base_dir, "pcb_bao1x_c5"), BAO1X_SHEET_MAP, BAO1X_SHEET_TITLES, "BAOINK-X4P")
    os.makedirs(os.path.dirname(out_pdf), exist_ok=True)
    with PdfPages(out_pdf) as pdf:
        d = pdf.infodict()
        d["Title"] = "BaoInk-X4P Rev K — Engineering Schematics"
        d["Author"] = "XTEink X4 Pro Hardware Engineering"
        d["Subject"] = "8-Sheet ANSI B Vector Engineering Schematics (Baochip-1x + ESP32-C5HF4)"
        d["CreationDate"] = datetime(2026, 12, 25, 0, 0, 0)
        render_bao1x_sheet1(ctx, pdf)
        render_bao1x_sheet2(ctx, pdf)
        render_bao1x_sheet3(ctx, pdf)
        render_bao1x_sheet4(ctx, pdf)
        render_bao1x_sheet5(ctx, pdf)
        render_bao1x_sheet6(ctx, pdf)
        render_bao1x_sheet7(ctx, pdf)
        draw_bom_summary_sheet(ctx, pdf, 8, [
            "• Main SoC: Baochip-1x WLCSP-71 (0.859V core via TPS62825 + 3.3V IO/ANA via FB_ANA).",
            "• Deep Sleep: 519.75 uA (88.2 days on 1100 mAh HV-LiPo) with 4x TPS22919DCKR OFF.",
            "• Zero-Backfeed Isolation: 2x SN74AXC4T774RSVR Ioff bridge + Q_WIFI_ISO1 + Q_I2C_TCH.",
            "• Wi-Fi 6 / BLE 5: ESP32-C5HF4-V1.2 + Y_C5_32K + 50Ω CPWG C-L-C Pi-Match -> ANT1.",
            "• Frontlight & EPD: High-side SI2301CDS gate (0.01 uA off) + +/-20V EPD charge pump.",
        ])
    n_c, n_p = ctx.verify_completeness()
    print(f"[BAOINK-X4P] SUCCESS -> {out_pdf} | 8 sheets | {n_c}/{n_c} comps | {n_p}/{n_p} pins | SHA={ctx.netlist_sha}")
    return ctx


# ==============================================================================
# BOARD 2: TTINK-X4P REV K (pcb_tt27a_c5) — 9 SHEETS, 277/277 COMPS
# ==============================================================================
TT27A_SHEET_TITLES = [
    "System Architecture, Power Tree, K2 Sleep Budget (210.3 uA) & Sheet Index",
    "TTIHP27a ASIC (65p QFN), QSPI Flash/PSRAM, Latch & Rev K K2 Y_TT Clock-Gate",
    "Power Input, BQ25185 Charger, 3.3V Buck, 1.25V LDO & 4x TPS22919 Switches",
    "Wi-Fi/BLE Co-Processor (ESP32-C5), U_FOUT_BUF, RF Pi-Match & SN74AXC4T774",
    "E-Paper Display (J_EPD), Bus Mux (U_EPD_ISO/BUF), +/-20V Boost & Frontlight",
    "Capacitive Touch (GT911), microSD + U_SD_MUX & USB-C Pogo (J_POGO_FPC)",
    "Always-On I2C Sensors: PCAL6416A (0x20), Epson RX8130CE (0x32) & CW2017 (0x63)",
    "User Buttons, Schottky Wake/Reset OR-ing, Dual Debug Headers, TPs & Mech",
    "Active IC & Critical Component BOM + Rev K Verification Summary",
]


__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
