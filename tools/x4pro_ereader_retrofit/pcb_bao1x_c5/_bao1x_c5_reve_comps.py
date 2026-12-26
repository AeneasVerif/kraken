from _bao1x_c5_reve_pins import *
from _bao1x_c5_reve_comps_p2 import _populate_build_bao1x_c5_reve_components_p2

def build_bao1x_c5_reve_components() -> List[CompDef]:
    comps: List[CompDef] = []
    anchored: set = set()

    def add(c: CompDef, anch: bool = False) -> None:
        comps.append(c)
        if anch:
            anchored.add(c.ref)

    # -------------------------------------------------------------------------
    # 0. PWR_FLAG SYMBOLS (ONLY on passive-fed power_in rails -> 0 KiCad ERC errors!)
    #    Note: VSYS is driven by U_CHG.1 (power_out), VDD_3V3_PERIPH/SD/TOUCH by U_PERIPH_SW.6 /
    #          U_SD_SW.6 / U_TOUCH_SW.6 (power_out), VDD_3V3_WIFI_SW by U_WIFI_SW.6 (power_out),
    #          VDD_2V5_BAO_INT by U1.C1 (power_out), VDD_BAO_AO by U1.E6 (power_out),
    #          EPD_VDD_1V8_INT by J_EPD.18 (power_out).
    # -------------------------------------------------------------------------
    pwr_flag_nets = [
        "GND", "VBUS_5V", "VBAT_1S", "CW_VDD",
        "VDD_3V3", "VDD_0V86_BAO", "VDD_3V3_BAO_ANA",
        "VDD_3V3_WIFI", "EPD_VGH", "EPD_VGL",
        "VSYS_FL", "FL_COOL_A", "FL_WARM_A",
    ]
    for idx, pnet in enumerate(pwr_flag_nets, start=1):
        add(CompDef(
            ref=f"#FLG{idx:02d}", value="PWR_FLAG", footprint="", mpn="", lcsc="",
            x=0.0, y=0.0, height_mm=0.0, body_w=0.0, body_h=0.0,
            category="pwr_flag", subsystem="Power Tree",
            pins=[PinDef("1", "pwr", pnet, "power_out")],
        ))

    # -------------------------------------------------------------------------
    # 1. OEM M1.4 MOUNTING HOLES & 3+3 ASYMMETRIC FIDUCIALS
    # -------------------------------------------------------------------------
    for ref, hx, hy, _ in MOUNTING_HOLES:
        add(CompDef(
            ref=ref, value="M1.4_PTH", footprint="MountingHole_M1.4_PTH", mpn="M1.4-BOSS", lcsc="",
            x=hx, y=hy, layer="F.Cu", height_mm=0.0, body_w=2.2, body_h=2.2,
            category="mh", subsystem="Debug & Mech", paste_exempt=True,
            notes=f"OEM M1.4 grounded boss {ref} (1.4mm drill, O2.80mm ISO 7380/DIN 7985 screw keepout, 4-spoke thermal relief)",
            pins=[PinDef("1", "GND", "GND", "passive")],
        ), anch=True)

    fids = [
        ("FID_F1", "F.Cu", 56.4,  8.6),
        ("FID_F2", "F.Cu", 19.6, 36.8),
        ("FID_F3", "F.Cu", 59.8, 22.0),
        ("FID_B1", "B.Cu", 56.4,  8.6),
        ("FID_B2", "B.Cu", 19.6, 36.8),
        ("FID_B3", "B.Cu", 59.8, 22.0),
    ]
    for fref, flay, fx, fy in fids:
        add(CompDef(
            ref=fref, value="FID_1MM", footprint="Fiducial_1mm_Mask2mm", mpn="FID-1MM", lcsc="",
            x=fx, y=fy, layer=flay, height_mm=0.0, body_w=1.0, body_h=1.0,
            category="fiducial", subsystem="Debug & Mech", paste_exempt=True,
            notes=f"Asymmetric scalene global fiducial on {flay} (1mm Cu, 2mm mask, 3mm keepout, 0% paste)",
        ), anch=True)

    # -------------------------------------------------------------------------
    # 2. ANCHORED CONNECTORS, ANTENNA & PERIMETER SWITCHES (ALL F.Cu <= 1.30 mm)
    # -------------------------------------------------------------------------
    # U_WIFI declared BEFORE ANT1 so dual-feed RF launches cleanly U_WIFI -> 0402 CLC Pi-Match -> ANT1!
    # Nudged +0.6 mm east to x=21.2 so 3-element 0402 CLC Pi-networks sit cleanly in MLCC_SAFE_POLY beside Pins 42 & 48!
    add(CompDef(
        ref="U_WIFI", value="ESP32-C5HF4-V1.2", footprint="QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm",
        mpn="ESP32-C5HF4-V1.2", lcsc="C54951939", x=21.2, y=12.6, rot=90.0, layer="F.Cu",
        height_mm=0.90, body_w=6.4, body_h=6.4, category="ic", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_v=3.6, working_v=3.32, unit_usd=3.71,
        notes="Espressif ESP32-C5HF4-V1.2 active QFN-48 (C54951939, 4MB in-package flash, Pins 26-32=NC, 4.70x4.70 EPAD, 48MHz XTAL, dual-feed ANT_2G/ANT_5G + 3-element CLC Pi-Match)",
        pins=build_esp32c5hf4_reve_pins(),
    ), anch=True)

    # ANT1: Exact 8.50 x 1.60 mm 4-Pin Dual-Feed Johanson 2450AD46A5400001E (NO diplexer!)
    add(CompDef(
        ref="ANT1", value="2450AD46A5400001E", footprint="Johanson_2450AD46A5400_8.5x1.6mm",
        mpn="2450AD46A5400001E", lcsc="", x=ANT_RECOMMENDED_POSE["x"], y=ANT_RECOMMENDED_POSE["y"],
        rot=ANT_RECOMMENDED_POSE["rot"], layer="F.Cu", height_mm=1.30, body_w=8.50, body_h=1.60,
        category="rf", subsystem="Wi-Fi/BLE (ESP32-C5)", unit_usd=1.10,
        notes="Johanson 2450AD46A5400001E dual-feed 2.4/5GHz ceramic antenna (Pin 1=5G, Pin 2=2.4G, Pins 3/4=NC floating; 0 diplexer loss!)",
        pins=[
            PinDef("1", "5G_FEED", "WIFI_RF_5G", "passive"),
            PinDef("2", "2G_FEED", "WIFI_RF_2G", "passive"),
            PinDef("3", "NC3",     "NC_ANT3",    "no_connect"),
            PinDef("4", "NC4",     "NC_ANT4",    "no_connect"),
        ],
    ), anch=True)

    # J_SD: Hirose DM3NW-SF-PEJ(800) ultra-low-profile 1.15 mm push-push microSD (SPIM1!)
    add(CompDef(
        ref="J_SD", value="DM3NW-SF-PEJ", footprint="Hirose_DM3NW-SF-PEJ",
        mpn="DM3NW-SF-PEJ(800)", lcsc="C6832162", x=31.4, y=6.4, layer="F.Cu",
        height_mm=1.15, body_w=11.4, body_h=11.4, category="conn", subsystem="Storage (microSD)",
        rated_v=3.6, working_v=3.32, rated_current_a=0.50, unit_usd=1.36,
        notes="Hirose 1.15mm push-push microSD (C6832162, SPIM1 4-wire SPI; DAT1/DAT2 pulled up via 47k to VDD_3V3_SD per R1-L07)",
        pins=[
            PinDef("1",   "DAT2",     "SD_DAT2",    "passive"),
            PinDef("2",   "CD_DAT3",  "SD_CS_N",    "passive"),
            PinDef("3",   "CMD",      "SD_MOSI",    "passive"),
            PinDef("4",   "VDD",      "VDD_3V3_SD", "power_in"),
            PinDef("5",   "CLK",      "SD_CLK",     "passive"),
            PinDef("6",   "VSS",      "GND",        "power_in"),
            PinDef("7",   "DAT0",     "SD_MISO",    "passive"),
            PinDef("8",   "DAT1",     "SD_DAT1",    "passive"),
            PinDef("9",   "CD_SW_A",  "SD_CD_N",    "passive"),
            PinDef("10",  "CD_SW_B",  "GND",        "passive"),
            PinDef("SH1", "SH1",      "GND",        "passive"),
            PinDef("SH2", "SH2",      "GND",        "passive"),
            PinDef("SH3", "SH3",      "GND",        "passive"),
            PinDef("SH4", "SH4",      "GND",        "passive"),
        ],
    ), anch=True)

    # J_EPD: 24-pin 0.5 mm bottom-contact Hirose FH34SRJ-24S-0.5SH(50) (1.00 mm height)
    epd_pins = [
        ("1",  "NC1",   "NC_EPD_1",         "no_connect"),
        ("2",  "GDR",   "EPD_GDR",          "passive"),
        ("3",  "RESE",  "EPD_RESE",         "passive"),
        ("4",  "NC4",   "NC_EPD_4",         "no_connect"),
        ("5",  "VSH2",  "EPD_VSH2",         "passive"),
        ("6",  "TSCL",  "NC_EPD_6",         "no_connect"),
        ("7",  "TSDA",  "NC_EPD_7",         "no_connect"),
        ("8",  "BS1",   "GND",              "passive"),     # Rev G P03: direct GND copper tie (R_BS1_0R removed)
        ("9",  "BUSY",  "EPD_BUSY",         "passive"),
        ("10", "RES#",  "EPD_RST_N",        "passive"),
        ("11", "D/C#",  "EPD_DC_N",         "passive"),
        ("12", "CS#",   "BAO_EPD_CS_N",     "passive"),
        ("13", "SCL",   "BAO_EPD_SCLK",     "passive"),
        ("14", "SDA",   "BAO_EPD_MOSI",     "passive"),
        ("15", "VDDIO", "VDD_3V3_PERIPH",   "power_in"),
        ("16", "VCI",   "VDD_3V3_PERIPH",   "power_in"),
        ("17", "VSS",   "GND",              "power_in"),
        ("18", "VDD1V8","EPD_VDD_1V8_INT",  "power_out"),  # Isolated 1.8V internal reg -> 1uF + TP ONLY!
        ("19", "VPP",   "NC_EPD_19",        "no_connect"),
        ("20", "VSH1",  "EPD_VSH1",         "passive"),
        ("21", "VGH",   "EPD_VGH",          "power_in"),
        ("22", "VSL",   "EPD_VSL",          "passive"),
        ("23", "VGL",   "EPD_VGL",          "power_in"),
        ("24", "VCOM",  "EPD_VCOM",         "passive"),
        ("SH1","SH1",   "GND",              "passive"),
        ("SH2","SH2",   "GND",              "passive"),
    ]
    add(CompDef(
        ref="J_EPD", value="FH34SRJ-24S-0.5SH", footprint="FH34SRJ-24S-0.5SH",
        mpn="FH34SRJ-24S-0.5SH(50)", lcsc="C324726", x=30.6, y=40.9, layer="F.Cu",
        height_mm=1.00, body_w=14.6, body_h=4.0, category="conn", subsystem="EPD Display & Boost",
        rated_v=50.0, working_v=20.0, rated_current_a=0.50, unit_usd=0.29,
        notes="OEM 24-pin 0.5mm bottom-contact ZIF for SE0428NQW02-MWS-A0 / GDEY0426T82 (C324726; Pin 18 1.8V isolated; Pin 8 BS1=GND direct!)",
        pins=[PinDef(*p) for p in epd_pins],
    ), anch=True)

    # J_POGO_FPC: 8-pin 0.5 mm bottom-contact ZIF (mates OEM X4-2 PRO V05 RH flex; clean IPC-7351B courtyard halo vs J_EPD!)
    add(CompDef(
        ref="J_POGO_FPC", value="FH34SRJ-8S-0.5SH", footprint="FH34SRJ-8S-0.5SH",
        mpn="FH34SRJ-8S-0.5SH(50)", lcsc="C88372", x=42.4, y=36.1, layer="F.Cu",
        height_mm=1.00, body_w=6.8, body_h=3.8, category="conn", subsystem="USB & Pogo",
        rated_v=50.0, working_v=5.0, rated_current_a=1.00, unit_usd=0.12,
        notes="8-pin 0.5mm ZIF mating X4-2 PRO V05 RH magnetic pogo flex (C88372) -> F_VBUS 1.0A PTC + SMF7.5A + USBLC6",
        pins=[
            PinDef("1",   "VBUS1", "VBUS_RAW",  "passive"),
            PinDef("2",   "VBUS2", "VBUS_RAW",  "passive"),
            PinDef("3",   "USBDN", "USBCONN_N", "passive"),
            PinDef("4",   "USBDP", "USBCONN_P", "passive"),
            PinDef("5",   "GND1",  "GND",       "passive"),
            PinDef("6",   "GND2",  "GND",       "passive"),
            PinDef("7",   "CC1",   "USB_CC1",   "passive"),
            PinDef("8",   "CC2",   "USB_CC2",   "passive"),
            PinDef("SH1", "SH1",   "GND",       "passive"),
            PinDef("SH2", "SH2",   "GND",       "passive"),
        ],
    ), anch=True)

    # J_TOUCH: 6-pin 0.5 mm bottom-contact ZIF (VERBATIM MY181FPCC: 1=GND, 2=RST, 3=SCL, 4=SDA, 5=INT, 6=VDD)
    # Placed right above GT911_COF_LANDING (y=21.8..34.8) leaving x=10..13.5 clear for RF CPWG!
    add(CompDef(
        ref="J_TOUCH", value="FH34SRJ-6S-0.5SH", footprint="FH34SRJ-6S-0.5SH",
        mpn="FH34SRJ-6S-0.5SH(50)", lcsc="C224194", x=17.4, y=19.6, layer="F.Cu",
        height_mm=1.00, body_w=5.8, body_h=3.6, category="conn", subsystem="Touch (GT911)",
        rated_v=50.0, working_v=3.32, rated_current_a=0.50, unit_usd=0.09,
        notes="6-pin bottom-contact ZIF for MY181FPCC GT911 touch ribbon (C224194; 1:GND,2:RST,3:TOUCH_SCL,4:TOUCH_SDA,5:INT,6:VDD; 0V isolated via Q_I2C_TCH)",
        pins=[
            PinDef("1",   "GND", "GND",           "power_in"),
            PinDef("2",   "RST", "TOUCH_RST_N",   "passive"),
            PinDef("3",   "SCL", "TOUCH_SCL",     "passive"),
            PinDef("4",   "SDA", "TOUCH_SDA",     "passive"),
            PinDef("5",   "INT", "TOUCH_INT_N",   "passive"),
            PinDef("6",   "VDD", "VDD_3V3_TOUCH", "power_in"),
            PinDef("SH1", "SH1", "GND",           "passive"),
            PinDef("SH2", "SH2", "GND",           "passive"),
        ],
    ), anch=True)

    # J_FL: 6-pin 0.5 mm bottom-contact ZIF (OEM MY181LFPCB dual independent constant-current TPS61165DRVR strings!)
    add(CompDef(
        ref="J_FL", value="FH34SRJ-6S-0.5SH", footprint="FH34SRJ-6S-0.5SH",
        mpn="FH34SRJ-6S-0.5SH(50)", lcsc="C224194", x=4.45, y=41.85, layer="F.Cu",
        height_mm=1.00, body_w=5.8, body_h=3.6, category="conn", subsystem="Frontlight",
        rated_v=50.0, working_v=21.0, rated_current_a=0.50, unit_usd=0.09,
        notes="6-pin bottom-contact ZIF for MY181LFPCB dual warm/cool frontlight (C224194; 1/2=A_COOL/K_COOL, 3/4=A_WARM/K_WARM, 5=NC, 6=GND — dual TPS61165DRVR 20mA CC!)",
        pins=[
            PinDef("1",   "A_COOL", "FL_COOL_A",  "power_in"),
            PinDef("2",   "K_COOL", "FL_COOL_FB", "passive"),
            PinDef("3",   "A_WARM", "FL_WARM_A",  "power_in"),
            PinDef("4",   "K_WARM", "FL_WARM_FB", "passive"),
            PinDef("5",   "NC5",    "NC_FL_5",    "no_connect"),
            PinDef("6",   "GND",    "GND",        "passive"),
            PinDef("SH1", "SH1",    "GND",        "passive"),
            PinDef("SH2", "SH2",    "GND",        "passive"),
        ],
    ), anch=True)

    # J_BAT: Flush 0.10 mm 3-pad battery wire solder pads (NOT 2.90 mm JST SM02B!)
    add(CompDef(
        ref="J_BAT", value="J_BAT_3P_FLUSH", footprint="J_BAT_SolderPads_3P",
        mpn="TW236257-SOLDER3P", lcsc="", x=57.6, y=42.2, layer="F.Cu",
        height_mm=0.10, body_w=5.0, body_h=2.2, category="conn", subsystem="Power Tree",
        rated_v=10.0, working_v=4.35, rated_current_a=2.00, unit_usd=0.00,
        notes="Flush 0.10mm 3-pad solder land for TW 236257 1100mAh 4.35V HV-LiPo (1=VBAT_RAW->F_BAT, 2=BAT_NTC, 3=GND)",
        pins=[
            PinDef("1", "VBAT+", "VBAT_RAW", "passive"),
            PinDef("2", "NTC",   "BAT_NTC",  "passive"),
            PinDef("3", "GND",   "GND",      "passive"),
        ],
    ), anch=True)

    # 5 Low-Profile Perimeter Tactile Switches: Panasonic EVQP7A01P (Drawing No. 1, docs/datasheets/panasonic_evqp7.pdf p.2)
    # 1.35 mm height, 3.5 x 2.9 mm body, 2.2 N, 0 boss holes, 4 flat SMD pads: {1, 1B=1'} signal pair & {2, 2B=2'} GND pair!
    # Local +y (2/2B) is knob actuation direction -> every switch rotated so knob ray exits nearest outer perimeter edge (R2-H4)!
    switches = [
        ("SW_PWR",      "BTN_PWR_SENSE_N", 54.4,  2.4, 180.0, "Top-right OEM Power button (EVQP7A01P Drawing No.1 flat SMD, rot=180 outward -y, 1.35mm, 2.2N)"),
        ("SW_DN_RIGHT", "BTN_DN_RIGHT_N",  60.6, 13.0,  90.0, "Upper-right wing Next/Down button (EVQP7A01P Drawing No.1 flat SMD, rot=90 outward +x, 1.35mm, 2.2N)"),
        ("SW_RST",      "SW_RST_NODE",     60.6, 30.2,  90.0, "Lower-right wing hardware AORSTn Reset switch (EVQP7A01P Drawing No.1 flat SMD, rot=90 outward +x, 1.35mm, 2.2N)"),
        ("SW_UP_LEFT",  "BTN_UP_LEFT_N",    1.9, 24.6, 270.0, "Lower-left wing Prev/Up button (EVQP7A01P Drawing No.1 flat SMD, rot=270 outward -x, 1.35mm, 2.2N)"),
        ("SW_PROG",     "SW_PROG_NODE",    60.6, 37.2,  90.0, "Recessed bootloader / PC13 USB-SE0 switch (EVQP7A01P Drawing No.1 flat SMD, rot=90 outward +x, 1.35mm, 1.0k R_PROG_LIM + 100k R_PROG_PU)"),
    ]
    for sref, snet, sx, sy, srot, snote in switches:
        add(CompDef(
            ref=sref, value="EVQP7A01P", footprint="SW_Side_Tactile", mpn="EVQP7A01P", lcsc="C79167",
            x=sx, y=sy, rot=srot, layer="F.Cu", height_mm=1.35, body_w=3.5, body_h=2.9,
            category="sw", subsystem="Buttons & Wake", rated_v=12.0, working_v=3.32, rated_current_a=0.05,
            unit_usd=0.18, notes=snote,
            pins=[
                PinDef("1",  "1",  snet,  "passive"),
                PinDef("1B", "1'", snet,  "passive"),
                PinDef("2",  "2",  "GND", "power_in"),
                PinDef("2B", "2'", "GND", "power_in"),
            ],
        ), anch=True)

    # J_DBG: Always-on 10-pad 1.27 mm flat ENIG debug strip on B.Cu OUTSIDE GT911_COF (x>20.2 -> instant vias!) & outside U1 apron!
    add(CompDef(
        ref="J_DBG", value="DBG_2x5_AON", footprint="PinHeader_2x05",
        mpn="TP-DBG-2X5-ENIG", lcsc="", x=25.6, y=30.0, rot=0.0, layer="B.Cu",
        height_mm=0.05, body_w=6.8, body_h=2.8, category="conn", subsystem="Debug & Mech",
        paste_exempt=True, rated_v=5.0, working_v=3.32, unit_usd=0.00,
        notes="Always-on 2x5 1.27mm flat ENIG debug header (0% paste; ESP_UART/EN/BOOT isolated via Q_ESP_UART_ISO & Q_ESP_DBG_ISO pass-FETs!)",
        pins=[
            PinDef("1",  "3V3_AON",   "VDD_3V3",      "passive"),
            PinDef("2",  "GND",       "GND",          "passive"),
            PinDef("3",  "UART2_TX",  "DBG_UART2_TX", "passive"),
            PinDef("4",  "UART2_RX",  "DBG_UART2_RX", "passive"),
            PinDef("5",  "DUART",     "BAO_DUART",    "passive"),
            PinDef("6",  "AORSTn",    "BAO_AORST_N",  "passive"),
            PinDef("7",  "ESP_TX",    "DBG_ESP_TX",   "passive"),
            PinDef("8",  "ESP_RX",    "DBG_ESP_RX",   "passive"),
            PinDef("9",  "ESP_EN",    "DBG_ESP_EN",   "passive"),
            PinDef("10", "ESP_BOOT",  "DBG_ESP_BOOT", "passive"),
        ],
    ), anch=True)

    # -------------------------------------------------------------------------
    # 3. MAIN SILICON ICS ON F.Cu (100% VERIFIED DATASHEET PINOUTS & PACKAGES)
    # -------------------------------------------------------------------------
    # U1: Baochip-1x WLCSP-71 at (33.4, 22.0, rot=180) — H1..H7 face NORTH into Y1/J_SD, A2/B1/D1 face SE into U5, A7..9 face SW into FL, D9/E9 face W into J_DBG!
    add(CompDef(
        ref="U1", value="Baochip-1x", footprint="WLCSP-71_9x8_4.062x3.762mm",
        mpn="BAOCHIP-1X-WLCSP71", lcsc="", x=33.4, y=22.0, rot=180.0, layer="F.Cu",
        height_mm=0.65, body_w=4.1, body_h=3.8, category="ic", subsystem="Baochip-1x SoC",
        rated_v=3.6, working_v=3.32, unit_usd=6.50,
        notes="TSMC 22ULL RV32IMAC + 4x700MHz BIO + 4MB RRAM + 2MB SRAM + Corigine USB 2.0 HS; E6 VDDAO standalone; Type VII VIP on interior balls",
        pins=build_baochip1x_reve_pins(),
    ), anch=True)

    # U_CHG: TI BQ25185DLHR (rot=180, verified clean Pass-0 VSYS + VBAT_1S splay!)
    add(CompDef(
        ref="U_CHG", value="BQ25185DLHR", footprint="WSON-10-1EP_2.2x2.0mm_P0.4mm",
        mpn="BQ25185DLHR", lcsc="C19725033", x=45.0, y=28.8, rot=180.0, layer="F.Cu",
        height_mm=0.80, body_w=2.4, body_h=2.2, category="ic", subsystem="Power Tree",
        rated_v=25.0, working_v=5.0, rated_current_a=1.10, unit_usd=1.60,
        notes="TI BQ25185DLHR PowerPath HV-LiPo charger (C19725033; VIN_OVP=18.5V typ, VSYS tracking max 4.575V, R_ILIM=33k->4.35V, R_ISET=1k->300mA <=0.60W)",
        pins=[
            PinDef("1",  "SYS",       "VSYS",          "power_out"),
            PinDef("2",  "BAT",       "VBAT_1S",       "bidirectional"),
            PinDef("3",  "STAT2",     "CHG_STAT2_N",   "open_collector"),
            PinDef("4",  "/CE",       "GND",           "input"),
            PinDef("5",  "GND",       "GND",           "power_in"),
            PinDef("6",  "TS/MR",     "BAT_NTC",       "input"),
            PinDef("7",  "ILIM/VSET", "CHG_ILIM_VSET", "passive"),
            PinDef("8",  "ISET",      "CHG_ISET",      "passive"),
            PinDef("9",  "STAT1",     "CHG_STAT1_N",   "open_collector"),
            PinDef("10", "IN",        "VBUS_5V",       "power_in"),
            PinDef("11", "EPAD",      "GND",           "power_in"),
        ],
    ), anch=True)

    # U_BUCK3V3 & U_BUCK0V86: 2x TI TPS62825DMQR (TI Table 8-5 0.47 uH + 120 pF C_FF + >=10 uF C_out_eff; EN=BUCK_EN!)
    add(CompDef(
        ref="U_BUCK3V3", value="TPS62825DMQR", footprint="VSON-HR-6_1.5x1.5mm_P0.5mm",
        mpn="TPS62825DMQR", lcsc="C2650334", x=45.0, y=18.2, rot=180.0, layer="F.Cu",
        height_mm=1.00, body_w=2.0, body_h=1.8, category="ic", subsystem="Power Tree",
        rated_v=5.5, working_v=4.58, rated_current_a=2.00, unit_usd=0.45,
        notes="TI TPS62825DMQR 2.0A 4uA PSM buck (C2650334; +/-1% full-temp, 0.47uH DFE201610E-R47M=P2, 120pF C_FF, 2x22uF 25V 0805, EN=BUCK_EN) -> 3.318V",
        pins=[
            PinDef("1", "EN",  "BUCK_EN",  "input"),
            PinDef("2", "PG",  "NC_B33_PG","no_connect"),
            PinDef("3", "FB",  "B33_FB",   "input"),
            PinDef("4", "GND", "GND",      "power_in"),
            PinDef("5", "SW",  "B33_SW",   "passive"),
            PinDef("6", "VIN", "VSYS",     "power_in"),
        ],
    ), anch=True)

    add(CompDef(
        ref="U_BUCK0V86", value="TPS62825DMQR", footprint="VSON-HR-6_1.5x1.5mm_P0.5mm",
        mpn="TPS62825DMQR", lcsc="C2650334", x=45.0, y=23.2, rot=180.0, layer="F.Cu",
        height_mm=1.00, body_w=2.0, body_h=1.8, category="ic", subsystem="Power Tree",
        rated_v=5.5, working_v=4.58, rated_current_a=2.00, unit_usd=0.45,
        notes="TI TPS62825DMQR 2.0A 4uA PSM buck (C2650334; +/-1% full-temp, 0.47uH + 120pF C_FF, EN=BUCK_EN; Q_B086_SLEEP removed per REV2-C03!) -> 0.8592V",
        pins=[
            PinDef("1", "EN",  "BUCK_EN",   "input"),
            PinDef("2", "PG",  "NC_B086_PG","no_connect"),
            PinDef("3", "FB",  "B086_FB",   "input"),
            PinDef("4", "GND", "GND",       "power_in"),
            PinDef("5", "SW",  "B086_SW",   "passive"),
            PinDef("6", "VIN", "VSYS",      "power_in"),
        ],
    ), anch=True)

    # Dual Independent Constant-Current TPS61165DRVR (WSON-6 2x2mm, 0.80 mm max, 1.2A ILIM, CTRL PWM dimmed, 0 ballast burn, 40V diode > 38V OVP!)
    add(CompDef(
        ref="U_FL_COOL", value="TPS61165DRVR", footprint="WSON-6-1EP_2x2mm_P0.65mm",
        mpn="TPS61165DRVR", lcsc="C122568", x=2.2, y=32.6, layer="F.Cu",
        height_mm=0.80, body_w=2.2, body_h=2.2, category="ic", subsystem="Frontlight",
        rated_v=38.0, working_v=21.0, rated_current_a=1.20, unit_usd=0.66,
        notes="TI TPS61165DRVR Cool LED constant-current boost (C122568; 0.80mm max, 1.2A ILIM, CTRL=PB1 25kHz PWM, 10R FB->20mA regulated across 5S-7S!)",
        pins=[
            PinDef("1", "FB",   "FL_COOL_FB",   "input"),
            PinDef("2", "COMP", "FL_COOL_COMP", "passive"),
            PinDef("3", "GND",  "GND",          "power_in"),
            PinDef("4", "SW",   "FL_COOL_SW",   "passive"),
            PinDef("5", "CTRL", "FL_COOL_PWM",  "input"),
            PinDef("6", "VIN",  "VSYS_FL",      "power_in"),
            PinDef("7", "EPAD", "GND",          "power_in"),
        ],
    ), anch=True)
    add(CompDef(
        ref="U_FL_WARM", value="TPS61165DRVR", footprint="WSON-6-1EP_2x2mm_P0.65mm",
        mpn="TPS61165DRVR", lcsc="C122568", x=26.2, y=25.4, layer="F.Cu",
        height_mm=0.80, body_w=2.2, body_h=2.2, category="ic", subsystem="Frontlight",
        rated_v=38.0, working_v=21.0, rated_current_a=1.20, unit_usd=0.66,
        notes="TI TPS61165DRVR Warm LED constant-current boost (C122568; 0.80mm max, 1.2A ILIM, CTRL=PB2 25kHz PWM, 10R FB->20mA regulated across 5S-7S!)",
        pins=[
            PinDef("1", "FB",   "FL_WARM_FB",   "input"),
            PinDef("2", "COMP", "FL_WARM_COMP", "passive"),
            PinDef("3", "GND",  "GND",          "power_in"),
            PinDef("4", "SW",   "FL_WARM_SW",   "passive"),
            PinDef("5", "CTRL", "FL_WARM_PWM",  "input"),
            PinDef("6", "VIN",  "VSYS_FL",      "power_in"),
            PinDef("7", "EPAD", "GND",          "power_in"),
        ],
    ), anch=True)

    # Rev K K5: Unified 4x TI TPS22919DCKR (SC-70-6, 1.10 mm max height, C2149796, stk=16,612, 1.5 A, 0.1 uA OFF, 24 Ohm typ (35 Ohm max) QOD;
    #           TI SLVSEN5B p.3 verbatim: 1=IN=VDD_3V3, 2=GND, 3=ON active-HIGH w/ 1.0k POR PD, 4=NC, 5=QOD=VOUT, 6=VOUT)
    add(CompDef(
        ref="U_WIFI_SW", value="TPS22919DCKR", footprint="SC-70-6",
        mpn="TPS22919DCKR", lcsc="C2149796", x=23.65, y=3.85, rot=90.0, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="ic", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_v=5.5, working_v=3.32, rated_current_a=1.50, unit_usd=0.13,
        notes="TI TPS22919DCKR 1.5A QOD load switch for ESP32-C5 (C2149796; SC-70-6, 0.1uA OFF, 1=VDD_3V3, 2=GND, 3=ON PB15 WIFI_PWR_EN w/ 1.0k R_WIFI_EN_PD, 4=NC, 5=QOD, 6=VOUT)",
        pins=[
            PinDef("1", "IN",   "VDD_3V3",         "power_in"),
            PinDef("2", "GND",  "GND",             "power_in"),
            PinDef("3", "ON",   "WIFI_PWR_EN",     "input"),
            PinDef("4", "NC4",  "NC_WIFISW_4",     "no_connect"),
            PinDef("5", "QOD",  "VDD_3V3_WIFI_SW", "passive"),
            PinDef("6", "VOUT", "VDD_3V3_WIFI_SW", "power_out"),
        ],
    ), anch=True)
    add(CompDef(
        ref="U_PERIPH_SW", value="TPS22919DCKR", footprint="SC-70-6",
        mpn="TPS22919DCKR", lcsc="C2149796", x=39.80, y=27.00, rot=0.0, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="ic", subsystem="Power Tree",
        rated_v=5.5, working_v=3.32, rated_current_a=1.50, unit_usd=0.13,
        notes="Rev K K5 TI TPS22919DCKR 1.5A QOD load switch for EPD peripheral rail (C2149796; 0.1uA OFF, 1=VDD_3V3, 2=GND, 3=ON PA2 PERIPH_PWR_EN w/ 1.0k R_PERIPH_EN_PD, 4=NC, 5/6=VDD_3V3_PERIPH)",
        pins=[
            PinDef("1", "IN",   "VDD_3V3",        "power_in"),
            PinDef("2", "GND",  "GND",            "power_in"),
            PinDef("3", "ON",   "PERIPH_PWR_EN",  "input"),
            PinDef("4", "NC4",  "NC_PERSW_4",     "no_connect"),
            PinDef("5", "QOD",  "VDD_3V3_PERIPH", "passive"),
            PinDef("6", "VOUT", "VDD_3V3_PERIPH", "power_out"),
        ],
    ))
    add(CompDef(
        ref="U_SD_SW", value="TPS22919DCKR", footprint="SC-70-6",
        mpn="TPS22919DCKR", lcsc="C2149796", x=39.80, y=6.40, rot=0.0, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="ic", subsystem="Storage (microSD)",
        rated_v=5.5, working_v=3.32, rated_current_a=1.50, unit_usd=0.13,
        notes="Rev K K5 TI TPS22919DCKR 1.5A QOD load switch for microSD power-cycle (C2149796; 0.1uA OFF, 24R typ (35R max) QOD replaces R_SD_DIS, 3=ON PC9 SD_PWR_EN w/ 1.0k R_SD_EN_PD, 5/6=VDD_3V3_SD)",
        pins=[
            PinDef("1", "IN",   "VDD_3V3",    "power_in"),
            PinDef("2", "GND",  "GND",        "power_in"),
            PinDef("3", "ON",   "SD_PWR_EN",  "input"),
            PinDef("4", "NC4",  "NC_SDSW_4",  "no_connect"),
            PinDef("5", "QOD",  "VDD_3V3_SD", "passive"),
            PinDef("6", "VOUT", "VDD_3V3_SD", "power_out"),
        ],
    ))
    add(CompDef(
        ref="U_TOUCH_SW", value="TPS22919DCKR", footprint="SC-70-6",
        mpn="TPS22919DCKR", lcsc="C2149796", x=25.40, y=21.60, rot=0.0, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="ic", subsystem="Touch (GT911)",
        rated_v=5.5, working_v=3.32, rated_current_a=1.50, unit_usd=0.13,
        notes="Rev K K5 TI TPS22919DCKR 1.5A QOD load switch for GT911 touch rail (C2149796; 0.1uA OFF, 1=VDD_3V3, 2=GND, 3=ON PB0 TOUCH_PWR_EN w/ 1.0k R_TOUCH_EN_PD, 5/6=VDD_3V3_TOUCH)",
        pins=[
            PinDef("1", "IN",   "VDD_3V3",       "power_in"),
            PinDef("2", "GND",  "GND",           "power_in"),
            PinDef("3", "ON",   "TOUCH_PWR_EN",  "input"),
            PinDef("4", "NC4",  "NC_TCHSW_4",    "no_connect"),
            PinDef("5", "QOD",  "VDD_3V3_TOUCH", "passive"),
            PinDef("6", "VOUT", "VDD_3V3_TOUCH", "power_out"),
        ],
    ))

    # Rev K K4: 2x TI SN74AXC4T774RSVR (UQFN-16 RSV0016A 1.8x2.6x0.55mm, C1849454, stk=12,222, NO EPAD!)
    # True dual-supply I_off & VCC<100mV Hi-Z Wi-Fi bus isolators (permanently closes R2-L4!);
    # VCCA (Pin 14) = Always-On VDD_3V3, VCCB (Pin 13) = switched VDD_3V3_WIFI, OE# (Pin 7) = GND,
    # DIR1..4 (Pins 15, 16, 5, 6) strapped strictly to VCCA (VDD_3V3) or GND — NEVER VCCB!
    add(CompDef(
        ref="U_WIFI_LVL1", value="SN74AXC4T774RSVR", footprint="UQFN-16_1.8x2.6mm_P0.4mm_RSV",
        mpn="SN74AXC4T774RSVR", lcsc="C1849454", x=30.00, y=15.90, rot=180.0, layer="F.Cu",
        height_mm=0.55, body_w=1.80, body_h=2.60, category="ic", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_v=3.6, working_v=3.32, unit_usd=0.65,
        notes="Rev K K4 TI SN74AXC4T774RSVR 4-ch dual-supply I_off SPI isolator (C1849454; RSV0016A NO EPAD; VCCA=VDD_3V3, VCCB=VDD_3V3_WIFI; Ch1 CLK A->B, Ch2 MOSI A->B, Ch3 MISO B->A, Ch4 CS_N A->B)",
        pins=[
            PinDef("1",  "A1",   "BAO_WIFI_SPI_CLK",  "input"),
            PinDef("2",  "A2",   "BAO_WIFI_SPI_MOSI", "input"),
            PinDef("3",  "A3",   "BAO_WIFI_SPI_MISO", "tri_state"),
            PinDef("4",  "A4",   "BAO_WIFI_CS_N",     "input"),
            PinDef("5",  "DIR3", "GND",               "input"),
            PinDef("6",  "DIR4", "VDD_3V3",           "input"),
            PinDef("7",  "OE#",  "GND",               "input"),
            PinDef("8",  "GND",  "GND",               "power_in"),
            PinDef("9",  "B4",   "WIFI_SPI_CS_N",     "tri_state"),
            PinDef("10", "B3",   "WIFI_SPI_MISO",     "input"),
            PinDef("11", "B2",   "WIFI_SPI_MOSI",     "tri_state"),
            PinDef("12", "B1",   "WIFI_SPI_CLK",      "tri_state"),
            PinDef("13", "VCCB", "VDD_3V3_WIFI",      "power_in"),
            PinDef("14", "VCCA", "VDD_3V3",           "power_in"),
            PinDef("15", "DIR1", "VDD_3V3",           "input"),
            PinDef("16", "DIR2", "VDD_3V3",           "input"),
        ],
    ))
    add(CompDef(
        ref="U_WIFI_LVL2", value="SN74AXC4T774RSVR", footprint="UQFN-16_1.8x2.6mm_P0.4mm_RSV",
        mpn="SN74AXC4T774RSVR", lcsc="C1849454", x=32.60, y=16.00, rot=180.0, layer="F.Cu",
        height_mm=0.55, body_w=1.80, body_h=2.60, category="ic", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_v=3.6, working_v=3.32, unit_usd=0.65,
        notes="Rev K K4 / R2K8-M3 TI SN74AXC4T774RSVR 4-ch dual-supply I_off UART/Ctrl isolator (C1849454; RSV0016A NO EPAD; VCCA=VDD_3V3, VCCB=VDD_3V3_WIFI; Ch1 UTX A->B via 470R R_LVL_TX_SER, Ch2 URX B->A, Ch3 HS B->A, Ch4 DR B->A)",
        pins=[
            PinDef("1",  "A1",   "BAO_ESP_UART_TX",     "input"),
            PinDef("2",  "A2",   "BAO_ESP_UART_RX",     "tri_state"),
            PinDef("3",  "A3",   "BAO_WIFI_HANDSHAKE",  "tri_state"),
            PinDef("4",  "A4",   "BAO_WIFI_DATA_READY", "tri_state"),
            PinDef("5",  "DIR3", "GND",                 "input"),
            PinDef("6",  "DIR4", "GND",                 "input"),
            PinDef("7",  "OE#",  "GND",                 "input"),
            PinDef("8",  "GND",  "GND",                 "power_in"),
            PinDef("9",  "B4",   "WIFI_DATA_READY",     "input"),
            PinDef("10", "B3",   "WIFI_HANDSHAKE",      "input"),
            PinDef("11", "B2",   "ESP_UART_RX",         "input"),
            PinDef("12", "B1",   "LVL_ESP_UART_TX_RAW", "tri_state"),
            PinDef("13", "VCCB", "VDD_3V3_WIFI",        "power_in"),
            PinDef("14", "VCCA", "VDD_3V3",             "power_in"),
            PinDef("15", "DIR1", "VDD_3V3",             "input"),
            PinDef("16", "DIR2", "GND",                 "input"),
        ],
    ))

    # Rev G P14: External U_RTC (PCF8563BS HVSON-10 w/ 0%-paste isolated EPAD) REMOVED; Baochip-1x internal Y2 32.768 kHz AO-RTC retained!

    # U_GAUGE: CellWise CW2017BAAD (TDFN-8 2x2mm on F.Cu, 0.80 mm max, EXACT CellWise pins 1..9!)
    add(CompDef(
        ref="U_GAUGE", value="CW2017BAAD", footprint="TDFN-8-1EP_2x2mm_P0.5mm",
        mpn="CW2017BAAD", lcsc="C2688806", x=47.8, y=32.3, layer="F.Cu",
        height_mm=0.80, body_w=2.2, body_h=2.2, category="ic", subsystem="I2C Sensors",
        rated_v=6.0, working_v=4.35, unit_usd=0.75,
        notes="CellWise CW2017BAAD 2x2mm TDFN-8 (C2688806; 1=ID NC, 2=VCELL 470R+1uF, 3=VDD 100R+1uF, 4=VSS, 5=INT_N, 6=TS 10k, 7=SCL, 8=SDA, 9=EP)",
        pins=[
            PinDef("1", "ID",    "NC_CW_ID",  "no_connect"),
            PinDef("2", "VCELL", "CW_VCELL",  "input"),
            PinDef("3", "VDD",   "CW_VDD",    "power_in"),
            PinDef("4", "VSS",   "GND",       "power_in"),
            PinDef("5", "INT_N", "CW_ALRT_N", "open_collector"),
            PinDef("6", "TS",    "CW_TS",     "input"),
            PinDef("7", "SCL",   "I2C0_SCL",  "input"),
            PinDef("8", "SDA",   "I2C0_SDA",  "bidirectional"),
            PinDef("9", "EPAD",  "GND",       "power_in"),
        ],
    ), anch=True)

    # U5: EnergyMath EMS4000RSW (QFN1.4x1.8-10L on F.Cu, 0.55 mm max, EXACT 10/10 pinout, live LCSC C49186227!)
    add(CompDef(
        ref="U5", value="EMS4000RSW", footprint="QFN-10_1.4x1.8mm_P0.4mm",
        mpn="EMS4000RSW", lcsc="C49186227", x=37.4, y=30.0, layer="F.Cu",
        height_mm=0.55, body_w=2.0, body_h=1.6, category="ic", subsystem="USB & Pogo",
        rated_v=5.5, working_v=3.32, unit_usd=0.14,
        notes="EnergyMath EMS4000RSW USB 2.0 HS 2:1 SE0 disconnect mux (C49186227, exact QFN1.4x1.8-10L pinout)",
        pins=[
            PinDef("1",  "C0+", "USBCONN_P",      "bidirectional"),
            PinDef("2",  "C0-", "USBCONN_N",      "bidirectional"),
            PinDef("3",  "GND", "GND",            "power_in"),
            PinDef("4",  "L0-", "GND",            "passive"),
            PinDef("5",  "L0+", "GND",            "passive"),
            PinDef("6",  "L1-", "USBC_N",         "bidirectional"),
            PinDef("7",  "L1+", "USBC_P",         "bidirectional"),
            PinDef("8",  "EN#", "GND",            "input"),
            PinDef("9",  "VDD", "VDD_3V3",        "power_in"),
            PinDef("10", "SEL", "USB_SE0_PROG_N", "input"),
        ],
    ), anch=True)

    # -------------------------------------------------------------------------
    # 4. ESD PROTECTION & POWER INLET PROTECTION (ALL F.Cu = ZERO VIA INDUCTANCE!)
    # -------------------------------------------------------------------------
    # U_ESD_USB: ST USBLC6-2P6 (rot=90.0 vertical at 41.9,32.1: 1/6=N left & 3/4=P right aligning 1:1 with J_POGO_FPC.3/4, 2=GND south, 5=VBUS north!)
    add(CompDef(
        ref="U_ESD_USB", value="USBLC6-2P6", footprint="SOT-666",
        mpn="USBLC6-2P6", lcsc="C15999", x=41.9, y=32.1, rot=90.0, layer="F.Cu",
        height_mm=0.62, body_w=2.0, body_h=1.8, category="diode", subsystem="USB & Pogo",
        rated_v=5.25, working_v=5.0, unit_usd=0.28,
        notes="ST USBLC6-2P6 (C15999, exact ST pinout 1/6=I/O1=N, 3/4=I/O2=P, 2=GND, 5=VBUS) aligned 1:1 behind J_POGO_FPC.3/4",
        pins=[
            PinDef("1", "IO1_1", "USBCONN_N", "passive"),
            PinDef("2", "GND",   "GND",       "power_in"),
            PinDef("3", "IO2_1", "USBCONN_P", "passive"),
            PinDef("4", "IO2_2", "USBCONN_P", "passive"),
            PinDef("5", "VBUS",  "VBUS_5V",   "power_in"),
            PinDef("6", "IO1_2", "USBCONN_N", "passive"),
        ],
    ), anch=True)

    # 3x TI TPD4E05U06DQAR (channel orders matched 1:1 to connector pins -> ZERO bus crossings!)
    add(CompDef(
        ref="U_ESD_SD", value="TPD4E05U06", footprint="USON-10_2.5x1.0mm_P0.5mm",
        mpn="TPD4E05U06DQAR", lcsc="C138714", x=31.4, y=13.5, layer="F.Cu",
        height_mm=0.55, body_w=2.6, body_h=1.2, category="diode", subsystem="Storage (microSD)",
        rated_v=5.5, working_v=3.32, unit_usd=0.10,
        notes="TI TPD4E05U06DQAR flow-through ESD array protecting microSD SPIM1 (C138714, pin-ordered CS/MOSI/CLK/MISO)",
        pins=_tpd4e05("SD_CS_N", "SD_MOSI", "SD_CLK", "SD_MISO"),
    ), anch=True)
    add(CompDef(
        ref="U_ESD_TCH", value="TPD4E05U06", footprint="USON-10_2.5x1.0mm_P0.5mm",
        mpn="TPD4E05U06DQAR", lcsc="C138714", x=22.8, y=20.4, layer="F.Cu",
        height_mm=0.55, body_w=2.6, body_h=1.2, category="diode", subsystem="Touch (GT911)",
        rated_v=5.5, working_v=3.32, unit_usd=0.10,
        notes="TI TPD4E05U06DQAR flow-through ESD array protecting GT911 (C138714, pin-ordered RST/TOUCH_SCL/TOUCH_SDA/INT)",
        pins=_tpd4e05("TOUCH_RST_N", "TOUCH_SCL", "TOUCH_SDA", "TOUCH_INT_N"),
    ), anch=True)
    add(CompDef(
        ref="U_ESD_BTN", value="TPD4E05U06", footprint="USON-10_2.5x1.0mm_P0.5mm",
        mpn="TPD4E05U06DQAR", lcsc="C138714", x=59.4, y=17.8, rot=90.0, layer="F.Cu",
        height_mm=0.55, body_w=2.6, body_h=1.2, category="diode", subsystem="Buttons & Wake",
        rated_v=5.5, working_v=3.32, unit_usd=0.10,
        notes="TI TPD4E05U06DQAR flow-through ESD array protecting ALL 4 right-wing switches (C138714, PWR/DN/RST/PROG)",
        pins=_tpd4e05("BTN_PWR_SENSE_N", "BTN_DN_RIGHT_N", "SW_RST_NODE", "SW_PROG_NODE"),
    ), anch=True)

    # Single-line ESD diodes (SOD-882, 0.50 mm max) for SD_CD_N & left-wing SW_UP_LEFT (local ESD, 0 cross-board detour!)
    add(CompDef(
        ref="D_ESD_SDCD", value="PESD5V0S1UL", footprint="SOD-882",
        mpn="PESD5V0S1UL,315", lcsc="C85402", x=35.0, y=13.4, layer="F.Cu",
        height_mm=0.50, body_w=1.2, body_h=0.8, category="diode", subsystem="Storage (microSD)",
        rated_v=5.0, working_v=3.32, polarized=True, unit_usd=0.02,
        notes="Nexperia PESD5V0S1UL ESD diode on SD_CD_N (C85402)",
        pins=_diode("SD_CD_N", "GND"),
    ))
    add(CompDef(
        ref="D_ESD_UP", value="PESD5V0S1UL", footprint="SOD-882",
        mpn="PESD5V0S1UL,315", lcsc="C85402", x=4.4, y=25.4, layer="F.Cu",
        height_mm=0.50, body_w=1.2, body_h=0.8, category="diode", subsystem="Buttons & Wake",
        rated_v=5.0, working_v=3.32, polarized=True, unit_usd=0.02,
        notes="Nexperia PESD5V0S1UL local ESD diode directly beside left-wing SW_UP_LEFT (C85402)",
        pins=_diode("BTN_UP_LEFT_N", "GND"),
    ))

    # VBUS Inlet Protection: F_VBUS (real Littelfuse 0603L150SLYR 1.5A hold / 3.0A trip / 6V PTC, C207018 — unified w/ F_BAT, clears 1.1A ILIM per R1-L03!) -> D_TVS_VBUS (SMF7.5A downstream!)
    # Placed directly north-west of J_POGO_FPC.1/2 with clean IPC-7351B courtyard clearance & zero USB diff-pair crossing!
    add(CompDef(
        ref="F_VBUS", value="1.5A_PTC", footprint="0603",
        mpn="0603L150SLYR", lcsc="C207018", x=36.5, y=34.2, layer="F.Cu",
        height_mm=1.00, body_w=1.8, body_h=1.0, category="res", subsystem="Power Tree",
        rated_v=6.0, working_v=5.0, rated_current_a=1.50, unit_usd=0.44,
        notes="Real Littelfuse 0603L150SLYR 1.5A hold / 3.0A trip / 6V / 1.00mm PTC fuse upstream of D_TVS_VBUS (C207018, unified w/ F_BAT, clears 1.1A ILIM per R1-L03)",
        pins=_p2("VBUS_RAW", "VBUS_5V"),
    ), anch=True)
    add(CompDef(
        ref="D_TVS_VBUS", value="SMF7.5A", footprint="SOD-123F",
        mpn="SMF7.5A", lcsc="C123796", x=45.4, y=31.2, layer="F.Cu",
        height_mm=1.08, body_w=3.8, body_h=1.8, category="diode", subsystem="Power Tree",
        rated_v=7.5, working_v=5.0, rated_power_w=200.0, polarized=True, unit_usd=0.03,
        notes="200W 7.5V TVS downstream of F_VBUS (C123796; Vbr>=8.33V passes 6.8V test, Vclamp=12.9V<<25V BQ25185 max)",
        pins=_diode("VBUS_5V", "GND"),
    ))

    # VBAT Inlet Protection: F_BAT (0603L150SLYR 1.5A PTC, C207018) -> Q_BAT_REV (SI2301CDS rev-polarity blocker) + PESD5V0S1BA (<=1uA!)
    add(CompDef(
        ref="F_BAT", value="1.5A_PTC", footprint="0603",
        mpn="0603L150SLYR", lcsc="C207018", x=54.6, y=40.2, layer="F.Cu",
        height_mm=1.00, body_w=1.8, body_h=1.0, category="res", subsystem="Power Tree",
        rated_v=6.0, working_v=4.35, rated_current_a=1.50, unit_usd=0.44,
        notes="Real Littelfuse 0603L150SLYR 1.5A hold / 3.0A trip / 6V / 1.00mm PTC fuse at J_BAT inlet (C207018)",
        pins=_p2("VBAT_RAW", "VBAT_PROT"),
    ))
    add(CompDef(
        ref="Q_BAT_REV", value="SI2301CDS", footprint="SOT-23",
        mpn="SI2301CDS-T1-GE3", lcsc="C10487", x=55.6, y=33.2, layer="F.Cu",
        height_mm=1.12, body_w=3.0, body_h=2.6, category="fet", subsystem="Power Tree",
        rated_v=20.0, working_v=4.35, rated_current_a=3.10, unit_usd=0.09,
        notes="Series P-MOSFET reverse-polarity blocker (C10487 BASIC; D=VBAT_PROT, S=VBAT_1S, G=GND -> bidirectional charge/discharge, 0A reverse!)",
        pins=_mosfet3("GND", "VBAT_1S", "VBAT_PROT"),
    ))
    add(CompDef(
        ref="D_TVS_BAT", value="PESD5V0S1BA", footprint="SOD-323",
        mpn="PESD5V0S1BA,115", lcsc="C19224", x=54.6, y=38.0, layer="F.Cu",
        height_mm=1.10, body_w=2.8, body_h=1.4, category="diode", subsystem="Power Tree",
        rated_v=5.0, working_v=4.35, polarized=False, unit_usd=0.07,
        notes="Nexperia PESD5V0S1BA ultra-low-leakage (C19224; <=1uA max, <50nA typ @ 4.35V) bidirectional ESD diode on VBAT_1S",
        pins=_p2("VBAT_1S", "GND"),
    ))

    # -------------------------------------------------------------------------
    # 5. SHIELDED POWER INDUCTORS (ALL <= 1.20 mm MAX) & 40V SCHOTTKYS (<= 1.20 mm)
    # -------------------------------------------------------------------------
    # L_B33 & L_B086: TI Table 8-5 certified 0.47 uH Murata DFE201610E-R47M=P2 (Inductor_2016, 1.00 mm, 4.8 A, C269773!)
    add(CompDef(
        ref="L_B33", value="0.47uH_4.8A", footprint="Inductor_2016",
        mpn="DFE201610E-R47M=P2", lcsc="C269773", x=42.2, y=18.2, rot=180.0, layer="F.Cu",
        height_mm=1.00, body_w=2.2, body_h=1.8, category="ind", subsystem="Power Tree",
        rated_current_a=4.80, tolerance="20%", unit_usd=0.14,
        notes="Murata DFE201610E-R47M=P2 (C269773, 2.0x1.6x1.00mm, 4.8A Isat) — TI Table 8-5 certified 0.47uH inductor for 3.318V TPS62825 buck",
        pins=_p2("B33_SW", "VDD_3V3"),
    ), anch=True)
    add(CompDef(
        ref="L_B086", value="0.47uH_4.8A", footprint="Inductor_2016",
        mpn="DFE201610E-R47M=P2", lcsc="C269773", x=42.2, y=23.2, rot=180.0, layer="F.Cu",
        height_mm=1.00, body_w=2.2, body_h=1.8, category="ind", subsystem="Power Tree",
        rated_current_a=4.80, tolerance="20%", unit_usd=0.14,
        notes="Murata DFE201610E-R47M=P2 (C269773, 2.0x1.6x1.00mm, 4.8A Isat) — TI Table 8-5 certified 0.47uH inductor for 0.8592V TPS62825 buck",
        pins=_p2("B086_SW", "VDD_0V86_BAO"),
    ), anch=True)
    add(CompDef(
        ref="L_FL_COOL", value="10uH_1.33A", footprint="Inductor_3012",
        mpn="VLS3012HBX-100M", lcsc="C518881", x=2.2, y=29.35, layer="F.Cu",
        height_mm=1.20, body_w=3.2, body_h=3.2, category="ind", subsystem="Frontlight",
        rated_current_a=1.33, tolerance="20%", unit_usd=0.15,
        notes="TDK VLS3012HBX-100M (C518881, 3.0x3.0x1.20mm, 1.33A Isat) for U_FL_COOL TPS61165DRVR constant-current boost",
        pins=_p2("VSYS_FL", "FL_COOL_SW"),
    ), anch=True)
    add(CompDef(
        ref="L_FL_WARM", value="10uH_1.33A", footprint="Inductor_3012",
        mpn="VLS3012HBX-100M", lcsc="C518881", x=22.6, y=25.4, layer="F.Cu",
        height_mm=1.20, body_w=3.2, body_h=3.2, category="ind", subsystem="Frontlight",
        rated_current_a=1.33, tolerance="20%", unit_usd=0.15,
        notes="TDK VLS3012HBX-100M (C518881, 3.0x3.0x1.20mm, 1.33A Isat) for U_FL_WARM TPS61165DRVR constant-current boost",
        pins=_p2("VSYS_FL", "FL_WARM_SW"),
    ), anch=True)
    add(CompDef(
        ref="L_EPD", value="47uH_0.50A", footprint="Inductor_4012",
        mpn="FNR4012S470MT", lcsc="C167794", x=25.0, y=32.8, layer="F.Cu",
        height_mm=1.20, body_w=4.2, body_h=4.2, category="ind", subsystem="EPD Display & Boost",
        rated_current_a=0.50, tolerance="20%", unit_usd=0.06,
        notes="cjiang FNR4012S470MT (C167794, 4.0x4.0x1.20mm, 500mA Isat shielded; 4,559 JLC stock; DigiKey 1:1 alt VLS4012ET-470M)",
        pins=_p2("VDD_3V3_PERIPH", "EPD_SW"),
    ), anch=True)

    # 5x Nexperia PMEG4010CEH,115 (40V 1.0A SOD-123F, 1.20 mm max — >38V TPS61165 OVP & 2x margin on +/-20V EPD!)
    for dref, dk, da, dx, dy, drot, sub, dnote in [
        ("D_FL_COOL", "FL_COOL_A", "FL_COOL_SW",   2.6, 35.15,  0.0, "Frontlight",          "40V 1A Schottky Cool TPS61165 boost rectifier (>38V OVP!)"),
        ("D_FL_WARM", "FL_WARM_A", "FL_WARM_SW",  22.8, 28.6,  0.0, "Frontlight",          "40V 1A Schottky Warm TPS61165 boost rectifier (>38V OVP!)"),
        ("D_EPD3",    "EPD_VGH",   "EPD_SW",      29.2, 34.4,  0.0, "EPD Display & Boost", "40V 1A Schottky +20V VGH boost rectifier"),
        ("D_EPD2",    "GND",       "EPD_CP_NEG",  33.6, 34.4,  0.0, "EPD Display & Boost", "40V 1A Schottky negative charge-pump GND clamp"),
        ("D_EPD1",    "EPD_CP_NEG","EPD_VGL",     33.6, 36.8,  0.0, "EPD Display & Boost", "40V 1A Schottky -20V VGL inverting rectifier"),
    ]:
        add(CompDef(
            ref=dref, value="PMEG4010CEH", footprint="SOD-123F",
            mpn="PMEG4010CEH,115", lcsc="C193342", x=dx, y=dy, rot=drot, layer="F.Cu",
            height_mm=1.20, body_w=3.8, body_h=1.8, category="diode", subsystem=sub,
            rated_v=40.0, working_v=21.0, rated_current_a=1.00, polarized=True, unit_usd=0.13,
            notes=dnote, pins=_diode(dk, da),
        ), anch=(dref in ("D_FL_COOL", "D_FL_WARM")))

    # Q_EPD upgraded to Alpha & Omega AO3422 (55 V, 2.1 A, RDS(on)<200 mOhm @ VGS=2.5 V, SOT-23)
    # Rev G P16: JP_RESE & R_ESE_UC removed -> direct 0603 R_ESE_SSD (2.2R) between EPD_RESE and GND!
    add(CompDef(
        ref="Q_EPD", value="AO3422", footprint="SOT-23",
        mpn="AO3422", lcsc="C37130", x=28.8, y=35.2, layer="F.Cu",
        height_mm=1.15, body_w=3.0, body_h=2.6, category="fet", subsystem="EPD Display & Boost",
        rated_v=55.0, working_v=20.0, rated_current_a=2.10, unit_usd=0.13,
        notes="Alpha & Omega AO3422 55V 2.1A SOT-23 COG boost N-MOSFET (C37130; Vgs_th<=2.0V, RDS(on)<200mR @ 2.5V — docs/datasheets/AO3422.pdf)",
        pins=_mosfet3("EPD_GDR", "EPD_RESE", "EPD_SW"),
    ))

    # 3x 2N7002DW (SOT-363, 1.10 mm max) for 0 V back-feed isolation & Rev K K6 PF1 AON Wi-Fi wake:
    #   - Q_ESP_UART_ISO: isolates J_DBG.7/8 (DBG_ESP_TX/RX, gates=VDD_3V3_WIFI)
    #   - Q_ESP_DBG_ISO : isolates J_DBG.9/10 (DBG_ESP_EN/BOOT, gates=VDD_3V3_WIFI)
    #   - Q_WIFI_ISO1   : Ch1 pass-gate isolates U1 PB10 <-> WIFI_CHIP_PU (G1=VDD_3V3_WIFI);
    #                     Ch2 open-drain inverter (G2=BAO_WIFI_DATA_READY, S2=GND, D2=USB_VBUS_WAKE_N -> U1.E4 PF1)
    #                     wakes sleeping Baochip-1x AON PMU on incoming ESP32-C5 Wi-Fi 6 iTWT packets (Rev K K6!)
    add(CompDef(
        ref="Q_ESP_UART_ISO", value="2N7002DW", footprint="SOT-363",
        mpn="2N7002DW-7-F", lcsc="C83571", x=27.8, y=13.2, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="fet", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_v=60.0, working_v=3.32, rated_current_a=0.30, unit_usd=0.10,
        notes="Dual N-MOSFET pass-gate isolating J_DBG.7/8 ESP_TX/RX (C83571; gates=VDD_3V3_WIFI -> 0 uA back-power!)",
        pins=_dual_nmos_sot363("VDD_3V3_WIFI", "ESP_UART_TX", "DBG_ESP_TX", "VDD_3V3_WIFI", "ESP_UART_RX", "DBG_ESP_RX"),
    ))
    add(CompDef(
        ref="Q_ESP_DBG_ISO", value="2N7002DW", footprint="SOT-363",
        mpn="2N7002DW-7-F", lcsc="C83571", x=27.8, y=15.8, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="fet", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_v=60.0, working_v=3.32, rated_current_a=0.30, unit_usd=0.10,
        notes="Dual N-MOSFET pass-gate isolating J_DBG.9/10 WIFI_CHIP_PU/C5_BOOT_N (C83571; gates=VDD_3V3_WIFI -> closes R5 NEW-MED-01!)",
        pins=_dual_nmos_sot363("VDD_3V3_WIFI", "WIFI_CHIP_PU", "DBG_ESP_EN", "VDD_3V3_WIFI", "C5_BOOT_N", "DBG_ESP_BOOT"),
    ))
    add(CompDef(
        ref="Q_WIFI_ISO1", value="2N7002DW", footprint="SOT-363",
        mpn="2N7002DW-7-F", lcsc="C83571", x=39.5, y=11.2, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="fet", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_v=60.0, working_v=3.32, rated_current_a=0.30, unit_usd=0.10,
        notes="Rev K K6 dual N-MOSFET (C83571): Ch1 pass-gate isolates PB10<->WIFI_CHIP_PU (G1=VDD_3V3_WIFI); Ch2 OD wake inverter (G2=BAO_WIFI_DATA_READY, S2=GND, D2=USB_VBUS_WAKE_N -> U1.E4 PF1 AON wake!)",
        pins=_dual_nmos_sot363("VDD_3V3_WIFI", "WIFI_CHIP_PU", "BAO_WIFI_CHIP_PU", "BAO_WIFI_DATA_READY", "GND", "USB_VBUS_WAKE_N"),
    ))
    add(CompDef(
        ref="Q_I2C_TCH", value="2N7002DW", footprint="SOT-363",
        mpn="2N7002DW-7-F", lcsc="C83571", x=25.6, y=19.6, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="fet", subsystem="Touch (GT911)",
        rated_v=60.0, working_v=3.32, rated_current_a=0.30, unit_usd=0.10,
        notes="Dual N-MOSFET 0V back-feed isolator on GT911 TOUCH_SCL/TOUCH_SDA <-> I2C0_SCL/SDA (C83571; gates=VDD_3V3_TOUCH -> 0.0uA back-feed when U_TOUCH_SW OFF, closes R1-M01!)",
        pins=_dual_nmos_sot363("VDD_3V3_TOUCH", "TOUCH_SCL", "I2C0_SCL", "VDD_3V3_TOUCH", "TOUCH_SDA", "I2C0_SDA"),
    ))

    # Rev G P07: Local 3.60 mm (< 5 mm) Power Tree NFET pair (Q_VSENSE_LS + Q_VBUS_DET) consolidated into 2N7002DW (SOT-363, already on BOM!)
    add(CompDef(
        ref="Q_PWR_NFET", value="2N7002DW", footprint="SOT-363",
        mpn="2N7002DW-7-F", lcsc="C83571", x=39.4, y=32.4, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.2, category="fet", subsystem="Power Tree",
        rated_v=60.0, working_v=4.35, rated_current_a=0.30, unit_usd=0.10,
        notes="Rev G P07 dual N-FET (C83571; replaces 3.6mm-local Q_VSENSE_LS + Q_VBUS_DET): Q1 common-gate VBAT sense level-shifter + Q2 VBUS wake detector",
        pins=_dual_nmos_sot363("VDD_3V3", "VBAT_SENSE_EN_N", "VSENSE_PGATE", "VBUS_GATE", "GND", "USB_VBUS_WAKE_N"),
    ))

    # High-Side Frontlight & VBAT Sense FETs (ALL F.Cu <= 1.12 mm; PERIPH/SD/TOUCH discrete PFETs unified onto TPS22919DCKR per Rev K K5!)
    sot23_parts = [
        ("Q_FL_PWR",     "SI2301CDS", "SI2301CDS-T1-GE3", "C10487", "Frontlight",         49.4, 24.4, _mosfet3("FL_PWR_GATE_N", "VSYS", "VSYS_FL"),                   "fet",   20.0, 3.10, "High-side P-FET gating VSYS -> VSYS_FL (PB3=LOW -> 0.01uA sleep draw!, C10487 BASIC)"),
        ("Q_FL_EN_DRV",  "2N7002K",   "2N7002K-T1-GE3",   "C81445", "Frontlight",         49.4, 20.6, _mosfet3("FL_BOOST_EN", "GND", "FL_PWR_GATE_N"),                "fet",   60.0, 0.38, "Vishay 2N7002K-T1-GE3 (C81445, 2kV HBM gate-ESD) PB3 FL_BOOST_EN driver for Q_FL_PWR (3.3k PD->OFF at POR)"),
        ("Q_VSENSE",     "SI2301CDS", "SI2301CDS-T1-GE3", "C10487", "Power Tree",         41.6, 28.4, _mosfet3("VSENSE_PGATE", "VBAT_1S", "VBAT_SW_DIV"),             "fet",   20.0, 3.10, "High-side P-FET gating 4.35V VBAT divider right beside U_CHG (0 uA OFF!, C10487 BASIC)"),
    ]
    for ref, val, mpn, lcsc, sub, px, py, pns, cat, rv, ra, note in sot23_parts:
        add(CompDef(
            ref=ref, value=val, footprint="SOT-23", mpn=mpn, lcsc=lcsc,
            x=px, y=py, layer="F.Cu", height_mm=1.12, body_w=3.0, body_h=2.6,
            category=cat, subsystem=sub, rated_v=rv, working_v=4.35 if "VSENSE" in ref else 3.32,
            rated_current_a=ra, polarized=(cat == "diode"), unit_usd=0.04 if "2N7002K" in mpn else 0.09, notes=note, pins=pns,
        ))

    # -------------------------------------------------------------------------
    # 6. 100% QUARTZ CRYSTALS (ZERO MEMS!) ON F.Cu DIRECTLY BESIDE PARENT ICS
    #    Rev K K3 + K7 + R1R8-L4: Y1 unified to 2016 Epson Q22FA12800150 (C255900, matching Y4!) + 15pF C1548;
    #                   Y_C5_32K added (2012 Epson X1A0000610006 C99009, matching Y2 -> 0 new BOM lines!) + 10pF C32949 (CL_eff=7.0pF) on U_WIFI.9/10!
    # -------------------------------------------------------------------------
    add(CompDef(
        ref="Y1", value="48.000MHz_10ppm_2016", footprint="Crystal_2016_4Pin",
        mpn="Q22FA12800150", lcsc="C255900", x=35.1, y=15.6, layer="F.Cu",
        height_mm=0.50, body_w=2.2, body_h=1.8, category="xtal", subsystem="Baochip-1x SoC",
        tolerance="±10 ppm", unit_usd=0.26,
        notes="Rev K K7 unified Seiko Epson Q22FA12800150 (FA-128 48.0000MF20X-K0, C255900, 2016 4-pin, +/-10ppm, CL=10pF, ESR<=60R, 2x15pF C1548 BASIC + 4.7M bias — unified w/ Y4!)",
        pins=[
            PinDef("1", "X1",   "BAO_XI_48M", "passive"),
            PinDef("2", "GND1", "GND",        "passive"),
            PinDef("3", "X2",   "BAO_XO_48M", "passive"),
            PinDef("4", "GND2", "GND",        "passive"),
        ],
    ), anch=True)
    add(CompDef(
        ref="Y2", value="32.768kHz_20ppm", footprint="Crystal_2012_2Pin",
        mpn="X1A0000610006", lcsc="C99009", x=35.6, y=27.8, layer="F.Cu",
        height_mm=0.60, body_w=2.2, body_h=1.4, category="xtal", subsystem="Baochip-1x SoC",
        tolerance="±20 ppm", unit_usd=0.19,
        notes="Seiko Epson FC-12M X1A0000610006 32.768 kHz quartz crystal (C99009, 150k JLC stock, CL=7pF, 2x10pF CL05C100JB5NNNC C32949 C0G -> CL_eff=7.0pF; AVL <=70kR 2nd-source Micro Crystal CM7V-T1A; Baochip-1x internal AO-RTC HARD KEEP)",
        pins=_p2("BAO_XI_32K", "BAO_XO_32K"),
    ), anch=True)
    add(CompDef(
        ref="Y_C5_32K", value="32.768kHz_20ppm", footprint="Crystal_2012_2Pin",
        mpn="X1A0000610006", lcsc="C99009", x=24.80, y=15.55, rot=90.0, layer="F.Cu",
        height_mm=0.60, body_w=2.2, body_h=1.4, category="xtal", subsystem="Wi-Fi/BLE (ESP32-C5)",
        tolerance="±20 ppm", unit_usd=0.19,
        notes="Rev K K3 Seiko Epson FC-12M X1A0000610006 32.768 kHz iTWT slow-clock crystal on ESP32-C5 Pins 9/10 (C99009, shared w/ Y2 -> 0 new BOM lines, CL=7pF, 2x10pF CL05C100JB5NNNC C32949 -> CL_eff=7.0pF; AVL <=70kR Micro Crystal CM7V-T1A; ~350uA C5 radio iTWT!)",
        pins=_p2("C5_XTAL_32K_P", "C5_XTAL_32K_N"),
    ))
    # Y4: Tier-1 Seiko Epson Q22FA12800150 (FA-128 48.0000MF20X-K0, C255900, CL=10pF, ESR<=60R, +/-10ppm) + 15pF C1548 load caps + 24 nH TDK inductor!
    # Y4 rotated 90 deg so Pin 3 (C5_XTAL_N) faces directly into U_WIFI.4 without crossing XTAL_P!
    add(CompDef(
        ref="Y4", value="48.000MHz_10ppm_2016", footprint="Crystal_2016_4Pin",
        mpn="Q22FA12800150", lcsc="C255900", x=22.40, y=17.80, rot=90.0, layer="F.Cu",
        height_mm=0.50, body_w=2.2, body_h=1.8, category="xtal", subsystem="Wi-Fi/BLE (ESP32-C5)",
        tolerance="±10 ppm", unit_usd=0.26,
        notes="Seiko Epson Q22FA12800150 (FA-128 48.0000MF20X-K0, C255900, +/-10ppm, CL=10pF, ESR<=60R) ESP32-C5HF4 MANDATORY 48 MHz XTAL + 2x15pF C1548 BASIC + 24nH XTAL_P",
        pins=[
            PinDef("1", "X1",   "C5_XTAL_P", "passive"),
            PinDef("2", "GND1", "GND",       "passive"),
            PinDef("3", "X2",   "C5_XTAL_N", "passive"),
            PinDef("4", "GND2", "GND",       "passive"),
        ],
    ), anch=True)
    add(CompDef(
        ref="L_Y4_24N", value="24nH", footprint="0402",
        mpn="MLG1005S24NJT000", lcsc="C516790", x=19.6, y=16.7, layer="F.Cu",
        height_mm=0.55, body_w=1.2, body_h=0.7, category="ind", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_current_a=0.30, tolerance="5%", unit_usd=0.01,
        notes="TDK MLG1005S24NJT000 (C516790, 12.7k JLC stock + DK 445-6311-1-ND) Espressif HDG p.11 recommended 24 nH series inductor on ESP32-C5 XTAL_P (Pin 5)",
        pins=_p2("C5_XTAL_P_IC", "C5_XTAL_P"),
    ))

    # -------------------------------------------------------------------------
    # 7. FERRITE BEADS (LIVE-VERIFIED ORACLE LCSC: C76891 1.5A & C76890 600R!)
    # -------------------------------------------------------------------------
    add(CompDef(
        ref="FB_RF", value="120R@100MHz_1.5A", footprint="0402",
        mpn="BLM15PD121SN1D", lcsc="C76891", x=23.65, y=5.85, layer="F.Cu",
        height_mm=0.55, body_w=1.2, body_h=0.7, category="ind", subsystem="Wi-Fi/BLE (ESP32-C5)",
        rated_current_a=1.50, tolerance="25%", unit_usd=0.04,
        notes="Murata BLM15PD121SN1D (C76891, 1.5A, <=0.095R DCR -> only 32mV drop @ 340mA TX burst; replaces 200mA BLM15HD102!)",
        pins=_p2("VDD_3V3_WIFI_SW", "VDD_3V3_WIFI"),
    ))
    add(CompDef(
        ref="FB_ANA", value="600R@100MHz", footprint="0402",
        mpn="BLM15HG601SN1D", lcsc="C76890", x=38.2, y=21.2, layer="F.Cu",
        height_mm=0.55, body_w=1.2, body_h=0.7, category="ind", subsystem="Baochip-1x SoC",
        rated_current_a=0.20, tolerance="25%", unit_usd=0.03,
        notes="Murata BLM15HG601SN1D (C76890, 600R@100MHz) isolating Baochip-1x U1.H4 V3.3RR analog rail (~15mA)",
        pins=_p2("VDD_3V3", "VDD_3V3_BAO_ANA"),
    ))

    # -------------------------------------------------------------------------
    # 8. MLCC CAPACITORS (ALL F.Cu, STRICTLY INSIDE MLCC_SAFE_POLY, LIVE LCSC!)
    #    Canonical spec_key per LCSC code guarantees 0 duplicate_lcsc_different_spec!
    # -------------------------------------------------------------------------
    CAP_CATALOG = {
        "100nF_16V":  ("100nF", "0402", "CL05B104KO5NNNC",    "C1525",   0.55, 16.0, "X7R", 0.1,      "10%", 0.01),
        "220nF_16V":  ("220nF", "0402", "CL05B224KO5NNNC",    "C16772",  0.55, 16.0, "X7R", 0.22,     "10%", 0.01),
        "100nF_50V":  ("100nF", "0402", "CL05B104KB54PNC",    "C307331", 0.55, 50.0, "X7R", 0.1,      "10%", 0.01),
        "10nF_50V":   ("10nF",  "0402", "CL05B103KB5NNNC",    "C15195",  0.55, 50.0, "X7R", 0.01,     "10%", 0.01),
        "1uF_25V":    ("1.0uF", "0402", "CL05A105KA5NQNC",    "C52923",  0.55, 25.0, "X5R", 1.0,      "10%", 0.01),
        "2.2uF_6V3":  ("2.2uF", "0402", "CL05A225MQ5NSNC",    "C12530",  0.55,  6.3, "X5R", 2.2,      "20%", 0.01),
        "4.7uF_10V":  ("4.7uF", "0402", "CL05A475MP5NRNC",    "C23733",  0.55, 10.0, "X5R", 4.7,      "20%", 0.01),
        "0.5pF_50V":  ("0.5pF_DNP","0402","GRM1555C1HR50BA01D", "C77179",  0.55, 50.0, "C0G", 0.0000005,"±0.1pF", 0.01),
        "1.5pF_50V":  ("1.5pF_DNP","0402","GRM1555C1H1R5BA01D", "C76957",  0.55, 50.0, "C0G", 0.0000015,"±0.1pF", 0.01),
        "10pF_50V":   ("10pF",  "0402", "CL05C100JB5NNNC",    "C32949",  0.55, 50.0, "C0G", 0.000010, "5%",  0.01),
        "15pF_50V":   ("15pF",  "0402", "0402CG150J500NT",    "C1548",   0.55, 50.0, "C0G", 0.000015, "5%",  0.01),
        "22pF_50V":   ("22pF",  "0402", "0402CG220J500NT",    "C1555",   0.55, 50.0, "C0G", 0.000022, "5%",  0.01),
        "33pF_50V":   ("33pF",  "0402", "0402CG330J500NT",    "C1562",   0.55, 50.0, "C0G", 0.000033, "5%",  0.01),
        "100pF_50V":  ("100pF", "0402", "0402CG101J500NT",    "C1546",   0.55, 50.0, "C0G", 0.0001,   "5%",  0.01),
        "120pF_50V":  ("120pF", "0402", "CC0402JRNPO9BN121",  "C106996", 0.55, 50.0, "C0G", 0.00012,  "5%",  0.01),
        "6.8pF_50V":  ("6.8pF", "0402", "0402CG6R8C500NT",    "C1576",   0.55, 50.0, "C0G", 0.0000068,"±0.25pF",0.01),
        "1uF_50V":    ("1.0uF", "0603", "CL10A105KB8NNNC",    "C15849",  0.90, 50.0, "X5R", 1.0,      "10%", 0.01),
        "4.7uF_16V":  ("4.7uF", "0603", "CL10A475KO8NNNC",    "C19666",  0.90, 16.0, "X5R", 4.7,      "10%", 0.01),
        "10uF_10V":   ("10uF",  "0603", "CL10A106KP8NNNC",    "C19702",  0.90, 10.0, "X5R", 10.0,     "10%", 0.01),
        "10uF_25V":   ("10uF",  "0603", "CL10A106MA8NRNC",    "C96446",  0.90, 25.0, "X5R", 10.0,     "20%", 0.02),
        "22uF_6V3":   ("22uF",  "0603", "CL10A226MQ8NRNC",    "C59461",  0.90,  6.3, "X5R", 22.0,     "20%", 0.02),
        "22uF_25V":   ("22uF",  "0805", "CL21A226MAQNNNE",    "C45783",  1.45, 25.0, "X5R", 22.0,     "20%", 0.07),
        "10uF_50V":   ("10uF",  "0805", "GRM21BR61H106KE43L", "C440198", 1.45, 50.0, "X5R", 10.0,     "10%", 0.16),
    }

    def add_cap(ref: str, key: str, n1: str, n2: str, wv: float, x: float, y: float, sub: str, note: str, dnp: bool = False, anch: bool = False):
        val, pkg, mpn, lcsc, h, rv, diel, nuf, tol, usd = CAP_CATALOG[key]
        bw, bh = (2.2, 1.4) if pkg == "0805" else ((1.8, 1.0) if pkg == "0603" else (1.2, 0.7))
        ret = empirical_mlcc_retention(pkg, nuf, rv, diel, wv)
        add(CompDef(
            ref=ref, value=val, footprint=pkg, mpn=mpn, lcsc=lcsc,
            x=x, y=y, layer="F.Cu", height_mm=h, body_w=bw, body_h=bh,
            category="cap", subsystem=sub, dnp=dnp, rated_v=rv, working_v=wv,
            dielectric=diel, nom_cap_uf=nuf, tolerance=tol, unit_usd=usd,
            notes=f"{note} [empirical C_eff={nuf*ret:.4g}uF @ {wv:.2g}V]",
            pins=_p2(n1, n2),
        ), anch=anch)

    # Baochip-1x Crystals & Decoupling (strictly outside U1 moat 28.6..38.2 x 17.6..26.4 -> ZERO drift!)
    _populate_build_bao1x_c5_reve_components_p2(comps, anchored, add, add_cap)
    return comps
