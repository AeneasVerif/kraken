from _tt27a_c5_reve_pins import *
from _tt27a_c5_reve_comps_p2 import _populate_build_tt27a_c5_reve_components_p2

def build_tt27a_c5_reve_components() -> Tuple[List[CompDef], set]:
    """
    Build the complete verified TTInk-X4P Rev F component list + set of mechanically anchored refs.
    Z-stack invariant: F.Cu <= 1.45 mm, B.Cu <= 0.40 mm -> Z_WC = 3.95 + 1.45 + 0.40 = 5.800 mm <= 5.85 mm (+0.150 mm margin)!
    """
    comps: List[CompDef] = []
    anchored: set = set()

    def add(c: CompDef, is_anchored: bool = False) -> None:
        comps.append(c)
        if is_anchored:
            anchored.add(c.ref)

    # -------------------------------------------------------------------------
    # 0. PWR_FLAG SYMBOLS (EXACTLY ONE power_out PER PASSIVE-FED POWER RAIL -> 0 ERC ERRORS!)
    # -------------------------------------------------------------------------
    # Rails driven directly by IC power_out pins (DO NOT add PWR_FLAG to these!):
    #   VSYS (U_CHG.1), VDD_1V25_TT (U_LDO1V25.1),
    #   VDD_3V3_PERIPH (U_PERIPH_SW.6), VDD_3V3_SD (U_SD_SW.6), VDD_3V3_TOUCH (U_TOUCH_SW.6), VDD_3V3_WIFI (U_WIFI_SW.6)
    # Passive-fed rails with power_in loads that NEED PWR_FLAG:
    pwr_flag_nets = [
        "GND", "VBUS_5V", "VSYS_FL", "VDD_3V3", "VDD_3V3_WIFI_RF", "CW_VDD",
    ]
    for idx, pnet in enumerate(pwr_flag_nets, start=1):
        add(CompDef(
            ref=f"#FLG{idx:02d}", value="PWR_FLAG", footprint="", mpn="", lcsc="",
            x=0.0, y=0.0, category="pwr_flag", subsystem="Power Tree",
            pins=[PinDef("1", "pwr", pnet, "power_out")],
        ), is_anchored=True)

    # -------------------------------------------------------------------------
    # 1. OEM MECHANICAL ANCHORS: H1..H4 + 3+3 ASYMMETRIC FIDUCIALS
    # -------------------------------------------------------------------------
    for ref, hx, hy, _ in MOUNTING_HOLES:
        add(CompDef(
            ref=ref, value="M1.4_PTH_GND", footprint="MountingHole_M1.4_PTH",
            mpn="MH-M14-PTH", lcsc="", x=hx, y=hy, layer="F.Cu",
            height_mm=0.0, body_w=2.2, body_h=2.2, category="mh", subsystem="Debug & Mech",
            paste_exempt=True, notes=f"OEM M1.4 grounded mounting boss {ref}",
            pins=[PinDef("1", "GND", "GND", "passive")],
        ), is_anchored=True)

    # 3+3 Strictly Asymmetric Scalene Fiducials (>= 1.50 mm radial clearance, full-board 57x31 mm span!)
    # Rev H: FID_F1/B1 at (2.0, 20.0) clears EVQP7A01P SW_UP_LEFT (5.0mm span) by >= 2.0mm & ANT_KEEPOUT (y<=18) by >= 2.0mm;
    # FID_F2/B2 at (61.1, 7.6) sits cleanly in the dead-zone notch between H2 & SW_DN_RIGHT (doubles scalene asymmetry to 3.08mm & opens 38mm^2 upper-right wing!).
    fid_specs = [
        ("FID_F1",  2.0, 20.0, "F.Cu"),
        ("FID_F2", 61.1,  7.6, "F.Cu"),
        ("FID_F3", 56.2, 38.6, "F.Cu"),
        ("FID_B1",  2.0, 20.0, "B.Cu"),
        ("FID_B2", 61.1,  7.6, "B.Cu"),
        ("FID_B3", 56.2, 38.6, "B.Cu"),
    ]
    for fref, fx, fy, flay in fid_specs:
        add(CompDef(
            ref=fref, value="FID_1MM", footprint="Fiducial_1mm_Mask2mm",
            mpn="FID-1MM", lcsc="", x=fx, y=fy, layer=flay,
            height_mm=0.0, body_w=1.0, body_h=1.0, category="fiducial", subsystem="Debug & Mech",
            paste_exempt=True, notes=f"Asymmetric optical fiducial {fref}",
        ), is_anchored=True)

    # -------------------------------------------------------------------------
    # 2. OEM CONNECTORS, ANTENNA & PERIMETER SWITCHES (ALL F.Cu ANCHORED)
    # -------------------------------------------------------------------------
    # ANT1: Real 8.50 x 1.60 mm 4-Pin Dual-Feed Johanson 2450AD46A5400001E at ANT_RECOMMENDED_POSE!
    add(CompDef(
        ref="ANT1", value="2450AD46A5400001E", footprint="Johanson_2450AD46A5400_8.5x1.6mm",
        mpn="2450AD46A5400001E", lcsc="",
        x=ANT_RECOMMENDED_POSE["x"], y=ANT_RECOMMENDED_POSE["y"], rot=ANT_RECOMMENDED_POSE["rot"],
        layer="F.Cu", height_mm=1.30, body_w=8.50, body_h=1.60, category="rf",
        subsystem="Wi-Fi/BLE (ESP32-C5)", unit_usd=1.10,
        notes="Johanson 2450AD46A5400001E dual-feed 2.4/5GHz antenna (Pin 1=5G, Pin 2=2.4G, Pins 3-4=NC floating! GLOBAL_DK_MOUSER)",
        pins=[
            PinDef("1", "5G_FEED", "WIFI_ANT_5G", "passive"),
            PinDef("2", "2G_FEED", "WIFI_ANT_2G", "passive"),
            PinDef("3", "NC3",     "NC_ANT_3",    "no_connect"),
            PinDef("4", "NC4",     "NC_ANT_4",    "no_connect"),
        ],
    ), is_anchored=True)

    # J_SD: Hirose DM3NW-SF-PEJ(800) 1.15 mm ultra-low-profile push-push microSD
    add(CompDef(
        ref="J_SD", value="DM3NW-SF-PEJ(800)", footprint="Hirose_DM3NW-SF-PEJ",
        mpn="DM3NW-SF-PEJ(800)", lcsc="C6832162", x=31.4, y=6.2, layer="F.Cu",
        height_mm=1.15, body_w=11.6, body_h=11.2, category="conn",
        subsystem="Storage (microSD)", rated_current_a=0.5, unit_usd=1.25,
        notes="Hirose 1.15 mm push-push microSD slot with NC card-detect & nano-SIM jam prevention (LCSC C6832162)",
        pins=[
            PinDef("1",   "DAT2", "SD_DAT2",    "passive"),
            PinDef("2",   "CS#",  "SD_CS_N",    "passive"),
            PinDef("3",   "MOSI", "SD_MOSI",    "passive"),
            PinDef("4",   "VDD",  "VDD_3V3_SD", "passive"),
            PinDef("5",   "CLK",  "SD_CLK",     "passive"),
            PinDef("6",   "VSS",  "GND",        "passive"),
            PinDef("7",   "MISO", "SD_MISO",    "passive"),
            PinDef("8",   "DAT1", "SD_DAT1",    "passive"),
            PinDef("9",   "CD_A", "SD_CD_N",    "passive"),
            PinDef("10",  "CD_B", "GND",        "passive"),
            PinDef("SH1", "SH1",  "GND",        "passive"),
            PinDef("SH2", "SH2",  "GND",        "passive"),
            PinDef("SH3", "SH3",  "GND",        "passive"),
            PinDef("SH4", "SH4",  "GND",        "passive"),
        ],
    ), is_anchored=True)

    # J_EPD: 24-pin 0.5mm bottom-contact ZIF (Pin 18 isolated 1.8V -> C_EPD_VDD1V8 + TP_EPD_1V8!)
    epd_pin_spec = [
        ("1",  "NC1",   "NC_EPD_1",       "no_connect"),
        ("2",  "GDR",   "EPD_GDR",        "passive"),
        ("3",  "RESE",  "EPD_RESE",       "passive"),
        ("4",  "NC4",   "NC_EPD_4",       "no_connect"),
        ("5",  "VSH2",  "EPD_VSH2",       "passive"),
        ("6",  "TSCL",  "NC_EPD_6",       "no_connect"),
        ("7",  "TSDA",  "NC_EPD_7",       "no_connect"),
        ("8",  "BS1",   "GND",            "passive"),
        ("9",  "BUSY",  "EPD_BUSY",       "passive"),
        ("10", "RES#",  "EPD_RST_N",      "passive"),
        ("11", "D/C#",  "EPD_DC_N",       "passive"),
        ("12", "CS#",   "EPD_CS_N",       "passive"),
        ("13", "SCL",   "EPD_SCLK",       "passive"),
        ("14", "SDA",   "EPD_SDA",        "passive"),
        ("15", "VDDIO", "VDD_3V3_PERIPH", "passive"),
        ("16", "VCI",   "VDD_3V3_PERIPH", "passive"),
        ("17", "VSS",   "GND",            "passive"),
        ("18", "VDD",   "EPD_VDD_1V8_INT","passive"),
        ("19", "VPP",   "NC_EPD_19",      "no_connect"),
        ("20", "VSH1",  "EPD_VSH1",       "passive"),
        ("21", "VGH",   "EPD_VGH",        "passive"),
        ("22", "VSL",   "EPD_VSL",        "passive"),
        ("23", "VGL",   "EPD_VGL",        "passive"),
        ("24", "VCOM",  "EPD_VCOM",       "passive"),
        ("SH1","SH1",   "GND",            "passive"),
        ("SH2","SH2",   "GND",            "passive"),
    ]
    add(CompDef(
        ref="J_EPD", value="FH34SRJ-24S-0.5SH", footprint="FH34SRJ-24S-0.5SH",
        mpn="FH34SRJ-24S-0.5SH(50)", lcsc="C324726", x=30.8, y=41.5, layer="F.Cu",
        height_mm=1.00, body_w=14.6, body_h=3.8, category="conn",
        subsystem="EPD Display & Boost", rated_current_a=0.5, unit_usd=0.85,
        notes="24p 0.5mm ZIF for SE0428NQW02/GDEY0426T82 (Pin 18 isolated 1.8V + TP_EPD_1V8; LCSC C324726)",
        pins=[PinDef(*p) for p in epd_pin_spec],
    ), is_anchored=True)

    # J_POGO_FPC: 8-pin 0.5mm Pogo-Bar Flex ZIF (X4-2 PRO V05 RH; Rev G (42.0, 36.8) clears J_EPD IPC-7351B courtyard by +0.20 mm!)
    add(CompDef(
        ref="J_POGO_FPC", value="FH34SRJ-8S-0.5SH", footprint="FH34SRJ-8S-0.5SH",
        mpn="FH34SRJ-8S-0.5SH(50)", lcsc="C88372", x=42.0, y=36.8, layer="F.Cu",
        height_mm=1.00, body_w=6.8, body_h=3.8, category="conn",
        subsystem="USB & Pogo", rated_current_a=1.0, unit_usd=0.48,
        notes="8p 0.5mm ZIF for bottom 4-pin magnetic pogo flex (2x VBUS_RAW, USB D-/D+, 2x GND, CC1/2; LCSC C88372)",
        pins=[
            PinDef("1",   "VBUS1",  "VBUS_RAW",  "passive"),
            PinDef("2",   "VBUS2",  "VBUS_RAW",  "passive"),
            PinDef("3",   "USB_DN", "USBCONN_N", "passive"),
            PinDef("4",   "USB_DP", "USBCONN_P", "passive"),
            PinDef("5",   "GND1",   "GND",       "passive"),
            PinDef("6",   "GND2",   "GND",       "passive"),
            PinDef("7",   "CC1",    "USB_CC1",   "passive"),
            PinDef("8",   "CC2",    "USB_CC2",   "passive"),
            PinDef("SH1", "SH1",    "GND",       "passive"),
            PinDef("SH2", "SH2",    "GND",       "passive"),
        ],
    ), is_anchored=True)

    # J_TOUCH: 6-pin MY181FPCC GT911 COF ZIF (verbatim 1:GND, 2:RST, 3:SCL, 4:SDA, 5:INT, 6:VDD)
    # Placed cleanly at (16.8, 19.8) above GT911_COF_LANDING (y>=21.8), leaving x=11..13.5 open for dual RF CPWG!
    add(CompDef(
        ref="J_TOUCH", value="FH34SRJ-6S-0.5SH", footprint="FH34SRJ-6S-0.5SH",
        mpn="FH34SRJ-6S-0.5SH(50)", lcsc="C224194", x=16.8, y=19.8, layer="F.Cu",
        height_mm=1.00, body_w=5.8, body_h=3.6, category="conn",
        subsystem="Touch (GT911)", rated_current_a=0.5, unit_usd=0.45,
        notes="Verbatim MY181FPCC GT911 COF ZIF (1:GND, 2:RST, 3:TOUCH_SCL, 4:TOUCH_SDA [isolated via Q_I2C_TCH], 5:INT [0x5D PD], 6:VDD; LCSC C224194)",
        pins=[
            PinDef("1",   "GND", "GND",           "passive"),
            PinDef("2",   "RST", "TOUCH_RST_N",   "passive"),
            PinDef("3",   "SCL", "TOUCH_SCL",     "passive"),
            PinDef("4",   "SDA", "TOUCH_SDA",     "passive"),
            PinDef("5",   "INT", "TOUCH_INT",     "passive"),
            PinDef("6",   "VDD", "VDD_3V3_TOUCH", "passive"),
            PinDef("SH1", "SH1", "GND",           "passive"),
            PinDef("SH2", "SH2", "GND",           "passive"),
        ],
    ), is_anchored=True)

    # J_FL: Bottom-left wing 6-pin Frontlight ZIF ((4.48, 42.05) clears H3 O2.80mm screw-head courtyard by +0.020mm & edge by 0.336mm!)
    add(CompDef(
        ref="J_FL", value="FH34SRJ-6S-0.5SH", footprint="FH34SRJ-6S-0.5SH",
        mpn="FH34SRJ-6S-0.5SH(50)", lcsc="C224194", x=4.48, y=42.05, layer="F.Cu",
        height_mm=1.00, body_w=5.8, body_h=3.6, category="conn",
        subsystem="Frontlight", rated_current_a=0.5, unit_usd=0.45,
        notes="6p 0.5mm ZIF for MY181LFPCB dual warm/cool frontlight (1/2=A_COOL/K_COOL, 3/4=A_WARM/K_WARM, 5=NC, 6=GND; LCSC C224194)",
        pins=[
            PinDef("1",   "A_COOL", "FL_COOL_A",  "passive"),
            PinDef("2",   "K_COOL", "FL_COOL_FB", "passive"),
            PinDef("3",   "A_WARM", "FL_WARM_A",  "passive"),
            PinDef("4",   "K_WARM", "FL_WARM_FB", "passive"),
            PinDef("5",   "NC5",    "NC_FL_5",    "no_connect"),
            PinDef("6",   "GND",    "GND",        "passive"),
            PinDef("SH1", "SH1",    "GND",        "passive"),
            PinDef("SH2", "SH2",    "GND",        "passive"),
        ],
    ), is_anchored=True)

    # J_BAT: Flush 0.10 mm bottom-right 3-pad TW 236257 HV-LiPo solder pads
    add(CompDef(
        ref="J_BAT", value="J_BAT_3P_FLUSH", footprint="J_BAT_SolderPads_3P",
        mpn="TW-236257-SOLDERPAD-3P", lcsc="", x=57.8, y=41.6, layer="F.Cu",
        height_mm=0.10, body_w=5.0, body_h=2.2, category="conn",
        subsystem="Power Tree", rated_current_a=2.0, unit_usd=0.0,
        notes="Flush 0.10 mm battery wire solder pads (1=VBAT_RAW->F_BAT, 2=BAT_NTC, 3=GND; NON_BOM_COPPER_PAD)",
        pins=[
            PinDef("1", "VBAT+", "VBAT_RAW", "passive"),
            PinDef("2", "NTC",   "BAT_NTC",  "passive"),
            PinDef("3", "GND",   "GND",      "passive"),
        ],
    ), is_anchored=True)

    # Rev G P02: DNP J_TT_BREAKOUT (15.6x3.8 mm B.Cu) REMOVED — frees +59.3 mm^2 B.Cu & eliminates 26 QSPI/48MHz stubs!

    # 5 Perimeter Tactile Switches (F.Cu, Panasonic EVQP7A01P Drawing No. 1 flat SMD, 0 boss holes, 1.35 mm height, C79167!)
    # Verbatim docs/datasheets/panasonic_evqp7.pdf p.2: top pair {1, 1B (1')} -> Signal; knob pair {2, 2B (2')} -> GND!
    for sref, snet, sx, sy, srot, snote in [
        ("SW_PWR",      "BTN_PWR_N", 54.0,  2.3, 180.0, "OEM top-right Power tactile switch (EVQP7A01P Drawing No.1 flat SMD, knob facing top edge)"),
        ("SW_DN_RIGHT", "BTN_DN_N",  60.6, 12.2,  90.0, "OEM upper-right Next/Down switch (EVQP7A01P Drawing No.1 flat SMD, knob facing right edge)"),
        ("SW_RST",      "SW_RST_N",  60.6, 30.5,  90.0, "OEM lower-right hardware Reset (resets C5, latches & IOEXPs; EVQP7A01P, knob facing right edge)"),
        ("SW_UP_LEFT",  "BTN_UP_N",   1.9, 24.5, 270.0, "OEM lower-left Prev/Up switch (EVQP7A01P Drawing No.1 flat SMD, knob facing left edge)"),
        ("SW_PROG",     "SW_PROG_N", 60.45, 36.3,  90.0, "Recessed ESP32-C5 USB Download Boot + Q_PROG_WEN force-ON (EVQP7A01P, knob facing right edge)"),
    ]:
        add(CompDef(
            ref=sref, value="EVQP7A01P", footprint="SW_Side_Tactile",
            mpn="EVQP7A01P", lcsc="C79167", x=sx, y=sy, rot=srot, layer="F.Cu",
            height_mm=1.35, body_w=3.5, body_h=2.9, category="sw",
            subsystem="Buttons & Wake", unit_usd=0.22, notes=snote,
            pins=[
                PinDef("1",  "1",  snet,  "passive"),
                PinDef("1B", "1'", snet,  "passive"),
                PinDef("2",  "2",  "GND", "power_in"),
                PinDef("2B", "2'", "GND", "power_in"),
            ],
        ), is_anchored=True)

    # -------------------------------------------------------------------------
    # 3. PRIMARY SILICON ON F.Cu: U_TT, Y_TT, U_WIFI, Y_C5, U_FLASH, LATCHES, DEMUX
    # -------------------------------------------------------------------------
    # U_TT: TTIHP27a QFN-64 (9x9mm, 0.90 mm) at heart of central island
    add(CompDef(
        ref="U_TT", value="TTIHP27a_TV0Bio", footprint="QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm",
        mpn="TTIHP27A-QFN64-TV0BIO", lcsc="", x=37.4, y=21.4, layer="F.Cu",
        height_mm=0.90, body_w=9.2, body_h=9.2, category="ic",
        subsystem="TTIHP27a ASIC", unit_usd=12.00,
        notes="Standalone TTIHP27a 4x2 tt_um_tv0bio_harvard Pass-5D (VPWR=1.250V, 48MHz Quartz SPXO)",
        pins=build_ttihp27a_qfn64_pins(),
    ), is_anchored=True)

    # Y_TT: Epson SG-210STF 48.0000MS3 (+/-25 ppm TRUE QUARTZ SPXO, <1ps jitter, always-enabled for Mode A WFE)
    # Rev G: shifted slightly west to (36.3, 14.0) beside U_IOEXP (33.0, 14.0), opening a 3.0x4.0mm pocket right beside U_RTC for Y_RTC + C_RTC_1!
    add(CompDef(
        ref="Y_TT", value="SG-210STF_48M_25ppm", footprint="Osc_SG210STF_2520_4Pin",
        mpn="SG-210STF 48.0000MS3", lcsc="", x=37.35, y=14.20, layer="F.Cu",
        height_mm=0.80, body_w=2.6, body_h=2.1, category="xtal",
        subsystem="TTIHP27a ASIC", unit_usd=1.45,
        notes="Epson SG-210STF 48.0000MS3 +/-25 ppm true quartz SPXO (<1ps RMS jitter; DK SER3806CT-ND GLOBAL_DK_MOUSER)",
        pins=[
            PinDef("1", "ST#", "TT_Y_OE",    "input"),
            PinDef("2", "GND", "GND",        "power_in"),
            PinDef("3", "OUT", "TT_CLK_RAW", "output"),
            PinDef("4", "VCC", "VDD_3V3",    "power_in"),
        ],
    ), is_anchored=True)

    # U_WIFI: ESP32-C5HF4-V1.2 QFN-48 (6x6mm, EP4.70x4.70, 4MB in-package flash -> NO external U_C5_FLASH!)
    # rot=90.0 points Pin 42 (ANT_2G) & Pin 48 (ANT_5G) directly LEFT toward left bridge & ANT1!
    # Rev G: (21.4, 13.95) clears BOTH J_SD & J_TOUCH IPC-7351B courtyards by >= +0.12 mm!
    add(CompDef(
        ref="U_WIFI", value="ESP32-C5HF4-V1.2", footprint="QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm",
        mpn="ESP32-C5HF4-V1.2", lcsc="C54951939", x=21.4, y=13.95, rot=90.0, layer="F.Cu",
        height_mm=0.90, body_w=6.2, body_h=6.2, category="ic",
        subsystem="Wi-Fi/BLE (ESP32-C5)", unit_usd=2.95,
        notes="Espressif ESP32-C5HF4-V1.2 active rev (LCSC C54951939, 4MB in-pkg flash, 48MHz XTAL, direct dual-feed ANT_2G/5G, 0uA offline)",
        pins=build_esp32c5hf4_pins(),
    ), is_anchored=True)

    # Y_C5: Tier-1 Epson Q22FA12800150 (FA-128 48.0000MF20X-K0, +/-10 ppm, CL=10pF, ESR<=60R, LCSC C255900!)
    add(CompDef(
        ref="Y_C5", value="48.000MHz_10ppm_10pF", footprint="Crystal_2016_4Pin",
        mpn="Q22FA12800150", lcsc="C255900", x=23.0, y=9.2, layer="F.Cu",
        height_mm=0.50, body_w=2.1, body_h=1.7, category="xtal",
        subsystem="Wi-Fi/BLE (ESP32-C5)", unit_usd=0.35,
        notes="Epson Q22FA12800150 (FA-128 48.0000MF20X-K0, LCSC C255900, +/-10 ppm, CL=10pF, ESR<=60R, w/ 24 nH & 2x 15pF C1548)",
        pins=[
            PinDef("1", "X1",   "C5_XTAL_P", "passive"),
            PinDef("2", "GND1", "GND",       "passive"),
            PinDef("3", "X2",   "C5_XTAL_N", "passive"),
            PinDef("4", "GND2", "GND",       "passive"),
        ],
    ), is_anchored=True)

    # L_C5_XTAL: Mandatory 24 nH series inductor on ESP32-C5 XTAL_P (Pin 5) per Espressif HDG p.11 (TDK MLG1005S24NJT000, C516790)
    add(CompDef(
        ref="L_C5_XTAL", value="24nH_XTAL", footprint="0402",
        mpn="MLG1005S24NJT000", lcsc="C516790", x=21.0, y=10.2, layer="F.Cu",
        height_mm=0.55, body_w=1.0, body_h=0.5, category="ind",
        subsystem="Wi-Fi/BLE (ESP32-C5)", unit_usd=0.04,
        notes="TDK MLG1005S24NJT000 (LCSC C516790) 24 nH +/-5% series inductor on ESP32-C5 XTAL_P (Pin 5) per Espressif HDG p.11",
        pins=p2("C5_XTAL_P_PIN", "C5_XTAL_P"),
    ))

    # U_FLASH: Winbond W25Q128JVPIQ 16MB QSPI XIP Flash (0.80 mm -> F.Cu right below U_TT QSPI pins!)
    add(CompDef(
        ref="U_FLASH", value="W25Q128JVPIQ", footprint="WSON-8-1EP_6x5mm_P1.27mm",
        mpn="W25Q128JVPIQ", lcsc="C190862", x=37.4, y=29.6, layer="F.Cu",
        height_mm=0.80, body_w=6.2, body_h=5.2, category="ic",
        subsystem="TTIHP27a ASIC", unit_usd=1.15,
        notes="16 MB QSPI XIP Flash on CS0# (LCSC C190862, F.Cu 0.80mm directly below U_TT QSPI pins, <1uA DPD)",
        pins=[
            PinDef("1", "CS#",      "TT_FLASH_CS0_N", "input"),
            PinDef("2", "DO_IO1",   "TT_QSPI_SD1",    "bidirectional"),
            PinDef("3", "WP#_IO2",  "TT_QSPI_SD2",    "bidirectional"),
            PinDef("4", "GND",      "GND",            "power_in"),
            PinDef("5", "DI_IO0",   "TT_QSPI_SD0",    "bidirectional"),
            PinDef("6", "CLK",      "TT_QSPI_SCK",    "input"),
            PinDef("7", "HOLD#_IO3","TT_QSPI_SD3",    "bidirectional"),
            PinDef("8", "VCC",      "VDD_3V3",        "power_in"),
            PinDef("9", "EPAD",     "GND",            "power_in"),
        ],
    ), is_anchored=True)

    # U_TTLATCH: Rev G Missed Win #1 — Single Dual D-FF SN74LVC74ABQAR (TI BQA0014A WQFN-14, 0.80mm, LCSC C33232537!)
    # Consolidates Rev F 2x SN74LVC2G74DCUR + C_LATCH_RST with ZERO firmware change; S4-VULN-1 hardware-unbreakable!
    add(CompDef(
        ref="U_TTLATCH", value="SN74LVC74ABQAR", footprint="WQFN-14-1EP_3x2.5mm_P0.5mm",
        mpn="SN74LVC74ABQAR", lcsc="C33232537", x=30.4, y=17.8, layer="F.Cu",
        height_mm=0.80, body_w=2.5, body_h=3.0, category="ic",
        subsystem="TTIHP27a ASIC", unit_usd=0.28,
        notes="S4-VULN-1 Dual D-FF (TI BQA0014A WQFN-14, 0.80mm, LCSC C33232537): Ch1=TT_CTRL_ENA, Ch2=TT_RST_N, shared SYS_RST_N POR CLR#",
        pins=[
            PinDef("1",  "1CLR#", "SYS_RST_N",         "input"),
            PinDef("2",  "1D",    "C5_SD_CLK_ENA_D",   "input"),
            PinDef("3",  "1CLK",  "C5_TT_LATCH_CLK",   "input"),
            PinDef("4",  "1PRE#", "VDD_3V3",           "input"),
            PinDef("5",  "1Q",    "TT_CTRL_ENA",       "output"),
            PinDef("6",  "1Q#",   "NC_TTLATCH_1QN",    "no_connect"),
            PinDef("7",  "GND",   "GND",               "power_in"),
            PinDef("8",  "2Q#",   "NC_TTLATCH_2QN",    "no_connect"),
            PinDef("9",  "2Q",    "TT_RST_N",          "output"),
            PinDef("10", "2PRE#", "VDD_3V3",           "input"),
            PinDef("11", "2CLK",  "C5_TT_LATCH_CLK",   "input"),
            PinDef("12", "2D",    "C5_SD_MOSI_RST_D",  "input"),
            PinDef("13", "2CLR#", "SYS_RST_N",         "input"),
            PinDef("14", "VCC",   "VDD_3V3",           "power_in"),
            PinDef("15", "EPAD",  "GND",               "power_in"),
        ],
    ), is_anchored=True)

    # U_CS_DEMUX: Rev H — Tier-1 pin- & footprint-identical Nexperia 74LVC1G19GW,125 (SC-70-6 / SOT363-2, 1.10mm, LCSC C148208!)
    add(CompDef(
        ref="U_CS_DEMUX", value="74LVC1G19GW,125", footprint="SC-70-6",
        mpn="74LVC1G19GW,125", lcsc="C148208", x=30.5, y=21.4, layer="F.Cu",
        height_mm=1.10, body_w=2.4, body_h=2.4, category="ic",
        subsystem="TTIHP27a ASIC", unit_usd=0.14,
        notes="Nexperia 74LVC1G19GW,125 1-of-2 decoder/demux (SC-70-6, LCSC C148208, DK 1727-6072-1-ND: A=TT_SPI_DEV_SEL, E#=TT_RAW_CS2_N -> Y0#=TT_EPD_CS_N, Y1#=TT_SD_CS_N)",
        pins=[
            PinDef("1", "A",   "TT_SPI_DEV_SEL", "input"),
            PinDef("2", "GND", "GND",            "power_in"),
            PinDef("3", "E#",  "TT_RAW_CS2_N",   "input"),
            PinDef("4", "Y1#", "TT_SD_CS_N",     "output"),
            PinDef("5", "VCC", "VDD_3V3",        "power_in"),
            PinDef("6", "Y0#", "TT_EPD_CS_N",    "output"),
        ],
    ), is_anchored=True)

    # -------------------------------------------------------------------------
    # 4. POWER TREE, PROTECTION, SENSORS & ANALOG ON F.Cu (<= 1.45 mm MAX!)
    # -------------------------------------------------------------------------
    # VBUS Inlet Protection (F_VBUS 1.5A PTC upstream -> SMF7.5A & USBLC6-2P6 downstream! R1-L03)
    add(CompDef(
        ref="F_VBUS", value="1.5A_PTC", footprint="0603",
        mpn="0603L150SLYR", lcsc="C207018", x=47.2, y=38.6, layer="F.Cu",
        height_mm=1.00, body_w=1.8, body_h=1.0, category="res",
        subsystem="Power Tree", rated_current_a=1.5, rated_v=6.0, unit_usd=0.44,
        notes="Littelfuse 0603L150SLYR 1.5A hold / 3.0A trip 6V PTC UPSTREAM of SMF7.5A TVS (LCSC C207018 — R1-L03)",
        pins=p2("VBUS_RAW", "VBUS_5V"),
    ))
    add(CompDef(
        ref="D_TVS_VBUS", value="SMF7.5A", footprint="SOD-123F",
        mpn="SMF7.5A", lcsc="C123796", x=48.2, y=33.5, rot=90.0, layer="F.Cu",
        height_mm=1.10, body_w=3.8, body_h=1.8, category="diode",
        subsystem="Power Tree", rated_v=7.5, rated_power_w=200.0, unit_usd=0.08,
        notes="200W 7.5V TVS DOWNSTREAM of F_VBUS (LCSC C123796; Vbr=8.33V, Vc=12.9V < 25V BQ25185 abs max)",
        pins=diode2("VBUS_5V", "GND"),
    ), is_anchored=True)
    # U_ESD_USB: ST USBLC6-2P6 (SOT-666, 0.62 mm on F.Cu, rot=270 directly north of J_POGO_FPC -> zero-crossing USB flow-through!)
    add(CompDef(
        ref="U_ESD_USB", value="USBLC6-2P6", footprint="SOT-666",
        mpn="USBLC6-2P6", lcsc="C15999", x=42.4, y=32.8, rot=270.0, layer="F.Cu",
        height_mm=0.62, body_w=1.8, body_h=1.8, category="diode",
        subsystem="USB & Pogo", rated_v=5.25, unit_usd=0.20,
        notes="ST USBLC6-2P6 exact usblc6-2.pdf p.1 pins (Pin 5=VBUS_5V, Pin 2=GND, 1/6=DP, 3/4=DN, rot=270 zero-cross)",
        pins=[
            PinDef("1", "IO1_1", "USBCONN_P", "passive"),
            PinDef("2", "GND",   "GND",       "power_in"),
            PinDef("3", "IO2_1", "USBCONN_N", "passive"),
            PinDef("4", "IO2_2", "USBCONN_N", "passive"),
            PinDef("5", "VBUS",  "VBUS_5V",   "power_in"),
            PinDef("6", "IO1_2", "USBCONN_P", "passive"),
        ],
    ), is_anchored=True)

    # VBAT Inlet Protection (J_BAT -> F_BAT -> Q_BAT_RPP reverse-polarity blocker + PESD5V0S1BA,115 <= 1uA!)
    add(CompDef(
        ref="F_BAT", value="1.5A_PTC", footprint="0603",
        mpn="0603L150SLYR", lcsc="C207018", x=57.2, y=38.8, layer="F.Cu",
        height_mm=1.00, body_w=1.8, body_h=1.0, category="res",
        subsystem="Power Tree", rated_current_a=1.5, rated_v=6.0, unit_usd=0.44,
        notes="Littelfuse 0603L150SLYR 1.5A PTC polyfuse UPSTREAM of battery TVS & RPP (LCSC C207018)",
        pins=p2("VBAT_RAW", "VBAT_FUSED"),
    ))
    add(CompDef(
        ref="Q_BAT_RPP", value="SI2301CDS", footprint="SOT-23",
        mpn="SI2301CDS-T1-GE3", lcsc="C10487", x=60.4, y=25.8, rot=90.0, layer="F.Cu",
        height_mm=1.12, body_w=2.9, body_h=1.6, category="fet",
        subsystem="Power Tree", rated_v=20.0, rated_current_a=3.1, unit_usd=0.06,
        notes="High-side P-FET reverse-polarity blocker (D=VBAT_FUSED, S=VBAT_1S, G=GND)",
        pins=mosfet3("GND", "VBAT_1S", "VBAT_FUSED"),
    ), is_anchored=True)
    add(CompDef(
        ref="D_TVS_BAT", value="PESD5V0S1BA", footprint="SOD-323",
        mpn="PESD5V0S1BA,115", lcsc="C19224", x=59.8, y=39.2, layer="F.Cu",
        height_mm=1.10, body_w=2.8, body_h=1.4, category="diode",
        subsystem="Power Tree", rated_v=5.0, unit_usd=0.07,
        notes="Ultra-low-leakage (<=1uA @ 4.35V) battery ESD/TVS DOWNSTREAM of F_BAT (LCSC C19224)",
        pins=diode2("VBAT_1S", "GND"),
    ))

    # U_CHG: BQ25185DLHR (WSON-10, 0.80mm on F.Cu, 33.0k -> 4.35V/1.1A, 1.0k -> 300mA fast charge!)
    add(CompDef(
        ref="U_CHG", value="BQ25185DLHR", footprint="WSON-10-1EP_2.2x2.0mm_P0.4mm",
        mpn="BQ25185DLHR", lcsc="C19725033", x=49.0, y=21.8, layer="F.Cu",
        height_mm=0.80, body_w=2.6, body_h=2.4, category="ic",
        subsystem="Power Tree", rated_current_a=1.1, unit_usd=1.48,
        notes="TI BQ25185DLHR (LCSC C19725033; 33.0k->4.35V/1.1A, 1.0k->300mA cool sealed thermal, VIN_OVP=18.5V)",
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
    ), is_anchored=True)

    # U_BUCK3V3: TPS62825DMQR (VSON-HR-6, 1.00mm on F.Cu, 2.0A, 4uA PSM, +/-1.0%, TI Table 8-5 0.47uH + Eq. 5 120pF!)
    # Rev G Missed Win #3: PG left cleanly isolated NC_B33_PG (R_B33_PG deleted, matching Board 1!)
    add(CompDef(
        ref="U_BUCK3V3", value="TPS62825DMQR", footprint="VSON-HR-6_1.5x1.5mm_P0.5mm",
        mpn="TPS62825DMQR", lcsc="C2650334", x=49.2, y=25.4, layer="F.Cu",
        height_mm=1.00, body_w=2.0, body_h=2.0, category="ic",
        subsystem="Power Tree", rated_current_a=2.0, unit_usd=0.65,
        notes="TI TPS62825DMQR 2.0A 4uA-PSM +/-1.0% 3.318V buck (LCSC C2650334; 453k/100k + 120pF Cff + 0.47uH DFE201610E-R47M=P2 + 2x22uF 0805)",
        pins=[
            PinDef("1", "EN",  "BUCK_EN",   "input"),
            PinDef("2", "PG",  "NC_B33_PG", "no_connect"),
            PinDef("3", "FB",  "B33_FB",    "input"),
            PinDef("4", "GND", "GND",       "power_in"),
            PinDef("5", "SW",  "B33_SW",    "passive"),
            PinDef("6", "VIN", "VSYS",      "power_in"),
        ],
    ), is_anchored=True)
    add(CompDef(
        ref="L_B33", value="0.47uH_4.8A", footprint="Inductor_2016",
        mpn="DFE201610E-R47M=P2", lcsc="C269773", x=49.1, y=28.4, layer="F.Cu",
        height_mm=1.00, body_w=2.2, body_h=1.8, category="ind",
        subsystem="Power Tree", rated_current_a=4.8, unit_usd=0.22,
        notes="Murata DFE201610E-R47M=P2 (LCSC C269773, 2.0x1.6x1.00mm, 4.8A Isat) — TI Table 8-5 certified 0.47uH buck inductor",
        pins=p2("B33_SW", "VDD_3V3"),
    ), is_anchored=True)

    # U_LDO1V25: TI TLV75801PDRVR (WSON-6, 0.80mm on F.Cu, +/-1%, 1.250V via 127k/100k!)
    # Rev G: y=18.6 opens a 2.05 mm north pocket between U_RTC/U_IOEXP_IN and U_LDO1V25 so C_LDO_OUT & C_LDO_IN sit <2.0 mm from Pins 1 & 6!
    add(CompDef(
        ref="U_LDO1V25", value="TLV75801PDRVR", footprint="WSON-6-1EP_2x2mm_P0.65mm",
        mpn="TLV75801PDRVR", lcsc="C2876308", x=44.8, y=18.6, layer="F.Cu",
        height_mm=0.80, body_w=2.4, body_h=2.4, category="ic",
        subsystem="Power Tree", rated_current_a=0.5, unit_usd=0.45,
        notes="TI TLV75801PDRVR adj +/-1% 500mA LDO trimmed to 1.249V (LCSC C2876308; 127k/100k) for TTIHP27a VPWR",
        pins=[
            PinDef("1", "OUT", "VDD_1V25_TT", "power_out"),
            PinDef("2", "FB",  "LDO1V25_FB",  "input"),
            PinDef("3", "GND", "GND",         "power_in"),
            PinDef("4", "EN",  "VDD_3V3",     "input"),
            PinDef("5", "DNC", "NC_LDO_5",    "no_connect"),
            PinDef("6", "IN",  "VDD_3V3",     "power_in"),
            PinDef("7", "EP",  "GND",         "power_in"),
        ],
    ), is_anchored=True)

    # Rev K K5: Unified 4x TI TPS22919DCKR Load Switches (SC-70-6, 1.10 mm max on F.Cu, LCSC C2149796, active-HIGH ON, 0.1 uA OFF, 24R typ / 35R max QOD, 8 uA typ / 15 uA max I_Q!)
    for sw_ref, sw_x, sw_y, sw_rot, sw_sub, sw_on, sw_vout, sw_nc, sw_note, sw_anc in [
        ("U_WIFI_SW",   23.60,  2.50, 90.0, "Wi-Fi/BLE (ESP32-C5)", "WIFI_SW_ON",    "VDD_3V3_WIFI",   "NC_WIFISW_4",
         "TI TPS22919DCKR SC-70-6 (C2149796, 1.10mm, 0.1uA OFF, QOD): switched ESP32-C5 rail", True),
        ("U_PERIPH_SW", 41.50, 40.70,  0.0, "Power Tree",           "PERIPH_PWR_EN", "VDD_3V3_PERIPH", "NC_PERIPHSW_4",
         "TI TPS22919DCKR SC-70-6 (C2149796, 1.10mm, 0.1uA OFF, QOD): switched EPD & U_EPD_BUF rail (PCAL P0_0 + 100k PD)", True),
        ("U_SD_SW",     39.25,  3.25, 90.0, "Storage (microSD)",    "SD_PWR_EN",     "VDD_3V3_SD",     "NC_SDSW_4",
         "TI TPS22919DCKR SC-70-6 (C2149796, 1.10mm, 0.1uA OFF, QOD): switched microSD rail (PCAL P0_1 + 100k PD)", True),
        ("U_TOUCH_SW",   9.80, 22.30,  0.0, "Touch (GT911)",        "TOUCH_PWR_EN",  "VDD_3V3_TOUCH",  "NC_TOUCHSW_4",
         "TI TPS22919DCKR SC-70-6 (C2149796, 1.10mm, 0.1uA OFF, QOD): switched GT911 touch rail (PCAL P0_2 + 100k PD)", True),
    ]:
        add(CompDef(
            ref=sw_ref, value="TPS22919DCKR", footprint="SC-70-6",
            mpn="TPS22919DCKR", lcsc="C2149796", x=sw_x, y=sw_y, rot=sw_rot, layer="F.Cu",
            height_mm=1.10, body_w=1.40, body_h=2.15, category="ic",
            subsystem=sw_sub, rated_current_a=1.5, unit_usd=0.38, notes=sw_note,
            pins=[
                PinDef("1", "IN",   "VDD_3V3", "power_in"),
                PinDef("2", "GND",  "GND",     "power_in"),
                PinDef("3", "ON",   sw_on,     "input"),
                PinDef("4", "NC4",  sw_nc,     "no_connect"),
                PinDef("5", "QOD",  sw_vout,   "passive"),
                PinDef("6", "VOUT", sw_vout,   "power_out"),
            ],
        ), is_anchored=sw_anc)

    # Rev K K3: Epson RX8130CE B6 10-Pin Integrated-32.768kHz-Crystal RTC (SON-10 3.2x2.5x1.00mm on F.Cu outside ANT1 keepout, LCSC C5879784, addr 0x32!)
    # Replaces PCF8563BS + Y_RTC + C_RTC_1; feeds FOUT (Pin 4) -> I_off-isolated U_FOUT_BUF -> ESP32-C5 Pin 9 (XTAL_32K_P) for ~350 uA Wi-Fi 6 iTWT!
    add(CompDef(
        ref="U_RTC", value="RX8130CE B6", footprint="SON-10_3.2x2.5mm_RX8130CE",
        mpn="RX8130CE B6", lcsc="C5879784", x=33.65, y=14.02, rot=90.0, layer="F.Cu",
        height_mm=1.00, body_w=2.50, body_h=3.20, category="ic",
        subsystem="I2C Sensors", unit_usd=0.44,
        notes="Seiko Epson RX8130CE B6 10-pin integrated-crystal RTC on F.Cu (LCSC C5879784, 0x32; Pin 9 VOUT -> ONLY 1.0uF C_RTC_VOUT to GND; Pin 4 FOUT -> U_FOUT_BUF)",
        pins=[
            PinDef("1",  "VIO",  "VDD_3V3",       "power_in"),
            PinDef("2",  "SCL",  "I2C0_SCL",      "input"),
            PinDef("3",  "SDA",  "I2C0_SDA",      "bidirectional"),
            PinDef("4",  "FOUT", "RTC_FOUT_32K",  "output"),
            PinDef("5",  "/RST", "NC_RTC_RST",    "no_connect"),
            PinDef("6",  "/IRQ", "RTC_IRQ_N",     "open_collector"),
            PinDef("7",  "GND",  "GND",           "power_in"),
            PinDef("8",  "VDD",  "VDD_3V3",       "power_in"),
            PinDef("9",  "VOUT", "RTC_VOUT_1U",   "passive"),
            PinDef("10", "VBAT", "VDD_3V3",       "power_in"),
        ],
    ), is_anchored=True)

    # Rev K K3: U_FOUT_BUF = TI SN74LVC1G125DCKR (SC-70-5, LCSC C7833 — 0 new BOM lines, shared w/ U_EPD_BUF!)
    # Pin 5 VCC = VDD_3V3_WIFI -> enters TI I_off Hi-Z (0 back-drive into U_WIFI.9!) whenever VDD_3V3_WIFI = 0 V!
    add(CompDef(
        ref="U_FOUT_BUF", value="SN74LVC1G125DCKR", footprint="SC-70-5",
        mpn="SN74LVC1G125DCKR", lcsc="C7833", x=26.85, y=18.60, rot=90.0, layer="F.Cu",
        height_mm=1.10, body_w=1.40, body_h=2.15, category="ic",
        subsystem="Wi-Fi/BLE (ESP32-C5)", unit_usd=0.18,
        notes="Rev K K3 TI SN74LVC1G125DCKR SC-70-5 (C7833) on F.Cu: VCC=VDD_3V3_WIFI (I_off Hi-Z when Wi-Fi OFF!) buffering RX8130CE.4 FOUT -> U_WIFI.9 C5_XTAL_32K_P",
        pins=[
            PinDef("1", "OE#", "FOUT_BUF_OE_N", "input"),
            PinDef("2", "A",   "RTC_FOUT_32K",  "input"),
            PinDef("3", "GND", "GND",           "power_in"),
            PinDef("4", "Y",   "C5_XTAL_32K_P", "tri_state"),
            PinDef("5", "VCC", "VDD_3V3_WIFI",  "power_in"),
        ],
    ), is_anchored=True)

    # U_GAUGE: CellWise CW2017BAAD (TDFN-8 2x2mm, 0.80mm on F.Cu, LCSC C2688806)
    add(CompDef(
        ref="U_GAUGE", value="CW2017BAAD", footprint="TDFN-8-1EP_2x2mm_P0.5mm",
        mpn="CW2017BAAD", lcsc="C2688806", x=49.0, y=16.4, layer="F.Cu",
        height_mm=0.80, body_w=2.4, body_h=2.4, category="ic",
        subsystem="I2C Sensors", unit_usd=0.55,
        notes="CellWise CW2017BAAD TDFN-8 2x2 (LCSC C2688806; 1=ID, 2=VCELL 470R RC, 3=VDD 100R RC from VBAT+, 4=VSS, 5=INT_N, 6=TS 10k->GND, 7=SCL, 8=SDA)",
        pins=[
            PinDef("1", "ID",    "NC_CW_1",   "no_connect"),
            PinDef("2", "VCELL", "CW_VCELL",  "input"),
            PinDef("3", "VDD",   "CW_VDD",    "power_in"),
            PinDef("4", "VSS",   "GND",       "power_in"),
            PinDef("5", "INT_N", "CW_ALRT_N", "open_collector"),
            PinDef("6", "TS",    "CW_TS",     "input"),
            PinDef("7", "SCL",   "I2C0_SCL",  "input"),
            PinDef("8", "SDA",   "I2C0_SDA",  "bidirectional"),
            PinDef("9", "EPAD",  "GND",       "power_in"),
        ],
    ), is_anchored=True)

    # -------------------------------------------------------------------------
    # 5. FRONTLIGHT DUAL INDEPENDENT CONSTANT-CURRENT TPS61165DRVR (REV2-H02!)
    # -------------------------------------------------------------------------
    add(CompDef(
        ref="U_FL_COOL", value="TPS61165DRVR", footprint="WSON-6-1EP_2x2mm_P0.65mm",
        mpn="TPS61165DRVR", lcsc="C122568", x=2.2, y=32.5, layer="F.Cu",
        height_mm=0.80, body_w=2.2, body_h=2.2, category="ic",
        subsystem="Frontlight", rated_v=38.0, rated_current_a=1.20, unit_usd=0.78,
        notes="TI TPS61165DRVR Cool LED constant-current boost (LCSC C122568, 0.80mm max, 1.2A ILIM, CTRL=FL_COOL_PWM, 10R FB->20mA)",
        pins=[
            PinDef("1", "FB",   "FL_COOL_FB",   "input"),
            PinDef("2", "COMP", "FL_COOL_COMP", "passive"),
            PinDef("3", "GND",  "GND",          "power_in"),
            PinDef("4", "SW",   "FL_COOL_SW",   "passive"),
            PinDef("5", "CTRL", "FL_COOL_PWM",  "input"),
            PinDef("6", "VIN",  "VSYS_FL",      "power_in"),
            PinDef("7", "EPAD", "GND",          "power_in"),
        ],
    ), is_anchored=True)
    add(CompDef(
        ref="L_FL_COOL", value="10uH_1.33A", footprint="Inductor_3012",
        mpn="VLS3012HBX-100M", lcsc="C518881", x=2.2, y=29.2, layer="F.Cu",
        height_mm=1.20, body_w=3.2, body_h=3.2, category="ind",
        subsystem="Frontlight", rated_current_a=1.33, unit_usd=0.22,
        notes="TDK VLS3012HBX-100M shielded 10uH 1.33A 1.20mm Cool TPS61165 inductor (LCSC C518881)",
        pins=p2("VSYS_FL", "FL_COOL_SW"),
    ), is_anchored=True)
    add(CompDef(
        ref="D_FL_COOL", value="PMEG4010CEH", footprint="SOD-123F",
        mpn="PMEG4010CEH,115", lcsc="C193342", x=2.7, y=35.1, rot=0.0, layer="F.Cu",
        height_mm=1.20, body_w=3.8, body_h=1.8, category="diode",
        subsystem="Frontlight", rated_v=40.0, rated_current_a=1.0, unit_usd=0.08,
        notes="Nexperia 40V 1A 1.20mm Schottky Cool TPS61165 rectifier (LCSC C193342, >38V OVP!)",
        pins=diode2("FL_COOL_A", "FL_COOL_SW"),
    ), is_anchored=True)
    add(_make_cap("C_FL_IN_C",   "4u7_16_0603",  "VSYS_FL",      "GND",  4.58,  4.6, 37.9, "F.Cu", "Frontlight", "U_FL_COOL VIN 4.7uF 16V bulk"))
    add(_make_cap("C_FL_OUT_C",  "10u_50_0805",  "FL_COOL_A",    "GND", 18.50,  2.1, 38.0, "F.Cu", "Frontlight", "U_FL_COOL 50V output cap (10uF 50V 0805 C440198, honest 1.45mm max)"))
    add(_make_cap("C_FL_COMP_C", "220n_16_0402", "FL_COOL_COMP", "GND",  3.00,  5.4, 38.8, "F.Cu", "Frontlight", "U_FL_COOL TPS61165 0.22uF COMP compensation cap"))

    add(CompDef(
        ref="U_FL_WARM", value="TPS61165DRVR", footprint="WSON-6-1EP_2x2mm_P0.65mm",
        mpn="TPS61165DRVR", lcsc="C122568", x=16.8, y=36.8, layer="F.Cu",
        height_mm=0.80, body_w=2.2, body_h=2.2, category="ic",
        subsystem="Frontlight", rated_v=38.0, rated_current_a=1.20, unit_usd=0.78,
        notes="TI TPS61165DRVR Warm LED constant-current boost (LCSC C122568, 0.80mm max, 1.2A ILIM, CTRL=FL_WARM_PWM, 10R FB->20mA)",
        pins=[
            PinDef("1", "FB",   "FL_WARM_FB",   "input"),
            PinDef("2", "COMP", "FL_WARM_COMP", "passive"),
            PinDef("3", "GND",  "GND",          "power_in"),
            PinDef("4", "SW",   "FL_WARM_SW",   "passive"),
            PinDef("5", "CTRL", "FL_WARM_PWM",  "input"),
            PinDef("6", "VIN",  "VSYS_FL",      "power_in"),
            PinDef("7", "EPAD", "GND",          "power_in"),
        ],
    ), is_anchored=True)
    add(CompDef(
        ref="L_FL_WARM", value="10uH_1.33A", footprint="Inductor_3012",
        mpn="VLS3012HBX-100M", lcsc="C518881", x=20.4, y=38.6, layer="F.Cu",
        height_mm=1.20, body_w=3.2, body_h=3.2, category="ind",
        subsystem="Frontlight", rated_current_a=1.33, unit_usd=0.22,
        notes="TDK VLS3012HBX-100M shielded 10uH 1.33A 1.20mm Warm TPS61165 inductor (LCSC C518881)",
        pins=p2("VSYS_FL", "FL_WARM_SW"),
    ), is_anchored=True)
    add(CompDef(
        ref="D_FL_WARM", value="PMEG4010CEH", footprint="SOD-123F",
        mpn="PMEG4010CEH,115", lcsc="C193342", x=24.8, y=37.6, layer="F.Cu",
        height_mm=1.20, body_w=3.8, body_h=1.8, category="diode",
        subsystem="Frontlight", rated_v=40.0, rated_current_a=1.0, unit_usd=0.08,
        notes="Nexperia 40V 1A 1.20mm Schottky Warm TPS61165 rectifier (LCSC C193342, >38V OVP!)",
        pins=diode2("FL_WARM_A", "FL_WARM_SW"),
    ), is_anchored=True)
    add(_make_cap("C_FL_IN_W",   "1u_10_0402_lp", "VSYS_FL",     "GND",  4.58, 16.8, 36.8, "B.Cu", "Frontlight", "U_FL_WARM VIN 1.0uF 10V LP 0.33mm B.Cu bypass (2.18x Vmargin; +4.7uF C_FL_IN_C on VSYS_FL)"))
    add(CompDef(
        ref="C_FL_OUT_W", value="10uF 50V X5R", footprint="0805",
        mpn="GRM21BR61H106KE43L", lcsc="C440198", x=24.9, y=25.3, rot=90.0, layer="F.Cu",
        height_mm=1.45, body_w=2.0, body_h=1.25, category="cap", subsystem="Frontlight",
        rated_v=50.0, working_v=18.50, dielectric="X5R", nom_cap_uf=10.0,
        tolerance="10%", unit_usd=0.08,
        notes="U_FL_WARM 50V output cap (10uF 50V 0805 C440198, honest 1.45mm max)",
        pins=p2("FL_WARM_A", "GND"),
    ))
    add(_make_cap("C_FL_COMP_W", "220n_16_0402", "FL_WARM_COMP", "GND",  3.00, 16.0, 36.8, "F.Cu", "Frontlight", "U_FL_WARM TPS61165 0.22uF COMP compensation cap"))

    # High-side frontlight power gate controlled by U_IOEXP.P6 (FL_BOOST_EN -> 0.01uA sleep draw!; driver merged into Q_PWR_DUAL per Rev G P07!)
    add(CompDef(
        ref="Q_FL_PWR", value="SI2301CDS", footprint="SOT-23",
        mpn="SI2301CDS-T1-GE3", lcsc="C10487", x=45.2, y=29.4, rot=90.0, layer="F.Cu",
        height_mm=1.12, body_w=2.9, body_h=1.6, category="fet",
        subsystem="Frontlight", rated_v=20.0, rated_current_a=3.1, unit_usd=0.06,
        notes="High-side P-FET gating VSYS -> VSYS_FL for dual TPS61165DRVR (0.01uA sleep when FL_BOOST_EN=0!)",
        pins=mosfet3("FL_PWR_GATE_N", "VSYS", "VSYS_FL"),
    ), is_anchored=True)

    # -------------------------------------------------------------------------
    # 6. EPD +/-20V BOOST ON F.Cu (FNR4012S470MT + 55V AO3422 + 3x PMEG4010CEH + Direct 2.2R R_ESE_SSD)
    # -------------------------------------------------------------------------
    add(CompDef(
        ref="L_EPD", value="47uH_0.50A", footprint="Inductor_4012",
        mpn="FNR4012S470MT", lcsc="C167794", x=24.6, y=33.8, layer="F.Cu",
        height_mm=1.20, body_w=4.2, body_h=4.2, category="ind",
        subsystem="EPD Display & Boost", rated_current_a=0.50, unit_usd=0.06,
        notes="cjiang FNR4012S470MT shielded 47uH 0.50A 1.20mm EPD boost inductor (LCSC C167794, 4.5k stk; DK alt VLS4012ET-470M)",
        pins=p2("VDD_3V3_PERIPH", "EPD_SW"),
    ), is_anchored=True)
    add(CompDef(
        ref="Q_EPD", value="AO3422", footprint="SOT-23",
        mpn="AO3422", lcsc="C37130", x=29.2, y=37.7, layer="F.Cu",
        height_mm=1.12, body_w=2.9, body_h=1.6, category="fet",
        subsystem="EPD Display & Boost", rated_v=55.0, rated_current_a=2.1, unit_usd=0.08,
        notes="Alpha & Omega AO3422 55V 2.1A (<200mOhm @ Vgs=2.5V, SOT-23, LCSC C37130)",
        pins=mosfet3("EPD_GDR", "EPD_RESE", "EPD_SW"),
    ), is_anchored=True)
    for dref, kn, an, dx, dy, dnote in [
        ("D_EPD3", "EPD_VGH",    "EPD_SW",     29.8, 35.0, "+20V VGH 40V 1.20mm Schottky rectifier (LCSC C193342)"),
        ("D_EPD2", "GND",        "EPD_CP_NEG", 35.1, 33.8, "Negative charge-pump clamp 40V Schottky (LCSC C193342)"),
        ("D_EPD1", "EPD_CP_NEG", "EPD_VGL",    35.1, 36.4, "-20V VGL 40V 1.20mm inverting rectifier (LCSC C193342)"),
    ]:
        add(CompDef(
            ref=dref, value="PMEG4010CEH", footprint="SOD-123F",
            mpn="PMEG4010CEH,115", lcsc="C193342", x=dx, y=dy, layer="F.Cu",
            height_mm=1.20, body_w=3.8, body_h=1.8, category="diode",
            subsystem="EPD Display & Boost", rated_v=40.0, rated_current_a=1.0, unit_usd=0.08,
            notes=dnote, pins=diode2(kn, an),
        ), is_anchored=True)
    # Rev G P16: JP_RESE & R_ESE_UC (0.47R) REMOVED -> direct 0603 R_ESE_SSD (2.2R) between EPD_RESE and GND!

    # -------------------------------------------------------------------------
    # 7. REV K WAKE LATCH, TRUE I_OFF ISOLATORS, MUX INVERTERS & DIODES ON F.Cu (<= 1.45 mm)
    # -------------------------------------------------------------------------
    # Rev K K2: Deadlock-Free Y_TT (48 MHz SG-210STF) Deep-Sleep Wake Latch (~1.95 mA -> 210.30 uA!):
    #   U_YTT_BUF (SN74AUP1G17DBVR SOT-23-5 C183012, 1.45 mm on F.Cu!) + U_YTT_FF (SN74LVC1G74DCUR VSSOP-8 C70285, 0.90 mm on F.Cu!)
    #   + D_YTT_CLR (BAT54AW-7-F SOT-323 C134404: 1=SYS_RST_N, 2=TT_WAKE_INT_N, 3=Y_TT_CLR_N)
    add(CompDef(
        ref="U_YTT_BUF", value="SN74AUP1G17DBVR", footprint="SOT-23-5",
        mpn="SN74AUP1G17DBVR", lcsc="C183012", x=57.55, y=20.10, rot=90.0, layer="F.Cu",
        height_mm=1.45, body_w=2.9, body_h=1.6, category="ic",
        subsystem="TTIHP27a ASIC", unit_usd=0.24,
        notes="Rev K K2 TI SN74AUP1G17DBVR SOT-23-5 (C183012, 1.45mm on F.Cu, 0.5uA typ) Schmitt-trigger buffer after 10k+100pF (1us) glitch filter on TT_SLEEP_STROBE",
        pins=[
            PinDef("1", "NC",  "NC_YTT_BUF_1",    "no_connect"),
            PinDef("2", "A",   "SLP_FILT_RC",     "input"),
            PinDef("3", "GND", "GND",             "power_in"),
            PinDef("4", "Y",   "SLP_CLK_SCHMITT", "output"),
            PinDef("5", "VCC", "VDD_3V3",         "power_in"),
        ],
    ), is_anchored=True)
    add(CompDef(
        ref="U_YTT_FF", value="SN74LVC1G74DCUR", footprint="VSSOP-8_2.3x2mm_P0.5mm",
        mpn="SN74LVC1G74DCUR", lcsc="C70285", x=56.40, y=6.80, rot=90.0, layer="F.Cu",
        height_mm=0.90, body_w=2.4, body_h=2.3, category="ic",
        subsystem="TTIHP27a ASIC", unit_usd=0.35,
        notes="Rev K K2 TI SN74LVC1G74DCUR VSSOP-8 (C70285, 0.90mm on F.Cu): 1=CLK=SLP_CLK_SCHMITT, 2=D=VDD_3V3, 3=Q#=TT_Y_OE (->Y_TT.1 ST#), 4=GND, 5=Q=NC, 6=CLR#=Y_TT_CLR_N, 7=PRE#=VDD_3V3, 8=VCC=VDD_3V3",
        pins=[
            PinDef("1", "CLK",  "SLP_CLK_SCHMITT", "input"),
            PinDef("2", "D",    "VDD_3V3",         "input"),
            PinDef("3", "Q#",   "TT_Y_OE",         "output"),
            PinDef("4", "GND",  "GND",             "power_in"),
            PinDef("5", "Q",    "NC_YTT_FF_Q",     "no_connect"),
            PinDef("6", "CLR#", "Y_TT_CLR_N",      "input"),
            PinDef("7", "PRE#", "VDD_3V3",         "input"),
            PinDef("8", "VCC",  "VDD_3V3",         "power_in"),
        ],
    ), is_anchored=True)
    add(CompDef(
        ref="D_YTT_CLR", value="BAT54AW", footprint="SOT-323",
        mpn="BAT54AW-7-F", lcsc="C134404", x=56.0, y=26.0, layer="F.Cu",
        height_mm=1.10, body_w=2.1, body_h=1.3, category="diode",
        subsystem="TTIHP27a ASIC", rated_v=30.0, rated_current_a=0.2, unit_usd=0.06,
        notes="Rev K K2 BAT54AW-7-F (C134404) common-anode wired-AND async wake/POR clear into U_YTT_FF.6 CLR# (1=K1=SYS_RST_N, 2=K2=TT_WAKE_INT_N, 3=A_COM=Y_TT_CLR_N)",
        pins=bat54a("SYS_RST_N", "TT_WAKE_INT_N", "Y_TT_CLR_N"),
    ))

    # Rev K K4: U_WIFI_LVL = TI SN74AXC4T774RSVR (UQFN-16 1.8x2.6x0.55mm, LCSC C1849454, NO EPAD; replaces Q_UART_ISO!)
    # Pin 14 VCCA = VDD_3V3 (AON), Pin 13 VCCB = VDD_3V3_WIFI (switched); DIR1..4 & OE# strapped strictly to VDD_3V3/GND!
    add(CompDef(
        ref="U_WIFI_LVL", value="SN74AXC4T774RSVR", footprint="UQFN-16_1.8x2.6mm_P0.4mm_RSV",
        mpn="SN74AXC4T774RSVR", lcsc="C1849454", x=27.75, y=15.6, layer="F.Cu",
        height_mm=0.55, body_w=1.80, body_h=2.60, category="ic",
        subsystem="Wi-Fi/BLE (ESP32-C5)", unit_usd=0.65,
        notes="Rev K K4 TI SN74AXC4T774RSVR UQFN-16 (C1849454, NO EPAD): true I_off & VCC<100mV Hi-Z isolator on UART0 TX/RX/RTS# & C5_WAKE_TT_N (VCCA=VDD_3V3, VCCB=VDD_3V3_WIFI)",
        pins=[
            PinDef("1",  "A1",   "TT_UART_TX",         "input"),
            PinDef("2",  "A2",   "LVL_TT_UART_RX_RAW", "tri_state"),
            PinDef("3",  "A3",   "TT_UART_RTS_N",      "input"),
            PinDef("4",  "A4",   "TT_C5_WAKE_N",       "tri_state"),
            PinDef("5",  "DIR3", "VDD_3V3",            "input"),
            PinDef("6",  "DIR4", "GND",                "input"),
            PinDef("7",  "OE#",  "GND",                "input"),
            PinDef("8",  "GND",  "GND",                "power_in"),
            PinDef("9",  "B4",   "C5_WAKE_TT_N",       "input"),
            PinDef("10", "B3",   "C5_UART0_CTS",       "tri_state"),
            PinDef("11", "B2",   "C5_UART0_TX",        "input"),
            PinDef("12", "B1",   "C5_UART0_RX",        "tri_state"),
            PinDef("13", "VCCB", "VDD_3V3_WIFI",       "power_in"),
            PinDef("14", "VCCA", "VDD_3V3",            "power_in"),
            PinDef("15", "DIR1", "VDD_3V3",            "input"),
            PinDef("16", "DIR2", "GND",                "input"),
        ],
    ))

    # Dual N-MOSFETs (SOT-363, 1.10 mm, LCSC C83571): Q_I2C_TT (single-master I2C0), Q_I2C_TCH, Q_PWR_DUAL & Q_MUX_EN_INV
    for ref, note, x, y, sub, p_arg, is_anc in [
        ("Q_I2C_TT", "TTIHP27a single-master open-drain I2C0 bridge (S=GND, D=I2C0_SCL/SDA; Q_I2C_C5 removed per K6)",
         22.0, 29.9, "TTIHP27a ASIC",
         ("GND", "TT_I2C_SCL_DRV", "I2C0_SDA", "GND", "TT_I2C_SDA_DRV", "I2C0_SCL"), True),
        ("Q_I2C_TCH", "Anti-backfeed AN97055 GT911 touch I2C0 pass-FET (S=TOUCH side, G=VDD_3V3_TOUCH, D=I2C0 always-on; 0.0uA back-feed — R1-M01)",
         6.4, 22.3, "Touch (GT911)",
         ("TOUCH_SCL", "VDD_3V3_TOUCH", "I2C0_SDA", "TOUCH_SDA", "VDD_3V3_TOUCH", "I2C0_SCL"), True),
        ("Q_PWR_DUAL", "Local dual NFET beside U_CHG: Ch1=FL_BOOST_EN->FL_PWR_GATE_N, Ch2=VBUS_GATE->VBUS_DET_N",
         45.3, 32.8, "Power Tree",
         ("GND", "FL_BOOST_EN", "VBUS_DET_N", "GND", "VBUS_GATE", "FL_PWR_GATE_N"), True),
        ("Q_MUX_EN_INV", "Rev K K5 dual NFET inverter: Ch1 PERIPH_PWR_EN -> EPD_ISO_EN_N (U_EPD_ISO.13 EN#); Ch2 SD_PWR_EN -> SD_MUX_EN_N (U_SD_MUX.13 EN#)",
         33.4, 31.8, "Power Tree",
         ("GND", "PERIPH_PWR_EN", "SD_MUX_EN_N", "GND", "SD_PWR_EN", "EPD_ISO_EN_N"), False),
    ]:
        add(CompDef(
            ref=ref, value="2N7002DW", footprint="SOT-363",
            mpn="2N7002DW-7-F", lcsc="C83571", x=x, y=y, layer="F.Cu",
            height_mm=1.10, body_w=2.4, body_h=2.4, category="fet",
            subsystem=sub, rated_v=60.0, rated_current_a=0.115, unit_usd=0.07,
            notes=note, pins=dual_nmos(*p_arg),
        ), is_anchored=is_anc)

    # Small-signal N-FETs on gate-ESD-protected Vishay 2N7002K-T1-GE3 (SOT-23, LCSC C81445, 2 kV HBM ESD!)
    for ref, x, y, rot, sub, pns, note, is_anc in [
        ("Q_EPD_RST",    28.50, 32.00, 90.0, "EPD Display & Boost",
         mosfet3("VDD_3V3_PERIPH", "EPD_RST_N", "TT_EPD_RST_N"),
         "Vishay 2N7002K-T1-GE3 (C81445, 2kV gate ESD): AN97055 pass-FET isolating PCAL6416A P0_4 <-> EPD_RST_N (0 back-feed!)", True),
        ("Q_SEL_RST",    23.5,   6.2, 90.0, "TTIHP27a ASIC",
         mosfet3("C5_TT_SEL_RST", "GND", "TT_SEL_RST_N"),
         "Vishay 2N7002K-T1-GE3 (C81445, 2kV gate ESD): open-drain inverter C5 GPIO23 -> TT_SEL_RST_N", True),
    ]:
        add(CompDef(
            ref=ref, value="2N7002K", footprint="SOT-23",
            mpn="2N7002K-T1-GE3", lcsc="C81445", x=x, y=y, rot=rot, layer="F.Cu",
            height_mm=1.12, body_w=2.9, body_h=1.6, category="fet",
            subsystem=sub, rated_v=60.0, rated_current_a=0.3, unit_usd=0.04,
            notes=note, pins=pns,
        ), is_anchored=is_anc)

    # Round-8b Bulletproof SW_PROG Force-ON High-Side P-FET into WIFI_SW_ON (closes R1R8-H1, R1R8-M4, R2K8-H2, R5-L01; 0 new BOM lines!):
    #   Pin 1 (Gate) = SW_PROG_N (pulled to VDD_3V3 via 10k R_SW_PROG_PU -> V_GS = 0 V OFF when SW_PROG released; V_GS = -3.32 V ON when SW_PROG held),
    #   Pin 2 (Source) = VDD_3V3, Pin 3 (Drain) = WIFI_SW_ON (10k R_PCAL_WEN_SER isolates PCAL6416A P0_3 to <= 332 uA even if P0_3 = 0).
    add(CompDef(
        ref="Q_PROG_WEN", value="SI2301CDS", footprint="SOT-23",
        mpn="SI2301CDS-T1-GE3", lcsc="C10487", x=56.5, y=10.5, rot=0.0, layer="F.Cu",
        height_mm=1.12, body_w=2.9, body_h=1.6, category="fet",
        subsystem="Wi-Fi/BLE (ESP32-C5)", rated_v=20.0, rated_current_a=3.1, unit_usd=0.06,
        notes="Vishay SI2301CDS-T1-GE3 SOT-23 P-FET (C10487, F.Cu 1.12mm): G=SW_PROG_N, S=VDD_3V3, D=WIFI_SW_ON — forces U_WIFI_SW ON continuously while SW_PROG is held for blank-C5 USB/JTAG flashing (R1R8-M4/R2K8-H2a)",
        pins=mosfet3("SW_PROG_N", "VDD_3V3", "WIFI_SW_ON"),
    ))

    # Compact SOD-523 & SOD-882 Schottky / ESD Diodes on F.Cu
    add(CompDef(
        ref="D_PROG_CC", value="BAT54XV2T1G", footprint="SOD-523",
        mpn="BAT54XV2T1G", lcsc="C81572", x=58.2, y=33.5, rot=90.0, layer="F.Cu",
        height_mm=0.65, body_w=1.6, body_h=0.9, category="diode",
        subsystem="Buttons & Wake", rated_v=30.0, rated_current_a=0.2, unit_usd=0.05,
        notes="onsemi BAT54XV2T1G SOD-523 (C81572, 1=K=SW_PROG_N, 2=A=C5_BOOT_N) isolating SW_PROG from switched VDD_3V3_WIFI!",
        pins=diode2("SW_PROG_N", "C5_BOOT_N"),
    ))
    add(CompDef(
        ref="D_RST_OR1", value="BAT54XV2T1G", footprint="SOD-523",
        mpn="BAT54XV2T1G", lcsc="C81572", x=60.42, y=20.40, rot=90.0, layer="F.Cu",
        height_mm=0.65, body_w=1.6, body_h=0.9, category="diode",
        subsystem="Buttons & Wake", rated_v=30.0, rated_current_a=0.2, unit_usd=0.05,
        notes="onsemi BAT54XV2T1G SOD-523 (C81572, 1=K=SW_RST_N, 2=A=WIFI_CHIP_PU) isolating SW_RST from switched VDD_3V3_WIFI!",
        pins=diode2("SW_RST_N", "WIFI_CHIP_PU"),
    ), is_anchored=True)
    add(CompDef(
        ref="D_RST_OR2", value="BAT54XV2T1G", footprint="SOD-523",
        mpn="BAT54XV2T1G", lcsc="C81572", x=55.6, y=27.6, layer="F.Cu",
        height_mm=0.65, body_w=1.6, body_h=0.9, category="diode",
        subsystem="Buttons & Wake", rated_v=30.0, rated_current_a=0.2, unit_usd=0.05,
        notes="onsemi BAT54XV2T1G SOD-523 (LCSC C81572, 1=K=SW_RST_N, 2=A=SYS_RST_N): SW_RST discharges shared 1.0ms SYS_RST_N",
        pins=diode2("SW_RST_N", "SYS_RST_N"),
    ))
    add(CompDef(
        ref="D_WAKE_VBUS", value="BAT54XV2T1G", footprint="SOD-523",
        mpn="BAT54XV2T1G", lcsc="C81572", x=51.75, y=22.0, rot=90.0, layer="F.Cu",
        height_mm=0.65, body_w=1.6, body_h=0.9, category="diode",
        subsystem="Buttons & Wake", rated_v=30.0, rated_current_a=0.2, unit_usd=0.05,
        notes="onsemi BAT54XV2T1G SOD-523 (LCSC C81572, 1=K=VBUS_DET_N, 2=A=TT_WAKE_INT_N): VBUS attach wakes TT_WAKE_INT_N & U_YTT_FF immediately",
        pins=diode2("VBUS_DET_N", "TT_WAKE_INT_N"),
    ))
    add(CompDef(
        ref="D_ESD_PROG", value="PESD5V0S1UL", footprint="SOD-882",
        mpn="PESD5V0S1UL,315", lcsc="C85402", x=57.2, y=36.2, layer="F.Cu",
        height_mm=0.50, body_w=1.0, body_h=0.6, category="diode",
        subsystem="Buttons & Wake", rated_v=5.0, unit_usd=0.02,
        notes="Nexperia PESD5V0S1UL,315 (LCSC C85402, unified w/ Board 1) 5V ESD diode on recessed SW_PROG",
        pins=diode2("SW_PROG_N", "GND"),
    ))

    # -------------------------------------------------------------------------
    # 8. ULTRA-THIN ICS ON F.Cu SO B.Cu HAS ZERO ICS & ZERO <0.40mm LEADLESS PARTS!
    # -------------------------------------------------------------------------
    # U_PSRAM: APS6404L-3SQR-ZR (USON-8 3x2mm, 0.50mm on F.Cu right beside U_FLASH & U_TT, ALWAYS-ON VDD_3V3!)
    add(CompDef(
        ref="U_PSRAM", value="APS6404L-3SQR-ZR", footprint="USON-8-1EP_3x2mm_P0.5mm",
        mpn="APS6404L-3SQR-ZR", lcsc="C3040877", x=31.8, y=28.0, layer="F.Cu",
        height_mm=0.50, body_w=3.2, body_h=2.2, category="ic",
        subsystem="TTIHP27a ASIC", unit_usd=1.45,
        notes="AP Memory 8MB QSPI PSRAM cleanly powered from VDD_3V3 (LCSC C3040877; 0V QSPI back-feed eliminated!)",
        pins=[
            PinDef("1", "CE#",     "TT_PSRAM_CS1_N", "input"),
            PinDef("2", "SO_SIO1", "TT_QSPI_SD1",    "bidirectional"),
            PinDef("3", "SIO2",    "TT_QSPI_SD2",    "bidirectional"),
            PinDef("4", "VSS",     "GND",            "power_in"),
            PinDef("5", "SI_SIO0", "TT_QSPI_SD0",    "bidirectional"),
            PinDef("6", "SCLK",    "TT_QSPI_SCK",    "input"),
            PinDef("7", "SIO3",    "TT_QSPI_SD3",    "bidirectional"),
            PinDef("8", "VDD",     "VDD_3V3",        "power_in"),
            PinDef("9", "EPAD",    "GND",            "power_in"),
        ],
    ), is_anchored=True)

    # Rev K K1 (Design A): 1x NXP PCAL6416AHF,128 (HWQFN-24 SOT994-1 4x4mm P0.5mm EP2.1x2.1mm, 0.80mm max on F.Cu, LCSC C2652287, addr 0x20!)
    # Consolidates 2x TCA6408ARSVR + button wake diodes + discrete button pull-ups w/ Agile I/O input latch & internal 100k pull-ups!
    add(CompDef(
        ref="U_IOEXP", value="PCAL6416AHF,128", footprint="HWQFN-24_4x4mm_P0.5mm_EP",
        mpn="PCAL6416AHF,128", lcsc="C2652287", x=43.85, y=12.6, layer="F.Cu",
        height_mm=0.80, body_w=4.0, body_h=4.0, category="ic",
        subsystem="I2C Sensors", unit_usd=0.79,
        notes="Rev K K1 NXP PCAL6416AHF,128 HWQFN-24 SOT994-1 (LCSC C2652287, 0x20; P0_0..7=outputs, P1_0..7=latched wake inputs -> Pin 22 INT#=TT_WAKE_INT_N, Pin 25 EPAD=GND)",
        pins=[
            PinDef("1",  "P0_0",       "PERIPH_PWR_EN", "bidirectional"),
            PinDef("2",  "P0_1",       "SD_PWR_EN",     "bidirectional"),
            PinDef("3",  "P0_2",       "TOUCH_PWR_EN",  "bidirectional"),
            PinDef("4",  "P0_3",       "WIFI_PWR_EN",   "bidirectional"),
            PinDef("5",  "P0_4",       "TT_EPD_RST_N",  "bidirectional"),
            PinDef("6",  "P0_5",       "TOUCH_RST_N",   "bidirectional"),
            PinDef("7",  "P0_6",       "FL_MUX_SEL",    "bidirectional"),
            PinDef("8",  "P0_7",       "FL_BOOST_EN",   "bidirectional"),
            PinDef("9",  "VSS",        "GND",           "power_in"),
            PinDef("10", "P1_0",       "BTN_UP_N",      "bidirectional"),
            PinDef("11", "P1_1",       "BTN_DN_N",      "bidirectional"),
            PinDef("12", "P1_2",       "BTN_PWR_N",     "bidirectional"),
            PinDef("13", "P1_3",       "SD_CD_N",       "bidirectional"),
            PinDef("14", "P1_4",       "CHG_STAT1_N",   "bidirectional"),
            PinDef("15", "P1_5",       "CW_ALRT_N",     "bidirectional"),
            PinDef("16", "P1_6",       "RTC_IRQ_N",     "bidirectional"),
            PinDef("17", "P1_7",       "TT_C5_WAKE_N",  "bidirectional"),
            PinDef("18", "ADDR",       "GND",           "input"),
            PinDef("19", "SCL",        "I2C0_SCL",      "input"),
            PinDef("20", "SDA",        "I2C0_SDA",      "bidirectional"),
            PinDef("21", "VDD_P",      "VDD_3V3",       "power_in"),
            PinDef("22", "INT#",       "TT_WAKE_INT_N", "open_collector"),
            PinDef("23", "VDD_I2C",    "VDD_3V3",       "power_in"),
            PinDef("24", "RESET#",     "SYS_RST_N",     "input"),
            PinDef("25", "EPAD",       "GND",           "power_in"),
        ],
    ), is_anchored=True)

    # Rev K K7: Yageo YC124-FR-0710KL 0402x4 Convex 10k 1% Resistor Array on F.Cu (0.55 mm max -> F.Cu preserves B.Cu <= 0.40 mm!)
    add(CompDef(
        ref="RN_QSPI_PU", value="4x10k 1%", footprint="R_Array_Convex_4x0402",
        mpn="YC124-FR-0710KL", lcsc="C136853", x=42.2, y=29.8, layer="F.Cu",
        height_mm=0.55, body_w=2.0, body_h=1.0, category="res",
        subsystem="TTIHP27a ASIC", rated_v=50.0, rated_power_w=0.063, tolerance="1%", unit_usd=0.02,
        notes="Rev K K7 Yageo YC124-FR-0710KL (C136853) 0402x4 10k 1% pull-up array on F.Cu for QSPI CS0#/CS1#/IO2/IO3",
        pins=[
            PinDef("1", "R1A", "TT_FLASH_CS0_N", "passive"),
            PinDef("2", "R2A", "TT_PSRAM_CS1_N", "passive"),
            PinDef("3", "R3A", "TT_QSPI_SD2",    "passive"),
            PinDef("4", "R4A", "TT_QSPI_SD3",    "passive"),
            PinDef("5", "R4B", "VDD_3V3",        "passive"),
            PinDef("6", "R3B", "VDD_3V3",        "passive"),
            PinDef("7", "R2B", "VDD_3V3",        "passive"),
            PinDef("8", "R1B", "VDD_3V3",        "passive"),
        ],
    ))

    # 3x TS3A5018RSVR (EXACT UQFN-16 RSV0016A 1.80x2.60x0.55mm pinout: 6=GND, 13=EN#, 14=V+, 15=IN! F.Cu, LCSC C201641)
    _populate_build_tt27a_c5_reve_components_p2(anchored, add, comps)
    return comps, anchored
