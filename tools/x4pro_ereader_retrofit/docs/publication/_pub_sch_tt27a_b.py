from _pub_sch_core import *
from _pub_sch_tt27a_a import *

def render_tt27a_sheet5(ctx, pdf):
    fig, ax = new_sheet(ctx, 5, TT27A_SHEET_TITLES[4])

    # ZONE A (Left): EPD Bus Isolation Mux (U_EPD_ISO + U_EPD_BUF + Q_EPD_RST) & J_EPD (24p FPC)
    draw_zone(ax, 0.62, 0.62, 6.20, 9.40, "EPD BUS ISOLATOR (U_EPD_ISO + U_EPD_BUF) & J_EPD 24-PIN FPC", accent=C_NAVY)

    # U_EPD_ISO (TS3A5018RSVR) shifted right to x=1.95 so left flags never clip border!
    ueiso = ctx.comp("U_EPD_ISO")
    eip = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ueiso["pins"]}
    c_eiso = draw_ic(
        ctx, ax, 1.95, 6.50, 1.15, 3.05, "U_EPD_ISO", "TS3A5018", "EPD Bus Iso",
        left_pins=[eip["16"], eip["3"], eip["9"], eip["12"], eip["13"], eip["15"], eip["14"], eip["6"]],
        right_pins=[eip["2"], eip["5"], eip["7"], eip["10"], eip["1"], eip["4"], eip["8"], eip["11"]],
        pin_fs=4.0, num_fs=3.8, tick=0.12,
    )
    for pn in ("16", "3", "9", "12"):
        terminate_pin(ctx, ax, c_eiso[pn][0], c_eiso[pn][1], eip[pn][2], 5, side="LEFT", stub=0.06, fs=3.8)
    # Pin 13 EN# + R_EPDISO_EN_PU neatly below-left clear of pin 12!
    p13 = c_eiso["13"]
    draw_wire(ax, [p13, (p13[0] - 0.14, p13[1])], color=C_WIRE_SIG, lw=0.8)
    draw_flag(ax, p13[0] - 0.14, p13[1], "EPD_ISO_EN_N", dest_sheets=ctx.dest_sheets("EPD_ISO_EN_N", 5), side="LEFT", stub=0.05, fs=3.7)
    repu1, repu2 = draw_resistor(ctx, ax, 1.85, 6.08, "R_EPDISO_EN_PU", orient="V", length=0.24, label_pos="RIGHT", fs=3.6)
    draw_pwr(ax, repu1[0], repu1[1], "VDD_3V3", stub=0.06, direction="UP", fs=3.7)
    draw_net_label(ax, repu2[0], repu2[1] - 0.02, "EPD_ISO_EN_N", color=C_WIRE_SIG, va="top", fs=3.5)
    draw_gnd(ax, c_eiso["15"][0], c_eiso["15"][1], stub=0.08, direction="LEFT")
    draw_pwr(ax, c_eiso["14"][0], c_eiso["14"][1], "VDD_3V3", stub=0.10, direction="LEFT", fs=3.9)
    ci1, ci2 = draw_capacitor(ctx, ax, 0.95, 6.08, "C_EPD_ISO", orient="V", length=0.24, label_pos="RIGHT", fs=3.7)
    draw_pwr(ax, ci1[0], ci1[1], "VDD_3V3", stub=0.07, direction="UP", fs=3.8)
    draw_gnd(ax, ci2[0], ci2[1], stub=0.05)
    draw_gnd(ax, c_eiso["6"][0], c_eiso["6"][1], stub=0.08, direction="LEFT")
    for pn in ("2", "5", "7", "10"):
        terminate_pin(ctx, ax, c_eiso[pn][0], c_eiso[pn][1], eip[pn][2], 5, side="RIGHT", stub=0.06, fs=3.8)
    for pn in ("1", "4", "8", "11"):
        draw_nc(ax, c_eiso[pn][0], c_eiso[pn][1])

    # U_EPD_BUF (SN74LVC1G125DCKR on VDD_3V3_PERIPH!) shifted neatly clear of J_EPD flags!
    uebuf = ctx.comp("U_EPD_BUF")
    ebp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uebuf["pins"]}
    c_ebuf = draw_ic(
        ctx, ax, 1.75, 4.10, 1.05, 1.22, "U_EPD_BUF", "74LVC1G125", "SDA Read",
        left_pins=[ebp["2"], ebp["1"], ebp["3"]],
        right_pins=[ebp["5"], ebp["4"]],
        pin_fs=4.0, num_fs=3.8, tick=0.12,
    )
    rrd1, rrd2 = draw_resistor(ctx, ax, c_ebuf["2"][0] - 0.34, c_ebuf["2"][1], "R_EPD_RD", orient="H", length=0.32, label_pos="TOP", fs=3.7)
    draw_wire(ax, [c_ebuf["2"], rrd2], color=C_WIRE_SIG, lw=0.8)
    draw_flag(ax, rrd1[0], rrd1[1], "EPD_SDA", dest_sheets=[], side="LEFT", stub=0.04, fs=3.7)
    terminate_pin(ctx, ax, c_ebuf["1"][0], c_ebuf["1"][1], ebp["1"][2], 5, side="LEFT", stub=0.06, fs=3.7)
    draw_gnd(ax, c_ebuf["3"][0], c_ebuf["3"][1], stub=0.08, direction="LEFT")
    p5b = c_ebuf["5"]
    draw_pwr(ax, p5b[0], p5b[1], "VDD_3V3_PERIPH", stub=0.10, direction="UP", fs=3.8)
    cb1, cb2 = draw_capacitor(ctx, ax, 1.00, 3.35, "C_EPDBUF", orient="V", length=0.24, label_pos="RIGHT", fs=3.7)
    draw_pwr(ax, cb1[0], cb1[1], "VDD_3V3_PERIPH", stub=0.07, direction="UP", fs=3.8)
    draw_gnd(ax, cb2[0], cb2[1], stub=0.05)
    terminate_pin(ctx, ax, c_ebuf["4"][0], c_ebuf["4"][1], ebp["4"][2], 5, side="RIGHT", stub=0.06, fs=3.7)

    # Q_EPD_RST (2N7002K)
    qer = draw_mosfet(ctx, ax, 2.05, 2.65, "Q_EPD_RST", kind="NMOS", orient="V", fs=4.0)
    draw_pwr(ax, qer["G"][0], qer["G"][1], "VDD_3V3_PERIPH", stub=0.08, direction="LEFT", fs=3.8)
    draw_flag(ax, qer["D"][0], qer["D"][1], "TT_EPD_RST_N", dest_sheets=ctx.dest_sheets("TT_EPD_RST_N", 5), side="RIGHT", stub=0.10, fs=3.8)
    draw_flag(ax, qer["S"][0], qer["S"][1], "EPD_RST_N", dest_sheets=[], side="RIGHT", stub=0.10, fs=3.8)

    # J_EPD (24p FPC) on right side of Zone A
    jepd = ctx.comp("J_EPD")
    ep = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jepd["pins"]}
    c_epd = draw_ic(
        ctx, ax, 4.55, 2.35, 1.32, 7.20, "J_EPD", "FH34SRJ-24S", "24p FPC",
        left_pins=[ep[str(i)] for i in range(1, 15)],
        right_pins=[ep[str(i)] for i in range(15, 25)] + [ep["SH1"], ep["SH2"]],
        fill=C_CONN_FILL, pin_fs=4.3, num_fs=4.0, tick=0.12,
    )
    for pn in ("1", "4", "6", "7"):
        draw_nc(ax, c_epd[pn][0], c_epd[pn][1])
    draw_gnd(ax, c_epd["8"][0], c_epd["8"][1], stub=0.08, direction="LEFT")
    for pn in ("2", "3", "5", "9", "11", "13", "14"):
        terminate_pin(ctx, ax, c_epd[pn][0], c_epd[pn][1], ep[pn][2], 5, side="LEFT", stub=0.06, fs=3.9)
    # Pin 10 RES# + R_EPD_RST_PU, Pin 12 CS# + R_EPD_CS_PU (shifted cleanly left past BUSY/DC#!)
    for pn, rref in (("10", "R_EPD_RST_PU"), ("12", "R_EPD_CS_PU")):
        pp = c_epd[pn]
        draw_wire(ax, [pp, (pp[0] - 0.85, pp[1])], color=C_WIRE_SIG, lw=0.8)
        draw_junc(ax, pp[0] - 0.85, pp[1], C_WIRE_SIG)
        rp1, rp2 = draw_resistor(ctx, ax, pp[0] - 0.85, pp[1] + 0.24, rref, orient="V", length=0.22, label_pos="LEFT", fs=3.6)
        draw_wire(ax, [(pp[0] - 0.85, pp[1]), rp2], color=C_WIRE_SIG, lw=0.75)
        draw_pwr(ax, rp1[0], rp1[1], "VDD_3V3_PERIPH", stub=0.05, direction="UP", fs=3.6)
        draw_flag(ax, pp[0] - 0.85, pp[1], ep[pn][2], dest_sheets=[], side="LEFT", stub=0.05, fs=3.8)
    for pn in ("15", "16", "18", "20", "21", "22", "23", "24"):
        terminate_pin(ctx, ax, c_epd[pn][0], c_epd[pn][1], ep[pn][2], 5, side="RIGHT", stub=0.08, fs=4.0)
    draw_nc(ax, c_epd["19"][0], c_epd["19"][1])
    for pn in ("17", "SH1", "SH2"):
        draw_gnd(ax, c_epd[pn][0], c_epd[pn][1], stub=0.08, direction="RIGHT")

    # EPD Reservoir Cap Bank at bottom of Zone A
    for i, (cref, rname) in enumerate([
        ("C_EPD_VCI", "VDD_3V3_PERIPH"), ("C_EPD_VDD1V8", "EPD_VDD_1V8_INT"),
        ("C_EPD_VSH1", "EPD_VSH1"), ("C_EPD_VSH2", "EPD_VSH2"),
        ("C_EPD_VSL", "EPD_VSL"), ("C_EPD_VCOM", "EPD_VCOM"),
    ]):
        cx = 1.05 + i * 0.96
        cp1, cp2 = draw_capacitor(ctx, ax, cx, 1.25, cref, orient="V", length=0.28, label_pos="RIGHT", fs=3.9)
        draw_pwr(ax, cp1[0], cp1[1], rname, stub=0.10, direction="UP", fs=3.9)
        draw_gnd(ax, cp2[0], cp2[1], stub=0.06)

    # ZONE B (Top-Center): +/-20V EPD Boost & Charge Pump
    draw_zone(ax, 7.00, 6.20, 4.35, 3.82, "EPD +/-20V BOOST & CHARGE PUMP", accent=C_WIRE_PWR)
    vin_x, sw_y = 7.45, 8.75
    draw_pwr(ax, vin_x, sw_y, "VDD_3V3_PERIPH", stub=0.14, direction="UP", fs=4.3)
    cv1, cv2 = draw_capacitor(ctx, ax, vin_x, sw_y - 0.42, "C_EPD_VIN", orient="V", length=0.30, label_pos="LEFT", fs=3.9)
    draw_junc(ax, vin_x, sw_y, C_WIRE_PWR)
    draw_wire(ax, [(vin_x, sw_y), cv1], color=C_WIRE_PWR, lw=0.8)
    draw_gnd(ax, cv2[0], cv2[1], stub=0.06)
    le1, le2 = draw_inductor(ctx, ax, 8.08, sw_y, "L_EPD", orient="H", length=0.44, fs=4.3)
    draw_wire(ax, [(vin_x, sw_y), le1], color=C_WIRE_PWR, lw=1.0)
    sw_x = 8.60
    draw_wire(ax, [le2, (sw_x, sw_y)], color=C_WIRE_PWR, lw=1.0)
    draw_junc(ax, sw_x, sw_y, C_WIRE_PWR)
    qepd = draw_mosfet(ctx, ax, sw_x - 0.05, 7.75, "Q_EPD", kind="NMOS", orient="V", fs=4.2)
    draw_wire(ax, [(sw_x, sw_y), qepd["D"]], color=C_WIRE_PWR, lw=0.95)
    gx, gy = qepd["G"]
    draw_wire(ax, [(gx, gy), (gx - 0.30, gy)], color=C_WIRE_SIG, lw=0.8)
    draw_pull_res(ctx, ax, gx - 0.30, gy, "R_GDR", "GND", direction="DOWN", fs=3.9)
    draw_flag(ax, gx - 0.30, gy, "EPD_GDR", dest_sheets=[], side="LEFT", stub=0.06, fs=4.0)
    sx, sy = qepd["S"]
    re1, re2 = draw_resistor(ctx, ax, sx, sy - 0.34, "R_ESE_SSD", orient="V", length=0.30, label_pos="LEFT", fs=4.0)
    draw_wire(ax, [(sx, sy), re1], color=C_WIRE_PWR, lw=0.85)
    draw_junc(ax, sx, sy - 0.06, C_WIRE_SIG)
    draw_flag(ax, sx, sy - 0.06, "EPD_RESE", dest_sheets=[], side="RIGHT", stub=0.14, fs=4.0)
    draw_gnd(ax, re2[0], re2[1], stub=0.05)

    # VGH branch
    d3a, d3k = draw_diode(ctx, ax, 9.32, sw_y, "D_EPD3", orient="R", kind="schottky", length=0.40, fs=4.1)
    draw_wire(ax, [(sw_x, sw_y), d3a], color=C_WIRE_PWR, lw=0.95)
    vgh_x = 10.10
    draw_wire(ax, [d3k, (vgh_x + 0.35, sw_y)], color=C_WIRE_PWR, lw=1.0)
    draw_pwr(ax, vgh_x + 0.35, sw_y, "EPD_VGH", stub=0.12, direction="RIGHT", fs=4.4)
    cgh1, cgh2 = draw_capacitor(ctx, ax, vgh_x, sw_y - 0.40, "C_EPD_VGH", orient="V", length=0.30, label_pos="RIGHT", fs=4.0)
    draw_junc(ax, vgh_x, sw_y, C_WIRE_PWR)
    draw_wire(ax, [(vgh_x, sw_y), cgh1], color=C_WIRE_PWR, lw=0.8)
    draw_gnd(ax, cgh2[0], cgh2[1], stub=0.05)

    # VGL branch
    cf_y = 7.40
    cf1, cf2 = draw_capacitor(ctx, ax, 9.42, cf_y, "C_EPD_CFLY", orient="H", length=0.40, fs=4.0)
    draw_wire(ax, [(sw_x, sw_y), (sw_x + 0.25, sw_y), (sw_x + 0.25, cf_y), cf1], color=C_WIRE_PWR, lw=0.9)
    cp_x = 9.90
    draw_wire(ax, [cf2, (cp_x, cf_y)], color=C_WIRE_PWR, lw=0.9)
    draw_junc(ax, cp_x, cf_y, C_WIRE_PWR)
    d2a, d2k = draw_diode(ctx, ax, cp_x, cf_y + 0.40, "D_EPD2", orient="U", kind="schottky", length=0.34, label_pos="LEFT", fs=3.9)
    draw_wire(ax, [(cp_x, cf_y), d2a], color=C_WIRE_PWR, lw=0.8)
    draw_gnd(ax, d2k[0], d2k[1], stub=0.05, direction="RIGHT")
    d1a, d1k = draw_diode(ctx, ax, cp_x + 0.42, cf_y, "D_EPD1", orient="L", kind="schottky", length=0.38, fs=4.0)
    draw_wire(ax, [(cp_x, cf_y), d1k], color=C_WIRE_PWR, lw=0.9)
    vgl_x = d1a[0] + 0.20
    draw_wire(ax, [d1a, (vgl_x + 0.14, cf_y)], color=C_WIRE_PWR, lw=0.95)
    draw_pwr(ax, vgl_x + 0.14, cf_y, "EPD_VGL", stub=0.08, direction="RIGHT", fs=4.3)
    cgl1, cgl2 = draw_capacitor(ctx, ax, vgl_x, cf_y - 0.42, "C_EPD_VGL", orient="V", length=0.30, label_pos="RIGHT", fs=3.9)
    draw_junc(ax, vgl_x, cf_y, C_WIRE_PWR)
    draw_wire(ax, [(vgl_x, cf_y), cgl1], color=C_WIRE_PWR, lw=0.8)
    draw_gnd(ax, cgl2[0], cgl2[1], stub=0.05)

    # ZONE C (Bottom-Center): U_FL_MUX (Dual-Master Frontlight PWM Mux) + Q_FL_PWR High-Side Gate
    draw_zone(ax, 7.00, 0.62, 4.35, 5.40, "FRONTLIGHT PWM MUX (U_FL_MUX) & HIGH-SIDE GATE", accent="#B45309")

    # Q_FL_PWR + R_FL_PWR_PU + R_FL_EN_PD at top of Zone C
    qflp = draw_mosfet(ctx, ax, 8.95, 5.15, "Q_FL_PWR", kind="PMOS", orient="H_PMOS", fs=4.4)
    draw_pwr(ax, qflp["S"][0], qflp["S"][1], "VSYS", stub=0.18, direction="LEFT", fs=4.6)
    draw_pwr(ax, qflp["D"][0], qflp["D"][1], "VSYS_FL", stub=0.18, direction="RIGHT", fs=4.6)
    gx, gy = qflp["G"]
    draw_junc(ax, gx, gy, C_WIRE_SIG)
    rpu1, rpu2 = draw_resistor(ctx, ax, gx - 0.48, gy, "R_FL_PWR_PU", orient="H", length=0.38, label_pos="TOP", fs=4.0)
    draw_wire(ax, [(gx, gy), rpu2], color=C_WIRE_SIG, lw=0.8)
    draw_pwr(ax, rpu1[0], rpu1[1], "VSYS", stub=0.12, direction="LEFT", fs=4.3)
    draw_flag(ax, gx, gy - 0.25, "FL_PWR_GATE_N", dest_sheets=ctx.dest_sheets("FL_PWR_GATE_N", 5), side="RIGHT", stub=0.10, fs=4.1)
    draw_wire(ax, [(gx, gy), (gx, gy - 0.25)], color=C_WIRE_SIG, lw=0.85)
    # R_FL_EN_PD (on FL_BOOST_EN)
    rfe1, rfe2 = draw_resistor(ctx, ax, 10.72, 4.45, "R_FL_EN_PD", orient="V", length=0.28, label_pos="LEFT", fs=3.9)
    draw_net_label(ax, rfe1[0], rfe1[1] + 0.03, "FL_BOOST_EN", color=C_WIRE_SIG, va="bottom", fs=3.9)
    draw_gnd(ax, rfe2[0], rfe2[1], stub=0.05)

    # U_FL_MUX (TS3A5018RSVR) + C_FL_MUX + R_FLMUX_PD
    uflm = ctx.comp("U_FL_MUX")
    fmp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uflm["pins"]}
    c_flm = draw_ic(
        ctx, ax, 8.55, 1.05, 1.35, 3.05, "U_FL_MUX", "TS3A5018", "TT / C5 PWM",
        left_pins=[fmp["1"], fmp["16"], fmp["4"], fmp["3"], fmp["15"], fmp["13"], fmp["14"], fmp["6"]],
        right_pins=[fmp["2"], fmp["5"], fmp["7"], fmp["8"], fmp["9"], fmp["10"], fmp["11"], fmp["12"]],
        pin_fs=4.1, num_fs=3.9,
    )
    for pn in ("1", "16", "4", "3"):
        terminate_pin(ctx, ax, c_flm[pn][0], c_flm[pn][1], fmp[pn][2], 5, side="LEFT", stub=0.06, fs=3.8)
    # Pin 15 IN = FL_MUX_SEL + R_FLMUX_PD (shifted well left clear of EN#!)
    p15 = c_flm["15"]
    draw_wire(ax, [p15, (p15[0] - 0.50, p15[1])], color=C_WIRE_SIG, lw=0.8)
    draw_junc(ax, p15[0] - 0.50, p15[1], C_WIRE_SIG)
    rfm1, rfm2 = draw_resistor(ctx, ax, p15[0] - 0.50, p15[1] - 0.30, "R_FLMUX_PD", orient="V", length=0.26, label_pos="LEFT", fs=3.6)
    draw_wire(ax, [(p15[0] - 0.50, p15[1]), rfm1], color=C_WIRE_SIG, lw=0.75)
    draw_gnd(ax, rfm2[0], rfm2[1], stub=0.05)
    draw_flag(ax, p15[0] - 0.50, p15[1], "FL_MUX_SEL", dest_sheets=ctx.dest_sheets("FL_MUX_SEL", 5), side="LEFT", stub=0.05, fs=3.7)
    draw_gnd(ax, c_flm["13"][0], c_flm["13"][1], stub=0.08, direction="LEFT")
    draw_pwr(ax, c_flm["14"][0], c_flm["14"][1], "VDD_3V3", stub=0.10, direction="LEFT", fs=4.0)
    draw_gnd(ax, c_flm["6"][0], c_flm["6"][1], stub=0.08, direction="LEFT")
    # C_FL_MUX
    cfm1, cfm2 = draw_capacitor(ctx, ax, 7.55, 1.25, "C_FL_MUX", orient="V", length=0.26, label_pos="RIGHT", fs=3.8)
    draw_pwr(ax, cfm1[0], cfm1[1], "VDD_3V3", stub=0.08, direction="UP", fs=3.9)
    draw_gnd(ax, cfm2[0], cfm2[1], stub=0.05)
    for pn in ("2", "5"):
        terminate_pin(ctx, ax, c_flm[pn][0], c_flm[pn][1], fmp[pn][2], 5, side="RIGHT", stub=0.08, fs=3.9)
    for pn in ("7", "8", "9", "10", "11", "12"):
        draw_nc(ax, c_flm[pn][0], c_flm[pn][1])

    # ZONE D (Right): Dual TPS61165DRVR (Cool & Warm) -> J_FL
    draw_zone(ax, 11.52, 1.85, 4.86, 8.18, "DUAL FRONTLIGHT BOOST (2x TPS61165) -> J_FL", accent="#B45309")
    an_c, fb_c = draw_tps61165_channel(
        ctx, ax, 12.65, 7.95, "U_FL_COOL", "L_FL_COOL", "D_FL_COOL",
        "C_FL_IN_C", "C_FL_OUT_C", "C_FL_COMP_C", "R_FL_SET_C", "R_FLC_PD", 5, "COOL WHITE",
    )
    an_w, fb_w = draw_tps61165_channel(
        ctx, ax, 12.65, 5.15, "U_FL_WARM", "L_FL_WARM", "D_FL_WARM",
        "C_FL_IN_W", "C_FL_OUT_W", "C_FL_COMP_W", "R_FL_SET_W", "R_FLW_PD", 5, "WARM AMBER",
    )
    jfl = ctx.comp("J_FL")
    flp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jfl["pins"]}
    c_jfl = draw_ic(
        ctx, ax, 13.75, 2.20, 1.42, 1.95, "J_FL", "FH34SRJ-6S", "6p 0.5mm FPC",
        left_pins=[flp["1"], flp["2"], flp["3"], flp["4"]],
        right_pins=[flp["5"], flp["6"], flp["SH1"], flp["SH2"]],
        fill=C_CONN_FILL, pin_fs=4.7, num_fs=4.4,
    )
    draw_flag(ax, an_c[0], an_c[1], "FL_COOL_A", dest_sheets=ctx.dest_sheets("FL_COOL_A", 5), side="RIGHT", stub=0.06, fs=4.2)
    draw_flag(ax, fb_c[0], fb_c[1], "FL_COOL_FB", dest_sheets=[], side="RIGHT", stub=0.06, fs=4.2)
    draw_flag(ax, an_w[0], an_w[1], "FL_WARM_A", dest_sheets=ctx.dest_sheets("FL_WARM_A", 5), side="RIGHT", stub=0.06, fs=4.2)
    draw_flag(ax, fb_w[0], fb_w[1], "FL_WARM_FB", dest_sheets=[], side="RIGHT", stub=0.06, fs=4.2)
    for pn in ("1", "2", "3", "4"):
        terminate_pin(ctx, ax, c_jfl[pn][0], c_jfl[pn][1], flp[pn][2], 5, side="LEFT", stub=0.10, force_flag=True, fs=4.3)
    draw_nc(ax, c_jfl["5"][0], c_jfl["5"][1])
    for pn in ("6", "SH1", "SH2"):
        draw_gnd(ax, c_jfl[pn][0], c_jfl[pn][1], stub=0.10, direction="RIGHT")

    pdf.savefig(fig)
    plt.close(fig)


def render_tt27a_sheet6(ctx, pdf):
    fig, ax = new_sheet(ctx, 6, TT27A_SHEET_TITLES[5])

    # ZONE A (Top-Left): Capacitive Touch (GT911) + Q_I2C_TCH + U_ESD_TOUCH
    draw_zone(ax, 0.62, 5.20, 7.60, 4.82, "CAPACITIVE TOUCH (GT911) + Q_I2C_TCH 0V ISOLATOR", accent=C_NAVY)
    draw_dual_fet(ctx, ax, 1.55, 8.20, "Q_I2C_TCH", 6, w=1.22, h=0.92)
    for i, (rref, rail, netn, d) in enumerate([
        ("R_TCH_SCL_PU", "VDD_3V3_TOUCH", "TOUCH_SCL", "UP"),
        ("R_TCH_SDA_PU", "VDD_3V3_TOUCH", "TOUCH_SDA", "UP"),
        ("R_TOUCH_RPD", "GND", "TOUCH_RST_N", "DOWN"),
        ("R_TOUCH_IPD", "GND", "TOUCH_INT", "DOWN"),
    ]):
        rx = 1.20 + i * 1.15
        p1, p2 = draw_resistor(ctx, ax, rx, 6.35, rref, orient="V", length=0.34, label_pos="RIGHT", fs=4.2)
        if d == "UP":
            draw_pwr(ax, p1[0], p1[1], rail, stub=0.10, direction="UP", fs=4.3)
            draw_net_label(ax, p2[0], p2[1] - 0.04, netn, color=C_WIRE_SIG, va="top", fs=4.2)
        else:
            draw_net_label(ax, p1[0], p1[1] + 0.04, netn, color=C_WIRE_SIG, va="bottom", fs=4.2)
            draw_gnd(ax, p2[0], p2[1], stub=0.07)

    uesdt = ctx.comp("U_ESD_TOUCH")
    etp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uesdt["pins"]}
    c_esdt = draw_ic(
        ctx, ax, 4.70, 7.65, 1.08, 1.85, "U_ESD_TOUCH", "TPD4E05U06", "4-Ch ESD",
        left_pins=[etp["1"], etp["2"], etp["3"], etp["4"], etp["5"]],
        right_pins=[etp["10"], etp["9"], etp["8"], etp["7"], etp["6"]],
        pin_fs=4.2, num_fs=4.0,
    )
    for pn in ("1", "2", "4", "5"):
        terminate_pin(ctx, ax, c_esdt[pn][0], c_esdt[pn][1], etp[pn][2], 6, side="LEFT", stub=0.06, fs=4.0)
    draw_gnd(ax, c_esdt["3"][0], c_esdt["3"][1], stub=0.08, direction="LEFT")
    draw_gnd(ax, c_esdt["8"][0], c_esdt["8"][1], stub=0.08, direction="RIGHT")

    jtch = ctx.comp("J_TOUCH")
    tp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jtch["pins"]}
    c_jt = draw_ic(
        ctx, ax, 6.50, 6.65, 1.25, 2.55, "J_TOUCH", "FH34SRJ-6S", "GT911 Touch",
        left_pins=[tp["6"], tp["2"], tp["3"], tp["4"], tp["5"], tp["1"]],
        right_pins=[tp["SH1"], tp["SH2"]],
        fill=C_CONN_FILL, pin_fs=4.6, num_fs=4.3,
    )
    for esd_pn, j_pn in (("10", "2"), ("9", "3"), ("7", "4"), ("6", "5")):
        pa, pb = c_esdt[esd_pn], c_jt[j_pn]
        mx = (pa[0] + pb[0]) / 2
        draw_wire(ax, [pa, (mx, pa[1]), (mx, pb[1]), pb], color=C_WIRE_SIG, lw=0.85)
    draw_pwr(ax, c_jt["6"][0], c_jt["6"][1], "VDD_3V3_TOUCH", stub=0.14, direction="UP", fs=4.4)
    ct1, ct2 = draw_capacitor(ctx, ax, 6.00, 6.00, "C_TOUCH_1", orient="V", length=0.30, label_pos="RIGHT", fs=4.1)
    draw_pwr(ax, ct1[0], ct1[1], "VDD_3V3_TOUCH", stub=0.09, direction="UP", fs=4.2)
    draw_gnd(ax, ct2[0], ct2[1], stub=0.06)
    draw_gnd(ax, c_jt["1"][0], c_jt["1"][1], stub=0.10, direction="LEFT")
    draw_gnd(ax, c_jt["SH1"][0], c_jt["SH1"][1], stub=0.10, direction="RIGHT")
    draw_gnd(ax, c_jt["SH2"][0], c_jt["SH2"][1], stub=0.10, direction="RIGHT")

    # ZONE B (Bottom-Left): USB-C Pogo Interface (J_POGO_FPC + U_ESD_USB + R_USB_DN/DP + R_CC1/R_CC2)
    draw_zone(ax, 0.62, 0.62, 7.60, 4.38, "USB-C POGO FPC (J_POGO_FPC), USBLC6-2P6 ESD & 22R SERIES -> C5", accent="#1D4ED8")
    jpogo = ctx.comp("J_POGO_FPC")
    pp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jpogo["pins"]}
    c_jp = draw_ic(
        ctx, ax, 1.15, 1.35, 1.40, 3.05, "J_POGO_FPC", "FH34SRJ-8S", "8p Pogo FPC",
        right_pins=[pp["1"], pp["2"], pp["4"], pp["3"], pp["7"], pp["8"], pp["5"], pp["6"], pp["SH1"], pp["SH2"]],
        fill=C_CONN_FILL, pin_fs=4.7, num_fs=4.4,
    )
    v1, v2 = c_jp["1"], c_jp["2"]
    draw_wire(ax, [v1, (v1[0] + 0.25, v1[1]), (v1[0] + 0.25, v2[1]), v2], color=C_WIRE_PWR, lw=1.05)
    draw_junc(ax, v1[0] + 0.25, v1[1], C_WIRE_PWR)
    draw_flag(ax, v1[0] + 0.25, v1[1], "VBUS_RAW", dest_sheets=ctx.dest_sheets("VBUS_RAW", 6), side="RIGHT", stub=0.16, fs=4.6)
    for pn in ("5", "6", "SH1", "SH2"):
        draw_gnd(ax, c_jp[pn][0], c_jp[pn][1], stub=0.10, direction="RIGHT")
    for pn, rref, xoff in (("7", "R_CC1", 0.55), ("8", "R_CC2", 1.35)):
        cp = c_jp[pn]
        draw_wire(ax, [cp, (cp[0] + xoff, cp[1])], color=C_WIRE_SIG, lw=0.85)
        r1, r2 = draw_resistor(ctx, ax, cp[0] + xoff, cp[1] - 0.34, rref, orient="V", length=0.32, label_pos="RIGHT", fs=4.2)
        draw_wire(ax, [(cp[0] + xoff, cp[1]), r1], color=C_WIRE_SIG, lw=0.85)
        draw_gnd(ax, r2[0], r2[1], stub=0.06)

    uesdu = ctx.comp("U_ESD_USB")
    eup = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uesdu["pins"]}
    c_eu = draw_ic(
        ctx, ax, 4.45, 2.55, 1.25, 1.55, "U_ESD_USB", "USBLC6-2P6", "USB 2.0 ESD",
        left_pins=[eup["1"], eup["3"], eup["2"]],
        right_pins=[eup["6"], eup["4"], eup["5"]],
        pin_fs=4.6, num_fs=4.3,
    )
    draw_wire(ax, [c_jp["4"], (c_jp["4"][0] + 0.65, c_jp["4"][1]), (c_jp["4"][0] + 0.65, c_eu["1"][1]), c_eu["1"]], color=C_WIRE_BUS, lw=0.95)
    draw_wire(ax, [c_jp["3"], (c_jp["3"][0] + 0.45, c_jp["3"][1]), (c_jp["3"][0] + 0.45, c_eu["3"][1]), c_eu["3"]], color=C_WIRE_BUS, lw=0.95)
    draw_gnd(ax, c_eu["2"][0], c_eu["2"][1], stub=0.10, direction="LEFT")
    # 22R series R_USB_DP & R_USB_DN -> C5_USB_DP / C5_USB_DN!
    rdp1, rdp2 = draw_resistor(ctx, ax, c_eu["6"][0] + 0.44, c_eu["6"][1], "R_USB_DP", orient="H", length=0.38, label_pos="TOP_ONLY", fs=4.1)
    draw_wire(ax, [c_eu["6"], rdp1], color=C_WIRE_BUS, lw=0.95)
    draw_flag(ax, rdp2[0], rdp2[1], "C5_USB_DP", dest_sheets=ctx.dest_sheets("C5_USB_DP", 6), side="RIGHT", stub=0.08, fs=4.4)
    rdn1, rdn2 = draw_resistor(ctx, ax, c_eu["4"][0] + 0.44, c_eu["4"][1], "R_USB_DN", orient="H", length=0.38, label_pos="BOT_ONLY", fs=4.1)
    draw_wire(ax, [c_eu["4"], rdn1], color=C_WIRE_BUS, lw=0.95)
    draw_flag(ax, rdn2[0], rdn2[1], "C5_USB_DN", dest_sheets=ctx.dest_sheets("C5_USB_DN", 6), side="RIGHT", stub=0.08, fs=4.4)
    draw_pwr(ax, c_eu["5"][0], c_eu["5"][1], "VBUS_5V", stub=0.14, direction="RIGHT", fs=4.5)

    # ZONE C (Right): Dual-Master microSD Bus Mux (U_SD_MUX) + U_ESD_SD + J_SD (DM3NW-SF-PEJ)
    draw_zone(ax, 8.42, 1.85, 7.96, 8.18, "DUAL-MASTER microSD MUX (U_SD_MUX), TPD4E05U06 ESD & J_SD", accent="#15803D")

    # U_SD_MUX (TS3A5018RSVR) on left of Zone C
    usdm = ctx.comp("U_SD_MUX")
    smp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in usdm["pins"]}
    c_sdm = draw_ic(
        ctx, ax, 9.75, 5.10, 1.30, 4.30, "U_SD_MUX", "TS3A5018", "TT / C5 SD Mux",
        left_pins=[smp["1"], smp["16"], smp["4"], smp["3"], smp["8"], smp["9"], smp["11"], smp["12"], smp["15"], smp["13"], smp["14"], smp["6"]],
        right_pins=[smp["2"], smp["5"], smp["7"], smp["10"]],
        pin_fs=4.0, num_fs=3.8,
    )
    for pn in ("1", "16", "4", "3", "8", "9", "11", "12"):
        terminate_pin(ctx, ax, c_sdm[pn][0], c_sdm[pn][1], smp[pn][2], 6, side="LEFT", stub=0.06, fs=3.8)
    # Pin 15 IN & Pin 13 EN# flags cleanly terminated; R_SDMUX_PD & R_SDMUX_EN_PU placed neatly in pull-up strip below!
    terminate_pin(ctx, ax, c_sdm["15"][0], c_sdm["15"][1], smp["15"][2], 6, side="LEFT", stub=0.06, fs=3.8)
    terminate_pin(ctx, ax, c_sdm["13"][0], c_sdm["13"][1], smp["13"][2], 6, side="LEFT", stub=0.06, fs=3.8)
    draw_pwr(ax, c_sdm["14"][0], c_sdm["14"][1], "VDD_3V3", stub=0.10, direction="LEFT", fs=4.0)
    draw_gnd(ax, c_sdm["6"][0], c_sdm["6"][1], stub=0.08, direction="LEFT")
    # Place R_SDMUX_PD & R_SDMUX_EN_PU cleanly side-by-side below U_SD_MUX!
    rp1, rp2 = draw_resistor(ctx, ax, 9.25, 4.35, "R_SDMUX_PD", orient="V", length=0.28, label_pos="RIGHT", fs=3.9)
    draw_net_label(ax, rp1[0], rp1[1] + 0.03, "SD_BUS_SEL_C5", color=C_WIRE_SIG, va="bottom", fs=3.8)
    draw_gnd(ax, rp2[0], rp2[1], stub=0.05)
    re1, re2 = draw_resistor(ctx, ax, 10.65, 4.35, "R_SDMUX_EN_PU", orient="V", length=0.28, label_pos="RIGHT", fs=3.9)
    draw_pwr(ax, re1[0], re1[1], "VDD_3V3", stub=0.08, direction="UP", fs=4.0)
    draw_net_label(ax, re2[0], re2[1] - 0.03, "SD_MUX_EN_N", color=C_WIRE_SIG, va="top", fs=3.8)

    # U_ESD_SD in center of Zone C
    uesds = ctx.comp("U_ESD_SD")
    esp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uesds["pins"]}
    c_esds = draw_ic(
        ctx, ax, 11.95, 6.20, 1.15, 2.35, "U_ESD_SD", "TPD4E05U06", "SPI ESD",
        left_pins=[esp["1"], esp["2"], esp["4"], esp["5"], esp["3"]],
        right_pins=[esp["10"], esp["9"], esp["7"], esp["6"], esp["8"]],
        pin_fs=4.2, num_fs=4.0,
    )
    # Route U_SD_MUX COM1..4 directly into U_ESD_SD!
    for mpn, epn in (("2", "1"), ("5", "2"), ("7", "4"), ("10", "5")):
        pa, pb = c_sdm[mpn], c_esds[epn]
        mx = (pa[0] + pb[0]) / 2
        draw_wire(ax, [pa, (mx, pa[1]), (mx, pb[1]), pb], color=C_WIRE_SIG, lw=0.88)
    draw_gnd(ax, c_esds["3"][0], c_esds["3"][1], stub=0.07, direction="LEFT")
    draw_gnd(ax, c_esds["8"][0], c_esds["8"][1], stub=0.07, direction="RIGHT")

    # J_SD on right of Zone C
    jsd = ctx.comp("J_SD")
    sdp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jsd["pins"]}
    c_jsd = draw_ic(
        ctx, ax, 14.15, 5.20, 1.48, 4.10, "J_SD", "DM3NW-SF-PEJ", "microSD",
        left_pins=[sdp["4"], sdp["5"], sdp["3"], sdp["7"], sdp["2"], sdp["8"], sdp["1"], sdp["9"], sdp["6"], sdp["10"]],
        right_pins=[sdp["SH1"], sdp["SH2"], sdp["SH3"], sdp["SH4"]],
        fill=C_CONN_FILL, pin_fs=4.5, num_fs=4.2,
    )
    for epn, jpn in (("10", "5"), ("9", "3"), ("7", "7"), ("6", "2")):
        pa, pb = c_esds[epn], c_jsd[jpn]
        mx = (pa[0] + pb[0]) / 2 + (0.08 if epn in ("10", "9") else -0.08)
        draw_wire(ax, [pa, (mx, pa[1]), (mx, pb[1]), pb], color=C_WIRE_SIG, lw=0.88)
    draw_pwr(ax, c_jsd["4"][0], c_jsd["4"][1], "VDD_3V3_SD", stub=0.16, direction="LEFT", fs=4.4)
    for pn in ("8", "1", "9"):
        terminate_pin(ctx, ax, c_jsd[pn][0], c_jsd[pn][1], sdp[pn][2], 6, side="LEFT", stub=0.10, fs=4.2)
    for pn in ("6", "10"):
        draw_gnd(ax, c_jsd[pn][0], c_jsd[pn][1], stub=0.08, direction="LEFT")
    for pn in ("SH1", "SH2", "SH3", "SH4"):
        draw_gnd(ax, c_jsd[pn][0], c_jsd[pn][1], stub=0.08, direction="RIGHT")

    # Pull-ups (5x 47k on VDD_3V3_SD) & Decoupling (C_SD_1, C_SD_2, C_SD_MUX) along bottom of Zone C
    for i, (rref, netn) in enumerate([
        ("R_SD_CS_PU", "SD_CS_N"), ("R_SD_MOSI_P", "SD_MOSI"), ("R_SD_MISO_P", "SD_MISO"),
        ("R_SD_DAT1_PU", "SD_DAT1"), ("R_SD_DAT2_PU", "SD_DAT2"),
    ]):
        rx = 8.90 + i * 0.88
        p1, p2 = draw_resistor(ctx, ax, rx, 3.10, rref, orient="V", length=0.32, label_pos="RIGHT", fs=4.0)
        draw_pwr(ax, p1[0], p1[1], "VDD_3V3_SD", stub=0.09, direction="UP", fs=4.1)
        draw_net_label(ax, p2[0], p2[1] - 0.04, netn, color=C_WIRE_SIG, va="top", fs=4.0)

    draw_decoupling_bank(ctx, ax, 13.55, 3.10, "VDD_3V3_SD", ["C_SD_1", "C_SD_2"], spacing=0.82, title="SD VDD")
    draw_decoupling_bank(ctx, ax, 15.40, 3.10, "VDD_3V3", ["C_SD_MUX"], spacing=0.80, title="Mux")

    draw_note_box(
        ax, 8.58, 1.96, 7.64, 0.58,
        "microSD CARD-DETECT SWITCH POLARITY (J_SD)",
        [
            "• Hirose DM3NW-SF-PEJ Normally-Closed (NC) switch: 1 = card inserted, 0 = empty slot.",
            "• Pin 9 (CD_A -> SD_CD_N -> U_IOEXP P1_3) shorts to GND (Pin 10 CD_B) when empty; opens HIGH via PCAL6416A pull-up on insert.",
        ],
        style="info",
    )

    pdf.savefig(fig)
    plt.close(fig)


def render_tt27a_sheet7(ctx, pdf):
    fig, ax = new_sheet(ctx, 7, TT27A_SHEET_TITLES[6])

    # ZONE A (Left): U_IOEXP (PCAL6416AHF,128 HWQFN-24, 0x20, all 25 pins!)
    draw_zone(ax, 0.62, 0.62, 6.20, 9.40, "U_IOEXP: PCAL6416AHF 16-BIT I/O EXPANDER (I2C 0x20, 25p)", accent=C_NAVY)
    uio = ctx.comp("U_IOEXP")
    ip = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uio["pins"]}
    c_io = draw_ic(
        ctx, ax, 2.45, 2.55, 2.05, 6.95, "U_IOEXP", "PCAL6416AHF,128", "HWQFN-24 (0x20)",
        left_pins=[ip["21"], ip["23"], ip["19"], ip["20"], ip["22"], ip["24"], ip["18"], ip["9"], ip["25"]],
        right_pins=[ip[str(i)] for i in range(1, 9)] + [None] + [ip[str(i)] for i in range(10, 18)],
        pin_fs=4.7, num_fs=4.4,
    )
    for pn in ("21", "23"):
        draw_pwr(ax, c_io[pn][0], c_io[pn][1], "VDD_3V3", stub=0.16, direction="LEFT", fs=4.7)
    for pn in ("19", "20", "22", "24"):
        terminate_pin(ctx, ax, c_io[pn][0], c_io[pn][1], ip[pn][2], 7, side="LEFT", stub=0.14, fs=4.6)
    for pn in ("18", "9", "25"):
        draw_gnd(ax, c_io[pn][0], c_io[pn][1], stub=0.12, direction="LEFT")
    for pn in [str(i) for i in range(1, 9)] + [str(i) for i in range(10, 18)]:
        terminate_pin(ctx, ax, c_io[pn][0], c_io[pn][1], ip[pn][2], 7, side="RIGHT", stub=0.14, fs=4.5)

    # Decoupling & I2C0 400kHz Bus Pull-Ups at bottom of Zone A
    draw_decoupling_bank(ctx, ax, 1.35, 1.30, "VDD_3V3", ["C_IOEXP_DEC", "C_IOEXP_1"], spacing=1.15, title="PCAL6416A VDD Decoupling")
    for i, (rref, netn) in enumerate([("R_I2C_SCL", "I2C0_SCL"), ("R_I2C_SDA", "I2C0_SDA")]):
        rx = 4.35 + i * 1.25
        p1, p2 = draw_resistor(ctx, ax, rx, 1.35, rref, orient="V", length=0.34, label_pos="RIGHT", fs=4.4)
        draw_pwr(ax, p1[0], p1[1], "VDD_3V3", stub=0.12, direction="UP", fs=4.6)
        draw_flag(ax, p2[0], p2[1], netn, dest_sheets=ctx.dest_sheets(netn, 7), side="RIGHT", stub=0.10, fs=4.4)

    # ZONE B (Top-Right): U_RTC (Epson RX8130CE B6, 0x32, 10p) — Highlighting Pin 9 VOUT -> 1.0uF ONLY!
    draw_zone(ax, 7.05, 5.55, 9.33, 4.48, "U_RTC: EPSON RX8130CE B6 REAL-TIME CLOCK (I2C 0x32 · PIN 9 VOUT = 1.0uF ONLY!)", accent="#1D4ED8")
    urtc = ctx.comp("U_RTC")
    rp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in urtc["pins"]}
    c_rtc = draw_ic(
        ctx, ax, 9.20, 6.20, 1.95, 3.20, "U_RTC", "RX8130CE B6", "I2C 0x32 (10p)",
        left_pins=[rp["8"], rp["1"], rp["10"], rp["9"], rp["7"]],
        right_pins=[rp["2"], rp["3"], rp["4"], rp["6"], rp["5"]],
        pin_fs=4.9, num_fs=4.5,
    )
    # VDD, VIO, VBAT -> VDD_3V3 + C_RTC_DEC
    for pn in ("8", "1", "10"):
        draw_pwr(ax, c_rtc[pn][0], c_rtc[pn][1], "VDD_3V3", stub=0.16, direction="LEFT", fs=4.7)
    cd1, cd2 = draw_capacitor(ctx, ax, 7.70, 8.75, "C_RTC_DEC", orient="V", length=0.32, label_pos="RIGHT", fs=4.3)
    draw_pwr(ax, cd1[0], cd1[1], "VDD_3V3", stub=0.10, direction="UP", fs=4.5)
    draw_gnd(ax, cd2[0], cd2[1], stub=0.07)

    # Pin 9 VOUT -> C_RTC_VOUT (1.0uF) ONLY!
    p9 = c_rtc["9"]
    draw_wire(ax, [p9, (p9[0] - 0.65, p9[1])], color=C_WIRE_PWR, lw=1.0)
    cv1, cv2 = draw_capacitor(ctx, ax, p9[0] - 0.65, p9[1] - 0.40, "C_RTC_VOUT", orient="V", length=0.34, label_pos="LEFT", fs=4.4)
    draw_wire(ax, [(p9[0] - 0.65, p9[1]), cv1], color=C_WIRE_PWR, lw=0.95)
    draw_gnd(ax, cv2[0], cv2[1], stub=0.07)
    draw_net_label(ax, p9[0] - 0.35, p9[1] + 0.08, "VOUT (CAP ONLY!)", color=C_DNP, fs=4.3, bold=True)
    draw_gnd(ax, c_rtc["7"][0], c_rtc["7"][1], stub=0.12, direction="LEFT")

    # Right pins: SCL, SDA, FOUT, /IRQ + R_RTC_IRQ (staggered right past FOUT flag!), /RST (NC)
    for pn in ("2", "3", "4"):
        terminate_pin(ctx, ax, c_rtc[pn][0], c_rtc[pn][1], rp[pn][2], 7, side="RIGHT", stub=0.14, fs=4.5)
    p6 = c_rtc["6"]
    draw_wire(ax, [p6, (p6[0] + 0.92, p6[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, p6[0] + 0.92, p6[1], C_WIRE_SIG)
    rrt1, rrt2 = draw_resistor(ctx, ax, p6[0] + 0.92, p6[1] + 0.26, "R_RTC_IRQ", orient="V", length=0.26, label_pos="RIGHT", fs=4.1)
    draw_wire(ax, [(p6[0] + 0.92, p6[1]), rrt2], color=C_WIRE_SIG, lw=0.8)
    draw_pwr(ax, rrt1[0], rrt1[1], "VDD_3V3", stub=0.08, direction="UP", fs=4.2)
    draw_flag(ax, p6[0] + 0.14, p6[1], "RTC_IRQ_N", dest_sheets=ctx.dest_sheets("RTC_IRQ_N", 7), side="RIGHT", stub=0.04, fs=4.4)
    draw_nc(ax, c_rtc["5"][0], c_rtc["5"][1])

    draw_note_box(
        ax, 13.05, 6.20, 3.15, 3.20,
        "RX8130CE B6 CRITICAL ERRATA CHECK",
        [
            "• Pin 9 (VOUT) is the internal",
            "  auto-switchover output — MUST",
            "  connect ONLY to C_RTC_VOUT",
            "  (1.0 uF to GND), NEVER to VDD!",
            "• Pin 4 (FOUT) feeds 32.768 kHz",
            "  to U_FOUT_BUF (SH 4) for C5",
            "  Wi-Fi 6 iTWT sleep timing.",
            "• Timekeeping Iq = 1.5 uA typ.",
        ],
        style="warn",
    )

    # ZONE C (Bottom-Right above Title Block): U_GAUGE (CW2017BAAD, I2C 0x63)
    draw_zone(ax, 7.05, 1.85, 9.33, 3.50, "U_GAUGE: CW2017BAAD FUEL GAUGE (I2C 0x63 · 0.6 uA SLEEP)", accent="#15803D")
    ug = ctx.comp("U_GAUGE")
    ugp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in ug["pins"]}
    c_ug = draw_ic(
        ctx, ax, 10.25, 2.25, 1.75, 2.55, "U_GAUGE", "CW2017BAAD", "I2C 0x63 (9p)",
        left_pins=[ugp["3"], ugp["2"], ugp["6"], ugp["4"], ugp["1"]],
        right_pins=[ugp["7"], ugp["8"], ugp["5"], ugp["9"]],
        pin_fs=4.9, num_fs=4.5,
    )
    for pn, rref, cref, joff in (("3", "R_CW_VDD", "C_CW_VDD", 0.45), ("2", "R_CW_CELL", "C_CW_CELL", 0.72)):
        px, py = c_ug[pn]
        jx = px - joff
        draw_wire(ax, [(px, py), (jx, py)], color=C_WIRE_PWR, lw=0.9)
        draw_junc(ax, jx, py, C_WIRE_PWR)
        cc1, cc2 = draw_capacitor(ctx, ax, jx, py - 0.25, cref, orient="V", length=0.22, label_pos="RIGHT", fs=4.0)
        draw_wire(ax, [(jx, py), cc1], color=C_WIRE_PWR, lw=0.8)
        draw_gnd(ax, cc2[0], cc2[1], stub=0.05)
        rr1, rr2 = draw_resistor(ctx, ax, jx - 0.48, py, rref, orient="H", length=0.40, label_pos="TOP", fs=4.1)
        draw_wire(ax, [rr2, (jx, py)], color=C_WIRE_PWR, lw=0.9)
        draw_pwr(ax, rr1[0], rr1[1], "VBAT_1S", stub=0.14, direction="LEFT", fs=4.5)

    ts_p = c_ug["6"]
    rts1, rts2 = draw_resistor(ctx, ax, ts_p[0] - 0.42, ts_p[1], "R_CW_TS", orient="H", length=0.38, label_pos="TOP", fs=4.1)
    draw_wire(ax, [ts_p, rts2], color=C_WIRE_SIG, lw=0.85)
    draw_gnd(ax, rts1[0], rts1[1], stub=0.10, direction="LEFT")
    draw_gnd(ax, c_ug["4"][0], c_ug["4"][1], stub=0.10, direction="LEFT")
    draw_nc(ax, c_ug["1"][0], c_ug["1"][1])
    draw_gnd(ax, c_ug["9"][0], c_ug["9"][1], stub=0.12, direction="RIGHT")

    for pn in ("7", "8"):
        terminate_pin(ctx, ax, c_ug[pn][0], c_ug[pn][1], ugp[pn][2], 7, side="RIGHT", stub=0.14, fs=4.5)
    p5g = c_ug["5"]
    draw_wire(ax, [p5g, (p5g[0] + 1.25, p5g[1])], color=C_WIRE_SIG, lw=0.85)
    draw_junc(ax, p5g[0] + 1.25, p5g[1], C_WIRE_SIG)
    rcw1, rcw2 = draw_resistor(ctx, ax, p5g[0] + 1.25, p5g[1] + 0.28, "R_CW_ALRT", orient="V", length=0.26, label_pos="RIGHT", fs=4.1)
    draw_wire(ax, [(p5g[0] + 1.25, p5g[1]), rcw2], color=C_WIRE_SIG, lw=0.8)
    draw_pwr(ax, rcw1[0], rcw1[1], "VDD_3V3", stub=0.08, direction="UP", fs=4.2)
    draw_flag(ax, p5g[0] + 0.14, p5g[1], "CW_ALRT_N", dest_sheets=ctx.dest_sheets("CW_ALRT_N", 7), side="RIGHT", stub=0.04, fs=4.4)

    pdf.savefig(fig)
    plt.close(fig)


def render_tt27a_sheet8(ctx, pdf):
    fig, ax = new_sheet(ctx, 8, TT27A_SHEET_TITLES[7])

    # ZONE A (Left): 5x Tactile Buttons + Schottky Wake/Reset OR-ing + ESD
    draw_zone(ax, 0.62, 4.15, 7.60, 5.88, "USER BUTTONS (5x EVQP7A01P), SCHOTTKY WAKE/RST OR-ING & ESD", accent=C_NAVY)

    btns = [
        ("SW_PWR", "BTN_PWR_N", None),
        ("SW_UP_LEFT", "BTN_UP_N", None),
        ("SW_DN_RIGHT", "BTN_DN_N", None),
        ("SW_RST", "SW_RST_N", "R_SW_RST_P"),
        ("SW_PROG", "SW_PROG_N", "R_SW_PROG_PU"),
    ]
    for i, (sw, netn, rpu) in enumerate(btns):
        by = 9.30 - i * 0.96
        p1, p2 = draw_switch(ctx, ax, 3.00, by, sw, fs=4.7)
        draw_gnd(ax, p2[0], p2[1], stub=0.14, direction="RIGHT")
        jx = 2.15
        draw_wire(ax, [(jx, by), p1], color=C_WIRE_SIG, lw=0.88)
        if rpu:
            draw_pull_res(ctx, ax, jx, by, rpu, "VDD_3V3", direction="UP", fs=4.0)
        draw_flag(ax, jx, by, netn, dest_sheets=ctx.dest_sheets(netn, 8), side="LEFT", stub=0.12, fs=4.4)

    # D_ESD_PROG on SW_PROG_N
    da, dk = draw_diode(ctx, ax, 2.48, 5.10, "D_ESD_PROG", orient="U", kind="tvs", length=0.30, label_pos="RIGHT", fs=3.9)
    draw_junc(ax, 2.48, 5.46, C_WIRE_SIG)
    draw_wire(ax, [(2.48, 5.46), dk], color=C_WIRE_SIG, lw=0.8)
    draw_gnd(ax, da[0], da[1], stub=0.05)

    # U_ESD_BTN (TPD4E05U06DQAR) top-right of Zone A
    uesdb = ctx.comp("U_ESD_BTN")
    ebp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in uesdb["pins"]}
    c_eb = draw_ic(
        ctx, ax, 5.75, 7.45, 1.25, 2.15, "U_ESD_BTN", "TPD4E05U06", "Button ESD",
        left_pins=[ebp["1"], ebp["2"], ebp["3"], ebp["4"], ebp["5"]],
        right_pins=[ebp["10"], ebp["9"], ebp["8"], ebp["7"], ebp["6"]],
        pin_fs=4.3, num_fs=4.0,
    )
    for pn in ("1", "2", "4", "5"):
        terminate_pin(ctx, ax, c_eb[pn][0], c_eb[pn][1], ebp[pn][2], 8, side="LEFT", stub=0.08, fs=4.1)
    draw_gnd(ax, c_eb["3"][0], c_eb["3"][1], stub=0.08, direction="LEFT")
    draw_gnd(ax, c_eb["8"][0], c_eb["8"][1], stub=0.08, direction="RIGHT")
    for pn in ("10", "9", "7", "6"):
        draw_net_label(ax, c_eb[pn][0] + 0.04, c_eb[pn][1], "FT", color=C_MUTED, ha="left", va="center", fs=3.9)

    # Schottky Wired-OR Diodes (D_RST_OR1, D_RST_OR2, D_PROG_CC, D_WAKE_VBUS) + R_TTWAKE_PU in bottom-right of Zone A!
    diode_rows = [
        ("D_RST_OR1", "WIFI_CHIP_PU", "SW_RST_N", 6.75),
        ("D_RST_OR2", "SYS_RST_N", "SW_RST_N", 6.08),
        ("D_PROG_CC", "C5_BOOT_N", "SW_PROG_N", 5.41),
        ("D_WAKE_VBUS", "TT_WAKE_INT_N", "VBUS_DET_N", 4.74),
    ]
    for dref, a_net, k_net, dy in diode_rows:
        da, dk = draw_diode(ctx, ax, 5.85, dy, dref, orient="R", kind="schottky", length=0.40, fs=4.1)
        draw_flag(ax, da[0], da[1], a_net, dest_sheets=ctx.dest_sheets(a_net, 8), side="LEFT", stub=0.08, fs=4.0)
        draw_flag(ax, dk[0], dk[1], k_net, dest_sheets=ctx.dest_sheets(k_net, 8), side="RIGHT", stub=0.08, fs=4.0)
    # R_TTWAKE_PU on TT_WAKE_INT_N
    rtw1, rtw2 = draw_resistor(ctx, ax, 4.15, 4.74, "R_TTWAKE_PU", orient="V", length=0.28, label_pos="LEFT", fs=3.9)
    draw_pwr(ax, rtw1[0], rtw1[1], "VDD_3V3", stub=0.08, direction="UP", fs=4.1)
    draw_net_label(ax, rtw2[0], rtw2[1] - 0.03, "TT_WAKE_INT_N", color=C_WIRE_SIG, va="top", fs=3.8)

    # ZONE B (Top-Right): Dual 6-Pin Debug Headers (J_DBG TT UART & J_C5_JTAG)
    draw_zone(ax, 8.42, 6.20, 7.96, 3.83, "DUAL 6-PIN DEBUG HEADERS (J_DBG TT UART & J_C5_JTAG)", accent=C_NAVY)
    for jref, title, sub, bx in (("J_DBG", "TT_UART_DBG_6P", "6p 1.27mm", 9.85), ("J_C5_JTAG", "C5_JTAG_6P", "6p 1.27mm", 13.75)):
        jc = ctx.comp(jref)
        jp = {str(x["number"]): (str(x["number"]), x["name"], x["net"]) for x in jc["pins"]}
        cc = draw_ic(
            ctx, ax, bx, 6.75, 1.55, 2.65, jref, title, sub,
            left_pins=[jp["1"], jp["2"], jp["3"]],
            right_pins=[jp["4"], jp["5"], jp["6"]],
            fill=C_CONN_FILL, pin_fs=4.7, num_fs=4.4,
        )
        for pn in ("1", "2", "3"):
            terminate_pin(ctx, ax, cc[pn][0], cc[pn][1], jp[pn][2], 8, side="LEFT", stub=0.12, fs=4.4)
        for pn in ("4", "5", "6"):
            terminate_pin(ctx, ax, cc[pn][0], cc[pn][1], jp[pn][2], 8, side="RIGHT", stub=0.12, fs=4.4)

    # ZONE C (Bottom-Left): Mounting Holes & Fiducials
    draw_zone(ax, 0.62, 0.62, 7.60, 3.35, "MECHANICAL MOUNTING HOLES (4x M1.4 PTH -> GND) & FIDUCIALS", accent=C_SLATE)
    for i, mh in enumerate(["H1", "H2", "H3", "H4"]):
        ctx.mark_comp(mh)
        mx = 1.45 + i * 1.65
        my = 2.98
        ax.add_patch(Circle((mx, my), 0.16, fc="#E2E8F0", ec=C_NAVY, lw=1.1, zorder=8))
        ax.add_patch(Circle((mx, my), 0.08, fc="#FFFFFF", ec=C_NAVY, lw=0.8, zorder=9))
        ax.text(mx, my + 0.21, mh, ha="center", va="bottom", fontsize=5.2, fontweight="bold", color=C_NAVY)
        ax.text(mx, my - 0.22, "M1.4 PTH", ha="center", va="top", fontsize=4.3, color=C_SLATE)
        draw_wire(ax, [(mx + 0.16, my), (mx + 0.36, my)], color=C_GND_SYM, lw=0.9)
        draw_gnd(ax, mx + 0.36, my, stub=0.12, direction="DOWN")

    for i, fd in enumerate(["FID_F1", "FID_F2", "FID_F3", "FID_B1", "FID_B2", "FID_B3"]):
        ctx.mark_comp(fd)
        fx = 1.25 + i * 1.15
        fy = 1.38
        ax.add_patch(Circle((fx, fy), 0.14, fill=False, ec=C_SLATE, lw=0.8, ls="--", zorder=8))
        ax.add_patch(Circle((fx, fy), 0.055, fc="#D97706", ec=C_NAVY, lw=0.7, zorder=9))
        ax.text(fx, fy + 0.19, fd, ha="center", va="bottom", fontsize=4.8, fontweight="bold", color=C_NAVY)
        ax.text(fx, fy - 0.18, "1.0mm Optical", ha="center", va="top", fontsize=4.0, color=C_MUTED)

    # ZONE D (Bottom-Right above Title Block): Complete 22x Test Point Table
    draw_zone(ax, 8.42, 1.85, 7.96, 4.15, "COMPLETE TEST POINT ASSIGNMENT TABLE (22x PROBE PADS)", accent=C_NAVY)
    tps = sorted([c for c in ctx.phys_comps.values() if c["category"] == "tp"], key=lambda x: x["ref"])
    for c in tps:
        ctx.mark_comp(c["ref"])
    half = (len(tps) + 1) // 2
    tp_l = [[c["ref"], c["pins"][0]["net"], f"SH {','.join(str(s) for s in ctx.net_sheets.get(c['pins'][0]['net'], [8]))}"] for c in tps[:half]]
    tp_r = [[c["ref"], c["pins"][0]["net"], f"SH {','.join(str(s) for s in ctx.net_sheets.get(c['pins'][0]['net'], [8]))}"] for c in tps[half:]]
    draw_table(ax, 8.60, 5.68, [1.15, 1.75, 0.80], ["TP Ref", "Connected Net", "Sheets"], tp_l, row_h=0.285, hdr_h=0.25, fs=4.7, col_aligns=["left", "left", "center"])
    draw_table(ax, 12.50, 5.68, [1.15, 1.75, 0.80], ["TP Ref", "Connected Net", "Sheets"], tp_r, row_h=0.285, hdr_h=0.25, fs=4.7, col_aligns=["left", "left", "center"])

    pdf.savefig(fig)
    plt.close(fig)


def generate_tt27a_pdf(base_dir, out_pdf):
    ctx = BoardContext(os.path.join(base_dir, "pcb_tt27a_c5"), TT27A_SHEET_MAP, TT27A_SHEET_TITLES, "TTINK-X4P")
    os.makedirs(os.path.dirname(out_pdf), exist_ok=True)
    with PdfPages(out_pdf) as pdf:
        d = pdf.infodict()
        d["Title"] = "TTInk-X4P Rev K — Engineering Schematics"
        d["Author"] = "XTEink X4 Pro Hardware Engineering"
        d["Subject"] = "9-Sheet ANSI B Vector Engineering Schematics (TTIHP27a + ESP32-C5HF4)"
        d["CreationDate"] = datetime(2026, 12, 25, 0, 0, 0)
        render_tt27a_sheet1(ctx, pdf)
        render_tt27a_sheet2(ctx, pdf)
        render_tt27a_sheet3(ctx, pdf)
        render_tt27a_sheet4(ctx, pdf)
        render_tt27a_sheet5(ctx, pdf)
        render_tt27a_sheet6(ctx, pdf)
        render_tt27a_sheet7(ctx, pdf)
        render_tt27a_sheet8(ctx, pdf)
        draw_bom_summary_sheet(ctx, pdf, 9, [
            "• Main ASIC: TTIHP27a 4x2 QFN-64+EP (1.250V core via TLV75801P + 3.3V IO/QSPI).",
            "• Rev K K2 Clock-Gate: U_YTT_BUF (AUP1G17) + U_YTT_FF (1G74) + D_YTT_CLR -> 210.3 uA sleep!",
            "• Round-8b Wi-Fi Default-ON: R_WIFI_DEF_PU + R_PCAL_WEN_SER + Q_PROG_WEN SW_PROG override.",
            "• Epson RX8130CE B6 RTC: Pin 9 VOUT -> C_RTC_VOUT 1.0uF ONLY; 32.768kHz via U_FOUT_BUF.",
            "• Dual-Master Peripherals: U_EPD_ISO/BUF, U_SD_MUX, U_FL_MUX + SN74AXC4T774 Ioff bridge.",
        ])
    n_c, n_p = ctx.verify_completeness()
    print(f"[TTINK-X4P] SUCCESS -> {out_pdf} | 9 sheets | {n_c}/{n_c} comps | {n_p}/{n_p} pins | SHA={ctx.netlist_sha}")
    return ctx



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
