from pathlib import Path
import json, re, sys
from _parity_checks_core import *

def check_board2_contract_vs_netlist(
    contract: Dict[str, Any],
    nl: Dict[str, Any],
    nl_sha256: str,
    th: Dict[str, Any],
    drc: Dict[str, Any],
    c5_ver: Dict[str, Any],
    cosim: Dict[str, Any],
    bdir: pathlib.Path,
) -> Dict[str, Any]:
    mismatches: List[str] = []
    comps = {c["ref"]: c for c in nl["components"]}
    series_adj = build_two_pin_series_map(nl)
    b2_c = contract["board_2_ttink_x4p_rev_e"]

    if nl["board"]["rev"] != "REV K" or b2_c.get("rev") != "REV K":
        mismatches.append(f"B2 rev mismatch: netlist={nl['board']['rev']} contract={b2_c.get('rev')} != 'REV K'")
    if b2_c.get("netlist_sha256") != nl_sha256 or contract.get("netlist_sha256", {}).get("board_2_tt27a_c5") != nl_sha256:
        mismatches.append(f"B2 netlist SHA-256 mismatch: disk={nl_sha256} vs contract={b2_c.get('netlist_sha256')}")
    if nl["board"].get("stackup_code") != "JLC0608H-3313":
        mismatches.append(f"B2 stackup_code={nl['board'].get('stackup_code')} != JLC0608H-3313")

    # 1. All 65 Official QFN_TT_IHP_REV25A U_TT pins (supplies, controls, analog NCs, and 24 ui_in / uo_out / uio)
    utt_pins = comps["U_TT"]["pins"]
    if len(utt_pins) != 65:
        mismatches.append(f"B2 U_TT expected 65 QFN_TT_IHP_REV25A pins, got {len(utt_pins)}")
    utt_by_num = {int(p["number"]): p["net"] for p in utt_pins if p["number"].isdigit()}
    utt_by_name = {p["name"]: p["net"] for p in utt_pins}
    exp_utt_sys = {
        1: "TT_CTRL_ENA",
        2: "TT_SEL_INC",
        3: "TT_SEL_RST_N",
        4: "GND", 5: "GND", 6: "GND", 7: "GND", 8: "GND",
        17: "VDD_3V3", 32: "VDD_3V3", 52: "VDD_3V3",
        18: "GND", 31: "GND", 51: "GND",
        23: "VDD_3V3", 58: "VDD_3V3",
        24: "GND", 57: "GND",
        29: "GND", 63: "GND",
        30: "VDD_1V25_TT", 64: "VDD_1V25_TT",
        49: "TT_RST_N",
        50: "TT_CLK_48M",
        65: "GND",
    }
    for pnum, enet in exp_utt_sys.items():
        if utt_by_num.get(pnum) != enet:
            mismatches.append(f"B2 U_TT QFN_TT_IHP_REV25A pin {pnum}: got {utt_by_num.get(pnum)} != {enet}")
    for apin in (19, 20, 21, 22, 25, 26, 27, 28, 53, 54, 55, 56, 59, 60, 61, 62):
        anet = utt_by_num.get(apin, "")
        if not anet.startswith("NC_UTT_"):
            mismatches.append(f"B2 U_TT analog pin {apin}: expected distinct NC_UTT_* net, got {anet}")

    tt_c = b2_c["u_tt_ttihp27a"]
    checked_tt = len(exp_utt_sys) + 16
    for grp, prefix in (("ui_in", "UI_IN"), ("uo_out", "UO_OUT"), ("uio", "UIO")):
        for key, info in tt_c[grp].items():
            idx = int(key.split("[")[1].rstrip("]"))
            pin_name = f"{prefix}{idx}"
            exp_pin_num = int(info["pin"])
            exp_net = info["net"]
            act_net = utt_by_name.get(pin_name, "<MISSING>")
            checked_tt += 1
            if utt_by_num.get(exp_pin_num) != act_net:
                mismatches.append(f"B2 U_TT {key}: pin number {exp_pin_num} net={utt_by_num.get(exp_pin_num)} != {pin_name} net={act_net}")
            if grp == "uo_out" and idx == 0 and act_net == "TT_EPD_DC_N":
                iso_nets = {p["net"] for p in comps["U_EPD_ISO"]["pins"]}
                if not {"TT_EPD_DC_N", "EPD_DC_N"}.issubset(iso_nets):
                    mismatches.append("B2 U_EPD_ISO missing TT_EPD_DC_N <-> EPD_DC_N bridge")
            else:
                ok, reason = nets_match_with_series_hop(act_net, exp_net, series_adj, ("R_QSPI_",))
                if not ok:
                    mismatches.append(f"B2 U_TT {key} ({pin_name}, pin {exp_pin_num}): {reason}")

    # 2. All 49 ESP32-C5HF4-V1.2 QFN-48 pins
    if comps["U_WIFI"]["mpn"] != "ESP32-C5HF4-V1.2" or comps["U_WIFI"].get("lcsc") != "C54951939":
        mismatches.append(f"B2 U_WIFI must be ESP32-C5HF4-V1.2 (C54951939), got {comps['U_WIFI']['mpn']}")
    uw_pins = {p["number"]: p["net"] for p in comps["U_WIFI"]["pins"]}
    checked_c5 = 0
    for pin_s, info in b2_c["esp32_c5hf4_qfn48_pins"].items():
        exp_net = info["net"].split(" (")[0]
        act_net = uw_pins.get(pin_s, "<MISSING>")
        checked_c5 += 1
        if exp_net == "NC":
            if not (act_net == "" or act_net.startswith("NC")):
                mismatches.append(f"B2 U_WIFI pin {pin_s}: expected NC, got {act_net}")
        else:
            ok, reason = nets_match_with_series_hop(
                act_net, exp_net, series_adj, ("L_C5_", "FB_WIFI_RF", "L_RF", "R_C5_TX_DAMP")
            )
            if not ok:
                mismatches.append(f"B2 U_WIFI pin {pin_s}: {reason}")

    # 3. Single consolidated U_TTLATCH (SN74LVC74ABQAR WQFN-14) + C_LATCH + shared 1.0 ms SYS_RST_N
    if "U_TTLATCH" not in comps or comps["U_TTLATCH"]["mpn"] != "SN74LVC74ABQAR":
        mismatches.append(f"B2 U_TTLATCH must be SN74LVC74ABQAR, got {comps.get('U_TTLATCH', {}).get('mpn')}")
    else:
        lm = {p["number"]: p["net"] for p in comps["U_TTLATCH"]["pins"]}
        exp_lm = {
            "1": "SYS_RST_N",
            "2": "C5_SD_CLK_ENA_D",
            "3": "C5_TT_LATCH_CLK",
            "4": "VDD_3V3",
            "5": "TT_CTRL_ENA",
            "7": "GND",
            "9": "TT_RST_N",
            "10": "VDD_3V3",
            "11": "C5_TT_LATCH_CLK",
            "12": "C5_SD_MOSI_RST_D",
            "13": "SYS_RST_N",
            "14": "VDD_3V3",
            "15": "GND",
        }
        for pn, enet in exp_lm.items():
            if lm.get(pn) != enet:
                mismatches.append(f"B2 U_TTLATCH pin {pn}: {lm.get(pn)} != {enet}")
    if "C_LATCH" not in comps:
        mismatches.append("B2 missing C_LATCH decoupling for U_TTLATCH")
    if "100k" not in comps.get("R_SYS_RST_PU", {}).get("value", "") or "10nF" not in comps.get("C_SYS_RST", {}).get("value", ""):
        mismatches.append("B2 missing shared 1.0 ms SYS_RST_N RC")

    # 4. Rev I R1-C02/M03: F.Cu U_EPD_BUF (SN74LVC1G125DCKR) Pin 5 on VDD_3V3_PERIPH + C_EPDBUF 100nF + R_CS2_PU 10k
    ebuf = comps.get("U_EPD_BUF", {})
    ebuf_pins = {p["number"]: p["net"] for p in ebuf.get("pins", [])}
    if (
        ebuf.get("mpn") != "SN74LVC1G125DCKR"
        or ebuf.get("lcsc") != "C7833"
        or ebuf.get("footprint") != "SC-70-5"
        or ebuf.get("placement", {}).get("layer") != "F.Cu"
        or ebuf_pins.get("5") != "VDD_3V3_PERIPH"
        or ebuf_pins.get("4") != "TT_QSPI_SD1"
    ):
        mismatches.append(f"B2 U_EPD_BUF must be F.Cu SN74LVC1G125DCKR powered by Pin 5=VDD_3V3_PERIPH, got {ebuf}")
    cepdbuf = comps.get("C_EPDBUF", {})
    if cepdbuf.get("mpn") != "CL05B104KO5NNNC" or {p["net"] for p in cepdbuf.get("pins", [])} != {"VDD_3V3_PERIPH", "GND"}:
        mismatches.append(f"B2 C_EPDBUF 100nF on VDD_3V3_PERIPH mismatch: {cepdbuf}")
    rcs2 = comps.get("R_CS2_PU", {})
    if rcs2.get("mpn") != "0402WGF1002TCE" or {p["net"] for p in rcs2.get("pins", [])} != {"TT_RAW_CS2_N", "VDD_3V3"}:
        mismatches.append(f"B2 R_CS2_PU 10k on TT_RAW_CS2_N mismatch: {rcs2}")
    bcu_ics = [c["ref"] for c in nl["components"] if c["ref"].startswith("U") and c.get("placement", {}).get("layer") == "B.Cu"]
    if bcu_ics:
        mismatches.append(f"B2 expected ZERO ICs on B.Cu in Rev I, found {bcu_ics}")

    if comps.get("U_CS_DEMUX", {}).get("mpn") != "74LVC1G19GW,125" or comps.get("U_CS_DEMUX", {}).get("lcsc") != "C148208":
        mismatches.append(f"B2 U_CS_DEMUX must be 74LVC1G19GW,125 (C148208), got {comps.get('U_CS_DEMUX')}")
    else:
        demux = {p["number"]: p["net"] for p in comps["U_CS_DEMUX"]["pins"]}
        exp_demux = {
            "1": "TT_SPI_DEV_SEL",
            "2": "GND",
            "3": "TT_RAW_CS2_N",
            "4": "TT_SD_CS_N",
            "5": "VDD_3V3",
            "6": "TT_EPD_CS_N",
        }
        if demux != exp_demux:
            mismatches.append(f"B2 U_CS_DEMUX 74LVC1G19GW,125 pinout mismatch: {demux} != {exp_demux}")

    verify_evqp7a01p_switches_and_outward_knobs(comps, drc, "B2", mismatches)
    verify_rev_i_common_electrical_polish(comps, "B2", mismatches)
    for ref, exp_mpn, exp_lcsc in (
        ("Y_C5", "Q22FA12800150", "C255900"),
        ("C_YC5_1", "0402CG150J500NT", "C1548"),
        ("C_YC5_2", "0402CG150J500NT", "C1548"),
        ("L_C5_XTAL", "MLG1005S24NJT000", "C516790"),
        ("U_IOEXP", "PCAL6416AHF,128", "C2652287"),
        ("U_RTC", "RX8130CE B6", "C5879784"),
        ("U_FOUT_BUF", "SN74LVC1G125DCKR", "C7833"),
        ("U_YTT_FF", "SN74LVC1G74DCUR", "C70285"),
        ("U_YTT_BUF", "SN74AUP1G17DBVR", "C183012"),
        ("D_YTT_CLR", "BAT54AW-7-F", "C134404"),
        ("U_WIFI_LVL", "SN74AXC4T774RSVR", "C1849454"),
        ("R_WIFI_DEF_PU", "0402WGF1003TCE", "C25741"),
        ("R_PCAL_WEN_SER", "0402WGF1002TCE", "C25744"),
        ("Q_PROG_WEN", "SI2301CDS-T1-GE3", "C10487"),
        ("R_SW_PROG_PU", "0402WGF1002TCE", "C25744"),
        ("R_LVL_URX_SER", "0402WGF4700TCE", "C25117"),
        ("R_SLP_PD", "0402WGF4533TCE", "C27009"),
        ("R_C5_WAKE_B_PU", "0402WGF4701TCE", "C25900"),
        ("R_C5_URX_P", "0402WGF4701TCE", "C25900"),
        ("RN_QSPI_PU", "YC124-FR-0710KL", "C136853"),
        ("R_TOUCH_IPD", "0402WGF4702TCE", "C25792"),
        ("R_B33_TOP", "0402WGF4533TCE", "C27009"),
        ("L_EPD", "FNR4012S470MT", "C167794"),
        ("L_B33", "DFE201610E-R47M=P2", "C269773"),
        ("C_B33_FF", "CC0402JRNPO9BN121", "C106996"),
        ("C_WIFI_BLK", "CL10A106KP8NNNC", "C19702"),
        ("R_CHG_PU1", "0402WGF1002TCE", "C25744"),
        ("R_CHG_PU2", "0402WGF1002TCE", "C25744"),
        ("Q_EPD_RST", "2N7002K-T1-GE3", "C81445"),
        ("Q_SEL_RST", "2N7002K-T1-GE3", "C81445"),
        ("D_ESD_PROG", "PESD5V0S1UL,315", "C85402"),
    ):
        c = comps.get(ref, {})
        if c.get("mpn") != exp_mpn or c.get("lcsc") != exp_lcsc:
            mismatches.append(f"B2 {ref}: expected {exp_mpn} ({exp_lcsc}), got {c.get('mpn')} ({c.get('lcsc')})")
    if comps.get("Y_TT", {}).get("mpn") != "SG-210STF 48.0000MS3":
        mismatches.append(f"B2 Y_TT={comps.get('Y_TT', {}).get('mpn')} != SG-210STF 48.0000MS3")
    if comps.get("ANT1", {}).get("mpn") != "2450AD46A5400001E":
        mismatches.append(f"B2 ANT1={comps.get('ANT1', {}).get('mpn')} != 2450AD46A5400001E")
    exp_fids = [(2.00, 20.00), (61.10, 7.60), (56.20, 38.60)]
    for idx, (fx, fy) in enumerate(exp_fids, start=1):
        for side in ("F", "B"):
            pl = comps.get(f"FID_{side}{idx}", {}).get("placement", {})
            if abs(float(pl.get("x", -1)) - fx) > 0.01 or abs(float(pl.get("y", -1)) - fy) > 0.01:
                mismatches.append(f"B2 FID_{side}{idx} expected ({fx:.2f}, {fy:.2f}), got ({pl.get('x')}, {pl.get('y')})")

    # 5. Rev K K1..K5: Single PCAL6416AHF,128 (0x20, 25 pins), RX8130CE B6 (0x32, FOUT->U_FOUT_BUF->C5.9), SN74LVC1G74+SN74AUP1G17+R_YTT_BYP, SN74AXC4T774RSVR & 4x TPS22919DCKR
    pcal_c = b2_c["u_ioexp_pcal6416a_0x20"]
    pcal_pins = {int(p["number"]): p["net"] for p in comps.get("U_IOEXP", {}).get("pins", []) if p["number"].isdigit()}
    if len(pcal_pins) != 25:
        mismatches.append(f"B2 U_IOEXP PCAL6416AHF pin count={len(pcal_pins)} != 25")
    exp_pcal_sys = {9: "GND", 18: "GND", 19: "I2C0_SCL", 20: "I2C0_SDA", 21: "VDD_3V3", 22: "TT_WAKE_INT_N", 23: "VDD_3V3", 24: "SYS_RST_N", 25: "GND"}
    for pnum, enet in exp_pcal_sys.items():
        if pcal_pins.get(pnum) != enet:
            mismatches.append(f"B2 U_IOEXP pin {pnum}: {pcal_pins.get(pnum)} != {enet}")
    checked_pcal = len(exp_pcal_sys)
    for grp in ("port_0_outputs", "port_1_latched_inputs"):
        for pname, pinfo in pcal_c[grp].items():
            checked_pcal += 1
            pnum = int(pinfo["hwqfn24_pin"])
            if pcal_pins.get(pnum) != pinfo["net"]:
                mismatches.append(f"B2 U_IOEXP.{pname} (pin {pnum}): netlist={pcal_pins.get(pnum)} vs contract={pinfo['net']}")
    p1_3_note = pcal_c["port_1_latched_inputs"]["P1_3"].get("note", "")
    if (
        "1 = card inserted" not in p1_3_note
        or "DM3NW-SF-PEJ" not in p1_3_note
        or "0 = empty slot" not in p1_3_note
        or "PULL_SEL1 = 0x07u" not in p1_3_note
        or "PULL_EN1 = 0x0Fu" not in p1_3_note
        or "PULL_EN1=0x07" in p1_3_note
        or "0 = card inserted" in p1_3_note
    ):
        mismatches.append(f"B2 contract PCAL6416A P1_3 SD_CD_N missing Hirose DM3NW NC polarity or sleep PULL_SEL1=0x07u / PULL_EN1=0x0Fu note: {p1_3_note}")
    q_epd_rst_nets = {p["net"] for p in comps.get("Q_EPD_RST", {}).get("pins", [])}
    if not {"TT_EPD_RST_N", "EPD_RST_N"}.issubset(q_epd_rst_nets):
        mismatches.append(f"B2 Q_EPD_RST missing TT_EPD_RST_N <-> EPD_RST_N bridge: {q_epd_rst_nets}")

    rtc_pins = {p["number"]: p["net"] for p in comps.get("U_RTC", {}).get("pins", [])}
    exp_rtc = {
        "1": "VDD_3V3", "2": "I2C0_SCL", "3": "I2C0_SDA", "4": "RTC_FOUT_32K",
        "5": "NC_RTC_RST", "6": "RTC_IRQ_N", "7": "GND", "8": "VDD_3V3",
        "9": "RTC_VOUT_1U", "10": "VDD_3V3",
    }
    if rtc_pins != exp_rtc:
        mismatches.append(f"B2 U_RTC RX8130CE pinout mismatch: {rtc_pins} != {exp_rtc}")
    cvout = comps.get("C_RTC_VOUT", {})
    if {p["net"] for p in cvout.get("pins", [])} != {"RTC_VOUT_1U", "GND"} or "1.0uF" not in cvout.get("value", ""):
        mismatches.append(f"B2 C_RTC_VOUT 1.0uF on RTC_VOUT_1U mismatch: {cvout}")
    fbuf_pins = {p["number"]: p["net"] for p in comps.get("U_FOUT_BUF", {}).get("pins", [])}
    if fbuf_pins.get("2") != "RTC_FOUT_32K" or fbuf_pins.get("4") != "C5_XTAL_32K_P" or fbuf_pins.get("5") != "VDD_3V3_WIFI":
        mismatches.append(f"B2 U_FOUT_BUF RX8130CE FOUT->C5 Pin 9 I_off buffer mismatch: {fbuf_pins}")

    ff_pins = {p["number"]: p["net"] for p in comps.get("U_YTT_FF", {}).get("pins", [])}
    exp_ff = {"1": "SLP_CLK_SCHMITT", "2": "VDD_3V3", "3": "TT_Y_OE", "4": "GND", "5": "NC_YTT_FF_Q", "6": "Y_TT_CLR_N", "7": "VDD_3V3", "8": "VDD_3V3"}
    if ff_pins != exp_ff:
        mismatches.append(f"B2 U_YTT_FF SN74LVC1G74DCUR pinout mismatch: {ff_pins} != {exp_ff}")
    rbyp = comps.get("R_YTT_BYP", {})
    if rbyp.get("mpn") != "0402WGF0000TCE" or not rbyp.get("dnp") or {p["net"] for p in rbyp.get("pins", [])} != {"Y_TT_CLR_N", "GND"}:
        mismatches.append(f"B2 R_YTT_BYP DNP 0-Ohm Day-1 bypass pad must be on Y_TT_CLR_N <-> GND (zero contention): {rbyp}")

    wlvl_p = {p["number"]: p["net"] for p in comps.get("U_WIFI_LVL", {}).get("pins", [])}
    if wlvl_p.get("14") != "VDD_3V3" or wlvl_p.get("13") != "VDD_3V3_WIFI" or wlvl_p.get("7") != "GND" or wlvl_p.get("8") != "GND" or wlvl_p.get("2") != "LVL_TT_UART_RX_RAW":
        mismatches.append(f"B2 U_WIFI_LVL SN74AXC4T774RSVR supply/OE#/A2 mismatch: {wlvl_p}")
    if {p["net"] for p in comps.get("R_LVL_URX_SER", {}).get("pins", [])} != {"LVL_TT_UART_RX_RAW", "TT_UART_RX"}:
        mismatches.append(f"B2 R_LVL_URX_SER 470R on U_WIFI_LVL.2 mismatch: {comps.get('R_LVL_URX_SER')}")
    if {p["net"] for p in comps.get("R_WIFI_DEF_PU", {}).get("pins", [])} != {"WIFI_PWR_EN", "VDD_3V3"}:
        mismatches.append(f"B2 R_WIFI_DEF_PU 100k default-ON pull-up mismatch: {comps.get('R_WIFI_DEF_PU')}")
    if {p["net"] for p in comps.get("R_PCAL_WEN_SER", {}).get("pins", [])} != {"WIFI_PWR_EN", "WIFI_SW_ON"}:
        mismatches.append(f"B2 R_PCAL_WEN_SER 10k series isolation resistor mismatch: {comps.get('R_PCAL_WEN_SER')}")
    qpw_p = {p["number"]: p["net"] for p in comps.get("Q_PROG_WEN", {}).get("pins", [])}
    if qpw_p != {"1": "SW_PROG_N", "2": "VDD_3V3", "3": "WIFI_SW_ON"}:
        mismatches.append(f"B2 Q_PROG_WEN SI2301CDS SW_PROG override mismatch: {qpw_p}")
    if {p["net"] for p in comps.get("R_SLP_PD", {}).get("pins", [])} != {"TT_SLEEP_STROBE", "GND"}:
        mismatches.append(f"B2 R_SLP_PD 453k mismatch: {comps.get('R_SLP_PD')}")
    if {p["net"] for p in comps.get("R_C5_WAKE_B_PU", {}).get("pins", [])} != {"C5_WAKE_TT_N", "VDD_3V3_WIFI"} or {p["net"] for p in comps.get("R_C5_URX_P", {}).get("pins", [])} != {"C5_UART0_RX", "VDD_3V3_WIFI"}:
        mismatches.append("B2 B-side-only 4.7k SN74AXC4T774 pull-ups (R_C5_WAKE_B_PU / R_C5_URX_P on VDD_3V3_WIFI) mismatch")
    for sw_ref, on_net, vout_net in (
        ("U_PERIPH_SW", "PERIPH_PWR_EN", "VDD_3V3_PERIPH"),
        ("U_SD_SW", "SD_PWR_EN", "VDD_3V3_SD"),
        ("U_TOUCH_SW", "TOUCH_PWR_EN", "VDD_3V3_TOUCH"),
        ("U_WIFI_SW", "WIFI_SW_ON", "VDD_3V3_WIFI"),
    ):
        swc = comps.get(sw_ref, {})
        swp = {p["number"]: p["net"] for p in swc.get("pins", [])}
        if swc.get("mpn") != "TPS22919DCKR" or swp.get("1") != "VDD_3V3" or swp.get("2") != "GND" or swp.get("3") != on_net or swp.get("5") != vout_net or swp.get("6") != vout_net:
            mismatches.append(f"B2 {sw_ref} TPS22919DCKR mismatch: {swp}")

    # 6. Removals & retained closures
    for removed in (
        "C_RF2G_S", "C_RF5G_S", "R_DAC1", "R_DAC2", "C_DAC1", "C_DAC2", "TP_DAC_ANA", "TP_GND_DAC",
        "J_TT_BREAKOUT", "C_RTC_1", "C_RTC_2", "Y_RTC", "U_IOEXP_IN", "D_WAKE_TT1", "D_WAKE_TT2",
        "D_WAKE_TT3", "D_WAKE_TT4", "Q_I2C_C5", "Q_UART_ISO", "Q_PERIPH", "Q_SD", "Q_TOUCH", "Q_PERIPH_DRV",
        "R_TS_BIAS", "U_CMP", "Q_VBAT_SENSE", "U_TTLATCH_ENA", "U_TTLATCH_RST",
        "U_SEL_INV", "C_SELINV", "R_B33_PG", "R_BS1_0R", "JP_RESE", "R_ESE_UC", "Q_PSRAM", "R_YTT_ST_GATE",
        "D_RTC_OR", "U_FL_BOOST", "C_BOOT_OR", "D_WIFI_OR1", "D_WIFI_OR2", "R_WIFI_EN_PD",
        "R_TT_URX_PU", "R_C5_WAKE_PU",
    ):
        if removed in comps:
            mismatches.append(f"B2 {removed} must be removed in Rev K Round-8b")
    b2_tps = [c for c in nl["components"] if c["ref"].startswith("TP_")]
    if len(b2_tps) != 22 or "TP_WIFI_SW_ON" not in comps:
        mismatches.append(f"B2 TP count={len(b2_tps)} != 22 (incl. TP_WIFI_SW_ON)")
    grm_caps = [c for c in nl["components"] if c.get("mpn") == "GRM153R61A105ME95D"]
    if len(grm_caps) != 32:
        mismatches.append(f"B2 expected 32x Murata GRM153R61A105ME95D B.Cu LP caps, found {len(grm_caps)}")

    # 7. Rev K Round-8b 640/640 0.20/0.40 mm Non-HDI Zero-POFV (644 drills), 6L Gerber Netlist, IPC-D-356A (1,594 records / 606 S3), LAY-05=PASS (116/15/1/0), ANT1 >= 3.00 mm, CONSIGNED_YES BOM, 8-Tab Panel & 4/4 Dec-24 4x2 Run D Co-Sim
    ca = drc["physical_drc"]["courtyard_audit"]
    vip = drc["physical_drc"]["vip_audit"]
    pth = drc["physical_drc"]["pth_via_audit"]
    gr = drc["gerber_readback"]
    summ = drc["summary"]
    if not ca.get("enforced") or ca["courtyard_overlap_count"] != 0 or float(ca["min_courtyard_gap_mm"]) < 0.010 - 1e-6:
        mismatches.append(f"B2 unconditional courtyard audit mismatch: {ca}")
    if vip.get("stray_signal_vip_count") != 0 or not vip.get("zero_pofv_surcharge"):
        mismatches.append(f"B2 VIP zero-POFV audit mismatch: {vip}")
    if (
        pth.get("total_pth_vias") != 640
        or pth.get("non_wlcsp_pth_vias") != 640
        or pth.get("count_under_0p40_pad") != 0
        or abs(float(pth.get("min_pth_drill_mm", 0)) - 0.20) > 1e-6
        or abs(float(pth.get("min_pth_pad_mm", 0)) - 0.40) > 1e-6
        or abs(float(pth.get("min_pth_annular_ring_mm", 0)) - 0.10) > 1e-6
    ):
        mismatches.append(f"B2 640/640 0.20/0.40 mm PTH audit mismatch: {pth}")
    verify_gerber_polygon_netlist_and_ipc356(
        drc,
        bdir / "cam/ttink_x4p_reve-IPC-D-356.ipc",
        b2_c.get("ipc_d356a_sha256", ""),
        606,
        1594,
        "B2",
        mismatches,
    )
    if float(gr["inter_mask_web_min_f_mm"]) < 0.100 - 1e-6 or float(gr["inter_mask_web_min_b_mm"]) < 0.210 - 1e-6:
        mismatches.append(f"B2 mask web mismatch: F={gr['inter_mask_web_min_f_mm']} B={gr['inter_mask_web_min_b_mm']}")
    b2_pins_total = sum(len(c.get("pins", [])) for c in nl["components"])
    if len(nl["components"]) != 283 or b2_pins_total != 954 or gr["kicad_pcb_audit"]["parsed_footprints"] != 277 or drc["connectivity"]["fully_connected_nets"] != 165:
        mismatches.append(f"B2 entries=283/pins=954/footprints=277/nets=165 mismatch: entries={len(nl['components'])} pins={b2_pins_total} fp={gr['kicad_pcb_audit']['parsed_footprints']} nets={drc['connectivity']['fully_connected_nets']}")
    if gr["excellon_hole_count"] != 644 or int(gr["excellon_microvia_count"]) != 0:
        mismatches.append(f"B2 drills mismatch: total={gr['excellon_hole_count']} uvia={gr['excellon_microvia_count']}")
    lay05_items = [it for it in drc.get("checklist_132", []) if it.get("id") == "LAY-05"]
    if not lay05_items or lay05_items[0].get("status") != "PASS":
        mismatches.append(f"B2 LAY-05 expected PASS, got {lay05_items}")
    if (summ.get("checklist_pass"), summ.get("checklist_na"), summ.get("checklist_prefab_checkpoint"), summ.get("checklist_fail")) != (116, 15, 1, 0):
        mismatches.append(f"B2 checklist summary mismatch (expected 116/15/1/0): {summ}")
    if abs(float(drc["bom_cv_zstack"]["z_stack"]["total_wc_mm"]) - 5.80) > 0.005:
        mismatches.append(f"B2 Z_WC={drc['bom_cv_zstack']['z_stack']['total_wc_mm']} != 5.80")
    if gr.get("isolated_epad_paste_pct") != {}:
        mismatches.append(f"B2 RX8130CE has no EPAD, expected isolated_epad_paste_pct={{}}, got {gr.get('isolated_epad_paste_pct')}")
    slp = th["sleep_current_budget_ua"]
    if (
        abs(float(slp["total_deep_sleep_k2_ytt_gated_ua"]) - 210.30) > 0.5
        or abs(float(slp["base_ic_quiescent_uA"]) - 169.80) > 0.5
        or abs(float(slp["U_WIFI_LVL_A1_to_A4_71k_pulldown_uA"])) > 1e-6
        or abs(float(slp["U_RTC_RX8130CE_32kHz_timekeeping_FOUT_off"]) - 1.5) > 0.1
        or abs(float(slp["R_WIFI_DEF_PU_100k_held_low_uA"]) - 33.18) > 0.2
        or abs(float(slp["R_SLP_PD_held_high_uA"]) - 7.32) > 0.2
    ):
        mismatches.append(f"B2 itemized 210.30 uA K2 Y_TT-gated deep sleep mismatch: {slp}")
    if abs(float(slp["day1_r_ytt_byp_0r_hot_standby_ua"]) - 1949.46) > 5.0:
        mismatches.append("B2 Day-1 R_YTT_BYP hot standby != 1949.46 uA")
    if abs(float(th["system_operating_modes"]["active_reading_tt_only"]["vbat_ma"]) - 23.1) > 0.2:
        mismatches.append("B2 active read != 23.1 mA")

    bom_rows = list(csv.DictReader((bdir / "bom.csv").open()))
    pcba_rows = list(csv.DictReader((bdir / "bom_pcba.csv").open()))
    panel = json.loads((bdir / "cam_panel/panel_manifest.json").read_text())
    seen_keys = [(r["MPN"], r["Package"], r["Populate"]) for r in bom_rows]
    pop_pcba = [r for r in pcba_rows if r["Populate"] == "YES"]
    lcsc_pcba = [r for r in pop_pcba if r["LCSC Part #"].startswith("C")]
    utt_pcba = [r for r in pcba_rows if r["Designator"] == "U_TT"]
    bare_pcba = [r for r in pcba_rows if any(k in r["Designator"] for k in ("J_BAT", "J_DBG", "J_C5_JTAG"))]
    panel_drls = [k for k in panel.get("files", {}) if k.endswith(".drl")]
    if len(bom_rows) != 85 or len(set(seen_keys)) != len(seen_keys):
        mismatches.append(f"B2 bom.csv mismatch: lines={len(bom_rows)} unique={len(set(seen_keys))}")
    if len(pcba_rows) != 83 or len(pop_pcba) != 79 or len(lcsc_pcba) != 77 or not utt_pcba or utt_pcba[0]["Populate"] != "CONSIGNED_YES" or bare_pcba:
        mismatches.append(f"B2 bom_pcba.csv mismatch: lines={len(pcba_rows)}, pop={len(pop_pcba)}, lcsc={len(lcsc_pcba)}")
    if (
        panel.get("rev") != "REV K"
        or panel.get("array_layout") != "2x1"
        or len(panel.get("mouse_bite_tabs", [])) != 8
        or float(panel.get("board_copper_cut_area_mm2", -1)) != 0.0
        or len(panel_drls) != 2
        or panel.get("cpl_placement_count") != 474
        or not panel.get("tab_clearance_audit_pass")
        or float(panel.get("min_tab_forbidden_clearance_mm", 0)) < 2.00
    ):
        mismatches.append(f"B2 outward 8-tab 2x1 panel_manifest mismatch: rev={panel.get('rev')} clr={panel.get('min_tab_forbidden_clearance_mm')} cpl={panel.get('cpl_placement_count')}")

    c5_hm = c5_ver.get("host_mock_verification", {})
    c5_rv = c5_ver.get("rv32imac_build", {})
    c5_fa = c5_ver.get("esp32c5_flash_artifacts", {})
    c5_build_dir = ROOT / "fw/esp32c5_boot/build"
    c5_bl_bytes = (c5_build_dir / "c5_2nd_stage_bootloader.bin").read_bytes()
    c5_part_bytes = (c5_build_dir / "partition_table.bin").read_bytes()
    c5_bin_bytes = (c5_build_dir / "c5_companion_firmware.bin").read_bytes()
    c5_b2_alias_bytes = (c5_build_dir / "c5_companion_b2_ttink.bin").read_bytes()
    c5_elf_bytes = (c5_build_dir / "c5_companion_firmware.elf").read_bytes()
    c5_b1_bin_bytes = (c5_build_dir / "c5_companion_b1_baoink.bin").read_bytes()
    c5_b1_elf_bytes = (c5_build_dir / "c5_companion_b1_baoink.elf").read_bytes()
    c5_flash_args_txt = (c5_build_dir / "flash_args").read_text()
    c5_flash_args_json = json.loads((c5_build_dir / "flash_args.json").read_text())
    c5_flash_args_b1_txt = (c5_build_dir / "flash_args_b1").read_text()
    c5_flash_args_b1_json = json.loads((c5_build_dir / "flash_args_b1.json").read_text())

    c5_bl_sha = hashlib.sha256(c5_bl_bytes).hexdigest()
    c5_part_sha = hashlib.sha256(c5_part_bytes).hexdigest()
    c5_bin_sha = hashlib.sha256(c5_bin_bytes).hexdigest()
    c5_elf_sha = hashlib.sha256(c5_elf_bytes).hexdigest()
    c5_b1_bin_sha = hashlib.sha256(c5_b1_bin_bytes).hexdigest()
    c5_b1_elf_sha = hashlib.sha256(c5_b1_elf_bytes).hexdigest()

    bl_ok, bl_msg = verify_esp32c5_0xe9_image(c5_bl_bytes, 0x40850000, 0x40858000, 0x40850000)
    part_ok, part_msg = verify_esp32c5_partition_table(c5_part_bytes)
    app_ok, app_msg = verify_esp32c5_0xe9_image(c5_bin_bytes, 0x40800000, 0x40850000, 0x40800000)
    b1_app_ok, b1_app_msg = verify_esp32c5_0xe9_image(c5_b1_bin_bytes, 0x40800000, 0x40850000, 0x40800000)
    if not bl_ok:
        mismatches.append(f"B2 ESP32-C5 c5_2nd_stage_bootloader.bin (@ 0x2000) verification failed: {bl_msg}")
    if not part_ok:
        mismatches.append(f"B2 ESP32-C5 partition_table.bin (@ 0x8000) verification failed: {part_msg}")
    if not app_ok:
        mismatches.append(f"B2 ESP32-C5 c5_companion_firmware.bin (@ 0x10000) verification failed: {app_msg}")
    if not b1_app_ok:
        mismatches.append(f"B1 ESP32-C5 c5_companion_b1_baoink.bin (@ 0x10000) verification failed: {b1_app_msg}")
    if c5_b2_alias_bytes != c5_bin_bytes:
        mismatches.append("B2 c5_companion_b2_ttink.bin differs from c5_companion_firmware.bin")

    b2_fw_c = b2_c.get("ereader_firmware_and_cosim", {})
    b1_c5_c = contract["board_1_baoink_x4p_rev_e"].get("c5_companion_firmware", {})
    if (
        c5_hm.get("suites_passed") != 21
        or c5_hm.get("suites_failed") != 0
        or c5_ver.get("soc_reg_reference_doc", {}).get("pinned_espidf_commit_sha") != EXPECTED_C5_PINNED_ESPIDF_SHA
        or c5_ver.get("psram_book_arena", {}).get("size_bytes") != 1835008
        or c5_ver.get("psram_book_arena", {}).get("ceiling_hex") != "0x00600000"
        or len(c5_bl_bytes) != 1136
        or c5_bl_sha != EXPECTED_C5_BL_SHA256
        or c5_bl_sha != c5_fa.get("bootloader_2nd_stage", {}).get("bin_sha256")
        or c5_bl_sha != b2_fw_c.get("c5_bootloader_2nd_stage_sha256")
        or len(c5_part_bytes) != 3072
        or c5_part_sha != EXPECTED_C5_PART_SHA256
        or c5_part_sha != c5_fa.get("partition_table", {}).get("bin_sha256")
        or c5_part_sha != b2_fw_c.get("c5_partition_table_sha256")
        or len(c5_bin_bytes) != 11792
        or len(c5_elf_bytes) != 22964
        or c5_rv.get("bin_size_bytes") != 11792
        or c5_bin_sha != EXPECTED_C5_APP_SHA256
        or c5_elf_sha != EXPECTED_C5_APP_ELF_SHA256
        or c5_bin_sha != c5_rv.get("bin_sha256")
        or c5_bin_sha != b2_fw_c.get("c5_companion_bin_sha256")
        or len(c5_b1_bin_bytes) != 5024
        or len(c5_b1_elf_bytes) != 13640
        or c5_b1_bin_sha != EXPECTED_C5_B1_APP_SHA256
        or c5_b1_elf_sha != EXPECTED_C5_B1_APP_ELF_SHA256
        or c5_b1_bin_sha != c5_fa.get("factory_app_b1_baoink", {}).get("bin_sha256")
        or c5_b1_bin_sha != b2_fw_c.get("c5_companion_b1_bin_sha256")
        or c5_b1_bin_sha != b1_c5_c.get("bin_sha256")
        or b2_fw_c.get("c5_boot_asan_ubsan_suites_passed") != 21
        or c5_flash_args_json.get("flash_files") != {
            "0x2000": "c5_2nd_stage_bootloader.bin",
            "0x8000": "partition_table.bin",
            "0x10000": "c5_companion_firmware.bin",
        }
        or c5_flash_args_b1_json.get("flash_files") != {
            "0x2000": "c5_2nd_stage_bootloader.bin",
            "0x8000": "partition_table.bin",
            "0x10000": "c5_companion_b1_baoink.bin",
        }
        or c5_flash_args_json.get("extra_esptool_args", {}).get("chip") != "esp32c5"
        or "0x2000 c5_2nd_stage_bootloader.bin" not in c5_flash_args_txt
        or "0x8000 partition_table.bin" not in c5_flash_args_txt
        or "0x10000 c5_companion_firmware.bin" not in c5_flash_args_txt
        or "0x10000 c5_companion_b1_baoink.bin" not in c5_flash_args_b1_txt
    ):
        mismatches.append(
            f"B2/B1 ESP32-C5 0xE9 (chip_id=0x0017) per-board flash bundles (1,136B/3,072B/11,792B B2 & 5,024B B1, 21/21 suites) mismatch: "
            f"app_size={len(c5_bin_bytes)} b1_size={len(c5_b1_bin_bytes)} suites={c5_hm.get('suites_passed')}"
        )
    pfw = cosim.get("prod_firmware", {})
    rund = cosim.get("run_d_prod_fw_rtl_0ns", {})
    rk_cl = cosim.get("rev_k_closures", {})
    tt_prod_bin = ROOT / "fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.bin"
    tt_prod_elf = ROOT / "fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.elf"
    tt_prod_bytes = tt_prod_bin.read_bytes() if tt_prod_bin.exists() else b""
    tt_prod_elf_bytes = tt_prod_elf.read_bytes() if tt_prod_elf.exists() else b""
    tt_prod_sha = hashlib.sha256(tt_prod_bytes).hexdigest() if tt_prod_bytes else ""
    tt_prod_elf_sha = hashlib.sha256(tt_prod_elf_bytes).hexdigest() if tt_prod_elf_bytes else ""
    if (
        not cosim.get("overall_pass")
        or cosim.get("runs_passed") != 4
        or cosim.get("runs_total") != 4
        or cosim.get("psram_book_arena", {}).get("size_hex") != "0x001C0000"
        or len(tt_prod_bytes) != 20244
        or pfw.get("flash_bytes") != 20244
        or pfw.get("text_hot_bytes") != 310
        or pfw.get("text_hot_sha256") != EXPECTED_TT_PROD_TEXT_HOT_SHA256
        or pfw.get("dtcm_static_bytes") != 176
        or tt_prod_sha != EXPECTED_TT_PROD_FW_SHA256
        or tt_prod_elf_sha != EXPECTED_TT_PROD_ELF_SHA256
        or tt_prod_sha != pfw.get("bin_sha256")
        or tt_prod_elf_sha != pfw.get("elf_sha256")
        or tt_prod_sha != b2_fw_c.get("prod_fw_bin_sha256")
        or tt_prod_elf_sha != b2_fw_c.get("prod_fw_elf_sha256")
        or cosim["run_a_rtl_0ns"]["total_cycles"] != 1836377
        or cosim["run_b_gls_sg13cmos5l_0ns"]["total_cycles"] != 1836377
        or cosim["run_c_gls_sg13cmos5l_timing_stress"]["total_cycles"] != 1836377
        or not cosim["run_a_rtl_0ns"].get("sw_rst_pinhole_recovery_ok")
        or not cosim["run_a_rtl_0ns"].get("sleep_pull_sel1_0x07_pd_p13_ok")
        or not cosim["run_a_rtl_0ns"].get("wake_pull_sel1_0x0f_pu_p13_ok")
        or cosim["run_a_rtl_0ns"].get("p13_float_errors") != 0
        or not cosim["run_a_rtl_0ns"].get("silent_c5_sleep_ok")
        or not cosim["run_b_gls_sg13cmos5l_0ns"].get("sleep_pull_sel1_0x07_pd_p13_ok")
        or not cosim["run_b_gls_sg13cmos5l_0ns"].get("wake_pull_sel1_0x0f_pu_p13_ok")
        or cosim["run_b_gls_sg13cmos5l_0ns"].get("p13_float_errors") != 0
        or not cosim["run_b_gls_sg13cmos5l_0ns"].get("silent_c5_sleep_ok")
        or not cosim["run_c_gls_sg13cmos5l_timing_stress"].get("sleep_pull_sel1_0x07_pd_p13_ok")
        or not cosim["run_c_gls_sg13cmos5l_timing_stress"].get("wake_pull_sel1_0x0f_pu_p13_ok")
        or cosim["run_c_gls_sg13cmos5l_timing_stress"].get("p13_float_errors") != 0
        or not cosim["run_c_gls_sg13cmos5l_timing_stress"].get("silent_c5_sleep_ok")
        or abs(float(cosim["run_a_rtl_0ns"].get("ytt_stop_runt_pulse_ns", 0)) - 7.0) > 0.1
        or cosim["run_a_rtl_0ns"].get("ytt_restart_holdoff_cycles") != 256
        or not rund.get("pass")
        or rund.get("total_cycles") != 18595155
        or not rund.get("cold_boot_fout_zero_ok")
        or not rund.get("sleep_axc_a1_a4_zero_ok")
        or not rund.get("sleep_rx8130_fout_off_ok")
        or not rund.get("sleep_pull_sel1_0x07_pd_p13_ok")
        or not rund.get("wake_pull_sel1_0x0f_pu_p13_ok")
        or rund.get("p13_float_errors") != 0
        or not rund.get("silent_c5_sleep_ok")
        or not rund.get("sw_rst_pinhole_recovery_ok")
        or not rk_cl.get("r1r8b_h1_hirose_dm3nw_nc_sd_cd_polarity_verified_across_all_4_runs")
        or not rk_cl.get("r1r8c_h1_r2k8c_m1_pcal_p13_pulldown_0x07_sleep_zero_float_and_0x0f_wake_restore_across_all_4_runs")
        or not rk_cl.get("r2k8b_m1_autonomous_silent_c5_210p30ua_deep_sleep_across_all_4_runs")
        or abs(float(rund.get("ytt_stop_runt_pulse_ns", 0)) - 7.0) > 0.1
        or rund.get("ytt_restart_holdoff_cycles") != 256
        or not rund.get("pcal6416a_agile_latch_ok")
        or not rund.get("rx8130ce_0x32_fout32k_ok")
        or not rund.get("touch_int_ui2_direct_ok")
        or rund.get("ytt_clk_toggles_while_asleep") != 0
        or not rund.get("ytt_post_wake_strobe_rearm_ok")
        or not rund.get("ceiling_1p75m_straddle_nak_ok")
        or not rund.get("underflow_attack_nak_ok")
        or rund.get("sd_premature_cs_deassert_errors") != 0
        or rund.get("touch_rst_backfeed_errors") != 0
        or not rund.get("sleep_touch_rst_low")
        or rund.get("sd1_bus_contention_errors") != 0
        or not rund.get("u_epd_buf_ioff_wake_verified")
        or not rund.get("c5_burst256_psram_ok")
        or not rund.get("cw2017_batinfo80_unified_ok")
    ):
        mismatches.append("B2 4/4 Dec-24 4x2 co-sim (1,836,377 cyc RTL/GLS/stress + 18,595,155 cyc silent-C5 Run D on 20,244 B prod FW SHA 3af49a41..., slp_pd_p13=1, wake_pu_p13=1, p13_float_err=0, silent_c5_sleep_ok=1) mismatch")

    return {
        "check": "board2_contract_vs_netlist",
        "pass": len(mismatches) == 0,
        "netlist_sha256": nl_sha256,
        "u_tt_pins_checked": checked_tt,
        "c5_pins_checked": checked_c5,
        "pcal6416a_pins_checked": checked_pcal,
        "gerber_polygon_netlist_pass": drc["gerber_readback"]["gerber_netlist"]["pass"],
        "ipc_d_356a_verified": True,
        "bom_pcba_lines": len(pcba_rows),
        "panel_tabs": len(panel.get("mouse_bite_tabs", [])),
        "panel_min_tab_clearance_mm": panel.get("min_tab_forbidden_clearance_mm"),
        "c5_suites_passed": c5_hm.get("suites_passed"),
        "cosim_rtl_gls_cycles": cosim["run_a_rtl_0ns"]["total_cycles"],
        "cosim_run_d_prod_fw_cycles": rund.get("total_cycles"),
        "mismatches": mismatches,
    }


def check_board2_contract_vs_c5_header(contract: Dict[str, Any], hdr_text: str) -> Dict[str, Any]:
    mismatches: List[str] = []
    b2_c = contract["board_2_ttink_x4p_rev_e"]

    c5_gpios = {
        int(m.group(2)): m.group(1)
        for m in re.finditer(r"#define\s+(C5_GPIO_\w+)\s+(\d+)u\b", hdr_text)
    }

    expected_gpio_macros = {
        0: "C5_GPIO_XTAL_32K_P",
        1: "C5_GPIO_SD_BUS_SEL",
        2: "C5_GPIO_JTAG_TMS",
        3: "C5_GPIO_JTAG_TDI",
        4: "C5_GPIO_JTAG_TCK",
        5: "C5_GPIO_JTAG_TDO",
        6: "C5_GPIO_TT_SEL_INC",
        7: "C5_GPIO_UART0_CTS",
        8: "C5_GPIO_FL_COOL_PWM",
        9: "C5_GPIO_FL_WARM_PWM",
        10: "C5_GPIO_SD_CS_N",
        11: "C5_GPIO_UART0_TX",
        12: "C5_GPIO_UART0_RX",
        13: "C5_GPIO_USB_DN",
        14: "C5_GPIO_USB_DP",
        15: "C5_GPIO_WAKE_TT_N",
        23: "C5_GPIO_TT_SEL_RST",
        24: "C5_GPIO_TT_LATCH_CLK",
        25: "C5_GPIO_SD_CLK_ENA_D",
        26: "C5_GPIO_SD_MOSI_RST_D",
        27: "C5_GPIO_SD_MISO",
        28: "C5_GPIO_BOOT_N",
    }
    for gpio_num, exp_macro in expected_gpio_macros.items():
        if c5_gpios.get(gpio_num) != exp_macro:
            mismatches.append(f"c5_tt_boot_mux.h GPIO{gpio_num}: got {c5_gpios.get(gpio_num)}, expected {exp_macro}")

    for pin_s, info in b2_c["esp32_c5hf4_qfn48_pins"].items():
        if "gpio" in info:
            g = int(info["gpio"])
            if g not in c5_gpios:
                mismatches.append(f"Contract ESP32-C5 GPIO{g} (pin {pin_s}) missing from c5_tt_boot_mux.h")

    proto = b2_c["uart_bridge_protocol"]
    const_checks = [
        ("C5_XTAL_HZ", str(proto["c5_xtal_hz"])),
        ("C5_LP_SLOW_32K_HZ", "32768"),
        ("C5_TT_UART_DEFAULT_BAUD", str(proto["baud_bps"])),
        ("C5_TT_BOOT_READY_BYTE", proto["boot_ready_byte"]),
        ("C5_PCAL6416A_ADDR", b2_c["u_ioexp_pcal6416a_0x20"]["addr_7bit"]),
        ("C5_RX8130CE_ADDR", contract["shared_system_specs"]["i2c_devices"]["RX8130CE"]["addr_7bit"]),
        ("C5_CMD_BOOK_BURST256", "0x11"),
        ("C5_BRIDGE_BURST256_BYTES", "256"),
        ("C5_CMD_SET_FL_DUAL", "0x12"),
        ("C5_TT_PSRAM_BOOK_ARENA_BASE", "0x00440000"),
        ("C5_TT_PSRAM_BOOK_ARENA_SIZE", "0x001C0000"),
        ("C5_MMIO_LEDC_BASE", "0x60007000"),
        ("C5_MMIO_TIMG0_BASE", "0x60008000"),
        ("C5_MMIO_TIMG1_BASE", "0x60009000"),
        ("C5_MMIO_SYSTIMER_BASE", "0x6000A000"),
        ("C5_MMIO_SPI2_BASE", "0x60081000"),
        ("C5_MMIO_GPIO_BASE", "0x60091000"),
        ("C5_MMIO_PCR_BASE", "0x60096000"),
        ("C5_MMIO_LP_CLKRST_BASE", "0x600B0400"),
        ("C5_MMIO_LP_WDT_BASE", "0x600B1C00"),
        ("C5_SYSTIMER_TICKS_PER_US", "16"),
        ("C5_U0CTS_IN_IDX", "7"),
        ("C5_LEDC_LS_SIG_OUT0_IDX", "0"),
        ("C5_LEDC_LS_SIG_OUT1_IDX", "1"),
        ("C5_WDT_WKEY_VALUE", "0x50D83AA1"),
        ("C5_B2_IDLE_AUTO_OFF_MS", "5000"),
        ("ESP_HOSTED_STATUS_NO_RADIO", "0x13"),
    ]
    for macro, exp in const_checks:
        m = re.search(rf"#define\s+{macro}\s+(0x[0-9A-Fa-f]+|\d+)u", hdr_text)
        if not m or int(m.group(1), 0) != int(exp, 0):
            mismatches.append(f"c5_tt_boot_mux.h {macro} mismatch (expected {exp})")

    m_norad = re.search(r"#define\s+C5_ERR_NO_RADIO\s+(-?\d+)\b", hdr_text)
    if not m_norad or int(m_norad.group(1)) != -19:
        mismatches.append("c5_tt_boot_mux.h C5_ERR_NO_RADIO expected -19")

    for tok in (
        "SN74LVC74ABQAR",
        "SN74AXC4T774RSVR",
        "PCAL6416A",
        "RX8130CE",
        "CW2017BAAD",
        "C5_ESP_HOSTED_IF_PRIV",
        "c5_wdt_early_init",
        "c5_wdt_feed",
        "c5_hal_bind_espidf_radio",
        "C5_UART_REG_UPDATE_BIT",
        "C5_SYSTIMER_UNIT0_OP_REG",
    ):
        if tok not in hdr_text:
            mismatches.append(f"c5_tt_boot_mux.h missing token '{tok}'")

    return {
        "check": "board2_contract_vs_c5_tt_boot_mux_h",
        "pass": len(mismatches) == 0,
        "c5_gpios_checked": len(expected_gpio_macros),
        "constants_checked": len(const_checks),
        "mismatches": mismatches,
    }


def check_board2_contract_vs_tt_fw(
    contract: Dict[str, Any], fw_text: str, fw_name: str, is_prod: bool
) -> Dict[str, Any]:
    mismatches: List[str] = []
    b2_c = contract["board_2_ttink_x4p_rev_e"]
    proto = b2_c["uart_bridge_protocol"]

    if '#include "../common_cw2017_regs.h"' not in fw_text:
        mismatches.append(f"{fw_name} missing unified '#include \"../common_cw2017_regs.h\"'")

    checks = [
        ("UART_BAUD_1MBPS_DIV", str(proto["ttihp27a_baud_div"])),
        ("C5_BOOT_READY_BYTE", proto["boot_ready_byte"]),
        ("C5_CMD_BOOK_BURST256", "0x11"),
        ("I2C_ADDR_PCAL6416A", b2_c["u_ioexp_pcal6416a_0x20"]["addr_7bit"]),
        ("I2C_ADDR_RX8130CE", contract["shared_system_specs"]["i2c_devices"]["RX8130CE"]["addr_7bit"]),
        ("I2C_ADDR_GT911", contract["shared_system_specs"]["i2c_devices"]["GT911"]["addr_7bit"]),
        ("I2C_ADDR_CW2017", contract["shared_system_specs"]["i2c_devices"]["CW2017BAAD"]["addr_7bit"]),
        ("PCAL_REG_IN_LATCH1", "0x45"),
        ("RX8130_REG_EXT", "0x1C"),
        ("RX8130_REG_FLAG", "0x1D"),
        ("PSRAM_BOOK_ARENA_SIZE", "0x001C0000"),
    ]
    for macro, exp in checks:
        m = re.search(rf"#define\s+{macro}\s+(0x[0-9A-Fa-f]+|\d+)u", fw_text)
        if not m or int(m.group(1), 0) != int(exp, 0):
            mismatches.append(f"{fw_name} {macro} mismatch (expected {exp})")

    for forbidden_i2c in ("I2C_ADDR_IOEXP_IN", "I2C_ADDR_PCF8563"):
        if forbidden_i2c in fw_text:
            mismatches.append(f"{fw_name} still defines obsolete Rev J I2C macro '{forbidden_i2c}'")

    bit_checks = [
        ("UO_EPD_DC_N", 0),
        ("UO_SLEEP_STROBE", 1),
        ("UO_I2C_SCL_DRV", 2),
        ("UO_I2C_SDA_DRV", 3),
        ("UI_EPD_BUSY_BIT", 0),
        ("UI_I2C_SDA_BIT", 1),
        ("UI_TOUCH_INT_BIT", 2),
        ("UI_WAKE_INT_N_BIT", 3),
        ("UI_FAULT_IN_BIT", 5),
        ("PCAL_P0_PERIPH_EN", 0),
        ("PCAL_P0_SD_EN", 1),
        ("PCAL_P0_TOUCH_EN", 2),
        ("PCAL_P0_WIFI_EN", 3),
        ("PCAL_P0_EPD_RST_N", 4),
        ("PCAL_P0_TOUCH_RST_N", 5),
        ("PCAL_P0_FL_MUX_SEL", 6),
        ("PCAL_P0_FL_BOOST_EN", 7),
        ("PCAL_P1_BTN_UP_N", 0),
        ("PCAL_P1_BTN_DN_N", 1),
        ("PCAL_P1_BTN_PWR_N", 2),
        ("PCAL_P1_SD_CD_N", 3),
        ("PCAL_P1_CHG_STAT1_N", 4),
        ("PCAL_P1_CW_ALRT_N", 5),
        ("PCAL_P1_RTC_IRQ_N", 6),
        ("PCAL_P1_C5_WAKE_N", 7),
    ]
    for macro, exp_bit in bit_checks:
        m = re.search(rf"#define\s+{macro}\s+\(1u\s*<<\s*(\d+)\)", fw_text)
        if not m or int(m.group(1)) != exp_bit:
            mismatches.append(f"{fw_name} {macro} expected bit {exp_bit}")

    if "UO_SPI_DEV_SEL_SD" not in fw_text or "BIO9_BIT" not in fw_text:
        mismatches.append(f"{fw_name} missing UO_SPI_DEV_SEL_SD -> BIO9_BIT")
    if "UO_UART_RTS_N" not in fw_text or "BIO10_BIT" not in fw_text:
        mismatches.append(f"{fw_name} missing UO_UART_RTS_N -> BIO10_BIT (K6)")
    if not re.search(r"#define\s+TTINK_HAS_QADC_ASSIST\s+0\b", fw_text):
        mismatches.append(f"{fw_name} missing P12 '#define TTINK_HAS_QADC_ASSIST 0'")
    if "1G19" not in fw_text or "PSRAM_BOOK_ARENA_BASE" not in fw_text:
        mismatches.append(f"{fw_name} missing 74LVC1G19 or PSRAM_BOOK_ARENA_BASE sync")
    # R1R8b-H1 & R1R8c-H1/R2K8c-M1: Hirose DM3NW-SF-PEJ NC SD_CD polarity (1=inserted, 0=empty) & sleep PULL_SEL1=0x07u (P1_3 PD) / PULL_EN1=0x0Fu always enabled / wake PULL_SEL1=0x0Fu
    if "DM3NW" not in fw_text or not re.search(r"&\s*PCAL_P1_SD_CD_N\)\s*==\s*0u", fw_text):
        mismatches.append(f"{fw_name} missing Hirose DM3NW NC SD_CD polarity check ((... & PCAL_P1_SD_CD_N) == 0u -> empty)")
    if (
        not re.search(r"PCAL_REG_PULL_SEL1\s*,\s*0x07u", fw_text)
        or not re.search(r"PCAL_REG_PULL_SEL1\s*,\s*0x0Fu", fw_text)
        or not re.search(r"PCAL_REG_PULL_EN1\s*,\s*0x0Fu", fw_text)
        or re.search(r"PCAL_REG_PULL_EN1\s*,\s*0x07u", fw_text)
    ):
        mismatches.append(f"{fw_name} missing R1R8c-H1/R2K8c-M1 sleep PCAL_REG_PULL_SEL1=0x07u (PULL_EN1=0x0Fu always enabled, never 0x07u) and wake restore 0x0Fu")
    if is_prod:
        for req_tok in (
            "enter_wfe_deep_sleep_and_wake",
            "UO_SLEEP_STROBE",
            "gt911_strap_0x5d_and_init",
            "EPD_MODE_HALF",
            "EPD_MODE_FAST",
            "EPD_MODE_GRAY4",
            "PSRAM_ATKINSON_ERR0",
            "PSRAM_BOOKMARK_SLOT",
            "FAT32_MAX_CHAIN_STEP",
            "CW2017_REG_MODE_CONFIG",
            "CW2017_CONFIG_UPDATE_FLG",
        ):
            if req_tok not in fw_text:
                mismatches.append(f"{fw_name} missing complete e-reader driver token '{req_tok}'")

    return {
        "check": f"board2_contract_vs_{fw_name.replace('.', '_')}",
        "pass": len(mismatches) == 0,
        "constants_checked": len(checks),
        "bitmasks_checked": len(bit_checks) + 1,
        "mismatches": mismatches,
    }


def check_testing_plan_vs_netlists(
    md_text: str, b1_nl: Dict[str, Any], b2_nl: Dict[str, Any]
) -> Dict[str, Any]:
    mismatches: List[str] = []

    b1_tps = {c["ref"]: c for c in b1_nl["components"] if c["ref"].startswith("TP_")}
    b2_tps = {c["ref"]: c for c in b2_nl["components"] if c["ref"].startswith("TP_")}
    all_valid_tps = set(b1_tps.keys()) | set(b2_tps.keys())

    # 1. Extract Section 5.1A (Board 1) and Section 5.1B (Board 2) tables
    s51a_m = re.search(r"### 5\.1A .*?\n(.*?)\n### 5\.1B ", md_text, re.S)
    s51b_m = re.search(r"### 5\.1B .*?\n(.*?)\n### 5\.2 ", md_text, re.S)
    if not s51a_m or not s51b_m:
        mismatches.append("TESTING_PLAN.md missing Section 5.1A or 5.1B tables")
        return {"check": "testing_plan_vs_netlists", "pass": False, "mismatches": mismatches}

    row_re = re.compile(
        r"^\|\s*`(TP_[A-Z0-9_]+)`\s*\|\s*`([^`]+)`\s*\|\s*`([0-9.]+)`\s*\|\s*`([0-9.]+)`\s*\|\s*`([^`]+)`\s*\|\s*`([0-9.]+)`\s*\|"
    )

    def audit_section_table(sec_name: str, sec_text: str, nl_tps: Dict[str, Any]) -> Tuple[int, float]:
        seen: Set[str] = set()
        max_err = 0.0
        for line in sec_text.splitlines():
            m = row_re.match(line.strip())
            if not m:
                continue
            ref, net, xs, ys, lay, ds = m.groups()
            x, y, dia = float(xs), float(ys), float(ds)
            seen.add(ref)
            if ref not in nl_tps:
                mismatches.append(f"{sec_name}: unknown TP '{ref}'")
                continue
            comp = nl_tps[ref]
            pl = comp["placement"]
            act_net = comp["pins"][0]["net"]
            if net != act_net:
                mismatches.append(f"{sec_name} {ref}: net={net} != netlist {act_net}")
            if lay != pl["layer"]:
                mismatches.append(f"{sec_name} {ref}: layer={lay} != netlist {pl['layer']}")
            dx = abs(x - float(pl["x"]))
            dy = abs(y - float(pl["y"]))
            dd = abs(dia - float(pl["body_w"]))
            max_err = max(max_err, dx, dy, dd)
            if dx > COORD_TOL_MM or dy > COORD_TOL_MM:
                mismatches.append(
                    f"{sec_name} {ref}: ({x:.2f}, {y:.2f}) vs netlist ({pl['x']:.2f}, {pl['y']:.2f})"
                )
            if dd > COORD_TOL_MM:
                mismatches.append(f"{sec_name} {ref}: dia={dia:.2f} vs netlist {pl['body_w']:.2f}")
        missing = sorted(set(nl_tps.keys()) - seen)
        if missing:
            mismatches.append(f"{sec_name}: missing TPs from table: {missing}")
        return len(seen), max_err

    b1_cnt, b1_max_err = audit_section_table("5.1A(BaoInk)", s51a_m.group(1), b1_tps)
    b2_cnt, b2_max_err = audit_section_table("5.1B(TTInk)", s51b_m.group(1), b2_tps)

    if b1_cnt != 24:
        mismatches.append(f"5.1A(BaoInk): expected 24 Rev K TPs, found {b1_cnt}")
    if b2_cnt != 22:
        mismatches.append(f"5.1B(TTInk): expected 22 Rev K Round-8b TPs, found {b2_cnt}")
    if b1_max_err > 1e-6 or b2_max_err > 1e-6:
        mismatches.append(f"TP coordinate drift exceeds 0.000000 mm target: B1={b1_max_err:.6f} mm, B2={b2_max_err:.6f} mm")

    # 2. Verify J_DBG & J_C5_JTAG center coordinates in 5.1A / 5.1B
    def check_hdr_coord(sec_name: str, sec_text: str, nl: Dict[str, Any], ref: str) -> None:
        comp = next(c for c in nl["components"] if c["ref"] == ref)
        pl = comp["placement"]
        m = re.search(rf"`{ref}`.*?center `\(([0-9.]+),\s*([0-9.]+)\) mm`", sec_text)
        if not m:
            mismatches.append(f"{sec_name}: missing center coordinate for {ref}")
            return
        x, y = float(m.group(1)), float(m.group(2))
        if abs(x - float(pl["x"])) > COORD_TOL_MM or abs(y - float(pl["y"])) > COORD_TOL_MM:
            mismatches.append(f"{sec_name} {ref}: ({x:.2f}, {y:.2f}) vs netlist ({pl['x']:.2f}, {pl['y']:.2f})")

    check_hdr_coord("5.1A(BaoInk)", s51a_m.group(1), b1_nl, "J_DBG")
    check_hdr_coord("5.1B(TTInk)", s51b_m.group(1), b2_nl, "J_DBG")
    check_hdr_coord("5.1B(TTInk)", s51b_m.group(1), b2_nl, "J_C5_JTAG")

    # 3. Verify EVERY inline TP_* reference across the ENTIRE TESTING_PLAN.md exists!
    inline_tps = set(re.findall(r"\bTP_[A-Z0-9_]+\b", md_text))
    unknown_inline = sorted(tp for tp in inline_tps if tp not in all_valid_tps)
    if unknown_inline:
        mismatches.append(f"TESTING_PLAN.md cites non-existent TP names: {unknown_inline}")

    # 4. Verify EVERY inline `TP_xxx` `(x, y)` coordinate citation matches at least one board's netlist <= 0.01 mm
    inline_coord_hits = 0
    for m in re.finditer(r"`(TP_[A-Z0-9_]+)`\s*`\(([0-9.]+),\s*([0-9.]+)\)`", md_text):
        ref, xs, ys = m.group(1), float(m.group(2)), float(m.group(3))
        inline_coord_hits += 1
        matched = False
        for nl_tps in (b1_tps, b2_tps):
            if ref in nl_tps:
                pl = nl_tps[ref]["placement"]
                if abs(xs - float(pl["x"])) <= COORD_TOL_MM and abs(ys - float(pl["y"])) <= COORD_TOL_MM:
                    matched = True
        if not matched:
            mismatches.append(f"Inline coord mismatch for {ref} ({xs:.2f}, {ys:.2f})")

    # 5. Verify required Rev K Round-8b hardware, Stage-A/B valid-slot Boot, R1-L29 public dev.key disclosure, per-board C5 binaries, Dec-24 4x2 Run D co-sim, unified CW2017, R1-M25, R2K8-H2, and D1-D7 tokens appear in TESTING_PLAN.md
    required_rev_k_tokens = (
        "Rev K",
        "6ea0170a4056283d3661874cf94850420b3cdec98d6d17cb722642dbb836f36c",
        "e7d0861a232e95cfb8ba40142670ec88193e0b1d802acc439b07ad7c29877b17",
        "c6ba784b",
        "bac6424f",
        "1,424",
        "1,594",
        "PRE-SILICON_ATE_SEQUENCER_HARNESS_SELF_TEST (requires VISA/PySerial bench instrument adapter for physical DVT hardware measurements)",
        "Green LPI",
        "554/554",
        "640/640",
        "589",
        "606",
        "3.0562 mm",
        "QFN_TT_IHP_REV25A",
        "U_TT-SDF",
        "PCAL6416AHF,128",
        "0x19",
        "RX8130CE",
        "0x32",
        "SN74LVC1G74DCUR",
        "SN74AUP1G17DBVR",
        "R_YTT_BYP",
        "Y_TT_CLR_N",
        "210.30 µA",
        "4,187.75 µA",
        "21.82 mA",
        "24 Ω",
        "C32949",
        "R_LVL_TX_SER",
        "R_LVL_URX_SER",
        "R_WIFI_DEF_PU",
        "R_PCAL_WEN_SER",
        "Q_PROG_WEN",
        "TP_WIFI_SW_ON",
        "R2K8-H2",
        "453 kΩ",
        "SOD-123F",
        "SN74AXC4T774RSVR",
        "TPS22919DCKR",
        "EVQP7A01P",
        "Q22FA12800150",
        "X1A0000610006",
        "ESP32-C5HF4-V1.2",
        "0603L150SLYR",
        "LQG15HS2N4S02D",
        "LQG15HS1N5S02D",
        "Q_I2C_TCH",
        "R_C5_TX_DAMP",
        "C_EPDBUF",
        "R_CS2_PU",
        "CONSIGNED_YES",
        "IPC-D-356A",
        "SN74LVC1G125DCKR",
        "74LVC1G19GW,125",
        "SG-210STF 48.0000MS3",
        "2N7002K-T1-GE3",
        "PESD5V0S1UL,315",
        "common_cw2017_regs.h",
        "CW2017_REG_MODE_CONFIG",
        "CW2017_CONFIG_UPDATE_FLG",
        "bao_boot0_rom.bin",
        "0x6006_0000..0x6006_7FFF",
        "0x6006_0300",
        "0x6006_0400",
        "0x6006_8000",
        "0x6006_8300",
        "0x6006_8400",
        "0x6016_0000",
        "0x6016_0020",
        "SignatureInFlash",
        "Ed25519ph",
        "yumyBao3",
        "0x3000006F",
        "bao_rram_write_32b_staged",
        "VexRiscvAxi4",
        "BAO_STAGE_A_SIGN_KEY_FILE",
        "BAO_STAGE_B_SIGN_KEY_FILE",
        "--dev-sim-keys",
        "1c9beae3",
        "R1-L29",
        "devkey/dev.key",
        "engineering bring-up integrity rather than cryptographic authenticity",
        "x4p1",
        "DFU_DNLOAD",
        "BHND",
        "30,800 B",
        "795a9ffe",
        "68,572 B",
        "d904d281",
        "f0a40dd8",
        "3d595cf7",
        "177/177",
        "23/23",
        "c5_2nd_stage_bootloader.bin",
        "0x2000",
        "1,136 B",
        "e1136bcd",
        "partition_table.bin",
        "0x8000",
        "3,072 B",
        "7f00b6c0",
        "c5_companion_firmware.bin",
        "c5_companion_b2_ttink.bin",
        "c5_companion_b1_baoink.bin",
        "0x10000",
        "11,792 B",
        "e4b0eb7d",
        "5,024 B",
        "73fc8dd4",
        "flash_args",
        "flash_args_b1",
        "0x0017",
        "0x60007000",
        "LEDC_LS_SIG_OUT0",
        "UART_REG_UPDATE",
        "SYSTIMER",
        "be3962c1",
        "0x50D83AA1",
        "C5_ERR_NO_RADIO",
        "c5_hal_espidf_radio.c",
        "21/21",
        "1.75 MiB",
        "0x001C0000",
        "0x0060_0000",
        "V1_C5_NO6",
        "657",
        "1,836,377",
        "18,595,155",
        "20,244 B",
        "310/512 B",
        "3af49a41",
        "69145500",
        "02af3923",
        "DM3NW-SF-PEJ",
        "PULL_SEL1",
        "PULL_EN1",
        "0x07u",
        "INT_MASK1",
        "0x08u",
        "C5_CMD_PREPARE_OFF",
        "5,000 ms",
        "R2K8b-M1",
        "R2K8b-L3",
        "silent_c5_sleep_ok",
        "slp_pd_p13",
        "wake_pu_p13",
        "p13_float_err",
        "monitor-only",
        "uflow_nak",
        "sd_cs_err",
        "touch_rst_err",
        "2.467 mm",
        "2.400 mm",
        "116 PASS",
        "LAY-05",
        "D1",
        "D2",
        "D3",
        "D4",
        "D5",
        "D6",
        "D7",
    )
    for rtok in required_rev_k_tokens:
        if rtok not in md_text:
            mismatches.append(f"TESTING_PLAN.md missing required Rev K Round-8b token: '{rtok}'")

    # 6. Verify ZERO stale pre-Round-8d Rev K / Rev J hashes, binary sizes, removed footprints, or stale titles remain
    stale_tokens = (
        # Stale Round-8c firmware/sleep-pull tokens superseded in Round-8d (R1R8c-H1/R2K8c-M1)
        "1,804,952",
        "20,130,305",
        "e0b3f6aa",
        "8fd83339",
        "PULL_EN1 = 0x07",
        "PULL_EN1=0x07",
        "slp_pull07",
        "wake_pull0f",
        # Stale Round-8b firmware tokens superseded in Round-8c
        "52ed0098",
        "97462381",
        "11,376 B",
        "337a1d62",
        "c654d342",
        "34536ec5",
        "96789adf",
        "20/20` ASan",
        "20/20` C5",
        "20/20 ASan",
        "1,786,205",
        "19,245,216",
        "20,116 B",
        "dcd66de7",
        "6098afd8",
        # Stale Round-8a Rev K tokens superseded in Round-8b
        "c23afaf8afd1da3a34a66dad7ff825ebbdc4f5072de07e7bff3014a344f4e7aa",
        "087de7c69fba6c6fb2d053837f3cf6a41dbac5299f13ab210fc0bdf76305501b",
        "30b00f2c",
        "7ee8646a",
        "545/545",
        "637/637",
        "638` total drills",
        "641` PTH holes",
        "115 PASS",
        "a159f3dd",
        "702cac55",
        "18/18` ASan",
        "18/18` C5",
        "1,450,429",
        "18,500,364",
        "f3f9b266",
        "C_BOOT_OR",
        "D_WIFI_OR1",
        "150 Ω` QOD",
        "SOD-323` Schottkys",
        "~42 V` reverse swing",
        "869.75 µA",
        "520.0 µA",
        # Stale Rev J tokens superseded in Rev K
        "BaoInk-X4P Rev J",
        "TTInk-X4P Rev J",
        "REV J",
        "d18198004596401ab442c3898b3bd9a2656089db83fe8e7051177a2ba1402e26",
        "bb313f0212411d6c9546b705276571af8f422361b2278422bb63a6acae9df06c",
        "7b2240e9",
        "39a22bbd",
        "29,216 B",
        "f43a64e6",
        "65,532 B",
        "b9ad64cb",
        "22/22` ASan",
        "11,824 B",
        "14e8453e",
        "15/15` ASan",
        "15/15` C5",
        "19,090 B",
        "d2589b93",
        "1,127,507",
        "18,234,788",
        "0x00380000",
        "0x007C_0000",
        "3.5 MiB",
        "503/503",
        "618/618",
        "X322548MSB4SI",
        "U_IOEXP_IN",
        "Q_WIFI_ISO2",
        "R_WIFI_ISO_",
        # Stale Round-7b tokens superseded in Round-7c
        "vendor-signed",
        "Vendor-Signed",
        "pmpcfg0",
        "pmpaddr0",
        "0x00008D80",
        "bao_boot0_lock_stage_a_pmp",
        "28,792 B",
        "28,792B",
        "97c4a1a7",
        "7f05a57b",
        "65,420 B",
        "65,420B",
        "7bb9db97",
        "f152784c",
        "178/178",
        "BAO_HSM_KEY_FILE",
        # Stale pre-Round-7b firmware tokens
        "0x6006_7F00",
        "0x60067F00",
        "0x4002_00F0",
        "0x400200F0",
        "BAO_RRAM_WRLOCK_CFG",
        "ae45b4b3",
        "65,228 B",
        "65,228B",
        "68a48d0a",
        "0x0000007B",
        "174/174",
        "17/17",
        "10,984 B",
        "10,984B",
        "dffbe837",
        "13/13",
        "0x60019000",
        "0x6007024c",
        # Stale Rev I tokens superseded in Rev J/K
        "Rev I",
        "REV I",
        "0x6005_0000",
        "0x60050000",
        "f03e4ebed6f86370c323b56ec4462831e32e24a4b25fecdf2565fcd06be58c75",
        "85cc87812ee9a9f76227e44ddc19ddbfdf5db5f9139e414d7a63a7b8507f85f7",
        "510/510",
        "625/625",
        "603` total drills",
        "629` PTH holes",
        "24,896 B",
        "24,896B",
        "960e785f",
        "65,860 B",
        "65,860B",
        "f58a2308",
        "0x0000003B",
        "12/12",
        "10,278 B",
        "167/167",
        "848,069",
        "17,040,218",
        "19,354 B",
        "19,354B",
        "9ef4173b",
        "476/512 B",
        # Stale Rev H tokens superseded in Rev I/J/K
        "Rev H",
        "REV H",
        "2b0cf7b723576d9d88682a77e4c13094f1f53144d705436fe195565e45535215",
        "714f40cba878de93e7f847520a7fb4346d40bb0b06e4c3f3d1aae46d8242dc53",
        "451/451",
        "592/592",
        "0603L100SLYR",
        "C207017",
        "DNP_CLIENT_SUPPLIED",
        "52,848 B",
        "fc42cffe",
        "d75a9801",
        "0x0000001B",
        "0x77A97869",
        "0x1CB8594C",
        "14/14",
        "10/10` ASan",
        "887,913",
        "17,458 B",
        "3.529 mm",
        "536` total drills",
        "596` PTH",
        "$25.30",
        "$58.61",
        # Legacy pre-Rev H tokens
        "Rev G",
        "REV G",
        "TPS61040DDCR",
        "Si1308EDL",
        "49.65 µA",
        "Z_WC = 5.950 mm",
        "CGB2A1X5R1C105K033BC",
        "BAT54WS",
        "Rev F.1",
        "Rev F.2",
        "TPS22918DBVR",
        "TPS22918",
        "TLV3501AIDBVR",
        "TLV3501",
        "SN74LVC2G74DCUR",
        "SN74LVC2G74",
        "SN74LVC2G32DCUR",
        "SN74LVC2G32",
        "U_SEL_INV",
        "SN74LVC1G04DPWR",
        "SN74LVC1G125DPWR",
        "SN74LVC1G19DCKR",
        "JP_RESE",
        "R_ESE_UC",
        "R_TS_BIAS",
        "J_TT_BREAKOUT",
        "R_DAC1",
        "R_DAC2",
        "C_DAC1",
        "C_DAC2",
        "Q_VSENSE_LS",
        "Q_VBAT_SENSE",
        "U_TTLATCH_ENA",
        "U_TTLATCH_RST",
        "D_WAKE_AO",
        "R_WMS_0R",
        "R_BS1_0R",
        "C_WIFI_PA_HF",
        "R_B33_PG",
    )
    stale_hits = [tok for tok in stale_tokens if tok in md_text]
    for rx_tok in ("C_RF2G_S", "C_RF5G_S"):
        if re.search(rf"\b{rx_tok}\b", md_text):
            stale_hits.append(rx_tok)
    for tok in stale_hits:
        mismatches.append(f"TESTING_PLAN.md contains stale pre-Rev K token: '{tok}'")

    return {
        "check": "testing_plan_vs_netlists",
        "pass": len(mismatches) == 0,
        "board1_tps_verified": b1_cnt,
        "board1_max_coord_err_mm": round(b1_max_err, 6),
        "board2_tps_verified": b2_cnt,
        "board2_max_coord_err_mm": round(b2_max_err, 6),
        "unique_inline_tp_refs_checked": len(inline_tps),
        "inline_tp_coords_checked": inline_coord_hits,
        "stale_pre_rev_k_tokens_found": len(stale_hits),
        "coord_tolerance_mm": COORD_TOL_MM,
        "mismatches": mismatches,
    }



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
