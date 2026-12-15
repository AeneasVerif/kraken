#!/usr/bin/env python3
"""
SiGeLink-Ultra Automated Doc <-> RTL <-> CDL <-> Eval-PCB Consistency & Mutation Gate
=====================================================================================
Mechanically parses the authoritative Verilog RTL, top-level LVS CDLs (when
generated on disk) or committed <=100 KiB signoff JSONs + LEFs + strip CDLs +
assembly builder (in fresh STAGING_FILES-only checkouts prior to `--layout`),
analog strip layout generator (`optA_strip.py`), KiCad 8 ERC & bring-up signoff
JSONs (`kicad_erc_report.json`, `eval_pcb_and_bringup_signoff.json`), and
portable evaluation handbook (`docs/tt_2x2_eval_board_design.md`) to enforce
100% agreement on:
  - Exact SPI IDs (0x22C2 / 0x22C4 / 0x5A3C) & alive echo (0xA55A)
  - Exact Option A & Option B CSR table address rows (0x00..0x19, 0x7F;
    verifying 0x05 absent in OptA, 0x0A/0x0B BER, 0x18/0x19 rx_bit_cnt, 0x09[4] ber_latch)
  - Exact port counts across EVERY mention (54 OptA, 45 OptB, 28 MPW) & 0 rogue ports
  - Exact ua[0..7] 3-way pin mapping (optA_strip.py == top CDL/LEF == doc)
  - Exact 8:1 ATEST decode rows (000..111) across section 1.3 and bring-up text
  - Exact VCO divider chains (/128 -> /4 -> /512) and frequency-counter formulas
    (f_ref * fcnt / 2 OptA 256 cycles; f_ref * fcnt / 4 OptB 512 cycles)
  - Exact hardware-bounded VDPWR (1.080-1.306 V, open-pot 1.317 V <= 1.320 V,
    10.8k / 2.37k, fixed 12.0k) & VAPWR (2.940-3.273 V, open-pot 3.297 V <= 3.300 V,
    29.4k / 3.57k, fixed 33.0k) matching kicad_erc_report.json (255 BOM, 802 pins,
    0/141 single-pin nets, 25/25 Carrier DRC), combo_adapter_erc/drc (97 BOM, 278 pins,
    0/63 nets, 33/33 Combo DRC), and azonenberg/pcb-checklist (132/132, FAIL=0, 8/8 muts)
  - Exact PSRR Test 9a direct passive Kelvin ua[5] method + VNA ground-loop isolation
    (banning flawed 2*(S21_LDO - S21_REF) subtraction) & ua[4] <= 1.250 V ceiling
  - Exact divided phase-noise wideband aliasing (-10 log10 N vs close-in -20 log10 N)
    and 450 Ohm TT mux ideal 0 dB-NF thermal ceiling (~-164.5 dBc/Hz)
  - Built-in `--run-mutation-tests` self-test asserting 7/7 distinct realistic
    in-memory document mutations are caught.

Outputs:
  sim/results/doc_rtl_cdl_consistency.json (`all_checks_pass: true`, `0 NaN`)
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

REQUIRED_FILES = {
    "rtl_opta": ROOT / "rtl/tt_um_sigelink_canary_2x2_compact.v",
    "rtl_optb": ROOT / "rtl/tt_um_sigelink_2x2_canary.v",
    "rtl_mpw": ROOT / "rtl/sg13g2_serdes_digital_v3_1.v",
    "rtl_mash": ROOT / "rtl/sg13g2_fracn_mash_pll.v",
    "strip_opta": ROOT / "layout/tt_canary_analog/optA_strip.py",
    "strip_cdl_opta": ROOT / "layout/tt_canary_analog/tt_canary_optA_2x2_analog.cdl",
    "strip_cdl_optb": ROOT / "layout/tt_canary_analog/tt_canary_optB_4x2_analog.cdl",
    "lef_opta": ROOT / "layout/top_assemblies/tt_um_sigelink_analog_2x2_top.lef",
    "lef_optb": ROOT / "layout/top_assemblies/tt_um_sigelink_digital_4x2_top.lef",
    "tt_builder": ROOT / "layout/top_assemblies/build_tt_top_assemblies.py",
    "tt_signoff": ROOT / "layout/top_assemblies/tt_top_assemblies_signoff.json",
    "mpw_signoff": ROOT / "layout/top_assemblies/mpw_top_signoff.json",
    "kicad_erc": ROOT / "eval_pcb/sigelink_eval_carrier/kicad_erc_report.json",
    "carrier_drc": ROOT / "eval_pcb/sigelink_eval_carrier/carrier_pcb_drc_report.json",
    "combo_erc": ROOT / "eval_pcb/sigelink_combo_adapter/combo_adapter_erc_report.json",
    "combo_drc": ROOT / "eval_pcb/sigelink_combo_adapter/combo_pcb_drc_report.json",
    "azonenberg_checklist": ROOT / "sim/results/azonenberg_pcb_checklist_signoff.json",
    "eval_signoff": ROOT / "sim/results/eval_pcb_and_bringup_signoff.json",
    "doc_portable": ROOT / "docs/tt_2x2_eval_board_design.md",
}
OPTIONAL_FULL_CDLS = {
    "cdl_opta": ROOT / "layout/top_assemblies/tt_um_sigelink_analog_2x2_top.cdl",
    "cdl_optb": ROOT / "layout/top_assemblies/tt_um_sigelink_digital_4x2_top.cdl",
    "cdl_mpw": ROOT / "layout/top_assemblies/sigelink_ultra_mpw_top.cdl",
}
OUT_JSON = ROOT / "sim/results/doc_rtl_cdl_consistency.json"
MAX_FILE_BYTES = 100 * 1024  # 100 KiB
SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_rtl_canary(path: Path) -> dict:
    txt = path.read_text()
    m_mod = re.search(r"\bmodule\s+(\w+)\s*\(", txt)
    m_def = re.search(r"default\s*:\s*spi_tx_shift\s*<=\s*16'h([0-9A-Fa-f]{4})\s*;", txt)
    m_7f = re.search(r"7'h7F\s*:\s*spi_tx_shift\s*<=\s*16'h([0-9A-Fa-f]{4})\s*;", txt)

    m_case = re.search(r"case\s*\(\s*spi_frame\[6:0\]\s*\)(.*?)endcase", txt, re.S)
    rd_addrs = sorted(
        {f"0x{a.upper()}" for a in re.findall(r"7'h([0-9A-Fa-f]{2})\b", m_case.group(1))}
    ) if m_case else []

    m_vcnt = re.search(r"reg\s*\[(\d+):0\]\s*vco_cnt_q\s*;", txt)
    vcnt_bits = int(m_vcnt.group(1)) + 1 if m_vcnt else 0
    m_gclr = re.search(r"if\s*\(\s*fc_gate\s*<\s*\d+'d(\d+)\s*\)", txt)
    m_gen = re.search(r"else\s+if\s*\(\s*fc_gate\s*<\s*\d+'d(\d+)\s*\)", txt)
    gate_cycles = (int(m_gen.group(1)) - int(m_gclr.group(1))) if (m_gclr and m_gen) else 0

    has_pre4 = bool(re.search(r"reg\s*\[1:0\]\s*vco_pre4\s*;", txt))
    m_uo = re.search(r"assign\s+uo_out\s*=\s*\{([^}]+)\}\s*;", txt)
    uo_items = [s.strip() for s in m_uo.group(1).split(",")] if m_uo else []
    uo_bit3 = uo_items[-4] if len(uo_items) >= 4 else ""

    glitch_free_spi = bool(re.search(r"wire\s+spi_sclk\s*=\s*ui_in\[0\]\s*;", txt)) and (
        "ui_in[0] & ena" not in txt
    )
    os_reset_zero = bool(re.search(r"rx_os_dac_cfg\s*<=\s*6'd0\s*;", txt))
    has_rx_os_sign = bool(re.search(r"assign\s+rx_os_sign\s*=\s*rx_os_dac_cfg\[5\]\s*;", txt))

    m_ber_live = re.search(r"wire\s*\[(\d+):0\]\s*ber_live_w\b", txt)
    ber_bits = int(m_ber_live.group(1)) + 1 if m_ber_live else 0
    m_rx_bit = re.search(r"wire\s*\[(\d+):0\]\s*rx_bit_(?:live|snap)_w\b", txt)
    rx_bit_bits = int(m_rx_bit.group(1)) + 1 if m_rx_bit else 0
    m_ews = re.search(r"wire\s*\[(\d+):0\]\s*eom_word_sel\b", txt)
    eom_word_sel_bits = int(m_ews.group(1)) + 1 if m_ews else 0

    return {
        "module": m_mod.group(1) if m_mod else "",
        "spi_id": f"0x{m_def.group(1).upper()}" if m_def else "",
        "alive_echo": f"0x{m_7f.group(1).upper()}" if m_7f else "",
        "read_addrs": rd_addrs,
        "vco_cnt_bits": vcnt_bits,
        "fcnt_gate_cycles": gate_cycles,
        "has_vco_pre4": has_pre4,
        "uo_out_bit3": uo_bit3,
        "glitch_free_spi": glitch_free_spi,
        "os_dac_reset_zero": os_reset_zero,
        "has_rx_os_sign": has_rx_os_sign,
        "ber_bits": ber_bits,
        "rx_bit_cnt_bits": rx_bit_bits,
        "eom_word_sel_bits": eom_word_sel_bits,
    }


def parse_rtl_mpw(path_dig: Path, path_mash: Path) -> dict:
    txt_d = path_dig.read_text()
    txt_m = path_mash.read_text()
    m_def = re.search(r"default\s*:\s*spi_tx_shift\s*<=\s*16'h([0-9A-Fa-f]{4})\s*;", txt_d)
    cdr_off_rst = bool(re.search(r"csr_ctrl0\s*<=\s*16'h0004\s*;", txt_d))
    ber_latch_bit2 = bool(re.search(r"rx_c2_src\s*=\s*\{[^}]*csr_ctrl2\[2\]\}", txt_d))
    pma_lb_bit7 = bool(re.search(r"tx_a2_src\s*=\s*\{csr_afe2\[10:9\],\s*csr_afe2\[7:0\]\}", txt_d)) and bool(
        re.search(r"tx_pma_ovr\s*=\s*tx_a2\[7\]", txt_d)
    )
    direct_ext_clk = bool(re.search(r"assign\s+ext_clk_mux_en\s*=\s*ext_clk_sel\s*;", txt_m))
    mash_rst_160 = bool(re.search(r"n_int_q\s*<=\s*8'd160\s*;", txt_m)) and bool(
        re.search(r"csr_pll5\s*<=\s*16'h00A0\s*;", txt_d)
    )
    return {
        "spi_id": f"0x{m_def.group(1).upper()}" if m_def else "",
        "cdr_off_at_reset": cdr_off_rst,
        "ber_latch_csr2_bit2": ber_latch_bit2,
        "pma_lb_ovr_csr0e_bit7": pma_lb_bit7,
        "ext_clk_mux_en_spi_direct": direct_ext_clk,
        "mash_reset_160_aligned": mash_rst_160,
    }


def parse_cdl_subckts(path: Path) -> dict:
    lines = path.read_text().splitlines()
    unwrapped = []
    for ln in lines:
        if ln.startswith("+") and unwrapped:
            unwrapped[-1] += " " + ln[1:].strip()
        else:
            unwrapped.append(ln)
    subckts = {}
    order = []
    cur = None
    for ln in unwrapped:
        s = ln.strip()
        if not s or s.startswith("*"):
            continue
        m_sub = re.match(r"^\.SUBCKT\s+(\S+)\s+(.*)$", s, re.I)
        if m_sub:
            nm = m_sub.group(1)
            cur = {"ports": m_sub.group(2).split(), "instances": []}
            subckts[nm] = cur
            order.append(nm)
            continue
        if re.match(r"^\.ENDS\b", s, re.I):
            cur = None
            continue
        if cur is not None and s[0] in ("X", "x"):
            toks = s.split()
            if len(toks) >= 3:
                cur["instances"].append((toks[0], toks[-1], toks[1:-1]))
    top_name = order[-1] if order else ""
    return {"top_name": top_name, "subckts": subckts}


def get_inst_pin_map(cdl_info: dict, top_name: str, inst_name: str) -> dict:
    subckts = cdl_info["subckts"]
    for iname, cname, nets in subckts[top_name]["instances"]:
        if iname == inst_name:
            ports = subckts[cname]["ports"]
            if len(ports) != len(nets):
                raise RuntimeError(f"Pin count mismatch on {iname} ({cname}): {len(ports)} vs {len(nets)}")
            return dict(zip(ports, nets))
    raise RuntimeError(f"Instance {inst_name} not found in {top_name}")


def parse_lef_top_pins(path: Path) -> list[str]:
    return re.findall(r"^\s+PIN\s+(\S+)\s*$", path.read_text(), re.M)


def parse_tt_builder_wiring(path: Path) -> dict:
    tree = ast.parse(path.read_text(), filename=str(path))
    out = {}
    for func_name, key in [("build_option_a_top", "opta"), ("build_option_b_top", "optb")]:
        stitch_sig = []
        ana_to_net = {}
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and node.name == func_name:
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Assign):
                        for tgt in sub.targets:
                            if isinstance(tgt, ast.Name) and tgt.id == "stitch_sig":
                                stitch_sig = ast.literal_eval(sub.value)
                            elif isinstance(tgt, ast.Name) and tgt.id == "ana_to_net":
                                ana_to_net = ast.literal_eval(sub.value)
        out[key] = {"stitch_map": dict(stitch_sig), "ana_to_net": ana_to_net}
    return out


def parse_opta_strip(path: Path) -> dict:
    txt = path.read_text()
    tree = ast.parse(txt, filename=str(path))
    ua_pins = []
    at_in = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == "OPTA_UA_PINS":
                    ua_pins = ast.literal_eval(node.value)
                elif isinstance(tgt, ast.Name) and tgt.id == "at_in":
                    at_in = ast.literal_eval(node.value)
    ua_map = {}
    for pname, _ in ua_pins:
        m = re.match(r"^UA(\d+)_", pname)
        if m:
            ua_map[f"ua[{m.group(1)}]"] = pname
    has_vldo_div = ("R_at_div1" in txt and "R_at_div2" in txt and "V_LDO_HALF" in txt)
    return {
        "ua_map": dict(sorted(ua_map.items())),
        "at_in": at_in,
        "has_vldo_half_divider": has_vldo_div,
    }


def _expand_csr_addr_cell(cell: str) -> list[str]:
    """Expand markdown CSR address cell like `0x04/05`, `0x10..17`, `0x18/19`, `0x0D`."""
    c = cell.replace("*", "").replace("`", "").strip()
    m_rng = re.match(r"^0x([0-9A-Fa-f]{2})\.\.(?:0x)?([0-9A-Fa-f]{2})$", c)
    if m_rng:
        lo, hi = int(m_rng.group(1), 16), int(m_rng.group(2), 16)
        return [f"0x{v:02X}" for v in range(lo, hi + 1)]
    m_pair = re.match(r"^0x([0-9A-Fa-f]{2})/(?:0x)?([0-9A-Fa-f]{2})$", c)
    if m_pair:
        return [f"0x{m_pair.group(1).upper()}", f"0x{m_pair.group(2).upper()}"]
    m_one = re.match(r"^0x([0-9A-Fa-f]{2})$", c)
    if m_one:
        return [f"0x{m_one.group(1).upper()}"]
    return []


def parse_csr_table(section_txt: str) -> dict[str, str]:
    """Return {addr_hex: row_description} for every row in a markdown CSR table."""
    rows: dict[str, str] = {}
    for ln in section_txt.splitlines():
        if not ln.startswith("|"):
            continue
        parts = [p.strip() for p in ln.strip().strip("|").split("|")]
        if len(parts) < 4:
            continue
        addrs = _expand_csr_addr_cell(parts[0])
        if not addrs:
            continue
        desc = parts[3]
        for a in addrs:
            rows[a] = desc
    return rows


def parse_doc_sections(doc_text: str) -> dict:
    def grab(start_pat: str, end_pat: str) -> str:
        m = re.search(start_pat + r".*?" + end_pat, doc_text, re.S)
        return m.group(0) if m else ""

    sec_02 = grab(r"### 0\.2", r"## 1\.")
    sec_12 = grab(r"### 1\.2 Option A", r"### 1\.3 Option A")
    sec_13 = grab(r"### 1\.3 Option A", r"### 1\.4 As-Built")
    sec_21 = grab(r"### 2\.1 Option A", r"### 2\.2 Option B")
    sec_22 = grab(r"### 2\.2 Option B", r"### 2\.3 Verified")
    sec_23 = grab(r"### 2\.3 Verified", r"## 3\.")
    sec_3 = grab(r"## 3\.", r"## 4\.")
    sec_41 = grab(r"### 4\.1", r"### 4\.2")
    sec_42a = grab(r"#### Sequence A — Option B", r"#### Sequence B")
    sec_42b = grab(r"#### Sequence B — Option A", r"### 4\.3 Quick")
    sec_6 = doc_text[doc_text.find("## 6."):] if "## 6." in doc_text else ""

    ua_rows = {}
    for m in re.finditer(r"^\|\s*\*\*`(ua\[\d+\])`\*\*\s*\|\s*`([A-Z0-9_]+)`\s*\|", sec_12, re.M):
        ua_rows[m.group(1)] = m.group(2)

    atest_rows = {}
    for m in re.finditer(r"^\|\s*\*\*`([01]{3})`\*\*\s*\|\s*\*\*`([A-Z0-9_]+)`\*\*\s*\|", sec_13, re.M):
        atest_rows[m.group(1)] = m.group(2)

    return {
        "sec_02": sec_02,
        "sec_12": sec_12,
        "sec_13": sec_13,
        "sec_21": sec_21,
        "sec_22": sec_22,
        "sec_23": sec_23,
        "sec_3": sec_3,
        "sec_41": sec_41,
        "sec_42a": sec_42a,
        "sec_42b": sec_42b,
        "sec_6": sec_6,
        "ua_table": dict(sorted(ua_rows.items())),
        "atest_table": dict(sorted(atest_rows.items())),
        "opta_csr_rows": parse_csr_table(sec_21),
        "optb_csr_rows": parse_csr_table(sec_22),
    }


def load_ground_truth() -> dict:
    missing = [k for k, p in REQUIRED_FILES.items() if not p.is_file()]
    if missing:
        raise FileNotFoundError(f"Missing primary files: {missing}")

    hashes = {k: sha256_file(p) for k, p in REQUIRED_FILES.items()}
    rtl_a = parse_rtl_canary(REQUIRED_FILES["rtl_opta"])
    rtl_b = parse_rtl_canary(REQUIRED_FILES["rtl_optb"])
    rtl_mpw = parse_rtl_mpw(REQUIRED_FILES["rtl_mpw"], REQUIRED_FILES["rtl_mash"])
    strip_a = parse_opta_strip(REQUIRED_FILES["strip_opta"])
    strip_cdl_a = parse_cdl_subckts(REQUIRED_FILES["strip_cdl_opta"])
    strip_cdl_b = parse_cdl_subckts(REQUIRED_FILES["strip_cdl_optb"])
    strip_a_ports = set(strip_cdl_a["subckts"][strip_cdl_a["top_name"]]["ports"])
    strip_b_ports = set(strip_cdl_b["subckts"][strip_cdl_b["top_name"]]["ports"])
    lef_a_ports = parse_lef_top_pins(REQUIRED_FILES["lef_opta"])
    lef_b_ports = parse_lef_top_pins(REQUIRED_FILES["lef_optb"])
    builder_wiring = parse_tt_builder_wiring(REQUIRED_FILES["tt_builder"])
    tt_signoff = json.loads(REQUIRED_FILES["tt_signoff"].read_text())
    mpw_signoff = json.loads(REQUIRED_FILES["mpw_signoff"].read_text())
    kicad_erc = json.loads(REQUIRED_FILES["kicad_erc"].read_text())
    carrier_drc = json.loads(REQUIRED_FILES["carrier_drc"].read_text())
    combo_erc = json.loads(REQUIRED_FILES["combo_erc"].read_text())
    combo_drc = json.loads(REQUIRED_FILES["combo_drc"].read_text())
    azonenberg_checklist = json.loads(REQUIRED_FILES["azonenberg_checklist"].read_text())
    eval_signoff = json.loads(REQUIRED_FILES["eval_signoff"].read_text())

    opta_so = tt_signoff["option_a_2x2_analog_openmpw"]
    optb_so = tt_signoff["option_b_4x2_stock_ttihp_primary"]
    mpw_erc = mpw_signoff["pad_frame_and_erc"]

    manifest_ok = (
        bool(tt_signoff.get("all_tt_top_assemblies_pass"))
        and bool(mpw_signoff.get("all_gates_pass"))
        and bool(kicad_erc.get("erc_all_pass"))
        and bool(carrier_drc.get("all_pass"))
        and bool(combo_erc.get("all_pass"))
        and bool(combo_drc.get("all_pass"))
        and bool(azonenberg_checklist.get("all_pass"))
        and bool(eval_signoff.get("all_pass"))
        and hashes["lef_opta"] == opta_so.get("lef_sha256")
        and hashes["lef_optb"] == optb_so.get("lef_sha256")
        and bool(SHA256_HEX_RE.match(str(opta_so.get("cdl_sha256", ""))))
        and bool(SHA256_HEX_RE.match(str(optb_so.get("cdl_sha256", ""))))
        and bool(SHA256_HEX_RE.match(str(mpw_signoff.get("cdl_sha256", ""))))
    )

    full_cdl_present = {k: p.is_file() for k, p in OPTIONAL_FULL_CDLS.items()}
    verification_mode = "full_top_cdl" if all(full_cdl_present.values()) else "staged_signoff_manifest"
    cdl_manifest_sha_match = {}

    if full_cdl_present["cdl_opta"]:
        hashes["cdl_opta"] = sha256_file(OPTIONAL_FULL_CDLS["cdl_opta"])
        cdl_manifest_sha_match["cdl_opta"] = (hashes["cdl_opta"] == opta_so.get("cdl_sha256"))
        cdl_a = parse_cdl_subckts(OPTIONAL_FULL_CDLS["cdl_opta"])
        opta_top_ports = cdl_a["subckts"][cdl_a["top_name"]]["ports"]
        opta_lef_cdl_ports_match = set(opta_top_ports) == set(lef_a_ports)
        opta_xdig = get_inst_pin_map(cdl_a, cdl_a["top_name"], "XDIG")
        opta_xana = get_inst_pin_map(cdl_a, cdl_a["top_name"], "XANA")
        cdl_opta_ua_map = dict(sorted({
            net: port for port, net in opta_xana.items() if re.match(r"^ua\[\d+\]$", net)
        }.items()))
        opta_div_wired = opta_xdig["vco_div_clk"] == opta_xana["VCO_DIV128_OUT"]
        opta_blk_en_cdl = [
            opta_xdig[f"blk_en_mask[{i}]"] == opta_xana[aname]
            for i, aname in enumerate(["EN_LDO", "EN_VCO", "EN_DIV", "EN_TX", "EN_LB", "EN_RX", "EN_EOM"])
        ]
        opta_no_pdn_hijack = all(opta_xdig[f"pdn_agg_drv[{i}]"].startswith("NC_DIG_") for i in range(4))
    else:
        hashes["cdl_opta_manifest_sha256"] = str(opta_so.get("cdl_sha256", ""))
        cdl_manifest_sha_match["cdl_opta"] = bool(SHA256_HEX_RE.match(hashes["cdl_opta_manifest_sha256"]))
        opta_top_ports = lef_a_ports
        opta_lef_cdl_ports_match = (
            len(lef_a_ports) == opta_so.get("top_port_count")
            and opta_so.get("rogue_promoted_ports") == 0
            and bool(opta_so.get("uses_vapwr"))
        )
        ana_to_net_a = builder_wiring["opta"]["ana_to_net"]
        stitch_a = builder_wiring["opta"]["stitch_map"]
        cdl_opta_ua_map = dict(sorted({
            net: port for port, net in ana_to_net_a.items()
            if re.match(r"^ua\[\d+\]$", net) and port in strip_a_ports
        }.items()))
        opta_div_wired = (stitch_a.get("vco_div_clk") == "VCO_DIV128_OUT" and "VCO_DIV128_OUT" in strip_a_ports)
        opta_blk_en_cdl = [
            stitch_a.get(f"blk_en_mask[{i}]") == aname and aname in strip_a_ports
            for i, aname in enumerate(["EN_LDO", "EN_VCO", "EN_DIV", "EN_TX", "EN_LB", "EN_RX", "EN_EOM"])
        ]
        opta_no_pdn_hijack = all(f"pdn_agg_drv[{i}]" not in stitch_a for i in range(4))

    if full_cdl_present["cdl_optb"]:
        hashes["cdl_optb"] = sha256_file(OPTIONAL_FULL_CDLS["cdl_optb"])
        cdl_manifest_sha_match["cdl_optb"] = (hashes["cdl_optb"] == optb_so.get("cdl_sha256"))
        cdl_b = parse_cdl_subckts(OPTIONAL_FULL_CDLS["cdl_optb"])
        optb_top_ports = cdl_b["subckts"][cdl_b["top_name"]]["ports"]
        optb_lef_cdl_ports_match = set(optb_top_ports) == set(lef_b_ports)
        optb_xdig = get_inst_pin_map(cdl_b, cdl_b["top_name"], "XDIG")
        optb_xana = get_inst_pin_map(cdl_b, cdl_b["top_name"], "XANA")
        optb_div_wired = optb_xdig["vco_div_clk"] == optb_xana["VCO_DIV128_OUT"]
        optb_blk_en_cdl = [
            optb_xdig[f"blk_en_mask[{i}]"] == optb_xana[aname]
            for i, aname in enumerate(["EN_BIAS", "EN_VCO", "EN_DIV", "EN_TX", "EN_LB", "EN_RX", "EN_EOM"])
        ]
        optb_no_pdn_hijack = all(optb_xdig[f"pdn_agg_drv[{i}]"].startswith("NC_DIG_") for i in range(4))
    else:
        hashes["cdl_optb_manifest_sha256"] = str(optb_so.get("cdl_sha256", ""))
        cdl_manifest_sha_match["cdl_optb"] = bool(SHA256_HEX_RE.match(hashes["cdl_optb_manifest_sha256"]))
        optb_top_ports = lef_b_ports
        optb_lef_cdl_ports_match = (
            len(lef_b_ports) == optb_so.get("top_port_count")
            and optb_so.get("rogue_promoted_ports") == 0
            and (optb_so.get("uses_vapwr") is False)
        )
        stitch_b = builder_wiring["optb"]["stitch_map"]
        optb_div_wired = (stitch_b.get("vco_div_clk") == "VCO_DIV128_OUT" and "VCO_DIV128_OUT" in strip_b_ports)
        optb_blk_en_cdl = [
            stitch_b.get(f"blk_en_mask[{i}]") == aname and aname in strip_b_ports
            for i, aname in enumerate(["EN_BIAS", "EN_VCO", "EN_DIV", "EN_TX", "EN_LB", "EN_RX", "EN_EOM"])
        ]
        optb_no_pdn_hijack = all(f"pdn_agg_drv[{i}]" not in stitch_b for i in range(4))

    if full_cdl_present["cdl_mpw"]:
        hashes["cdl_mpw"] = sha256_file(OPTIONAL_FULL_CDLS["cdl_mpw"])
        cdl_manifest_sha_match["cdl_mpw"] = (hashes["cdl_mpw"] == mpw_signoff.get("cdl_sha256"))
        cdl_m = parse_cdl_subckts(OPTIONAL_FULL_CDLS["cdl_mpw"])
        mpw_top_ports = cdl_m["subckts"][cdl_m["top_name"]]["ports"]
        mpw_port_count = len(mpw_top_ports)
        mpw_rogue_count = len([p for p in mpw_top_ports if p.startswith(("INT_", "NC_", "ANA_", "DIG_"))])
        mpw_manifest_port_match = (
            mpw_port_count == mpw_erc.get("top_level_electrical_ports")
            and mpw_rogue_count == mpw_erc.get("rogue_floating_top_ports")
        )
    else:
        hashes["cdl_mpw_manifest_sha256"] = str(mpw_signoff.get("cdl_sha256", ""))
        cdl_manifest_sha_match["cdl_mpw"] = bool(SHA256_HEX_RE.match(hashes["cdl_mpw_manifest_sha256"]))
        mpw_port_count = int(mpw_erc.get("top_level_electrical_ports", -1))
        mpw_rogue_count = int(mpw_erc.get("rogue_floating_top_ports", -1))
        mpw_manifest_port_match = (
            mpw_port_count == 28
            and mpw_rogue_count == 0
            and int(mpw_erc.get("floating_gates_or_bases_erc", -1)) == 0
        )

    return {
        "hashes": hashes,
        "verification_mode": verification_mode,
        "full_cdl_present": full_cdl_present,
        "manifest_ok": manifest_ok,
        "cdl_manifest_sha_match": cdl_manifest_sha_match,
        "rtl_a": rtl_a,
        "rtl_b": rtl_b,
        "rtl_mpw": rtl_mpw,
        "strip_a": strip_a,
        "opta_top_ports": opta_top_ports,
        "optb_top_ports": optb_top_ports,
        "mpw_port_count": mpw_port_count,
        "mpw_rogue_count": mpw_rogue_count,
        "opta_lef_cdl_ports_match": opta_lef_cdl_ports_match,
        "optb_lef_cdl_ports_match": optb_lef_cdl_ports_match,
        "mpw_manifest_port_match": mpw_manifest_port_match,
        "cdl_opta_ua_map": cdl_opta_ua_map,
        "opta_div_wired": opta_div_wired,
        "optb_div_wired": optb_div_wired,
        "opta_blk_en_cdl": opta_blk_en_cdl,
        "optb_blk_en_cdl": optb_blk_en_cdl,
        "opta_no_pdn_hijack": opta_no_pdn_hijack,
        "optb_no_pdn_hijack": optb_no_pdn_hijack,
        "kicad_erc": kicad_erc,
        "carrier_drc": carrier_drc,
        "combo_erc": combo_erc,
        "combo_drc": combo_drc,
        "azonenberg_checklist": azonenberg_checklist,
        "eval_signoff": eval_signoff,
        "tt_signoff": tt_signoff,
        "script_bytes": Path(__file__).resolve().stat().st_size,
    }


def evaluate_consistency(ctx: dict, doc_txt: str) -> tuple[dict, bool]:
    """Pure consistency evaluator over ground-truth context and doc text (enables in-memory mutation testing)."""
    rtl_a = ctx["rtl_a"]
    rtl_b = ctx["rtl_b"]
    rtl_mpw = ctx["rtl_mpw"]
    strip_a = ctx["strip_a"]
    kicad_erc = ctx["kicad_erc"]
    carrier_drc = ctx["carrier_drc"]
    combo_erc = ctx["combo_erc"]
    combo_drc = ctx["combo_drc"]
    az_chk = ctx["azonenberg_checklist"]
    eval_so = ctx["eval_signoff"]
    opta_top_ports = ctx["opta_top_ports"]
    optb_top_ports = ctx["optb_top_ports"]
    doc = parse_doc_sections(doc_txt)
    expected_atest = {f"{i:03b}": node for i, node in enumerate(strip_a["at_in"])}
    opta_fcnt_denom = rtl_a["fcnt_gate_cycles"] // 128
    optb_fcnt_denom = rtl_b["fcnt_gate_cycles"] // 128

    checks: dict[str, dict] = {}

    def add_check(name: str, passed: bool, detail):
        checks[name] = {"pass": bool(passed), "detail": detail}

    # --- A. SPI IDs & Cross-Section Isolation ---
    add_check(
        "spi_ids_rtl_vs_doc",
        rtl_a["spi_id"] == "0x22C2"
        and rtl_b["spi_id"] == "0x22C4"
        and rtl_a["alive_echo"] == "0xA55A"
        and rtl_b["alive_echo"] == "0xA55A"
        and rtl_mpw["spi_id"] == "0x5A3C"
        and "0x22C2" in doc["sec_02"]
        and "0x22C4" in doc["sec_02"]
        and "0x22C2" in doc["sec_21"]
        and "0x22C2" in doc["sec_42b"]
        and "0x22C4" in doc["sec_22"]
        and "0x22C4" in doc["sec_42a"]
        and "0x5A3C" in doc_txt,
        {
            "rtl_opta_id": rtl_a["spi_id"],
            "rtl_optb_id": rtl_b["spi_id"],
            "rtl_mpw_id": rtl_mpw["spi_id"],
            "alive": rtl_a["alive_echo"],
        },
    )
    add_check(
        "opta_optb_id_section_isolation",
        ("0x22C4" not in doc["sec_21"])
        and ("0x22C4" not in doc["sec_42b"])
        and ("0x22C2" not in doc["sec_22"])
        and ("0x22C2" not in doc["sec_42a"]),
        {
            "opta_csr_has_0x22C4": "0x22C4" in doc["sec_21"],
            "opta_seq_has_0x22C4": "0x22C4" in doc["sec_42b"],
            "optb_csr_has_0x22C2": "0x22C2" in doc["sec_22"],
            "optb_seq_has_0x22C2": "0x22C2" in doc["sec_42a"],
        },
    )

    # --- B. Exact Row-by-Row CSR Address & Semantic Binding Audit (Mutation-Hardened) ---
    opta_rows = doc["opta_csr_rows"]
    optb_rows = doc["optb_csr_rows"]
    rtl_a_set = set(rtl_a["read_addrs"])
    rtl_b_set = set(rtl_b["read_addrs"])
    opta_set_ok = (set(opta_rows.keys()) == rtl_a_set) and ("0x05" not in opta_rows)
    optb_set_ok = (set(optb_rows.keys()) == rtl_b_set) and ("0x05" in optb_rows)
    opta_sem_ok = (
        "ber_latch[4]" in opta_rows.get("0x09", "")
        and "ber_live_w" in opta_rows.get("0x0A", "")
        and "ber_live_w" in opta_rows.get("0x0B", "")
        and "eom_err_cnt" in opta_rows.get("0x0C", "")
        and "vco_cnt_q" in opta_rows.get("0x0D", "")
        and "256" in opta_rows.get("0x0D", "")
        and "rx_bit_live_w" in opta_rows.get("0x18", "")
        and "rx_bit_live_w" in opta_rows.get("0x19", "")
        and "0xA55A" in opta_rows.get("0x7F", "")
        and "`0x05` is unmapped" in doc["sec_21"]
    )
    optb_sem_ok = (
        "ber_latch[4]" in optb_rows.get("0x09", "")
        and "ber_snap_q" in optb_rows.get("0x0A", "")
        and "ber_snap_q" in optb_rows.get("0x0B", "")
        and "eom_err_cnt" in optb_rows.get("0x0C", "")
        and "vco_fcnt_val" in optb_rows.get("0x0D", "")
        and "512" in optb_rows.get("0x0D", "")
        and "rx_bit_snap_w" in optb_rows.get("0x18", "")
        and "rx_bit_snap_w" in optb_rows.get("0x19", "")
        and "0xA55A" in optb_rows.get("0x7F", "")
    )
    # Check no bogus ber_latch bit index anywhere in canary sections
    bad_ber_latch = re.findall(r"ber_latch`?\s*\(`?0x09\[(?!4\])\d+\]", doc_txt)
    add_check(
        "csr_table_rows_exact_sync",
        opta_set_ok and optb_set_ok and opta_sem_ok and optb_sem_ok and (len(bad_ber_latch) == 0),
        {
            "opta_addr_match": opta_set_ok,
            "optb_addr_match": optb_set_ok,
            "opta_missing": sorted(rtl_a_set - set(opta_rows.keys())),
            "opta_extra": sorted(set(opta_rows.keys()) - rtl_a_set),
            "optb_missing": sorted(rtl_b_set - set(optb_rows.keys())),
            "optb_extra": sorted(set(optb_rows.keys()) - rtl_b_set),
            "opta_semantics_ok": opta_sem_ok,
            "optb_semantics_ok": optb_sem_ok,
            "bad_ber_latch_hits": bad_ber_latch,
        },
    )

    # --- C. Top-Level CDL / Manifest Port Counts Across EVERY Section Mention ---
    opta_rogue = [p for p in opta_top_ports if p.startswith(("INT_", "NC_", "ANA_", "DIG_"))]
    optb_rogue = [p for p in optb_top_ports if p.startswith(("INT_", "NC_", "ANA_", "DIG_"))]
    optb_ua_ports = [p for p in optb_top_ports if p.startswith("ua[")]

    # Scan ALL port-count mentions tied to Option A, Option B, and MPW across sections 0.2, 1.2, 5.1, 6
    optb_port_mentions = [
        int(m.group(1))
        for m in re.finditer(r"(?:tt_um_sigelink_digital_4x2_top|Option B)[^\n]{0,280}?`(\d+)`\s*(?:official\s+)?ports", doc_txt)
    ]
    opta_port_mentions = [
        int(m.group(1))
        for m in re.finditer(r"(?:tt_um_sigelink_analog_2x2_top|Option A)[^\n]{0,280}?`(\d+)`\s*(?:official\s+)?ports", doc_txt)
    ]
    mpw_port_mentions = [
        int(m.group(1))
        for m in re.finditer(r"(?:sigelink_ultra_mpw_top|Dedicated MPW)[^\n]{0,280}?`(\d+)`\s*(?:real\s+)?(?:electrical\s+)?(?:pad\s+)?ports", doc_txt)
    ]
    all_port_mentions_exact = (
        len(optb_port_mentions) >= 3
        and all(v == len(optb_top_ports) for v in optb_port_mentions)
        and len(opta_port_mentions) >= 3
        and all(v == len(opta_top_ports) for v in opta_port_mentions)
        and len(mpw_port_mentions) >= 2
        and all(v == ctx["mpw_port_count"] for v in mpw_port_mentions)
    )
    add_check(
        "cdl_port_counts_and_zero_rogue",
        ctx["manifest_ok"]
        and all(ctx["cdl_manifest_sha_match"].values())
        and ctx["opta_lef_cdl_ports_match"]
        and ctx["optb_lef_cdl_ports_match"]
        and ctx["mpw_manifest_port_match"]
        and len(opta_top_ports) == 54
        and len(optb_top_ports) == 45
        and ctx["mpw_port_count"] == 28
        and len(opta_rogue) == 0
        and len(optb_rogue) == 0
        and ctx["mpw_rogue_count"] == 0
        and len(optb_ua_ports) == 0
        and ("VAPWR" in opta_top_ports)
        and ("VAPWR" not in optb_top_ports)
        and all_port_mentions_exact,
        {
            "verification_mode": ctx["verification_mode"],
            "opta_ports": len(opta_top_ports),
            "optb_ports": len(optb_top_ports),
            "mpw_ports": ctx["mpw_port_count"],
            "optb_doc_mentions": optb_port_mentions,
            "opta_doc_mentions": opta_port_mentions,
            "mpw_doc_mentions": mpw_port_mentions,
            "all_mentions_exact": all_port_mentions_exact,
        },
    )

    # --- D. Exact ua[0..7] Pin Map (strip_opta == cdl_opta == doc) ---
    add_check(
        "opta_ua0_to_ua7_exact_3way_match",
        (strip_a["ua_map"] == ctx["cdl_opta_ua_map"])
        and (ctx["cdl_opta_ua_map"] == doc["ua_table"])
        and len(ctx["cdl_opta_ua_map"]) == 8,
        {
            "optA_strip_py": strip_a["ua_map"],
            "top_cdl": ctx["cdl_opta_ua_map"],
            "doc_table": doc["ua_table"],
        },
    )

    # --- E. Exact 8:1 ATEST Mux Decode (strip_opta == §1.3 table AND §4.1/§4.2 prose) ---
    prose_atest_ok = (
        ("atest_sel = 000" in doc["sec_41"] and "VTEMP_NODE" in doc["sec_41"])
        and ("atest_sel = 001" in doc["sec_41"] and "V_LDO_HALF" in doc["sec_41"])
        and ("010` (`VREF_BG`)" in doc["sec_41"])
        and ("`ATEST = 001` (`V_LDO_HALF" in doc["sec_42b"])
        and ("`ATEST = 010` (`VREF_BG" in doc["sec_42b"])
        and ("`ATEST = 000`" in doc["sec_42b"])
    )
    add_check(
        "opta_atest_8to1_exact_match",
        (expected_atest == doc["atest_table"])
        and len(expected_atest) == 8
        and strip_a["has_vldo_half_divider"]
        and expected_atest.get("001") == "V_LDO_HALF"
        and prose_atest_ok,
        {
            "optA_strip_py": expected_atest,
            "doc_table": doc["atest_table"],
            "prose_atest_ok": prose_atest_ok,
        },
    )

    # --- F. VCO Divider Chain (/128 -> /4 -> /512) & Every Frequency-Counter Equation ---
    add_check(
        "vco_divider_chain_128_to_512_sync",
        ctx["opta_div_wired"]
        and ctx["optb_div_wired"]
        and rtl_a["has_vco_pre4"]
        and rtl_b["has_vco_pre4"]
        and rtl_a["uo_out_bit3"] == "vco_pre4[1]"
        and rtl_b["uo_out_bit3"] == "vco_pre4[1]"
        and ("VCO_DIV128_OUT" in doc_txt)
        and ("f_VCO / 512" in doc_txt)
        and ("/16" in doc_txt and "4-stage" in doc_txt),
        {
            "opta_cdl_div128_wired": ctx["opta_div_wired"],
            "optb_cdl_div128_wired": ctx["optb_div_wired"],
            "opta_uo_out3": rtl_a["uo_out_bit3"],
            "optb_uo_out3": rtl_b["uo_out_bit3"],
        },
    )
    opta_f_eq_ok = (
        ("f_VCO = f_ref * fcnt / 2" in doc["sec_21"])
        and ("f_VCO = f_ref * fcnt / 4" not in doc["sec_21"])
        and ("f_VCO = f_ref * fcnt / 2" in doc["sec_42b"])
        and ("f_VCO = f_ref * fcnt / 4" not in doc["sec_42b"])
        and (r"f_{\text{ref}} \cdot \text{fcnt} / 2" in doc["sec_23"])
        and (r"f_{\text{ref}}\cdot\text{fcnt}/2" in doc["sec_41"] or "f_ref * fcnt / 2" in doc["sec_41"])
    )
    optb_f_eq_ok = (
        ("f_VCO = f_ref * fcnt / 4" in doc["sec_22"])
        and ("f_VCO = f_ref * fcnt / 2" not in doc["sec_22"])
        and ("f_VCO = f_ref * fcnt / 4" in doc["sec_42a"])
        and ("f_VCO = f_ref * fcnt / 2" not in doc["sec_42a"])
        and (r"f_{\text{ref}} \cdot \text{fcnt} / 4" in doc["sec_23"])
        and (r"f_{\text{ref}}\cdot\text{fcnt}/4" in doc["sec_41"] or "f_ref * fcnt / 4" in doc["sec_41"])
    )
    add_check(
        "fcnt_widths_and_formulas_sync",
        rtl_a["vco_cnt_bits"] == 16
        and rtl_b["vco_cnt_bits"] == 16
        and rtl_a["fcnt_gate_cycles"] == 256
        and rtl_b["fcnt_gate_cycles"] == 512
        and opta_fcnt_denom == 2
        and optb_fcnt_denom == 4
        and opta_f_eq_ok
        and optb_f_eq_ok,
        {
            "opta_gate_cycles": rtl_a["fcnt_gate_cycles"],
            "optb_gate_cycles": rtl_b["fcnt_gate_cycles"],
            "opta_formulas_all_sections_ok": opta_f_eq_ok,
            "optb_formulas_all_sections_ok": optb_f_eq_ok,
        },
    )

    # --- G. Counter Widths, BER 3x Formula, Sign-Mag Offset DAC & Static Controls ---
    add_check(
        "ber_rxbitcnt_sar_and_static_controls",
        rtl_a["ber_bits"] == 20
        and rtl_b["ber_bits"] == 32
        and rtl_a["rx_bit_cnt_bits"] == 32
        and rtl_b["rx_bit_cnt_bits"] == 32
        and rtl_a["eom_word_sel_bits"] == 5
        and rtl_a["os_dac_reset_zero"]
        and rtl_b["os_dac_reset_zero"]
        and rtl_a["has_rx_os_sign"]
        and rtl_b["has_rx_os_sign"]
        and rtl_a["glitch_free_spi"]
        and rtl_b["glitch_free_spi"]
        and all(ctx["opta_blk_en_cdl"])
        and all(ctx["optb_blk_en_cdl"])
        and ctx["opta_no_pdn_hijack"]
        and ctx["optb_no_pdn_hijack"]
        and ("BER_line = ber_err_cnt / (3 * rx_bit_cnt)" in doc_txt)
        and ("reset `6'd0`" in doc_txt or "reset = `6'd0`" in doc_txt),
        {
            "opta_ber_bits": rtl_a["ber_bits"],
            "optb_ber_bits": rtl_b["ber_bits"],
            "zero_pdn_agg_hijack": ctx["opta_no_pdn_hijack"] and ctx["optb_no_pdn_hijack"],
        },
    )

    # --- H. Hardware-Bounded Eval PCB VDPWR/VAPWR & KiCad ERC / Bring-Up Co-Sim Sync ---
    bnd = kicad_erc["bounded_set_network_audit"]
    vdp_a = bnd["VDPWR"]
    vap_a = bnd["VAPWR"]
    sec3 = doc["sec_3"]
    # Numeric check: every VDPWR open-pot / max voltage cited in sec 3 must match <= 1.320 V (exact 1.317 V)
    vdp_ceil_vals = [float(x) for x in re.findall(r"VDPWR[^\n]{0,180}?([12]\.\d{3})\s*V\s*(?:open[- ]pot|hard\s+open[- ]pot|ceil)", sec3, re.I)]
    vdp_max_vals = [float(x) for x in re.findall(r"1\.080[–-]([12]\.\d{3})\s*V", sec3)]
    vap_ceil_vals = [float(x) for x in re.findall(r"VAPWR[^\n]{0,180}?([34]\.\d{3})\s*V\s*(?:open[- ]pot|hard\s+open[- ]pot|ceil)", sec3, re.I)]
    vap_max_vals = [float(x) for x in re.findall(r"2\.940[–-]([34]\.\d{3})\s*V", sec3)]
    # Also scan ANY bare voltage > 1.320 V on a VDPWR margining line or > 3.300 V on a VAPWR margining line
    bad_vdp_over = [float(x) for x in re.findall(r"(?:10\.8\s*k|2\.37\s*k|JP_VDPWR_SAFE)[^\n]{0,160}?(1\.[3-9]\d{2})\s*V", sec3) if float(x) > 1.3201]
    bad_vap_over = [float(x) for x in re.findall(r"(?:29\.4\s*k|3\.57\s*k|JP_VAPWR_SAFE)[^\n]{0,160}?(3\.[3-9]\d{2})\s*V", sec3) if float(x) > 3.3001]

    c_drc_chks = carrier_drc.get("drc_summary", {}).get("checks", {})
    m_drc_chks = combo_drc.get("drc_summary", {}).get("checks", {})
    m_erc_net = combo_erc.get("strict_netlist_erc", {})
    az_sum = az_chk.get("summary", {})
    az_mut = az_chk.get("mutation_tests", {})

    rails_erc_ok = (
        vdp_a["r_fixed_ohm"] == 12000.0
        and vdp_a["r_ser_ohm"] == 10800.0
        and vdp_a["r_par_ohm"] == 2370.0
        and vdp_a["v_max_open_pot_V"] <= 1.320
        and vap_a["r_fixed_ohm"] == 33000.0
        and vap_a["r_ser_ohm"] == 29400.0
        and vap_a["r_par_ohm"] == 3570.0
        and vap_a["v_max_open_pot_V"] <= 3.300
        and kicad_erc["single_pin_nets_count"] == 0
        and kicad_erc["parsed_nets_total"] == 141
        and kicad_erc["bom_line_items"] == 255
        and kicad_erc["parsed_pins_total"] == 802
        and bool(kicad_erc.get("erc_mutation_tests", {}).get("pass"))
        and bool(carrier_drc.get("all_pass"))
        and len(c_drc_chks) == 25 and all(c_drc_chks.values())
        and bool(carrier_drc.get("drc_mutation_tests", {}).get("pass"))
        and combo_erc.get("bom_line_items") == 97
        and m_erc_net.get("total_pins") == 278
        and m_erc_net.get("total_nets") == 63
        and m_erc_net.get("single_pin_nets_count") == 0
        and bool(combo_erc.get("erc_mutation_tests", {}).get("pass"))
        and bool(combo_drc.get("all_pass"))
        and len(m_drc_chks) == 33 and all(m_drc_chks.values())
        and bool(combo_drc.get("drc_mutation_tests", {}).get("pass"))
        and bool(az_chk.get("all_pass"))
        and az_sum.get("total_items") == 132
        and az_sum.get("failed_count") == 0
        and az_sum.get("open_count") == 0
        and az_mut.get("caught_count") == 8
        and az_mut.get("total_count") == 8
        and bool(az_mut.get("pass"))
        and bool(eval_so.get("bringup_cli_rtlsim_verification", {}).get("pass"))
        and ("10.8 kΩ" in sec3 or "10.8k" in sec3)
        and ("2.37 kΩ" in sec3 or "2.37k" in sec3)
        and ("12.0 kΩ" in sec3 or "12.0k" in sec3)
        and ("29.4 kΩ" in sec3 or "29.4k" in sec3)
        and ("3.57 kΩ" in sec3 or "3.57k" in sec3)
        and ("33.0 kΩ" in sec3 or "33.0k" in sec3)
        and ("1.317 V" in sec3)
        and ("3.297 V" in sec3)
        and ("1.080–1.306 V" in sec3 or "1.080..1.306 V" in sec3)
        and ("2.940–3.273 V" in sec3 or "2.940..3.273 V" in sec3)
        and ("0/141" in doc_txt)
        and ("255" in sec3 and "802" in sec3)
        and ("0/63" in doc_txt)
        and ("97" in sec3 and "278" in sec3)
        and ("25/25" in sec3 and "33/33" in sec3)
        and ("132/132" in doc_txt and "azonenberg/pcb-checklist" in doc_txt)
        and ("SMF3.3A" in sec3 and "U25" in sec3 and "J17" in sec3 and "J18" in sec3 and "TST-120-01-G-D" in sec3)
        and ("IverilogPipeTransport" in doc_txt)
        and len(vdp_max_vals) >= 1 and all(v <= 1.320 for v in vdp_max_vals)
        and len(vap_max_vals) >= 1 and all(v <= 3.300 for v in vap_max_vals)
        and len(bad_vdp_over) == 0
        and len(bad_vap_over) == 0
        and all(v <= 1.320 for v in vdp_ceil_vals)
        and all(v <= 3.300 for v in vap_ceil_vals)
    )
    add_check(
        "eval_pcb_bounded_rails_and_erc_sync",
        rails_erc_ok,
        {
            "kicad_vdpwr_open_V": vdp_a["v_max_open_pot_V"],
            "kicad_vapwr_open_V": vap_a["v_max_open_pot_V"],
            "carrier_erc": f"{kicad_erc['bom_line_items']}BOM/{kicad_erc['parsed_pins_total']}pins/{kicad_erc['single_pin_nets_count']}/{kicad_erc['parsed_nets_total']}nets",
            "carrier_drc": f"{sum(1 for v in c_drc_chks.values() if v)}/{len(c_drc_chks)}",
            "combo_erc": f"{combo_erc.get('bom_line_items')}BOM/{m_erc_net.get('total_pins')}pins/{m_erc_net.get('single_pin_nets_count')}/{m_erc_net.get('total_nets')}nets",
            "combo_drc": f"{sum(1 for v in m_drc_chks.values() if v)}/{len(m_drc_chks)}",
            "azonenberg_checklist": f"{az_sum.get('total_items')}/132 (FAIL={az_sum.get('failed_count')}, mut={az_mut.get('caught_count')}/{az_mut.get('total_count')})",
            "doc_vdp_max_vals": vdp_max_vals,
            "doc_vap_max_vals": vap_max_vals,
            "bad_vdp_over": bad_vdp_over,
            "bad_vap_over": bad_vap_over,
        },
    )

    # --- I. PSRR Direct Passive Kelvin ua[5] (NO flawed S21_LDO - S21_REF) & ua[4] <= 1.250 V ---
    ua4_limits = [
        float(x)
        for x in re.findall(r"(?:ua\[4\]|UA4_VREF_EXT|VREF_EXT)[^\n;]{0,55}?<=\s*(\d+\.\d+)\s*V", doc_txt, re.I)
    ]
    ua4_limits_rev = [
        float(x)
        for x in re.findall(r"<=\s*(\d+\.\d+)\s*V[^\n;]{0,45}?(?:hard\s+ceil|ceiling)[^\n;]{0,55}?(?:ua\[4\]|VREF_EXT)", doc_txt, re.I)
    ]
    all_ua4_lim = ua4_limits + ua4_limits_rev
    flawed_psrr_hits = re.findall(r"S_?\{?21,?_?\\?text\{?LDO\}?\}?\s*(?:\(f\))?\s*[-−]\s*S_?\{?21,?_?\\?text\{?REF\}?\}?|2\s*\*\s*\(\s*S21_LDO|Vectorial\s+VNA\s+`?S21`?\s+Subtraction|ATEST\s*=\s*001`\s+minus\s+`?010", doc_txt, re.I)
    kelvin_psrr_ok = (
        ("SMA_KELVIN_UA5" in doc_txt or "passive Kelvin tap `ua[5]`" in doc_txt)
        and ("ground-loop" in doc_txt.lower() or "isolation transformer" in doc_txt.lower())
        and ("bandgap" in doc["sec_41"].lower() and "cancel" in doc["sec_41"].lower())
        and len(flawed_psrr_hits) == 0
        and len(all_ua4_lim) >= 3
        and all(v <= 1.2501 for v in all_ua4_lim)
    )
    add_check(
        "psrr_kelvin_and_ua4_limit_sync",
        kelvin_psrr_ok,
        {
            "ua4_limits_found_V": all_ua4_lim,
            "flawed_psrr_hits": flawed_psrr_hits,
            "has_kelvin_ua5_method": ("SMA_KELVIN_UA5" in doc_txt or "passive Kelvin tap `ua[5]`" in doc_txt),
        },
    )

    # --- J. Divided Phase Noise Wideband Aliasing (-10 log10 N) & 450 Ohm TT Mux Ceiling ---
    pn_ok = (
        ("-10 log10" in doc["sec_41"] or r"-10\log_{10}" in doc["sec_41"])
        and ("-20 log10" in doc["sec_41"] or r"-20\log_{10}" in doc["sec_41"])
        and ("450 Ω" in doc["sec_41"])
        and ("-164.5 dBc/Hz" in doc["sec_41"])
        and ("~-163 dBc/Hz" not in doc["sec_41"])
    )
    add_check(
        "phase_noise_aliasing_and_thermal_ceiling_sync",
        pn_ok,
        {
            "has_10logN_wideband": ("-10 log10" in doc["sec_41"] or r"-10\log_{10}" in doc["sec_41"]),
            "has_450ohm_164p5_ceiling": ("450 Ω" in doc["sec_41"] and "-164.5 dBc/Hz" in doc["sec_41"]),
            "stale_163_removed": ("~-163 dBc/Hz" not in doc["sec_41"]),
        },
    )

    # --- K. MPW Exploratory RTL + Probe Plan Consistency ---
    mpw_required_tokens = [
        "3200.0 × 4400.0 µm", "14.08 mm²", "pma_lb_en", "0x0E[7]",
        "ext_clk_mux_en", "0x05[14]", "slew_cfg[1:0]", "cdr_gain_sel",
        "1-LSB/word", "~500 mVppd", "cal_open_gsg", "cal_short_gsg",
        "cal_thru_gsg", "test_tcoil_gsg", "test_vcocoil_gsg",
        "test_tlp_esd_pad", "EN_HDMI", "Preset 3",
    ]
    missing_mpw = [t for t in mpw_required_tokens if t not in doc_txt]
    add_check(
        "mpw_probe_loopback_plan_sync",
        all(rtl_mpw.values()) and len(missing_mpw) == 0,
        {"rtl_mpw_checks": rtl_mpw, "missing_doc_tokens": missing_mpw},
    )

    # --- L. Mandatory PCB/BOM Fixes, Platform Honesty & Bench Limits ---
    mandatory_hw_tokens = [
        "NotImplementedError", "tt_ihp_wrapper.v", "tinytapeout-ihp-26b",
        "ihp-sg13cmos5l", "breakout-ihp-qfn", "<= 1 cm", "AD5270",
        "VDD = +5.0 V", "JP_VDPWR_SAFE", "12.0 kΩ", "INA228 ALERT",
        "R_ILIM = 1.50 kΩ", "100 mA", "±10 µA", "10.0 kΩ", "BAV199",
        "DAC80504", "RSTSEL = GND", "<= 1.250 V", "2.409 V",
        "JP_PSRR_DECAP", "ZFBT-4R2GW+", "0.1 MHz", "10 Ω + 100 nF",
        "SMA_PSRR_REF", "4.5 Ω", "216 mV",
        "sim/results/tt2x2_process_canaries.json", "LMH6702", "OPA695",
        "324.0", "ADS127L11", "AINN = +1.250 V", "<= 10 MHz",
        "TMP117", "Pt1000", "0.75 °C", "2.25 °C", "2.54 °C",
        "0.22 °C", "0.65 °C", "54.19 dB", "molded plastic QFN is NOT viable",
        "N >= 30", "Seebeck", "+6.9%",
    ]
    missing_hw = [t for t in mandatory_hw_tokens if t not in doc_txt]
    add_check(
        "pcb_bom_platform_and_bench_limits_complete",
        len(missing_hw) == 0,
        {"total_required": len(mandatory_hw_tokens), "missing": missing_hw},
    )

    # --- M. Zero Banned Legacy Claims, Over-Voltage Resistors, Boasting & Portability ---
    banned_patterns = {
        "legacy_tt_analog_2x2_3v3": r"tt_analog_2x2_3v3",
        "legacy_BAT54S": r"\bBAT54S\b",
        "legacy_1v5_tt_overdrive": r"(?:1\.50|1\.55)\s*V[^\n]{0,40}(?:overdrive|VDPWR)|VDPWR[^\n]{0,40}(?:1\.50|1\.55)\s*V",
        "legacy_60mA_ILIM": r"(?:60\s*mA[^\n]{0,25}ILIM|ILIM[^\n]{0,25}60\s*mA|2\.49\s*kΩ[^\n]{0,25}60\s*mA)",
        "legacy_overvoltage_set_resistors": r"(?:2\.61\s*kΩ|1\.328\s*V|1\.341\s*V|4\.42\s*kΩ|3\.406\s*V|3\.442\s*V)",
        "legacy_flawed_psrr_sub": r"Vectorial\s+VNA\s+`?S21`?\s+Subtraction|S_?\{?21,?_?\\?text\{?LDO\}?\}?\s*\(f\)\s*[-−]\s*S_?\{?21,?_?\\?text\{?REF\}?\}?",
        "legacy_second_ldo_or_los_atest": r"\b(?:V_ldo_2v0|V_los_peak|V_los_ref)\b",
        "legacy_offset_binary_formula": r"\(code\s*[-−]\s*32\)",
        "legacy_zfbt_10mhz_typo": r"10\s*MHz\s*[–-]\s*4\.2\s*GHz",
        "legacy_mpw_asbuilt_128pi_overclaim": r"5b VCO,\s*128-code PI",
        "boasting_zero_exception_or_mask_ready": r"\b(?:zero-exception|mask-ready)\b",
        "non_portable_home_path": "/" + "usr/" + "local/google/home/",
        "non_portable_uuid": r"\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b",
    }
    banned_hits = {}
    for label, pat in banned_patterns.items():
        hits = re.findall(pat, doc_txt, re.I)
        if hits:
            banned_hits[label] = hits[:5]
    add_check(
        "zero_banned_legacy_claims_and_portable",
        len(banned_hits) == 0,
        {"banned_hits": banned_hits},
    )

    # --- N. File Size Limits (<= 100 KiB) ---
    doc_bytes = len(doc_txt.encode("utf-8"))
    add_check(
        "file_size_under_100kib",
        (doc_bytes <= MAX_FILE_BYTES) and (ctx["script_bytes"] <= MAX_FILE_BYTES),
        {"doc_bytes": doc_bytes, "script_bytes": ctx["script_bytes"], "limit_bytes": MAX_FILE_BYTES},
    )

    return checks, all(c["pass"] for c in checks.values())


def run_mutation_self_tests(ctx: dict, clean_doc: str) -> dict:
    """Apply 7 realistic in-memory mutations to clean_doc and assert 7/7 are caught."""
    def replace_once(text: str, old: str, new: str) -> str:
        assert old in text, f"Mutation anchor not found in clean doc: {old!r}"
        return text.replace(old, new, 1)

    mutations = [
        (
            "mut1_csr_addr",
            "Mutate Option B CSR 0x0D (vco_fcnt_val) -> 0x1D in §2.2 table",
            lambda t: replace_once(t, "| **`0x0D`** | RO | `0x0000` | **`vco_fcnt_val[15:0]`**", "| **`0x1D`** | RO | `0x0000` | **`vco_fcnt_val[15:0]`**"),
        ),
        (
            "mut2_atest_bit",
            "Mutate ATEST code 001 (V_LDO_HALF) -> 011 in §1.3 table",
            lambda t: replace_once(t, "| **`001`** | **`V_LDO_HALF`** |", "| **`011`** | **`V_LDO_HALF`** |"),
        ),
        (
            "mut3_divider_formula",
            "Mutate Option B VCO divider formula / 4 -> / 2 in §2.2",
            lambda t: replace_once(t, "**`f_VCO = f_ref * fcnt / 4`**", "**`f_VCO = f_ref * fcnt / 2`**"),
        ),
        (
            "mut4_vdpwr_max_v",
            "Mutate VDPWR open-pot max 1.317 V -> 1.341 V in §3",
            lambda t: replace_once(t, "1.317 V", "1.341 V"),
        ),
        (
            "mut5_vapwr_max_v",
            "Mutate VAPWR open-pot max 3.297 V -> 3.442 V in §3",
            lambda t: replace_once(t, "3.297 V", "3.442 V"),
        ),
        (
            "mut6_port_count",
            "Mutate Option B port count 45 -> 46 in §0.2 (single site)",
            lambda t: replace_once(t, "**`45` official ports**", "**`46` official ports**"),
        ),
        (
            "mut7_ua4_limit_and_psrr",
            "Mutate ua[4] hardware ceiling <= 1.250 V -> <= 1.500 V & inject flawed S21_LDO - S21_REF",
            lambda t: replace_once(t, "<= 1.250 V", "<= 1.500 V") + "\n*Mutated PSRR: Vectorial VNA `S21` Subtraction 2*(S21_LDO - S21_REF)*\n",
        ),
    ]

    results = {}
    caught = 0
    for name, desc, mut_fn in mutations:
        mut_txt = mut_fn(clean_doc)
        m_checks, m_all_pass = evaluate_consistency(ctx, mut_txt)
        failed_gates = [k for k, v in m_checks.items() if not v["pass"]]
        was_caught = (not m_all_pass) and (len(failed_gates) > 0)
        if was_caught:
            caught += 1
        results[name] = {
            "description": desc,
            "caught": was_caught,
            "triggered_gates": failed_gates,
        }
    return {
        "mutation_tests_caught": caught,
        "mutation_tests_total": len(mutations),
        "all_mutations_caught": (caught == len(mutations)),
        "cases": results,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="SiGeLink-Ultra Doc <-> RTL <-> CDL <-> Eval-PCB Consistency Gate")
    ap.add_argument("--run-mutation-tests", action="store_true", help="Run built-in 7-mutation self-test in memory and assert 7/7 caught")
    args = ap.parse_args()

    ctx = load_ground_truth()
    doc_txt = REQUIRED_FILES["doc_portable"].read_text()
    checks, all_pass = evaluate_consistency(ctx, doc_txt)

    mut_report = None
    if args.run_mutation_tests:
        if all_pass:
            mut_report = run_mutation_self_tests(ctx, doc_txt)
            checks["mutation_self_test_7of7_caught"] = {
                "pass": mut_report["all_mutations_caught"],
                "detail": {
                    "mutation_tests_caught": mut_report["mutation_tests_caught"],
                    "mutation_tests_total": mut_report["mutation_tests_total"],
                },
            }
            all_pass = all_pass and mut_report["all_mutations_caught"]
        else:
            checks["mutation_self_test_7of7_caught"] = {
                "pass": False,
                "detail": {"error": "Skipped because clean doc consistency failed first"},
            }

    report = {
        "schema_version": "2.0-phase1-mutation-hardened-doc-rtl-cdl-consistency",
        "generator_script": "sim/verify_doc_rtl_cdl_consistency.py",
        "verification_mode": ctx["verification_mode"],
        "full_cdls_present": ctx["full_cdl_present"],
        "source_sha256": ctx["hashes"],
        "summary": {
            "total_checks": len(checks),
            "passed_checks": sum(1 for c in checks.values() if c["pass"]),
            "failed_checks": [k for k, c in checks.items() if not c["pass"]],
        },
        "checks": checks,
        "all_checks_pass": all_pass,
    }
    if mut_report is not None:
        report["mutation_tests_caught"] = mut_report["mutation_tests_caught"]
        report["mutation_tests_total"] = mut_report["mutation_tests_total"]
        report["mutation_self_test"] = mut_report

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    mut_str = (
        f" | mutations={mut_report['mutation_tests_caught']}/{mut_report['mutation_tests_total']}"
        if mut_report is not None
        else ""
    )
    print(
        f"[DOC-RTL-CDL] {report['summary']['passed_checks']}/{report['summary']['total_checks']} "
        f"checks passed{mut_str} | mode={ctx['verification_mode']} | all_checks_pass={all_pass} "
        f"-> {OUT_JSON.relative_to(ROOT)}"
    )
    if not all_pass:
        for k in report["summary"]["failed_checks"]:
            print(f"  FAIL {k}: {checks[k]['detail']}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
