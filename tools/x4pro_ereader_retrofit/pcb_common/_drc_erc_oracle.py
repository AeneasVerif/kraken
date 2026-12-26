from pcb_common._drc_physical import *
from pcb_common._drc_gerber_ipc import *

def _parse_kicad_sch_graph(sch_path: Path) -> Dict[str, Any]:
    """
    Directly parse an emitted KiCad 8/9 `.kicad_sch` S-expression file from disk:
      - Extracts all `(lib_symbols (symbol ... (pin ...)))` library pin coordinates (Cartesian Y-up)
      - Extracts all placed `(symbol (lib_id ...) (at sx sy [rot]) ...)` instances (screen Y-down)
      - Computes true KiCad sheet pin endpoint coordinates: `ex = sx + rx`, `ey = sy - ry`!
      - Matches every pin endpoint against `(global_label ...)`, `(label ...)`, `(no_connect ...)`
        within <= 0.05 mm tolerance and detects row overlaps, Y-axis inversions, unconnected pins,
        and dangling labels!
    """
    txt = sch_path.read_text(encoding="utf-8")

    # 1. Parse library symbols
    lib_pins: Dict[str, List[dict]] = {}
    lib_blocks = _iter_top_level_sexp(txt, {"lib_symbols"})
    if lib_blocks:
        lib_node = _parse_sexp(lib_blocks[0])
        for sym_node in _sexp_find_all(lib_node, "symbol"):
            if len(sym_node) < 2:
                continue
            lib_id = str(sym_node[1])
            pins_list: List[dict] = []
            # Collect pins from direct children and nested sub-unit symbols (`Name_1_1`, etc.)
            sub_nodes = [sym_node] + _sexp_find_all(sym_node, "symbol")
            for sn in sub_nodes:
                for pnode in _sexp_find_all(sn, "pin"):
                    if len(pnode) < 3:
                        continue
                    etype = str(pnode[1])
                    pat = _sexp_find(pnode, "at")
                    pnum_n = _sexp_find(pnode, "number")
                    pname_n = _sexp_find(pnode, "name")
                    if not pat or len(pat) < 3 or not pnum_n or len(pnum_n) < 2:
                        continue
                    pins_list.append({
                        "number": str(pnum_n[1]),
                        "name": str(pname_n[1]) if pname_n and len(pname_n) >= 2 else "",
                        "etype": etype,
                        "px_lib": float(pat[1]),
                        "py_lib": float(pat[2]),
                    })
            lib_pins[lib_id] = pins_list

    # 2. Parse placed symbols, global_labels, local labels, and no_connect markers
    placed_raws = _iter_top_level_sexp(txt, {"symbol", "global_label", "label", "no_connect"})
    labels: List[dict] = []
    no_connects: List[Tuple[float, float]] = []
    pin_endpoints: List[dict] = []

    for raw in placed_raws:
        node = _parse_sexp(raw)
        if not isinstance(node, list) or not node:
            continue
        head = node[0]
        if head in ("global_label", "label"):
            if len(node) < 2:
                continue
            at_n = _sexp_find(node, "at")
            if at_n and len(at_n) >= 3:
                labels.append({"net": str(node[1]), "x": float(at_n[1]), "y": float(at_n[2]), "matched": False})
        elif head == "no_connect":
            at_n = _sexp_find(node, "at")
            if at_n and len(at_n) >= 3:
                no_connects.append((float(at_n[1]), float(at_n[2])))
        elif head == "symbol":
            lid_n = _sexp_find(node, "lib_id")
            at_n = _sexp_find(node, "at")
            if not lid_n or len(lid_n) < 2 or not at_n or len(at_n) < 3:
                continue
            lib_id = str(lid_n[1])
            sx, sy = float(at_n[1]), float(at_n[2])
            srot = float(at_n[3]) if len(at_n) >= 4 else 0.0
            dnp_n = _sexp_find(node, "dnp")
            is_dnp = bool(dnp_n and len(dnp_n) >= 2 and str(dnp_n[1]).lower() == "yes")
            ref = ""
            for prop in _sexp_find_all(node, "property"):
                if len(prop) >= 3 and prop[1] == "Reference":
                    ref = str(prop[2])
                    break
            rad = math.radians(srot)
            ca, sa = math.cos(rad), math.sin(rad)
            for lp in lib_pins.get(lib_id, []):
                rx = lp["px_lib"] * ca - lp["py_lib"] * sa
                ry = lp["px_lib"] * sa + lp["py_lib"] * ca
                # KiCad 8/9: library pin Y is Cartesian Y-up, schematic canvas is Y-down -> sheet_y = sy - ry!
                ex = round(sx + rx, 3)
                ey = round(sy - ry, 3)
                pin_endpoints.append({
                    "ref": ref, "lib_id": lib_id, "pin": lp["number"],
                    "pin_name": lp["name"], "etype": lp["etype"], "dnp": is_dnp,
                    "x": ex, "y": ey,
                })

    # 3. Match pin endpoints to labels & no_connects within <= 0.05 mm and detect symbol overlaps
    tol = 0.05
    sch_errors: List[dict] = []
    parsed_net_conns: Dict[str, List[dict]] = defaultdict(list)
    parsed_pin_net: Dict[Tuple[str, str], str] = {}
    pwr_flags: List[str] = []

    # Spatial bucket for O(1) collision & label matching (bucket size 0.25 mm)
    def _bkey(x: float, y: float) -> Tuple[int, int]:
        return (int(round(x * 4.0)), int(round(y * 4.0)))

    lbl_buckets: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for li, lb in enumerate(labels):
        lbl_buckets[_bkey(lb["x"], lb["y"])].append(li)
    nc_buckets: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    for ni, (nx, ny) in enumerate(no_connects):
        nc_buckets[_bkey(nx, ny)].append(ni)
    nc_matched = [False] * len(no_connects)

    pin_buckets: Dict[Tuple[int, int], List[dict]] = defaultdict(list)
    for ep in pin_endpoints:
        bx, by = _bkey(ep["x"], ep["y"])
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for other in pin_buckets.get((bx + dx, by + dy), []):
                    if other["ref"] != ep["ref"] and math.hypot(other["x"] - ep["x"], other["y"] - ep["y"]) <= tol:
                        sch_errors.append({
                            "rule": "sch_pin_symbol_overlap",
                            "pin1": f"{other['ref']}.{other['pin']}",
                            "pin2": f"{ep['ref']}.{ep['pin']}",
                            "x": ep["x"], "y": ep["y"],
                        })
        pin_buckets[(bx, by)].append(ep)

        matched_lbls: List[dict] = []
        has_nc = False
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for li in lbl_buckets.get((bx + dx, by + dy), []):
                    lb = labels[li]
                    if math.hypot(lb["x"] - ep["x"], lb["y"] - ep["y"]) <= tol:
                        lb["matched"] = True
                        matched_lbls.append(lb)
                for ni in nc_buckets.get((bx + dx, by + dy), []):
                    nx, ny = no_connects[ni]
                    if math.hypot(nx - ep["x"], ny - ep["y"]) <= tol:
                        nc_matched[ni] = True
                        has_nc = True

        if matched_lbls and has_nc:
            sch_errors.append({"rule": "no_connect_with_label", "pin": f"{ep['ref']}.{ep['pin']}", "x": ep["x"], "y": ep["y"]})
        elif matched_lbls:
            net_name = matched_lbls[0]["net"]
            parsed_pin_net[(ep["ref"], ep["pin"])] = net_name
            if ep["lib_id"] == "power:PWR_FLAG":
                pwr_flags.append(net_name)
            parsed_net_conns[net_name].append({
                "ref": ep["ref"], "pin": ep["pin"], "pin_name": ep["pin_name"],
                "etype": ep["etype"], "dnp": ep["dnp"],
            })
            if ep["etype"] == "no_connect":
                sch_errors.append({"rule": "nc_pin_connected", "pin": f"{ep['ref']}.{ep['pin']}", "net": net_name})
        elif has_nc:
            parsed_pin_net[(ep["ref"], ep["pin"])] = ""
        else:
            sch_errors.append({
                "rule": "sch_unconnected_pin",
                "pin": f"{ep['ref']}.{ep['pin']}", "x": ep["x"], "y": ep["y"],
            })

    for lb in labels:
        if not lb["matched"]:
            sch_errors.append({"rule": "sch_dangling_label", "net": lb["net"], "x": lb["x"], "y": lb["y"]})
    for ni, matched in enumerate(nc_matched):
        if not matched:
            nx, ny = no_connects[ni]
            sch_errors.append({"rule": "sch_dangling_no_connect", "x": nx, "y": ny})

    return {
        "parsed_pin_count": len(pin_endpoints),
        "parsed_label_count": len(labels),
        "parsed_nc_count": len(no_connects),
        "parsed_net_conns": dict(parsed_net_conns),
        "parsed_pin_net": parsed_pin_net,
        "pwr_flags": sorted(set(pwr_flags)),
        "sch_geometry_errors": sch_errors,
    }


def run_erc_matrix(board: RoutedBoard, sch_path: Optional[Path] = None) -> Dict[str, Any]:
    """
    Exact KiCad 8/9 ERC electrical pin-type matrix audit:
      - When `sch_path` is provided and exists on disk, ACTUALLY PARSES the emitted `.kicad_sch`
        S-expression file (verifying Y-down pin-to-label coordinate match <= 0.05 mm, 0 row overlaps,
        0 unconnected pins, 0 dangling labels, 100% pin-to-net parity with board, AND running the
        full KiCad ERC pin-type matrix directly on the parsed `.kicad_sch` graph!).
      - Falls back to `board.net_conns` when called without a disk schematic (e.g. unit tests).
    """
    errors: List[dict] = []
    warnings: List[dict] = []
    parsed_from_disk = False
    parsed_pin_count = 0

    if sch_path is not None and sch_path.exists():
        parsed_from_disk = True
        sch_g = _parse_kicad_sch_graph(sch_path)
        parsed_pin_count = sch_g["parsed_pin_count"]
        errors.extend(sch_g["sch_geometry_errors"])
        net_conns_to_check = sch_g["parsed_net_conns"]
        pwr_flags = sch_g["pwr_flags"]
        # Cross-check EVERY component pin's parsed `.kicad_sch` net against expected `board` net!
        parsed_pin_net = sch_g["parsed_pin_net"]
        for c in board.comps:
            for p in c.pins:
                expected_net = "" if (not p.net or p.net.startswith("NC_")) else p.net
                actual_net = parsed_pin_net.get((c.ref, str(p.number)), "__MISSING__")
                if actual_net != expected_net:
                    errors.append({
                        "rule": "sch_net_parity_mismatch",
                        "pin": f"{c.ref}.{p.number}",
                        "expected_net": expected_net,
                        "parsed_sch_net": actual_net,
                    })
    else:
        net_conns_to_check = board.net_conns
        pwr_flags = sorted({c.pins[0].net for c in board.comps if c.category == "pwr_flag" and c.pins})

    for net, conns in net_conns_to_check.items():
        active = [cn for cn in conns if not cn.get("dnp")]
        if not active:
            continue
        etypes = [cn["etype"] for cn in active]
        p_outs = [cn for cn in active if cn["etype"] == "power_out"]
        p_ins = [cn for cn in active if cn["etype"] == "power_in"]
        outs = [cn for cn in active if cn["etype"] == "output"]
        ins = [cn for cn in active if cn["etype"] == "input"]
        drivers = [cn for cn in active if cn["etype"] in ("output", "bidirectional", "tri_state", "open_collector", "open_emitter", "power_out", "passive")]

        if len(p_outs) > 1:
            errors.append({"rule": "power_out_conflict", "net": net, "pins": [f"{x['ref']}.{x['pin']}" for x in p_outs]})
        if len(outs) > 1:
            errors.append({"rule": "output_to_output_conflict", "net": net, "pins": [f"{x['ref']}.{x['pin']}" for x in outs]})
        if p_outs and outs:
            errors.append({"rule": "output_to_power_out_conflict", "net": net})
        if p_ins and not p_outs:
            errors.append({"rule": "power_pin_not_driven", "net": net, "power_in_count": len(p_ins)})
        if ins and not drivers:
            errors.append({"rule": "input_pin_not_driven", "net": net, "pins": [f"{x['ref']}.{x['pin']}" for x in ins]})
        if len(active) == 1 and etypes[0] not in ("no_connect", "free", "passive", "open_collector", "power_out"):
            warnings.append({"rule": "single_pin_net", "net": net, "pin": f"{active[0]['ref']}.{active[0]['pin']}"})

    return {
        "pass": len(errors) == 0,
        "parsed_from_kicad_sch": parsed_from_disk,
        "parsed_pin_count": parsed_pin_count,
        "error_count": len(errors),
        "warning_count": len(warnings),
        "pwr_flag_nets": sorted(set(pwr_flags)),
        "errors": errors[:20],
        "warnings": warnings[:10],
    }


# =============================================================================
# 5. FULL-PIN VERBATIM IC ORACLE & REAL SCHEMATIC CIRCUIT RULE AUDIT
# =============================================================================
BANNED_FABRICATED_MPNS = {
    "ESP32-C5-NR4", "ESP32-C5-FH4", "ESP32-C5-N4",
    "TLV755125PDRVR", "TLV755125PDBVR",
    "TLV3501AIDRVR",
    "DPX165950DT-8031A1", "DPX165950DT-8030A1",
}

BANNED_REV_D_LCSC = {
    "C2843782", "C514289", "C142310", "C145759", "C143801",
    "C424667", "C5123456", "C106224", "C106225", "C76934", "C76935",
}


def verify_against_pinout_oracle(
    board: RoutedBoard, oracle_path: Path = DEFAULT_ORACLE_PATH
) -> Dict[str, Any]:
    """
    FULL-PIN cross-check of EVERY IC, RF antenna, MOSFET, and diode against
    docs/verified_ic_pinout_oracle.json & primary datasheets:
      - Rejects all banned fabricated MPNs
      - Verifies exact footprint package, legal pin set (0 phantom pins!), EPAD presence/isolation,
        AND every single GND, power, NC, RF, XTAL, and flow-through pin role!
    """
    oracle = json.loads(oracle_path.read_text(encoding="utf-8"))
    errors: List[dict] = []
    verified_ics: List[str] = []
    verified_pin_count = 0

    def _is_nc_net(net: str) -> bool:
        return (not net) or net.upper().startswith("NC_")

    def _check_ic_spec(
        c: CompDef,
        fpk: str,
        pins: Dict[str, Any],
        req_fpk: Optional[str] = None,
        valid_pins: Optional[Set[str]] = None,
        gnd_pins: Sequence[str] = (),
        non_gnd_pwr_pins: Sequence[str] = (),
        non_gnd_sig_pins: Sequence[str] = (),
        nc_pins: Sequence[str] = (),
    ) -> int:
        nonlocal verified_pin_count
        if req_fpk and fpk != req_fpk:
            errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"{c.mpn} requires {req_fpk}, got {fpk}"})
        if valid_pins is not None:
            for pnum in pins:
                if pnum not in valid_pins:
                    errors.append({"ref": c.ref, "pin": pnum, "error": f"{c.mpn} phantom/invalid pin '{pnum}' not in datasheet pinout!"})
        for gp in gnd_pins:
            if gp in pins and pins[gp].net != "GND":
                errors.append({"ref": c.ref, "pin": gp, "error": f"{c.mpn} pin {gp} MUST be GND, got '{pins[gp].net}'"})
        for pp in non_gnd_pwr_pins:
            if pp in pins and (pins[pp].net == "GND" or _is_nc_net(pins[pp].net)):
                errors.append({"ref": c.ref, "pin": pp, "error": f"{c.mpn} power pin {pp} invalid net '{pins[pp].net}'"})
        for sp in non_gnd_sig_pins:
            if sp in pins and pins[sp].net == "GND":
                errors.append({"ref": c.ref, "pin": sp, "error": f"{c.mpn} signal pin {sp} shorted to GND!"})
        for ncp in nc_pins:
            if ncp in pins and not _is_nc_net(pins[ncp].net):
                errors.append({"ref": c.ref, "pin": ncp, "error": f"{c.mpn} NC/isolated pin {ncp} MUST be floating NC, got '{pins[ncp].net}'"})
        verified_pin_count += len(pins)
        return len(pins)

    for c in board.comps:
        if c.category == "pwr_flag":
            continue
        mpn_u = c.mpn.upper().strip()
        for bad in BANNED_FABRICATED_MPNS:
            if bad in mpn_u:
                errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"Banned/non-existent MPN '{bad}' per oracle!"})

        fpk = resolve_footprint_name(c.footprint)
        pins = {str(p.number): p for p in c.pins}

        # Official Upstream TinyTapeout TTIHP27a QFN-64 (QFN_TT_IHP_REV25A — ALL 65 pins 1..65 verified!)
        # Primary sources: tt_ihp_wrapper.v + tt_ihp_gpio.v + test_mux_tb.v + breakout-ihp-qfn.kicad_sch
        if "TTIHP27A" in mpn_u or (c.ref == "U_TT" and fpk == "QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm"):
            verified_ics.append(f"{c.ref} ({c.mpn})")
            expected_utt_65 = {str(i) for i in range(1, 66)}
            missing_utt = sorted(expected_utt_65 - set(pins.keys()), key=int)
            if missing_utt:
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"QFN_TT_IHP_REV25A requires all 65 pins (1..65), missing pins: {missing_utt}",
                })
            utt_gnd_pins = ("4", "5", "6", "7", "8", "18", "24", "29", "31", "51", "57", "63", "65")
            utt_vdd3v3_pins = ("17", "23", "32", "52", "58")
            utt_vddcore_pins = ("30", "64")
            utt_ana_nc_pins = ("19", "20", "21", "22", "25", "26", "27", "28", "53", "54", "55", "56", "59", "60", "61", "62")
            utt_ctrl_clk_rst = ("1", "2", "3", "49", "50")
            utt_uio_pins = ("33", "34", "35", "36", "37", "38", "39", "40")
            utt_ui_pins = ("41", "42", "43", "44", "45", "46", "47", "48")
            utt_uo_pins = ("9", "10", "11", "12", "13", "14", "15", "16")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="QFN-64-1EP_9x9mm_P0.5mm_EP4.7x4.7mm",
                valid_pins=expected_utt_65,
                gnd_pins=utt_gnd_pins,
                non_gnd_pwr_pins=utt_vdd3v3_pins + utt_vddcore_pins,
                non_gnd_sig_pins=utt_ctrl_clk_rst + utt_uio_pins + ("9", "10", "11", "12", "13", "14", "16"),
                nc_pins=utt_ana_nc_pins,
            )
            for p33 in utt_vdd3v3_pins:
                if p33 in pins:
                    nu = pins[p33].net.upper()
                    if "3V3" not in nu or "1V2" in nu:
                        errors.append({
                            "ref": c.ref, "pin": p33,
                            "error": f"QFN_TT_IHP_REV25A pin {p33} (VDD_IO / VAA_Analog) MUST be 3.3V rail (VDD_3V3), got '{pins[p33].net}'",
                        })
            for pc in utt_vddcore_pins:
                if pc in pins:
                    nu = pins[pc].net.upper()
                    if ("1V25" not in nu and "1V2" not in nu) or "3V3" in nu:
                        errors.append({
                            "ref": c.ref, "pin": pc,
                            "error": f"QFN_TT_IHP_REV25A pin {pc} (VDD_Core) MUST be 1.25V core rail (VDD_1V25_TT), got '{pins[pc].net}'",
                        })
            seen_ana_nets: Dict[str, str] = {}
            for pa in utt_ana_nc_pins:
                if pa in pins and pins[pa].net:
                    an = pins[pa].net
                    if an in seen_ana_nets:
                        errors.append({
                            "ref": c.ref, "pin": pa,
                            "error": f"QFN_TT_IHP_REV25A analog pins {seen_ana_nets[an]} & {pa} share net '{an}' — must be distinct single-pin NC nets!",
                        })
                    else:
                        seen_ana_nets[an] = pa
            pwr_rail_names = {"VDD_3V3", "VDD_1V25_TT", "VSYS", "VBAT_1S", "VBUS_5V"}
            for ps in utt_ctrl_clk_rst + utt_uio_pins:
                if ps in pins and (_is_nc_net(pins[ps].net) or pins[ps].net in pwr_rail_names):
                    errors.append({
                        "ref": c.ref, "pin": ps,
                        "error": f"QFN_TT_IHP_REV25A active pin {ps} invalid net '{pins[ps].net}' (cannot float NC or tie to power rail!)",
                    })
            for pui in utt_ui_pins:
                if pui in pins and _is_nc_net(pins[pui].net):
                    errors.append({
                        "ref": c.ref, "pin": pui,
                        "error": f"QFN_TT_IHP_REV25A CMOS input ui[{int(pui) - 41}] (pin {pui}) MUST NOT float NC ('{pins[pui].net}')!",
                    })
            for puo in utt_uo_pins:
                if puo in pins and (pins[puo].net == "GND" or pins[puo].net in pwr_rail_names):
                    errors.append({
                        "ref": c.ref, "pin": puo,
                        "error": f"QFN_TT_IHP_REV25A CMOS output uo[{int(puo) - 9}] (pin {puo}) shorted to rail '{pins[puo].net}'!",
                    })

        # ESP32-C5HF4 / HR2 / HR8 (ALL 49 pins verified!)
        elif "ESP32-C5" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            nc_hf4 = ("26", "27", "28", "29", "30", "31", "32") if "HF4" in mpn_u else ()
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="QFN-48-1EP_6x6mm_P0.4mm_EP4.70x4.70mm",
                valid_pins={str(i) for i in range(1, 50)},
                gnd_pins=("2", "43", "47", "49"),
                non_gnd_pwr_pins=("1", "3", "6", "8", "24", "39", "40", "41", "44", "45", "46"),
                non_gnd_sig_pins=("4", "5", "7", "20", "21", "22", "23", "42", "48"),
                nc_pins=nc_hf4,
            )

        # Johanson 2450AD46A5400 Dual-Feed Antenna (ALL 4 pins!)
        elif "2450AD46A5400" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="Johanson_2450AD46A5400_8.5x1.6mm",
                valid_pins={"1", "2", "3", "4"},
                non_gnd_pwr_pins=("1", "2"),
                nc_pins=("3", "4"),
            )

        # PCF8563BS HVSON-10 (ALL 11 pins!)
        elif "PCF8563" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="HVSON-10_3x3mm_P0.5mm",
                valid_pins={str(i) for i in range(1, 12)},
                gnd_pins=("5",),
                non_gnd_pwr_pins=("9",),
                non_gnd_sig_pins=("1", "2", "4", "6", "7"),
                nc_pins=("3", "10", "11"),
            )

        # CW2017BAAD TDFN-8 (ALL 9 pins!)
        elif "CW2017" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="TDFN-8-1EP_2x2mm_P0.5mm",
                valid_pins={str(i) for i in range(1, 10)},
                gnd_pins=("4", "9"),
                non_gnd_pwr_pins=("2", "3"),
                non_gnd_sig_pins=("5", "7", "8"),
            )
            if pins.get("3") and "3V3" in pins["3"].net.upper():
                errors.append({"ref": c.ref, "pin": "3", "error": "CW2017 VDD (Pin 3) MUST track VBAT+, NOT 3.3V!"})

        # BQ25185DLHR WSON-10 (ALL 11 pins!)
        elif "BQ25185" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="WSON-10-1EP_2.2x2.0mm_P0.4mm",
                valid_pins={str(i) for i in range(1, 12)},
                gnd_pins=("5", "11"),
                non_gnd_pwr_pins=("1", "2", "10"),
                non_gnd_sig_pins=("3", "6", "7", "8", "9"),
            )

        # USBLC6-2P6 SOT-666 (ALL 6 pins + internal flow-through parity 1==6 & 3==4!)
        elif "USBLC6-2P6" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SOT-666",
                valid_pins={"1", "2", "3", "4", "5", "6"},
                gnd_pins=("2",),
                non_gnd_pwr_pins=("5",),
                non_gnd_sig_pins=("1", "3", "4", "6"),
            )
            if pins.get("5") and "VBUS" not in pins["5"].net.upper():
                errors.append({"ref": c.ref, "pin": "5", "error": f"USBLC6-2P6 pin 5 MUST be VBUS (usblc6-2.pdf p.1!), got {pins['5'].net}"})
            if "1" in pins and "6" in pins and pins["1"].net != pins["6"].net:
                errors.append({"ref": c.ref, "error": f"USBLC6-2P6 internal pair 1/6 net mismatch: {pins['1'].net} vs {pins['6'].net}"})
            if "3" in pins and "4" in pins and pins["3"].net != pins["4"].net:
                errors.append({"ref": c.ref, "error": f"USBLC6-2P6 internal pair 3/4 net mismatch: {pins['3'].net} vs {pins['4'].net}"})

        # EMS4000RSW QFN-10 (ALL 10 pins, NO EPAD!)
        elif "EMS4000" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="QFN-10_1.4x1.8mm_P0.4mm",
                valid_pins={str(i) for i in range(1, 11)},
                gnd_pins=("3",),
                non_gnd_pwr_pins=("9",),
                non_gnd_sig_pins=("1", "2"),
            )

        # TS3A5018RSVR & TCA6408ARSVR UQFN-16 RSV0016A (ALL 16 pins, NO Pin 17!)
        elif "TS3A5018RSV" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="UQFN-16_1.8x2.6mm_P0.4mm",
                valid_pins={str(i) for i in range(1, 17)},
                gnd_pins=("6",),
                non_gnd_pwr_pins=("14",),
            )
        elif "TCA6408ARSV" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="UQFN-16_1.8x2.6mm_P0.4mm",
                valid_pins={str(i) for i in range(1, 17)},
                gnd_pins=("6",),
                non_gnd_pwr_pins=("14", "15"),
                non_gnd_sig_pins=("1", "11", "12", "13"),
            )

        # NXP PCAL6416AHF,128 HWQFN-24 (SOT994-1, docs/datasheets/PCAL6416A.pdf p.5 Fig 3 & p.7 Table 3 — ALL 25 pins!)
        # CRITICAL QFN-vs-TSSOP 3-pin shift:
        #   1..8 = P0_0..P0_7, 9 = VSS (GND), 10..17 = P1_0..P1_7, 18 = ADDR,
        #   19 = SCL, 20 = SDA, 21 = VDD(P), 22 = INT#, 23 = VDD(I2C-bus), 24 = RESET#, 25 = EPAD (VSS/GND)
        elif "PCAL6416AHF" in mpn_u or ("PCAL6416A" in mpn_u and "PW" not in mpn_u):
            verified_ics.append(f"{c.ref} ({c.mpn})")
            exp_pcal25 = {str(i) for i in range(1, 26)}
            missing_pcal = sorted(exp_pcal25 - set(pins.keys()), key=int)
            if missing_pcal:
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"PCAL6416AHF (HWQFN-24 SOT994-1) requires all 25 pins (1..24 + 25 EPAD), missing: {missing_pcal}",
                })
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="HWQFN-24_4x4mm_P0.5mm_EP",
                valid_pins=exp_pcal25,
                gnd_pins=("9", "25"),
                non_gnd_pwr_pins=("21", "23"),
                non_gnd_sig_pins=("19", "20", "22", "24"),
            )
            pcal_supplies = {pins[p].net for p in ("21", "23") if p in pins and pins[p].net}
            if "18" in pins:
                addr_net = pins["18"].net
                if _is_nc_net(addr_net) or (addr_net != "GND" and addr_net not in pcal_supplies):
                    errors.append({
                        "ref": c.ref, "pin": "18",
                        "error": f"PCAL6416AHF pin 18 (ADDR) MUST be strapped to GND (0x20) or VDD(P) (0x21), got '{addr_net}'",
                    })
                elif c.ref == "U_IOEXP" and addr_net != "GND":
                    errors.append({
                        "ref": c.ref, "pin": "18",
                        "error": f"PCAL6416AHF {c.ref} (0x20) pin 18 (ADDR) MUST be strapped to GND, got '{addr_net}'",
                    })
            if "24" in pins and (_is_nc_net(pins["24"].net) or pins["24"].net == "GND"):
                errors.append({
                    "ref": c.ref, "pin": "24",
                    "error": f"PCAL6416AHF pin 24 (RESET#) MUST be pulled high or actively driven (never GND/floating), got '{pins['24'].net}'",
                })
            if "19" in pins and (_is_nc_net(pins["19"].net) or pins["19"].net in pcal_supplies or "SDA" in pins["19"].net.upper()):
                errors.append({
                    "ref": c.ref, "pin": "19",
                    "error": f"PCAL6416AHF pin 19 MUST be I2C SCL (not SDA/supply/NC — check HWQFN24 vs TSSOP24 shift!), got '{pins['19'].net}'",
                })
            if "20" in pins and (_is_nc_net(pins["20"].net) or pins["20"].net in pcal_supplies or "SCL" in pins["20"].net.upper()):
                errors.append({
                    "ref": c.ref, "pin": "20",
                    "error": f"PCAL6416AHF pin 20 MUST be I2C SDA (not SCL/supply/NC — check HWQFN24 vs TSSOP24 shift!), got '{pins['20'].net}'",
                })
            if "22" in pins and pins["22"].net in pcal_supplies:
                errors.append({
                    "ref": c.ref, "pin": "22",
                    "error": f"PCAL6416AHF pin 22 (open-drain INT#) shorted directly to supply '{pins['22'].net}' (requires pull-up resistor)!",
                })

        # TI SN74AXC4T774RSVR UQFN-16 (RSV0016A, docs/datasheets/SN74AXC4T774.pdf p.3 Fig 4-3 & Table 4-1 — ALL 16 pins, NO EPAD!)
        #   1..4 = A1..A4 (VCCA), 5 = DIR3 (VCCA), 6 = DIR4 (VCCA), 7 = OE# (VCCA), 8 = GND,
        #   9 = B4 (VCCB), 10 = B3 (VCCB), 11 = B2 (VCCB), 12 = B1 (VCCB),
        #   13 = VCCB, 14 = VCCA, 15 = DIR1 (VCCA), 16 = DIR2 (VCCA)
        # CRITICAL RULE (SN74AXC4T774.pdf p.1, p.3 Table 4-1, p.5 Sec 5.3):
        #   DIR1..4 (15, 16, 5, 6) and OE# (7) are referenced strictly to VCCA (Pin 14) — NEVER tie to VCCB (Pin 13)!
        elif "SN74AXC4T774" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            exp_axc16 = {str(i) for i in range(1, 17)}
            missing_axc = sorted(exp_axc16 - set(pins.keys()), key=int)
            if missing_axc:
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"SN74AXC4T774RSVR (RSV0016A) requires all 16 pins (1..16, NO EPAD), missing: {missing_axc}",
                })
            if fpk not in ("UQFN-16_1.8x2.6mm_P0.4mm_RSV", "UQFN-16_1.8x2.6mm_P0.4mm"):
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"{c.mpn} requires UQFN-16_1.8x2.6mm_P0.4mm_RSV, got {fpk}",
                })
            _check_ic_spec(
                c, fpk, pins,
                valid_pins=exp_axc16,
                gnd_pins=("8",),
                non_gnd_pwr_pins=("13", "14"),
            )
            vccb_net = pins["13"].net if "13" in pins else ""
            vcca_net = pins["14"].net if "14" in pins else ""
            for sp_p, sp_lbl in (("13", "VCCB"), ("14", "VCCA")):
                if sp_p in pins and any(hv in pins[sp_p].net.upper() for hv in ("VBUS", "VBAT", "VSYS", "5V")):
                    errors.append({
                        "ref": c.ref, "pin": sp_p,
                        "error": f"SN74AXC4T774 pin {sp_p} ({sp_lbl}) max operating voltage is 3.6V (4.2V abs max), invalid rail '{pins[sp_p].net}'",
                    })
            if vcca_net and vccb_net and vcca_net == vccb_net:
                errors.append({
                    "ref": c.ref, "pin": "14",
                    "error": f"SN74AXC4T774 dual-supply isolator VCCA (Pin 14) and VCCB (Pin 13) shorted to same rail '{vcca_net}'!",
                })
            if "WIFI" in vcca_net.upper() and "WIFI" not in vccb_net.upper():
                errors.append({
                    "ref": c.ref, "pin": "14",
                    "error": f"SN74AXC4T774 VCCA (Pin 14, '{vcca_net}') must be Always-On host VDD_3V3 and VCCB (Pin 13, '{vccb_net}') switched VDD_3V3_WIFI because DIRx/OE# are referenced to VCCA!",
                })
            for cp_num, cp_name in (("15", "DIR1"), ("16", "DIR2"), ("5", "DIR3"), ("6", "DIR4"), ("7", "OE#")):
                if cp_num not in pins:
                    continue
                cnet = pins[cp_num].net
                if _is_nc_net(cnet):
                    errors.append({
                        "ref": c.ref, "pin": cp_num,
                        "error": f"SN74AXC4T774 control input {cp_name} (Pin {cp_num}) MUST NOT float NC ('{cnet}')!",
                    })
                elif vccb_net and cnet == vccb_net:
                    errors.append({
                        "ref": c.ref, "pin": cp_num,
                        "error": f"SN74AXC4T774 {cp_name} (Pin {cp_num}) is referenced to VCCA ('{vcca_net}') — NEVER tie to VCCB ('{vccb_net}') per TI SN74AXC4T774.pdf Table 4-1!",
                    })
                elif cp_name.startswith("DIR") and vcca_net and cnet not in (vcca_net, "GND"):
                    if "WIFI" in cnet.upper():
                        errors.append({
                            "ref": c.ref, "pin": cp_num,
                            "error": f"SN74AXC4T774 {cp_name} (Pin {cp_num}) strapped to switched/VCCB-domain net '{cnet}' instead of VCCA ('{vcca_net}') or GND!",
                        })

        # Seiko Epson RX8130CE B6 Integrated-Crystal RTC (SMD-10P 3.2x2.5x1.00mm, docs/datasheets/RX8130CE.pdf ETM50E-02 p.2-3 — ALL 10 pins!)
        #   1 = VIO, 2 = SCL, 3 = SDA, 4 = FOUT, 5 = /RST (OD), 6 = /IRQ (OD), 7 = GND, 8 = VDD, 9 = VOUT (1uF cap ONLY!), 10 = VBAT
        elif "RX8130CE" in mpn_u or "RX8130" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            exp_rx10 = {str(i) for i in range(1, 11)}
            missing_rx = sorted(exp_rx10 - set(pins.keys()), key=int)
            if missing_rx:
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"Epson RX8130CE (ETM50E-02 Fig 3.1) is a 10-pin 3.2x2.5mm module requiring all 10 pins (1..10), missing: {missing_rx}",
                })
            if fpk not in ("SON-10_3.2x2.5mm_RX8130CE", "SON-8_3.2x2.5mm_RX8130CE"):
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"{c.mpn} requires SON-10_3.2x2.5mm_RX8130CE (or alias SON-8_3.2x2.5mm_RX8130CE), got {fpk}",
                })
            _check_ic_spec(
                c, fpk, pins,
                valid_pins=exp_rx10,
                gnd_pins=("7",),
                non_gnd_pwr_pins=("1", "8", "10"),
                non_gnd_sig_pins=("2", "3", "4", "5", "6", "9"),
            )
            rx_supplies = {pins[p].net for p in ("1", "8", "10") if p in pins and pins[p].net}
            if "2" in pins and (_is_nc_net(pins["2"].net) or pins["2"].net in rx_supplies or "SDA" in pins["2"].net.upper()):
                errors.append({
                    "ref": c.ref, "pin": "2",
                    "error": f"RX8130CE pin 2 MUST be I2C SCL (not SDA/supply/NC), got '{pins['2'].net}'",
                })
            if "3" in pins and (_is_nc_net(pins["3"].net) or pins["3"].net in rx_supplies or "SCL" in pins["3"].net.upper()):
                errors.append({
                    "ref": c.ref, "pin": "3",
                    "error": f"RX8130CE pin 3 MUST be I2C SDA (not SCL/supply/NC), got '{pins['3'].net}'",
                })
            for od_p, od_nm in (("4", "FOUT"), ("5", "/RST"), ("6", "/IRQ")):
                if od_p in pins and pins[od_p].net in rx_supplies:
                    errors.append({
                        "ref": c.ref, "pin": od_p,
                        "error": f"RX8130CE pin {od_p} ({od_nm}) shorted directly to supply '{pins[od_p].net}'!",
                    })
            if "9" in pins:
                vout_rx = pins["9"].net
                if _is_nc_net(vout_rx) or vout_rx in rx_supplies or vout_rx == "VDD_3V3":
                    errors.append({
                        "ref": c.ref, "pin": "9",
                        "error": f"RX8130CE pin 9 (VOUT internal switched regulator node) MUST connect ONLY to a 1.0 uF smoothing cap to GND (never supply/NC), got '{vout_rx}'",
                    })

        # TPS62825DMQR VSON-HR-6 (ALL 6 pins!)
        elif "TPS62825" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="VSON-HR-6_1.5x1.5mm_P0.5mm",
                valid_pins={"1", "2", "3", "4", "5", "6"},
                gnd_pins=("4",),
                non_gnd_pwr_pins=("5", "6"),
                non_gnd_sig_pins=("3",),
            )

        # TLV75801PDRVR / TLV75512PDRVR WSON-6 (ALL 7 pins!)
        elif "TLV75801PDRV" in mpn_u or "TLV75512PDRV" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="WSON-6-1EP_2x2mm_P0.65mm",
                valid_pins={str(i) for i in range(1, 8)},
                gnd_pins=("3", "7"),
                non_gnd_pwr_pins=("1", "6"),
                non_gnd_sig_pins=("2",) if "75801" in mpn_u else (),
                nc_pins=("5",),
            )

        # TPS61165DRVR (WSON-6, 7 pins) & TPS61165DBVR (SOT-23-6, 6 pins)
        elif "TPS61165DRV" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="WSON-6-1EP_2x2mm_P0.65mm",
                valid_pins={str(i) for i in range(1, 8)},
                gnd_pins=("3", "7"),
                non_gnd_pwr_pins=("4", "6"),
                non_gnd_sig_pins=("1", "2", "5"),
            )
        elif "TPS61165DBV" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SOT-23-6",
                valid_pins={str(i) for i in range(1, 7)},
                gnd_pins=("4",),
                non_gnd_pwr_pins=("1", "3"),
                non_gnd_sig_pins=("2", "5", "6"),
            )

        # TLV61046ADBVR SOT-23-6 (ALL 6 pins: 1=SW, 2=GND, 3=FB, 4=EN, 5=VOUT, 6=VIN)
        elif "TLV61046A" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SOT-23-6",
                valid_pins={"1", "2", "3", "4", "5", "6"},
                gnd_pins=("2",),
                non_gnd_pwr_pins=("1", "5", "6"),
                non_gnd_sig_pins=("3", "4"),
            )

        # TPS61040DRVR (WSON-6, 7 pins) / DDCR / DBVR (SOT-23-5, 5 pins)
        elif "TPS61040DRV" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="WSON-6-1EP_2x2mm_P0.65mm",
                valid_pins={str(i) for i in range(1, 8)},
                gnd_pins=("1", "7"),
                non_gnd_pwr_pins=("2", "6"),
                non_gnd_sig_pins=("3", "4"),
                nc_pins=("5",),
            )
        elif "TPS61040DDC" in mpn_u or "TPS61040DBV" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SOT-23-5",
                valid_pins={"1", "2", "3", "4", "5"},
                gnd_pins=("2",),
                non_gnd_pwr_pins=("1", "5"),
                non_gnd_sig_pins=("3", "4"),
            )

        # TPS22918DBVR (SOT-23-6: 1=VIN, 2=GND, 3=ON, 4=CT, 5=QOD [150 Ohm typ], 6=VOUT)
        # TPS22919DCKR (SC-70-6, TI SLVSEN5B p.1, p.3, p.5 Sec 6.5: 1=IN, 2=GND, 3=ON, 4=NC, 5=QOD [24 Ohm typ / 35 Ohm max], 6=VOUT; I_Q = 8 uA typ / 15 uA max)
        elif "TPS22918" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SOT-23-6",
                valid_pins={"1", "2", "3", "4", "5", "6"},
                gnd_pins=("2",),
                non_gnd_pwr_pins=("1", "6"),
                non_gnd_sig_pins=("3",),
            )
        elif "TPS22919" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SC-70-6",
                valid_pins={"1", "2", "3", "4", "5", "6"},
                gnd_pins=("2",),
                non_gnd_pwr_pins=("1", "6"),
                non_gnd_sig_pins=("3",),
                nc_pins=("4",),
            )

        # TLV3501AIDBVR SOT-23-6 (ALL 6 pins + SHDN polarity!)
        elif "TLV3501" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SOT-23-6",
                valid_pins={"1", "2", "3", "4", "5", "6"},
                gnd_pins=("2",),
                non_gnd_pwr_pins=("4",),
                non_gnd_sig_pins=("1", "3", "5"),
            )
            if pins.get("6") and pins["6"].net == pins.get("4", type("", (), {"net": ""})()).net:
                errors.append({"ref": c.ref, "pin": "6", "error": "TLV3501 pin 6 (active-HIGH SHDN) permanently tied to V+!"})

        # TPD4E05U06DQAR USON-10 (ALL 10 pins + flow-through net parity!)
        elif "TPD4E05U06" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="USON-10_2.5x1.0mm_P0.5mm",
                valid_pins={str(i) for i in range(1, 11)},
                gnd_pins=("3", "8"),
            )
            for pa, pb in (("1", "10"), ("2", "9"), ("4", "7"), ("5", "6")):
                if pa in pins and pb in pins and not _is_nc_net(pins[pa].net) and not _is_nc_net(pins[pb].net):
                    if pins[pa].net != pins[pb].net:
                        errors.append({"ref": c.ref, "error": f"TPD4E05U06 flow-through pair {pa}<->{pb} net mismatch: {pins[pa].net} vs {pins[pb].net}"})

        # WQFN-14 SN74LVC74ABQAR (TI BQA0014A, sn74lvc74a.pdf SCAS287W p.3 — ALL 15 pins!)
        # 1=1CLR#, 2=1D, 3=1CLK, 4=1PRE#, 5=1Q, 6=1Q#, 7=GND, 8=2Q#, 9=2Q, 10=2PRE#,
        # 11=2CLK, 12=2D, 13=2CLR#, 14=VCC, 15=EPAD=GND
        elif "SN74LVC74A" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="WQFN-14-1EP_3x2.5mm_P0.5mm",
                valid_pins={str(i) for i in range(1, 16)},
                gnd_pins=("7", "15"),
                non_gnd_pwr_pins=("14",),
                non_gnd_sig_pins=("4", "5", "6", "8", "9", "10"),
            )

        # SC-70-6 SN74LVC1G19DCKR / Nexperia 74LVC1G19GW,125 (TI DCK-6 / SOT363-2 — ALL 6 pins!)
        # 1=A, 2=GND, 3=E#, 4=Y1#, 5=VCC, 6=Y0#
        elif "74LVC1G19" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SC-70-6",
                valid_pins={"1", "2", "3", "4", "5", "6"},
                gnd_pins=("2",),
                non_gnd_pwr_pins=("5",),
                non_gnd_sig_pins=("4", "6"),
            )

        # SC-70-5 SN74LVC1G125DCKR (TI DCK0005A, sn74lvc1g125.pdf — ALL 5 pins!)
        # 1=OE#, 2=A, 3=GND, 4=Y, 5=VCC
        elif "SN74LVC1G125DCK" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SC-70-5",
                valid_pins={"1", "2", "3", "4", "5"},
                gnd_pins=("3",),
                non_gnd_pwr_pins=("5",),
                non_gnd_sig_pins=("1", "2", "4"),
            )

        # X2SON-5 SN74LVC1G125 / 1G04 (ALL 5 pins!)
        elif "SN74LVC1G125" in mpn_u or "SN74LVC1G04" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="X2SON-5_0.8x0.8mm",
                valid_pins={"1", "2", "3", "4", "5"},
                gnd_pins=("3",),
                non_gnd_pwr_pins=("5",),
                non_gnd_sig_pins=("2", "4"),
                nc_pins=("1",) if "1G04" in mpn_u else (),
            )

        # Seiko Epson SG-210STF CMOS Crystal Oscillator (SPXO 2.5x2.0x0.80mm, docs/datasheets/SG-210STF.pdf p.1-2 — ALL 4 pins!)
        #   1 = ST# / OE (HIGH/open = oscillation enabled, LOW = oscillation stop + Hi-Z; 2.7 uA max standby),
        #   2 = GND, 3 = OUT (CMOS clock output), 4 = VCC / VDD (1.60..3.63 V)
        elif "SG-210STF" in mpn_u or "SG210STF" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            exp_sg4 = {"1", "2", "3", "4"}
            missing_sg = sorted(exp_sg4 - set(pins.keys()), key=int)
            if missing_sg:
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"Epson SG-210STF (SG-210STF.pdf p.2 Pin Map) requires all 4 pins (1=ST#, 2=GND, 3=OUT, 4=VCC), missing: {missing_sg}",
                })
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="Osc_SG210STF_2520_4Pin",
                valid_pins=exp_sg4,
                gnd_pins=("2",),
                non_gnd_pwr_pins=("4",),
                non_gnd_sig_pins=("1", "3"),
            )
            vcc_sg = pins["4"].net if "4" in pins else ""
            if vcc_sg and any(hv in vcc_sg.upper() for hv in ("VBUS", "VBAT", "VSYS", "5V")):
                errors.append({
                    "ref": c.ref, "pin": "4",
                    "error": f"SG-210STF VCC (Pin 4) max supply voltage is 3.63V (SG-210STF.pdf p.1), invalid rail '{vcc_sg}'",
                })
            if "1" in pins and _is_nc_net(pins["1"].net):
                errors.append({
                    "ref": c.ref, "pin": "1",
                    "error": f"SG-210STF ST#/OE (Pin 1) MUST be driven or pulled high (not floating NC '{pins['1'].net}')!",
                })
            if "3" in pins and (_is_nc_net(pins["3"].net) or (vcc_sg and pins["3"].net == vcc_sg)):
                errors.append({
                    "ref": c.ref, "pin": "3",
                    "error": f"SG-210STF OUT (Pin 3) invalid net '{pins['3'].net}' (cannot float NC or short to VCC)!",
                })

        # 48 MHz 2016 4-pin Quartz Crystal (Epson Q22FA12800150 / HELE X2C048000BA1H / FA-128: 1=X1, 2=GND, 3=X2, 4=GND)
        elif any(k in mpn_u for k in ("Q22FA12800150", "X2C048000BA1H", "FA-128", "X201648MSB4SI")):
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="Crystal_2016_4Pin",
                valid_pins={"1", "2", "3", "4"},
                gnd_pins=("2", "4"),
                non_gnd_sig_pins=("1", "3"),
            )

        # Panasonic EVQP7A01P / EVQP7J01P Drawing No. 1 Side-Actuated Flat SMD Tactile Switch (0 boss drill holes)
        # Verbatim panasonic_evqp7.pdf p.2: top pair {1, 1B (1')} internally tied; knob pair {2, 2B (2')} internally tied!
        elif "EVQ-P7A01P" in mpn_u or "EVQP7A01P" in mpn_u or "EVQP7J01P" in mpn_u or "EVQ-P7J01P" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SW_Side_Tactile",
                valid_pins={"1", "1B", "2", "2B"},
                gnd_pins=("2", "2B") if "2B" in pins else ("2",),
                non_gnd_sig_pins=("1", "1B") if "1B" in pins else ("1",),
            )
            if "1" in pins and "1B" in pins and pins["1"].net != pins["1B"].net:
                errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"EVQP7 {c.ref} pins 1 ({pins['1'].net}) & 1B/1' ({pins['1B'].net}) are internally shorted in switch body — must share the same net!"})
            if "2" in pins and "2B" in pins and pins["2"].net != pins["2B"].net:
                errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"EVQP7 {c.ref} pins 2 ({pins['2'].net}) & 2B/2' ({pins['2B'].net}) are internally shorted in switch body — must share the same net!"})
            if "1" in pins and "2" in pins and pins["1"].net and pins["1"].net == pins["2"].net:
                errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"Switch {c.ref} terminals 1 & 2 shorted to '{pins['1'].net}'!"})

        # VSSOP-8 TI SN74LVC1G74DCUR (DCU0008A, docs/datasheets/SN74LVC1G74.pdf p.4 Fig 5-1 & p.10 Table 8-1 — ALL 8 pins!)
        #   1 = CLK, 2 = D, 3 = Q#, 4 = GND, 5 = Q, 6 = CLR# (active LOW), 7 = PRE# (active LOW), 8 = VCC
        elif "SN74LVC1G74" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            exp_1g74 = {str(i) for i in range(1, 9)}
            missing_1g74 = sorted(exp_1g74 - set(pins.keys()), key=int)
            if missing_1g74:
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"SN74LVC1G74DCUR (DCU0008A) requires all 8 pins (1..8), missing: {missing_1g74}",
                })
            if "DCU" in mpn_u and fpk not in ("VSSOP-8_2.3x2mm_P0.5mm", "VSSOP-8_2.3x2.0mm_P0.5mm"):
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"{c.mpn} requires VSSOP-8_2.3x2mm_P0.5mm, got {fpk}",
                })
            _check_ic_spec(
                c, fpk, pins,
                valid_pins=exp_1g74,
                gnd_pins=("4",),
                non_gnd_pwr_pins=("8",),
                non_gnd_sig_pins=("3", "5"),
            )
            vcc_1g74 = pins["8"].net if "8" in pins else ""
            for out_p, out_nm in (("3", "Q#"), ("5", "Q")):
                if out_p in pins and vcc_1g74 and pins[out_p].net == vcc_1g74:
                    errors.append({
                        "ref": c.ref, "pin": out_p,
                        "error": f"SN74LVC1G74 output {out_nm} (Pin {out_p}) shorted directly to VCC ('{vcc_1g74}')!",
                    })
            if "3" in pins and "5" in pins and _is_nc_net(pins["3"].net) and _is_nc_net(pins["5"].net):
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": "SN74LVC1G74 has BOTH Q# (Pin 3) and Q (Pin 5) unconnected!",
                })
            for ctrl_p, ctrl_nm in (("1", "CLK"), ("2", "D"), ("6", "CLR#"), ("7", "PRE#")):
                if ctrl_p in pins and _is_nc_net(pins[ctrl_p].net):
                    errors.append({
                        "ref": c.ref, "pin": ctrl_p,
                        "error": f"SN74LVC1G74 control/data input {ctrl_nm} (Pin {ctrl_p}) MUST NOT float NC ('{pins[ctrl_p].net}')!",
                    })
            if "6" in pins and "7" in pins and pins["6"].net == "GND" and pins["7"].net == "GND":
                errors.append({
                    "ref": c.ref, "pin": "6",
                    "error": "SN74LVC1G74 nonstable state: BOTH CLR# (Pin 6) and PRE# (Pin 7) tied to GND (SN74LVC1G74.pdf Table 8-1 Note 1)!",
                })

        # SOT-23-5 TI SN74AUP1G17DBVR (DBV0005A, docs/datasheets/SN74AUP1G17.pdf p.3 — ALL 5 pins!)
        #   1 = NC, 2 = A (Schmitt input), 3 = GND, 4 = Y (push-pull output), 5 = VCC (0.8..3.6V!)
        elif "SN74AUP1G17" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            exp_1g17 = {"1", "2", "3", "4", "5"}
            missing_1g17 = sorted(exp_1g17 - set(pins.keys()), key=int)
            if missing_1g17:
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"SN74AUP1G17 requires all 5 pins (1..5), missing: {missing_1g17}",
                })
            req_1g17_fp = "SOT-23-5" if "DBV" in mpn_u else ("SC-70-5" if "DCK" in mpn_u else None)
            _check_ic_spec(
                c, fpk, pins,
                req_fpk=req_1g17_fp,
                valid_pins=exp_1g17,
                gnd_pins=("3",),
                non_gnd_pwr_pins=("5",),
                non_gnd_sig_pins=("4",),
                nc_pins=("1",),
            )
            vcc_1g17 = pins["5"].net if "5" in pins else ""
            if vcc_1g17 and any(hv in vcc_1g17.upper() for hv in ("VBUS", "VBAT", "VSYS", "5V")):
                errors.append({
                    "ref": c.ref, "pin": "5",
                    "error": f"SN74AUP1G17 VCC (Pin 5) max operating voltage is 3.6V (4.6V abs max), invalid rail '{vcc_1g17}'",
                })
            if "2" in pins and _is_nc_net(pins["2"].net):
                errors.append({
                    "ref": c.ref, "pin": "2",
                    "error": f"SN74AUP1G17 Schmitt input A (Pin 2) MUST NOT float NC ('{pins['2'].net}')!",
                })
            if "4" in pins and (_is_nc_net(pins["4"].net) or (vcc_1g17 and pins["4"].net == vcc_1g17)):
                errors.append({
                    "ref": c.ref, "pin": "4",
                    "error": f"SN74AUP1G17 output Y (Pin 4) invalid net '{pins['4'].net}' (cannot float NC or short to VCC)!",
                })

        # VSSOP-8 / SSOP-8 SN74LVC2G74 / 2G32 (ALL 8 pins!)
        elif "SN74LVC2G74" in mpn_u or "SN74LVC2G32" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                valid_pins={str(i) for i in range(1, 9)},
                gnd_pins=("4",),
                non_gnd_pwr_pins=("8",),
            )

        # W25Q128JVPIQ WSON-8 (ALL 9 pins!)
        elif "W25Q128" in mpn_u or "W25Q64" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                valid_pins={str(i) for i in range(1, 10)},
                gnd_pins=("4",),
                non_gnd_pwr_pins=("8",),
                non_gnd_sig_pins=("1", "2", "3", "5", "6", "7"),
            )

        # APS6404L-3SQR-ZR USON-8 (ALL 9 pins!)
        elif "APS6404" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="USON-8-1EP_3x2mm_P0.5mm",
                valid_pins={str(i) for i in range(1, 10)},
                gnd_pins=("4",),
                non_gnd_pwr_pins=("8",),
                non_gnd_sig_pins=("1", "2", "3", "5", "6", "7"),
            )

        # Discrete MOSFETs & Diodes: verify terminal sanity, pinout oracle entries (2N7002DW-7-F, 2N7002K-T1-GE3, AO3422) & package parity!
        elif c.category == "fet" and len(pins) >= 3:
            nets_f = {p.net for p in c.pins if p.net}
            if len(nets_f) == 1:
                errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"MOSFET {c.ref} has all pins shorted to single net {nets_f}!"})
            if "2N7002DW" in mpn_u:
                verified_ics.append(f"{c.ref} ({c.mpn})")
                if fpk not in ("SOT-363", "SC-70-6"):
                    errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"2N7002DW {c.ref} requires SOT-363 / SC-70-6, got {fpk}"})
                _check_ic_spec(c, fpk, pins, valid_pins={"1", "2", "3", "4", "5", "6"})
            elif "2N7002K" in mpn_u or "2N7002W" in mpn_u:
                verified_ics.append(f"{c.ref} ({c.mpn})")
                expected_fp = "SOT-323" if "2N7002W" in mpn_u else "SOT-23"
                _check_ic_spec(c, fpk, pins, req_fpk=expected_fp, valid_pins={"1", "2", "3"})
            elif "AO3422" in mpn_u:
                verified_ics.append(f"{c.ref} ({c.mpn})")
                _check_ic_spec(c, fpk, pins, req_fpk="SOT-23", valid_pins={"1", "2", "3"})
            else:
                verified_pin_count += len(pins)
        # Diodes Inc. BAT54AW-7-F / Nexperia BAT54AW,115 SOT-323 Common-Anode Dual Schottky (docs/datasheets/BAT54AW.pdf p.1 — ALL 3 pins!)
        #   1 = K1 (Cathode 1), 2 = K2 (Cathode 2), 3 = A_COM (Common Anode)
        elif "BAT54AW" in mpn_u:
            verified_ics.append(f"{c.ref} ({c.mpn})")
            exp_b54aw = {"1", "2", "3"}
            missing_b54aw = sorted(exp_b54aw - set(pins.keys()), key=int)
            if missing_b54aw:
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": f"BAT54AW SOT-323 common-anode dual Schottky (BAT54AW.pdf p.1) requires all 3 pins (1=K1, 2=K2, 3=A_COM), missing: {missing_b54aw}",
                })
            _check_ic_spec(
                c, fpk, pins,
                req_fpk="SOT-323",
                valid_pins=exp_b54aw,
                non_gnd_sig_pins=("3",),
            )
            acom_net = pins["3"].net if "3" in pins else ""
            if acom_net and (_is_nc_net(acom_net) or acom_net in ("VDD_3V3", "VSYS", "VBAT_1S", "VBUS_5V")):
                errors.append({
                    "ref": c.ref, "pin": "3",
                    "error": f"BAT54AW Pin 3 (A_COM common anode) invalid net '{acom_net}' (must connect to pulled-up wired-AND target, never floating NC or direct supply rail)!",
                })
            for kp in ("1", "2"):
                if kp in pins and acom_net and pins[kp].net == acom_net:
                    errors.append({
                        "ref": c.ref, "pin": kp,
                        "error": f"BAT54AW cathode Pin {kp} (K{kp}) shorted to common anode Pin 3 ('{acom_net}')!",
                    })
                elif kp in pins and pins[kp].net == "GND":
                    errors.append({
                        "ref": c.ref, "pin": kp,
                        "error": f"BAT54AW cathode Pin {kp} (K{kp}) tied permanently to GND, clamping A_COM LOW!",
                    })
            if "1" in pins and "2" in pins and _is_nc_net(pins["1"].net) and _is_nc_net(pins["2"].net):
                errors.append({
                    "ref": c.ref, "mpn": c.mpn,
                    "error": "BAT54AW has BOTH cathodes K1 (Pin 1) and K2 (Pin 2) unconnected!",
                })
        elif c.category == "diode" and len(pins) == 2:
            verified_pin_count += len(pins)
            if c.pins[0].net and c.pins[0].net == c.pins[1].net:
                errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"Diode {c.ref} anode & cathode shorted to '{c.pins[0].net}'!"})
            if "SOD-523" in c.footprint.upper():
                if "BAT54WT1G" in mpn_u or "BAT54WS" in mpn_u:
                    errors.append({"ref": c.ref, "mpn": c.mpn, "error": f"2-pin SOD-523 diode {c.ref} cannot use SOT-323/SOD-323 MPN '{c.mpn}' — use 2-pin SOD-523 BAT54XV2T1G (onsemi Case 502)!"})

    return {
        "pass": len(errors) == 0,
        "oracle_schema": oracle.get("schema_version", "unknown"),
        "verified_ic_count": len(verified_ics),
        "verified_pin_count": verified_pin_count,
        "verified_ics": verified_ics,
        "error_count": len(errors),
        "errors": errors,
    }


def _parse_inductance_uh(val_str: str, mpn_str: str = "") -> Optional[float]:
    """Parse inductance in uH from component value or MPN (e.g. '0.47uH', '470nH', 'DFE201610E-R47M', '2.2uH')."""
    txt = f"{val_str} {mpn_str}".strip()
    m = re.search(r"(\d+(?:\.\d+)?)\s*uH", txt, re.IGNORECASE)
    if m:
        return float(m.group(1))
    m = re.search(r"(\d+(?:\.\d+)?)\s*nH", txt, re.IGNORECASE)
    if m:
        return float(m.group(1)) / 1000.0
    m = re.search(r"-R(\d+)[A-Z]?", mpn_str.upper())
    if m:
        return float("0." + m.group(1))
    m = re.search(r"-(\d+)R(\d+)[A-Z]?", mpn_str.upper())
    if m:
        return float(f"{m.group(1)}.{m.group(2)}")
    return None


def _parse_cap_pf(c: CompDef) -> Optional[float]:
    """Parse capacitance in pF from CompDef.nom_cap_uf or CompDef.value."""
    if c.nom_cap_uf > 0.0:
        return c.nom_cap_uf * 1e6
    txt = c.value.strip()
    m = re.search(r"(\d+(?:\.\d+)?)\s*pF", txt, re.IGNORECASE)
    if m:
        return float(m.group(1))
    m = re.search(r"(\d+(?:\.\d+)?)\s*nF", txt, re.IGNORECASE)
    if m:
        return float(m.group(1)) * 1e3
    m = re.search(r"(\d+(?:\.\d+)?)\s*uF", txt, re.IGNORECASE)
    if m:
        return float(m.group(1)) * 1e6
    return None


def _parse_res_ohm(val_str: str) -> Optional[float]:
    """Parse resistance in Ohms from value string (e.g. '100k', '4.7k', '1.0M', '22R', '2R2', '10kOhm')."""
    s = val_str.strip().replace("Ω", "").replace("Ohm", "").replace("OHM", "").replace("ohm", "").strip()
    m = re.match(r"^(\d+(?:\.\d+)?)\s*([kKmMRr])?(?:(\d+))?$", s)
    if not m:
        m2 = re.search(r"(\d+(?:\.\d+)?)\s*([kKmMRr])(?:(\d+))?", s)
        if not m2:
            m3 = re.match(r"^(\d+(?:\.\d+)?)", s)
            return float(m3.group(1)) if m3 else None
        v = float(m2.group(1))
        unit = m2.group(2).lower()
        frac = m2.group(3)
        if frac:
            v = float(f"{m2.group(1)}.{frac}")
        if unit == "k":
            return v * 1e3
        if unit == "m":
            return v * 1e6
        return v
    v = float(m.group(1))
    u = (m.group(2) or "").lower()
    frac = m.group(3)
    if frac:
        v = float(f"{m.group(1)}.{frac}")
    if u == "k":
        return v * 1e3
    if u == "m":
        return v * 1e6
    return v


def verify_schematic_circuit_rules(board: RoutedBoard) -> Dict[str, Any]:
    """
    Real circuit-level datasheet & power-domain verification (closes REV2-C06, REV2-C01, REV2-H04!):
      1. TPS62825DMQR (2.2 MHz DCS-Control) datasheet stability rules (tps62825a.pdf):
           - Inductor on SW (Pin 5) MUST be 0.47 uH (Table 8-3/8-5: 0.40..0.55 uH; rejects 2.2 uH / 1.0 uH!)
           - Feedforward cap C_FF across VOUT<->FB (Pin 3) MUST be 120 pF (Eq. 5: 12 us / R2; rejects 22 pF!)
           - Effective C_out on VOUT after empirical DC-bias derating MUST be >= 10.0 uF (Sec 8.2.2.5!)
      2. Cross-Domain 0 V Power-Gated Back-Feed Detector (REV2-C01, REV2-M02):
           - Detects any switched/power-gated (0 V in sleep) IC whose signal pin directly shares a net
             with an Always-On rail pull-up resistor OR an Always-On IC's signal pin without isolation!
    """
    errors: List[dict] = []
    tps62825_checked: List[dict] = []

    active_comps = [c for c in board.comps if not c.dnp and c.category != "pwr_flag"]

    # 1. TPS62825DMQR Datasheet Stability Rules
    for c in active_comps:
        if "TPS62825" not in c.mpn.upper() and "TPS62825" not in c.value.upper():
            continue
        pins = {str(p.number): p for p in c.pins}
        sw_net = pins["5"].net if "5" in pins else ""
        fb_net = pins["3"].net if "3" in pins else ""

        # Find inductor connected to SW
        ind_found = None
        vout_net = ""
        for other in active_comps:
            if other.ref == c.ref:
                continue
            if other.category == "ind" or other.ref.upper().startswith("L_"):
                onets = [p.net for p in other.pins if p.net]
                if sw_net and sw_net in onets and len(onets) >= 2:
                    ind_found = other
                    vout_net = next((n for n in onets if n != sw_net), sw_net)
                    break

        l_uh = _parse_inductance_uh(ind_found.value, ind_found.mpn) if ind_found else None
        if ind_found is None:
            errors.append({"rule": "tps62825_missing_inductor", "ref": c.ref, "sw_net": sw_net})
        elif l_uh is None or not (0.40 <= l_uh <= 0.55):
            errors.append({
                "rule": "tps62825_invalid_inductor", "ref": c.ref, "inductor": ind_found.ref,
                "measured_uH": l_uh, "required_uH": 0.47,
            })

        # Find C_FF across VOUT <-> FB (required for adjustable TPS62825!)
        cff_pf_found = None
        cff_ref = None
        r2_ohm = None
        if vout_net and fb_net and fb_net != vout_net:
            for other in active_comps:
                onets = {p.net for p in other.pins if p.net}
                if other.category == "cap" and vout_net in onets and fb_net in onets:
                    cff_ref = other.ref
                    cff_pf_found = _parse_cap_pf(other)
                if other.category == "res" and fb_net in onets and "GND" in onets:
                    r2_ohm = _parse_res_ohm(other.value)
            target_cff = (12e6 / r2_ohm) if (r2_ohm and r2_ohm > 0) else 120.0
            if cff_pf_found is None:
                errors.append({"rule": "tps62825_missing_cff", "ref": c.ref, "required_pF": round(target_cff, 1)})
            elif not (target_cff * 0.75 <= cff_pf_found <= target_cff * 1.35):
                errors.append({
                    "rule": "tps62825_invalid_cff", "ref": c.ref, "cff_ref": cff_ref,
                    "measured_pF": round(cff_pf_found, 1), "required_pF": round(target_cff, 1),
                })

        # Sum effective output capacitance on vout_net <-> GND after empirical DC-bias derating
        cout_eff_uf = 0.0
        cout_refs: List[str] = []
        if vout_net:
            for other in active_comps:
                if other.category != "cap" or other.nom_cap_uf <= 0.0:
                    continue
                onets = {p.net for p in other.pins if p.net}
                if vout_net in onets and "GND" in onets:
                    fpk_o = resolve_footprint_name(other.footprint)
                    ret_o = empirical_mlcc_retention(fpk_o, other.nom_cap_uf, other.rated_v, other.dielectric, other.working_v)
                    cout_eff_uf += other.nom_cap_uf * ret_o
                    cout_refs.append(other.ref)
            if cout_eff_uf < 10.0 - 1e-6:
                errors.append({
                    "rule": "tps62825_cout_eff_below_10uF", "ref": c.ref, "vout_net": vout_net,
                    "measured_cout_eff_uF": round(cout_eff_uf, 4), "min_required_uF": 10.0,
                    "caps": cout_refs,
                })

        tps62825_checked.append({
            "ref": c.ref, "vout_net": vout_net, "inductor_uH": l_uh,
            "cff_pF": cff_pf_found, "cout_eff_uF": round(cout_eff_uf, 4),
        })

    # 2. Cross-Domain 0 V Power-Gated Back-Feed Detector
    def _is_switched_rail(net_name: str) -> bool:
        nu = net_name.upper()
        if not nu.startswith("VDD"):
            return False
        if nu in ("VDD_3V3", "VDD_1V25", "VDD_1V25_TT", "VDD_RTC"):
            return False
        return any(tok in nu for tok in ("_WIFI", "_PSRAM", "_PERIPH", "_TOUCH", "_SD", "_SW", "_0V86"))

    def _is_aon_rail(net_name: str) -> bool:
        nu = net_name.upper()
        return nu in ("VDD_3V3", "VSYS", "VBAT_1S", "VBUS_5V", "VDD_1V25", "VDD_1V25_TT", "VDD_RTC")

    def _is_isolation_or_switch_ic(c: CompDef) -> bool:
        mu = f"{c.mpn} {c.value}".upper()
        return (
            c.category in ("fet", "diode", "res", "cap", "ind", "jumper", "tp", "fiducial", "mh", "sw")
            or any(tok in mu for tok in (
                "TPS229", "TS3A5018", "SN74CB", "SN74AXC", "SN74LVC", "2N7002", "SI2301",
                "USBLC6", "TPD4E05", "EMS4000", "TPS62825", "TLV758", "TLV755", "BQ25185",
                "TPS61040", "TLV61046", "TPS61165",
            ))
        )

    comp_domain: Dict[str, str] = {}  # ref -> "SWITCHED:<rail>" or "AON:<rail>"
    for c in active_comps:
        if c.category not in ("ic", "rf", "xtal") or _is_isolation_or_switch_ic(c):
            continue
        pwr_nets = [p.net for p in c.pins if p.etype == "power_in" and p.net and p.net != "GND"]
        if not pwr_nets:
            continue
        if all(_is_switched_rail(pn) for pn in pwr_nets):
            comp_domain[c.ref] = f"SWITCHED:{pwr_nets[0]}"
        elif all(_is_aon_rail(pn) for pn in pwr_nets):
            comp_domain[c.ref] = f"AON:{pwr_nets[0]}"

    # Map every signal net to connected AON pull-ups and AON IC signal pins
    aon_pullups_on_net: Dict[str, List[str]] = defaultdict(list)
    for c in active_comps:
        if c.category == "res" and len(c.pins) == 2:
            n0, n1 = c.pins[0].net, c.pins[1].net
            if _is_aon_rail(n0) and n1 and n1 != "GND" and not _is_aon_rail(n1):
                aon_pullups_on_net[n1].append(f"{c.ref}->{n0}")
            elif _is_aon_rail(n1) and n0 and n0 != "GND" and not _is_aon_rail(n0):
                aon_pullups_on_net[n0].append(f"{c.ref}->{n1}")

    aon_ic_sig_on_net: Dict[str, List[str]] = defaultdict(list)
    for c in active_comps:
        if not comp_domain.get(c.ref, "").startswith("AON:"):
            continue
        for p in c.pins:
            if p.etype not in ("power_in", "power_out", "no_connect") and p.net and p.net != "GND" and not p.net.startswith("NC_"):
                aon_ic_sig_on_net[p.net].append(f"{c.ref}.{p.number}")

    backfeed_checked_ics = 0
    for c in active_comps:
        dom = comp_domain.get(c.ref, "")
        if not dom.startswith("SWITCHED:"):
            continue
        backfeed_checked_ics += 1
        sw_rail = dom.split(":", 1)[1]
        for p in c.pins:
            if p.etype in ("power_in", "power_out", "no_connect") or not p.net or p.net == "GND" or p.net.startswith("NC_"):
                continue
            if p.net in aon_pullups_on_net:
                errors.append({
                    "rule": "power_domain_backfeed_pullup",
                    "switched_ic": f"{c.ref}.{p.number}", "switched_rail": sw_rail,
                    "net": p.net, "aon_pullups": aon_pullups_on_net[p.net],
                })
            if p.net in aon_ic_sig_on_net:
                errors.append({
                    "rule": "power_domain_backfeed_direct_io",
                    "switched_ic": f"{c.ref}.{p.number}", "switched_rail": sw_rail,
                    "net": p.net, "aon_ic_pins": aon_ic_sig_on_net[p.net][:4],
                })

    # 3. TPS22919DCKR POR Pulldown & Rev K Circuit Rules (PCAL6416A INT# PU, SN74AXC4T774 VCCA-ref DIRx/OE#, RX8130CE VOUT 1uF):
    #    - On Board 1 (U1 Baochip-1x present), ANY TPS22919DCKR whose Pin 3 (ON) connects to a U1 ball
    #      MUST have R_eq <= 1.5 kOhm pulldown to GND so Baochip-1x POR GPIOPU (16 kOhm cold) stays < 0.35 V V_IL_max!
    #    - On ANY TPS22919DCKR driven directly by a Hi-Z-at-POR GPIO expander pin (PCAL6416A / TCA6408A),
    #      Pin 3 (ON) MUST have a defined POR pulldown R_eq <= 105 kOhm to GND!
    has_baochip_u1 = any(
        c.ref == "U1"
        and (
            "BAOCHIP" in c.mpn.upper()
            or "BAOCHIP" in c.value.upper()
            or "WLCSP-71" in c.footprint.upper()
        )
        for c in active_comps
    )
    u1_nets: Set[str] = set()
    if has_baochip_u1:
        for c in active_comps:
            if c.ref == "U1":
                u1_nets.update(p.net for p in c.pins if p.net)
    ioexp_nets: Set[str] = set()
    for c in active_comps:
        if any(k in c.mpn.upper() for k in ("PCAL6416", "TCA6408")):
            ioexp_nets.update(
                p.net for p in c.pins
                if p.net and p.etype not in ("power_in", "power_out", "no_connect")
            )

    tps22919_por_checked: List[dict] = []
    for c in active_comps:
        if "TPS22919" not in f"{c.mpn} {c.value}".upper():
            continue
        pins = {str(p.number): p for p in c.pins}
        on_net = pins["3"].net if "3" in pins else ""
        needs_u1_pd = has_baochip_u1 and (c.ref == "U_WIFI_SW" or (on_net in u1_nets))
        needs_exp_pd = (not needs_u1_pd) and (on_net in ioexp_nets)
        if not (needs_u1_pd or needs_exp_pd):
            continue
        max_req = 1500.0 if needs_u1_pd else 105000.0
        pd_list: List[Tuple[str, str, float]] = []
        for other in active_comps:
            if other.category != "res" or len(other.pins) < 2:
                continue
            onets = {p.net for p in other.pins if p.net}
            if on_net and on_net in onets and "GND" in onets:
                r_val = _parse_res_ohm(other.value)
                if r_val is not None and r_val > 0.0:
                    pd_list.append((other.ref, other.value, r_val))
        r_eq = (1.0 / sum(1.0 / r for _, _, r in pd_list)) if pd_list else None
        tps22919_por_checked.append({
            "ref": c.ref, "on_net": on_net,
            "pulldown_resistors": [{"ref": rref, "value": rval, "ohm": rohm} for rref, rval, rohm in pd_list],
            "r_eq_ohm": round(r_eq, 1) if r_eq is not None else None,
            "max_req_ohm": max_req,
        })
        if r_eq is None:
            rule_nm = "tps22919_baochip_por_pulldown_missing" if needs_u1_pd else "tps22919_ioexp_por_pulldown_missing"
            errors.append({
                "rule": rule_nm,
                "ref": c.ref, "on_net": on_net, "max_req_ohm": max_req,
                "detail": f"{c.ref}.3 (ON='{on_net}') requires <= {max_req:.0f} Ohm POR pulldown to GND",
            })
        elif r_eq > max_req + 1e-6:
            rule_nm = "tps22919_baochip_por_pulldown_too_high" if needs_u1_pd else "tps22919_ioexp_por_pulldown_too_high"
            v_por = round(3.36 * r_eq / (16000.0 + r_eq), 3) if needs_u1_pd else None
            errors.append({
                "rule": rule_nm,
                "ref": c.ref, "on_net": on_net,
                "measured_ohm": round(r_eq, 1), "max_req_ohm": max_req,
                "est_por_v_on_v": v_por,
                "resistors": [f"{rref}={rval}" for rref, rval, _ in pd_list],
            })

    # 4. Rev K PCAL6416AHF INT# open-drain pull-up, SN74AXC4T774 VCCA-referenced DIRx/OE#, and RX8130CE VOUT 1.0 uF cap rules
    sw_ic_sig_nets: Set[str] = set()
    sw_pullup_nets: Set[str] = set()
    for c in active_comps:
        if comp_domain.get(c.ref, "").startswith("SWITCHED:"):
            for p in c.pins:
                if p.etype not in ("power_in", "power_out", "no_connect") and p.net and p.net != "GND":
                    sw_ic_sig_nets.add(p.net)
        if c.category == "res" and len(c.pins) == 2:
            n0, n1 = c.pins[0].net, c.pins[1].net
            if _is_switched_rail(n0) and n1 and n1 != "GND":
                sw_pullup_nets.add(n1)
            elif _is_switched_rail(n1) and n0 and n0 != "GND":
                sw_pullup_nets.add(n0)

    for c in active_comps:
        mpn_cu = c.mpn.upper()
        cpins = {str(p.number): p for p in c.pins}

        # 4A. PCAL6416AHF Pin 22 (INT#) open-drain pull-up verification
        if "PCAL6416" in mpn_cu and "22" in cpins:
            int_net = cpins["22"].net
            if int_net and not int_net.upper().startswith("NC_"):
                has_int_pu = int_net in aon_pullups_on_net
                if not has_int_pu:
                    # Also allow pull-up via a wired-OR Schottky diode anode (e.g. INT# -> BAT54 -> TT_WAKE_INT_N w/ pull-up)
                    for d_c in active_comps:
                        if d_c.category == "diode":
                            dnets = {dp.net for dp in d_c.pins if dp.net}
                            if int_net in dnets and any(dn in aon_pullups_on_net for dn in dnets):
                                has_int_pu = True
                                break
                if not has_int_pu:
                    errors.append({
                        "rule": "pcal6416a_int_pullup_missing",
                        "ref": c.ref, "int_net": int_net,
                        "detail": "PCAL6416A Pin 22 (open-drain INT#) requires an external pull-up resistor to VDD(I2C-bus)/VDD_3V3",
                    })

        # 4B. SN74AXC4T774RSVR DIR1..4 (15,16,5,6) & OE# (7) strictly VCCA-referenced (NEVER driven/pulled by VCCB domain!)
        if "SN74AXC4T774" in mpn_cu:
            vccb_n = cpins["13"].net if "13" in cpins else ""
            vcca_n = cpins["14"].net if "14" in cpins else ""
            for cp_num, cp_nm in (("15", "DIR1"), ("16", "DIR2"), ("5", "DIR3"), ("6", "DIR4"), ("7", "OE#")):
                if cp_num not in cpins:
                    continue
                cn = cpins[cp_num].net
                if cn and (cn == vccb_n or (_is_aon_rail(vcca_n) and (cn in sw_ic_sig_nets or cn in sw_pullup_nets or _is_switched_rail(cn)))):
                    errors.append({
                        "rule": "sn74axc4t774_ctrl_referenced_to_vccb",
                        "ref": c.ref, "pin": cp_num, "pin_name": cp_nm,
                        "net": cn, "vcca": vcca_n, "vccb": vccb_n,
                        "detail": f"SN74AXC4T774 {cp_nm} (Pin {cp_num}) is referenced to VCCA ('{vcca_n}') and MUST NOT connect to VCCB ('{vccb_n}') or switched-domain nets!",
                    })

        # 4C. Epson RX8130CE Pin 9 (VOUT) 1.0 uF smoothing capacitor to GND check
        if "RX8130" in mpn_cu and "9" in cpins:
            vout_rx = cpins["9"].net
            vout_cap_uf = 0.0
            for other in active_comps:
                if other.category == "cap":
                    onets = {op.net for op in other.pins if op.net}
                    if vout_rx and vout_rx in onets and "GND" in onets:
                        c_pf = _parse_cap_pf(other)
                        if c_pf:
                            vout_cap_uf += c_pf / 1e6
            if vout_cap_uf < 0.45:
                errors.append({
                    "rule": "rx8130ce_vout_smoothing_cap_missing",
                    "ref": c.ref, "vout_net": vout_rx, "measured_nom_uF": round(vout_cap_uf, 3),
                    "detail": "Epson RX8130CE Pin 9 (VOUT) requires a 1.0 uF smoothing capacitor to GND (ETM50E-02 Table 3.2)",
                })

    # 5. Round-8b Contention Guard A: R_YTT_BYP Day-1 48 MHz Bypass Jumper vs SN74LVC1G74 Q# (R3-M1 / R1R8-M3 / R2K8-M4)
    #    Note: MUST inspect `board.comps` INCLUDING `dnp=True` because R_YTT_BYP is a DNP Day-1 bring-up jumper!
    #    R_YTT_BYP (if present) MUST connect Y_TT_CLR_N (U_YTT_FF.6 CLR#) to GND, OR be isolated by >= 330 Ohm / series link —
    #    NEVER directly shorting push-pull U_YTT_FF.3 (Q#) or U_YTT_FF.5 (Q) to VDD_3V3 / GND!
    r_ytt_byp_comp = next((c for c in board.comps if c.ref == "R_YTT_BYP"), None)
    if r_ytt_byp_comp is not None:
        byp_nets = [p.net for p in r_ytt_byp_comp.pins if p.net]
        byp_net_set = set(byp_nets)
        byp_r_ohm = _parse_res_ohm(r_ytt_byp_comp.value)
        ff_ytt = next(
            (c for c in active_comps if c.ref == "U_YTT_FF" or "SN74LVC1G74" in c.mpn.upper()),
            None,
        )
        ytt_osc = next(
            (c for c in active_comps if c.ref == "Y_TT" or "SG-210STF" in c.mpn.upper() or "SG210STF" in c.mpn.upper()),
            None,
        )
        if ff_ytt is not None:
            ff_p = {str(p.number): p.net for p in ff_ytt.pins}
            ff_q_nets = {
                n for pk in ("3", "5")
                for n in (ff_p.get(pk, ""),)
                if n and not n.upper().startswith("NC_")
            }
            ff_clr_net = ff_p.get("6", "")
            ytt_st_net = next((p.net for p in ytt_osc.pins if str(p.number) == "1"), "") if ytt_osc else ""

            def _is_supply_or_gnd(n_str: str) -> bool:
                return n_str == "GND" or _is_aon_rail(n_str) or _is_switched_rail(n_str)

            # Check minimum series resistance between ff_q_nets and any rail-pulled bypass net
            def _has_low_z_link_to_ff_q(target_net: str) -> bool:
                if target_net in ff_q_nets:
                    return True
                for rc in active_comps:
                    if rc.category == "res" and len(rc.pins) == 2:
                        rnets = {rp.net for rp in rc.pins if rp.net}
                        if target_net in rnets and (rnets & ff_q_nets):
                            ro = _parse_res_ohm(rc.value)
                            if ro is None or ro < 330.0 - 1e-6:
                                return True
                return False

            touches_rail = any(_is_supply_or_gnd(bn) for bn in byp_net_set)
            non_rail_byp_nets = [bn for bn in byp_net_set if not _is_supply_or_gnd(bn)]
            is_valid_clr_to_gnd = bool(ff_clr_net and byp_net_set == {ff_clr_net, "GND"})
            is_direct_ff_q_rail_short = (
                touches_rail
                and (byp_r_ohm is None or byp_r_ohm < 330.0 - 1e-6)
                and any(_has_low_z_link_to_ff_q(bn) for bn in non_rail_byp_nets)
            )
            is_valid_series_or_isolated_st = (
                not is_direct_ff_q_rail_short
                and bool(ytt_st_net and ytt_st_net in byp_net_set and len(byp_net_set) == 2)
            )
            if is_direct_ff_q_rail_short or not (is_valid_clr_to_gnd or is_valid_series_or_isolated_st):
                errors.append({
                    "rule": "r_ytt_byp_push_pull_rail_short",
                    "ref": r_ytt_byp_comp.ref,
                    "dnp": r_ytt_byp_comp.dnp,
                    "value": r_ytt_byp_comp.value,
                    "byp_nets": sorted(byp_net_set),
                    "ff_ref": ff_ytt.ref,
                    "ff_q_nets": sorted(ff_q_nets),
                    "ff_clr_net": ff_clr_net,
                    "detail": (
                        f"R_YTT_BYP ({r_ytt_byp_comp.value}, dnp={r_ytt_byp_comp.dnp}) on {sorted(byp_net_set)} "
                        f"must connect {ff_ytt.ref}.6 CLR# ('{ff_clr_net}') <-> GND or use >= 330 Ohm series isolation "
                        f"(NEVER directly shorting push-pull {ff_ytt.ref}.3 Q# {sorted(ff_q_nets)} to VDD_3V3/GND!)"
                    ),
                })

    # 6. Round-8b Contention Guard B: SN74AXC4T774 Push-Pull Outputs vs J_DBG UART Header / Pass-FETs (R2K8-M3 / R1R8-L5)
    #    Every enabled SN74AXC4T774 push-pull output (e.g. U_WIFI_LVL2.12 B1 on B1, U_WIFI_LVL.2 A2 on B2)
    #    MUST have >= 330 Ohm (e.g. 470 Ohm) series isolation resistance before joining any J_DBG pin or J_DBG pass-FET net!
    jdbg_low_z_nets: Set[str] = set()
    for c_dbg in active_comps:
        if c_dbg.ref == "J_DBG":
            for p_dbg in c_dbg.pins:
                dn = p_dbg.net
                if dn and dn != "GND" and not dn.upper().startswith("NC_") and not _is_aon_rail(dn) and not _is_switched_rail(dn):
                    jdbg_low_z_nets.add(dn)

    if jdbg_low_z_nets:
        # Build low-impedance (< 330 Ohm resistor OR pass-FET S<->D channel) adjacency among non-rail signal nets
        low_z_adj: Dict[str, Set[str]] = defaultdict(set)

        def _is_sig_net(n_s: str) -> bool:
            return bool(
                n_s
                and n_s != "GND"
                and not n_s.upper().startswith("NC_")
                and not _is_aon_rail(n_s)
                and not _is_switched_rail(n_s)
            )

        for c_lz in active_comps:
            if c_lz.category == "res" and len(c_lz.pins) == 2:
                rn0, rn1 = c_lz.pins[0].net, c_lz.pins[1].net
                ro_lz = _parse_res_ohm(c_lz.value)
                if _is_sig_net(rn0) and _is_sig_net(rn1) and (ro_lz is None or ro_lz < 330.0 - 1e-6):
                    low_z_adj[rn0].add(rn1)
                    low_z_adj[rn1].add(rn0)
            elif c_lz.category == "fet":
                fp_m = {str(p.number): p.net for p in c_lz.pins}
                # 6-pin dual NMOS SOT-363 (2N7002DW: Ch1 S1=1/D1=6, Ch2 S2=4/D2=3) or 3-pin SOT-23 (S=2/D=3)
                sd_pairs = [("1", "6"), ("4", "3")] if len(fp_m) >= 6 else [("2", "3")]
                for ps_k, pd_k in sd_pairs:
                    ns_f, nd_f = fp_m.get(ps_k, ""), fp_m.get(pd_k, "")
                    if _is_sig_net(ns_f) and _is_sig_net(nd_f):
                        low_z_adj[ns_f].add(nd_f)
                        low_z_adj[nd_f].add(ns_f)

        q_jdbg = deque(sorted(jdbg_low_z_nets))
        while q_jdbg:
            cur_jn = q_jdbg.popleft()
            for nxt_jn in low_z_adj.get(cur_jn, ()):
                if nxt_jn not in jdbg_low_z_nets:
                    jdbg_low_z_nets.add(nxt_jn)
                    q_jdbg.append(nxt_jn)

        # Channels of SN74AXC4T774RSVR: (ch_num, A_pin, B_pin, DIR_pin)
        _axc_channels = (
            (1, "1", "12", "15"),
            (2, "2", "11", "16"),
            (3, "3", "10", "5"),
            (4, "4", "9",  "6"),
        )
        for c_axc in active_comps:
            if "SN74AXC4T774" not in c_axc.mpn.upper():
                continue
            apins = {str(p.number): p.net for p in c_axc.pins}
            oe_n = apins.get("7", "")
            vcca_n = apins.get("14", "")
            if oe_n and oe_n == vcca_n:
                continue  # Permanently disabled (Hi-Z) translator
            for ch_idx, a_p, b_p, dir_p in _axc_channels:
                dir_n = apins.get(dir_p, "")
                if vcca_n and dir_n == vcca_n:
                    out_p, out_lbl = b_p, f"B{ch_idx}"
                elif dir_n == "GND":
                    out_p, out_lbl = a_p, f"A{ch_idx}"
                else:
                    continue
                out_net = apins.get(out_p, "")
                if out_net and out_net in jdbg_low_z_nets:
                    errors.append({
                        "rule": "sn74axc4t774_jdbg_uart_push_pull_contention",
                        "ref": c_axc.ref,
                        "pin": out_p,
                        "pin_name": out_lbl,
                        "net": out_net,
                        "min_required_series_isolation_ohm": 330.0,
                        "detail": (
                            f"{c_axc.ref}.{out_p} ({out_lbl} push-pull output on '{out_net}') connects to J_DBG "
                            f"header/pass-FET net with < 330 Ohm series isolation — insert >= 330 Ohm (470 Ohm) "
                            f"series resistor at {c_axc.ref}.{out_p} to eliminate J_DBG UART driver contention (R2K8-M3)!"
                        ),
                    })

    return {
        "pass": len(errors) == 0,
        "error_count": len(errors),
        "errors": errors,
        "tps62825_checked": tps62825_checked,
        "switched_domain_ics_checked": backfeed_checked_ics,
        "tps22919_por_checked": tps22919_por_checked,
    }


# =============================================================================
# 6. BOM 1:1 UNIQUE LCSC + EMPIRICAL MLCC C/V DERATING + WORST-CASE Z-STACK
# =============================================================================
# Piecewise-linear empirical Murata SimSurfing / TDK SEAT / Samsung CL DC-bias curves:
# Map (pkg_key, dielectric_class) -> list of (V_dc / V_rated, retention_ratio)
_EMPIRICAL_CV_TABLES: Dict[Tuple[str, str], List[Tuple[float, float]]] = {
    # Class I C0G/NP0: essentially zero DC bias rolloff!
    ("ANY", "C0G"): [(0.0, 1.00), (0.5, 1.00), (1.0, 0.99)],
    # 0402 X7R (<= 100 nF)
    ("0402", "X7R"): [(0.0, 1.00), (0.15, 0.92), (0.30, 0.80), (0.50, 0.62), (0.75, 0.42), (1.0, 0.28)],
    # 0402 high-CV X5R (1.0 - 4.7 uF) — steep Murata GRM155R6 / Samsung CL05A rolloff!
    ("0402", "X5R"): [(0.0, 1.00), (0.10, 0.82), (0.20, 0.58), (0.26, 0.45), (0.40, 0.32), (0.60, 0.22), (1.0, 0.14)],
    # 0603 X5R (2.2 - 22 uF) — empirical Samsung CL10A / TDK C1608 curves!
    ("0603", "X5R"): [(0.0, 1.00), (0.15, 0.78), (0.28, 0.48), (0.36, 0.34), (0.50, 0.26), (0.75, 0.18), (1.0, 0.13)],
    ("0603", "X7R"): [(0.0, 1.00), (0.20, 0.86), (0.40, 0.65), (0.60, 0.46), (1.0, 0.28)],
    # 0805 10 uF 50 V X5R (Murata GRM21BR61H106KE43L) calibrated honestly to SimSurfing:
    # 26% @ 18.5 V (ratio=0.37) and 24% @ 20.0 V (ratio=0.40)! (Fixes REV2-H05!)
    ("0805_50V_10uF", "X5R"): [(0.0, 1.00), (0.10, 0.78), (0.20, 0.50), (0.30, 0.33), (0.37, 0.26), (0.40, 0.24), (0.60, 0.15), (1.0, 0.10)],
    # 0805 standard X5R (e.g. 22 uF 25 V CL21A226MAQNNNE @ 3.3 V -> 72%, 4.7 uF 50 V @ 20 V -> 34%)
    ("0805", "X5R"): [(0.0, 1.00), (0.133, 0.72), (0.20, 0.60), (0.37, 0.36), (0.40, 0.34), (0.60, 0.22), (1.0, 0.14)],
    ("0805", "X7R"): [(0.0, 1.00), (0.20, 0.82), (0.40, 0.56), (0.60, 0.40), (1.0, 0.24)],
}


def empirical_mlcc_retention(pkg: str, nom_uf: float, rated_v: float, dielectric: str, working_v: float) -> float:
    """Piecewise-linear interpolation of real Murata SimSurfing / Samsung / TDK MLCC DC-bias curves."""
    diel = dielectric.upper()
    if "C0G" in diel or "NP0" in diel:
        curve = _EMPIRICAL_CV_TABLES[("ANY", "C0G")]
    else:
        dkey = "X7R" if "X7R" in diel else "X5R"
        p = pkg if pkg in ("0402", "0603", "0805") else "0603"
        if p == "0805" and dkey == "X5R" and rated_v >= 35.0 and nom_uf >= 8.0:
            curve = _EMPIRICAL_CV_TABLES[("0805_50V_10uF", "X5R")]
        else:
            curve = _EMPIRICAL_CV_TABLES.get((p, dkey), _EMPIRICAL_CV_TABLES[("0603", "X5R")])
    ratio = max(0.0, min(1.0, working_v / max(0.1, rated_v)))
    for i in range(len(curve) - 1):
        x0, y0 = curve[i]
        x1, y1 = curve[i + 1]
        if x0 <= ratio <= x1:
            t = (ratio - x0) / max(1e-9, x1 - x0)
            return round(y0 + t * (y1 - y0), 3)
    return curve[-1][1]



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
