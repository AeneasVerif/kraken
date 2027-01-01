#!/usr/bin/env python3
"""
Convert an IHP SG13CMOS5L gate-level Verilog netlist (unpowered .nl.v or powered .pnl.v)
into a standalone CDL/SPICE schematic suitable for IHP official KLayout LVS (`sg13cmos5l.lvs`).

Features:
  - Reads exact `.SUBCKT` pin order directly from the PDK CDL libraries
    (`sg13cmos5l_stdcell.cdl` and `RM_IHPSG13_1P_256x32_c2_bm_bist.cdl` + any extra CDLs).
  - Supports both unpowered (`out.nl.v`) and powered (`out.pnl.v`) Verilog netlists:
    automatically ties missing `VDD`/`VDD!`/`VDDARRAY`/`VDDARRAY!` -> `VPWR` and
    `VSS`/`VSS!` -> `VGND`.
  - Handles Verilog bus ports (`ui_in[7:0]`), concatenated port expressions (`.A_ADDR({...})`),
    escaped identifiers (`\foo[0]`), `assign` net aliases, and `1'b0`/`1'b1` constants.
  - Emits exact top-level `.SUBCKT <top> ...` matching GDS pin labels (`VPWR`, `VGND`,
    `clk`, `ena`, `rst_n`, `ui_in[0]`, ...).
"""
import argparse
import os
import re
import sys
from pathlib import Path


def parse_cdl_subckts(cdl_paths: list[Path]) -> tuple[dict[str, list[str]], list[str]]:
    """Parse .SUBCKT pin lists (handling '+' line continuations) and collect raw CDL text."""
    subckt_pins: dict[str, list[str]] = {}
    raw_texts: list[str] = []
    for p in cdl_paths:
        txt = p.read_text(encoding="utf-8", errors="replace")
        raw_texts.append(f"* === BEGIN INCLUDE: {p} ===\n{txt}\n* === END INCLUDE: {p} ===\n")
        # Join SPICE continuation lines starting with '+'
        joined_lines: list[str] = []
        for raw_line in txt.splitlines():
            s = raw_line.strip()
            if s.startswith("+") and joined_lines:
                joined_lines[-1] += " " + s[1:].strip()
            else:
                joined_lines.append(s)
        for line in joined_lines:
            if line.upper().startswith(".SUBCKT "):
                toks = line.split()
                if len(toks) >= 2:
                    name = toks[1]
                    # Filter out param=val tokens if any
                    pins = [t for t in toks[2:] if "=" not in t and t != "/"]
                    subckt_pins[name] = pins
    return subckt_pins, raw_texts


def strip_verilog_comments(txt: str) -> str:
    txt = re.sub(r"/\*.*?\*/", "", txt, flags=re.S)
    txt = re.sub(r"//[^\n]*", "", txt)
    return txt


def clean_net(tok: str) -> str:
    tok = tok.strip()
    if tok == "1'b0":
        return "VGND"
    if tok == "1'b1":
        return "VPWR"
    # Strip leading backslash from escaped Verilog identifiers
    if tok.startswith("\\"):
        tok = tok[1:].strip()
    return tok


def split_top_level_commas(s: str) -> list[str]:
    out = []
    depth = 0
    cur = []
    for ch in s:
        if ch in "({":
            depth += 1
            cur.append(ch)
        elif ch in ")}":
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            part = "".join(cur).strip()
            if part:
                out.append(part)
            cur = []
        else:
            cur.append(ch)
    part = "".join(cur).strip()
    if part:
        out.append(part)
    return out


def expand_verilog_expr(expr: str) -> list[str]:
    """Expand a Verilog net or concatenation `{a, b, c}` into a flat list of scalar net names."""
    expr = expr.strip()
    if not expr:
        return []
    if expr.startswith("{") and expr.endswith("}"):
        inner = expr[1:-1].strip()
        nets = []
        for item in split_top_level_commas(inner):
            nets.extend(expand_verilog_expr(item))
        return nets
    return [clean_net(expr)]


def parse_verilog_module(v_path: Path, target_module: str | None = None):
    txt = strip_verilog_comments(v_path.read_text(encoding="utf-8", errors="replace"))
    mod_m = None
    for m in re.finditer(r"\bmodule\s+(\w+)\s*\((.*?)\)\s*;(.*?)\bendmodule\b", txt, flags=re.S):
        if target_module is None or m.group(1) == target_module:
            mod_m = m
            break
    if mod_m is None:
        raise RuntimeError(f"Could not find module {target_module or '<any>'} in {v_path}")

    mod_name = mod_m.group(1)
    header_ports = [p.strip() for p in mod_m.group(2).split(",") if p.strip()]
    body = mod_m.group(3)

    # Parse port widths (input/output/inout [msb:lsb] name;)
    port_ranges: dict[str, tuple[int, int] | None] = {}
    for m in re.finditer(r"\b(?:input|output|inout)\s+(?:wire\s+)?(?:\[\s*(\d+)\s*:\s*(\d+)\s*\]\s*)?(\w+)\s*;", body):
        msb, lsb, pname = m.group(1), m.group(2), m.group(3)
        port_ranges[pname] = (int(msb), int(lsb)) if msb is not None else None

    # Build expanded top-level port list (ensure VPWR & VGND are included!)
    top_ports: list[str] = []
    for p in header_ports:
        rng = port_ranges.get(p)
        if rng is None:
            top_ports.append(p)
        else:
            msb, lsb = rng
            step = -1 if msb >= lsb else 1
            for bit in range(msb, lsb + step, step):
                top_ports.append(f"{p}[{bit}]")
    for pg in ("VPWR", "VGND"):
        if pg not in top_ports:
            top_ports.append(pg)

    # Parse assign aliases (union-find)
    parent: dict[str, str] = {}

    def find(x: str) -> str:
        while parent.get(x, x) != x:
            parent[x] = parent.get(parent[x], parent[x])
            x = parent[x]
        return x

    def union(a: str, b: str):
        ra, rb = find(a), find(b)
        if ra == rb:
            return
        # Prefer top-level ports / power nets as canonical representative
        prio = set(top_ports) | {"VPWR", "VGND"}
        if rb in prio and ra not in prio:
            ra, rb = rb, ra
        parent[rb] = ra

    for m in re.finditer(r"\bassign\s+([^=;\n]+?)\s*=\s*([^;\n]+?)\s*;", body):
        lhs = expand_verilog_expr(m.group(1))
        rhs = expand_verilog_expr(m.group(2))
        if len(lhs) == len(rhs):
            for l, r in zip(lhs, rhs):
                union(l, r)

    # Parse cell instantiations: `<cell_type> <inst_name> ( ... );`
    # Split body into statements on ';'
    keywords = {"input", "output", "inout", "wire", "reg", "assign", "supply0", "supply1", "localparam", "parameter"}
    instances = []
    for stmt in body.split(";"):
        s = stmt.strip()
        if not s:
            continue
        first_tok = s.split()[0]
        if first_tok in keywords:
            continue
        m = re.match(r"^(\S+)\s+(\S+)\s*\((.*)\)$", s, flags=re.S)
        if not m:
            continue
        cell_type = m.group(1).strip()
        inst_name = clean_net(m.group(2).strip())
        port_blob = m.group(3).strip()
        conn: dict[str, list[str]] = {}
        if port_blob:
            for item in split_top_level_commas(port_blob):
                pm = re.match(r"^\.(\w+)\s*\((.*)\)$", item.strip(), flags=re.S)
                if pm:
                    pname = pm.group(1)
                    expr = pm.group(2).strip()
                    conn[pname] = expand_verilog_expr(expr) if expr else []
        instances.append((cell_type, inst_name, conn))

    return mod_name, top_ports, instances, find


def cdl_pin_base_and_idx(pin: str) -> tuple[str, int | None]:
    """Parse CDL bus pin like `A_ADDR<7>` or `A_ADDR[7]` -> (`A_ADDR`, 7); scalar -> (`A_CLK`, None)."""
    m = re.match(r"^(.+)[<\[](\d+)[>\]]$", pin)
    if m:
        return m.group(1), int(m.group(2))
    return pin, None


def main():
    ap = argparse.ArgumentParser(description="Convert IHP SG13CMOS5L gate-level Verilog to KLayout LVS CDL.")
    ap.add_argument("--verilog", required=True, type=Path, help="Input gate-level Verilog (.nl.v or .pnl.v)")
    ap.add_argument("--cdl", action="append", required=True, type=Path, help="PDK CDL library file(s)")
    ap.add_argument("--out", required=True, type=Path, help="Output combined CDL/SPICE schematic")
    ap.add_argument("--top", default=None, help="Top module name (default: first module in Verilog)")
    ap.add_argument("--skip-empty-fills", action="store_true", help="Omit device-less sg13cmos5l_fill_* instances")
    ap.add_argument(
        "--blackbox-cells",
        action="append",
        default=[],
        help="Cell name(s) to emit as empty blackbox .SUBCKT pin headers (e.g. RM_IHPSG13_1P_256x32_c2_bm_bist)",
    )
    args = ap.parse_args()

    subckt_pins, raw_cdls = parse_cdl_subckts(args.cdl)
    mod_name, top_ports, instances, find_net = parse_verilog_module(args.verilog, args.top)
    bb_set = set(args.blackbox_cells)

    power_map = {
        "VDD": "VPWR",
        "VDD!": "VPWR",
        "VPWR": "VPWR",
        "VDDARRAY": "VPWR",
        "VDDARRAY!": "VPWR",
        "VSS": "VGND",
        "VSS!": "VGND",
        "VGND": "VGND",
    }

    lines = [
        f"* Auto-generated KLayout LVS schematic for {mod_name}",
        f"* Source Verilog: {args.verilog}",
        "",
    ]
    for cdl_path, raw_txt in zip(args.cdl, raw_cdls):
        # If this CDL defines a blackboxed foundry hard macro, emit ONLY its exact pin .SUBCKT header
        matched_bb = [b for b in bb_set if re.search(rf"^\s*\.SUBCKT\s+{re.escape(b)}\b", raw_txt, flags=re.I | re.M)]
        if matched_bb:
            for b in matched_bb:
                lines.append(f"* Foundry hard-macro blackbox header from {cdl_path.name}")
                lines.append(f".SUBCKT {b} " + " ".join(subckt_pins[b]))
                lines.append(f".ENDS {b}")
            continue
        # Inline CDL libraries directly (avoids SPICE .INCLUDE path-splitting on hyphens like ihp-sg13)
        cleaned = "\n".join(
            re.sub(r"\blvsres\b", "res_metal1", ln)
            for ln in raw_txt.splitlines()
            if not re.match(r"^\s*\.END\b", ln, flags=re.I)
        )
        lines.append(cleaned)
    lines.append("")
    lines.append(f".SUBCKT {mod_name} " + " ".join(top_ports))

    unconn_idx = 0
    emitted = 0
    skipped = 0
    missing_cells = set()

    for cell_type, inst_name, conn in instances:
        if args.skip_empty_fills and cell_type.startswith("sg13cmos5l_fill_"):
            skipped += 1
            continue
        if cell_type not in subckt_pins:
            missing_cells.add(cell_type)
            continue

        pins = subckt_pins[cell_type]
        # Group bus pins by base name to compute index mapping (MSB..LSB order matching Verilog concat)
        bus_indices: dict[str, list[int]] = {}
        for p in pins:
            base, idx = cdl_pin_base_and_idx(p)
            if idx is not None:
                bus_indices.setdefault(base, []).append(idx)

        pin_nets: list[str] = []
        for p in pins:
            base, idx = cdl_pin_base_and_idx(p)
            if p in conn and len(conn[p]) == 1:
                pin_nets.append(find_net(conn[p][0]))
            elif idx is not None and base in conn:
                vec = conn[base]
                indices = bus_indices[base]
                # Verilog concat `{b_msb, ..., b_lsb}` matches sorted descending bit indices
                # Map bit `idx` using position in `indices` (which in IHP SRAM CDL is MSB..LSB)
                pos = indices.index(idx)
                if pos < len(vec):
                    pin_nets.append(find_net(vec[pos]))
                else:
                    unconn_idx += 1
                    pin_nets.append(f"__UNCONN_{unconn_idx}__")
            elif base in conn and len(conn[base]) == 1:
                pin_nets.append(find_net(conn[base][0]))
            elif p.upper() in power_map:
                pin_nets.append(power_map[p.upper()])
            elif base.upper() in power_map:
                pin_nets.append(power_map[base.upper()])
            else:
                # Unconnected signal pin (e.g., unused Q_N on sg13cmos5l_dfrbp_1) -> unique floating net
                unconn_idx += 1
                pin_nets.append(f"__UNCONN_{unconn_idx}__")

        # SPICE instance name must start with X and avoid illegal chars
        safe_inst = re.sub(r"[^A-Za-z0-9_$\[\]<>]", "_", inst_name)
        if not safe_inst.upper().startswith("X"):
            safe_inst = "X_" + safe_inst
        lines.append(f"{safe_inst} " + " ".join(pin_nets) + f" {cell_type}")
        emitted += 1

    if missing_cells:
        raise RuntimeError(f"Cells missing from provided CDL libraries: {sorted(missing_cells)}")

    lines.append(f".ENDS {mod_name}")
    lines.append(".END")
    lines.append("")

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text("\n".join(lines), encoding="utf-8")
    print(
        f"[verilog_to_cdl] Wrote {args.out} "
        f"(top={mod_name}, ports={len(top_ports)}, emitted={emitted}, skipped_fills={skipped}, floating_pins={unconn_idx})"
    )


if __name__ == "__main__":
    main()
