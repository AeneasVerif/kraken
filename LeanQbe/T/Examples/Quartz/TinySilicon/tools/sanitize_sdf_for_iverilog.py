#!/usr/bin/env python3
"""
Sanitize OpenSTA-generated SDF 3.0 files for Icarus Verilog (`iverilog -gspecify -ginterconnect`):
  1. Fills empty MTM middle fields in header (`(1.200::1.200)` -> `(1.200:1.200:1.200)`).
  2. Collapses OpenSTA's unparenthesized `(COND ... (IOPATH ...))` entries (which crash Icarus's
     bison SDF parser at the first `sg13g2_mux2_1` cell, silently dropping the rest of the file!)
     into conservative merged unconditional `(IOPATH src dst (min_r:typ_r:max_r) (min_f:typ_f:max_f))`
     entries per `(CELL, src, dst)` where min = min across all conditional arcs and max = max across
     all conditional arcs.
  3. Preserves all INTERCONNECT wire delays and all TIMINGCHECK blocks verbatim!
"""
import argparse, re
from pathlib import Path

IOPATH_RE = re.compile(
    r"\(IOPATH\s+(\S+|\([^)]+\))\s+(\S+)\s+\(([^)]+)\)\s+\(([^)]+)\)\s*\)"
)
HDR_EMPTY_MID_RE = re.compile(r"\(([-0-9.]+)::([-0-9.]+)\)")
HDR_STR_EMPTY_MID_RE = re.compile(r'"([-0-9.]+)::([-0-9.]+)"')

def parse_triple(s: str):
    parts = s.strip().split(":")
    vals = [float(x) for x in parts if x != ""]
    if len(parts) == 3:
        lo = float(parts[0]) if parts[0] else vals[0]
        hi = float(parts[2]) if parts[2] else vals[-1]
        mid = float(parts[1]) if parts[1] else 0.5 * (lo + hi)
        return lo, mid, hi
    return vals[0], vals[0], vals[0]

def fmt_triple(t):
    return f"({t[0]:.3f}:{t[1]:.3f}:{t[2]:.3f})"

def sanitize_cell(block: str) -> str:
    if "(COND " not in block:
        return block
    # Collect all IOPATH arcs inside (ABSOLUTE ...), merging duplicates conservatively
    # Only touch blocks that have (DELAY (ABSOLUTE ...)) and (COND ...)
    m_abs = re.search(r"(\(ABSOLUTE\s*\n)(.*?)(\n\s*\))", block, re.S)
    if not m_abs:
        return block
    body = m_abs.group(2)
    merged = {}
    order = []
    other_lines = []
    # Find all IOPATH matches (both bare and inside COND)
    for m in IOPATH_RE.finditer(body):
        src, dst = m.group(1), m.group(2)
        tr = parse_triple(m.group(3))
        tf = parse_triple(m.group(4))
        key = (src, dst)
        if key not in merged:
            merged[key] = [tr, tf]
            order.append(key)
        else:
            r0, f0 = merged[key]
            merged[key] = [
                (min(r0[0], tr[0]), 0.5 * (min(r0[0], tr[0]) + max(r0[2], tr[2])), max(r0[2], tr[2])),
                (min(f0[0], tf[0]), 0.5 * (min(f0[0], tf[0]) + max(f0[2], tf[2])), max(f0[2], tf[2])),
            ]
    rebuilt = "\n".join(
        f"    (IOPATH {src} {dst} {fmt_triple(merged[(src, dst)][0])} {fmt_triple(merged[(src, dst)][1])})"
        for src, dst in order
    )
    return block[:m_abs.start()] + m_abs.group(1) + rebuilt + m_abs.group(3) + block[m_abs.end():]

def sanitize_sram_cell(block: str) -> str:
    """Collapse OpenSTA bit-indexed A_DOUT[0..31] IOPATHs into bus (IOPATH (posedge A_CLK) A_DOUT ...)
    matching RM_IHPSG13_1P_256x32_c2_bm_bist.v specify `(posedge A_CLK *> (A_DOUT : A_DIN))`."""
    m_abs = re.search(r"(\(ABSOLUTE\s*\n)(.*?)(\n\s*\))", block, re.S)
    if not m_abs:
        return block
    body = m_abs.group(2)
    rs, fs = [], []
    for m in IOPATH_RE.finditer(body):
        tr = parse_triple(m.group(3))
        tf = parse_triple(m.group(4))
        rs.append(tr)
        fs.append(tf)
    if not rs:
        return block
    r_env = (min(t[0] for t in rs), sum(t[1] for t in rs) / len(rs), max(t[2] for t in rs))
    f_env = (min(t[0] for t in fs), sum(t[1] for t in fs) / len(fs), max(t[2] for t in fs))
    rebuilt = f"    (IOPATH (posedge A_CLK) A_DOUT {fmt_triple(r_env)} {fmt_triple(f_env)})"
    out = block[:m_abs.start()] + m_abs.group(1) + rebuilt + m_abs.group(3) + block[m_abs.end():]
    # Also collapse bit-indexed TIMINGCHECK bus ports (A_ADDR[i], A_DIN[i], A_BM[i]) if any
    out = re.sub(r"\b(A_ADDR|A_DIN|A_BM|A_BIST_ADDR|A_BIST_DIN|A_BIST_BM)\[\d+\]", r"\1", out)
    return out

def sanitize_sdf(in_path: Path, out_path: Path):
    txt = in_path.read_text()
    txt = HDR_EMPTY_MID_RE.sub(lambda m: f"({m.group(1)}:{m.group(1)}:{m.group(2)})", txt)
    txt = HDR_STR_EMPTY_MID_RE.sub(lambda m: f'"{m.group(1)}:{m.group(1)}:{m.group(2)}"', txt)
    # Split by top-level " (CELL\n" blocks (keeps header & top interconnect cell untouched!)
    parts = txt.split("\n (CELL\n")
    out_parts = [parts[0]]
    cond_cells = 0
    for p in parts[1:]:
        if 'CELLTYPE "RM_IHPSG13_1P_256x32_c2_bm_bist"' in p:
            # Icarus vvp aborts on multi-bit bus IOPATH (`A_DOUT`); omit u_sram SDF block so
            # RM_IHPSG13_1P_256x32_c2_bm_bist.v keeps its built-in specify block cleanly!
            continue
        elif "(COND " in p:
            cond_cells += 1
            out_parts.append(sanitize_cell(p))
        else:
            out_parts.append(p)
    out_txt = "\n (CELL\n".join(out_parts)
    if not out_txt.rstrip().endswith(")\n)") and out_txt.count("(") > out_txt.count(")"):
        out_txt = out_txt.rstrip() + "\n)\n"
    # Also fix any remaining empty middle triples in TIMINGCHECK/IOPATH if any
    out_txt = HDR_EMPTY_MID_RE.sub(lambda m: f"({m.group(1)}:{m.group(1)}:{m.group(2)})", out_txt)
    out_path.write_text(out_txt)
    print(f"[SDF-SANITIZE] {in_path.name} -> {out_path.name} (normalized {cond_cells} COND cells)", flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--in", dest="inp", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    sanitize_sdf(Path(args.inp), Path(args.out))
