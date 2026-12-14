#!/usr/bin/env python3
"""
Hardened SDF 3.0 Sanitizer for Icarus Verilog 13.0 (`-gspecify -ginterconnect`)
Supporting BOTH `ihp-sg13cmos5l` (`TTIHP27a`) AND `ihp-sg13g2` (`TT4x2`).

Guarantees `SDF ERROR == 0` with zero silent wire-delay loss:
  1. Fills empty MTM middle fields `(lo::hi)` -> `(lo:mid:hi)` with exact midpoint `0.5*(lo+hi)`.
  2. Collapses OpenSTA's unparenthesized `(COND ... (IOPATH ...))` entries into conservative
     merged unconditional `(IOPATH src dst ...)` while preserving empty `()` rise/fall slots.
  3. Eliminates all `SDF ERROR: Could not find intermodpath!` drops across both PDKs:
     - Drops passive 1-pin antenna diode sinks.
     - Folds exclusive `u_sram.*` input wire delays into driver IOPATHs; refuses to contaminate
       shared multi-fanout drivers (logged in `skipped_multifanout_drivers`).
     - Folds `u_sram.A_DOUT[i]` output wire delays into receiver IOPATHs and audits any
       unfolded direct DFF receivers in `unfolded_receivers`.
  4. Omits `RM_IHPSG13_1P_*` CELL block so corner-patched `T_ACC` (`patch_sram_tacc.py`) applies.
  5. `--check-log <vvp_log>` hard-fails (`exit 1`) on any `SDF ERROR` or `VVP Stop`.
"""
import argparse
import collections
import json
import re
import sys
from pathlib import Path

IOPATH_RE = re.compile(
    r"\(IOPATH\s+(\S+|\([^)]+\))\s+(\S+)\s+\(([^)]*)\)(?:\s+\(([^)]*)\))?\s*\)"
)
INTERCONNECT_RE = re.compile(
    r"^(\s*)\(INTERCONNECT\s+(\S+)\s+(\S+)\s+\(([^)]*)\)(?:\s+\(([^)]*)\))?\s*\)\s*$"
)
EMPTY_MID_TRIPLE_RE = re.compile(r"([-0-9.]+)::([-0-9.]+)")
BUS_CELL_PIN_RE = re.compile(r"^([^.\s]+)\.([^.\s\[\]]+)\[\d+\]$")
SRAM_SCALAR_DROP_RE = re.compile(r"^u_sram\.(A_REN|A_WEN|A_MEN|A_DLY|A_BIST_\w+)$")
INST_RE = re.compile(r"\(INSTANCE\s+(\S+)\)")
CELLTYPE_RE = re.compile(r'\(CELLTYPE\s+"([^"]+)"\)')
ANTENNA_INST_RE = re.compile(r"sg13(?:g2|cmos5l)_antenna\w*\s+(\S+)\s*\(")
ALLOWED_SDF_WARN_RE = re.compile(r"SDF WARNING:.*:\s*TIMINGCHECK not supported\.")


def parse_triple_opt(s: str | None):
    if s is None or s.strip() == "":
        return None
    parts = s.strip().split(":")
    vals = [float(x) for x in parts if x != ""]
    if not vals:
        return None
    if len(parts) == 3:
        lo = float(parts[0]) if parts[0] else vals[0]
        hi = float(parts[2]) if parts[2] else vals[-1]
        mid = float(parts[1]) if parts[1] else 0.5 * (lo + hi)
        return (lo, mid, hi)
    return (vals[0], vals[0], vals[0])


def fmt_triple_opt(t) -> str:
    if t is None:
        return "()"
    return f"({t[0]:.3f}:{t[1]:.3f}:{t[2]:.3f})"


def add_triple_opt(a, b):
    if a is None:
        return None
    if b is None:
        return a
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def merge_slot(prev, nxt):
    if prev is None:
        return nxt
    if nxt is None:
        return prev
    return (min(prev[0], nxt[0]), max(prev[1], nxt[1]), max(prev[2], nxt[2]))


def fill_empty_mid(m):
    lo, hi = float(m.group(1)), float(m.group(2))
    return f"{lo:.3f}:{0.5 * (lo + hi):.3f}:{hi:.3f}"


def collect_antenna_insts(nl_path: Path | None) -> set[str]:
    insts: set[str] = set()
    if nl_path and nl_path.exists():
        for m in ANTENNA_INST_RE.finditer(nl_path.read_text()):
            insts.add(m.group(1).strip("\\"))
    return insts


def is_antenna_pin(pin_tok: str, antenna_insts: set[str]) -> bool:
    if "." not in pin_tok:
        return False
    inst = pin_tok.split(".", 1)[0].strip("\\")
    return (inst in antenna_insts) or inst.startswith("ANTENNA_")


def split_inst_pin(tok: str):
    if "." not in tok:
        return None, tok
    inst, pin = tok.rsplit(".", 1)
    return inst, pin


def strip_edge_pin(src_tok: str) -> str:
    s = src_tok.strip()
    if s.startswith("(") and s.endswith(")"):
        parts = s[1:-1].split()
        return parts[-1] if parts else s
    return s


def is_sram_input_to_drop(dst: str) -> bool:
    if dst == "u_sram.A_CLK":
        return False
    return bool(BUS_CELL_PIN_RE.match(dst) or SRAM_SCALAR_DROP_RE.match(dst))


def process_cell_block(block: str, fold_drv: dict, fold_recv: dict, stats: dict) -> str:
    m_inst = INST_RE.search(block)
    inst = m_inst.group(1) if m_inst else None

    has_cond = "(COND " in block
    drv_pins = {p: d for (i, p), d in fold_drv.items() if i == inst} if inst else {}
    recv_pins = {p: d for (i, p), d in fold_recv.items() if i == inst} if inst else {}

    if not has_cond and not drv_pins and not recv_pins:
        return block

    m_abs = re.search(r"(\(ABSOLUTE\s*\n)(.*?)(\n\s*\))", block, re.S)
    if not m_abs:
        return block

    body = m_abs.group(2)
    for raw_l in body.splitlines():
        s_l = raw_l.strip()
        if s_l.startswith("(") and not (s_l.startswith("(IOPATH") or s_l.startswith("(COND")):
            raise RuntimeError(f"Unsupported delay construct inside ABSOLUTE of {inst}: {s_l}")
    if has_cond:
        stats["cond_cells_normalized"] += 1

    merged = {}
    order = []
    for m in IOPATH_RE.finditer(body):
        src, dst = m.group(1), m.group(2)
        has_two = m.group(4) is not None
        tr = parse_triple_opt(m.group(3))
        tf = parse_triple_opt(m.group(4)) if has_two else tr
        key = (src, dst)
        if key not in merged:
            merged[key] = [tr, tf]
            order.append(key)
        else:
            r0, f0 = merged[key]
            merged[key] = [merge_slot(r0, tr), merge_slot(f0, tf)]

    if not order:
        return block

    drv_used, recv_used = set(), set()
    for key in order:
        src, dst = key
        r_t, f_t = merged[key]
        src_bare = strip_edge_pin(src)
        if dst in drv_pins:
            dr, df = drv_pins[dst]
            r_t = add_triple_opt(r_t, dr)
            f_t = add_triple_opt(f_t, df)
            drv_used.add(dst)
        if src_bare in recv_pins:
            dr, df = recv_pins[src_bare]
            r_t = add_triple_opt(r_t, dr)
            f_t = add_triple_opt(f_t, df)
            recv_used.add(src_bare)
        merged[key] = [r_t, f_t]

    for p in drv_used:
        stats["drv_iopaths_folded"] += 1
        stats["folded_keys_applied"].add(("drv", inst, p))
    for p in recv_used:
        stats["recv_iopaths_folded"] += 1
        stats["folded_keys_applied"].add(("recv", inst, p))

    rebuilt = "\n".join(
        f"    (IOPATH {src} {dst} {fmt_triple_opt(merged[(src, dst)][0])} {fmt_triple_opt(merged[(src, dst)][1])})"
        for src, dst in order
    )
    return block[: m_abs.start()] + m_abs.group(1) + rebuilt + m_abs.group(3) + block[m_abs.end():]


def sanitize_sdf(in_path: Path, out_path: Path, nl_path: Path | None = None, report_json: Path | None = None):
    txt = EMPTY_MID_TRIPLE_RE.sub(fill_empty_mid, in_path.read_text())
    antenna_insts = collect_antenna_insts(nl_path)

    parts = txt.split("\n (CELL\n")
    if len(parts) < 2:
        raise RuntimeError(f"Malformed SDF (expected top CELL block): {in_path}")

    top_lines = parts[1].splitlines()
    drv_has_non_sram_sink: dict[tuple[str, str], bool] = collections.defaultdict(bool)
    for line in top_lines:
        m = INTERCONNECT_RE.match(line)
        if not m:
            continue
        _indent, src, dst, _r, _f = m.groups()
        if is_antenna_pin(dst, antenna_insts):
            continue
        drv_inst, drv_pin = split_inst_pin(src)
        if drv_inst is not None and not is_sram_input_to_drop(dst):
            drv_has_non_sram_sink[(drv_inst, drv_pin)] = True

    fold_drv: dict[tuple[str, str], tuple] = {}
    fold_recv: dict[tuple[str, str], tuple] = {}
    stats = {
        "input_sdf": str(in_path),
        "output_sdf": str(out_path),
        "cond_cells_normalized": 0,
        "omitted_sram_cells": 0,
        "dropped_antenna_interconnects": 0,
        "remapped_sram_in_bus": 0,
        "remapped_sram_in_scalar": 0,
        "remapped_sram_out_bus": 0,
        "dropped_tie_sram_interconnects": 0,
        "drv_iopaths_folded": 0,
        "recv_iopaths_folded": 0,
        "max_folded_in_ns": 0.0,
        "max_folded_out_ns": 0.0,
        "skipped_multifanout_drivers": [],
        "unfolded_non_tie_drivers": [],
        "unfolded_receivers": [],
        "folded_keys_applied": set(),
    }

    skipped_mf_seen: set[tuple[str, str]] = set()
    new_top_lines = []
    for line in top_lines:
        m = INTERCONNECT_RE.match(line)
        if not m:
            new_top_lines.append(line)
            continue
        _indent, src, dst, r_str, f_str = m.groups()
        r_t = parse_triple_opt(r_str) or (0.0, 0.0, 0.0)
        f_t = parse_triple_opt(f_str) if f_str is not None else r_t
        if f_t is None:
            f_t = r_t

        if is_antenna_pin(dst, antenna_insts):
            stats["dropped_antenna_interconnects"] += 1
            continue

        if is_sram_input_to_drop(dst):
            is_bus = bool(BUS_CELL_PIN_RE.match(dst))
            drv_inst, drv_pin = split_inst_pin(src)
            if drv_pin in ("L_LO", "L_HI") or dst.startswith("u_sram.A_BIST_") or dst == "u_sram.A_DLY":
                stats["dropped_tie_sram_interconnects"] += 1
            elif drv_inst is not None:
                key = (drv_inst, drv_pin)
                if drv_has_non_sram_sink[key]:
                    if key not in skipped_mf_seen:
                        skipped_mf_seen.add(key)
                        stats["skipped_multifanout_drivers"].append(
                            f"{drv_inst}.{drv_pin} -> {dst} (max={max(r_t[2], f_t[2]):.3f}ns)"
                        )
                else:
                    prev = fold_drv.get(key)
                    fold_drv[key] = (r_t, f_t) if prev is None else (merge_slot(prev[0], r_t), merge_slot(prev[1], f_t))
                    stats["max_folded_in_ns"] = max(stats["max_folded_in_ns"], r_t[2], f_t[2])
                stats["remapped_sram_in_bus" if is_bus else "remapped_sram_in_scalar"] += 1
            else:
                stats["remapped_sram_in_bus" if is_bus else "remapped_sram_in_scalar"] += 1
            continue

        if BUS_CELL_PIN_RE.match(src):
            recv_inst, recv_pin = split_inst_pin(dst)
            if recv_inst is not None and not is_antenna_pin(dst, antenna_insts):
                key = (recv_inst, recv_pin)
                prev = fold_recv.get(key)
                fold_recv[key] = (r_t, f_t) if prev is None else (merge_slot(prev[0], r_t), merge_slot(prev[1], f_t))
            stats["remapped_sram_out_bus"] += 1
            stats["max_folded_out_ns"] = max(stats["max_folded_out_ns"], r_t[2], f_t[2])
            continue

        new_top_lines.append(line)

    out_parts = [parts[0], "\n".join(new_top_lines)]
    for p in parts[2:]:
        m_ct = CELLTYPE_RE.search(p)
        ct = m_ct.group(1) if m_ct else ""
        if ct.startswith("RM_IHPSG13_1P_"):
            stats["omitted_sram_cells"] += 1
            continue
        out_parts.append(process_cell_block(p, fold_drv, fold_recv, stats))

    for (i, p), (rt, ft) in sorted(fold_drv.items()):
        if ("drv", i, p) not in stats["folded_keys_applied"] and max(rt[2], ft[2]) > 0.0:
            stats["unfolded_non_tie_drivers"].append(f"{i}.{p} (max={max(rt[2], ft[2]):.3f}ns)")
    for (i, p), (rt, ft) in sorted(fold_recv.items()):
        if ("recv", i, p) not in stats["folded_keys_applied"] and max(rt[2], ft[2]) > 0.0:
            stats["unfolded_receivers"].append(f"{i}.{p} (max={max(rt[2], ft[2]):.3f}ns)")

    out_txt = "\n (CELL\n".join(out_parts)
    open_cnt, close_cnt = out_txt.count("("), out_txt.count(")")
    if open_cnt > close_cnt:
        out_txt = out_txt.rstrip() + ("\n" + ")" * (open_cnt - close_cnt) + "\n")
    out_txt = EMPTY_MID_TRIPLE_RE.sub(fill_empty_mid, out_txt)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(out_txt)

    stats.pop("folded_keys_applied", None)
    if report_json:
        report_json.parent.mkdir(parents=True, exist_ok=True)
        report_json.write_text(json.dumps(stats, indent=2) + "\n")

    print(
        f"[SDF-SANITIZE] {in_path.name} -> {out_path.name} | "
        f"cond={stats['cond_cells_normalized']} sram_omitted={stats['omitted_sram_cells']} "
        f"sram_in={stats['remapped_sram_in_bus']}bus+{stats['remapped_sram_in_scalar']}sca "
        f"sram_out={stats['remapped_sram_out_bus']}(unfolded={len(stats['unfolded_receivers'])}) "
        f"ant={stats['dropped_antenna_interconnects']}",
        flush=True,
    )


def check_log_zero_sdf_errors(log_path: Path) -> int:
    lines = log_path.read_text(errors="replace").splitlines()
    sdf_errs = [l for l in lines if "SDF ERROR" in l]
    sdf_warns_bad = [l for l in lines if "SDF WARNING" in l and not ALLOWED_SDF_WARN_RE.search(l)]
    tc_warns = sum(1 for l in lines if "SDF WARNING" in l and ALLOWED_SDF_WARN_RE.search(l))
    vvp_stops = [l for l in lines if "VVP Stop" in l or "$stop called" in l]
    sorry_bad = [l for l in lines if "sorry:" in l and "ifnone with an edge-sensitive" not in l]
    if sdf_errs or sdf_warns_bad or vvp_stops or sorry_bad:
        print(
            f"[FAIL LOG-AUDIT] {log_path}: SDF_ERROR={len(sdf_errs)} "
            f"UNEXPECTED_SDF_WARN={len(sdf_warns_bad)} VVP_STOP={len(vvp_stops)} SORRY={len(sorry_bad)}",
            file=sys.stderr,
        )
        return 1
    print(f"[PASS LOG-AUDIT] {log_path}: SDF_ERROR=0 VVP_STOP=0 SORRY=0 (TIMINGCHECK_warns={tc_warns})", flush=True)
    return 0


def main():
    ap = argparse.ArgumentParser(description="Sanitize OpenSTA SDF 3.0 for Icarus Verilog 13.0 (0 SDF ERRORs).")
    ap.add_argument("--in", dest="inp")
    ap.add_argument("--out")
    ap.add_argument("--nl")
    ap.add_argument("--report-json")
    ap.add_argument("--check-log")
    args = ap.parse_args()
    if args.check_log:
        sys.exit(check_log_zero_sdf_errors(Path(args.check_log)))
    if not args.inp or not args.out:
        ap.error("--in and --out are required unless using --check-log")
    sanitize_sdf(
        Path(args.inp), Path(args.out),
        Path(args.nl) if args.nl else None,
        Path(args.report_json) if args.report_json else None,
    )


if __name__ == "__main__":
    main()
