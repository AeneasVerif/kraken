#!/usr/bin/env python3
"""
Review #88 [R88-C1] Part B: Drop-In M1-Wire-Aware Two-Pass Decap & Fill Insertion (`m1_safe_fill.py`).
Supports BOTH `ihp-sg13cmos5l` (`TTIHP27a` 4-Metal) AND `ihp-sg13g2` (5-Metal Wave-5),
and runs natively under BOTH:
  1. LibreLane `M1SafeFillInsertion(FillInsertion)` step (`openroad -exit -no_splash -metrics ... -python m1_safe_fill.py`)
  2. Standalone CLI unit-test mode (`openroad -exit -no_splash -python m1_safe_fill.py --in-odb/--in-def ... --out-dir ...`)

Closes ALL four OpenROAD filler_placement traps empirically proved in Review #88:
  - Root Bug: Decodes ALL non-POWER/non-GROUND signal Metal1 SEGMENT, RECT, TECH_VIA, & VIA
    boxes via `odb.dbWireDecoder()`.
  - Trap 1 (`DPL-0002`): Always invokes `filler_placement` with `{decap_8 decap_4 fill_2 fill_1}`
    in Phase A (never `{decap_8 decap_4}` alone!).
  - Trap 3 (`CORE SPACER` 9,619-overlap bomb): Temporarily blocks ALL already-placed `decap_*`
    bboxes via `odb.dbBlockage` during Phase A AND rebuilds `odb.dbBlockage` over ALL kept
    `decap_8`/`decap_4` instances during Phase B `{fill_2 fill_1}`!
  - Trap 4 (`PRL 0.22 um` wide-comb spacing): Uses `halo_dbu = 250` (`0.25 um > 0.22 um`) on
    both placement guard blockages AND final exact-LEF interior `Metal1` comb overlap audit!
"""
import argparse
import fnmatch
import json
import os
import re
import sys
import tempfile
import time
from pathlib import Path

import openroad as ord
import odb

DEFAULT_HALO_DBU = 250  # 0.25 um > 0.22 um sg13cmos5l_tech.lef PRL spacing (Trap 4!)
FENCE_X_UM = 432.48     # Left (<432.48 um) vs Right (>=432.48 um) SRAM fence split
RAIL_GUARD_DBU = 220    # Metal1 followpin rail band [0..220] & [row_h-220..row_h]

DECAP_CAPS_FF = {
    "sg13cmos5l": {"nom": (38.5, 19.2), "slow": (33.88, 16.90)},
    "sg13g2":     {"nom": (38.5, 19.2), "slow": (33.77, 17.07)},
}


def tcl_must(design, script: str, label: str = "tcl") -> str:
    """Execute Tcl in OpenROAD and raise RuntimeError if Tcl returns an error."""
    wrapped = (
        "set _m1sf_rc [catch {\n" + script + "\n} _m1sf_out]\n"
        "if {$_m1sf_rc != 0} {\n"
        "  puts stderr \"[M1-SAFE-FILL ERROR] " + label + ": $_m1sf_out\"\n"
        "  return \"__M1SF_ERR__:$_m1sf_out\"\n"
        "}\n"
        "return $_m1sf_out\n"
    )
    res = design.evalTclString(wrapped)
    if isinstance(res, str) and res.startswith("__M1SF_ERR__:"):
        raise RuntimeError(f"[{label}] OpenROAD Tcl error: {res[len('__M1SF_ERR__:'):]}")
    return res or ""


def parse_tcl_cell_list(raw: str | None) -> list[str]:
    if not raw:
        return []
    cleaned = raw.replace("'", " ").replace('"', " ").replace("{", " ").replace("}", " ")
    return [tok.strip() for tok in cleaned.split() if tok.strip()]


def expand_master_globs(db, patterns: list[str]) -> list[str]:
    """Expand LibreLane wildcard patterns (e.g. `sg13cmos5l_decap_*`) against live DB masters, widest first."""
    all_masters = []
    for lib in db.getLibs():
        for m in lib.getMasters():
            all_masters.append((m.getName(), m.getWidth()))
    matched = {}
    for pat in patterns:
        for nm, w in all_masters:
            if fnmatch.fnmatchcase(nm, pat):
                matched[nm] = w
    return [nm for nm, _ in sorted(matched.items(), key=lambda kv: (-kv[1], kv[0]))]


def audit_inst_overlaps(block) -> list[tuple[str, str, str, str]]:
    """Exact per-row O(N log N) ODB BBox overlap check across ALL placed stdcell/filler instances."""
    by_row: dict[int, list[tuple[int, int, str, str]]] = {}
    for inst in block.getInsts():
        m = inst.getMaster()
        if m.getType() in ("BLOCK", "PAD", "ENDCAP", "COVER"):
            continue
        if not inst.isPlaced():
            continue
        bb = inst.getBBox()
        by_row.setdefault(bb.yMin(), []).append((bb.xMin(), bb.xMax(), inst.getName(), m.getName()))
    overlaps = []
    for _y, items in by_row.items():
        items.sort()
        prev_x1 = -10**18
        prev_nm = prev_mn = ""
        for x0, x1, nm, mn in items:
            if x0 < prev_x1:
                overlaps.append((prev_nm, prev_mn, nm, mn))
            if x1 > prev_x1:
                prev_x1, prev_nm, prev_mn = x1, nm, mn
    return overlaps


def detect_pdk_prefix(db, explicit_pdk: str | None = None, decap_cells: list[str] | None = None) -> str:
    if explicit_pdk:
        p = explicit_pdk.replace("ihp-", "").strip()
        if p in ("sg13cmos5l", "sg13g2"):
            return p
    if decap_cells:
        for c in decap_cells:
            if c.startswith("sg13cmos5l_"):
                return "sg13cmos5l"
            if c.startswith("sg13g2_"):
                return "sg13g2"
    if db.findMaster("sg13cmos5l_decap_8") is not None or db.findMaster("sg13cmos5l_fill_1") is not None:
        return "sg13cmos5l"
    if db.findMaster("sg13g2_decap_8") is not None or db.findMaster("sg13g2_fill_1") is not None:
        return "sg13g2"
    raise RuntimeError("Could not detect IHP PDK prefix (sg13cmos5l vs sg13g2) from DB masters!")


def iter_m1_signal_boxes(block):
    """Decode ALL non-POWER/non-GROUND Metal1 SEGMENT, RECT, TECH_VIA, & VIA Metal1 boxes."""
    boxes = []
    segs = 0
    vias = 0
    rects = 0
    dec = odb.dbWireDecoder()
    for net in block.getNets():
        if net.isSpecial() or net.getSigType() in ("POWER", "GROUND"):
            continue
        wire = net.getWire()
        if wire is None:
            continue
        dec.begin(wire)
        cur_layer = None
        cur_width = 0
        prev_pt = None
        jpts = {}
        while True:
            op = dec.next()
            if op == dec.END_DECODE:
                break
            elif op in (dec.PATH, dec.SHORT, dec.VWIRE):
                cur_layer = dec.getLayer()
                cur_width = cur_layer.getWidth() if cur_layer is not None else 0
                prev_pt = None
            elif op == dec.RULE:
                rule = dec.getRule()
                if rule is not None and cur_layer is not None:
                    w_r = rule.getWidth()
                    if w_r > 0:
                        cur_width = w_r
            elif op == dec.JUNCTION:
                cur_layer = dec.getLayer()
                cur_width = cur_layer.getWidth() if cur_layer is not None else 0
                prev_pt = jpts.get(dec.getJunctionValue(), None)
            elif op == dec.POINT:
                pt = dec.getPoint()
                jpts[dec.getJunctionId()] = pt
                if cur_layer is not None and cur_layer.getName() == "Metal1" and prev_pt is not None:
                    hw = max(cur_width, cur_layer.getWidth()) // 2
                    x1, x2 = min(prev_pt[0], pt[0]) - hw, max(prev_pt[0], pt[0]) + hw
                    y1, y2 = min(prev_pt[1], pt[1]) - hw, max(prev_pt[1], pt[1]) + hw
                    boxes.append((x1, y1, x2, y2))
                    segs += 1
                prev_pt = pt
            elif op == dec.POINT_EXT:
                pe = dec.getPoint_ext()
                pt = (pe[0], pe[1])
                ext = pe[2] if len(pe) > 2 else 0
                jpts[dec.getJunctionId()] = pt
                if cur_layer is not None and cur_layer.getName() == "Metal1" and prev_pt is not None:
                    hw = max(cur_width, cur_layer.getWidth()) // 2
                    ex = max(hw, ext)
                    x1, x2 = min(prev_pt[0], pt[0]) - ex, max(prev_pt[0], pt[0]) + ex
                    y1, y2 = min(prev_pt[1], pt[1]) - ex, max(prev_pt[1], pt[1]) + ex
                    boxes.append((x1, y1, x2, y2))
                    segs += 1
                prev_pt = pt
            elif op == dec.TECH_VIA:
                tv = dec.getTechVia()
                if tv is not None and prev_pt is not None and (
                    tv.getBottomLayer().getName() == "Metal1" or tv.getTopLayer().getName() == "Metal1"
                ):
                    for b in tv.getBoxes():
                        if b.getTechLayer().getName() == "Metal1":
                            boxes.append((
                                prev_pt[0] + b.xMin(), prev_pt[1] + b.yMin(),
                                prev_pt[0] + b.xMax(), prev_pt[1] + b.yMax(),
                            ))
                    vias += 1
            elif op == dec.VIA:
                bv = dec.getVia()
                if bv is not None and prev_pt is not None and (
                    bv.getBottomLayer().getName() == "Metal1" or bv.getTopLayer().getName() == "Metal1"
                ):
                    for b in bv.getBoxes():
                        if b.getTechLayer().getName() == "Metal1":
                            boxes.append((
                                prev_pt[0] + b.xMin(), prev_pt[1] + b.yMin(),
                                prev_pt[0] + b.xMax(), prev_pt[1] + b.yMax(),
                            ))
                    vias += 1
            elif op == dec.RECT:
                # Review #90 [R90-C1]: NEVER call dec.getRect() (no SWIG output-arg typemap in OpenROAD Python!).
                # Count Metal1 RECT ops here; exact relative RECT offsets are parsed from live DEF!
                if cur_layer is not None and cur_layer.getName() == "Metal1":
                    rects += 1
    return boxes, segs, vias, rects


_DEF_POINT_OR_RECT_RE = re.compile(
    r"(?P<kw>\+\s*(?:ROUTED|FIXED|COVER)\s+\S+|\bNEW\s+\S+|\bRECT\s+(?:MASK\s+\d+\s+)?\(\s*[-\d]+\s+[-\d]+\s+[-\d]+\s+[-\d]+\s*\)|\(\s*(?:[-\d]+|\*)\s+(?:[-\d]+|\*)(?:\s+[-\d]+)?\s*\))"
)
_DEF_RECT_COORDS_RE = re.compile(r"\(\s*([-\d]+)\s+([-\d]+)\s+([-\d]+)\s+([-\d]+)\s*\)")
_DEF_PT_COORDS_RE = re.compile(r"\(\s*([-\d]+|\*)\s+([-\d]+|\*)(?:\s+[-\d]+)?\s*\)")


def parse_m1_rects_from_def_text(txt: str) -> list[tuple[int, int, int, int]]:
    """Parse exact signal-net `Metal1 ... ( px py ) ... RECT ( dx1 dy1 dx2 dy2 )` boxes from DEF NETS.
    Handles `( x * )` / `( * y )` wildcard coordinates, `( x y ext )` point extensions, and `MASK <n>`."""
    m_nets = re.search(r"\nNETS\s+\d+\s*;(.*?)\nEND\s+NETS\b", txt, re.S)
    if not m_nets:
        return []
    nets_body = m_nets.group(1)
    if "RECT" not in nets_body or "Metal1" not in nets_body:
        return []

    rect_boxes: list[tuple[int, int, int, int]] = []
    for stmt in nets_body.split(";"):
        if "RECT" not in stmt or "Metal1" not in stmt:
            continue
        if re.search(r"\+\s*USE\s+(?:POWER|GROUND)\b", stmt):
            continue
        cur_layer = None
        px = py = None
        for m in _DEF_POINT_OR_RECT_RE.finditer(stmt):
            tok = m.group("kw")
            if tok.startswith("+") or tok.startswith("NEW"):
                parts = tok.lstrip("+").split()
                # parts = ["ROUTED"|"FIXED"|"COVER"|"NEW", "<layer>"]
                cur_layer = parts[1] if len(parts) >= 2 else None
                px = py = None
            elif tok.startswith("RECT"):
                if cur_layer == "Metal1" and px is not None and py is not None:
                    mr = _DEF_RECT_COORDS_RE.search(tok)
                    if mr:
                        dx1, dy1, dx2, dy2 = (int(v) for v in mr.groups())
                        rect_boxes.append((
                            px + min(dx1, dx2), py + min(dy1, dy2),
                            px + max(dx1, dx2), py + max(dy1, dy2),
                        ))
            elif tok.startswith("(") and cur_layer is not None:
                mp = _DEF_PT_COORDS_RE.match(tok)
                if mp:
                    xt, yt = mp.groups()
                    if xt != "*":
                        px = int(xt)
                    if yt != "*":
                        py = int(yt)
    return rect_boxes


def collect_m1_rects_via_def(design, expected_m1_rects: int) -> list[tuple[int, int, int, int]]:
    """Export live DB to a temporary DEF (<0.2s) and extract exact Metal1 RECT boxes, fail-closed."""
    if expected_m1_rects <= 0:
        return []
    fd, tmp_def = tempfile.mkstemp(prefix="m1sf_rect_", suffix=".def")
    os.close(fd)
    try:
        tcl_must(design, f"write_def {{{tmp_def}}}", label="write_temp_def_for_m1_rects")
        rect_boxes = parse_m1_rects_from_def_text(Path(tmp_def).read_text(errors="replace"))
    finally:
        try:
            os.unlink(tmp_def)
        except OSError:
            pass
    if len(rect_boxes) != expected_m1_rects:
        raise RuntimeError(
            f"[R90-C1] Metal1 RECT count mismatch between dbWireDecoder ({expected_m1_rects}) "
            f"and DEF parser ({len(rect_boxes)})!"
        )
    return rect_boxes


def extract_master_interior_m1_combs(db, master_names: list[str]) -> dict[str, list[tuple[int, int, int, int]]]:
    """Extract ACTUAL LEF interior Metal1 comb rectangles (excluding followpin rail bands) per decap master."""
    comb_map: dict[str, list[tuple[int, int, int, int]]] = {}
    for mn in master_names:
        m = db.findMaster(mn)
        if m is None:
            continue
        mh = m.getHeight()
        lo_y = RAIL_GUARD_DBU + 1
        hi_y = mh - RAIL_GUARD_DBU - 1
        rects = []
        for mt in m.getMTerms():
            for mp in mt.getMPins():
                for g in mp.getGeometry():
                    tl = g.getTechLayer()
                    if tl is None or tl.getName() != "Metal1":
                        continue
                    y0 = max(g.yMin(), lo_y)
                    y1 = min(g.yMax(), hi_y)
                    if y1 > y0:
                        rects.append((g.xMin(), y0, g.xMax(), y1))
        comb_map[mn] = rects
    return comb_map


def transform_local_rect(bb, orient: str, lr: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Transform master-local rect `(lx0, ly0, lx1, ly1)` into die coords for `R0/MY/MX/R180`."""
    bx0, by0, bx1, by1 = bb.xMin(), bb.yMin(), bb.xMax(), bb.yMax()
    lx0, ly0, lx1, ly1 = lr
    if orient == "R0":
        return (bx0 + lx0, by0 + ly0, bx0 + lx1, by0 + ly1)
    if orient == "MY":
        return (bx1 - lx1, by0 + ly0, bx1 - lx0, by0 + ly1)
    if orient == "MX":
        return (bx0 + lx0, by1 - ly1, bx0 + lx1, by1 - ly0)
    if orient == "R180":
        return (bx1 - lx1, by1 - ly1, bx1 - lx0, by1 - ly0)
    raise ValueError(f"Unsupported stdcell orientation '{orient}' on decap cell")


def audit_decap_m1_comb_overlaps(block, db, decap_names: list[str], m1_boxes: list, halo_dbu: int = DEFAULT_HALO_DBU):
    """Exact LEF interior Metal1 comb vs signal Metal1 box overlap audit at `halo_dbu`."""
    comb_map = extract_master_interior_m1_combs(db, decap_names)
    row_pitch = 3780
    for mn in decap_names:
        m = db.findMaster(mn)
        if m is not None and m.getHeight() > 0:
            row_pitch = m.getHeight()
            break

    by_row: dict[int, list[tuple[int, int, int, int]]] = {}
    for (x1, y1, x2, y2) in m1_boxes:
        r0 = (y1 - halo_dbu) // row_pitch
        r1 = (y2 + halo_dbu) // row_pitch
        for r in range(r0, r1 + 1):
            by_row.setdefault(r, []).append((x1, y1, x2, y2))

    overlaps = []
    decap_set = set(decap_names)
    for inst in block.getInsts():
        mn = inst.getMaster().getName()
        if mn not in decap_set:
            continue
        bb = inst.getBBox()
        r0 = (bb.yMin() - halo_dbu) // row_pitch
        r1 = (bb.yMax() + halo_dbu) // row_pitch
        cands = []
        for r in range(r0, r1 + 1):
            cands.extend(by_row.get(r, ()))
        if not cands:
            continue
        orient = inst.getOrient()
        local_combs = comb_map.get(mn, ())
        hit = False
        for lr in local_combs:
            cx1, cy1, cx2, cy2 = transform_local_rect(bb, orient, lr)
            for (mx1, my1, mx2, my2) in cands:
                if (mx1 < cx2 + halo_dbu and mx2 > cx1 - halo_dbu and
                        my1 < cy2 + halo_dbu and my2 > cy1 - halo_dbu):
                    overlaps.append({
                        "inst": inst.getName(),
                        "master": mn,
                        "orient": orient,
                        "comb_rect_dbu": [cx1, cy1, cx2, cy2],
                        "m1_box_dbu": [mx1, my1, mx2, my2],
                    })
                    hit = True
                    break
            if hit:
                break
    return overlaps, {k: len(v) for k, v in comb_map.items()}


def tcl_get_env(design, key: str) -> str:
    """Read an environment variable from Tcl's live `::env` (sees `_TCL_ENV_IN` updates!)."""
    val = design.evalTclString(f'if {{[info exists ::env({key})]}} {{ return $::env({key}) }} else {{ return "" }}')
    return (val or "").strip() or os.environ.get(key, "").strip()


def run_m1_safe_fill(
    design,
    pdk_hint: str | None = None,
    decap_cells_override: list[str] | None = None,
    fill_cells_override: list[str] | None = None,
    halo_dbu: int = DEFAULT_HALO_DBU,
    fence_x_um: float = FENCE_X_UM,
):
    t0 = time.monotonic()
    db = ord.get_db()
    block = ord.get_db_block()
    if block is None:
        raise RuntimeError("No OpenDB block loaded in OpenROAD!")
    dbu = block.getDbUnitsPerMicron()

    env_decaps_raw = parse_tcl_cell_list(tcl_get_env(design, "DECAP_CELLS"))
    env_fills_raw = parse_tcl_cell_list(tcl_get_env(design, "FILL_CELLS"))
    pfx = detect_pdk_prefix(db, explicit_pdk=pdk_hint, decap_cells=decap_cells_override or env_decaps_raw)

    decap_patterns = decap_cells_override or env_decaps_raw or [f"{pfx}_decap_8", f"{pfx}_decap_4"]
    fill_patterns = fill_cells_override or env_fills_raw or [f"{pfx}_fill_2", f"{pfx}_fill_1"]
    decap_cells = expand_master_globs(db, decap_patterns)
    fill_cells = expand_master_globs(db, fill_patterns)
    if not decap_cells:
        decap_cells = expand_master_globs(db, [f"{pfx}_decap_8", f"{pfx}_decap_4"])
    if not fill_cells:
        fill_cells = expand_master_globs(db, [f"{pfx}_fill_2", f"{pfx}_fill_1"])
    decap_set = set(decap_cells)
    fill_set = set(fill_cells)
    init_blk_cnt = len(block.getBlockages())

    # 1. Decode ALL non-POWER/non-GROUND Metal1 boxes (SEGMENT + POINT_EXT + TECH_VIA + VIA + DEF RECT)
    m1_boxes, n_segs, n_vias, n_rects = iter_m1_signal_boxes(block)
    if n_rects > 0:
        m1_rect_boxes = collect_m1_rects_via_def(design, n_rects)
        m1_boxes.extend(m1_rect_boxes)

    # 2. Defensive check on any pre-existing Part-A decaps (strip any that collide with signal M1)
    #    and strip any stray pre-existing fill_1/fill_2 before Phase A.
    pre_colliding_stripped = 0
    if m1_boxes:
        pre_ovls, _ = audit_decap_m1_comb_overlaps(block, db, decap_cells, m1_boxes, halo_dbu=halo_dbu)
        bad_names = {o["inst"] for o in pre_ovls}
        for inst in list(block.getInsts()):
            if inst.getName() in bad_names:
                odb.dbInst.destroy(inst)
                pre_colliding_stripped += 1

    pre_fill_stripped = 0
    pre_decap_insts = []
    for inst in list(block.getInsts()):
        mn = inst.getMaster().getName()
        if mn in fill_set:
            odb.dbInst.destroy(inst)
            pre_fill_stripped += 1
        elif mn in decap_set:
            pre_decap_insts.append(inst)

    # 3. Phase A: Create temporary dbBlockage boxes over signal Metal1 (expanded by halo_dbu=250)
    #    PLUS temporary dbBlockage boxes over any already-placed Part-A decap_* instances (Trap 3!),
    #    then run filler_placement {DECAP_CELLS FILL_CELLS} (Trap 1!) to pack bonus M1-free pockets!
    m1_blks = [
        odb.dbBlockage.create(block, x1 - halo_dbu, y1 - halo_dbu, x2 + halo_dbu, y2 + halo_dbu)
        for (x1, y1, x2, y2) in m1_boxes
    ]
    pre_decap_blks = []
    for inst in pre_decap_insts:
        bb = inst.getBBox()
        pre_decap_blks.append(odb.dbBlockage.create(block, bb.xMin(), bb.yMin(), bb.xMax(), bb.yMax()))

    all_phase_a_cells = " ".join(decap_cells + fill_cells)
    tcl_must(design, f"filler_placement {{{all_phase_a_cells}}}", label="phase_a_filler_placement")

    # 4. Phase B: Destroy Phase-A fill_2/fill_1 + M1/old-decap blockages, then rebuild temporary
    #    dbBlockage boxes over ALL kept decap_8/decap_4 instances -> run filler_placement {FILL_CELLS}
    #    (ZERO CORE SPACER overlaps — Trap 3 closed!)
    phase_a_fill_rm = 0
    all_kept_decaps = []
    for inst in list(block.getInsts()):
        mn = inst.getMaster().getName()
        if mn in fill_set:
            odb.dbInst.destroy(inst)
            phase_a_fill_rm += 1
        elif mn in decap_set:
            all_kept_decaps.append(inst)

    for b in m1_blks:
        odb.dbBlockage.destroy(b)
    for b in pre_decap_blks:
        odb.dbBlockage.destroy(b)

    kept_decap_blks = []
    for inst in all_kept_decaps:
        bb = inst.getBBox()
        kept_decap_blks.append(odb.dbBlockage.create(block, bb.xMin(), bb.yMin(), bb.xMax(), bb.yMax()))

    fill_only_cells = " ".join(fill_cells)
    tcl_must(design, f"filler_placement {{{fill_only_cells}}}", label="phase_b_filler_placement")

    # 5. Cleanup ALL temporary dbBlockages, restore decap_*/fill_* to PLACED, run global_connect!
    for b in kept_decap_blks:
        odb.dbBlockage.destroy(b)
    final_blk_cnt = len(block.getBlockages())
    if final_blk_cnt != init_blk_cnt:
        raise RuntimeError(f"Temporary dbBlockage leak: before={init_blk_cnt} after={final_blk_cnt}")

    for inst in block.getInsts():
        mn = inst.getMaster().getName()
        if mn in decap_set or mn in fill_set:
            inst.setPlacementStatus("PLACED")

    tcl_must(
        design,
        """
add_global_connection -net VPWR -pin_pattern {^VDD$} -power
add_global_connection -net VGND -pin_pattern {^VSS$} -ground
add_global_connection -net VPWR -inst_pattern {^u_sram$} -pin_pattern {^VDD!$} -power
add_global_connection -net VPWR -inst_pattern {^u_sram$} -pin_pattern {^VDDARRAY!$} -power
add_global_connection -net VGND -inst_pattern {^u_sram$} -pin_pattern {^VSS!$} -ground
global_connect
""",
        label="global_connect",
    )

    # 6. Hard-verify PG connectivity on every decap/fill instance
    unconn_pg = 0
    for inst in block.getInsts():
        mn = inst.getMaster().getName()
        if mn in decap_set or mn in fill_set:
            for it in inst.getITerms():
                if it.getNet() is None:
                    unconn_pg += 1
    if unconn_pg != 0:
        raise RuntimeError(f"Unconnected PG ITerms on decap/fill instances: {unconn_pg}")

    # 7. Hard-verify EXACT LEF interior Metal1 comb overlap == 0 at halo_dbu = 250!
    overlaps, comb_rect_counts = audit_decap_m1_comb_overlaps(block, db, decap_cells, m1_boxes, halo_dbu=halo_dbu)
    n_ovl = len(overlaps)
    if n_ovl != 0:
        print(f"[M1-SAFE-FILL FATAL] decap_m1_comb_overlap={n_ovl} (samples={overlaps[:5]})", file=sys.stderr, flush=True)
        raise RuntimeError(f"Hard gate failed: decap_m1_comb_overlap={n_ovl} != 0!")

    # 8. Hard-verify check_placement -verbose + exact ODB per-row overlap audit == 0!
    tcl_must(design, "check_placement -verbose", label="check_placement")
    inst_overlaps = audit_inst_overlaps(block)
    if inst_overlaps:
        print(f"[M1-SAFE-FILL FATAL] inst_overlaps={len(inst_overlaps)} (samples={inst_overlaps[:5]})", file=sys.stderr, flush=True)
        raise RuntimeError(f"Hard gate failed: inst_overlaps={len(inst_overlaps)} != 0!")

    # 9. Compute exact counts and LEFT (X < 432.48 um) vs RIGHT real decap pF
    fence_dbu = int(round(fence_x_um * dbu))
    d8_name, d4_name = f"{pfx}_decap_8", f"{pfx}_decap_4"
    f2_name, f1_name = f"{pfx}_fill_2", f"{pfx}_fill_1"
    counts = {
        "decap_8": 0, "decap_4": 0, "fill_2": 0, "fill_1": 0,
        "left_decap_8": 0, "left_decap_4": 0,
        "right_decap_8": 0, "right_decap_4": 0,
    }
    for inst in block.getInsts():
        mn = inst.getMaster().getName()
        cx = (inst.getBBox().xMin() + inst.getBBox().xMax()) // 2
        is_left = cx < fence_dbu
        if mn == d8_name:
            counts["decap_8"] += 1
            counts["left_decap_8" if is_left else "right_decap_8"] += 1
        elif mn == d4_name:
            counts["decap_4"] += 1
            counts["left_decap_4" if is_left else "right_decap_4"] += 1
        elif mn == f2_name:
            counts["fill_2"] += 1
        elif mn == f1_name:
            counts["fill_1"] += 1

    c8_nom, c4_nom = DECAP_CAPS_FF[pfx]["nom"]
    c8_slw, c4_slw = DECAP_CAPS_FF[pfx]["slow"]
    tot_nom_pf = round((counts["decap_8"] * c8_nom + counts["decap_4"] * c4_nom) / 1000.0, 2)
    tot_slw_pf = round((counts["decap_8"] * c8_slw + counts["decap_4"] * c4_slw) / 1000.0, 2)
    left_nom_pf = round((counts["left_decap_8"] * c8_nom + counts["left_decap_4"] * c4_nom) / 1000.0, 2)
    left_slw_pf = round((counts["left_decap_8"] * c8_slw + counts["left_decap_4"] * c4_slw) / 1000.0, 2)
    right_nom_pf = round((counts["right_decap_8"] * c8_nom + counts["right_decap_4"] * c4_nom) / 1000.0, 2)
    right_slw_pf = round((counts["right_decap_8"] * c8_slw + counts["right_decap_4"] * c4_slw) / 1000.0, 2)

    dt_s = round(time.monotonic() - t0, 2)
    audit = {
        "pdk": pfx,
        "halo_dbu": halo_dbu,
        "fence_x_um": fence_x_um,
        "m1_signal_boxes": len(m1_boxes),
        "m1_segs": n_segs,
        "m1_vias": n_vias,
        "m1_rects": n_rects,
        "pre_existing_decaps": len(pre_decap_insts),
        "pre_colliding_decaps_stripped": pre_colliding_stripped,
        "pre_fill_stripped": pre_fill_stripped,
        "phase_a_fill_stripped": phase_a_fill_rm,
        "bonus_decaps_added": (counts["decap_8"] + counts["decap_4"]) - len(pre_decap_insts),
        "counts": counts,
        "decap_nom_pf_total": tot_nom_pf,
        "decap_psp103_slow_pf_total": tot_slw_pf,
        "decap_nom_pf_left": left_nom_pf,
        "decap_psp103_slow_pf_left": left_slw_pf,
        "decap_nom_pf_right": right_nom_pf,
        "decap_psp103_slow_pf_right": right_slw_pf,
        "decap_m1_comb_overlap": n_ovl,
        "inst_overlaps": len(inst_overlaps),
        "decap_cells_resolved": decap_cells,
        "fill_cells_resolved": fill_cells,
        "lef_comb_rect_counts": comb_rect_counts,
        "unconnected_pg_iterms": unconn_pg,
        "check_placement_ok": True,
        "blockages_before": init_blk_cnt,
        "blockages_after": final_blk_cnt,
        "elapsed_s": dt_s,
    }
    print(
        f"M1_SAFE_FILL_SUMMARY: pdk={pfx} halo_dbu={halo_dbu} m1_boxes={len(m1_boxes)} "
        f"(segs={n_segs} vias={n_vias} rects={n_rects}) pre_decap={len(pre_decap_insts)} "
        f"bonus_decap={audit['bonus_decaps_added']} d8={counts['decap_8']} d4={counts['decap_4']} "
        f"f2={counts['fill_2']} f1={counts['fill_1']} "
        f"TOTAL={tot_nom_pf}pF_nom/{tot_slw_pf}pF_slow "
        f"LEFT={left_nom_pf}pF_nom/{left_slw_pf}pF_slow "
        f"RIGHT={right_nom_pf}pF_nom/{right_slw_pf}pF_slow "
        f"decap_m1_comb_overlap={n_ovl} unconn_pg={unconn_pg} check_placement=OK dt={dt_s}s",
        flush=True,
    )
    print(f"%OL_METRIC_I design__decap_m1_comb_overlap__count {n_ovl}", flush=True)
    print(f"%OL_METRIC_F design__decap__nom_pf {tot_nom_pf}", flush=True)
    print(f"%OL_METRIC_F design__decap__psp103_slow_pf {tot_slw_pf}", flush=True)
    print(f"%OL_METRIC_F design__decap__left_nom_pf {left_nom_pf}", flush=True)
    print(f"%OL_METRIC_F design__decap__right_nom_pf {right_nom_pf}", flush=True)
    return audit


def main():
    ap = argparse.ArgumentParser(description="Review #88 [R88-C1] Part B M1-Safe Two-Pass Fill Insertion.")
    ap.add_argument("--in-odb", default=None, help="Standalone mode: input ODB path")
    ap.add_argument("--in-def", default=None, help="Standalone mode: input DEF path (requires --lef)")
    ap.add_argument("--lef", action="append", default=[], help="Standalone mode: LEF file(s) to load before --in-def")
    ap.add_argument("--out-dir", default=None, help="Standalone mode: directory to write out.{odb,def,nl.v,pnl.v} and audit JSON")
    ap.add_argument("--pdk", default=None, choices=["sg13cmos5l", "sg13g2", None], help="Explicit PDK prefix")
    ap.add_argument("--halo-dbu", type=int, default=DEFAULT_HALO_DBU, help="Metal1 clearance halo in DBU (default: 250 = 0.25 um)")
    ap.add_argument("--inject-synth-m1", action="store_true", help="Unit-test helper: inject a synthetic Metal1 clk segment + Via1 across an empty gap")
    ap.add_argument("--pre-place-firm-decap", action="store_true", help="Unit-test helper: pre-place Part-A FIRM decaps (excluding synthetic M1 gap) before Part B")
    args = ap.parse_args()

    tech = ord.Tech()
    design = ord.Design(tech)

    in_librelane = bool(
        (os.environ.get("_TCL_ENV_IN") or os.environ.get("CURRENT_ODB"))
        and os.environ.get("SCRIPTS_DIR")
        and not args.in_odb and not args.in_def
    )

    if in_librelane:
        tcl_must(
            design,
            """
source $::env(SCRIPTS_DIR)/openroad/common/io.tcl
read_current_odb
""",
            label="librelane_read_current_odb",
        )
        audit = run_m1_safe_fill(design, pdk_hint=args.pdk, halo_dbu=args.halo_dbu)
        step_dir_s = tcl_get_env(design, "STEP_DIR")
        step_dir = Path(step_dir_s) if step_dir_s else Path.cwd()
        (step_dir / "m1_safe_fill_audit.json").write_text(json.dumps(audit, indent=2) + "\n")
        tcl_must(design, "write_views", label="librelane_write_views")
        return

    # Standalone CLI / Unit-Test mode
    if args.in_def:
        if not args.lef:
            raise RuntimeError("--in-def requires at least one --lef file")
        for lf in args.lef:
            tcl_must(design, f"read_lef {{{lf}}}", label=f"read_lef:{Path(lf).name}")
        tcl_must(design, f"read_def {{{args.in_def}}}", label="read_def")
    elif args.in_odb:
        tcl_must(design, f"read_db {{{args.in_odb}}}", label="read_db")
    else:
        raise RuntimeError("Either run inside LibreLane (CURRENT_ODB + SCRIPTS_DIR) or pass --in-odb / --in-def!")

    block = ord.get_db_block()
    db = ord.get_db()
    if args.pre_place_firm_decap:
        pfx = detect_pdk_prefix(db, explicit_pdk=args.pdk)
        tcl_must(design, f"filler_placement {{{pfx}_decap_8 {pfx}_decap_4 {pfx}_fill_2 {pfx}_fill_1}}", label="unit_part_a_fill")
        for inst in list(block.getInsts()):
            mn = inst.getMaster().getName()
            if mn in (f"{pfx}_fill_1", f"{pfx}_fill_2"):
                odb.dbInst.destroy(inst)
            elif mn in (f"{pfx}_decap_8", f"{pfx}_decap_4"):
                inst.setPlacementStatus("FIRM")

    if args.inject_synth_m1:
        m1 = db.getTech().findLayer("Metal1")
        via1 = db.getTech().findVia("Via1_XY") or db.getTech().findVia("Via1")
        net = block.findNet("clk")
        if net is None:
            net = next(n for n in block.getNets() if not n.isSpecial())
        wire = net.getWire() or odb.dbWire.create(net)
        enc = odb.dbWireEncoder()
        enc.begin(wire)
        enc.newPath(m1, "ROUTED")
        enc.addPoint(751200, 258930)
        enc.addPoint(762240, 258930, 120)
        enc.addRect(-200, -150, 200, 150)
        enc.addPoint(762240, 259500)
        enc.addRect(-100, -100, 100, 100)
        if via1 is not None:
            enc.addTechVia(via1)
        enc.end()
        print("[M1-SAFE-FILL TEST] Injected synthetic Metal1 signal wire + POINT_EXT + 2 RECT patches + Via1 on clk at y=258930..259500 x=[751200..762240]", flush=True)

    audit = run_m1_safe_fill(design, pdk_hint=args.pdk, halo_dbu=args.halo_dbu)
    if args.out_dir:
        out_dir = Path(args.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "m1_safe_fill_audit.json").write_text(json.dumps(audit, indent=2) + "\n")
        tcl_must(
            design,
            f"""
write_db {{{out_dir / 'out.odb'}}}
write_def {{{out_dir / 'out.def'}}}
write_verilog {{{out_dir / 'out.nl.v'}}}
write_verilog -include_pwr_gnd {{{out_dir / 'out.pnl.v'}}}
""",
            label="standalone_write_views",
        )


if __name__ == "__main__":
    main()
