#!/usr/bin/env python3
"""Shared IHP SG13CMOS5L Layout Primitives, SPICE Subcircuit Flattener, and Channel Router Helpers.

Used by:
  - layout/build_sar_slice_hybrid.py
  - layout/build_analog_support_hybrid.py
  - layout/build_tt27a_top.py
Zero hardcoded user paths or conversation UUIDs.
"""
from __future__ import annotations

from collections import defaultdict
import json
import os
import re
import sys
from pathlib import Path
import pya

PDK_ROOT = Path(os.environ.get("PDK_ROOT", Path.home() / ".local/eda/pdks"))
PDK5L = PDK_ROOT / "ihp-sg13cmos5l" if (PDK_ROOT / "ihp-sg13cmos5l/libs.tech").is_dir() else PDK_ROOT
PY_DIR = PDK5L / "libs.tech/klayout/python"
for p in (PY_DIR, PY_DIR / "pycell4klayout-api/source/python", PY_DIR / "pypreprocessor/source/python"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import sg13cmos5l_pycell_lib  # noqa: E402
from cni.dlo import PCellWrapper  # noqa: E402

PCellWrapper._callBackPath = str(PY_DIR / "sg13cmos5l_pycell_lib/callbacks")

TRK_PITCH = 0.66  # 0.40 via pad + 0.26 gap > 0.21 um (M2.b, M3.b, M4.b)


def g5(um: float) -> int:
    return int(round(um * 1000.0 / 5.0)) * 5


def snap(um: float) -> float:
    return g5(um) * 1e-3


def parse_unit(val: str) -> float:
    s = val.strip().lower().strip("{}")
    for suf, mul in (("u", 1.0), ("n", 1e-3), ("m", 1e3)):
        if s.endswith(suf):
            return float(s[:-1]) * mul
    return float(s)


def eval_m(expr: str) -> int:
    s = expr.strip().strip("{}")
    m = re.match(r"^(\d+)", s)
    return int(m.group(1)) if m else int(round(float(s)))


def parse_spice_subckts(sp_path: Path) -> dict[str, dict]:
    raw_lines = sp_path.read_text().splitlines()
    joined: list[str] = []
    for ln in raw_lines:
        s = ln.strip()
        if not s or s.startswith("*"):
            continue
        if s.startswith("+") and joined:
            joined[-1] += " " + s[1:].strip()
        else:
            joined.append(s)

    subckts: dict[str, dict] = {}
    cur = None
    for ln in joined:
        low = ln.lower()
        if low.startswith(".subckt "):
            toks = ln.split()
            name = toks[1]
            ports = [t for t in toks[2:] if "=" not in t]
            cur = {"name": name, "ports": ports, "insts": []}
            subckts[name] = cur
        elif low.startswith(".ends"):
            cur = None
        elif cur is not None and ln[0] in ("X", "x", "M", "m", "C", "c"):
            toks = ln.split()
            inst = toks[0]
            params = {}
            args = []
            for t in toks[1:]:
                if "=" in t:
                    k, v = t.split("=", 1)
                    params[k.lower()] = v
                else:
                    args.append(t)
            model = args[-1]
            conns = args[:-1]
            cur["insts"].append({"inst": inst, "conns": conns, "model": model, "params": params})
    return subckts


def flatten_subckt(subckts: dict[str, dict], top_name: str) -> tuple[list[str], list[dict]]:
    top = subckts[top_name]
    prims: list[dict] = []

    def rec(sname: str, prefix: str, net_map: dict[str, str]):
        sc = subckts[sname]
        for item in sc["insts"]:
            mdl = item["model"]
            full_inst = f"{prefix}{item['inst']}"
            mapped = [net_map.get(c, f"{prefix}{c}") for c in item["conns"]]
            if mdl in ("sg13_lv_nmos", "sg13_lv_pmos", "sg13_hv_nmos", "sg13_hv_pmos"):
                kind_map = {
                    "sg13_lv_nmos": "nmos",
                    "sg13_lv_pmos": "pmos",
                    "sg13_hv_nmos": "nmosHV",
                    "sg13_hv_pmos": "pmosHV",
                }
                prims.append({
                    "kind": kind_map[mdl],
                    "model": mdl,
                    "is_hv": mdl.startswith("sg13_hv_"),
                    "is_n": mdl.endswith("_nmos"),
                    "inst": full_inst,
                    "d": mapped[0], "g": mapped[1], "s": mapped[2], "b": mapped[3],
                    "w_u": parse_unit(item["params"]["w"]),
                    "l_u": parse_unit(item["params"]["l"]),
                    "ng": int(float(item["params"].get("ng", "1"))),
                })
            elif mdl == "cap_cmomi":
                prims.append({
                    "kind": "cap_cmomi",
                    "inst": full_inst,
                    "plus": mapped[0], "minus": mapped[1],
                    "w_u": parse_unit(item["params"]["w"]),
                    "l_u": parse_unit(item["params"]["l"]),
                    "mmin": int(item["params"].get("mmin", "2")),
                    "mmax": int(item["params"].get("mmax", "4")),
                    "feed": item["params"].get("feed", "same"),
                    "m": eval_m(item["params"].get("m", "1")),
                })
            elif mdl in subckts:
                child = subckts[mdl]
                assert len(mapped) == len(child["ports"]), f"Port mismatch on {full_inst} ({mdl})"
                cmap = {p: n for p, n in zip(child["ports"], mapped)}
                rec(mdl, f"{full_inst}.", cmap)
            else:
                raise ValueError(f"Unknown model {mdl} on {full_inst}")

    rec(top_name, "", {p: p for p in top["ports"]})
    return list(top["ports"]), prims


def pack_intervals(intervals: list[tuple[str, float, float]], gap: float = 0.65) -> tuple[dict[str, int], int]:
    """Left-edge interval packing with guaranteed >= gap separation."""
    ordered = sorted(intervals, key=lambda x: (x[1], x[2], x[0]))
    ends: list[float] = []
    trk: dict[str, int] = {}
    for key, lo, hi in ordered:
        placed = False
        for i, end in enumerate(ends):
            if lo >= end + gap:
                ends[i] = hi
                trk[key] = i
                placed = True
                break
        if not placed:
            trk[key] = len(ends)
            ends.append(hi)
    return trk, len(ends)


class CompactSARBuilder:
    def __init__(self, top_name: str):
        self.ly = pya.Layout()
        self.ly.dbu = 0.001
        self.top = self.ly.create_cell(top_name)
        self.lib = pya.Library.library_by_name("SG13_dev", "sg13cmos5l")
        assert self.lib is not None, "SG13_dev library not loaded"
        self.L = {
            "ACTIV": self.ly.layer(1, 0),
            "GATPOLY": self.ly.layer(5, 0),
            "CONT": self.ly.layer(6, 0),
            "NWELL": self.ly.layer(31, 0),
            "TGO": self.ly.layer(44, 0),
            "PSD": self.ly.layer(14, 0),
            "M1": self.ly.layer(8, 0),
            "V1": self.ly.layer(19, 0),
            "M2": self.ly.layer(10, 0),
            "V2": self.ly.layer(29, 0),
            "M3": self.ly.layer(30, 0),
            "M3P": self.ly.layer(30, 2),
            "V3": self.ly.layer(49, 0),
            "M4": self.ly.layer(50, 0),
            "M4P": self.ly.layer(50, 2),
            "M4T": self.ly.layer(50, 25),
            "M1NF": self.ly.layer(8, 23),
            "M2NF": self.ly.layer(10, 23),
            "M3NF": self.ly.layer(30, 23),
            "M4NF": self.ly.layer(50, 23),
            "TM1NF": self.ly.layer(126, 23),
            "NOMETFILL": self.ly.layer(160, 0),
            "PRB": self.ly.layer(189, 4),
        }
        self._pcell_cache: dict[tuple, int] = {}
        self._cmomi_cache: dict[tuple, tuple] = {}
        self.channels: list[dict] = []
        self.direct_spine_pts: dict[str, list[tuple[str, float, float]]] = defaultdict(list)

    def rect(self, layer: str, x1: float, y1: float, x2: float, y2: float):
        xa, xb = min(x1, x2), max(x1, x2)
        ya, yb = min(y1, y2), max(y1, y2)
        self.top.shapes(self.L[layer]).insert(pya.Box(g5(xa), g5(ya), g5(xb), g5(yb)))

    def via_pad(self, vk: str, mb: str, mt: str, cx: float, cy: float, nx: int = 1, ny: int = 1):
        pitch = 0.42
        x0 = cx - 0.5 * (nx - 1) * pitch
        y0 = cy - 0.5 * (ny - 1) * pitch
        for ix in range(nx):
            for iy in range(ny):
                vx, vy = x0 + ix * pitch, y0 + iy * pitch
                self.rect(vk, vx - 0.095, vy - 0.095, vx + 0.095, vy + 0.095)
        phw = 0.5 * (nx - 1) * pitch + 0.20
        phh = 0.5 * (ny - 1) * pitch + 0.20
        self.rect(mb, cx - phw, cy - phh, cx + phw, cy + phh)
        self.rect(mt, cx - phw, cy - phh, cx + phw, cy + phh)

    def add_ptap_rail(self, x1: float, y1: float, x2: float, y2: float, y_rail: float):
        self.rect("ACTIV", x1, y1, x2, y2)
        self.rect("PSD", x1 - 0.18, y1 - 0.18, x2 + 0.18, y2 + 0.18)
        self.rect("M1", x1, min(y1, y_rail - 0.15), x2, max(y2, y_rail + 0.15))
        cx = x1 + 0.18
        while cx <= x2 - 0.18 + 1e-6:
            cy = y1 + 0.18
            while cy <= y2 - 0.18 + 1e-6:
                self.rect("CONT", cx - 0.08, cy - 0.08, cx + 0.08, cy + 0.08)
                cy += 0.40
            cx += 0.40

    def add_ntap_rail(self, x1: float, y1: float, x2: float, y2: float, y_rail: float):
        self.rect("ACTIV", x1, y1, x2, y2)
        self.rect("NWELL", x1 - 0.32, y1 - 0.32, x2 + 0.32, y2 + 0.32)
        self.rect("M1", x1, min(y1, y_rail - 0.15), x2, max(y2, y_rail + 0.15))
        cx = x1 + 0.18
        while cx <= x2 - 0.18 + 1e-6:
            cy = y1 + 0.18
            while cy <= y2 - 0.18 + 1e-6:
                self.rect("CONT", cx - 0.08, cy - 0.08, cx + 0.08, cy + 0.08)
                cy += 0.40
            cx += 0.40

    def add_ntap_pin(self, x1: float, y1: float, x2: float, y2: float, net: str, pins: dict):
        self.rect("ACTIV", x1, y1, x2, y2)
        self.rect("NWELL", x1 - 0.32, y1 - 0.32, x2 + 0.32, y2 + 0.32)
        self.rect("M1", x1, y1, x2, y2)
        cx = x1 + 0.18
        while cx <= x2 - 0.18 + 1e-6:
            cy = y1 + 0.18
            while cy <= y2 - 0.18 + 1e-6:
                self.rect("CONT", cx - 0.08, cy - 0.08, cx + 0.08, cy + 0.08)
                cy += 0.40
            cx += 0.40
        pins[net].append((snap(0.5 * (x1 + x2)), snap(0.5 * (y1 + y2))))

    def get_mos_pcell(self, kind: str, w_u: float, l_u: float, ng: int) -> tuple[int, pya.Box]:
        key = (kind, round(w_u, 4), round(l_u, 4), ng)
        if key not in self._pcell_cache:
            pid = self.lib.layout().pcell_id(kind)
            ci = self.ly.add_pcell_variant(self.lib, pid, {
                "w": f"{w_u:.4f}u", "l": f"{l_u:.4f}u", "ng": str(ng),
            })
            self._pcell_cache[key] = ci
        ci = self._pcell_cache[key]
        return ci, self.ly.cell(ci).bbox()

    def get_clean_cmomi(self, w_u: float, l_u: float, mmin: int, mmax: int, feed: str) -> tuple:
        key = (round(w_u, 4), round(l_u, 4), mmin, mmax, feed)
        if key in self._cmomi_cache:
            return self._cmomi_cache[key]
        pid = self.lib.layout().pcell_id("cap_cmomi")
        tmp_ci = self.ly.add_pcell_variant(self.lib, pid, {
            "w": f"{w_u:.4f}u", "l": f"{l_u:.4f}u", "mmin": mmin, "mmax": mmax, "feed": feed,
        })
        src = self.ly.cell(tmp_ci)
        cname = f"cap_cmomi_w{str(w_u).replace('.','p')}_l{str(l_u).replace('.','p')}_m{mmin}{mmax}"
        dst = self.ly.create_cell(cname)
        l_nf160 = self.L["NOMETFILL"]
        for li in self.ly.layer_indices():
            if li == l_nf160:
                for sh in src.shapes(li).each():
                    if not sh.is_text():
                        for nfk in ("M1NF", "M2NF", "M3NF", "M4NF", "TM1NF"):
                            dst.shapes(self.L[nfk]).insert(sh.box)
            else:
                dst.shapes(li).insert(src.shapes(li))
        p4 = [sh.box for sh in dst.shapes(self.L["M4P"]).each() if not sh.is_text()][0]
        p3 = [sh.box for sh in dst.shapes(self.L["M3P"]).each() if not sh.is_text()][0]
        res = (dst.cell_index(), dst.bbox(), (p4.center().x * 1e-3, p4.center().y * 1e-3), (p3.center().x * 1e-3, p3.center().y * 1e-3))
        self.ly.delete_cell(tmp_ci)
        self._cmomi_cache[key] = res
        return res

    def mos_pin_spec(self, dev: dict, rail_net: str | None) -> tuple[list[tuple[float, str]], float]:
        """Return relative channel pin list [(dx, net), ...] and exact device advance width."""
        _, bb = self.get_mos_pcell(dev["kind"], dev["w_u"], dev["l_u"], dev["ng"])
        bw = bb.width() * 1e-3
        has_rail = rail_net is not None and (dev["s"] == rail_net or dev["d"] == rail_net)
        if has_rail:
            other = dev["d"] if dev["s"] == rail_net else dev["s"]
            rel = [(0.32, dev["g"]), (0.32 + TRK_PITCH, other)]
            w_tot = max(0.20 + bw, 0.32 + TRK_PITCH + 0.24)
        else:
            rel = [(0.32, dev["g"]), (0.32 + TRK_PITCH, dev["d"]), (0.32 + 2 * TRK_PITCH, dev["s"])]
            w_tot = max(0.20 + bw, 0.32 + 2 * TRK_PITCH + 0.24)
        return rel, snap(w_tot)

    def place_mos_rail(
        self,
        dev: dict,
        x_left: float,
        y_act_bot: float,
        pins: dict,
        rail_net: str | None = None,
        rail_y: float | None = None,
        rail_below: bool = True,
    ) -> tuple[float, float, float]:
        """
        Compact rail-aware MOSFET placer:
          - If rail_net matches s or d: ties that terminal directly on M1 to the outside horizontal M1 rail
            at rail_y (rail_below=True for NMOS bottom rail; rail_below=False for PMOS top rail!).
            Only G and the non-rail terminal enter the channel (2 columns -> ~40% narrower!).
          - Otherwise places 3 channel columns (G, D, S) cleanly with zero M1 collisions.
        Returns (x_right, y_min_metal, y_max_metal).
        """
        ci, bb = self.get_mos_pcell(dev["kind"], dev["w_u"], dev["l_u"], dev["ng"])
        cell = self.ly.cell(ci)
        act_bb = cell.bbox_per_layer(self.L["ACTIV"])
        dx = g5(x_left + 0.20) - bb.left
        dy = g5(y_act_bot) - act_bb.bottom
        self.top.insert(pya.CellInstArray(ci, pya.Trans(dx, dy)))

        m1_boxes = sorted(
            {(sh.box.left + dx, sh.box.bottom + dy, sh.box.right + dx, sh.box.top + dy)
             for sh in cell.shapes(self.L["M1"]).each() if not sh.is_text()},
            key=lambda bx: bx[0],
        )
        poly_boxes = sorted(
            {(sh.box.left + dx, sh.box.bottom + dy, sh.box.right + dx, sh.box.top + dy)
             for sh in cell.shapes(self.L["GATPOLY"]).each() if not sh.is_text()},
            key=lambda bx: bx[0],
        )
        s_boxes = [bx for idx, bx in enumerate(m1_boxes) if idx % 2 == 0]
        d_boxes = [bx for idx, bx in enumerate(m1_boxes) if idx % 2 == 1]
        act_b = (act_bb.bottom + dy) * 1e-3
        act_t = (act_bb.top + dy) * 1e-3

        x_g = snap(x_left + 0.32)
        x_d = snap(x_g + TRK_PITCH)
        x_s = snap(x_d + TRK_PITCH)

        has_rail = rail_net is not None and rail_y is not None and (dev["s"] == rail_net or dev["d"] == rail_net)

        if has_rail:
            # Put rail terminal on s_boxes (even indices, always >=1) and non-rail on d_boxes!
            # Wait: for ng=1, s_boxes has 1 finger, d_boxes has 1 finger; for ng>=2, s_boxes has ng//2+1, d_boxes has (ng+1)//2 —
            # MOSFET source/drain are 100% electrically interchangeable in LVS!
            non_rail_net = dev["d"] if dev["s"] == rail_net else dev["s"]
            if rail_below:
                # NMOS: rail_net (s_boxes) drops DOWN to rail_y; non_rail (d_boxes) + gate go UP toward channel!
                for bx in s_boxes:
                    self.rect("M1", bx[0] * 1e-3, rail_y - 0.15, bx[2] * 1e-3, bx[1] * 1e-3 + 0.04)
                yd = snap(act_t + 0.22)
                for bx in d_boxes:
                    self.rect("M1", bx[0] * 1e-3, bx[3] * 1e-3 - 0.04, bx[2] * 1e-3, yd + 0.10)
                d_lo, d_hi = min(d_boxes[0][0] * 1e-3, x_d - 0.20), max(d_boxes[-1][2] * 1e-3, x_d + 0.20)
                self.rect("M1", d_lo, yd - 0.10, d_hi, yd + 0.10)

                yg = snap(act_t + 0.86)
                for pb in poly_boxes:
                    self.rect("GATPOLY", pb[0] * 1e-3, pb[3] * 1e-3 - 0.04, pb[2] * 1e-3, yg + 0.18)
                gx0, gx1 = min(poly_boxes[0][0] * 1e-3, x_g - 0.18), max(poly_boxes[-1][2] * 1e-3, x_g + 0.18)
                self.rect("GATPOLY", gx0, yg - 0.18, gx1, yg + 0.18)
                self.rect("CONT", x_g - 0.08, yg - 0.08, x_g + 0.08, yg + 0.08)
                self.rect("M1", x_g - 0.20, yg - 0.20, x_g + 0.20, yg + 0.20)

                pins[dev["g"]].append((x_g, yg))
                pins[non_rail_net].append((x_d, yd))
                xr = snap(max((bb.right + dx) * 1e-3, d_hi, x_d + 0.24))
                return xr, rail_y - 0.15, snap(max((bb.top + dy) * 1e-3, yg + 0.24))
            else:
                # PMOS: rail_net (s_boxes) goes UP to rail_y; non_rail (d_boxes) + gate go DOWN toward channel!
                for bx in s_boxes:
                    self.rect("M1", bx[0] * 1e-3, bx[3] * 1e-3 - 0.04, bx[2] * 1e-3, rail_y + 0.15)
                yd = snap(act_b - 0.22)
                for bx in d_boxes:
                    self.rect("M1", bx[0] * 1e-3, yd - 0.10, bx[2] * 1e-3, bx[1] * 1e-3 + 0.04)
                d_lo, d_hi = min(d_boxes[0][0] * 1e-3, x_d - 0.20), max(d_boxes[-1][2] * 1e-3, x_d + 0.20)
                self.rect("M1", d_lo, yd - 0.10, d_hi, yd + 0.10)

                yg = snap(act_b - 0.86)
                for pb in poly_boxes:
                    self.rect("GATPOLY", pb[0] * 1e-3, yg - 0.18, pb[2] * 1e-3, pb[1] * 1e-3 + 0.04)
                gx0, gx1 = min(poly_boxes[0][0] * 1e-3, x_g - 0.18), max(poly_boxes[-1][2] * 1e-3, x_g + 0.18)
                self.rect("GATPOLY", gx0, yg - 0.18, gx1, yg + 0.18)
                self.rect("CONT", x_g - 0.08, yg - 0.08, x_g + 0.08, yg + 0.08)
                self.rect("M1", x_g - 0.20, yg - 0.20, x_g + 0.20, yg + 0.20)

                pins[dev["g"]].append((x_g, yg))
                pins[non_rail_net].append((x_d, yd))
                xr = snap(max((bb.right + dx) * 1e-3, d_hi, x_d + 0.24))
                return xr, snap(min((bb.bottom + dy) * 1e-3, yg - 0.24)), rail_y + 0.15
        else:
            # Standard 3-column placement (s goes UP, d and g go DOWN — or inverted if rail_below=True)
            if rail_below:
                # NMOS non-rail: s DOWN (above rail_y!), d UP, g UP
                ys = snap(act_b - 0.22)
                for bx in s_boxes:
                    self.rect("M1", bx[0] * 1e-3, ys - 0.10, bx[2] * 1e-3, bx[1] * 1e-3 + 0.04)
                s_lo, s_hi = min(s_boxes[0][0] * 1e-3, x_s - 0.20), max(s_boxes[-1][2] * 1e-3, x_s + 0.20)
                self.rect("M1", s_lo, ys - 0.10, s_hi, ys + 0.10)

                yd = snap(act_t + 0.22)
                for bx in d_boxes:
                    self.rect("M1", bx[0] * 1e-3, bx[3] * 1e-3 - 0.04, bx[2] * 1e-3, yd + 0.10)
                d_lo, d_hi = min(d_boxes[0][0] * 1e-3, x_d - 0.20), max(d_boxes[-1][2] * 1e-3, x_d + 0.20)
                self.rect("M1", d_lo, yd - 0.10, d_hi, yd + 0.10)

                yg = snap(act_t + 0.86)
                for pb in poly_boxes:
                    self.rect("GATPOLY", pb[0] * 1e-3, pb[3] * 1e-3 - 0.04, pb[2] * 1e-3, yg + 0.18)
                gx0, gx1 = min(poly_boxes[0][0] * 1e-3, x_g - 0.18), max(poly_boxes[-1][2] * 1e-3, x_g + 0.18)
                self.rect("GATPOLY", gx0, yg - 0.18, gx1, yg + 0.18)
                self.rect("CONT", x_g - 0.08, yg - 0.08, x_g + 0.08, yg + 0.08)
                self.rect("M1", x_g - 0.20, yg - 0.20, x_g + 0.20, yg + 0.20)

                pins[dev["g"]].append((x_g, yg))
                pins[dev["d"]].append((x_d, yd))
                pins[dev["s"]].append((x_s, ys))
                xr = snap(max((bb.right + dx) * 1e-3, s_hi, d_hi, x_s + 0.24))
                return xr, snap(min((bb.bottom + dy) * 1e-3, ys - 0.24)), snap(max((bb.top + dy) * 1e-3, yg + 0.24))
            else:
                # PMOS / ISO non-rail: s UP, d DOWN, g DOWN
                ys = snap(act_t + 0.24)
                for bx in s_boxes:
                    self.rect("M1", bx[0] * 1e-3, bx[3] * 1e-3 - 0.04, bx[2] * 1e-3, ys + 0.10)
                s_lo, s_hi = min(s_boxes[0][0] * 1e-3, x_s - 0.20), max(s_boxes[-1][2] * 1e-3, x_s + 0.20)
                self.rect("M1", s_lo, ys - 0.10, s_hi, ys + 0.10)

                yd = snap(act_b - 0.22)
                for bx in d_boxes:
                    self.rect("M1", bx[0] * 1e-3, yd - 0.10, bx[2] * 1e-3, bx[1] * 1e-3 + 0.04)
                d_lo, d_hi = min(d_boxes[0][0] * 1e-3, x_d - 0.20), max(d_boxes[-1][2] * 1e-3, x_d + 0.20)
                self.rect("M1", d_lo, yd - 0.10, d_hi, yd + 0.10)

                yg = snap(act_b - 0.86)
                for pb in poly_boxes:
                    self.rect("GATPOLY", pb[0] * 1e-3, yg - 0.18, pb[2] * 1e-3, pb[1] * 1e-3 + 0.04)
                gx0, gx1 = min(poly_boxes[0][0] * 1e-3, x_g - 0.18), max(poly_boxes[-1][2] * 1e-3, x_g + 0.18)
                self.rect("GATPOLY", gx0, yg - 0.18, gx1, yg + 0.18)
                self.rect("CONT", x_g - 0.08, yg - 0.08, x_g + 0.08, yg + 0.08)
                self.rect("M1", x_g - 0.20, yg - 0.20, x_g + 0.20, yg + 0.20)

                pins[dev["g"]].append((x_g, yg))
                pins[dev["d"]].append((x_d, yd))
                pins[dev["s"]].append((x_s, ys))
                xr = snap(max((bb.right + dx) * 1e-3, s_hi, d_hi, x_s + 0.24))
                return xr, snap(min((bb.bottom + dy) * 1e-3, yg - 0.24)), snap(max((bb.top + dy) * 1e-3, ys + 0.24))


def flatten_with_m(subckts: dict[str, dict], top_name: str) -> tuple[list[str], list[dict]]:
    top = subckts[top_name]
    prims: list[dict] = []

    def rec(sname: str, prefix: str, net_map: dict[str, str]):
        sc = subckts[sname]
        for item in sc["insts"]:
            mdl = item["model"]
            full_inst = f"{prefix}{item['inst']}"
            mapped = [net_map.get(c, f"{prefix}{c}") for c in item["conns"]]
            if mdl in ("sg13_lv_nmos", "sg13_lv_pmos", "sg13_hv_nmos", "sg13_hv_pmos"):
                kmap = {"sg13_lv_nmos": "nmos", "sg13_lv_pmos": "pmos", "sg13_hv_nmos": "nmosHV", "sg13_hv_pmos": "pmosHV"}
                prims.append({
                    "kind": kmap[mdl],
                    "model": mdl,
                    "is_hv": mdl.startswith("sg13_hv_"),
                    "is_n": mdl.endswith("_nmos"),
                    "inst": full_inst,
                    "d": mapped[0], "g": mapped[1], "s": mapped[2], "b": mapped[3],
                    "w_u": parse_unit(item["params"]["w"]),
                    "l_u": parse_unit(item["params"]["l"]),
                    "ng": int(float(item["params"].get("ng", "1"))),
                    "m": eval_m(item["params"].get("m", "1")),
                })
            elif mdl == "cap_cmomi":
                prims.append({
                    "kind": "cap_cmomi",
                    "inst": full_inst,
                    "plus": mapped[0], "minus": mapped[1],
                    "w_u": parse_unit(item["params"]["w"]),
                    "l_u": parse_unit(item["params"]["l"]),
                    "mmin": int(item["params"].get("mmin", "2")),
                    "mmax": int(item["params"].get("mmax", "4")),
                    "feed": item["params"].get("feed", "same"),
                    "m": eval_m(item["params"].get("m", "1")),
                })
            elif mdl in subckts:
                child = subckts[mdl]
                assert len(mapped) == len(child["ports"]), f"Port mismatch on {full_inst} ({mdl})"
                rec(mdl, f"{full_inst}.", dict(zip(child["ports"], mapped)))
            else:
                raise ValueError(f"Unknown model {mdl} on {full_inst}")

    rec(top_name, "", {p: p for p in top["ports"]})
    return list(top["ports"]), prims
